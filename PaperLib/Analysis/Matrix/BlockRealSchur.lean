/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.RealSchur
public import PaperLib.Analysis.Matrix.SimilarityNorm
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic

/-!
# Real Schur Block-Triangular Form

This module establishes the real Schur orthogonal block-triangularization theorem (Horn and
Johnson, *Matrix Analysis*, 2nd ed., Theorem 2.3.4(b)): every real square matrix
$M \in M_{n \times n}(\mathbb{R})$ is orthogonally similar over $\mathbb{R}$ to a block
upper-triangular matrix $B = Q^{\mathsf{T}} M Q$ ($Q \in O(n)$) whose diagonal blocks consist of
$2 \times 2$ blocks similar to real conformal modal blocks
$\begin{pmatrix} \alpha & \beta \\ -\beta & \alpha \end{pmatrix}$ ($\beta > 0$) corresponding to
the nonreal complex conjugate eigenvalue pairs $\alpha \pm i\beta$ of $M$, followed by $1 \times 1$
diagonal entries equal to the real eigenvalues of $M$.

## Main declarations

- `Matrix.realSchurBlockIndex`, `Matrix.realSchurBlockIndex_def`,
  `Matrix.realSchurBlockIndex_apply_of_lt`, `Matrix.realSchurBlockIndex_apply_of_ge`,
  `Matrix.realSchurBlockIndex_two_mul_add`, `Matrix.realSchurBlockIndex_two_mul_add_real`,
  `Matrix.monotone_realSchurBlockIndex`, `Matrix.surjective_realSchurBlockIndex`:
  monotone surjection partitioning `Fin n` (`2 * t + m = n`) into `t` blocks of size `2` followed
  by `m` blocks of size `1`.
- `Matrix.realSchurDiagBlock2`, `Matrix.realSchurDiagBlock2_def`,
  `Matrix.realSchurDiagBlock2_apply`, `Matrix.realSchurDiagBlock2_map`,
  `Matrix.realSchurDiagEntry1`, `Matrix.realSchurDiagEntry1_def`,
  `Matrix.realSchurDiagEntry1_map`:
  extraction of the `t` leading `2 × 2` diagonal blocks and `m` trailing `1 × 1` diagonal entries.
- `Matrix.BlockTriangular.charpoly_realSchur`:
  characteristic polynomial factorization of a block real Schur matrix into its `2 × 2` block
  characteristic polynomials and `1 × 1` linear factors.
- `Matrix.charpoly_realModalBlock`, `Matrix.isSimilar_realModalBlock_of_charpoly_fin_two`,
  `Matrix.realSchurDiagBlock2_isSimilar_realModalBlock_of_charpoly`,
  `Matrix.not_isSimilar_jordanBlockTwo_realModalBlock_zero`:
  characterization and similarity of `2 × 2` real conformal modal blocks from their quadratic
  characteristic polynomials when `β ≠ 0`, together with a defective Jordan sharpness witness at
  `β = 0`.
- `Matrix.two_mul_length_add_length_eq_of_roots_charpoly_eq`,
  `Matrix.exists_conjugate_pair_lists_roots_charpoly_complex`,
  `Matrix.exists_mem_orthogonalGroup_realSchur`,
  `Matrix.exists_mem_orthogonalGroup_realSchur_of_matrix`:
  existence of the real Schur orthogonal block-triangular form for any prescribed conjugate-pair
  and real-root decomposition of `(M.map (algebraMap ℝ ℂ)).charpoly`, and unconditionally for
  every real square matrix `M`.
- `Matrix.realSchur_witness_fin_three`:
  non-vacuity `3 × 3` witness exhibiting a non-block-triangular real matrix reduced by `O(3)` to
  a `2 × 2` modal block and a `1 × 1` real block.

## Source correspondence

- `Matrix.realSchurBlockIndex`,
  `Matrix.realSchurBlockIndex_def`, `Matrix.realSchurBlockIndex_apply_of_lt`,
  `Matrix.realSchurBlockIndex_apply_of_ge`, `Matrix.realSchurBlockIndex_two_mul_add`,
  `Matrix.realSchurBlockIndex_two_mul_add_real`, `Matrix.monotone_realSchurBlockIndex`,
  `Matrix.surjective_realSchurBlockIndex`, `Matrix.realSchurDiagBlock2`,
  `Matrix.realSchurDiagBlock2_def`, `Matrix.realSchurDiagBlock2_apply`,
  `Matrix.realSchurDiagBlock2_map`, `Matrix.realSchurDiagEntry1`,
  `Matrix.realSchurDiagEntry1_def`, `Matrix.realSchurDiagEntry1_map`.
- `Matrix.BlockTriangular.charpoly_realSchur`,
  `Matrix.charpoly_realModalBlock`, `Matrix.isSimilar_realModalBlock_of_charpoly_fin_two`,
  `Matrix.realSchurDiagBlock2_isSimilar_realModalBlock_of_charpoly`,
  `Matrix.not_isSimilar_jordanBlockTwo_realModalBlock_zero`.
-
  `Matrix.two_mul_length_add_length_eq_of_roots_charpoly_eq`,
  `Matrix.exists_conjugate_pair_lists_roots_charpoly_complex`,
  `Matrix.exists_mem_orthogonalGroup_realSchur`.
-
  `Matrix.exists_mem_orthogonalGroup_realSchur_of_matrix`.
-
  `Matrix.realSchur_witness_fin_three`.

## References

* Fernando De Terán, Froilán M. Dopico, *Generic real Jordan canonical forms*, arXiv:2601.15033
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped InnerProductSpace RealInnerProductSpace

namespace Matrix

/-! ### Block Indexing and Diagonal Extraction -/

section BlockIndex

/-- Block-index map partitioning `Fin n` (with `2 * t + m = n`) into `t` blocks of size `2`
followed by `m` blocks of size `1`. -/
def realSchurBlockIndex (n t m : ℕ) (hn : 2 * t + m = n) (i : Fin n) : Fin (t + m) :=
  if h : i.val < 2 * t then
    ⟨i.val / 2, by omega⟩
  else
    ⟨t + (i.val - 2 * t), by omega⟩

/-- Definitional expansion of `Matrix.realSchurBlockIndex`. -/
theorem realSchurBlockIndex_def (n t m : ℕ) (hn : 2 * t + m = n) :
    realSchurBlockIndex n t m hn =
      fun i ↦ if h : i.val < 2 * t then ⟨i.val / 2, by omega⟩ else ⟨t +
          (i.val - 2 * t), by omega⟩ := by
  rfl

/-- Evaluation of `Matrix.realSchurBlockIndex` on the `2 × 2` block range `i.1 < 2 * t`. -/
theorem realSchurBlockIndex_apply_of_lt (n t m : ℕ) (hn : 2 * t + m = n) (i : Fin n)
    (hi : i.val < 2 * t) :
    realSchurBlockIndex n t m hn i = ⟨i.val / 2, by omega⟩ := by
  dsimp only [realSchurBlockIndex]
  split_ifs
  rfl

/-- Evaluation of `Matrix.realSchurBlockIndex` on the `1 × 1` block range `2 * t ≤ i.1`. -/
theorem realSchurBlockIndex_apply_of_ge (n t m : ℕ) (hn : 2 * t + m = n) (i : Fin n)
    (hi : 2 * t ≤ i.val) :
    realSchurBlockIndex n t m hn i = ⟨t + (i.val - 2 * t), by omega⟩ := by
  dsimp only [realSchurBlockIndex]
  split_ifs
  · omega
  · rfl

/-- `Matrix.realSchurBlockIndex` maps `2 * i + u` (`u : Fin 2`) to block `i`. -/
@[simp, grind =]
theorem realSchurBlockIndex_two_mul_add (n t m : ℕ) (hn : 2 * t + m = n)
    (i : Fin t) (u : Fin 2) :
    realSchurBlockIndex n t m hn ⟨2 * i.val + u.val, by omega⟩ = ⟨i.val, by omega⟩ := by
  dsimp only [realSchurBlockIndex]
  split_ifs <;> ext <;> dsimp <;> omega

/-- `Matrix.realSchurBlockIndex` maps `2 * t + j` (`j : Fin m`) to block `t + j`. -/
@[simp, grind =]
theorem realSchurBlockIndex_two_mul_add_real (n t m : ℕ) (hn : 2 * t + m = n)
    (j : Fin m) :
    realSchurBlockIndex n t m hn ⟨2 * t + j.val, by omega⟩ = ⟨t + j.val, by omega⟩ := by
  dsimp only [realSchurBlockIndex]
  split_ifs <;> ext <;> dsimp <;> omega

/-- `Matrix.realSchurBlockIndex` is monotone with respect to the standard order on `Fin`. -/
theorem monotone_realSchurBlockIndex (n t m : ℕ) (hn : 2 * t + m = n) :
    Monotone (realSchurBlockIndex n t m hn) := by
  intro i j hij
  dsimp only [realSchurBlockIndex]
  split_ifs with hi hj hj
  · exact Fin.mk_le_mk.mpr (Nat.div_le_div_right hij)
  · exact Fin.mk_le_mk.mpr (by omega)
  · omega
  · exact Fin.mk_le_mk.mpr (by omega)

/-- `Matrix.realSchurBlockIndex` is surjective onto `Fin (t + m)`. -/
theorem surjective_realSchurBlockIndex (n t m : ℕ) (hn : 2 * t + m = n) :
    Function.Surjective (realSchurBlockIndex n t m hn) := by
  intro k
  by_cases hk : k.val < t
  · let idx : Fin n := ⟨2 * k.val, by omega⟩
    refine ⟨idx, ?_⟩
    rw [realSchurBlockIndex_apply_of_lt n t m hn idx (by dsimp [idx]; omega)]
    ext; dsimp [idx]; omega
  · let idx : Fin n := ⟨2 * t + (k.val - t), by omega⟩
    refine ⟨idx, ?_⟩
    rw [realSchurBlockIndex_apply_of_ge n t m hn idx (by dsimp [idx]; omega)]
    ext; dsimp [idx]; omega

/-- The `i`-th `2 × 2` diagonal block (`i : Fin t`) of an `n × n` matrix (`2 * t + m = n`). -/
def realSchurDiagBlock2 {n : ℕ} {R : Type*} (B : Matrix (Fin n) (Fin n) R) (t m : ℕ)
    (hn : 2 * t + m = n) (i : Fin t) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun u v : Fin 2 ↦ B ⟨2 * i.val + u.val, by omega⟩ ⟨2 * i.val + v.val, by omega⟩

/-- Definitional expansion of `Matrix.realSchurDiagBlock2`. -/
theorem realSchurDiagBlock2_def {n : ℕ} {R : Type*} (B : Matrix (Fin n) (Fin n) R) (t m : ℕ)
    (hn : 2 * t + m = n) (i : Fin t) :
    realSchurDiagBlock2 B t m hn i =
      Matrix.of fun u v : Fin 2 ↦ B ⟨2 * i.val + u.val, by omega⟩ ⟨2 * i.val +
          v.val, by omega⟩ := by
  rfl

/-- Entrywise evaluation of `Matrix.realSchurDiagBlock2`. -/
@[simp, grind =]
theorem realSchurDiagBlock2_apply {n : ℕ} {R : Type*} (B : Matrix (Fin n) (Fin n) R) (t m : ℕ)
    (hn : 2 * t + m = n) (i : Fin t) (u v : Fin 2) :
    realSchurDiagBlock2 B t m hn i u v =
        B ⟨2 * i.val + u.val, by omega⟩ ⟨2 * i.val + v.val, by omega⟩ := by
  rfl

/-- Entrywise map commutes with `Matrix.realSchurDiagBlock2`. -/
@[simp]
theorem realSchurDiagBlock2_map {n : ℕ} {R S : Type*} (B : Matrix (Fin n) (Fin n) R) (t m : ℕ)
    (hn : 2 * t + m = n) (i : Fin t) (f : R → S) :
    (realSchurDiagBlock2 B t m hn i).map f = realSchurDiagBlock2 (B.map f) t m hn i := by
  rfl

/-- The `j`-th `1 × 1` trailing diagonal entry (`j : Fin m`) of an `n × n` matrix
(`2 * t + m = n`). -/
def realSchurDiagEntry1 {n : ℕ} {R : Type*} (B : Matrix (Fin n) (Fin n) R) (t m : ℕ)
    (hn : 2 * t + m = n) (j : Fin m) : R :=
  B ⟨2 * t + j.val, by omega⟩ ⟨2 * t + j.val, by omega⟩

/-- Definitional expansion of `Matrix.realSchurDiagEntry1`. -/
theorem realSchurDiagEntry1_def {n : ℕ} {R : Type*} (B : Matrix (Fin n) (Fin n) R) (t m : ℕ)
    (hn : 2 * t + m = n) (j : Fin m) :
    realSchurDiagEntry1 B t m hn j = B ⟨2 * t + j.val, by omega⟩ ⟨2 * t + j.val, by omega⟩ := by
  rfl

/-- Entrywise map commutes with `Matrix.realSchurDiagEntry1`. -/
theorem realSchurDiagEntry1_map {n : ℕ} {R S : Type*} (B : Matrix (Fin n) (Fin n) R) (t m : ℕ)
    (hn : 2 * t + m = n) (j : Fin m) (f : R → S) :
    f (realSchurDiagEntry1 B t m hn j) = realSchurDiagEntry1 (B.map f) t m hn j := by
  rfl

end BlockIndex

/-! ### Characteristic Polynomial Factorization and `2 × 2` Modal Similarity -/

section CharpolyAndModal

/-- Characteristic polynomial factorization for block real Schur matrices: if
`B.BlockTriangular (realSchurBlockIndex n t m hn)`, then `B.charpoly` is the product of the
characteristic polynomials of the `t` leading `2 × 2` diagonal blocks and the `m` linear factors
`(X - C (realSchurDiagEntry1 B t m hn j))`. -/
theorem BlockTriangular.charpoly_realSchur {n t m : ℕ} {R : Type*} [CommRing R]
    {B : Matrix (Fin n) (Fin n) R} {hn : 2 * t + m = n}
    (hB : B.BlockTriangular (realSchurBlockIndex n t m hn)) :
    B.charpoly =
      (∏ i : Fin t, (realSchurDiagBlock2 B t m hn i).charpoly) *
        (∏ j : Fin m, (X - C (realSchurDiagEntry1 B t m hn j))) := by
  rw [hB.charpoly_eq]
  have himg : Finset.univ.image (realSchurBlockIndex n t m hn) = Finset.univ := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact surjective_realSchurBlockIndex n t m hn k
  rw [himg, ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    let k₁ : Fin (t + m) := finSumFinEquiv (Sum.inl i)
    have hk₁ : k₁ = ⟨i.val, by omega⟩ := by
      ext; simp [k₁, finSumFinEquiv_apply_left]
    have hfiber₁ : ∀ a : { a : Fin n // realSchurBlockIndex n t m hn a = k₁ },
        2 * i.val ≤ a.val.val ∧ a.val.val < 2 * i.val + 2 := by
      intro a
      let aVal : Fin n := a.val
      have ha : (realSchurBlockIndex n t m hn aVal).val = i.val := by
        simpa [aVal, k₁, finSumFinEquiv_apply_left] using congrArg Fin.val a.property
      dsimp only [realSchurBlockIndex] at ha
      split_ifs at ha with hlt <;> dsimp at ha <;> omega
    let e₁ : Fin 2 ≃ { a : Fin n // realSchurBlockIndex n t m hn a = k₁ } :=
      { toFun := fun u ↦ ⟨⟨2 * i.val + u.val, by omega⟩, by
          rw [hk₁]; exact realSchurBlockIndex_two_mul_add n t m hn i u⟩
        invFun := fun a ↦ ⟨a.val.val - 2 * i.val, by have := (hfiber₁ a).2; omega⟩
        left_inv := fun u ↦ by ext; dsimp; omega
        right_inv := fun a ↦ by ext; dsimp; have := (hfiber₁ a).1; omega }
    have hsub : (B.toSquareBlock (realSchurBlockIndex n t m hn) k₁).reindex e₁.symm e₁.symm =
        realSchurDiagBlock2 B t m hn i := by
      ext u v; rfl
    rw [← Matrix.charpoly_reindex e₁.symm, hsub]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    let k₂ : Fin (t + m) := finSumFinEquiv (Sum.inr j)
    have hk₂ : k₂ = ⟨t + j.val, by omega⟩ := by
      ext; simp [k₂, finSumFinEquiv_apply_right]
    have hfiber₂ : ∀ a : { a : Fin n // realSchurBlockIndex n t m hn a = k₂ },
        a.val.val = 2 * t + j.val := by
      intro a
      let aVal : Fin n := a.val
      have ha : (realSchurBlockIndex n t m hn aVal).val = t + j.val := by
        simpa [aVal, k₂, finSumFinEquiv_apply_right] using congrArg Fin.val a.property
      dsimp only [realSchurBlockIndex] at ha
      split_ifs at ha with hlt <;> dsimp at ha <;> omega
    let e₂ : Fin 1 ≃ { a : Fin n // realSchurBlockIndex n t m hn a = k₂ } :=
      { toFun := fun _ ↦ ⟨⟨2 * t + j.val, by omega⟩, by
          rw [hk₂]; exact realSchurBlockIndex_two_mul_add_real n t m hn j⟩
        invFun := fun _ ↦ 0
        left_inv := fun u ↦ Fin.ext (by omega)
        right_inv := fun a ↦ by ext; dsimp; exact (hfiber₂ a).symm }
    have hsub : (B.toSquareBlock (realSchurBlockIndex n t m hn) k₂).reindex e₂.symm e₂.symm =
        Matrix.of (fun _ _ : Fin 1 ↦ realSchurDiagEntry1 B t m hn j) := by
      ext u v; rfl
    rw [← Matrix.charpoly_reindex e₂.symm, hsub, Matrix.charpoly, Matrix.det_fin_one]
    simp

/-- The characteristic polynomial of `Matrix.realModalBlock α β` is `(X - C α) ^ 2 + C (β ^ 2)`. -/
theorem charpoly_realModalBlock (α β : ℝ) :
    (realModalBlock α β).charpoly = (X - C α) ^ 2 + C (β ^ 2) := by
  rw [Matrix.charpoly_fin_two]
  have htr : (realModalBlock α β).trace = 2 * α := by
    simp [Matrix.trace, Fin.sum_univ_two]
    ring
  rw [htr, det_realModalBlock]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma isSimilar_of_mul_eq_mul_of_isUnit_det {n : ℕ}
    {A B V : Matrix (Fin n) (Fin n) ℝ} (hV : IsUnit V.det) (hAV : A * V = V * B) :
    IsSimilar A B := by
  rw [isSimilar_iff]
  refine ⟨⟨V⁻¹, V, nonsing_inv_mul V hV, mul_nonsing_inv V hV⟩, ?_⟩
  rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, nonsing_inv_mul V hV, Matrix.one_mul]

/-- Any `2 × 2` real matrix `A` with characteristic polynomial `(X - C α) ^ 2 + C (β ^ 2)` and
`β ≠ 0` is similar over `ℝ` to `Matrix.realModalBlock α β`. -/
theorem isSimilar_realModalBlock_of_charpoly_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} {α β : ℝ}
    (hβ : β ≠ 0) (hchar : A.charpoly = (X - C α) ^ 2 + C (β ^ 2)) :
    IsSimilar A (realModalBlock α β) := by
  have hsq : (X - C α) ^ 2 + C (β ^ 2) =
      X ^ 2 - C (2 * α) * X + C (α ^ 2 + β ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hpoly : X ^ 2 - C A.trace * X + C A.det =
      X ^ 2 - C (2 * α) * X + C (α ^ 2 + β ^ 2) := by
    rw [← Matrix.charpoly_fin_two, hchar, hsq]
  have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hpoly
  have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hpoly
  have htr : A 0 0 + A 1 1 = 2 * α := by
    have h1 : A.trace = 2 * α := by
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc1
      norm_num at hc1
      exact hc1
    have htr_def : A.trace = A 0 0 + A 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
    linarith
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = α ^ 2 + β ^ 2 := by
    have h0 : A.det = α ^ 2 + β ^ 2 := by
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc0
      norm_num at hc0
      exact hc0
    rwa [Matrix.det_fin_two] at h0
  set γ : ℝ := A 0 0 - α
  set δ : ℝ := A 1 0
  have hA11 : A 1 1 = α - γ := by dsimp only [γ]; linarith
  have hA00 : A 0 0 = α + γ := by dsimp only [γ]; linarith
  have hprod : A 0 1 * δ = -(γ ^ 2 + β ^ 2) := by
    have h := hdet
    rw [hA00, hA11] at h
    dsimp only [δ]
    linarith [show (α + γ) * (α - γ) = α ^ 2 - γ ^ 2 by ring]
  have hsum_pos : 0 < γ ^ 2 + β ^ 2 := by positivity
  have hδ : δ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    linarith
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -γ / β], ![0, -δ / β]]
  have hV_det : V.det = -δ / β := by
    rw [Matrix.det_fin_two]
    simp [V]
  have hV : IsUnit V.det := by
    rw [hV_det, isUnit_iff_ne_zero]
    exact div_ne_zero (neg_ne_zero.mpr hδ) hβ
  have hAV : A * V = V * realModalBlock α β := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, V, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, realModalBlock_apply, mul_zero, add_zero, zero_mul, zero_add,
        mul_one, one_mul]
    · rw [hA00]; field_simp [hβ]
    · calc A 0 0 * (-γ / β) + A 0 1 * (-δ / β)
          = (-(A 0 0 * γ) - A 0 1 * δ) / β := by ring
        _ = (-(α + γ) * γ + (γ ^ 2 + β ^ 2)) / β := by rw [hA00, hprod]; ring
        _ = β + -γ / β * α := by field_simp [hβ]; ring
    · dsimp only [δ]; field_simp [hβ]
    · rw [hA11]; dsimp only [δ]; ring
  exact isSimilar_of_mul_eq_mul_of_isUnit_det hV hAV

/-- If the `i`-th `2 × 2` diagonal block of `B` has characteristic polynomial
`(X - C α) ^ 2 + C (β ^ 2)` with `β ≠ 0`, then it is similar over `ℝ` to
`Matrix.realModalBlock α β`. -/
theorem realSchurDiagBlock2_isSimilar_realModalBlock_of_charpoly {n t m : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (hn : 2 * t + m = n) (i : Fin t) {α β : ℝ}
    (hβ : β ≠ 0)
    (hchar : (realSchurDiagBlock2 B t m hn i).charpoly =
      (X - C α) ^ 2 + C (β ^ 2)) :
    IsSimilar (realSchurDiagBlock2 B t m hn i) (realModalBlock α β) :=
  isSimilar_realModalBlock_of_charpoly_fin_two hβ hchar

/-- Sharpness witness for `β ≠ 0`: at `β = 0`, `Matrix.jordanBlockTwo α` has characteristic
polynomial `(X - C α) ^ 2 + C (0 ^ 2)` yet is not similar to `Matrix.realModalBlock α 0`. -/
theorem not_isSimilar_jordanBlockTwo_realModalBlock_zero (α : ℝ) :
    ¬ IsSimilar (jordanBlockTwo α) (realModalBlock α 0) := by
  rintro ⟨P, hP⟩
  have hmodal : realModalBlock α 0 = α • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hj : jordanBlockTwo α = α • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    calc jordanBlockTwo α
        = P.inv * (P.val * jordanBlockTwo α * P.inv) * P.val := by simp [Matrix.mul_assoc]
      _ = P.inv * (α • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * P.val := by rw [hP, hmodal]
      _ = α • (P.inv * P.val) := by simp
      _ = α • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp
  have h01 := congrFun (congrFun hj 0) 1
  simp at h01

end CharpolyAndModal

/-! ### Complex Root Pairing and Real Schur Reduction -/

section RealSchurExistence

private lemma charpoly_conj_orthogonal {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (Qᵀ * M * Q).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff _ _).mp hQ,
    Matrix.one_mul]

private lemma exists_ker_of_eval_charpoly_complex {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} {μ : ℂ} (hμ : A.charpoly.eval μ = 0) :
    ∃ v : Fin d → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [eval_charpoly] at hμ
  have hneg : scalar (Fin d) μ - A = -(A - μ • 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, det_neg, Fintype.card_fin, mul_eq_zero] at hμ
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_mulVec_eq_zero_iff.mpr (hμ.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  exact ⟨v, hv_ne, sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv_ker)⟩

private lemma prod_X_sub_C_roots_list_real (L : List ℝ) :
    (L.map (fun r : ℝ ↦ X - C r)).prod.roots = (L : Multiset ℝ) := by
  have hprod : (L.map (fun r : ℝ ↦ X - C r)).prod =
      ((L : Multiset ℝ).map (fun r : ℝ ↦ X - C r)).prod := by
    rw [Multiset.map_coe, Multiset.prod_coe]
  rw [hprod, roots_multiset_prod_X_sub_C]

private lemma roots_charpoly_real_of_roots_map_complex {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (LR : List ℝ)
    (hroots : (M.map (algebraMap ℝ ℂ)).charpoly.roots = (LR.map (algebraMap ℝ ℂ) : Multiset ℂ)) :
    M.charpoly.roots = (LR : Multiset ℝ) := by
  let q : ℝ[X] := (LR.map (fun r : ℝ ↦ X - C r)).prod
  have hq_map : q.map (algebraMap ℝ ℂ) =
      ((LR.map (algebraMap ℝ ℂ) : Multiset ℂ).map (fun z : ℂ ↦ X - C z)).prod := by
    dsimp only [q]
    clear hroots
    induction LR with
    | nil => simp
    | cons r LR ih =>
      rw [List.map_cons, List.prod_cons, Polynomial.map_mul, ih]
      simp
  have hM_splits : (M.charpoly.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  have hM_monic : (M.charpoly.map (algebraMap ℝ ℂ)).Monic :=
    (M.charpoly_monic).map (algebraMap ℝ ℂ)
  have hM_eq : M.charpoly.map (algebraMap ℝ ℂ) = q.map (algebraMap ℝ ℂ) := by
    rw [hM_splits.eq_prod_roots_of_monic hM_monic, ← Matrix.charpoly_map, hroots, hq_map]
  have hq : M.charpoly = q :=
    Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective hM_eq
  rw [hq]
  exact prod_X_sub_C_roots_list_real LR

/-- Any list decomposition of the complex roots of `M.charpoly` into `LC` conjugate pairs and
`LR` real roots satisfies `2 * LC.length + LR.length = n`. -/
theorem two_mul_length_add_length_eq_of_roots_charpoly_eq {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {LC : List (ℝ × ℝ)} {LR : List ℝ}
    (hroots : (M.map (algebraMap ℝ ℂ)).charpoly.roots =
      (LC.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
        (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) +
      (LR.map (algebraMap ℝ ℂ) : Multiset ℂ)) :
    2 * LC.length + LR.length = n := by
  have hcard := congrArg Multiset.card hroots
  have hsplits : (M.map (algebraMap ℝ ℂ)).charpoly.Splits := IsAlgClosed.splits _
  rw [← hsplits.natDegree_eq_card_roots, charpoly_natDegree_eq_dim, Fintype.card_fin] at hcard
  have hflat : (LC.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
      (p.1 : ℂ) - (p.2 : ℂ) * Complex.I])).length = 2 * LC.length := by
    induction LC with
    | nil => simp
    | cons p LC' ih => simp [List.flatMap_cons]; omega
  rw [Multiset.card_add, Multiset.coe_card, Multiset.coe_card, hflat, List.length_map] at hcard
  exact hcard.symm

private lemma exists_conjugate_pair_lists_poly (p : ℝ[X]) :
    ∃ (LC : List (ℝ × ℝ)) (LR : List ℝ),
      (∀ q ∈ LC, 0 < q.2) ∧
      (p.map (algebraMap ℝ ℂ)).roots =
        (LC.flatMap (fun q ↦ [(q.1 : ℂ) + (q.2 : ℂ) * Complex.I,
          (q.1 : ℂ) - (q.2 : ℂ) * Complex.I]) : Multiset ℂ) +
        (LR.map (algebraMap ℝ ℂ) : Multiset ℂ) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨[], [], by simp, by simp⟩
  by_cases hr : ∃ r : ℝ, p.IsRoot r
  · obtain ⟨r, hr⟩ := hr
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hr
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul hp
    have hdeg_lt : q.natDegree < d := by
      rw [← hn, natDegree_mul (X_sub_C_ne_zero r) hq_ne, natDegree_X_sub_C]
      omega
    obtain ⟨LC, LR, hLC, hq_roots⟩ := ih q.natDegree hdeg_lt q rfl
    refine ⟨LC, r :: LR, hLC, ?_⟩
    have hmap : ((X - C r) * q).map (algebraMap ℝ ℂ) =
        (X - C (algebraMap ℝ ℂ r)) * q.map (algebraMap ℝ ℂ) := by
      simp
    rw [hmap, roots_mul (by rw [← hmap]; exact Polynomial.map_ne_zero hp), roots_X_sub_C,
      hq_roots, List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]
    abel
  by_cases hz : ∃ z : ℂ, aeval z p = 0
  · obtain ⟨z, hz⟩ := hz
    have him : z.im ≠ 0 := by
      intro him
      refine hr ⟨z.re, ?_⟩
      have hz_eq : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
      rw [← hz_eq, ← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval] at hz
      simpa using hz
    obtain ⟨q, rfl⟩ := quadratic_dvd_of_aeval_eq_zero_im_ne_zero p hz him
    set Q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
    have hQ_ne : Q ≠ 0 := left_ne_zero_of_mul hp
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul hp
    have hQ_roots : (Q.map (algebraMap ℝ ℂ)).roots = {starRingEnd ℂ z, z} :=
      aroots_quadratic_eq_conj_pair z
    have hQ_deg : Q.natDegree = 2 := by
      have hsp : (Q.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
      have hd := hsp.natDegree_eq_card_roots
      rw [Polynomial.natDegree_map, hQ_roots] at hd
      simpa using hd
    have hdeg_lt : q.natDegree < d := by
      rw [← hn, natDegree_mul hQ_ne hq_ne, hQ_deg]
      omega
    obtain ⟨LC, LR, hLC, hq_roots⟩ := ih q.natDegree hdeg_lt q rfl
    let a : ℝ := z.re
    let b : ℝ := |z.im|
    have hb_pos : 0 < b := abs_pos.mpr him
    have hpair : ({starRingEnd ℂ z, z} : Multiset ℂ) =
        ([(a : ℂ) + (b : ℂ) * Complex.I, (a : ℂ) - (b : ℂ) * Complex.I] : Multiset ℂ) := by
      by_cases hsign : 0 ≤ z.im
      · have hb : b = z.im := abs_of_nonneg hsign
        have hz1 : z = (a : ℂ) + (b : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [a, hb]
        have hz2 : starRingEnd ℂ z = (a : ℂ) - (b : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [a, hb]
        rw [hz2, hz1, Multiset.pair_comm, Multiset.insert_eq_cons]
        rfl
      · push Not at hsign
        have hb : b = -z.im := abs_of_neg hsign
        have hz1 : z = (a : ℂ) - (b : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [a, hb]
        have hz2 : starRingEnd ℂ z = (a : ℂ) + (b : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [a, hb]
        rw [hz2, hz1, Multiset.insert_eq_cons]
        rfl
    refine ⟨(a, b) :: LC, LR, ?_, ?_⟩
    · intro p' hp'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact hb_pos
      · exact hLC p' hp'
    · have hmul_ne : (Q.map (algebraMap ℝ ℂ)) * (q.map (algebraMap ℝ ℂ)) ≠ 0 := by
        rw [← Polynomial.map_mul]; exact Polynomial.map_ne_zero hp
      rw [Polynomial.map_mul, roots_mul hmul_ne,
        hQ_roots, hpair, hq_roots, List.flatMap_cons, ← Multiset.coe_add, add_assoc]
  · refine ⟨[], [], by simp, ?_⟩
    simp only [List.flatMap_nil, List.map_nil, Multiset.coe_nil, add_zero]
    exact Multiset.eq_zero_of_forall_notMem fun z hz' ↦
      hz ⟨z, by simpa [Polynomial.mem_roots (Polynomial.map_ne_zero hp)] using hz'⟩

/-- Every real square matrix `M` admits a decomposition of the complex roots of its
characteristic polynomial into conjugate pairs `a ± b * I` (`0 < b`) and real roots `r`. -/
theorem exists_conjugate_pair_lists_roots_charpoly_complex {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (LC : List (ℝ × ℝ)) (LR : List ℝ),
      (∀ p ∈ LC, 0 < p.2) ∧
      (M.map (algebraMap ℝ ℂ)).charpoly.roots =
        (LC.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
          (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) +
        (LR.map (algebraMap ℝ ℂ) : Multiset ℂ) := by
  simpa only [← Complex.coe_algebraMap, Matrix.charpoly_map] using
    exists_conjugate_pair_lists_poly M.charpoly

private lemma orthogonal_conj_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i k : Fin n) :
    let Q := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b.toBasis
    (Qᵀ * M * Q) i k = ⟪b i, M.toEuclideanLin (b k)⟫_ℝ := by
  intro Q
  have hQ_apply (p q : Fin n) : Q p q = (b q).ofLp p := by simp [Q, Module.Basis.toMatrix_apply]
  rw [Matrix.mul_assoc, Matrix.mul_apply, PiLp.inner_apply, Finset.sum_congr rfl]
  intro p _
  rw [transpose_apply, hQ_apply, RCLike.inner_apply, conj_trivial]
  have hcol : (M * Q) p k = (M *ᵥ (b k).ofLp) p := by
    rw [Matrix.mul_apply]
    simp [mulVec, dotProduct, hQ_apply]
  rw [hcol, mul_comm]
  rfl

private lemma reindex_fromBlocks_one_mem_orthogonalGroup {n d : ℕ}
    (e : Fin 2 ⊕ Fin d ≃ Fin n) {Q₂ : Matrix (Fin d) (Fin d) ℝ}
    (hQ₂ : Q₂ ∈ orthogonalGroup (Fin d) ℝ) :
    reindex e e (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q₂) ∈
      orthogonalGroup (Fin n) ℝ := by
  let Q_ext := reindex e e (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q₂)
  have hQ_ext_t : Q_extᵀ =
      reindex e e (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q₂ᵀ) := by
    ext i j
    rcases hi : e.symm i with a | a <;> rcases hj : e.symm j with b | b <;>
      simp [Q_ext, hi, hj, Matrix.one_apply, eq_comm]
  rw [mem_orthogonalGroup_iff, hQ_ext_t]
  have hQ₂_ort : Q₂ * Q₂ᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ₂
  change (Matrix.reindexRingEquiv ℝ e) (fromBlocks 1 0 0 Q₂) *
      (Matrix.reindexRingEquiv ℝ e) (fromBlocks 1 0 0 Q₂ᵀ) = 1
  rw [← map_mul, fromBlocks_multiply]
  simp [hQ₂_ort, fromBlocks_one]

private lemma real_schur_step_two {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {a b : ℝ} (hb : 0 < b)
    (hmem : (a : ℂ) + (b : ℂ) * Complex.I ∈ (M.map (algebraMap ℝ ℂ)).charpoly.roots) :
    ∃ (hn2 : 2 ≤ n) (Q₁ : Matrix (Fin n) (Fin n) ℝ),
      Q₁ ∈ orthogonalGroup (Fin n) ℝ ∧
      let B₁ := Q₁ᵀ * M * Q₁
      let B₀ : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun u v : Fin 2 ↦ B₁ ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
      (∀ (i : Fin n) (u : Fin 2), 2 ≤ i.val → B₁ i ⟨u.val, by omega⟩ = 0) ∧
      IsSimilar B₀ (realModalBlock a b) ∧
      B₀.charpoly = (X - C a) ^ 2 + C (b ^ 2) := by
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hz_eval : (M.map (algebraMap ℝ ℂ)).charpoly.eval z = 0 := isRoot_of_mem_roots hmem
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_ker_of_eval_charpoly_complex hz_eval
  let x : Fin n → ℝ := fun k ↦ (v k).re
  let y : Fin n → ℝ := fun k ↦ (v k).im
  have hMx : M *ᵥ x = a • x - b • y := by
    ext k
    have hk := congrFun hv_eig k
    have hre := congrArg Complex.re hk
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, z, Complex.re_sum, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hre
    simpa [mulVec, dotProduct, x, y, sub_eq_add_neg] using hre
  have hMy : M *ᵥ y = b • x + a • y := by
    ext k
    have hk := congrFun hv_eig k
    have him := congrArg Complex.im hk
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, z, Complex.im_sum, Complex.add_im, Complex.mul_im, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, add_zero, sub_zero] at him
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, y]
    ring_nf at him ⊢
    exact him
  have hxy_zero : x = 0 → y = 0 → False := by
    intro hx0 hy0
    apply hv_ne
    ext k
    exact Complex.ext (congrFun hx0 k) (congrFun hy0 k)
  have hlin : ∀ c₁ c₂ : ℝ, c₁ • x + c₂ • y = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hcomb
    have hMcomb : M *ᵥ (c₁ • x + c₂ • y) = 0 := by rw [hcomb, mulVec_zero]
    rw [mulVec_add, mulVec_smul, mulVec_smul, hMx, hMy] at hMcomb
    have hcomb2 : c₂ • x - c₁ • y = 0 := by
      have hrearr : a • (c₁ • x + c₂ • y) + b • (c₂ • x - c₁ • y) = 0 := by
        calc a • (c₁ • x + c₂ • y) + b • (c₂ • x - c₁ • y)
            = c₁ • (a • x - b • y) + c₂ • (b • x + a • y) := by module
          _ = 0 := hMcomb
      rw [hcomb, smul_zero, zero_add, smul_eq_zero] at hrearr
      exact hrearr.resolve_left hb.ne'
    have hsq_x : (c₁ ^ 2 + c₂ ^ 2) • x = 0 := by
      calc (c₁ ^ 2 + c₂ ^ 2) • x
          = c₁ • (c₁ • x + c₂ • y) + c₂ • (c₂ • x - c₁ • y) := by module
        _ = 0 := by rw [hcomb, hcomb2, smul_zero, smul_zero, add_zero]
    have hsq_y : (c₁ ^ 2 + c₂ ^ 2) • y = 0 := by
      calc (c₁ ^ 2 + c₂ ^ 2) • y
          = c₂ • (c₁ • x + c₂ • y) - c₁ • (c₂ • x - c₁ • y) := by module
        _ = 0 := by rw [hcomb, hcomb2, smul_zero, smul_zero, sub_zero]
    have hsum0 : c₁ ^ 2 + c₂ ^ 2 = 0 := by
      by_contra hne
      exact hxy_zero ((smul_eq_zero.mp hsq_x).resolve_left hne)
        ((smul_eq_zero.mp hsq_y).resolve_left hne)
    exact ⟨by nlinarith [sq_nonneg c₁, sq_nonneg c₂], by nlinarith [sq_nonneg c₁, sq_nonneg c₂]⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl
    · exact hxy_zero (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i)
    · have hdep : y 0 • x + (-x 0) • y = 0 := by
        ext i; rw [Fin.eq_zero i]; simp; ring
      obtain ⟨hy0, hx0⟩ := hlin (y 0) (-x 0) hdep
      exact hxy_zero (funext fun i ↦ by rw [Fin.eq_zero i]; simp only [Pi.zero_apply]; linarith)
        (funext fun i ↦ by rw [Fin.eq_zero i]; exact hy0)
  let ux : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let uy : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hy0 : y = 0 := by
      have h0 : M *ᵥ x = 0 := by rw [hx0, mulVec_zero]
      rw [hMx, hx0, smul_zero, zero_sub, neg_eq_zero, smul_eq_zero] at h0
      exact h0.resolve_left hb.ne'
    exact hxy_zero hx0 hy0
  have hux_ne : ux ≠ 0 := fun h ↦ hx_ne (congrArg WithLp.ofLp h)
  have hux_norm_ne : ‖ux‖ ≠ 0 := norm_ne_zero_iff.mpr hux_ne
  let q₀ : EuclideanSpace ℝ (Fin n) := ‖ux‖⁻¹ • ux
  have hq₀_norm : ‖q₀‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hux_norm_ne]
  let c₀ : ℝ := ⟪q₀, uy⟫_ℝ
  let w : EuclideanSpace ℝ (Fin n) := uy - c₀ • q₀
  have hw_ne : w ≠ 0 := by
    intro hw0
    have huy : uy = (c₀ * ‖ux‖⁻¹) • ux := by
      have : uy = c₀ • q₀ := sub_eq_zero.mp hw0
      rw [this, mul_smul]
    have hdep : (c₀ * ‖ux‖⁻¹) • x + (-1 : ℝ) • y = 0 := by
      have hlp := congrArg WithLp.ofLp huy
      ext k
      have hk := congrFun hlp k
      change y k = (c₀ * ‖ux‖⁻¹) * x k at hk
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      linarith
    have hcontra := (hlin (c₀ * ‖ux‖⁻¹) (-1) hdep).2
    norm_num at hcontra
  have hw_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  let q₁ : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hq₁_norm : ‖q₁‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hw_norm_ne]
  have hq₀_q₁ : ⟪q₀, q₁⟫_ℝ = 0 := by
    dsimp only [q₁, w, c₀]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hq₀_norm, one_pow, mul_one, sub_self, mul_zero]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simp [i₀, i₁] at h
  let v_init : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ if i = i₀ then q₀ else if i = i₁ then q₁ else 0
  let s : Set (Fin n) := {i₀, i₁}
  have horth : Orthonormal ℝ (s.domRestrict v_init) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [v_init, hq₀_norm]
    · simp [v_init, hi₀₁, hi₀₁.symm, hq₀_q₁, Subtype.ext_iff]
    · rw [real_inner_comm]
      simp [v_init, hi₀₁.symm, hq₀_q₁, Subtype.ext_iff]
    · simp [v_init, hi₀₁.symm, hq₁_norm]
  obtain ⟨b_onb, hb_onb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hb₀ : b_onb i₀ = q₀ := by
    have := hb_onb i₀ (Set.mem_insert i₀ {i₁})
    simpa [v_init] using this
  have hb₁ : b_onb i₁ = q₁ := by
    have := hb_onb i₁ (Set.mem_insert_of_mem i₀ (Set.mem_singleton i₁))
    simpa [v_init, hi₀₁.symm] using this
  let Q₁ : Matrix (Fin n) (Fin n) ℝ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b_onb.toBasis
  have hQ₁ : Q₁ ∈ orthogonalGroup (Fin n) ℝ := by
    have hU :=
      (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary b_onb
    rw [mem_orthogonalGroup_iff]
    simpa [Q₁, mem_unitaryGroup_iff, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hU
  let B₁ : Matrix (Fin n) (Fin n) ℝ := Q₁ᵀ * M * Q₁
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun u v : Fin 2 ↦ B₁ ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
  have hux_eq : ux = ‖ux‖ • b_onb i₀ + (0 : ℝ) • b_onb i₁ := by
    rw [hb₀, zero_smul, add_zero, show q₀ = ‖ux‖⁻¹ • ux from rfl, smul_smul,
      mul_inv_cancel₀ hux_norm_ne, one_smul]
  have huy_eq : uy = c₀ • b_onb i₀ + ‖w‖ • b_onb i₁ := by
    have hq₁_mul : ‖w‖ • q₁ = w := by
      dsimp only [q₁]
      rw [smul_smul, mul_inv_cancel₀ hw_norm_ne, one_smul]
    rw [hb₀, hb₁, hq₁_mul]
    dsimp only [w]
    abel
  have hMux : M.toEuclideanLin ux = a • ux - b • uy := WithLp.ofLp_injective 2 <| by
    simpa [ux, uy, toEuclideanLin, toLpLin_apply] using hMx
  have hMuy : M.toEuclideanLin uy = b • ux + a • uy := WithLp.ofLp_injective 2 <| by
    simpa [ux, uy, toEuclideanLin, toLpLin_apply] using hMy
  have hMq₀ : M.toEuclideanLin (b_onb i₀) =
      (‖ux‖⁻¹ * a) • ux + (-(‖ux‖⁻¹ * b)) • uy := by
    rw [hb₀]
    change M.toEuclideanLin (‖ux‖⁻¹ • ux) = _
    rw [map_smul, hMux, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  have hMq₁ : M.toEuclideanLin (b_onb i₁) =
      (‖w‖⁻¹ * (b - c₀ * (‖ux‖⁻¹ * a))) • ux +
        (‖w‖⁻¹ * (a + c₀ * (‖ux‖⁻¹ * b))) • uy := by
    rw [hb₁]
    change M.toEuclideanLin (‖w‖⁻¹ • (uy - c₀ • q₀)) = _
    rw [map_smul, map_sub, map_smul, ← hb₀, hMuy, hMq₀]
    module
  let e₂ : Fin 2 → EuclideanSpace ℝ (Fin n) := fun u ↦ b_onb ⟨u.val, by omega⟩
  have he₂_orth : ∀ u w' : Fin 2, ⟪e₂ u, e₂ w'⟫_ℝ = if u = w' then 1 else 0 := by
    intro u w'
    by_cases huw : u = w'
    · subst huw; simp [e₂, b_onb.orthonormal.1]
    · have hne : (⟨u.val, by omega⟩ : Fin n) ≠ ⟨w'.val, by omega⟩ := fun h ↦
        huw (Fin.ext (Fin.mk.inj h))
      simp [e₂, huw, b_onb.orthonormal.2 hne]
  let f₂ : Fin 2 → EuclideanSpace ℝ (Fin n) := ![ux, uy]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![‖ux‖, c₀], ![0, ‖w‖]]
  have hf₂_eq : ∀ v' : Fin 2, f₂ v' = ∑ w' : Fin 2, S w' v' • e₂ w' := by
    intro v'
    fin_cases v'
    · simp only [Fin.zero_eta, f₂, Matrix.cons_val_zero, Fin.sum_univ_two, S, Matrix.of_apply,
        Matrix.cons_val_one, e₂]
      exact hux_eq
    · simp only [Fin.mk_one, f₂, Matrix.cons_val_one, Fin.sum_univ_two, S,
        Matrix.of_apply, Matrix.cons_val_zero, e₂]
      exact huy_eq
  have hMf₂ : ∀ v' : Fin 2,
      M.toEuclideanLin (f₂ v') = ∑ k : Fin 2, realModalBlock a b k v' • f₂ k := by
    intro v'
    fin_cases v'
    · simp only [Fin.zero_eta, f₂, Matrix.cons_val_zero, Fin.sum_univ_two, realModalBlock_apply,
        Matrix.cons_val_one, hMux, sub_eq_add_neg, neg_smul]
    · simp only [Fin.mk_one, f₂, Matrix.cons_val_one, Fin.sum_univ_two,
        realModalBlock_apply, Matrix.cons_val_zero, hMuy]
  have hB₀S : B₀ * S = S * realModalBlock a b := by
    ext u v'
    have h1 : ⟪e₂ u, M.toEuclideanLin (f₂ v')⟫_ℝ = (B₀ * S) u v' := by
      rw [hf₂_eq v', map_sum, inner_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [map_smul, inner_smul_right, mul_comm (S w' v')]
      congr 1
      exact (orthogonal_conj_apply M b_onb ⟨u.val, by omega⟩ ⟨w'.val, by omega⟩).symm
    have h2 : ⟪e₂ u, M.toEuclideanLin (f₂ v')⟫_ℝ = (S * realModalBlock a b) u v' := by
      rw [hMf₂ v', inner_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, hf₂_eq k, inner_sum]
      have hsum : (∑ w' : Fin 2, S w' k * ⟪e₂ u, e₂ w'⟫_ℝ) = S u k := by
        rw [Finset.sum_eq_single u]
        · simp only [he₂_orth u u, ↓reduceIte, mul_one]
        · intro w' _ hw'
          rw [he₂_orth u w', ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hw'), mul_zero]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ u))
      simp_rw [inner_smul_right]
      rw [hsum, mul_comm (realModalBlock a b k v')]
    exact h1.symm.trans h2
  have hS_det : IsUnit S.det := by
    rw [Matrix.det_fin_two]
    simp only [S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero, isUnit_iff_ne_zero]
    exact mul_ne_zero hux_norm_ne hw_norm_ne
  have hsim_B₀ : IsSimilar B₀ (realModalBlock a b) :=
    isSimilar_of_mul_eq_mul_of_isUnit_det hS_det hB₀S
  refine ⟨hn2, Q₁, hQ₁, ?_, hsim_B₀, hsim_B₀.charpoly_eq.trans (charpoly_realModalBlock a b)⟩
  intro i u hi2
  change B₁ i ⟨u.val, by omega⟩ = 0
  have hB₁_ik : B₁ i ⟨u.val, by omega⟩ =
      ⟪b_onb i, M.toEuclideanLin (b_onb ⟨u.val, by omega⟩)⟫_ℝ :=
    orthogonal_conj_apply M b_onb i ⟨u.val, by omega⟩
  rw [hB₁_ik]
  have hi_ne₀ : i ≠ i₀ := fun h ↦ by subst h; simp [i₀] at hi2
  have hi_ne₁ : i ≠ i₁ := fun h ↦ by subst h; simp [i₁] at hi2
  have horth_ux : ⟪b_onb i, ux⟫_ℝ = 0 := by
    rw [hux_eq, inner_add_right, inner_smul_right, inner_smul_right,
      b_onb.orthonormal.2 hi_ne₀, b_onb.orthonormal.2 hi_ne₁]
    simp
  have horth_uy : ⟪b_onb i, uy⟫_ℝ = 0 := by
    rw [huy_eq, inner_add_right, inner_smul_right, inner_smul_right,
      b_onb.orthonormal.2 hi_ne₀, b_onb.orthonormal.2 hi_ne₁]
    simp
  fin_cases u
  · change ⟪b_onb i, M.toEuclideanLin (b_onb i₀)⟫_ℝ = 0
    rw [hMq₀, inner_add_right, inner_smul_right, inner_smul_right, horth_ux, horth_uy]
    simp
  · change ⟪b_onb i, M.toEuclideanLin (b_onb i₁)⟫_ℝ = 0
    rw [hMq₁, inner_add_right, inner_smul_right, inner_smul_right, horth_ux, horth_uy]
    simp

private lemma complex_quadratic_factor (a b : ℝ) :
    (((X - C a) ^ 2 + C (b ^ 2) : ℝ[X]).map (algebraMap ℝ ℂ)) =
      (X - C ((a : ℂ) + (b : ℂ) * Complex.I)) * (X - C ((a : ℂ) - (b : ℂ) * Complex.I)) := by
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Complex.coe_algebraMap]
  push_cast
  have h1 : (X - C (a : ℂ)) ^ 2 + C ((b : ℂ) ^ 2) =
      X ^ 2 - C (2 * (a : ℂ)) * X + C ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have h2 : (X - C ((a : ℂ) + (b : ℂ) * Complex.I)) * (X - C ((a : ℂ) - (b : ℂ) * Complex.I)) =
      X ^ 2 - (C ((a : ℂ) + (b : ℂ) * Complex.I) + C ((a : ℂ) - (b : ℂ) * Complex.I)) * X +
        C (((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) - (b : ℂ) * Complex.I)) := by
    rw [map_mul]
    ring
  rw [h1, h2, ← map_add]
  congr 2
  · congr 1; ring_nf
  · refine Eq.symm ?_
    calc ((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) - (b : ℂ) * Complex.I)
        = (a : ℂ) ^ 2 - (b : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by rw [Complex.I_sq]; ring

private lemma submatrix_conj_fromBlocks_one {n d : ℕ} (e : Fin 2 ⊕ Fin d ≃ Fin n)
    {B₁ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {M₁ Q₂ : Matrix (Fin d) (Fin d) ℝ}
    (hB₁_sub : B₁.submatrix e e =
      fromBlocks B₀ (B₁.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) 0 M₁) :
    let Q_ext : Matrix (Fin n) (Fin n) ℝ :=
      reindex e e (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q₂)
    (Q_extᵀ * B₁ * Q_ext).submatrix e e =
      fromBlocks B₀ (B₁.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) * Q₂) 0 (Q₂ᵀ * M₁ * Q₂) := by
  intro Q_ext
  have hQ_ext_t : Q_extᵀ =
      reindex e e (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q₂ᵀ) := by
    ext i j
    rcases hi : e.symm i with u | u <;> rcases hj : e.symm j with v | v <;>
      simp [Q_ext, hi, hj, Matrix.one_apply, eq_comm]
  have hconj : (Q_extᵀ * B₁ * Q_ext).submatrix e e =
      Q_extᵀ.submatrix e e * B₁.submatrix e e * Q_ext.submatrix e e := by
    change (Matrix.reindexRingEquiv ℝ e.symm) (Q_extᵀ * B₁ * Q_ext) = _
    rw [map_mul, map_mul]
    rfl
  have hQ_ext_sub : Q_ext.submatrix e e =
      fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q₂ := by ext i j; simp [Q_ext]
  have hQ_ext_t_sub : Q_extᵀ.submatrix e e =
      fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q₂ᵀ := by
    rw [hQ_ext_t]; ext i j; simp
  rw [hconj, hQ_ext_t_sub, hQ_ext_sub, hB₁_sub, fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- **Real Schur orthogonal block-triangularization** (Horn and Johnson, *Matrix Analysis*,
2nd ed., Theorem 2.3.4(b)): given `M : Matrix (Fin n) (Fin n) ℝ`, a list `LC` of complex
conjugate-pair parameters `(α, β)` with `0 < β`, and a list `LR` of real roots accounting for
the multiset of complex roots of `(M.map (algebraMap ℝ ℂ)).charpoly`, there exists an orthogonal
matrix `Q ∈ orthogonalGroup (Fin n) ℝ` such that `B := Qᵀ * M * Q` is block upper-triangular
with respect to `Matrix.realSchurBlockIndex`, its `t` leading `2 × 2` diagonal blocks are
similar to `Matrix.realModalBlock LC[i].1 LC[i].2` with characteristic polynomials
`(X - C LC[i].1) ^ 2 + C (LC[i].2 ^ 2)`, and its `m` trailing `1 × 1` diagonal entries equal
`LR[j]`. -/
theorem exists_mem_orthogonalGroup_realSchur {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (LC : List (ℝ × ℝ)) (hLC : ∀ p ∈ LC, 0 < p.2) (LR : List ℝ)
    (hroots : (M.map (algebraMap ℝ ℂ)).charpoly.roots =
      (LC.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
        (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) +
      (LR.map (algebraMap ℝ ℂ) : Multiset ℂ)) :
    let hlen : 2 * LC.length + LR.length = n :=
      two_mul_length_add_length_eq_of_roots_charpoly_eq hroots
    ∃ Q ∈ orthogonalGroup (Fin n) ℝ,
      let B := Qᵀ * M * Q
      B.BlockTriangular (realSchurBlockIndex n LC.length LR.length hlen) ∧
      (∀ i : Fin LC.length,
        IsSimilar (realSchurDiagBlock2 B LC.length LR.length hlen i)
          (realModalBlock LC[i.val].1 LC[i.val].2)) ∧
      (∀ i : Fin LC.length,
        (realSchurDiagBlock2 B LC.length LR.length hlen i).charpoly =
          (X - C LC[i.val].1) ^ 2 + C (LC[i.val].2 ^ 2)) ∧
      (∀ j : Fin LR.length,
        realSchurDiagEntry1 B LC.length LR.length hlen j = LR[j.val]) := by
  induction LC generalizing n M with
  | nil =>
    have hlen : 2 * ([] : List (ℝ × ℝ)).length + LR.length = n :=
      two_mul_length_add_length_eq_of_roots_charpoly_eq hroots
    have hroots' : (M.map (algebraMap ℝ ℂ)).charpoly.roots =
        (LR.map (algebraMap ℝ ℂ) : Multiset ℂ) := by
      simpa using hroots
    have hreal : M.charpoly.roots = (LR : Multiset ℝ) :=
      roots_charpoly_real_of_roots_map_complex M LR hroots'
    obtain ⟨Q, hQ, htri, hdiag, _, _⟩ :=
      exists_mem_orthogonalGroup_block_isUpperTriangular_of_list_le_roots M (le_of_eq hreal.symm)
    refine ⟨Q, hQ, ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    · intro p q hpq
      have hlt : q.val < p.val := by
        simpa [realSchurBlockIndex] using hpq
      have hlen' : LR.length = n := by simpa using hlen
      exact (isLeadingBlockUpperTriangular_iff.mp htri) p q (by omega) hlt
    · intro j
      dsimp only [realSchurDiagEntry1]
      have hj : (2 * ([] : List (ℝ × ℝ)).length + j.val) < LR.length := by simp
      simpa using hdiag ⟨2 * ([] : List (ℝ × ℝ)).length + j.val, by omega⟩ hj
  | cons p LC' ih =>
    rcases p with ⟨a, b⟩
    have hlen : 2 * ((a, b) :: LC').length + LR.length = n :=
      two_mul_length_add_length_eq_of_roots_charpoly_eq hroots
    have hb : 0 < b := hLC (a, b) (List.mem_cons_self ..)
    have hLC' : ∀ q ∈ LC', 0 < q.2 := fun q hq ↦ hLC q (List.mem_cons_of_mem _ hq)
    have hmem : (a : ℂ) + (b : ℂ) * Complex.I ∈ (M.map (algebraMap ℝ ℂ)).charpoly.roots := by
      rw [hroots]
      simp [List.flatMap_cons]
    obtain ⟨hn2, Q₁, hQ₁, hB₁_zero, hB₀_sim, hB₀_char⟩ := real_schur_step_two M hb hmem
    let B₁ : Matrix (Fin n) (Fin n) ℝ := Q₁ᵀ * M * Q₁
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun u v : Fin 2 ↦ B₁ ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
    have hB₀_char' : B₀.charpoly = (X - C a) ^ 2 + C (b ^ 2) := hB₀_char
    let d : ℕ := 2 * LC'.length + LR.length
    have h2d : 2 + d = n := by dsimp only [d]; simp at hlen; omega
    let e : Fin 2 ⊕ Fin d ≃ Fin n := finSumFinEquiv.trans (finCongr h2d)
    have he_inl (u : Fin 2) : e (Sum.inl u) = ⟨u.val, by omega⟩ := by
      ext; simp [e, finSumFinEquiv_apply_left]
    have he_inr (r : Fin d) : e (Sum.inr r) = ⟨2 + r.val, by omega⟩ := by
      ext; simp [e, finSumFinEquiv_apply_right]
    let M₁ : Matrix (Fin d) (Fin d) ℝ := B₁.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
    have hB₁_sub : B₁.submatrix e e =
        fromBlocks B₀ (B₁.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) 0 M₁ := by
      ext (u | r) (v | s)
      · simp [B₀, he_inl]
      · simp [he_inl, he_inr]
      · simp only [submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
        rw [he_inr, he_inl]
        exact hB₁_zero ⟨2 + r.val, by omega⟩ v (by dsimp; omega)
      · simp [M₁]
    have hM_char : M.charpoly = B₀.charpoly * M₁.charpoly := by
      rw [← charpoly_conj_orthogonal hQ₁ M]
      change B₁.charpoly = _
      rw [← Matrix.charpoly_reindex e.symm B₁]
      change (B₁.submatrix e e).charpoly = _
      rw [hB₁_sub, charpoly_fromBlocks_zero₂₁]
    have hM₁_roots : (M₁.map (algebraMap ℝ ℂ)).charpoly.roots =
        (LC'.flatMap (fun q ↦ [(q.1 : ℂ) + (q.2 : ℂ) * Complex.I,
          (q.1 : ℂ) - (q.2 : ℂ) * Complex.I]) : Multiset ℂ) +
        (LR.map (algebraMap ℝ ℂ) : Multiset ℂ) := by
      have hmap_char : (M.map (algebraMap ℝ ℂ)).charpoly =
          (X - C ((a : ℂ) + (b : ℂ) * Complex.I)) * (X - C ((a : ℂ) - (b : ℂ) * Complex.I)) *
            (M₁.map (algebraMap ℝ ℂ)).charpoly := by
        rw [Matrix.charpoly_map, hM_char, Polynomial.map_mul, hB₀_char',
          complex_quadratic_factor a b, ← Matrix.charpoly_map]
      have hroots_eq : (M.map (algebraMap ℝ ℂ)).charpoly.roots =
          ((a : ℂ) + (b : ℂ) * Complex.I) ::ₘ ((a : ℂ) - (b : ℂ) * Complex.I) ::ₘ
            (M₁.map (algebraMap ℝ ℂ)).charpoly.roots := by
        have hne1 : (X - C ((a : ℂ) + (b : ℂ) * Complex.I)) *
            (X - C ((a : ℂ) - (b : ℂ) * Complex.I)) ≠ 0 :=
          mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
        have hne2 : (M₁.map (algebraMap ℝ ℂ)).charpoly ≠ 0 :=
          (M₁.map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero
        rw [hmap_char, roots_mul (mul_ne_zero hne1 hne2), roots_mul hne1, roots_X_sub_C,
          roots_X_sub_C]
        simp only [Multiset.singleton_add, Multiset.cons_add]
      rw [hroots, List.flatMap_cons, List.cons_append, List.singleton_append] at hroots_eq
      dsimp only at hroots_eq
      simp only [← Multiset.cons_coe, Multiset.cons_add] at hroots_eq
      exact ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hroots_eq)).symm
    obtain ⟨Q₂, hQ₂, hB₂_tri, hB₂_sim, hB₂_char, hB₂_diag⟩ := ih M₁ hLC' hM₁_roots
    let hlen' : 2 * LC'.length + LR.length = d := rfl
    let Q_ext : Matrix (Fin n) (Fin n) ℝ :=
      reindex e e (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q₂)
    have hQ_ext : Q_ext ∈ orthogonalGroup (Fin n) ℝ :=
      reindex_fromBlocks_one_mem_orthogonalGroup e hQ₂
    let B : Matrix (Fin n) (Fin n) ℝ := (Q₁ * Q_ext)ᵀ * M * (Q₁ * Q_ext)
    have hB_eq : B = Q_extᵀ * B₁ * Q_ext := by
      simp only [B, B₁, transpose_mul, Matrix.mul_assoc]
    have hB_sub : B.submatrix e e =
        fromBlocks B₀ (B₁.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) * Q₂) 0 (Q₂ᵀ * M₁ * Q₂) := by
      rw [hB_eq]
      exact submatrix_conj_fromBlocks_one e hB₁_sub
    have hB_inr_inl (r : Fin d) (u : Fin 2) : B (e (Sum.inr r)) (e (Sum.inl u)) = 0 := by
      simpa using congrFun (congrFun hB_sub (Sum.inr r)) (Sum.inl u)
    have hB_inr_inr (r s : Fin d) : B (e (Sum.inr r)) (e (Sum.inr s)) = (Q₂ᵀ * M₁ * Q₂) r s := by
      simpa using congrFun (congrFun hB_sub (Sum.inr r)) (Sum.inr s)
    refine ⟨Q₁ * Q_ext, Submonoid.mul_mem _ hQ₁ hQ_ext, ?_, ?_, ?_, ?_⟩
    · intro p q hpq
      change B p q = 0
      by_cases hq2 : q.val < 2
      · have hq_idx : (realSchurBlockIndex n ((a, b) :: LC').length LR.length hlen q).val = 0 := by
          rw [realSchurBlockIndex_apply_of_lt _ _ _ _ q (by simp; omega)]
          dsimp; omega
        have hp_not_lt : ¬ p.val < 2 := by
          intro hp2
          have hp_idx :
              (realSchurBlockIndex n ((a, b) :: LC').length LR.length hlen p).val = 0 := by
            rw [realSchurBlockIndex_apply_of_lt _ _ _ _ p (by simp; omega)]
            dsimp; omega
          have hlt : (realSchurBlockIndex n ((a, b) :: LC').length LR.length hlen q).val <
              (realSchurBlockIndex n ((a, b) :: LC').length LR.length hlen p).val := hpq
          omega
        have hp_eq : p = e (Sum.inr ⟨p.val - 2, by omega⟩) := by
          rw [he_inr]; ext; dsimp; omega
        have hq_eq : q = e (Sum.inl ⟨q.val, hq2⟩) := by
          rw [he_inl]
        rw [hp_eq, hq_eq]
        exact hB_inr_inl _ _
      · have hp_not_lt : ¬ p.val < 2 := by
          intro hp2
          have hp_idx :
              (realSchurBlockIndex n ((a, b) :: LC').length LR.length hlen p).val = 0 := by
            rw [realSchurBlockIndex_apply_of_lt _ _ _ _ p (by simp; omega)]
            dsimp; omega
          have hlt : (realSchurBlockIndex n ((a, b) :: LC').length LR.length hlen q).val <
              (realSchurBlockIndex n ((a, b) :: LC').length LR.length hlen p).val := hpq
          omega
        let p' : Fin d := ⟨p.val - 2, by omega⟩
        let q' : Fin d := ⟨q.val - 2, by omega⟩
        have hp_eq : p = e (Sum.inr p') := by rw [he_inr]; ext; dsimp [p']; omega
        have hq_eq : q = e (Sum.inr q') := by rw [he_inr]; ext; dsimp [q']; omega
        have h_idx_shift (x : Fin n) (hx2 : ¬ x.val < 2) :
            (realSchurBlockIndex n ((a, b) :: LC').length LR.length hlen x).val =
              (realSchurBlockIndex d LC'.length LR.length hlen' ⟨x.val - 2, by omega⟩).val + 1 := by
          let x' : Fin d := ⟨x.val - 2, by omega⟩
          by_cases hlt : x'.val < 2 * LC'.length
          · rw [realSchurBlockIndex_apply_of_lt _ _ _ _ x (by simp; dsimp [x'] at hlt; omega),
              realSchurBlockIndex_apply_of_lt _ _ _ _ x' hlt]
            dsimp [x']; omega
          · rw [realSchurBlockIndex_apply_of_ge _ _ _ _ x (by simp; dsimp [x'] at hlt; omega),
              realSchurBlockIndex_apply_of_ge _ _ _ _ x' (not_lt.mp hlt)]
            dsimp [x']
            omega
        have hpq' : realSchurBlockIndex d LC'.length LR.length hlen' q' <
            realSchurBlockIndex d LC'.length LR.length hlen' p' := by
          have hp_step :
              (realSchurBlockIndex n ((a, b) :: LC').length LR.length hlen p).val =
                (realSchurBlockIndex d LC'.length LR.length hlen' p').val + 1 :=
            h_idx_shift p hp_not_lt
          have hq_step :
              (realSchurBlockIndex n ((a, b) :: LC').length LR.length hlen q).val =
                (realSchurBlockIndex d LC'.length LR.length hlen' q').val + 1 :=
            h_idx_shift q hq2
          rw [Fin.lt_def] at hpq ⊢
          omega
        rw [hp_eq, hq_eq, hB_inr_inr]
        exact hB₂_tri hpq'
    · intro i
      cases i using Fin.cases with
      | zero =>
        have hblk : realSchurDiagBlock2 B ((a, b) :: LC').length LR.length hlen 0 = B₀ := by
          ext u v
          have hu : (⟨2 * (0 : Fin ((a, b) :: LC').length).val + u.val, by omega⟩ : Fin n) =
              e (Sum.inl u) := by rw [he_inl]; ext; dsimp; omega
          have hv : (⟨2 * (0 : Fin ((a, b) :: LC').length).val + v.val, by omega⟩ : Fin n) =
              e (Sum.inl v) := by rw [he_inl]; ext; dsimp; omega
          simp only [realSchurDiagBlock2_apply, hu, hv]
          simpa using congrFun (congrFun hB_sub (Sum.inl u)) (Sum.inl v)
        change IsSimilar (realSchurDiagBlock2 B ((a, b) :: LC').length LR.length hlen 0)
          (realModalBlock a b)
        rw [hblk]
        exact hB₀_sim
      | succ i' =>
        have hblk : realSchurDiagBlock2 B ((a, b) :: LC').length LR.length hlen i'.succ =
            realSchurDiagBlock2 (Q₂ᵀ * M₁ * Q₂) LC'.length LR.length hlen' i' := by
          ext u v
          have hu : (⟨2 * i'.succ.val + u.val, by omega⟩ : Fin n) =
              e (Sum.inr ⟨2 * i'.val + u.val, by omega⟩) := by
            rw [he_inr]; ext; dsimp; omega
          have hv : (⟨2 * i'.succ.val + v.val, by omega⟩ : Fin n) =
              e (Sum.inr ⟨2 * i'.val + v.val, by omega⟩) := by
            rw [he_inr]; ext; dsimp; omega
          simp only [realSchurDiagBlock2_apply, hu, hv]
          simpa using congrFun (congrFun hB_sub (Sum.inr ⟨2 * i'.val + u.val, by omega⟩))
            (Sum.inr ⟨2 * i'.val + v.val, by omega⟩)
        change IsSimilar (realSchurDiagBlock2 B ((a, b) :: LC').length LR.length hlen i'.succ)
          (realModalBlock LC'[i'.val].1 LC'[i'.val].2)
        rw [hblk]
        exact hB₂_sim i'
    · intro i
      cases i using Fin.cases with
      | zero =>
        have hblk : realSchurDiagBlock2 B ((a, b) :: LC').length LR.length hlen 0 = B₀ := by
          ext u v
          have hu : (⟨2 * (0 : Fin ((a, b) :: LC').length).val + u.val, by omega⟩ : Fin n) =
              e (Sum.inl u) := by rw [he_inl]; ext; dsimp; omega
          have hv : (⟨2 * (0 : Fin ((a, b) :: LC').length).val + v.val, by omega⟩ : Fin n) =
              e (Sum.inl v) := by rw [he_inl]; ext; dsimp; omega
          simp only [realSchurDiagBlock2_apply, hu, hv]
          simpa using congrFun (congrFun hB_sub (Sum.inl u)) (Sum.inl v)
        change (realSchurDiagBlock2 B ((a, b) :: LC').length LR.length hlen 0).charpoly =
          (X - C a) ^ 2 + C (b ^ 2)
        rw [hblk]
        exact hB₀_char
      | succ i' =>
        have hblk : realSchurDiagBlock2 B ((a, b) :: LC').length LR.length hlen i'.succ =
            realSchurDiagBlock2 (Q₂ᵀ * M₁ * Q₂) LC'.length LR.length hlen' i' := by
          ext u v
          have hu : (⟨2 * i'.succ.val + u.val, by omega⟩ : Fin n) =
              e (Sum.inr ⟨2 * i'.val + u.val, by omega⟩) := by
            rw [he_inr]; ext; dsimp; omega
          have hv : (⟨2 * i'.succ.val + v.val, by omega⟩ : Fin n) =
              e (Sum.inr ⟨2 * i'.val + v.val, by omega⟩) := by
            rw [he_inr]; ext; dsimp; omega
          simp only [realSchurDiagBlock2_apply, hu, hv]
          simpa using congrFun (congrFun hB_sub (Sum.inr ⟨2 * i'.val + u.val, by omega⟩))
            (Sum.inr ⟨2 * i'.val + v.val, by omega⟩)
        change (realSchurDiagBlock2 B ((a, b) :: LC').length LR.length hlen i'.succ).charpoly =
          (X - C LC'[i'.val].1) ^ 2 + C (LC'[i'.val].2 ^ 2)
        rw [hblk]
        exact hB₂_char i'
    · intro j
      have hj : (⟨2 * ((a, b) :: LC').length + j.val, by omega⟩ : Fin n) =
          e (Sum.inr ⟨2 * LC'.length + j.val, by omega⟩) := by
        rw [he_inr]; ext; dsimp; omega
      change realSchurDiagEntry1 B ((a, b) :: LC').length LR.length hlen j = LR[j.val]
      simp only [realSchurDiagEntry1_def, hj]
      have hval := congrFun (congrFun hB_sub (Sum.inr ⟨2 * LC'.length + j.val, by omega⟩))
        (Sum.inr ⟨2 * LC'.length + j.val, by omega⟩)
      simp only [submatrix_apply, fromBlocks_apply₂₂] at hval
      rw [hval]
      exact hB₂_diag j

/-- **Unconditional Real Schur Theorem**: every real `n × n` matrix `M` admits a conjugate-pair
list `LC` (`0 < p.2` for all `p ∈ LC`), a real-root list `LR`, and an orthogonal matrix
`Q ∈ orthogonalGroup (Fin n) ℝ` putting `B := Qᵀ * M * Q` into block real Schur form. -/
theorem exists_mem_orthogonalGroup_realSchur_of_matrix {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (LC : List (ℝ × ℝ)) (LR : List ℝ) (hlen : 2 * LC.length + LR.length = n)
      (Q : Matrix (Fin n) (Fin n) ℝ),
      (∀ p ∈ LC, 0 < p.2) ∧
      (M.map (algebraMap ℝ ℂ)).charpoly.roots =
        (LC.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
          (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) +
        (LR.map (algebraMap ℝ ℂ) : Multiset ℂ) ∧
      Q ∈ orthogonalGroup (Fin n) ℝ ∧
      let B := Qᵀ * M * Q
      B.BlockTriangular (realSchurBlockIndex n LC.length LR.length hlen) ∧
      (∀ i : Fin LC.length,
        IsSimilar (realSchurDiagBlock2 B LC.length LR.length hlen i)
          (realModalBlock LC[i.val].1 LC[i.val].2)) ∧
      (∀ i : Fin LC.length,
        (realSchurDiagBlock2 B LC.length LR.length hlen i).charpoly =
          (X - C LC[i.val].1) ^ 2 + C (LC[i.val].2 ^ 2)) ∧
      (∀ j : Fin LR.length,
        realSchurDiagEntry1 B LC.length LR.length hlen j = LR[j.val]) := by
  obtain ⟨LC, LR, hLC, hroots⟩ := exists_conjugate_pair_lists_roots_charpoly_complex M
  have hlen : 2 * LC.length + LR.length = n :=
    two_mul_length_add_length_eq_of_roots_charpoly_eq hroots
  obtain ⟨Q, hQ, htri, hsim, hchar, hdiag⟩ :=
    exists_mem_orthogonalGroup_realSchur M LC hLC LR hroots
  exact ⟨LC, LR, hlen, Q, hLC, hroots, hQ, htri, hsim, hchar, hdiag⟩

/-- Non-vacuity `3 × 3` witness: the matrix `M = Matrix.of ![![1, 1, 2], ![0, 3, 0], ![-2, 0, 1]]`
is not block-triangular under `realSchurBlockIndex 3 1 1 rfl`, yet reduces via `Q ∈ O(3)` to a
block real Schur matrix with one `2 × 2` block similar to `realModalBlock 1 2` and one `1 × 1`
diagonal entry `3`. -/
theorem realSchur_witness_fin_three :
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 2], ![0, 3, 0], ![-2, 0, 1]]
    let LC : List (ℝ × ℝ) := [(1, 2)]
    let LR : List ℝ := [3]
    have hlen : 2 * LC.length + LR.length = 3 := rfl
    ¬ M.BlockTriangular (realSchurBlockIndex 3 LC.length LR.length hlen) ∧
    ∃ Q ∈ orthogonalGroup (Fin 3) ℝ,
      let B := Qᵀ * M * Q
      B.BlockTriangular (realSchurBlockIndex 3 LC.length LR.length hlen) ∧
      IsSimilar (realSchurDiagBlock2 B LC.length LR.length hlen 0) (realModalBlock 1 2) ∧
      (realSchurDiagBlock2 B LC.length LR.length hlen 0).charpoly =
        (X - C 1) ^ 2 + C (2 ^ 2) ∧
      realSchurDiagEntry1 B LC.length LR.length hlen 0 = 3 := by
  dsimp only
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 2], ![0, 3, 0], ![-2, 0, 1]]
  refine ⟨?_, ?_⟩
  · intro htri
    have h20 := htri (i := 2) (j := 0) (by decide)
    simp at h20
  · have hM_char : M.charpoly = ((X - C 1) ^ 2 + C (2 ^ 2)) * (X - C 3) := by
      have h00 : M 0 0 = 1 := rfl
      have h01 : M 0 1 = 1 := rfl
      have h02 : M 0 2 = 2 := rfl
      have h10 : M 1 0 = 0 := rfl
      have h11 : M 1 1 = 3 := rfl
      have h12 : M 1 2 = 0 := rfl
      have h20' : M 2 0 = -2 := rfl
      have h21 : M 2 1 = 0 := rfl
      have h22 : M 2 2 = 1 := rfl
      rw [Matrix.charpoly, Matrix.det_fin_three]
      simp only [charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        h00, h01, h02, h10, h11, h12, h20', h21, h22, map_zero, map_one, sub_zero, zero_sub]
      simp only [map_neg, map_pow, map_ofNat]
      ring
    have hroots : (M.map (algebraMap ℝ ℂ)).charpoly.roots =
        ([(1, 2)].flatMap (fun p : ℝ × ℝ ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
          (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) +
        (([3] : List ℝ).map (algebraMap ℝ ℂ) : Multiset ℂ) := by
      rw [Matrix.charpoly_map, hM_char, Polynomial.map_mul, complex_quadratic_factor 1 2]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      have hne1 : (X - C ((1 : ℂ) + (2 : ℂ) * Complex.I)) *
          (X - C ((1 : ℂ) - (2 : ℂ) * Complex.I)) ≠ 0 :=
        mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
      rw [roots_mul (mul_ne_zero hne1 (X_sub_C_ne_zero _)), roots_mul hne1,
        roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
        List.map_nil]
      rfl
    have hLC : ∀ p ∈ ([(1, 2)] : List (ℝ × ℝ)), 0 < p.2 := by simp
    obtain ⟨Q, hQ, htri, hsim, hchar, hdiag⟩ :=
      exists_mem_orthogonalGroup_realSchur M [(1, 2)] hLC [3] hroots
    exact ⟨Q, hQ, htri, hsim 0, hchar 0, hdiag 0⟩

end RealSchurExistence

end Matrix

