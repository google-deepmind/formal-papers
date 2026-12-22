/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant

import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Complex `α`-Circulant Matrices, Block Kronecker Preconditioning, and Low-Rank Perturbation Spectra

Complex principal-root scaling matrices `Γ_α`, general first-column `α`-circulant matrices,
complex Bini–Latouche–Meini diagonalization, simultaneous unitary diagonalization on `‖α‖ = 1`,
mode-interleaved `2 × 2` block Kronecker preconditioner inversion (coupled unit-modulus and
arbitrary-`α ≠ 0` block-triangular procedures), and low-rank perturbation eigenvalue clustering.
All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Matrix.alphaScaleDiag`: principal-root diagonal scaling matrix `diag((α ^ (1 / N)) ^ k)`.
- `Matrix.alphaCirculant`: general `N × N` `α`-circulant matrix with first column `c`.
- `Matrix.alphaEigenvalues`: `k`-th eigenvalue of `Matrix.alphaCirculant N c α` over `ℂ`.

## Main results

- **Complex principal-root powers & unitary scaling**: `Complex.cpow_one_div_natCast_pow`,
  `Complex.cpow_one_div_natCast_pow_self`, `Matrix.alphaScaleDiag_def`,
  `Matrix.alphaScaleDiag_apply`, `Matrix.alphaScaleDiag_eq_diagonal_cpow_div`,
  `Matrix.alphaScaleDiag_one`, `Matrix.alphaScaleDiag_ofReal_pos`,
  `Matrix.isUnit_alphaScaleDiag`, `Matrix.inv_alphaScaleDiag`,
  `Matrix.inv_alphaScaleDiag_eq_diagonal_cpow_neg`, `Matrix.inv_alphaScaleDiag_of_norm_eq_one`,
  `Matrix.alphaScaleDiag_mem_unitaryGroup`,
  `Matrix.posDFTMatrix_mul_alphaScaleDiag_mem_unitaryGroup`.
- **General `α`-circulants & Bini–Latouche–Meini diagonalization**:
  `Matrix.alphaCirculant_def`, `Matrix.twistedShift_eq_subdiagShift_add_single`,
  `Matrix.neg_twistedShift_eq_neg_subdiagShift_sub_single`, `Matrix.alphaCirculant_apply_of_le`,
  `Matrix.alphaCirculant_apply_of_lt`, `Matrix.alphaCirculant_apply`,
  `Matrix.alphaCirculant_col_zero`, `Matrix.alphaCirculant_one`,
  `Matrix.twistedCirculantPoly_eq_alphaCirculant`, `Matrix.alphaEigenvalues_def`,
  `Matrix.alphaEigenvalues_eq_sum_cpow_div`, `Matrix.alphaEigenvalues_zero_vec`,
  `Matrix.alphaEigenvalues_eq_sqrt_smul_mulVec`, `Matrix.twistedShift_complex_diagonalization`,
  `Matrix.alphaCirculant_diagonalization`, `Matrix.conjTranspose_alphaCirculant_diagonalization`.
- **Simultaneous unitary diagonalization & `2 × 2` Kronecker preconditioning**:
  `Matrix.reindex_prodSumDistrib_fromBlocks_blockDiagLeft`,
  `Matrix.isUnit_fromBlocks_blockDiagLeft_iff`,
  `Matrix.posDFTMatrix_mul_alphaScaleDiag_conjTranspose_mul_self`,
  `Matrix.posDFTMatrix_mul_alphaScaleDiag_mul_conjTranspose_self`,
  `Matrix.alphaCirculant_unitary_diagonalization`,
  `Matrix.conjTranspose_alphaCirculant_unitary_diagonalization`,
  `Matrix.alphaCirculant_coupled_kronecker_conj`,
  `Matrix.alphaCirculant_coupled_kronecker_reindex_conj`,
  `Matrix.isUnit_alphaCirculant_coupled_kronecker_iff`,
  `Matrix.inv_alphaCirculant_coupled_kronecker_mulVec`,
  `Matrix.isUnit_alphaCirculant_triangular_kronecker_iff`,
  `Matrix.inv_alphaCirculant_triangular_kronecker_mulVec`.
- **Low-rank perturbation spectra & witnesses**: `Matrix.rank_inv_mul_sub_one_eq`,
  `Matrix.rank_inv_mul_sub_one_le`, `Matrix.finrank_eigenspace_inv_mul_one`,
  `Matrix.sub_rank_le_rootMultiplicity_charpoly_one`,
  `Matrix.card_filter_ne_one_roots_charpoly_inv_mul_le`,
  `Matrix.ncard_spectrum_inv_mul_diff_one_le`,
  `Matrix.rank_fromBlocks_single_kronecker_le_two_mul_card`,
  `Matrix.rank_twistedShift_coupled_kronecker_sub_le`,
  `Matrix.alphaCirculant_fin_two_neg_one_witness`,
  `Matrix.alphaCirculant_fin_two_not_normal_witness`,
  `Matrix.spectrum_inv_mul_diff_one_fin_three_tight_witness`.

## References

- D. A. Bini, G. Latouche, and B. Meini, *Numerical Methods for Structured Markov Chains*,
  Oxford University Press, 2005, `doi:10.1093/acprof:oso/9780198527688.001.0001`,
  `ISBN 0198527683`.
- R. M. Gray, *Toeplitz and Circulant Matrices: A Review*, Foundations and Trends in
  Communications and Information Theory **2** (2006), no. 3, 155–239,
  `doi:10.1561/0100000006`.
* Arne Bouillon, Giovanni Samaey, Karl Meerbergen, *Diagonalization-based preconditioners and
  generalized convergence bounds for ParaOpt*, arXiv:2304.09235 (2023) (source licensed under CC
  BY 4.0).

## Tags

alpha-circulant matrix, twisted circulant, Bini-Latouche-Meini diagonalization,
Kronecker preconditioner, unitary diagonalization, low-rank perturbation, eigenvalue clustering
-/

public section

open scoped Matrix Kronecker Polynomial

/-! ### Section 1: Principal `N`-th root complex power laws and diagonal scaling `Γ_α` -/

namespace Complex

/-- Unconditional principal `N`-th root power law: `((α ^ (1 / N)) ^ k) = α ^ (k / N)` for all
`N k : ℕ` and `α : ℂ` (including `α = 0` and negative real `α` on the branch cut). -/
theorem cpow_one_div_natCast_pow (N k : ℕ) (α : ℂ) :
    (α ^ (1 / (N : ℂ))) ^ k = α ^ ((k : ℂ) / (N : ℂ)) := by
  by_cases hα : α = 0
  · subst hα
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rcases eq_or_ne N 0 with rfl | hN
      · simp
      · rw [zero_cpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hN)), zero_pow hk,
          zero_cpow (div_ne_zero (Nat.cast_ne_zero.mpr hk) (Nat.cast_ne_zero.mpr hN))]
  · rw [cpow_def_of_ne_zero hα, cpow_def_of_ne_zero hα, ← exp_natCast_mul]
    congr 1
    ring

/-- Raising the principal complex `N`-th root `α ^ (1 / N)` to the `N`-th natural power recovers
`α` unconditionally for every `α : ℂ` and `[NeZero N]` (including `α = 0` and `α = -1`). -/
theorem cpow_one_div_natCast_pow_self (N : ℕ) [NeZero N] (α : ℂ) :
    (α ^ (1 / (N : ℂ))) ^ N = α := by
  rw [cpow_one_div_natCast_pow, div_self (Nat.cast_ne_zero.mpr (NeZero.ne N)), cpow_one]

end Complex

namespace Matrix

/-- Complex principal-root diagonal scaling matrix `diag((α ^ (1 / N)) ^ k)_{k=0}^{N-1}`. -/
noncomputable def alphaScaleDiag (N : ℕ) (α : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal fun k : Fin N ↦ (α ^ (1 / (N : ℂ))) ^ (k : ℕ)

/-- Definitional expansion of `Matrix.alphaScaleDiag`. -/
theorem alphaScaleDiag_def (N : ℕ) (α : ℂ) :
    alphaScaleDiag N α = diagonal fun k : Fin N ↦ (α ^ (1 / (N : ℂ))) ^ (k : ℕ) := by
  rfl

/-- Entrywise evaluation of `Matrix.alphaScaleDiag`. -/
@[simp, grind =]
theorem alphaScaleDiag_apply (N : ℕ) (α : ℂ) (i j : Fin N) :
    alphaScaleDiag N α i j = if i = j then (α ^ (1 / (N : ℂ))) ^ (i : ℕ) else 0 := by
  rw [alphaScaleDiag_def, diagonal_apply]

/-- Fractional-exponent diagonal form `Γ_α = diag(α ^ (k / N))_{k=0}^{N-1}` for all `N`
and `α`. -/
theorem alphaScaleDiag_eq_diagonal_cpow_div (N : ℕ) (α : ℂ) :
    alphaScaleDiag N α = diagonal fun k : Fin N ↦ α ^ ((k : ℂ) / (N : ℂ)) := by
  rw [alphaScaleDiag_def]
  congr 1
  ext k
  exact Complex.cpow_one_div_natCast_pow N k α

/-- At twist `α = 1`, `alphaScaleDiag N 1` is the identity matrix. -/
@[simp]
theorem alphaScaleDiag_one (N : ℕ) : alphaScaleDiag N 1 = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- For real positive `ε > 0`, `alphaScaleDiag N (ε : ℂ)` agrees with `twistedScaleDiag N ε`. -/
theorem alphaScaleDiag_ofReal_pos {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    alphaScaleDiag N (ε : ℂ) = twistedScaleDiag N ε := by
  rw [alphaScaleDiag_eq_diagonal_cpow_div, twistedScaleDiag_eq_diagonal]
  congr 1
  ext k
  rw [Complex.ofReal_cpow hε.le, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_natCast]

private lemma cpow_one_div_ne_zero (N : ℕ) {α : ℂ} (hα : α ≠ 0) : α ^ (1 / (N : ℂ)) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hα]
  exact Complex.exp_ne_zero _

/-- `alphaScaleDiag N α` is invertible whenever `α ≠ 0`. -/
theorem isUnit_alphaScaleDiag {N : ℕ} {α : ℂ} (hα : α ≠ 0) : IsUnit (alphaScaleDiag N α) := by
  rw [isUnit_iff_isUnit_det, alphaScaleDiag_def, det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (cpow_one_div_ne_zero N hα)

/-- Explicit diagonal inverse of `alphaScaleDiag N α` for `α ≠ 0`. -/
theorem inv_alphaScaleDiag {N : ℕ} {α : ℂ} (hα : α ≠ 0) :
    (alphaScaleDiag N α)⁻¹ = diagonal fun k : Fin N ↦ ((α ^ (1 / (N : ℂ)))⁻¹) ^ (k : ℕ) :=
  Matrix.inv_eq_right_inv <| by
    have h0 := cpow_one_div_ne_zero N hα
    rw [alphaScaleDiag_def, diagonal_mul_diagonal]
    ext i j
    simp only [diagonal_apply, Matrix.one_apply]
    split_ifs <;> first | rw [← mul_pow, mul_inv_cancel₀ h0, one_pow] | rfl

/-- Fractional negative-exponent form of `(alphaScaleDiag N α)⁻¹` for `α ≠ 0`. -/
theorem inv_alphaScaleDiag_eq_diagonal_cpow_neg {N : ℕ} {α : ℂ} (hα : α ≠ 0) :
    (alphaScaleDiag N α)⁻¹ = diagonal fun k : Fin N ↦ α ^ (-((k : ℂ) / (N : ℂ))) := by
  rw [inv_alphaScaleDiag hα]
  congr 1
  ext k
  rw [Complex.cpow_def_of_ne_zero hα, ← Complex.exp_neg, ← Complex.exp_natCast_mul,
    Complex.cpow_def_of_ne_zero hα]
  congr 1
  ring

private lemma norm_cpow_one_div_eq_one (N : ℕ) {α : ℂ} (hα : ‖α‖ = 1) :
    ‖α ^ (1 / (N : ℂ))‖ = 1 := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  rw [Complex.cpow_def_of_ne_zero hα0, Complex.norm_exp]
  have hre : (Complex.log α * (1 / (N : ℂ))).re = 0 := by
    rw [one_div, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      mul_comm, Complex.re_ofReal_mul, Complex.log_re, hα, Real.log_one, mul_zero]
  rw [hre, Real.exp_zero]

private lemma mul_conjTranspose_alphaScaleDiag_of_norm_eq_one {N : ℕ} {α : ℂ} (hα : ‖α‖ = 1) :
    alphaScaleDiag N α * (alphaScaleDiag N α)ᴴ = 1 := by
  rw [alphaScaleDiag_def, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  simp only [diagonal_apply, Pi.star_apply, Matrix.one_apply]
  split_ifs <;>
    first
      | (rw [RCLike.star_def, Complex.mul_conj', norm_pow, norm_cpow_one_div_eq_one N hα,
          one_pow, Complex.ofReal_one, one_pow])
      | rfl

/-- When `‖α‖ = 1`, `(alphaScaleDiag N α)⁻¹ = (alphaScaleDiag N α)ᴴ`. -/
theorem inv_alphaScaleDiag_of_norm_eq_one {N : ℕ} {α : ℂ} (hα : ‖α‖ = 1) :
    (alphaScaleDiag N α)⁻¹ = (alphaScaleDiag N α)ᴴ :=
  Matrix.inv_eq_right_inv (mul_conjTranspose_alphaScaleDiag_of_norm_eq_one hα)

/-- When `‖α‖ = 1`, `alphaScaleDiag N α` lies in the unitary group `U(N)`. -/
theorem alphaScaleDiag_mem_unitaryGroup {N : ℕ} {α : ℂ} (hα : ‖α‖ = 1) :
    alphaScaleDiag N α ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (mul_conjTranspose_alphaScaleDiag_of_norm_eq_one hα)

/-- When `‖α‖ = 1` and `[NeZero N]`, `posDFTMatrix N * alphaScaleDiag N α` is unitary. -/
theorem posDFTMatrix_mul_alphaScaleDiag_mem_unitaryGroup {N : ℕ} [NeZero N] {α : ℂ}
    (hα : ‖α‖ = 1) : posDFTMatrix N * alphaScaleDiag N α ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  Submonoid.mul_mem _ (posDFTMatrix_mem_unitaryGroup N) (alphaScaleDiag_mem_unitaryGroup hα)

/-! ### Section 2: General `α`-circulant matrices, Toeplitz wrap-around, and diagonalization -/

section AlphaCirculantBasic

/-- General `N × N` `α`-circulant matrix with first column `c : Fin N → R`. -/
def alphaCirculant {R : Type*} [Semiring R] (N : ℕ) (c : Fin N → R) (α : R) :
    Matrix (Fin N) (Fin N) R :=
  ∑ m : Fin N, c m • (twistedShift N α) ^ (m : ℕ)

/-- Definitional expansion of `Matrix.alphaCirculant`. -/
theorem alphaCirculant_def {R : Type*} [Semiring R] (N : ℕ) (c : Fin N → R) (α : R) :
    alphaCirculant N c α = ∑ m : Fin N, c m • (twistedShift N α) ^ (m : ℕ) := by
  rfl

/-- Rank-one top-right corner decomposition of `twistedShift N α` for `[NeZero N]`. -/
theorem twistedShift_eq_subdiagShift_add_single {R : Type*} [Semiring R] (N : ℕ) [NeZero N]
    (α : R) :
    twistedShift N α = subdiagShift N +
      α • single ⟨0, NeZero.pos N⟩ ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ 1 := by
  ext i j
  rw [twistedShift_apply, Matrix.add_apply, subdiagShift_apply, Matrix.smul_apply, single_apply,
    smul_eq_mul]
  have hj := j.isLt
  by_cases hsub : (i : ℕ) = (j : ℕ) + 1
  · have hne : ¬ (⟨0, NeZero.pos N⟩ = i ∧ ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ = j) :=
      fun ⟨h0, _⟩ ↦ by have := congrArg Fin.val h0; dsimp at this; omega
    rw [ite_eq_left hsub, ite_eq_left hsub, ite_eq_right hne, mul_zero, add_zero]
  · by_cases hwrap : (i : ℕ) = 0 ∧ (j : ℕ) + 1 = N
    · have heq : ⟨0, NeZero.pos N⟩ = i ∧ ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ = j :=
        ⟨Fin.ext hwrap.1.symm, Fin.ext (by dsimp; omega)⟩
      rw [ite_eq_right hsub, ite_eq_left hwrap, ite_eq_right hsub, ite_eq_left heq,
        mul_one, zero_add]
    · have hne : ¬ (⟨0, NeZero.pos N⟩ = i ∧ ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ = j) :=
        fun ⟨h0, hN1⟩ ↦ hwrap ⟨(congrArg Fin.val h0).symm,
          by have := congrArg Fin.val hN1; dsimp at this; omega⟩
      rw [ite_eq_right hsub, ite_eq_right hwrap, ite_eq_right hsub, ite_eq_right hne,
        mul_zero, add_zero]

/-- Negated shift corner decomposition `-S_{N, α} = -L_N - α • E_{0, N - 1}` for `[NeZero N]`. -/
theorem neg_twistedShift_eq_neg_subdiagShift_sub_single {R : Type*} [Ring R] (N : ℕ) [NeZero N]
    (α : R) :
    -twistedShift N α = -subdiagShift N -
      α • single ⟨0, NeZero.pos N⟩ ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ 1 := by
  rw [twistedShift_eq_subdiagShift_add_single, neg_add, sub_eq_add_neg]

private lemma fin_val_sub_of_le {N : ℕ} {i j : Fin N} (hij : j ≤ i) :
    ((i - j : Fin N) : ℕ) = (i : ℕ) - (j : ℕ) := by
  have hi := i.isLt
  rw [Fin.sub_def]
  dsimp only
  rcases eq_or_ne (j : ℕ) 0 with hj0 | _
  · rw [hj0, Nat.sub_zero, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  · rw [show (N - (j : ℕ)) + (i : ℕ) = N + ((i : ℕ) - (j : ℕ)) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma fin_val_sub_of_lt {N : ℕ} {i j : Fin N} (hij : i < j) :
    ((i - j : Fin N) : ℕ) = (i : ℕ) + N - (j : ℕ) := by
  rw [Fin.sub_def]
  dsimp only
  rw [show (N - (j : ℕ)) + (i : ℕ) = (i : ℕ) + N - (j : ℕ) by omega, Nat.mod_eq_of_lt (by omega)]

/-- Subdiagonal-and-diagonal Toeplitz entry formula (`j ≤ i`) for `alphaCirculant N c α`. -/
theorem alphaCirculant_apply_of_le {R : Type*} [Semiring R] {N : ℕ} (c : Fin N → R) (α : R)
    {i j : Fin N} (hij : j ≤ i) :
    alphaCirculant N c α i j = c ⟨(i : ℕ) - (j : ℕ), by have := i.isLt; omega⟩ := by
  rw [alphaCirculant_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ⟨(i : ℕ) - (j : ℕ), by have := i.isLt; omega⟩]
  · rw [twistedShift_pow_apply_of_lt (by have := i.isLt; omega)]
    dsimp
    rw [ite_eq_left_iff.2 fun h ↦ absurd (by omega) h, mul_one]
  · intro m _ hm
    rw [twistedShift_pow_apply_of_lt m.isLt]
    simp [show (i : ℕ) ≠ (j : ℕ) + (m : ℕ) from fun h ↦ hm (Fin.ext (by dsimp; omega)),
      show (i : ℕ) + N ≠ (j : ℕ) + (m : ℕ) by omega]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Superdiagonal wrapped Toeplitz entry formula (`i < j`) for `alphaCirculant N c α`. -/
theorem alphaCirculant_apply_of_lt {R : Type*} [CommSemiring R] {N : ℕ} (c : Fin N → R) (α : R)
    {i j : Fin N} (hij : i < j) :
    alphaCirculant N c α i j =
      α * c ⟨(i : ℕ) + N - (j : ℕ), by have := j.isLt; have : (i : ℕ) < j := hij; omega⟩ := by
  rw [alphaCirculant_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ⟨(i : ℕ) + N - (j : ℕ), by omega⟩]
  · rw [twistedShift_pow_apply_of_lt (by omega)]
    dsimp
    split_ifs <;> first | omega | exact mul_comm _ _
  · intro m _ hm
    rw [twistedShift_pow_apply_of_lt m.isLt]
    simp [show (i : ℕ) ≠ (j : ℕ) + (m : ℕ) by omega,
      show (i : ℕ) + N ≠ (j : ℕ) + (m : ℕ) from fun h ↦ hm (Fin.ext (by dsimp; omega))]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Entrywise Toeplitz-with-`α`-wrap characterization of `alphaCirculant N c α`. -/
@[simp, grind =]
theorem alphaCirculant_apply {R : Type*} [CommSemiring R] (N : ℕ)
    (c : Fin N → R) (α : R) (i j : Fin N) :
    alphaCirculant N c α i j = if j ≤ i then c (i - j) else α * c (i - j) := by
  split_ifs with hij
  · rw [alphaCirculant_apply_of_le c α hij]
    congr 1
    exact Fin.ext (fin_val_sub_of_le hij).symm
  · have hlt : i < j := lt_of_not_ge hij
    rw [alphaCirculant_apply_of_lt c α hlt]
    congr 2
    exact Fin.ext (fin_val_sub_of_lt hlt).symm

/-- The `0`-th column of `alphaCirculant N c α` equals `c`. -/
theorem alphaCirculant_col_zero {R : Type*} [Semiring R] {N : ℕ} (hN : 0 < N) (c : Fin N → R)
    (α : R) : (fun i ↦ alphaCirculant N c α i ⟨0, hN⟩) = c := by
  ext i
  rw [alphaCirculant_apply_of_le c α (Nat.zero_le _ : (⟨0, hN⟩ : Fin N) ≤ i)]
  congr 1

/-- At twist `α = 1`, `alphaCirculant N c 1` recovers the standard circulant matrix. -/
@[simp]
theorem alphaCirculant_one {R : Type*} [CommSemiring R] (N : ℕ) (c : Fin N → R) :
    alphaCirculant N c 1 = Matrix.circulant c := by
  ext i j
  simp [Matrix.circulant_apply]

/-- When `p < N`, `twistedCirculantPoly N p r α` is `alphaCirculant` of its zero-padded column. -/
theorem twistedCirculantPoly_eq_alphaCirculant {R : Type*} [Semiring R] {N p : ℕ} (hp : p < N)
    (r : ℕ → R) (α : R) :
    twistedCirculantPoly N p r α =
      alphaCirculant N (fun m : Fin N ↦ if (m : ℕ) ≤ p then r m else 0) α := by
  rw [twistedCirculantPoly_def, alphaCirculant_def,
    Fin.sum_univ_eq_sum_range (fun m ↦ (if m ≤ p then r m else 0) • (twistedShift N α) ^ m) N]
  symm
  refine (Finset.sum_subset (Finset.range_mono (by omega : p + 1 ≤ N)) ?_).symm.trans ?_
  · intro m _ hm
    rw [Finset.mem_range] at hm
    rw [ite_eq_right_iff.2 fun h ↦ by omega, zero_smul]
  · exact Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_range] at hm
      rw [ite_eq_left_iff.2 fun h ↦ absurd (by omega) h]

end AlphaCirculantBasic

section AlphaCirculantDiag

/-- The `k`-th eigenvalue of `alphaCirculant N c α` over `ℂ`. -/
noncomputable def alphaEigenvalues (N : ℕ) (c : Fin N → ℂ) (α : ℂ) (k : Fin N) : ℂ :=
  ∑ m : Fin N, c m * (α ^ (1 / (N : ℂ))) ^ (m : ℕ) *
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ))

/-- Definitional expansion of `Matrix.alphaEigenvalues`. -/
theorem alphaEigenvalues_def (N : ℕ) (c : Fin N → ℂ) (α : ℂ) (k : Fin N) :
    alphaEigenvalues N c α k = ∑ m : Fin N, c m * (α ^ (1 / (N : ℂ))) ^ (m : ℕ) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) := by
  rfl

/-- Closed-form sum for `alphaEigenvalues` in terms of `α ^ (m / N)`. -/
theorem alphaEigenvalues_eq_sum_cpow_div (N : ℕ) (c : Fin N → ℂ) (α : ℂ) (k : Fin N) :
    alphaEigenvalues N c α k = ∑ m : Fin N, c m * α ^ ((m : ℂ) / (N : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) := by
  rw [alphaEigenvalues_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Complex.cpow_one_div_natCast_pow]

/-- Evaluating `alphaEigenvalues` on the zero column yields `0`. -/
@[simp, grind =]
theorem alphaEigenvalues_zero_vec (N : ℕ) (α : ℂ) (k : Fin N) :
    alphaEigenvalues N 0 α k = 0 := by
  simp [alphaEigenvalues_def]

variable {N : ℕ} [NeZero N]

/-- **FFT first-column formula**: `alphaEigenvalues N c α = √N • ((F_N * Γ_α) *ᵥ c)`. -/
theorem alphaEigenvalues_eq_sqrt_smul_mulVec (c : Fin N → ℂ) (α : ℂ) :
    alphaEigenvalues N c α =
      (Real.sqrt N : ℂ) • ((posDFTMatrix N * alphaScaleDiag N α) *ᵥ c) := by
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  ext k
  rw [alphaEigenvalues_def, Pi.smul_apply, smul_eq_mul, ← mulVec_mulVec, mulVec, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [alphaScaleDiag_def, mulVec_diagonal, posDFTMatrix_apply]
  linear_combination c m * (α ^ (1 / (N : ℂ))) ^ (m : ℕ) *
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) *
    (mul_inv_cancel₀ hsqrt).symm

private lemma alphaScale_conj_left_inv {α : ℂ} (hα : α ≠ 0) :
    ((alphaScaleDiag N α)⁻¹ * (posDFTMatrix N)ᴴ) * (posDFTMatrix N * alphaScaleDiag N α) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (posDFTMatrix N)ᴴ, posDFTMatrix_conjTranspose_mul_self,
    Matrix.one_mul, nonsing_inv_mul _ ((alphaScaleDiag N α).isUnit_iff_isUnit_det.mp
      (isUnit_alphaScaleDiag hα))]

private lemma alphaScale_conj_right_inv {α : ℂ} (hα : α ≠ 0) :
    (posDFTMatrix N * alphaScaleDiag N α) * ((alphaScaleDiag N α)⁻¹ * (posDFTMatrix N)ᴴ) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (alphaScaleDiag N α), mul_nonsing_inv _
    ((alphaScaleDiag N α).isUnit_iff_isUnit_det.mp (isUnit_alphaScaleDiag hα)),
    Matrix.one_mul, posDFTMatrix_mul_conjTranspose_self]

private lemma posDFTMatrix_mul_alphaScaleDiag_mul_twistedShift (α : ℂ) :
    (posDFTMatrix N * alphaScaleDiag N α) * twistedShift N α =
      diagonal (fun k : Fin N ↦ α ^ (1 / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))) *
        (posDFTMatrix N * alphaScaleDiag N α) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext k j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, alphaScaleDiag_def]
  simp only [Matrix.mul_diagonal, twistedShift_apply]
  by_cases hj : (j : ℕ) + 1 < N
  · -- Step 1: Interior columns `j + 1 < N` match the subdiagonal shift entry at `r = j + 1`.
    rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hj⟩]
    · simp only [↓reduceIte, mul_one, posDFTMatrix_apply, pow_succ']
      rw [show Complex.exp
          (2 * Real.pi * Complex.I * (k : ℂ) * (((j : ℕ) + 1 : ℕ) : ℂ) / (N : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
      ring
    · intro r _ hr
      simp only [show (r : ℕ) ≠ (j : ℕ) + 1 from fun h ↦ hr (Fin.ext h),
        show ¬ ((r : ℕ) = 0 ∧ (j : ℕ) + 1 = N) from fun h ↦ by omega, ↓reduceIte, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · -- Step 2: Wrap-around column `j + 1 = N` pairs the top-right `α` entry with `(α^{1/N})^N`.
    have hjN : (j : ℕ) + 1 = N := by have := j.isLt; omega
    rw [Finset.sum_eq_single ⟨0, NeZero.pos N⟩]
    · simp only [hjN, (NeZero.ne N).symm, ↓reduceIte, posDFTMatrix_apply, true_and, Nat.cast_zero,
        mul_zero, zero_div, Complex.exp_zero, mul_one, pow_zero]
      have hpow : α ^ (1 / (N : ℂ)) * (α ^ (1 / (N : ℂ))) ^ (j : ℕ) = α := by
        rw [← pow_succ', hjN, Complex.cpow_one_div_natCast_pow_self N α]
      have hjC : (j : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hjN
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) = 1 := by
        rw [← Complex.exp_add, show 2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) +
            2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) by
          field_simp [hNne]; linear_combination (k : ℂ) * hjC, Complex.exp_nat_mul_two_pi_mul_I]
      calc (Real.sqrt N : ℂ)⁻¹ * α
          = (Real.sqrt N : ℂ)⁻¹ * (α ^ (1 / (N : ℂ)) * (α ^ (1 / (N : ℂ))) ^ (j : ℕ)) * 1 := by
              rw [hpow, mul_one]
        _ = α ^ (1 / (N : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) *
              ((Real.sqrt N : ℂ)⁻¹ *
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) *
                (α ^ (1 / (N : ℂ))) ^ (j : ℕ)) := by rw [← hexp]; ring
    · intro r _ hr
      simp only [show (r : ℕ) ≠ (j : ℕ) + 1 by have := r.isLt; omega,
        show ¬ ((r : ℕ) = 0 ∧ (j : ℕ) + 1 = N) from fun h ↦ hr (Fin.ext h.1), ↓reduceIte,
        mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **Complex `α`-circulant shift diagonalization** for `α ≠ 0` and `[NeZero N]`. -/
theorem twistedShift_complex_diagonalization {α : ℂ} (hα : α ≠ 0) :
    twistedShift N α = (alphaScaleDiag N α)⁻¹ * (posDFTMatrix N)ᴴ *
      diagonal (fun k : Fin N ↦ α ^ (1 / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))) *
      (posDFTMatrix N * alphaScaleDiag N α) := by
  have h := congrArg (((alphaScaleDiag N α)⁻¹ * (posDFTMatrix N)ᴴ) * ·)
    (posDFTMatrix_mul_alphaScaleDiag_mul_twistedShift (N := N) α)
  rw [← Matrix.mul_assoc, alphaScale_conj_left_inv hα, Matrix.one_mul] at h
  simpa only [Matrix.mul_assoc] using h

/-- **Full complex `α`-circulant diagonalization** (`Bini–Latouche–Meini` over `ℂ`) for `α ≠ 0`
and `[NeZero N]`. -/
theorem alphaCirculant_diagonalization (c : Fin N → ℂ) {α : ℂ} (hα : α ≠ 0) :
    alphaCirculant N c α =
      (alphaScaleDiag N α)⁻¹ * (posDFTMatrix N)ᴴ * diagonal (alphaEigenvalues N c α) *
        (posDFTMatrix N * alphaScaleDiag N α) := by
  let P := posDFTMatrix N * alphaScaleDiag N α
  let Q := (alphaScaleDiag N α)⁻¹ * (posDFTMatrix N)ᴴ
  let d : Fin N → ℂ := fun k ↦
    α ^ (1 / (N : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
  -- Step 1: Conjugate powers `(twistedShift N α) ^ m` to powers of `diagonal d`.
  have hS : twistedShift N α = Q * diagonal d * P := by
    simpa only [P, Q, Matrix.mul_assoc] using twistedShift_complex_diagonalization (N := N) hα
  have hSpow (m : ℕ) : (twistedShift N α) ^ m = Q * diagonal (fun k ↦ d k ^ m) * P := by
    induction m with
    | zero =>
      rw [pow_zero]
      change 1 = Q * diagonal (fun _ ↦ 1) * P
      rw [diagonal_one, Matrix.mul_one]
      exact (alphaScale_conj_left_inv hα).symm
    | succ m ih =>
      rw [pow_succ', ih, hS]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P Q, alphaScale_conj_right_inv hα, Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal d), diagonal_mul_diagonal]
      simp only [← pow_succ']
  have hdpow (m : ℕ) (k : Fin N) :
      d k ^ m = (α ^ (1 / (N : ℂ))) ^ m *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) := by
    simp only [d, mul_pow, ← Complex.exp_natCast_mul]
    congr 2
    ring
  -- Step 2: Factor `Q * (·) * P` out of the first-column polynomial sum and match diagonals.
  rw [alphaCirculant_def, show (∑ m : Fin N, c m • (twistedShift N α) ^ (m : ℕ)) =
      Q * (∑ m : Fin N, c m • diagonal (fun k ↦ d k ^ (m : ℕ))) * P by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hSpow m, Matrix.mul_smul, Matrix.smul_mul]]
  have hdiag : (∑ m : Fin N, c m • diagonal (fun k ↦ d k ^ (m : ℕ))) =
      diagonal (alphaEigenvalues N c α) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply]
    split_ifs with hij
    · subst hij
      rw [alphaEigenvalues_def]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hdpow m i]; ring
    · simp only [mul_zero, Finset.sum_const_zero]
  rw [hdiag]

/-- Adjoint complex `α`-circulant diagonalization for arbitrary `α ≠ 0` and `[NeZero N]`. -/
theorem conjTranspose_alphaCirculant_diagonalization (c : Fin N → ℂ) {α : ℂ} (hα : α ≠ 0) :
    (alphaCirculant N c α)ᴴ =
      (alphaScaleDiag N α)ᴴ * (posDFTMatrix N)ᴴ * diagonal (star (alphaEigenvalues N c α)) *
        (posDFTMatrix N * ((alphaScaleDiag N α)ᴴ)⁻¹) := by
  have h := congrArg conjTranspose (alphaCirculant_diagonalization c hα)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    diagonal_conjTranspose, conjTranspose_conjTranspose, conjTranspose_nonsing_inv] at h
  simpa only [Matrix.mul_assoc] using h

end AlphaCirculantDiag

/-! ### Section 3: Simultaneous unitary diagonalization and `2 × 2` block Kronecker inversion -/

section SimultaneousUnitaryAndKroneckerPrecond

private lemma blockDiagLeft_mulVec {ι J R : Type*} [DecidableEq ι] [Fintype ι] [Fintype J]
    [Semiring R] (B : ι → Matrix J J R) (u : ι × J → R) (p : ι × J) :
    (blockDiagLeft B *ᵥ u) p = (B p.1 *ᵥ fun j ↦ u (p.1, j)) p.2 := by
  rcases p with ⟨l, j⟩
  rw [mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_eq_single l]
  · simp [blockDiagLeft_apply, mulVec, dotProduct]
  · intro l' _ hl'
    simp [blockDiagLeft_apply, Ne.symm hl']
  · exact fun h ↦ absurd (Finset.mem_univ l) h

private lemma inv_mulVec_eq_of_mulVec_eq {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    {M : Matrix κ κ R} (hM : IsUnit M) {b y : κ → R} (h : M *ᵥ y = b) : M⁻¹ *ᵥ b = y := by
  rw [← h, mulVec_mulVec, nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM), one_mulVec]

private lemma mulVec_inv_mulVec {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    {M : Matrix κ κ R} (hM : IsUnit M) (b : κ → R) : M *ᵥ (M⁻¹ *ᵥ b) = b := by
  rw [mulVec_mulVec, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), one_mulVec]

private lemma isUnit_iff_of_mul_eq_one {M : Type*} [Monoid M] {u v : M} (huv : u * v = 1)
    (hvu : v * u = 1) (x : M) : IsUnit x ↔ IsUnit (u * x * v) := by
  have hu : IsUnit u := ⟨⟨u, v, huv, hvu⟩, rfl⟩
  have hv : IsUnit v := ⟨⟨v, u, hvu, huv⟩, rfl⟩
  exact ⟨fun hx ↦ (hu.mul hx).mul hv, fun h ↦ by
    have h1 : IsUnit ((v * u) * x * (v * u)) := by
      simpa only [mul_assoc] using hv.mul (h.mul hu)
    rwa [hvu, one_mul, mul_one] at h1⟩

private lemma conjTranspose_unitary_diag_conj {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (d : Fin N → ℂ) : (Uᴴ * diagonal d * U)ᴴ = Uᴴ * diagonal (star d) * U := by
  rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

private lemma kronecker_one_mul_kronecker_one_eq_one {N : ℕ} {J : Type*} [Fintype J]
    [DecidableEq J] {A B : Matrix (Fin N) (Fin N) ℂ} (hAB : A * B = 1) :
    (A ⊗ₖ (1 : Matrix J J ℂ)) * (B ⊗ₖ (1 : Matrix J J ℂ)) = 1 := by
  rw [← mul_kronecker_mul, hAB, Matrix.mul_one, one_kronecker_one]

/-- Mode-interleaving permutation equivalence: reindexing a `2 × 2` block matrix of
`blockDiagLeft` blocks along `(Equiv.prodSumDistrib ι J J).symm` yields `blockDiagLeft` of `2 × 2`
mode blocks. -/
theorem reindex_prodSumDistrib_fromBlocks_blockDiagLeft {ι J R : Type*} [DecidableEq ι] [Zero R]
    (A B C D : ι → Matrix J J R) :
    Matrix.reindex (Equiv.prodSumDistrib ι J J).symm (Equiv.prodSumDistrib ι J J).symm
        (fromBlocks (blockDiagLeft A) (blockDiagLeft B) (blockDiagLeft C) (blockDiagLeft D)) =
      blockDiagLeft (fun l ↦ fromBlocks (A l) (B l) (C l) (D l)) := by
  ext ⟨l, u⟩ ⟨l', u'⟩
  rcases u with j | j <;> rcases u' with j' | j' <;>
    simp [reindex_apply, Equiv.prodSumDistrib, blockDiagLeft_apply]

/-- A `2 × 2` partitioned matrix of `blockDiagLeft` blocks is invertible iff every mode's `2 × 2`
block is invertible. -/
theorem isUnit_fromBlocks_blockDiagLeft_iff {ι J R : Type*} [DecidableEq ι] [Fintype ι]
    [DecidableEq J] [Fintype J] [CommRing R] (A B C D : ι → Matrix J J R) :
    IsUnit (fromBlocks (blockDiagLeft A) (blockDiagLeft B) (blockDiagLeft C) (blockDiagLeft D)) ↔
      ∀ l : ι, IsUnit (fromBlocks (A l) (B l) (C l) (D l)) := by
  rw [← isUnit_submatrix_equiv (A := fromBlocks (blockDiagLeft A) (blockDiagLeft B)
      (blockDiagLeft C) (blockDiagLeft D)) (Equiv.prodSumDistrib ι J J)
      (Equiv.prodSumDistrib ι J J), ← Equiv.symm_symm (Equiv.prodSumDistrib ι J J),
    ← reindex_apply, reindex_prodSumDistrib_fromBlocks_blockDiagLeft, isUnit_blockDiagLeft_iff]

variable {N : ℕ} [NeZero N]

/-- Left unitary identity `Uᴴ * U = 1` for `U = posDFTMatrix N * alphaScaleDiag N α`
(`‖α‖ = 1`). -/
theorem posDFTMatrix_mul_alphaScaleDiag_conjTranspose_mul_self {α : ℂ} (hα : ‖α‖ = 1) :
    (posDFTMatrix N * alphaScaleDiag N α)ᴴ * (posDFTMatrix N * alphaScaleDiag N α) = 1 :=
  Unitary.star_mul_self_of_mem (posDFTMatrix_mul_alphaScaleDiag_mem_unitaryGroup hα)

/-- Right unitary identity `U * Uᴴ = 1` for `U = posDFTMatrix N * alphaScaleDiag N α`
(`‖α‖ = 1`). -/
theorem posDFTMatrix_mul_alphaScaleDiag_mul_conjTranspose_self {α : ℂ} (hα : ‖α‖ = 1) :
    (posDFTMatrix N * alphaScaleDiag N α) * (posDFTMatrix N * alphaScaleDiag N α)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (posDFTMatrix_mul_alphaScaleDiag_mem_unitaryGroup hα)

/-- Unitary diagonalization of `alphaCirculant N c α` when `‖α‖ = 1` and `[NeZero N]`. -/
theorem alphaCirculant_unitary_diagonalization (c : Fin N → ℂ) {α : ℂ} (hα : ‖α‖ = 1) :
    alphaCirculant N c α = (posDFTMatrix N * alphaScaleDiag N α)ᴴ *
      diagonal (alphaEigenvalues N c α) * (posDFTMatrix N * alphaScaleDiag N α) := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  rw [alphaCirculant_diagonalization c hα0, inv_alphaScaleDiag_of_norm_eq_one hα,
    ← conjTranspose_mul]

/-- Simultaneous unitary diagonalization of `(alphaCirculant N c α)ᴴ` when `‖α‖ = 1`. -/
theorem conjTranspose_alphaCirculant_unitary_diagonalization (c : Fin N → ℂ) {α : ℂ}
    (hα : ‖α‖ = 1) :
    (alphaCirculant N c α)ᴴ = (posDFTMatrix N * alphaScaleDiag N α)ᴴ *
      diagonal (star (alphaEigenvalues N c α)) * (posDFTMatrix N * alphaScaleDiag N α) := by
  rw [alphaCirculant_unitary_diagonalization c hα, conjTranspose_unitary_diag_conj]

variable {J : Type*} [Fintype J] [DecidableEq J]

private lemma unitary_block_mul_conjTranspose {α : ℂ} (hα : ‖α‖ = 1) :
    fromBlocks ((posDFTMatrix N * alphaScaleDiag N α) ⊗ₖ (1 : Matrix J J ℂ)) 0 0
        ((posDFTMatrix N * alphaScaleDiag N α) ⊗ₖ (1 : Matrix J J ℂ)) *
      fromBlocks ((posDFTMatrix N * alphaScaleDiag N α)ᴴ ⊗ₖ (1 : Matrix J J ℂ)) 0 0
        ((posDFTMatrix N * alphaScaleDiag N α)ᴴ ⊗ₖ (1 : Matrix J J ℂ)) = 1 := by
  rw [fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [kronecker_one_mul_kronecker_one_eq_one
    (posDFTMatrix_mul_alphaScaleDiag_mul_conjTranspose_self hα), fromBlocks_one]

private lemma conjTranspose_block_mul_unitary {α : ℂ} (hα : ‖α‖ = 1) :
    fromBlocks ((posDFTMatrix N * alphaScaleDiag N α)ᴴ ⊗ₖ (1 : Matrix J J ℂ)) 0 0
        ((posDFTMatrix N * alphaScaleDiag N α)ᴴ ⊗ₖ (1 : Matrix J J ℂ)) *
      fromBlocks ((posDFTMatrix N * alphaScaleDiag N α) ⊗ₖ (1 : Matrix J J ℂ)) 0 0
        ((posDFTMatrix N * alphaScaleDiag N α) ⊗ₖ (1 : Matrix J J ℂ)) = 1 := by
  rw [fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [kronecker_one_mul_kronecker_one_eq_one
    (posDFTMatrix_mul_alphaScaleDiag_conjTranspose_mul_self hα), fromBlocks_one]

/-- **Unitary conjugation of a coupled `2 × 2` Kronecker `α`-circulant preconditioner**
(`‖α‖ = 1`, `[NeZero N]`). -/
theorem alphaCirculant_coupled_kronecker_conj (c : Fin N → ℂ) {α : ℂ} (hα : ‖α‖ = 1)
    (ΦP ΦQ ΨP ΨQ : Matrix J J ℂ) :
    let U := posDFTMatrix N * alphaScaleDiag N α
    let d := alphaEigenvalues N c α
    fromBlocks (U ⊗ₖ (1 : Matrix J J ℂ)) 0 0 (U ⊗ₖ (1 : Matrix J J ℂ)) *
        fromBlocks (1 ⊗ₖ 1 + alphaCirculant N c α ⊗ₖ ΦP) (1 ⊗ₖ ΨP)
          (-1 ⊗ₖ ΨQ) (1 ⊗ₖ 1 + (alphaCirculant N c α)ᴴ ⊗ₖ ΦQ) *
        fromBlocks (Uᴴ ⊗ₖ (1 : Matrix J J ℂ)) 0 0 (Uᴴ ⊗ₖ (1 : Matrix J J ℂ)) =
      fromBlocks (1 ⊗ₖ 1 + diagonal d ⊗ₖ ΦP) (1 ⊗ₖ ΨP)
        (-1 ⊗ₖ ΨQ) (1 ⊗ₖ 1 + diagonal (star d) ⊗ₖ ΦQ) := by
  dsimp only
  set U := posDFTMatrix N * alphaScaleDiag N α
  set d := alphaEigenvalues N c α
  have hU1 : U * Uᴴ = 1 := posDFTMatrix_mul_alphaScaleDiag_mul_conjTranspose_self hα
  have hUC : U * alphaCirculant N c α * Uᴴ = diagonal d := by
    rw [alphaCirculant_unitary_diagonalization c hα, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U,
      hU1, Matrix.one_mul, Matrix.mul_assoc, hU1, Matrix.mul_one]
  have hUCstar : U * (alphaCirculant N c α)ᴴ * Uᴴ = diagonal (star d) := by
    rw [conjTranspose_alphaCirculant_unitary_diagonalization c hα, ← Matrix.mul_assoc U,
      ← Matrix.mul_assoc U, hU1, Matrix.one_mul, Matrix.mul_assoc, hU1, Matrix.mul_one]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  · rw [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hU1, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, hUC]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hU1, Matrix.one_mul,
      Matrix.mul_one]
  · rw [Matrix.mul_neg, Matrix.neg_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      hU1, Matrix.one_mul, Matrix.mul_one]
  · rw [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hU1, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, hUCstar]

omit [NeZero N] [Fintype J] in
private lemma coupled_diag_eq_fromBlocks_blockDiagLeft (d : Fin N → ℂ)
    (ΦP ΦQ ΨP ΨQ : Matrix J J ℂ) :
    fromBlocks ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (1 : Matrix J J ℂ) + diagonal d ⊗ₖ ΦP)
        ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ ΨP) (-((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ ΨQ))
        ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (1 : Matrix J J ℂ) + diagonal (star d) ⊗ₖ ΦQ) =
      fromBlocks (blockDiagLeft (fun l ↦ 1 + d l • ΦP)) (blockDiagLeft (fun _ ↦ ΨP))
        (blockDiagLeft (fun _ ↦ -ΨQ)) (blockDiagLeft (fun l ↦ 1 + star (d l) • ΦQ)) := by
  congr 1
  · rw [one_kronecker_eq_blockDiagLeft, diagonal_kronecker_eq_blockDiagLeft, ← blockDiagLeft_add]
  · exact one_kronecker_eq_blockDiagLeft ΨP
  · ext ⟨i, j⟩ ⟨i', j'⟩
    by_cases hi : i = i' <;> simp [hi, blockDiagLeft_apply]
  · rw [one_kronecker_eq_blockDiagLeft, diagonal_kronecker_eq_blockDiagLeft, ← blockDiagLeft_add]
    rfl

/-- **Mode-interleaved block-diagonal conjugation of a coupled `2 × 2` Kronecker `α`-circulant
preconditioner** (`‖α‖ = 1`, `[NeZero N]`). -/
theorem alphaCirculant_coupled_kronecker_reindex_conj (c : Fin N → ℂ) {α : ℂ} (hα : ‖α‖ = 1)
    (ΦP ΦQ ΨP ΨQ : Matrix J J ℂ) :
    let U := posDFTMatrix N * alphaScaleDiag N α
    let d := alphaEigenvalues N c α
    Matrix.reindex (Equiv.prodSumDistrib (Fin N) J J).symm (Equiv.prodSumDistrib (Fin N) J J).symm
        (fromBlocks (U ⊗ₖ (1 : Matrix J J ℂ)) 0 0 (U ⊗ₖ (1 : Matrix J J ℂ)) *
          fromBlocks (1 ⊗ₖ 1 + alphaCirculant N c α ⊗ₖ ΦP) (1 ⊗ₖ ΨP)
            (-1 ⊗ₖ ΨQ) (1 ⊗ₖ 1 + (alphaCirculant N c α)ᴴ ⊗ₖ ΦQ) *
          fromBlocks (Uᴴ ⊗ₖ (1 : Matrix J J ℂ)) 0 0 (Uᴴ ⊗ₖ (1 : Matrix J J ℂ))) =
      blockDiagLeft (fun l : Fin N ↦
        fromBlocks (1 + d l • ΦP) ΨP (-ΨQ) (1 + star (d l) • ΦQ)) := by
  dsimp only
  rw [alphaCirculant_coupled_kronecker_conj c hα ΦP ΦQ ΨP ΨQ,
    coupled_diag_eq_fromBlocks_blockDiagLeft, reindex_prodSumDistrib_fromBlocks_blockDiagLeft]

/-- **Modewise invertibility criterion for the coupled `2 × 2` Kronecker `α`-circulant
preconditioner** (`‖α‖ = 1`, `[NeZero N]`). -/
theorem isUnit_alphaCirculant_coupled_kronecker_iff (c : Fin N → ℂ) {α : ℂ} (hα : ‖α‖ = 1)
    (ΦP ΦQ ΨP ΨQ : Matrix J J ℂ) :
    IsUnit (fromBlocks (1 ⊗ₖ 1 + alphaCirculant N c α ⊗ₖ ΦP) (1 ⊗ₖ ΨP)
        (-1 ⊗ₖ ΨQ) (1 ⊗ₖ 1 + (alphaCirculant N c α)ᴴ ⊗ₖ ΦQ)) ↔
      ∀ l : Fin N, IsUnit (fromBlocks (1 + alphaEigenvalues N c α l • ΦP) ΨP
        (-ΨQ) (1 + star (alphaEigenvalues N c α l) • ΦQ)) := by
  rw [isUnit_iff_of_mul_eq_one (unitary_block_mul_conjTranspose (J := J) hα)
      (conjTranspose_block_mul_unitary (J := J) hα), alphaCirculant_coupled_kronecker_conj c hα,
    coupled_diag_eq_fromBlocks_blockDiagLeft, isUnit_fromBlocks_blockDiagLeft_iff]

/-- **Three-step parallel FFT inversion formula for the coupled `2 × 2` Kronecker `α`-circulant
preconditioner** (`‖α‖ = 1`, `[NeZero N]`). -/
theorem inv_alphaCirculant_coupled_kronecker_mulVec (c : Fin N → ℂ) {α : ℂ} (hα : ‖α‖ = 1)
    (ΦP ΦQ ΨP ΨQ : Matrix J J ℂ)
    (hH : ∀ l : Fin N, IsUnit (fromBlocks (1 + alphaEigenvalues N c α l • ΦP) ΨP
      (-ΨQ) (1 + star (alphaEigenvalues N c α l) • ΦQ))) (v w : Fin N × J → ℂ) :
    let U := posDFTMatrix N * alphaScaleDiag N α
    let d := alphaEigenvalues N c α
    let H : Fin N → Matrix (J ⊕ J) (J ⊕ J) ℂ := fun l ↦
      fromBlocks (1 + d l • ΦP) ΨP (-ΨQ) (1 + star (d l) • ΦQ)
    let r₁ : Fin N × J → ℂ := (U ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ v
    let s₁ : Fin N × J → ℂ := (U ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ w
    let sol : Fin N → J ⊕ J → ℂ := fun l ↦
      (H l)⁻¹ *ᵥ Sum.elim (fun j ↦ r₁ (l, j)) (fun j ↦ s₁ (l, j))
    let r₂ : Fin N × J → ℂ := fun p ↦ sol p.1 (Sum.inl p.2)
    let s₂ : Fin N × J → ℂ := fun p ↦ sol p.1 (Sum.inr p.2)
    let x : Fin N × J → ℂ := (Uᴴ ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ r₂
    let z : Fin N × J → ℂ := (Uᴴ ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ s₂
    (fromBlocks (1 ⊗ₖ 1 + alphaCirculant N c α ⊗ₖ ΦP) (1 ⊗ₖ ΨP)
        (-1 ⊗ₖ ΨQ) (1 ⊗ₖ 1 + (alphaCirculant N c α)ᴴ ⊗ₖ ΦQ))⁻¹ *ᵥ Sum.elim v w =
      Sum.elim x z := by
  intro U d H r₁ s₁ sol r₂ s₂ x z
  set P := fromBlocks (1 ⊗ₖ 1 + alphaCirculant N c α ⊗ₖ ΦP) (1 ⊗ₖ ΨP)
    (-1 ⊗ₖ ΨQ) (1 ⊗ₖ 1 + (alphaCirculant N c α)ᴴ ⊗ₖ ΦQ)
  refine inv_mulVec_eq_of_mulVec_eq
    ((isUnit_alphaCirculant_coupled_kronecker_iff c hα ΦP ΦQ ΨP ΨQ).mpr hH) ?_
  -- Step 1: Verify the modewise solve `(W P W*) *ᵥ [r₂; s₂] = [r₁; s₁]`.
  let W : Matrix ((Fin N × J) ⊕ (Fin N × J)) ((Fin N × J) ⊕ (Fin N × J)) ℂ :=
    fromBlocks (U ⊗ₖ 1) 0 0 (U ⊗ₖ 1)
  let Wstar : Matrix ((Fin N × J) ⊕ (Fin N × J)) ((Fin N × J) ⊕ (Fin N × J)) ℂ :=
    fromBlocks (Uᴴ ⊗ₖ 1) 0 0 (Uᴴ ⊗ₖ 1)
  have hWstarW : Wstar * W = 1 := conjTranspose_block_mul_unitary hα
  have hxz : Sum.elim x z = Wstar *ᵥ Sum.elim r₂ s₂ := by simp [Wstar, x, z, fromBlocks_mulVec]
  have hr₁s₁ : W *ᵥ Sum.elim v w = Sum.elim r₁ s₁ := by simp [W, r₁, s₁, fromBlocks_mulVec]
  have hmid : (W * P * Wstar) *ᵥ Sum.elim r₂ s₂ = Sum.elim r₁ s₁ := by
    rw [show W * P * Wstar = _ from alphaCirculant_coupled_kronecker_conj c hα ΦP ΦQ ΨP ΨQ,
      coupled_diag_eq_fromBlocks_blockDiagLeft, fromBlocks_mulVec]
    have hsol (l : Fin N) : H l *ᵥ Sum.elim (fun j ↦ r₂ (l, j)) (fun j ↦ s₂ (l, j)) =
        Sum.elim (fun j ↦ r₁ (l, j)) (fun j ↦ s₁ (l, j)) := by
      have heq : (Sum.elim (fun j ↦ r₂ (l, j)) (fun j ↦ s₂ (l, j)) : J ⊕ J → ℂ) = sol l := by
        ext (j | j) <;> rfl
      rw [heq]
      exact mulVec_inv_mulVec (hH l) _
    ext (⟨l, j⟩ | ⟨l, j⟩)
    · simpa [H, fromBlocks_mulVec, blockDiagLeft_mulVec] using congrFun (hsol l) (Sum.inl j)
    · simpa [H, fromBlocks_mulVec, blockDiagLeft_mulVec] using congrFun (hsol l) (Sum.inr j)
  -- Step 2: Undo `W` on both sides using `W* * W = 1`.
  calc P *ᵥ Sum.elim x z = P *ᵥ (Wstar *ᵥ Sum.elim r₂ s₂) := by rw [hxz]
    _ = (Wstar * W * P * Wstar) *ᵥ Sum.elim r₂ s₂ := by rw [hWstarW, Matrix.one_mul, mulVec_mulVec]
    _ = Wstar *ᵥ ((W * P * Wstar) *ᵥ Sum.elim r₂ s₂) := by simp only [mul_assoc, mulVec_mulVec]
    _ = Wstar *ᵥ (W *ᵥ Sum.elim v w) := by rw [hmid, hr₁s₁]
    _ = Sum.elim v w := by rw [mulVec_mulVec, hWstarW, one_mulVec]

private lemma alphaCirculant_kronecker_add_one_conj (c : Fin N → ℂ) {α : ℂ} (hα : α ≠ 0)
    (ΦP : Matrix J J ℂ) :
    (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (1 : Matrix J J ℂ) + alphaCirculant N c α ⊗ₖ ΦP =
      (((alphaScaleDiag N α)⁻¹ * (posDFTMatrix N)ᴴ) ⊗ₖ (1 : Matrix J J ℂ)) *
        blockDiagLeft (fun l ↦ 1 + alphaEigenvalues N c α l • ΦP) *
        ((posDFTMatrix N * alphaScaleDiag N α) ⊗ₖ (1 : Matrix J J ℂ)) := by
  rw [blockDiagLeft_add, ← one_kronecker_eq_blockDiagLeft, ← diagonal_kronecker_eq_blockDiagLeft,
    Matrix.mul_add, Matrix.add_mul]
  congr 1
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      alphaScale_conj_left_inv hα]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      alphaCirculant_diagonalization c hα]

omit [Fintype J] [DecidableEq J] in
private lemma alphaScale_adj_conj_left_inv {α : ℂ} (hα : α ≠ 0) :
    ((alphaScaleDiag N α)ᴴ * (posDFTMatrix N)ᴴ) *
        (posDFTMatrix N * ((alphaScaleDiag N α)ᴴ)⁻¹) = 1 := by
  have hunit : IsUnit (alphaScaleDiag N α)ᴴ.det := ((alphaScaleDiag N α)ᴴ.isUnit_iff_isUnit_det).mp
    ((isUnit_conjTranspose (alphaScaleDiag N α)).mpr (isUnit_alphaScaleDiag hα))
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (posDFTMatrix N)ᴴ, posDFTMatrix_conjTranspose_mul_self,
    Matrix.one_mul, mul_nonsing_inv _ hunit]

omit [Fintype J] [DecidableEq J] in
private lemma alphaScale_adj_conj_right_inv {α : ℂ} (hα : α ≠ 0) :
    (posDFTMatrix N * ((alphaScaleDiag N α)ᴴ)⁻¹) *
        ((alphaScaleDiag N α)ᴴ * (posDFTMatrix N)ᴴ) = 1 := by
  have hunit : IsUnit (alphaScaleDiag N α)ᴴ.det := ((alphaScaleDiag N α)ᴴ.isUnit_iff_isUnit_det).mp
    ((isUnit_conjTranspose (alphaScaleDiag N α)).mpr (isUnit_alphaScaleDiag hα))
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((alphaScaleDiag N α)ᴴ)⁻¹, nonsing_inv_mul _ hunit,
    Matrix.one_mul, posDFTMatrix_mul_conjTranspose_self]

private lemma conjTranspose_alphaCirculant_kronecker_add_one_conj (c : Fin N → ℂ) {α : ℂ}
    (hα : α ≠ 0) (ΦQ : Matrix J J ℂ) :
    (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (1 : Matrix J J ℂ) + (alphaCirculant N c α)ᴴ ⊗ₖ ΦQ =
      (((alphaScaleDiag N α)ᴴ * (posDFTMatrix N)ᴴ) ⊗ₖ (1 : Matrix J J ℂ)) *
        blockDiagLeft (fun l ↦ 1 + star (alphaEigenvalues N c α l) • ΦQ) *
        ((posDFTMatrix N * ((alphaScaleDiag N α)ᴴ)⁻¹) ⊗ₖ (1 : Matrix J J ℂ)) := by
  rw [blockDiagLeft_add, ← one_kronecker_eq_blockDiagLeft,
    show (fun l ↦ star (alphaEigenvalues N c α l) • ΦQ) =
      (fun l ↦ star (alphaEigenvalues N c α) l • ΦQ) from rfl,
    ← diagonal_kronecker_eq_blockDiagLeft, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      alphaScale_adj_conj_left_inv hα]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      conjTranspose_alphaCirculant_diagonalization c hα]

omit [NeZero N] in
private lemma similarity_blockDiagLeft_mulVec {U V : Matrix (Fin N) (Fin N) ℂ}
    (hUV : U * V = 1) (hVU : V * U = 1) (B : Fin N → Matrix J J ℂ) (v : Fin N × J → ℂ)
    (hB : ∀ l : Fin N, IsUnit (B l)) :
    let u₁ := (U ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ v
    let u₂ : Fin N × J → ℂ := fun p ↦ ((B p.1)⁻¹ *ᵥ fun j ↦ u₁ (p.1, j)) p.2
    let x := (V ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ u₂
    ((V ⊗ₖ (1 : Matrix J J ℂ)) * blockDiagLeft B * (U ⊗ₖ (1 : Matrix J J ℂ))) *ᵥ x = v := by
  intro u₁ u₂ x
  have hu₂ : blockDiagLeft B *ᵥ u₂ = u₁ := by
    ext ⟨l, j⟩
    rw [blockDiagLeft_mulVec]
    exact congrFun (mulVec_inv_mulVec (hB l) (fun j' ↦ u₁ (l, j'))) j
  simp only [x, Matrix.mul_assoc, mulVec_mulVec]
  rw [kronecker_one_mul_kronecker_one_eq_one hUV, Matrix.mul_one, ← mulVec_mulVec, hu₂]
  rw [show u₁ = (U ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ v from rfl, mulVec_mulVec,
    kronecker_one_mul_kronecker_one_eq_one hVU, one_mulVec]

/-- **Modewise invertibility criterion for the block-triangular `2 × 2` Kronecker `α`-circulant
preconditioner** (`ΨQ = 0`) for arbitrary `α ≠ 0` and `[NeZero N]`. -/
theorem isUnit_alphaCirculant_triangular_kronecker_iff (c : Fin N → ℂ) {α : ℂ} (hα : α ≠ 0)
    (ΦP ΦQ ΨP : Matrix J J ℂ) :
    IsUnit (fromBlocks (1 ⊗ₖ 1 + alphaCirculant N c α ⊗ₖ ΦP) (1 ⊗ₖ ΨP)
        0 (1 ⊗ₖ 1 + (alphaCirculant N c α)ᴴ ⊗ₖ ΦQ)) ↔
      (∀ l : Fin N, IsUnit (1 + alphaEigenvalues N c α l • ΦP)) ∧
        (∀ l : Fin N, IsUnit (1 + star (alphaEigenvalues N c α l) • ΦQ)) := by
  rw [isUnit_fromBlocks_zero₂₁, alphaCirculant_kronecker_add_one_conj c hα ΦP,
    conjTranspose_alphaCirculant_kronecker_add_one_conj c hα ΦQ,
    ← isUnit_iff_of_mul_eq_one
      (kronecker_one_mul_kronecker_one_eq_one (J := J) (alphaScale_conj_left_inv hα))
      (kronecker_one_mul_kronecker_one_eq_one (J := J) (alphaScale_conj_right_inv hα)),
    ← isUnit_iff_of_mul_eq_one
      (kronecker_one_mul_kronecker_one_eq_one (J := J) (alphaScale_adj_conj_left_inv hα))
      (kronecker_one_mul_kronecker_one_eq_one (J := J) (alphaScale_adj_conj_right_inv hα)),
    isUnit_blockDiagLeft_iff, isUnit_blockDiagLeft_iff]

/-- **Two-phase back-substitution FFT inversion formula for the block-triangular `2 × 2` Kronecker
`α`-circulant preconditioner** (`ΨQ = 0`) for arbitrary `α ≠ 0` and `[NeZero N]`. -/
theorem inv_alphaCirculant_triangular_kronecker_mulVec (c : Fin N → ℂ) {α : ℂ} (hα : α ≠ 0)
    (ΦP ΦQ ΨP : Matrix J J ℂ) (hP : ∀ l : Fin N, IsUnit (1 + alphaEigenvalues N c α l • ΦP))
    (hQ : ∀ l : Fin N, IsUnit (1 + star (alphaEigenvalues N c α l) • ΦQ)) (v w : Fin N × J → ℂ) :
    let d := alphaEigenvalues N c α
    let s₁ := ((posDFTMatrix N * ((alphaScaleDiag N α)ᴴ)⁻¹) ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ w
    let s₂ : Fin N × J → ℂ := fun p ↦ ((1 + star (d p.1) • ΦQ)⁻¹ *ᵥ fun j ↦ s₁ (p.1, j)) p.2
    let z := (((alphaScaleDiag N α)ᴴ * (posDFTMatrix N)ᴴ) ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ s₂
    let r₁ := v - ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ ΨP) *ᵥ z
    let r₂ := ((posDFTMatrix N * alphaScaleDiag N α) ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ r₁
    let r₃ : Fin N × J → ℂ := fun p ↦ ((1 + d p.1 • ΦP)⁻¹ *ᵥ fun j ↦ r₂ (p.1, j)) p.2
    let x := (((alphaScaleDiag N α)⁻¹ * (posDFTMatrix N)ᴴ) ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ r₃
    (fromBlocks (1 ⊗ₖ 1 + alphaCirculant N c α ⊗ₖ ΦP) (1 ⊗ₖ ΨP)
        0 (1 ⊗ₖ 1 + (alphaCirculant N c α)ᴴ ⊗ₖ ΦQ))⁻¹ *ᵥ Sum.elim v w = Sum.elim x z := by
  intro d s₁ s₂ z r₁ r₂ r₃ x
  refine inv_mulVec_eq_of_mulVec_eq
    ((isUnit_alphaCirculant_triangular_kronecker_iff c hα ΦP ΦQ ΨP).mpr ⟨hP, hQ⟩) ?_
  -- Step 1: Solve the bottom-right adjoint block `A₂₂ *ᵥ z = w`.
  have hz : (1 ⊗ₖ 1 + (alphaCirculant N c α)ᴴ ⊗ₖ ΦQ) *ᵥ z = w := by
    rw [conjTranspose_alphaCirculant_kronecker_add_one_conj c hα ΦQ]
    exact similarity_blockDiagLeft_mulVec
      (alphaScale_adj_conj_right_inv hα) (alphaScale_adj_conj_left_inv hα)
      (fun l ↦ 1 + star (d l) • ΦQ) w hQ
  -- Step 2: Back-substitute and solve the top-left forward block `A₁₁ *ᵥ x = r₁`.
  have hx : (1 ⊗ₖ 1 + alphaCirculant N c α ⊗ₖ ΦP) *ᵥ x = r₁ := by
    rw [alphaCirculant_kronecker_add_one_conj c hα ΦP]
    exact similarity_blockDiagLeft_mulVec
      (alphaScale_conj_right_inv hα) (alphaScale_conj_left_inv hα)
      (fun l ↦ 1 + d l • ΦP) r₁ hP
  rw [fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add]
  rw [hz, hx, show r₁ = v - (1 ⊗ₖ ΨP) *ᵥ z from rfl, sub_add_cancel]

end SimultaneousUnitaryAndKroneckerPrecond

/-! ### Section 4: Low-rank perturbation spectrum clustering -/

section LowRankPerturbationSpectrum

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- For an invertible preconditioner `P`, `(P⁻¹ * A - 1).rank = (A - P).rank`. -/
theorem rank_inv_mul_sub_one_eq {P A : Matrix ι ι K} (hP : IsUnit P) :
    (P⁻¹ * A - 1).rank = (A - P).rank := by
  have hdet : IsUnit P.det := (P.isUnit_iff_isUnit_det).mp hP
  have h1 : P⁻¹ * A - 1 = P⁻¹ * (A - P) := by rw [Matrix.mul_sub, nonsing_inv_mul P hdet]
  have h2 : A - P = P * (P⁻¹ * A - 1) := by
    rw [h1, ← Matrix.mul_assoc, mul_nonsing_inv P hdet, Matrix.one_mul]
  exact le_antisymm (h1 ▸ rank_mul_le_right P⁻¹ (A - P)) (h2 ▸ rank_mul_le_right P (P⁻¹ * A - 1))

/-- Rank upper bound `(P⁻¹ * A - 1).rank ≤ (A - P).rank` for invertible `P`. -/
theorem rank_inv_mul_sub_one_le {P A : Matrix ι ι K} (hP : IsUnit P) :
    (P⁻¹ * A - 1).rank ≤ (A - P).rank :=
  (rank_inv_mul_sub_one_eq hP).le

private lemma eigenspace_mulVecLin_one_eq_ker (M : Matrix ι ι K) :
    Module.End.eigenspace M.mulVecLin 1 = LinearMap.ker (M - 1).mulVecLin := by
  ext v
  simp only [Module.End.mem_eigenspace_iff, one_smul, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]

/-- Exact geometric multiplicity of eigenvalue `1` of `P⁻¹ * A`. -/
theorem finrank_eigenspace_inv_mul_one {P A : Matrix ι ι K} (hP : IsUnit P) :
    Module.finrank K (Module.End.eigenspace (P⁻¹ * A).mulVecLin 1) =
      Fintype.card ι - (A - P).rank := by
  rw [eigenspace_mulVecLin_one_eq_ker]
  have hrn := LinearMap.finrank_range_add_finrank_ker (P⁻¹ * A - 1).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, rank_inv_mul_sub_one_eq hP,
    Module.finrank_fintype_fun_eq_card] at hrn
  omega

/-- **Algebraic multiplicity bound**: eigenvalue `1` has root multiplicity at least
`Fintype.card ι - (A - P).rank` in `(Matrix.charpoly (P⁻¹ * A))`. -/
theorem sub_rank_le_rootMultiplicity_charpoly_one {P A : Matrix ι ι K} (hP : IsUnit P) :
    Fintype.card ι - (A - P).rank ≤ (Matrix.charpoly (P⁻¹ * A)).rootMultiplicity 1 := by
  rw [← finrank_eigenspace_inv_mul_one hP, ← Matrix.charpoly_mulVecLin]
  exact LinearMap.finrank_eigenspace_le (P⁻¹ * A).mulVecLin 1

/-- **Multiset non-unit root count bound**: at most `(A - P).rank` roots of
`Matrix.charpoly (P⁻¹ * A)` (counted with multiplicity in `K`) differ from `1`. -/
theorem card_filter_ne_one_roots_charpoly_inv_mul_le [DecidableEq K] {P A : Matrix ι ι K}
    (hP : IsUnit P) :
    (((Matrix.charpoly (P⁻¹ * A)).roots).filter (· ≠ 1)).card ≤ (A - P).rank := by
  set p := Matrix.charpoly (P⁻¹ * A)
  have hpart := congrArg Multiset.card (Multiset.filter_add_not (· ≠ (1 : K)) p.roots)
  rw [Multiset.card_add] at hpart
  have hcnt : (Multiset.filter (fun x : K ↦ ¬ x ≠ 1) p.roots).card = p.rootMultiplicity 1 := by
    rw [Multiset.filter_congr (p := fun x : K ↦ ¬ x ≠ 1) (q := (1 = ·))
        fun x _ ↦ by simp [eq_comm],
      ← Multiset.count_eq_card_filter_eq, Polynomial.count_roots]
  have hdeg : p.roots.card ≤ Fintype.card ι :=
    (Polynomial.card_roots' p).trans_eq (Matrix.charpoly_natDegree_eq_dim (P⁻¹ * A))
  have hmult : Fintype.card ι - (A - P).rank ≤ p.rootMultiplicity 1 :=
    sub_rank_le_rootMultiplicity_charpoly_one (A := A) hP
  have hrk : (A - P).rank ≤ Fintype.card ι := rank_le_card_height (A - P)
  omega

private lemma mem_spectrum_iff_mem_roots_charpoly (M : Matrix ι ι K) (μ : K) :
    μ ∈ spectrum K M ↔ μ ∈ M.charpoly.roots := by
  rw [spectrum.mem_iff, show algebraMap K (Matrix ι ι K) μ = Matrix.scalar ι μ by
      ext i j; simp [Algebra.algebraMap_eq_smul_one, Matrix.scalar_apply, diagonal_apply,
        Matrix.one_apply],
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← Matrix.eval_charpoly,
    Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero, Polynomial.IsRoot.def]

/-- **Distinct non-unit spectrum cardinality bound**: `P⁻¹ * A` has at most `(A - P).rank`
distinct eigenvalues in `K` different from `1`. -/
theorem ncard_spectrum_inv_mul_diff_one_le {P A : Matrix ι ι K} (hP : IsUnit P) :
    (spectrum K (P⁻¹ * A) \ {1}).ncard ≤ (A - P).rank := by
  classical
  let s : Finset K := (((Matrix.charpoly (P⁻¹ * A)).roots).filter (· ≠ 1)).toFinset
  rw [show spectrum K (P⁻¹ * A) \ {1} = (s : Set K) by
    ext μ; simp [s, Set.mem_sdiff, mem_spectrum_iff_mem_roots_charpoly], Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (card_filter_ne_one_roots_charpoly_inv_mul_le hP)

omit [Fintype ι] in
/-- **Two-row `2 × 2` block Kronecker perturbation rank bound**. -/
theorem rank_fromBlocks_single_kronecker_le_two_mul_card [Finite ι] {J : Type*} [Fintype J]
    (i₁ i₂ k₁ k₂ k₃ : ι) (M₁₁ M₂₁ M₂₂ : Matrix J J K) :
    (fromBlocks (single i₁ k₁ (1 : K) ⊗ₖ M₁₁) 0
      (single i₂ k₂ (1 : K) ⊗ₖ M₂₁) (single i₂ k₃ (1 : K) ⊗ₖ M₂₂)).rank ≤ 2 * Fintype.card J := by
  classical
  let L : Matrix ((ι × J) ⊕ (ι × J)) (J ⊕ J) K :=
    fromBlocks (Matrix.of fun (p : ι × J) (j' : J) ↦ if i₁ = p.1 ∧ p.2 = j' then (1 : K) else 0)
      0 0 (Matrix.of fun (p : ι × J) (j' : J) ↦ if i₂ = p.1 ∧ p.2 = j' then (1 : K) else 0)
  let R : Matrix (J ⊕ J) ((ι × J) ⊕ (ι × J)) K :=
    fromBlocks (Matrix.of fun (j' : J) (q : ι × J) ↦ if k₁ = q.1 then M₁₁ j' q.2 else 0) 0
      (Matrix.of fun (j' : J) (q : ι × J) ↦ if k₂ = q.1 then M₂₁ j' q.2 else 0)
      (Matrix.of fun (j' : J) (q : ι × J) ↦ if k₃ = q.1 then M₂₂ j' q.2 else 0)
  have hblock (a b : ι) (M : Matrix J J K) :
      single a b (1 : K) ⊗ₖ M =
        (Matrix.of fun (p : ι × J) (j' : J) ↦ if a = p.1 ∧ p.2 = j' then (1 : K) else 0) *
          (Matrix.of fun (j' : J) (q : ι × J) ↦ if b = q.1 then M j' q.2 else 0) := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    rw [Matrix.mul_apply, kroneckerMap_apply, single_apply, Finset.sum_eq_single j]
    · dsimp only [of_apply]
      simp only [and_true]
      split_ifs <;> first | tauto | simp
    · intro c _ hc
      simp [of_apply, hc.symm]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  have hLR : fromBlocks (single i₁ k₁ (1 : K) ⊗ₖ M₁₁) 0
      (single i₂ k₂ (1 : K) ⊗ₖ M₂₁) (single i₂ k₃ (1 : K) ⊗ₖ M₂₂) = L * R := by
    simp only [L, R, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [← hblock, ← hblock, ← hblock]
  rw [hLR]
  exact (rank_mul_le_left L R).trans
    ((rank_le_card_width L).trans_eq (by rw [Fintype.card_sum, two_mul]))

/-- **Space–time coupled Kronecker perturbation rank bound** (`≤ 2 * Fintype.card J`). -/
theorem rank_twistedShift_coupled_kronecker_sub_le {N : ℕ} [NeZero N] {J : Type*} [Fintype J]
    [DecidableEq J] (α : ℂ) (ΦP ΦQ ΨP ΨQ ΔΨ : Matrix J J ℂ) :
    let B : Matrix (Fin N) (Fin N) ℂ := -subdiagShift N
    let C : Matrix (Fin N) (Fin N) ℂ := -twistedShift N α
    let E : Matrix (Fin N) (Fin N) ℂ := single ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
      ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ 1
    let Atilde := fromBlocks (1 ⊗ₖ 1 + B ⊗ₖ ΦP) (1 ⊗ₖ ΨP)
      (-1 ⊗ₖ ΨQ + E ⊗ₖ ΔΨ) (1 ⊗ₖ 1 + Bᴴ ⊗ₖ ΦQ)
    let P := fromBlocks (1 ⊗ₖ 1 + C ⊗ₖ ΦP) (1 ⊗ₖ ΨP) (-1 ⊗ₖ ΨQ) (1 ⊗ₖ 1 + Cᴴ ⊗ₖ ΦQ)
    (Atilde - P).rank ≤ 2 * Fintype.card J := by
  intro B C E Atilde P
  set i₀ : Fin N := ⟨0, NeZero.pos N⟩
  set i₁ : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  -- Step 1: Isolate the corner differences `B - C` and `Bᴴ - Cᴴ` as rank-one matrix units.
  have hBC : B - C = α • single i₀ i₁ 1 := by
    rw [show C = B - α • single i₀ i₁ 1 from neg_twistedShift_eq_neg_subdiagShift_sub_single N α]
    abel
  have hBCstar : Bᴴ - Cᴴ = star α • single i₁ i₀ 1 := by
    rw [← conjTranspose_sub, hBC, conjTranspose_smul]
    ext i j
    simp only [conjTranspose_apply, Matrix.smul_apply, single_apply]
    by_cases h : i₀ = j ∧ i₁ = i <;> simp [h, and_comm]
  have hsub_kron (X Y : Matrix (Fin N) (Fin N) ℂ) (M : Matrix J J ℂ) :
      X ⊗ₖ M - Y ⊗ₖ M = (X - Y) ⊗ₖ M := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [sub_mul]
  -- Step 2: Assemble `Atilde - P` in two-row Kronecker unit form and apply the rank bound.
  have h11 : ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (1 : Matrix J J ℂ) + B ⊗ₖ ΦP) -
      ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (1 : Matrix J J ℂ) + C ⊗ₖ ΦP) =
      single i₀ i₁ (1 : ℂ) ⊗ₖ (α • ΦP) := by
    rw [add_sub_add_left_eq_sub, hsub_kron, hBC, Matrix.smul_kronecker, Matrix.kronecker_smul]
  have h22 : ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (1 : Matrix J J ℂ) + Bᴴ ⊗ₖ ΦQ) -
      ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (1 : Matrix J J ℂ) + Cᴴ ⊗ₖ ΦQ) =
      single i₁ i₀ (1 : ℂ) ⊗ₖ (star α • ΦQ) := by
    rw [add_sub_add_left_eq_sub, hsub_kron, hBCstar, Matrix.smul_kronecker, Matrix.kronecker_smul]
  rw [show Atilde - P = fromBlocks (single i₀ i₁ (1 : ℂ) ⊗ₖ (α • ΦP)) 0
      (single i₁ i₁ (1 : ℂ) ⊗ₖ ΔΨ) (single i₁ i₀ (1 : ℂ) ⊗ₖ (star α • ΦQ)) from by
    ext (p | p) (q | q)
    · exact congrFun (congrFun h11 p) q
    · exact sub_self _
    · exact add_sub_cancel_left _ _
    · exact congrFun (congrFun h22 p) q]
  exact rank_fromBlocks_single_kronecker_le_two_mul_card i₀ i₁ i₁ i₁ i₀ (α • ΦP) ΔΨ (star α • ΦQ)

end LowRankPerturbationSpectrum

/-! ### Section 5: Nontrivial branch-cut, non-normality, and tightness witnesses -/

section Witnesses

/-- Positive `Fin 2` unit-circle branch-cut witness (`α = -1`, `c = ![1, -1]`) and non-unitary
contrast (`α = 1 / 4`). -/
theorem alphaCirculant_fin_two_neg_one_witness :
    let c : Fin 2 → ℂ := ![1, -1]
    let U := posDFTMatrix 2 * alphaScaleDiag 2 (-1)
    (-1 : ℂ) ^ (1 / (2 : ℂ)) = Complex.I ∧
      alphaScaleDiag 2 (-1) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      alphaEigenvalues 2 c (-1) 0 = 1 - Complex.I ∧
      alphaEigenvalues 2 c (-1) 1 = 1 + Complex.I ∧
      alphaCirculant 2 c (-1) = Uᴴ * diagonal (alphaEigenvalues 2 c (-1)) * U ∧
      (alphaCirculant 2 c (-1))ᴴ = Uᴴ * diagonal (star (alphaEigenvalues 2 c (-1))) * U ∧
      alphaScaleDiag 2 (1 / 4 : ℂ) ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  dsimp only
  set c : Fin 2 → ℂ := ![1, -1]
  have hnorm : ‖(-1 : ℂ)‖ = 1 := by simp
  -- Step 1: Compute the principal square root `(-1)^(1/2) = i` and the two eigenvalues `1 ∓ i`.
  have hroot : (-1 : ℂ) ^ (1 / (2 : ℂ)) = Complex.I := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
      show (Real.pi : ℂ) * Complex.I * (1 / (2 : ℂ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hlam (k : Fin 2) : alphaEigenvalues 2 c (-1) k =
      1 - Complex.I * Complex.exp ((k : ℂ) * Real.pi * Complex.I) := by
    rw [alphaEigenvalues_def, Fin.sum_univ_two]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, pow_zero,
      pow_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, Complex.exp_zero,
      mul_one, hroot]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 2 = (k : ℂ) * Real.pi * Complex.I by ring]
    ring
  -- Step 2: Combine the unitary diagonalizations with the non-unitary `α = 1/4` contrast.
  refine ⟨hroot, alphaScaleDiag_mem_unitaryGroup hnorm,
    posDFTMatrix_mul_alphaScaleDiag_mem_unitaryGroup hnorm, by rw [hlam]; simp,
    by rw [hlam]; simp [Complex.exp_pi_mul_I], alphaCirculant_unitary_diagonalization c hnorm,
    conjTranspose_alphaCirculant_unitary_diagonalization c hnorm, fun hmem ↦ ?_⟩
  have hmul := Matrix.mem_unitaryGroup_iff.mp hmem
  rw [star_eq_conjTranspose, alphaScaleDiag_def, diagonal_conjTranspose,
    diagonal_mul_diagonal] at hmul
  have h11 := congrFun (congrFun hmul 1) 1
  have hpos : (0 : ℝ) < 1 / 4 := by norm_num
  have hrpow : (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hquarter : (1 / 4 : ℂ) ^ (1 / (2 : ℂ)) = (1 / 2 : ℂ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
      show (1 / (2 : ℂ)) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hpos.le, hrpow, Complex.ofReal_div]
  rw [diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Fin.val_one, pow_one,
    Nat.cast_ofNat, hquarter] at h11
  norm_num at h11

/-- Negative `Fin 2` non-normality witness (`α = 2`, `‖α‖ ≠ 1`): `C * Cᴴ ≠ Cᴴ * C`, refuting
simultaneous unitary diagonalizability when `‖α‖ ≠ 1`. -/
theorem alphaCirculant_fin_two_not_normal_witness :
    let C := alphaCirculant 2 (![0, 1] : Fin 2 → ℂ) 2
    C * Cᴴ ≠ Cᴴ * C ∧ ¬ ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (d₁ d₂ : Fin 2 → ℂ),
        U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        C = Uᴴ * diagonal d₁ * U ∧ Cᴴ = Uᴴ * diagonal d₂ * U := by
  dsimp only
  set C := alphaCirculant 2 (![0, 1] : Fin 2 → ℂ) 2
  have hne : C * Cᴴ ≠ Cᴴ * C := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [C, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      alphaCirculant_apply] at h00
    norm_num at h00
  refine ⟨hne, fun ⟨U, d₁, d₂, hU, hC, hCstar⟩ ↦ hne ?_⟩
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  calc C * Cᴴ = (Uᴴ * diagonal d₁ * U) * (Uᴴ * diagonal d₂ * U) := by rw [hCstar, hC]
    _ = Uᴴ * (diagonal d₁ * diagonal d₂) * U := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]
    _ = Uᴴ * (diagonal d₂ * diagonal d₁) * U := by
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal,
          show (fun i ↦ d₁ i * d₂ i) = (fun i ↦ d₂ i * d₁ i) from funext fun i ↦ mul_comm _ _]
    _ = (Uᴴ * diagonal d₂ * U) * (Uᴴ * diagonal d₁ * U) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]
    _ = Cᴴ * C := by rw [← hCstar, ← hC]

/-- Tightness witness on `Fin 3` over `ℚ` (`P = 1`, `A = diagonal ![2, 3, 1]`): every inequality
in low-rank perturbation eigenvalue clustering holds with equality. -/
theorem spectrum_inv_mul_diff_one_fin_three_tight_witness :
    let P : Matrix (Fin 3) (Fin 3) ℚ := 1
    let A : Matrix (Fin 3) (Fin 3) ℚ := diagonal ![2, 3, 1]
    IsUnit P ∧ (A - P).rank = 2 ∧
      (Matrix.charpoly (P⁻¹ * A)).rootMultiplicity 1 = 1 ∧
      (((Matrix.charpoly (P⁻¹ * A)).roots).filter (· ≠ 1)).card = 2 ∧
      (spectrum ℚ (P⁻¹ * A) \ {1}).ncard = 2 := by
  dsimp only
  set P : Matrix (Fin 3) (Fin 3) ℚ := 1
  set A : Matrix (Fin 3) (Fin 3) ℚ := diagonal ![2, 3, 1]
  -- Step 1: Evaluate `(A - P).rank`, `A.charpoly`, and `rootMultiplicity 1`.
  have hPA : P⁻¹ * A = A := by simp [P]
  have hdiff : A - P = diagonal ![1, 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, P] <;> norm_num
  have hrk : (A - P).rank = 2 := by rw [hdiff, rank_diagonal]; decide
  have hchar : A.charpoly = (Polynomial.X - Polynomial.C 2) *
      ((Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C 1)) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]
  have hmult : A.charpoly.rootMultiplicity 1 = 1 := by
    rw [hchar, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 2)
          (mul_ne_zero (Polynomial.X_sub_C_ne_zero 3) (Polynomial.X_sub_C_ne_zero 1))),
      Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 3)
        (Polynomial.X_sub_C_ne_zero 1)), Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
    norm_num
  -- Step 2: Pin `{2, 3} ⊆ spectrum ℚ A \ {1}` against the upper bounds from Section 4.
  have hspec (q : ℚ) (hq : q = 2 ∨ q = 3) : q ∈ spectrum ℚ A \ {1} := by
    rw [Set.mem_sdiff, mem_spectrum_iff_mem_roots_charpoly,
      Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero, Polynomial.IsRoot.def, hchar]
    rcases hq with rfl | rfl <;> norm_num
  have hge : 2 ≤ (spectrum ℚ A \ {1}).ncard := by
    have hsub : ({2, 3} : Set ℚ) ⊆ spectrum ℚ A \ {1} := fun x hx ↦ by
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact hspec 2 (Or.inl rfl)
      · rw [Set.mem_singleton_iff.mp hx']; exact hspec 3 (Or.inr rfl)
    calc 2 = ({2, 3} : Set ℚ).ncard := by rw [Set.ncard_pair (by norm_num)]
      _ ≤ (spectrum ℚ A \ {1}).ncard := Set.ncard_le_ncard hsub A.finite_spectrum.sdiff
  have hncard_le := ncard_spectrum_inv_mul_diff_one_le (P := P) (A := A) isUnit_one
  have hroots_le := card_filter_ne_one_roots_charpoly_inv_mul_le (P := P) (A := A) isUnit_one
  have hncard_roots : (spectrum ℚ A \ {1}).ncard ≤ (A.charpoly.roots.filter (· ≠ 1)).card := by
    let s : Finset ℚ := (A.charpoly.roots.filter (· ≠ 1)).toFinset
    rw [show spectrum ℚ A \ {1} = (s : Set ℚ) by
      ext μ; simp [s, Set.mem_sdiff, mem_spectrum_iff_mem_roots_charpoly], Set.ncard_coe_finset]
    exact Multiset.toFinset_card_le _
  rw [hPA] at hncard_le hroots_le ⊢
  rw [hrk] at hncard_le hroots_le
  exact ⟨isUnit_one, hrk, hmult, le_antisymm hroots_le (hge.trans hncard_roots),
    le_antisymm hncard_le hge⟩

end Witnesses

end Matrix
