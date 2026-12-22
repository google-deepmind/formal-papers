module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Inertia
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Quotient
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank

/-!
# Trace-Inverse Inequalities, Operator Convexity, and Spectral Minimization

This module develops the Schur-complement, Loewner-order, and spectral theory of matrix inverses
and their traces for positive-definite matrices over an `RCLike` field `𝕜` (`ℝ` or `ℂ`):

1. **Schur-complement diagonal reciprocal and trace-inverse inequality**:
   For a positive-definite matrix `B : Matrix n n 𝕜`, the reciprocal `(B⁻¹ i i)⁻¹` of each diagonal
   entry of `B⁻¹` equals the scalar Schur complement of the complementary principal submatrix
   (`Matrix.PosDef.inv_inv_apply_self_eq_sub'`, generalizing `TauCeti`'s real-valued
   `Matrix.PosDef.inv_inv_apply_self_eq_sub` to `[RCLike 𝕜]`). Positive definiteness of the
   complementary principal submatrix yields `(RCLike.re (B i i))⁻¹ ≤ RCLike.re (B⁻¹ i i)`
   (`Matrix.PosDef.inv_diag_ge_inv`) with equality if and only if column `i` vanishes off the
   diagonal (`Matrix.PosDef.inv_diag_eq_inv_iff`). Summing over `i : n` gives
   `∑ i, (RCLike.re (B i i))⁻¹ ≤ RCLike.re (B⁻¹).trace` (`Matrix.PosDef.sum_inv_diag_le_trace_inv`)
   with equality if and only if `B.IsDiag` (`Matrix.PosDef.sum_inv_diag_eq_trace_inv_iff`).

2. **Isotropic trace-inverse bound and equality rigidity**:
   For any positive-definite matrix `B : Matrix n n 𝕜`,
   `(Fintype.card n : ℝ) ^ 2 ≤ RCLike.re B.trace * RCLike.re (B⁻¹).trace`
   (`Matrix.PosDef.card_sq_le_trace_mul_trace_inv`), with equality for `[Nonempty n]` if and only
   if `B` is a positive scalar multiple of the identity
   (`Matrix.PosDef.card_sq_eq_trace_mul_trace_inv_iff`).

3. **Block-Schur operator convexity and strict convexity of `B ↦ RCLike.re (B⁻¹).trace`**:
   Using the positive semidefiniteness of the block matrix `fromBlocks B 1 1 B⁻¹`
   (`Matrix.PosDef.posSemidef_fromBlocks_one_inv`), matrix inversion is operator-convex on the
   positive-definite cone (`Matrix.PosDef.inv_convex_comb_sub_posSemidef`), and the functional
   `B ↦ RCLike.re (B⁻¹).trace` is convex (`Matrix.PosDef.trace_inv_convex_comb_le`) and strictly
   convex (`Matrix.PosDef.trace_inv_strict_convex_comb_lt`).

4. **Spectral trace-inverse minimizer**:
   For a Hermitian matrix `A : Matrix n n 𝕜`, `Matrix.IsHermitian.invSqrt` defines the spectral
   inverse square root `A^{-1/2}` (`Matrix.IsHermitian.invSqrt_def`,
   `Matrix.IsHermitian.isHermitian_invSqrt`), which is positive definite when `A` is positive
   definite (`Matrix.PosDef.invSqrt_posDef`). For positive-definite `A, S : Matrix n n 𝕜` and
   `lam > 0`, the variational objective `RCLike.re (A * S).trace + lam * RCLike.re (S⁻¹).trace`
   is bounded below by `2 * Real.sqrt lam * ∑ i, Real.sqrt (hA.1.eigenvalues i)`
   (`Matrix.PosDef.spectralTraceInv_le`) with unique minimizer `S = Real.sqrt lam • hA.1.invSqrt`
   (`Matrix.PosDef.spectralTraceInv_eq_iff`). Uniqueness of positive-definite square roots
   (`Matrix.PosDef.eq_of_sq_eq`, `Matrix.PosDef.invSqrt_eq_of_sq_eq_inv`) characterizes `A^{-1/2}`
   in any unitary eigenbasis (`Matrix.PosDef.invSqrt_eq_unitary_conj_diagonal`).

5. **Non-vacuity and sharpness witnesses on `Fin 2`**:
   Explicit complex Hermitian and real diagonal `2 × 2` witnesses separating diagonal and
   non-diagonal inverses, isotropic and non-isotropic traces, strict convexity, and spectral
   minimization.

## Main declarations

* `Matrix.PosDef.inv_inv_apply_self_eq_sub'`, `Matrix.PosDef.inv_diag_ge_inv`,
  `Matrix.PosDef.inv_diag_eq_inv_iff`, `Matrix.PosDef.sum_inv_diag_le_trace_inv`,
  `Matrix.PosDef.sum_inv_diag_eq_trace_inv_iff`.
* `Matrix.PosDef.card_sq_le_trace_mul_trace_inv`,
  `Matrix.PosDef.card_sq_eq_trace_mul_trace_inv_iff`.
* `Matrix.PosDef.posSemidef_fromBlocks_one_inv`,
  `Matrix.PosDef.inv_convex_comb_sub_posSemidef`,
  `Matrix.PosDef.trace_inv_convex_comb_le`,
  `Matrix.PosDef.trace_inv_strict_convex_comb_lt`.
* `Matrix.IsHermitian.invSqrt`, `Matrix.IsHermitian.invSqrt_def`,
  `Matrix.IsHermitian.isHermitian_invSqrt`, `Matrix.PosDef.invSqrt_posDef`,
  `Matrix.PosDef.invSqrt_sq_eq_inv`, `Matrix.PosDef.invSqrt_conj_self`,
  `Matrix.PosDef.eq_of_sq_eq`, `Matrix.PosDef.invSqrt_eq_of_sq_eq_inv`,
  `Matrix.PosDef.invSqrt_eq_unitary_conj_diagonal`,
  `Matrix.PosDef.spectralTraceInv_le`, `Matrix.PosDef.spectralTraceInv_eq_iff`.
* `Matrix.exists_posDef_sum_inv_diag_lt_trace_inv_fin2`,
  `Matrix.exists_posDef_isDiag_sum_inv_diag_eq_trace_inv_fin2`,
  `Matrix.exists_posDef_isotropic_trace_mul_trace_inv_eq_fin2`,
  `Matrix.exists_spectralTraceInv_minimizer_fin2`.

## References

* Zixiang Ren, Xianxin Song, Yuan Fang, Ling Qiu, Jie Xu, *Fundamental CRB-Rate Tradeoff in
  Multi-antenna Multicast Channel with ISAC*, arXiv:2205.15615 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace Matrix

section Helpers

private lemma isHermitian_diag_eq_ofReal {𝕜 n : Type*} [RCLike 𝕜]
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) (i : n) :
    (RCLike.re (H i i) : 𝕜) = H i i :=
  RCLike.conj_eq_iff_re.mp (hH.apply i i)

private lemma isHermitian_trace_eq_ofReal {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    (RCLike.re H.trace : 𝕜) = H.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ isHermitian_diag_eq_ofReal hH i

private lemma re_trace_eq_sum_re_diag {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (M : Matrix n n 𝕜) :
    RCLike.re M.trace = ∑ i : n, RCLike.re (M i i) := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]

private lemma unitary_mul_star {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) :
    (U : Matrix n n 𝕜) * star (U : Matrix n n 𝕜) = 1 := by
  simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self U

private lemma unitary_star_mul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) :
    star (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜) = 1 := by
  simpa only [Unitary.coe_star] using Unitary.coe_star_mul_self U

private lemma unitary_conj_diagonal_mul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) (d₁ d₂ : n → 𝕜) :
    ((U : Matrix n n 𝕜) * diagonal d₁ * star (U : Matrix n n 𝕜)) *
        ((U : Matrix n n 𝕜) * diagonal d₂ * star (U : Matrix n n 𝕜)) =
      (U : Matrix n n 𝕜) * diagonal (fun i ↦ d₁ i * d₂ i) * star (U : Matrix n n 𝕜) := by
  calc
    ((U : Matrix n n 𝕜) * diagonal d₁ * star (U : Matrix n n 𝕜)) *
        ((U : Matrix n n 𝕜) * diagonal d₂ * star (U : Matrix n n 𝕜))
      = (U : Matrix n n 𝕜) * diagonal d₁ * (star (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)) *
          diagonal d₂ * star (U : Matrix n n 𝕜) := by
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n 𝕜) * (diagonal d₁ * diagonal d₂) * star (U : Matrix n n 𝕜) := by
        rw [unitary_star_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n 𝕜) * diagonal (fun i ↦ d₁ i * d₂ i) * star (U : Matrix n n 𝕜) := by
        rw [diagonal_mul_diagonal]

private lemma trace_unitary_conj_diagonal_mul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) (d : n → 𝕜) (M : Matrix n n 𝕜) :
    (((U : Matrix n n 𝕜) * diagonal d * star (U : Matrix n n 𝕜)) * M).trace =
      ∑ i : n, d i * (star (U : Matrix n n 𝕜) * M * (U : Matrix n n 𝕜)) i i := by
  have hcyc : (((U : Matrix n n 𝕜) * diagonal d * star (U : Matrix n n 𝕜)) * M).trace =
      (diagonal d * (star (U : Matrix n n 𝕜) * M * (U : Matrix n n 𝕜))).trace := by
    calc
      (((U : Matrix n n 𝕜) * diagonal d * star (U : Matrix n n 𝕜)) * M).trace
        = ((U : Matrix n n 𝕜) * (diagonal d * (star (U : Matrix n n 𝕜) * M))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((diagonal d * (star (U : Matrix n n 𝕜) * M)) * (U : Matrix n n 𝕜)).trace :=
          trace_mul_comm _ _
      _ = (diagonal d * (star (U : Matrix n n 𝕜) * M * (U : Matrix n n 𝕜))).trace := by
          simp only [Matrix.mul_assoc]
  rw [hcyc, Matrix.trace]
  simp [Matrix.diag_apply, diagonal_mul]

private lemma posDef_inv_eq_unitary_conj_diagonal {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {B : Matrix n n 𝕜} (hB : B.PosDef) :
    B⁻¹ = (hB.1.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ ((hB.1.eigenvalues i)⁻¹ : 𝕜)) *
      star (hB.1.eigenvectorUnitary : Matrix n n 𝕜) := by
  apply Matrix.inv_eq_right_inv
  have hspec : B = (hB.1.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ (hB.1.eigenvalues i : 𝕜)) *
      star (hB.1.eigenvectorUnitary : Matrix n n 𝕜) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.1.spectral_theorem
  have hdiag : diagonal (fun i ↦ (hB.1.eigenvalues i : 𝕜) * ((hB.1.eigenvalues i)⁻¹ : 𝕜)) =
      (1 : Matrix n n 𝕜) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, one_apply_eq]
      rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, mul_inv_cancel₀ (hB.eigenvalues_pos i).ne',
        RCLike.ofReal_one]
    · rw [diagonal_apply_ne _ hij, one_apply_ne hij]
  have hcalc :
      ((hB.1.eigenvectorUnitary : Matrix n n 𝕜) *
          diagonal (fun i ↦ (hB.1.eigenvalues i : 𝕜)) *
          star (hB.1.eigenvectorUnitary : Matrix n n 𝕜)) *
        ((hB.1.eigenvectorUnitary : Matrix n n 𝕜) *
          diagonal (fun i ↦ ((hB.1.eigenvalues i)⁻¹ : 𝕜)) *
          star (hB.1.eigenvectorUnitary : Matrix n n 𝕜)) = 1 := by
    rw [unitary_conj_diagonal_mul, hdiag, Matrix.mul_one, unitary_mul_star]
  rwa [← hspec] at hcalc

private lemma re_trace_inv_eq_sum_inv_eigenvalues {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {B : Matrix n n 𝕜} (hB : B.PosDef) :
    RCLike.re (B⁻¹).trace = ∑ i : n, (hB.1.eigenvalues i)⁻¹ := by
  rw [posDef_inv_eq_unitary_conj_diagonal hB]
  set U : Matrix n n 𝕜 := (hB.1.eigenvectorUnitary : Matrix n n 𝕜)
  set d : n → 𝕜 := fun i ↦ ((hB.1.eigenvalues i)⁻¹ : 𝕜)
  have htr : (U * diagonal d * star U).trace = ∑ i : n, d i := by
    calc
      (U * diagonal d * star U).trace = (U * (diagonal d * star U)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((diagonal d * star U) * U).trace := trace_mul_comm _ _
      _ = (diagonal d * (star U * U)).trace := by simp only [Matrix.mul_assoc]
      _ = (diagonal d).trace := by
          dsimp only [U]
          rw [unitary_star_mul, Matrix.mul_one]
      _ = ∑ i : n, d i := trace_diagonal d
  rw [htr, map_sum]
  simp only [d, ← RCLike.ofReal_inv, RCLike.ofReal_re]

private lemma posDef_isUnit_det {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {B : Matrix n n 𝕜} (hB : B.PosDef) : IsUnit B.det :=
  (isUnit_iff_isUnit_det B).mp hB.isUnit

end Helpers

/-! ### 1. Schur-Complement Diagonal Reciprocal and Trace-Inverse Inequality -/

section SchurDiagonal

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- The reciprocal of a diagonal entry `(B⁻¹) i i` of the inverse of a positive-definite
matrix over an `RCLike` field is the scalar Schur complement of the principal block of `B` away
from `i`. -/
theorem PosDef.inv_inv_apply_self_eq_sub' {B : Matrix n n 𝕜} (hB : B.PosDef) (i : n) :
    (B⁻¹ i i)⁻¹ =
      B i i - (fun a : {a // a ≠ i} ↦ B i a) ⬝ᵥ
        ((B.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} 𝕜)⁻¹ *ᵥ fun b ↦ B b i) :=
  B.inv_inv_apply_self_eq_sub i
    (isUnit_iff_ne_zero.2 (hB.submatrix Subtype.val_injective).det_pos.ne')

private lemma posDef_inv_diag_re_eq {B : Matrix n n 𝕜} (hB : B.PosDef) (i : n) :
    (RCLike.re (B⁻¹ i i))⁻¹ =
      RCLike.re (B i i) - RCLike.re
        ((star fun b : {a // a ≠ i} ↦ B b i) ⬝ᵥ
          ((B.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} 𝕜)⁻¹ *ᵥ
            fun b : {a // a ≠ i} ↦ B b i)) := by
  have hschur := hB.inv_inv_apply_self_eq_sub' i
  have hrow : (fun a : {a // a ≠ i} ↦ B i a) = star fun b : {a // a ≠ i} ↦ B b i := by
    ext a
    exact (hB.1.apply i a.val).symm
  rw [hrow] at hschur
  have hre := congrArg RCLike.re hschur
  rw [map_sub] at hre
  have hBinv_diag : (RCLike.re (B⁻¹ i i) : 𝕜) = B⁻¹ i i :=
    isHermitian_diag_eq_ofReal hB.inv.1 i
  have hinv_re : RCLike.re ((B⁻¹ i i)⁻¹) = (RCLike.re (B⁻¹ i i))⁻¹ := by
    conv_lhs => rw [← hBinv_diag, ← RCLike.ofReal_inv, RCLike.ofReal_re]
  rwa [hinv_re] at hre

/-- For a positive-definite matrix `B`, every diagonal entry of `B⁻¹` is bounded below by the
reciprocal of the corresponding diagonal entry of `B`. -/
theorem PosDef.inv_diag_ge_inv {B : Matrix n n 𝕜} (hB : B.PosDef) (i : n) :
    (RCLike.re (B i i))⁻¹ ≤ RCLike.re (B⁻¹ i i) := by
  have hsub_inv : (B.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} 𝕜)⁻¹.PosDef :=
    (hB.submatrix Subtype.val_injective).inv
  have hq : 0 ≤ RCLike.re ((star fun b : {a // a ≠ i} ↦ B b i) ⬝ᵥ
      ((B.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} 𝕜)⁻¹ *ᵥ
        fun b : {a // a ≠ i} ↦ B b i)) :=
    hsub_inv.posSemidef.re_dotProduct_nonneg _
  have hle : (RCLike.re (B⁻¹ i i))⁻¹ ≤ RCLike.re (B i i) := by
    rw [posDef_inv_diag_re_eq hB i]
    linarith
  have hr_pos : 0 < RCLike.re (B⁻¹ i i) := (RCLike.pos_iff.mp hB.inv.diag_pos).1
  have hinv_pos : 0 < (RCLike.re (B⁻¹ i i))⁻¹ := inv_pos.mpr hr_pos
  simpa only [inv_inv] using inv_anti₀ hinv_pos hle

/-- For a positive-definite matrix `B`, the diagonal entry `(B⁻¹) i i` equals `(B i i)⁻¹` if and
only if the `i`-th column of `B` vanishes away from the diagonal. -/
theorem PosDef.inv_diag_eq_inv_iff {B : Matrix n n 𝕜} (hB : B.PosDef) (i : n) :
    RCLike.re (B⁻¹ i i) = (RCLike.re (B i i))⁻¹ ↔ ∀ j : n, j ≠ i → B j i = 0 := by
  have hsub_inv : (B.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} 𝕜)⁻¹.PosDef :=
    (hB.submatrix Subtype.val_injective).inv
  set v : {a // a ≠ i} → 𝕜 := fun b ↦ B b i
  have hB_pos : 0 < RCLike.re (B i i) := (RCLike.pos_iff.mp hB.diag_pos).1
  have hBinv_pos : 0 < RCLike.re (B⁻¹ i i) := (RCLike.pos_iff.mp hB.inv.diag_pos).1
  have hq_zero :
      RCLike.re (star v ⬝ᵥ
        ((B.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} 𝕜)⁻¹ *ᵥ v)) = 0 ↔ v = 0 := by
    refine ⟨fun hq ↦ ?_, fun hv ↦ by simp [hv]⟩
    by_contra hv
    exact (hsub_inv.re_dotProduct_pos hv).ne' hq
  calc
    RCLike.re (B⁻¹ i i) = (RCLike.re (B i i))⁻¹
      ↔ (RCLike.re (B⁻¹ i i))⁻¹ = RCLike.re (B i i) := by
        rw [inv_eq_iff_eq_inv, eq_comm]
    _ ↔ RCLike.re (B i i) - RCLike.re (star v ⬝ᵥ
          ((B.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} 𝕜)⁻¹ *ᵥ v)) =
          RCLike.re (B i i) := by
        rw [posDef_inv_diag_re_eq hB i]
    _ ↔ RCLike.re (star v ⬝ᵥ
          ((B.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} 𝕜)⁻¹ *ᵥ v)) = 0 := by
        constructor <;> intro h <;> linarith
    _ ↔ v = 0 := hq_zero
    _ ↔ ∀ j : n, j ≠ i → B j i = 0 := by
        simp [v, funext_iff, Subtype.forall]

/-- For a positive-definite matrix `B`, the sum of reciprocals of its diagonal entries is at most
the real part of `trace (B⁻¹)`. -/
theorem PosDef.sum_inv_diag_le_trace_inv {B : Matrix n n 𝕜} (hB : B.PosDef) :
    ∑ i : n, (RCLike.re (B i i))⁻¹ ≤ RCLike.re (B⁻¹).trace := by
  rw [re_trace_eq_sum_re_diag]
  exact Finset.sum_le_sum fun i _ ↦ hB.inv_diag_ge_inv i

/-- Equality in `Matrix.PosDef.sum_inv_diag_le_trace_inv` holds if and only if `B` is diagonal. -/
theorem PosDef.sum_inv_diag_eq_trace_inv_iff {B : Matrix n n 𝕜} (hB : B.PosDef) :
    ∑ i : n, (RCLike.re (B i i))⁻¹ = RCLike.re (B⁻¹).trace ↔ B.IsDiag := by
  rw [re_trace_eq_sum_re_diag,
    Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hB.inv_diag_ge_inv i)]
  simp only [Finset.mem_univ, forall_const]
  have hiff : (∀ i : n, (RCLike.re (B i i))⁻¹ = RCLike.re (B⁻¹ i i)) ↔
      ∀ i j : n, j ≠ i → B j i = 0 :=
    forall_congr' fun i ↦ eq_comm.trans (hB.inv_diag_eq_inv_iff i)
  rw [hiff]
  exact ⟨fun h i j hij ↦ h j i hij, fun h i j hij ↦ @h j i hij⟩

end SchurDiagonal

/-! ### 2. Isotropic Trace-Inverse Bound and Equality Rigidity -/

section IsotropicBound

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

omit [RCLike 𝕜] [DecidableEq n] in
private lemma sum_sq_sub_div_eigenvalues
    {lam : n → ℝ} (hpos : ∀ i, 0 < lam i) (μ : ℝ) :
    ∑ i : n, (lam i - μ) ^ 2 / lam i =
      (∑ i : n, lam i) - 2 * (Fintype.card n : ℝ) * μ +
        μ ^ 2 * ∑ i : n, (lam i)⁻¹ := by
  have hterm (i : n) :
      (lam i - μ) ^ 2 / lam i = lam i - 2 * μ + μ ^ 2 * (lam i)⁻¹ := by
    have hi : lam i ≠ 0 := (hpos i).ne'
    field_simp
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- For any positive-definite matrix `B : Matrix n n 𝕜`,
`(Fintype.card n : ℝ) ^ 2 ≤ RCLike.re B.trace * RCLike.re (B⁻¹).trace`. -/
theorem PosDef.card_sq_le_trace_mul_trace_inv {B : Matrix n n 𝕜} (hB : B.PosDef) :
    (Fintype.card n : ℝ) ^ 2 ≤ RCLike.re B.trace * RCLike.re (B⁻¹).trace := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  have htr : RCLike.re B.trace = ∑ i : n, hB.1.eigenvalues i := by
    rw [hB.1.trace_eq_sum_eigenvalues, map_sum]
    simp only [RCLike.ofReal_re]
  have htr_inv : RCLike.re (B⁻¹).trace = ∑ i : n, (hB.1.eigenvalues i)⁻¹ :=
    re_trace_inv_eq_sum_inv_eigenvalues hB
  have htr_pos : 0 < RCLike.re B.trace := (RCLike.pos_iff.mp hB.trace_pos).1
  set N : ℝ := (Fintype.card n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set μ : ℝ := RCLike.re B.trace / N
  have hid := sum_sq_sub_div_eigenvalues hB.eigenvalues_pos μ
  have hnonneg : 0 ≤ ∑ i : n, (hB.1.eigenvalues i - μ) ^ 2 / hB.1.eigenvalues i :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hB.eigenvalues_pos i).le
  rw [hid, ← htr, ← htr_inv] at hnonneg
  have halg : RCLike.re B.trace - 2 * N * μ + μ ^ 2 * RCLike.re (B⁻¹).trace =
      (RCLike.re B.trace / N ^ 2) *
        (RCLike.re B.trace * RCLike.re (B⁻¹).trace - N ^ 2) := by
    dsimp only [μ]
    field_simp
    ring
  rw [halg] at hnonneg
  have hcoef_pos : 0 < RCLike.re B.trace / N ^ 2 := div_pos htr_pos (sq_pos_of_pos hN_pos)
  linarith [nonneg_of_mul_nonneg_right hnonneg hcoef_pos]

/-- On a nonempty finite index type, equality holds in
`Matrix.PosDef.card_sq_le_trace_mul_trace_inv` if and only if `B` is a scalar multiple of the
identity matrix. -/
theorem PosDef.card_sq_eq_trace_mul_trace_inv_iff [Nonempty n] {B : Matrix n n 𝕜}
    (hB : B.PosDef) :
    (Fintype.card n : ℝ) ^ 2 = RCLike.re B.trace * RCLike.re (B⁻¹).trace ↔
      B = ((RCLike.re B.trace / Fintype.card n : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) := by
  have htr : RCLike.re B.trace = ∑ i : n, hB.1.eigenvalues i := by
    rw [hB.1.trace_eq_sum_eigenvalues, map_sum]
    simp only [RCLike.ofReal_re]
  have htr_inv : RCLike.re (B⁻¹).trace = ∑ i : n, (hB.1.eigenvalues i)⁻¹ :=
    re_trace_inv_eq_sum_inv_eigenvalues hB
  have htr_pos : 0 < RCLike.re B.trace := (RCLike.pos_iff.mp hB.trace_pos).1
  set N : ℝ := (Fintype.card n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set μ : ℝ := RCLike.re B.trace / N
  have hμ_pos : 0 < μ := div_pos htr_pos hN_pos
  have hid := sum_sq_sub_div_eigenvalues hB.eigenvalues_pos μ
  have halg : RCLike.re B.trace - 2 * N * μ + μ ^ 2 * RCLike.re (B⁻¹).trace =
      (RCLike.re B.trace / N ^ 2) *
        (RCLike.re B.trace * RCLike.re (B⁻¹).trace - N ^ 2) := by
    dsimp only [μ]
    field_simp
    ring
  constructor
  · intro heq
    have hsum_zero : ∑ i : n, (hB.1.eigenvalues i - μ) ^ 2 / hB.1.eigenvalues i = 0 := by
      rw [hid, ← htr, ← htr_inv, halg, ← heq, sub_self, mul_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ div_nonneg (sq_nonneg _) (hB.eigenvalues_pos i).le)] at hsum_zero
    have heig (i : n) : hB.1.eigenvalues i = μ := by
      have hi := hsum_zero i (Finset.mem_univ i)
      rw [div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero] at hi
      exact hi.resolve_right (hB.eigenvalues_pos i).ne'
    have hspec : B = (hB.1.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ (hB.1.eigenvalues i : 𝕜)) *
        star (hB.1.eigenvectorUnitary : Matrix n n 𝕜) := by
      simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.1.spectral_theorem
    have hdiag_smul : diagonal (fun i ↦ (hB.1.eigenvalues i : 𝕜)) =
        (μ : 𝕜) • (1 : Matrix n n 𝕜) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, heig]
    rw [hspec, hdiag_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_star]
  · intro hB_eq
    have hB_inv_eq : B⁻¹ = ((μ⁻¹ : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) := by
      apply Matrix.inv_eq_right_inv
      rw [hB_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        ← RCLike.ofReal_mul, mul_inv_cancel₀ hμ_pos.ne', RCLike.ofReal_one, one_smul]
    have htr1 : RCLike.re B.trace = N * μ := by
      rw [hB_eq, trace_smul, trace_one, smul_eq_mul, RCLike.re_ofReal_mul,
        RCLike.natCast_re]
      ring
    have htr2 : RCLike.re (B⁻¹).trace = N * μ⁻¹ := by
      rw [hB_inv_eq, trace_smul, trace_one, smul_eq_mul, RCLike.re_ofReal_mul,
        RCLike.natCast_re]
      ring
    rw [htr1, htr2]
    field_simp [hμ_pos.ne']

end IsotropicBound

/-! ### 3. Block-Schur Operator Convexity and Strict Convexity of Trace Inverse -/

section OperatorConvexity

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- For any positive-definite matrix `B : Matrix n n 𝕜`, the block matrix
`fromBlocks B 1 1 B⁻¹` is positive semidefinite. -/
theorem PosDef.posSemidef_fromBlocks_one_inv {B : Matrix n n 𝕜} (hB : B.PosDef) :
    (fromBlocks B 1 1 B⁻¹).PosSemidef := by
  let _ : Invertible B := hB.isUnit.invertible
  have hiff := Matrix.PosDef.fromBlocks₁₁ (1 : Matrix n n 𝕜) B⁻¹ hB
  simp only [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, sub_self] at hiff
  exact hiff.mpr PosSemidef.zero

omit [Fintype n] [DecidableEq n] in
private lemma posDef_convex_comb {B₁ B₂ : Matrix n n 𝕜} (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • B₁ + b • B₂).PosDef := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb_pos : 0 < b := by linarith
    rw [zero_smul, zero_add, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hB₂.smul (RCLike.ofReal_pos.mpr hb_pos)
  · rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact (hB₁.smul (RCLike.ofReal_pos.mpr ha_pos)).add_posSemidef
      (hB₂.posSemidef.smul (RCLike.ofReal_nonneg.mpr hb))

/-- **Operator convexity of matrix inversion**: for positive-definite `B₁, B₂ : Matrix n n 𝕜`
and `a, b ≥ 0` with `a + b = 1`, `a • B₁⁻¹ + b • B₂⁻¹ - (a • B₁ + b • B₂)⁻¹` is positive
semidefinite. -/
theorem PosDef.inv_convex_comb_sub_posSemidef {B₁ B₂ : Matrix n n 𝕜}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • B₁⁻¹ + b • B₂⁻¹ - (a • B₁ + b • B₂)⁻¹).PosSemidef := by
  have hM : (a • fromBlocks B₁ 1 1 B₁⁻¹ + b • fromBlocks B₂ 1 1 B₂⁻¹).PosSemidef :=
    (hB₁.posSemidef_fromBlocks_one_inv.smul ha).add
      (hB₂.posSemidef_fromBlocks_one_inv.smul hb)
  have h1 : a • (1 : Matrix n n 𝕜) + b • (1 : Matrix n n 𝕜) = 1 := by
    rw [← add_smul, hab, one_smul]
  have hblk : a • fromBlocks B₁ 1 1 B₁⁻¹ + b • fromBlocks B₂ 1 1 B₂⁻¹ =
      fromBlocks (a • B₁ + b • B₂) 1 (1 : Matrix n n 𝕜)ᴴ (a • B₁⁻¹ + b • B₂⁻¹) := by
    simp only [fromBlocks_smul, fromBlocks_add, h1, conjTranspose_one]
  rw [hblk] at hM
  have hconv := posDef_convex_comb hB₁ hB₂ ha hb hab
  let _ : Invertible (a • B₁ + b • B₂) := hconv.isUnit.invertible
  have hschur := (Matrix.PosDef.fromBlocks₁₁ (1 : Matrix n n 𝕜) (a • B₁⁻¹ + b • B₂⁻¹) hconv).mp hM
  simpa only [conjTranspose_one, Matrix.mul_one, Matrix.one_mul] using hschur

private lemma re_trace_inv_convex_comb_sub {B₁ B₂ : Matrix n n 𝕜}
    {a b : ℝ} :
    RCLike.re (a • B₁⁻¹ + b • B₂⁻¹ - (a • B₁ + b • B₂)⁻¹).trace =
      (a * RCLike.re (B₁⁻¹).trace + b * RCLike.re (B₂⁻¹).trace) -
        RCLike.re ((a • B₁ + b • B₂)⁻¹).trace := by
  simp only [trace_sub, trace_add, trace_smul, map_sub, map_add, RCLike.smul_re]

/-- **Convexity of `B ↦ RCLike.re (B⁻¹).trace`**: for positive-definite `B₁, B₂ : Matrix n n 𝕜`
and `a, b ≥ 0` with `a + b = 1`,
`RCLike.re ((a • B₁ + b • B₂)⁻¹).trace ≤ a * RCLike.re (B₁⁻¹).trace + b * RCLike.re (B₂⁻¹).trace`.
-/
theorem PosDef.trace_inv_convex_comb_le {B₁ B₂ : Matrix n n 𝕜}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re ((a • B₁ + b • B₂)⁻¹).trace ≤
      a * RCLike.re (B₁⁻¹).trace + b * RCLike.re (B₂⁻¹).trace := by
  have hD := hB₁.inv_convex_comb_sub_posSemidef hB₂ ha hb hab
  have hnonneg : 0 ≤ RCLike.re (a • B₁⁻¹ + b • B₂⁻¹ - (a • B₁ + b • B₂)⁻¹).trace :=
    (RCLike.nonneg_iff.mp hD.trace_nonneg).1
  rw [re_trace_inv_convex_comb_sub] at hnonneg
  linarith

private lemma eq_of_convex_comb_inv_eq {B₁ B₂ : Matrix n n 𝕜}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (heq : (a • B₁ + b • B₂)⁻¹ = a • B₁⁻¹ + b • B₂⁻¹) :
    B₁ = B₂ := by
  have hconv := posDef_convex_comb hB₁ hB₂ ha.le hb.le hab
  have hmul1 : (a • B₁ + b • B₂) * (a • B₁⁻¹ + b • B₂⁻¹) = 1 := by
    rw [← heq]
    exact Matrix.mul_nonsing_inv _ (posDef_isUnit_det hconv)
  have hB1_inv : B₁ * B₁⁻¹ = 1 := Matrix.mul_nonsing_inv _ (posDef_isUnit_det hB₁)
  have hB1_inv' : B₁⁻¹ * B₁ = 1 := Matrix.nonsing_inv_mul _ (posDef_isUnit_det hB₁)
  have hB2_inv : B₂ * B₂⁻¹ = 1 := Matrix.mul_nonsing_inv _ (posDef_isUnit_det hB₂)
  have hB2_inv' : B₂⁻¹ * B₂ = 1 := Matrix.nonsing_inv_mul _ (posDef_isUnit_det hB₂)
  have hexp : (a • B₁ + b • B₂) * (a • B₁⁻¹ + b • B₂⁻¹) =
      (a * a + b * b) • (1 : Matrix n n 𝕜) + (a * b) • (B₁ * B₂⁻¹ + B₂ * B₁⁻¹) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hB1_inv, hB2_inv]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply]
    module
  have h1_exp : (1 : Matrix n n 𝕜) =
      (a * a + b * b) • (1 : Matrix n n 𝕜) + (a * b) • ((2 : ℝ) • (1 : Matrix n n 𝕜)) := by
    rw [smul_smul, ← add_smul,
      show a * a + b * b + a * b * 2 = (a + b) * (a + b) by ring, hab, mul_one, one_smul]
  rw [hexp] at hmul1
  conv_rhs at hmul1 => rw [h1_exp]
  rw [add_right_inj] at hmul1
  have hab_ne : a * b ≠ 0 := (mul_pos ha hb).ne'
  have hsum2 : B₁ * B₂⁻¹ + B₂ * B₁⁻¹ = (2 : ℝ) • (1 : Matrix n n 𝕜) := by
    have h := congrArg ((a * b)⁻¹ • ·) hmul1
    rwa [inv_smul_smul₀ hab_ne, inv_smul_smul₀ hab_ne] at h
  have hquad : (B₁ - B₂)ᴴ * B₁⁻¹ * (B₁ - B₂) = 0 := by
    have hmulB2 := congrArg (· * B₂) hsum2
    simp only [Matrix.add_mul, Matrix.mul_assoc, hB2_inv', Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul] at hmulB2
    have hherm : (B₁ - B₂)ᴴ = B₁ - B₂ := (hB₁.1.sub hB₂.1).eq
    rw [hherm]
    calc
      (B₁ - B₂) * B₁⁻¹ * (B₁ - B₂)
        = (B₁ * B₁⁻¹ - B₂ * B₁⁻¹) * (B₁ - B₂) := by rw [Matrix.sub_mul]
      _ = (1 - B₂ * B₁⁻¹) * (B₁ - B₂) := by rw [hB1_inv]
      _ = (B₁ + B₂ * (B₁⁻¹ * B₂)) - (2 : ℝ) • B₂ := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
            Matrix.mul_assoc, hB1_inv', Matrix.mul_one, Matrix.mul_assoc B₂ B₁⁻¹ B₂,
            two_smul ℝ B₂]
          abel
      _ = 0 := by rw [hmulB2, sub_self]
  ext i j
  let y : n → 𝕜 := (B₁ - B₂) *ᵥ Pi.single j 1
  have hy_zero : y = 0 := by
    by_contra hy_ne
    have hpos := hB₁.inv.dotProduct_mulVec_pos hy_ne
    have hdot : star y ⬝ᵥ (B₁⁻¹ *ᵥ y) = 0 := by
      dsimp only [y]
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec, vecMul_vecMul,
        hquad, vecMul_zero, zero_dotProduct]
    rw [hdot] at hpos
    exact lt_irrefl (0 : 𝕜) hpos
  have hij : (B₁ - B₂) i j = 0 := by
    simpa [y, mulVec_single_one] using congrFun hy_zero i
  exact sub_eq_zero.mp hij

/-- **Strict convexity of `B ↦ RCLike.re (B⁻¹).trace`**: for distinct positive-definite matrices
`B₁ ≠ B₂` and `a, b > 0` with `a + b = 1`,
`RCLike.re ((a • B₁ + b • B₂)⁻¹).trace < a * RCLike.re (B₁⁻¹).trace + b * RCLike.re (B₂⁻¹).trace`.
-/
theorem PosDef.trace_inv_strict_convex_comb_lt {B₁ B₂ : Matrix n n 𝕜}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) (hne : B₁ ≠ B₂)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    RCLike.re ((a • B₁ + b • B₂)⁻¹).trace <
      a * RCLike.re (B₁⁻¹).trace + b * RCLike.re (B₂⁻¹).trace := by
  have hle := hB₁.trace_inv_convex_comb_le hB₂ ha.le hb.le hab
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hD := hB₁.inv_convex_comb_sub_posSemidef hB₂ ha.le hb.le hab
  have hre_zero : RCLike.re (a • B₁⁻¹ + b • B₂⁻¹ - (a • B₁ + b • B₂)⁻¹).trace = 0 := by
    rw [re_trace_inv_convex_comb_sub, heq, sub_self]
  have htr_zero : (a • B₁⁻¹ + b • B₂⁻¹ - (a • B₁ + b • B₂)⁻¹).trace = 0 := by
    rw [← isHermitian_trace_eq_ofReal hD.1, hre_zero, RCLike.ofReal_zero]
  have hD_zero : a • B₁⁻¹ + b • B₂⁻¹ - (a • B₁ + b • B₂)⁻¹ = 0 :=
    hD.trace_eq_zero_iff.mp htr_zero
  exact eq_of_convex_comb_inv_eq hB₁ hB₂ ha hb hab (sub_eq_zero.mp hD_zero).symm

end OperatorConvexity

/-! ### 4. Spectral Inverse Square Root and Trace-Inverse Minimization -/

section SpectralMinimization

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral inverse square root `U * diagonal (fun i ↦ (Real.sqrt (λ i))⁻¹) * star U` of a
Hermitian matrix `A` with spectral decomposition `A = U * diagonal λ * star U`. -/
noncomputable def IsHermitian.invSqrt {A : Matrix n n 𝕜} (hA : A.IsHermitian) : Matrix n n 𝕜 :=
  (hA.eigenvectorUnitary : Matrix n n 𝕜) *
    diagonal (fun i ↦ ((Real.sqrt (hA.eigenvalues i))⁻¹ : 𝕜)) *
    star (hA.eigenvectorUnitary : Matrix n n 𝕜)

/-- Definitional formula for `Matrix.IsHermitian.invSqrt`. -/
theorem IsHermitian.invSqrt_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.invSqrt =
      (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ ((Real.sqrt (hA.eigenvalues i))⁻¹ : 𝕜)) *
        star (hA.eigenvectorUnitary : Matrix n n 𝕜) :=
  rfl

/-- The spectral inverse square root of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.isHermitian_invSqrt {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.invSqrt.IsHermitian := by
  rw [invSqrt_def, Matrix.IsHermitian, star_eq_conjTranspose, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose]
  have hdiag : (diagonal (star fun i : n ↦ ((Real.sqrt (hA.eigenvalues i))⁻¹ : 𝕜))) =
      diagonal fun i : n ↦ ((Real.sqrt (hA.eigenvalues i))⁻¹ : 𝕜) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [diagonal_apply_eq, diagonal_apply_eq, Pi.star_apply, RCLike.star_def,
        map_inv₀, RCLike.conj_ofReal]
    · rw [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij]
  rw [hdiag, Matrix.mul_assoc]

/-- The spectral inverse square root of a positive-definite matrix is positive definite. -/
theorem PosDef.invSqrt_posDef {A : Matrix n n 𝕜} (hA : A.PosDef) : hA.1.invSqrt.PosDef := by
  have hU : IsUnit (hA.1.eigenvectorUnitary : Matrix n n 𝕜) := Unitary.isUnit_coe
  rw [IsHermitian.invSqrt_def, Matrix.IsUnit.posDef_star_right_conjugate_iff hU,
    posDef_diagonal_iff]
  intro i
  rw [← RCLike.ofReal_inv]
  exact RCLike.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)))

/-- Squaring `hA.1.invSqrt` recovers `A⁻¹` for a positive-definite matrix `A`. -/
theorem PosDef.invSqrt_sq_eq_inv {A : Matrix n n 𝕜} (hA : A.PosDef) :
    hA.1.invSqrt * hA.1.invSqrt = A⁻¹ := by
  rw [IsHermitian.invSqrt_def, unitary_conj_diagonal_mul, posDef_inv_eq_unitary_conj_diagonal hA]
  have hdiag : diagonal (fun i : n ↦
      ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : 𝕜) * ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : 𝕜)) =
      diagonal (fun i : n ↦ ((hA.1.eigenvalues i)⁻¹ : 𝕜)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (hA.eigenvalues_pos i).le, RCLike.ofReal_inv]
    · rw [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij]
  rw [hdiag]

/-- Conjugating `A` by `hA.1.invSqrt` gives the identity matrix
`hA.1.invSqrt * A * hA.1.invSqrt = 1` for a positive-definite matrix `A`. -/
theorem PosDef.invSqrt_conj_self {A : Matrix n n 𝕜} (hA : A.PosDef) :
    hA.1.invSqrt * A * hA.1.invSqrt = 1 := by
  have hspec : A = (hA.1.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ (hA.1.eigenvalues i : 𝕜)) *
      star (hA.1.eigenvectorUnitary : Matrix n n 𝕜) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.1.spectral_theorem
  have hdiag : diagonal (fun i : n ↦
      ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : 𝕜) * (hA.1.eigenvalues i : 𝕜) *
        ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : 𝕜)) = (1 : Matrix n n 𝕜) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have ha : 0 < hA.1.eigenvalues i := hA.eigenvalues_pos i
      simp only [diagonal_apply_eq, one_apply_eq]
      rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul,
        show (Real.sqrt (hA.1.eigenvalues i))⁻¹ * hA.1.eigenvalues i *
            (Real.sqrt (hA.1.eigenvalues i))⁻¹ = 1 by
          field_simp
          rw [Real.sq_sqrt ha.le],
        RCLike.ofReal_one]
    · rw [diagonal_apply_ne _ hij, one_apply_ne hij]
  set U : Matrix n n 𝕜 := (hA.1.eigenvectorUnitary : Matrix n n 𝕜)
  set Dinv : Matrix n n 𝕜 := diagonal (fun i ↦ ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : 𝕜))
  set D : Matrix n n 𝕜 := diagonal (fun i ↦ (hA.1.eigenvalues i : 𝕜))
  have hcalc : (U * Dinv * star U) * (U * D * star U) * (U * Dinv * star U) = 1 := by
    rw [unitary_conj_diagonal_mul, unitary_conj_diagonal_mul, hdiag, Matrix.mul_one,
      unitary_mul_star]
  rwa [← IsHermitian.invSqrt_def, ← hspec] at hcalc

omit [DecidableEq n] in
/-- Uniqueness of positive-definite square roots: if `X` and `Y` are positive definite with
`X * X = Y * Y`, then `X = Y`. -/
theorem PosDef.eq_of_sq_eq {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef)
    (hsq : X * X = Y * Y) : X = Y := by
  classical
  set U : Matrix n n 𝕜 := (hX.1.eigenvectorUnitary : Matrix n n 𝕜)
  set V : Matrix n n 𝕜 := (hY.1.eigenvectorUnitary : Matrix n n 𝕜)
  set DX : Matrix n n 𝕜 := diagonal fun i ↦ (hX.1.eigenvalues i : 𝕜)
  set DY : Matrix n n 𝕜 := diagonal fun j ↦ (hY.1.eigenvalues j : 𝕜)
  have hspecX : X = U * DX * star U := by
    simpa [U, DX, Unitary.conjStarAlgAut_apply, Function.comp_def] using hX.1.spectral_theorem
  have hspecY : Y = V * DY * star V := by
    simpa [V, DY, Unitary.conjStarAlgAut_apply, Function.comp_def] using hY.1.spectral_theorem
  have hXX : X * X = U * (DX * DX) * star U := by
    rw [hspecX, unitary_conj_diagonal_mul, diagonal_mul_diagonal]
  have hYY : Y * Y = V * (DY * DY) * star V := by
    rw [hspecY, unitary_conj_diagonal_mul, diagonal_mul_diagonal]
  set W : Matrix n n 𝕜 := star U * V
  have hW_sq : (DX * DX) * W = W * (DY * DY) := by
    calc
      (DX * DX) * W = (star U * U) * (DX * DX) * (star U * V) := by
          rw [unitary_star_mul, Matrix.one_mul]
      _ = star U * (U * (DX * DX) * star U) * V := by
          simp only [Matrix.mul_assoc]
      _ = star U * (V * (DY * DY) * star V) * V := by rw [← hXX, hsq, hYY]
      _ = (star U * V) * (DY * DY) * (star V * V) := by simp only [Matrix.mul_assoc]
      _ = W * (DY * DY) := by rw [unitary_star_mul, Matrix.mul_one]
  have hW_lin : DX * W = W * DY := by
    ext i j
    have hij := congrFun (congrFun hW_sq i) j
    dsimp only [DX, DY] at hij ⊢
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul, mul_diagonal] at hij
    rw [diagonal_mul, mul_diagonal]
    by_cases hμν : hX.1.eigenvalues i = hY.1.eigenvalues j
    · rw [hμν, mul_comm]
    · have hne_sum : hX.1.eigenvalues i + hY.1.eigenvalues j ≠ 0 :=
        (add_pos (hX.eigenvalues_pos i) (hY.eigenvalues_pos j)).ne'
      have hdiff_sq : hX.1.eigenvalues i ^ 2 - hY.1.eigenvalues j ^ 2 ≠ 0 := by
        rw [sq_sub_sq]
        exact mul_ne_zero hne_sum (sub_ne_zero.mpr hμν)
      have hcoef : ((hX.1.eigenvalues i ^ 2 - hY.1.eigenvalues j ^ 2 : ℝ) : 𝕜) * W i j = 0 := by
        rw [RCLike.ofReal_sub, RCLike.ofReal_pow, RCLike.ofReal_pow, sq, sq, sub_mul]
        exact sub_eq_zero.mpr (by simpa only [mul_comm (W i j)] using hij)
      have hW0 : W i j = 0 :=
        (mul_eq_zero.mp hcoef).resolve_left (RCLike.ofReal_ne_zero.mpr hdiff_sq)
      simp [hW0]
  calc
    X = (U * DX * star U) * (V * star V) := by
        rw [unitary_mul_star, Matrix.mul_one, ← hspecX]
    _ = U * (DX * W) * star V := by
        dsimp only [W]
        simp only [Matrix.mul_assoc]
    _ = U * (W * DY) * star V := by rw [hW_lin]
    _ = (U * star U) * (V * DY * star V) := by
        dsimp only [W]
        simp only [Matrix.mul_assoc]
    _ = Y := by rw [unitary_mul_star, Matrix.one_mul, ← hspecY]

/-- Any positive-definite matrix `X` satisfying `X * X = A⁻¹` equals `hA.1.invSqrt`. -/
theorem PosDef.invSqrt_eq_of_sq_eq_inv {A X : Matrix n n 𝕜} (hA : A.PosDef) (hX : X.PosDef)
    (hsq : X * X = A⁻¹) : hA.1.invSqrt = X :=
  hA.invSqrt_posDef.eq_of_sq_eq hX (hA.invSqrt_sq_eq_inv.trans hsq.symm)

/-- Representation of `hA.1.invSqrt` in any unitary diagonalization `A = U * diag(d) * star U`
with strictly positive eigenvalues `d`. -/
theorem PosDef.invSqrt_eq_unitary_conj_diagonal {A : Matrix n n 𝕜} (hA : A.PosDef)
    (U : Matrix.unitaryGroup n 𝕜) (d : n → ℝ) (hd : ∀ i, 0 < d i)
    (hspec : A = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (d i : 𝕜)) *
      star (U : Matrix n n 𝕜)) :
    hA.1.invSqrt = (U : Matrix n n 𝕜) *
      diagonal (fun i ↦ ((Real.sqrt (d i))⁻¹ : 𝕜)) * star (U : Matrix n n 𝕜) := by
  set X : Matrix n n 𝕜 :=
    (U : Matrix n n 𝕜) * diagonal (fun i ↦ ((Real.sqrt (d i))⁻¹ : 𝕜)) * star (U : Matrix n n 𝕜)
  have hX_pd : X.PosDef := by
    have hU : IsUnit (U : Matrix n n 𝕜) := Unitary.isUnit_coe
    rw [Matrix.IsUnit.posDef_star_right_conjugate_iff hU, posDef_diagonal_iff]
    intro i
    rw [← RCLike.ofReal_inv]
    exact RCLike.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (hd i)))
  have hX_sq : X * X = A⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_ |>.symm
    have hdiag :
        diagonal (fun i : n ↦ ((Real.sqrt (d i))⁻¹ : 𝕜) * ((Real.sqrt (d i))⁻¹ : 𝕜) *
            (d i : 𝕜)) = (1 : Matrix n n 𝕜) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, one_apply_eq]
        rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul,
          show (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i))⁻¹ * d i = 1 by
            field_simp [(Real.sqrt_pos.mpr (hd i)).ne']
            rw [Real.sq_sqrt (hd i).le],
          RCLike.ofReal_one]
      · rw [diagonal_apply_ne _ hij, one_apply_ne hij]
    calc
      (X * X) * A = ((U : Matrix n n 𝕜) *
          diagonal (fun i ↦ ((Real.sqrt (d i))⁻¹ : 𝕜) * ((Real.sqrt (d i))⁻¹ : 𝕜)) *
          star (U : Matrix n n 𝕜)) * A := by
          dsimp only [X]
          rw [unitary_conj_diagonal_mul]
      _ = (U : Matrix n n 𝕜) *
          diagonal (fun i ↦ ((Real.sqrt (d i))⁻¹ : 𝕜) * ((Real.sqrt (d i))⁻¹ : 𝕜) *
            (d i : 𝕜)) *
          star (U : Matrix n n 𝕜) := by
          conv_lhs => rhs; rw [hspec]
          rw [unitary_conj_diagonal_mul]
      _ = 1 := by rw [hdiag, Matrix.mul_one, unitary_mul_star]
  exact hA.invSqrt_eq_of_sq_eq_inv hX_pd hX_sq

private lemma scalar_am_gm_trace_bound {a t lam : ℝ} (ha : 0 < a) (ht : 0 < t) (hlam : 0 < lam) :
    2 * Real.sqrt lam * Real.sqrt a ≤ a * t + lam * t⁻¹ := by
  have hsq : 0 ≤ (Real.sqrt a * Real.sqrt t - Real.sqrt lam / Real.sqrt t) ^ 2 := sq_nonneg _
  have ht0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h1 : (Real.sqrt a * Real.sqrt t) ^ 2 = a * t := by
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt ht.le]
  have h2 : (Real.sqrt lam / Real.sqrt t) ^ 2 = lam * t⁻¹ := by
    rw [div_pow, Real.sq_sqrt hlam.le, Real.sq_sqrt ht.le, div_eq_mul_inv]
  have h3 : 2 * (Real.sqrt a * Real.sqrt t) * (Real.sqrt lam / Real.sqrt t) =
      2 * Real.sqrt lam * Real.sqrt a := by
    rw [mul_assoc, mul_assoc, mul_div_cancel₀ _ ht0]
    ring
  rw [sub_sq, h1, h2, h3] at hsq
  linarith

private lemma scalar_am_gm_trace_eq_iff {a t lam : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hlam : 0 < lam) :
    a * t + lam * t⁻¹ = 2 * Real.sqrt lam * Real.sqrt a ↔
      t = Real.sqrt lam * (Real.sqrt a)⁻¹ := by
  have ht0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have ha0 : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hid : (Real.sqrt a * Real.sqrt t - Real.sqrt lam / Real.sqrt t) ^ 2 =
      a * t + lam * t⁻¹ - 2 * Real.sqrt lam * Real.sqrt a := by
    have h1 : (Real.sqrt a * Real.sqrt t) ^ 2 = a * t := by
      rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt ht.le]
    have h2 : (Real.sqrt lam / Real.sqrt t) ^ 2 = lam * t⁻¹ := by
      rw [div_pow, Real.sq_sqrt hlam.le, Real.sq_sqrt ht.le, div_eq_mul_inv]
    have h3 : 2 * (Real.sqrt a * Real.sqrt t) * (Real.sqrt lam / Real.sqrt t) =
        2 * Real.sqrt lam * Real.sqrt a := by
      rw [mul_assoc, mul_assoc, mul_div_cancel₀ _ ht0]
      ring
    rw [sub_sq, h1, h2, h3]
    ring
  constructor
  · intro heq
    have hzero : (Real.sqrt a * Real.sqrt t - Real.sqrt lam / Real.sqrt t) ^ 2 = 0 := by
      rw [hid, heq, sub_self]
    rw [sq_eq_zero_iff, sub_eq_zero, eq_div_iff ht0, mul_assoc, Real.mul_self_sqrt ht.le] at hzero
    calc
      t = Real.sqrt a * t * (Real.sqrt a)⁻¹ := by
          rw [mul_comm (Real.sqrt a) t, mul_assoc, mul_inv_cancel₀ ha0, mul_one]
      _ = Real.sqrt lam * (Real.sqrt a)⁻¹ := by rw [hzero]
  · rintro rfl
    have hmul : a * (Real.sqrt lam * (Real.sqrt a)⁻¹) = Real.sqrt lam * Real.sqrt a := by
      calc
        a * (Real.sqrt lam * (Real.sqrt a)⁻¹)
          = Real.sqrt lam * (a * (Real.sqrt a)⁻¹) := by ring
        _ = Real.sqrt lam * Real.sqrt a := by
          conv_lhs =>
            rhs
            lhs
            rw [← Real.mul_self_sqrt ha.le]
          rw [mul_assoc, mul_inv_cancel₀ ha0, mul_one]
    have hinv : lam * (Real.sqrt lam * (Real.sqrt a)⁻¹)⁻¹ = Real.sqrt lam * Real.sqrt a := by
      rw [mul_inv, inv_inv, ← mul_assoc]
      calc
        (lam * (Real.sqrt lam)⁻¹) * Real.sqrt a
          = ((Real.sqrt lam * Real.sqrt lam) * (Real.sqrt lam)⁻¹) * Real.sqrt a := by
            rw [Real.mul_self_sqrt hlam.le]
        _ = Real.sqrt lam * Real.sqrt a := by
            rw [mul_assoc (Real.sqrt lam), mul_inv_cancel₀ (Real.sqrt_pos.mpr hlam).ne', mul_one]
    rw [hmul, hinv]
    ring

private lemma trace_prod_and_inv_in_eigenbasis
    {A S : Matrix n n 𝕜} (hA : A.IsHermitian) (hS : S.PosDef) :
    let U : Matrix n n 𝕜 := hA.eigenvectorUnitary
    let T : Matrix n n 𝕜 := star U * S * U
    T.PosDef ∧
      RCLike.re (A * S).trace = ∑ i : n, hA.eigenvalues i * RCLike.re (T i i) ∧
      RCLike.re (S⁻¹).trace = ∑ i : n, RCLike.re (T⁻¹ i i) := by
  intro U T
  have hU : IsUnit (hA.eigenvectorUnitary : Matrix n n 𝕜) := Unitary.isUnit_coe
  have hT : T.PosDef := (Matrix.IsUnit.posDef_star_left_conjugate_iff hU).mpr hS
  have hspec : A = U * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hAS : RCLike.re (A * S).trace = ∑ i : n, hA.eigenvalues i * RCLike.re (T i i) := by
    conv_lhs => rw [hspec]
    rw [trace_unitary_conj_diagonal_mul hA.eigenvectorUnitary
      (fun i ↦ (hA.eigenvalues i : 𝕜)) S, map_sum]
    simp only [RCLike.re_ofReal_mul]
    rfl
  have hT_inv : T⁻¹ = star U * S⁻¹ * U := by
    apply Matrix.inv_eq_right_inv
    dsimp only [T, U]
    calc
      (star (hA.eigenvectorUnitary : Matrix n n 𝕜) * S * (hA.eigenvectorUnitary : Matrix n n 𝕜)) *
          (star (hA.eigenvectorUnitary : Matrix n n 𝕜) * S⁻¹ *
            (hA.eigenvectorUnitary : Matrix n n 𝕜))
        = star (hA.eigenvectorUnitary : Matrix n n 𝕜) * S *
            ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
              star (hA.eigenvectorUnitary : Matrix n n 𝕜)) *
            S⁻¹ * (hA.eigenvectorUnitary : Matrix n n 𝕜) := by
          simp only [Matrix.mul_assoc]
      _ = star (hA.eigenvectorUnitary : Matrix n n 𝕜) * (S * S⁻¹) *
            (hA.eigenvectorUnitary : Matrix n n 𝕜) := by
          rw [unitary_mul_star, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ (posDef_isUnit_det hS), Matrix.mul_one, unitary_star_mul]
  have hSinv : RCLike.re (S⁻¹).trace = ∑ i : n, RCLike.re (T⁻¹ i i) := by
    rw [← re_trace_eq_sum_re_diag, hT_inv]
    have hcyc : (star U * S⁻¹ * U).trace = (S⁻¹).trace := by
      dsimp only [U]
      calc
        (star (hA.eigenvectorUnitary : Matrix n n 𝕜) * S⁻¹ *
            (hA.eigenvectorUnitary : Matrix n n 𝕜)).trace
          = (star (hA.eigenvectorUnitary : Matrix n n 𝕜) *
              (S⁻¹ * (hA.eigenvectorUnitary : Matrix n n 𝕜))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (S⁻¹ * (hA.eigenvectorUnitary : Matrix n n 𝕜) *
              star (hA.eigenvectorUnitary : Matrix n n 𝕜)).trace :=
            trace_mul_comm _ _
        _ = (S⁻¹ * ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
              star (hA.eigenvectorUnitary : Matrix n n 𝕜))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (S⁻¹).trace := by rw [unitary_mul_star, Matrix.mul_one]
    rw [hcyc]
  exact ⟨hT, hAS, hSinv⟩

/-- **Spectral trace-inverse variational lower bound**: for positive-definite matrices
`A, S : Matrix n n 𝕜` and `lam > 0`,
`2 * Real.sqrt lam * ∑ i, Real.sqrt (hA.1.eigenvalues i) ≤`
`RCLike.re (A * S).trace + lam * RCLike.re (S⁻¹).trace`. -/
theorem PosDef.spectralTraceInv_le {A S : Matrix n n 𝕜} (hA : A.PosDef) (hS : S.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    2 * Real.sqrt lam * ∑ i : n, Real.sqrt (hA.1.eigenvalues i) ≤
      RCLike.re (A * S).trace + lam * RCLike.re (S⁻¹).trace := by
  obtain ⟨hT, hAS, hSinv⟩ := trace_prod_and_inv_in_eigenbasis hA.1 hS
  set U : Matrix n n 𝕜 := (hA.1.eigenvectorUnitary : Matrix n n 𝕜)
  set T : Matrix n n 𝕜 := star U * S * U
  rw [hAS, hSinv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ht_pos : 0 < RCLike.re (T i i) := (RCLike.pos_iff.mp hT.diag_pos).1
  have h1 := scalar_am_gm_trace_bound (hA.eigenvalues_pos i) ht_pos hlam
  have h2 := mul_le_mul_of_nonneg_left (hT.inv_diag_ge_inv i) hlam.le
  linarith

/-- **Unique minimizer of the spectral trace-inverse objective**: equality holds in
`Matrix.PosDef.spectralTraceInv_le` if and only if `S = Real.sqrt lam • hA.1.invSqrt`. -/
theorem PosDef.spectralTraceInv_eq_iff {A S : Matrix n n 𝕜} (hA : A.PosDef) (hS : S.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    RCLike.re (A * S).trace + lam * RCLike.re (S⁻¹).trace =
      2 * Real.sqrt lam * ∑ i : n, Real.sqrt (hA.1.eigenvalues i) ↔
      S = Real.sqrt lam • hA.1.invSqrt := by
  obtain ⟨hT, hAS, hSinv⟩ := trace_prod_and_inv_in_eigenbasis hA.1 hS
  set U : Matrix n n 𝕜 := (hA.1.eigenvectorUnitary : Matrix n n 𝕜)
  set T : Matrix n n 𝕜 := star U * S * U
  have hterm_le (i : n) :
      2 * Real.sqrt lam * Real.sqrt (hA.1.eigenvalues i) ≤
        hA.1.eigenvalues i * RCLike.re (T i i) + lam * RCLike.re (T⁻¹ i i) := by
    have ht_pos : 0 < RCLike.re (T i i) := (RCLike.pos_iff.mp hT.diag_pos).1
    have h1 := scalar_am_gm_trace_bound (hA.eigenvalues_pos i) ht_pos hlam
    have h2 := mul_le_mul_of_nonneg_left (hT.inv_diag_ge_inv i) hlam.le
    linarith
  have hsum_eq :
      RCLike.re (A * S).trace + lam * RCLike.re (S⁻¹).trace =
        2 * Real.sqrt lam * ∑ i : n, Real.sqrt (hA.1.eigenvalues i) ↔
        ∀ i : n,
          hA.1.eigenvalues i * RCLike.re (T i i) + lam * RCLike.re (T⁻¹ i i) =
            2 * Real.sqrt lam * Real.sqrt (hA.1.eigenvalues i) := by
    rw [hAS, hSinv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, eq_comm,
      Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hterm_le i)]
    simp only [Finset.mem_univ, forall_const, eq_comm]
  have hpoint_eq (i : n) :
      (hA.1.eigenvalues i * RCLike.re (T i i) + lam * RCLike.re (T⁻¹ i i) =
          2 * Real.sqrt lam * Real.sqrt (hA.1.eigenvalues i)) ↔
        (RCLike.re (T i i) = Real.sqrt lam * (Real.sqrt (hA.1.eigenvalues i))⁻¹ ∧
          RCLike.re (T⁻¹ i i) = (RCLike.re (T i i))⁻¹) := by
    have ht_pos : 0 < RCLike.re (T i i) := (RCLike.pos_iff.mp hT.diag_pos).1
    have hinv_ge := hT.inv_diag_ge_inv i
    have ham := scalar_am_gm_trace_bound (hA.eigenvalues_pos i) ht_pos hlam
    constructor
    · intro h
      have hlam_eq : lam * RCLike.re (T⁻¹ i i) = lam * (RCLike.re (T i i))⁻¹ := by
        linarith [ham, mul_le_mul_of_nonneg_left hinv_ge hlam.le]
      have hinv_eq : RCLike.re (T⁻¹ i i) = (RCLike.re (T i i))⁻¹ :=
        mul_left_cancel₀ hlam.ne' hlam_eq
      rw [hinv_eq] at h
      exact ⟨(scalar_am_gm_trace_eq_iff (hA.eigenvalues_pos i) ht_pos hlam).mp h, hinv_eq⟩
    · rintro ⟨ht_eq, hinv_eq⟩
      rw [hinv_eq]
      exact (scalar_am_gm_trace_eq_iff (hA.eigenvalues_pos i) ht_pos hlam).mpr ht_eq
  rw [hsum_eq]
  simp_rw [hpoint_eq, forall_and]
  set D : Matrix n n 𝕜 := diagonal (fun i : n ↦ ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : 𝕜))
  constructor
  · rintro ⟨ht_val, hinv_val⟩
    have hT_diag : T.IsDiag := by
      intro i j hij
      exact (hT.inv_diag_eq_inv_iff j).mp (hinv_val j) i hij
    have hT_eq : T = Real.sqrt lam • D := by
      rw [← hT_diag.diagonal_diag]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [D, diag_apply, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
          RCLike.real_smul_eq_coe_smul (K := 𝕜)]
        rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← ht_val i,
          isHermitian_diag_eq_ofReal hT.1 i]
      · simp [D, hij]
    calc
      S = (U * star U) * S * (U * star U) := by
          dsimp only [U]
          rw [unitary_mul_star, Matrix.one_mul, Matrix.mul_one]
      _ = U * T * star U := by
          dsimp only [T]
          simp only [Matrix.mul_assoc]
      _ = Real.sqrt lam • hA.1.invSqrt := by
          rw [hT_eq, IsHermitian.invSqrt_def, Matrix.mul_smul, Matrix.smul_mul]
  · intro hS_eq
    have hT_eq : T = Real.sqrt lam • D := by
      dsimp only [T, U]
      rw [hS_eq, IsHermitian.invSqrt_def, Matrix.mul_smul, Matrix.smul_mul]
      calc
        Real.sqrt lam • (star (hA.1.eigenvectorUnitary : Matrix n n 𝕜) *
            ((hA.1.eigenvectorUnitary : Matrix n n 𝕜) * D *
              star (hA.1.eigenvectorUnitary : Matrix n n 𝕜)) *
            (hA.1.eigenvectorUnitary : Matrix n n 𝕜))
          = Real.sqrt lam • ((star (hA.1.eigenvectorUnitary : Matrix n n 𝕜) *
              (hA.1.eigenvectorUnitary : Matrix n n 𝕜)) * D *
              (star (hA.1.eigenvectorUnitary : Matrix n n 𝕜) *
                (hA.1.eigenvectorUnitary : Matrix n n 𝕜))) := by
            simp only [Matrix.mul_assoc]
        _ = Real.sqrt lam • D := by
            rw [unitary_star_mul, Matrix.one_mul, Matrix.mul_one]
    have hT_diag : T.IsDiag := by
      rw [hT_eq]
      exact (isDiag_diagonal _).smul (Real.sqrt lam)
    refine ⟨fun i ↦ ?_, fun j ↦ (hT.inv_diag_eq_inv_iff j).mpr fun i hij ↦ hT_diag hij⟩
    rw [hT_eq]
    simp only [D, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, RCLike.ofReal_re]

end SpectralMinimization

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private def complexWitnessMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (2 : ℂ)
    else if i = 0 ∧ j = 1 then Complex.I
    else if i = 1 ∧ j = 0 then -Complex.I
    else (2 : ℂ)

private lemma complexWitnessMat_posDef : complexWitnessMat.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [complexWitnessMat]
  · rw [RCLike.pos_iff]
    have him : (star x ⬝ᵥ (complexWitnessMat *ᵥ x)).im = 0 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, complexWitnessMat]
      ring
    refine ⟨?_, him⟩
    have hre : (star x ⬝ᵥ (complexWitnessMat *ᵥ x)).re =
        ((x 0).re - (x 1).im) ^ 2 + ((x 0).im + (x 1).re) ^ 2 +
          (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, complexWitnessMat]
      ring
    change 0 < (star x ⬝ᵥ (complexWitnessMat *ᵥ x)).re
    rw [hre]
    by_contra hle
    push Not at hle
    have h0r : (x 0).re = 0 := by nlinarith
    have h0i : (x 0).im = 0 := by nlinarith
    have h1r : (x 1).re = 0 := by nlinarith
    have h1i : (x 1).im = 0 := by nlinarith
    apply hx
    funext i
    fin_cases i <;> exact Complex.ext (by simp [*]) (by simp [*])

private lemma complexWitnessMat_inv :
    complexWitnessMat⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then ((2 / 3 : ℝ) : ℂ)
        else if i = 0 ∧ j = 1 then ((-1 / 3 : ℝ) : ℂ) * Complex.I
        else if i = 1 ∧ j = 0 then ((1 / 3 : ℝ) : ℂ) * Complex.I
        else ((2 / 3 : ℝ) : ℂ) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexWitnessMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- **Complex non-diagonal Hermitian witness** on `Fin 2`:
for `B = [[2, i], [-i, 2]]`, `B` is positive definite and non-diagonal, and
`∑ i, (RCLike.re (B i i))⁻¹ = 1 < 4 / 3 = RCLike.re (B⁻¹).trace`. -/
theorem exists_posDef_sum_inv_diag_lt_trace_inv_fin2 :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ,
      B.PosDef ∧ ¬ B.IsDiag ∧
        ∑ i : Fin 2, (RCLike.re (B i i))⁻¹ < RCLike.re (B⁻¹).trace := by
  refine ⟨complexWitnessMat, complexWitnessMat_posDef, fun hdiag ↦ ?_, ?_⟩
  · have h01 : complexWitnessMat 0 1 = 0 := hdiag (by decide)
    simp [complexWitnessMat] at h01
  · rw [complexWitnessMat_inv]
    simp [complexWitnessMat, Matrix.trace, Fin.sum_univ_two]
    norm_num

/-- **Real diagonal equality witness** on `Fin 2`:
for `D = diagonal ![2, 6]`, `D` is positive definite and diagonal, achieving equality
`∑ i, (RCLike.re (D i i))⁻¹ = RCLike.re (D⁻¹).trace = 2 / 3` while exhibiting strict isotropic
gap `4 < 16 / 3 = RCLike.re D.trace * RCLike.re (D⁻¹).trace`. -/
theorem exists_posDef_isDiag_sum_inv_diag_eq_trace_inv_fin2 :
    ∃ D : Matrix (Fin 2) (Fin 2) ℝ,
      D.PosDef ∧ D.IsDiag ∧
        ∑ i : Fin 2, (RCLike.re (D i i))⁻¹ = RCLike.re (D⁻¹).trace ∧
        (Fintype.card (Fin 2) : ℝ) ^ 2 < RCLike.re D.trace * RCLike.re (D⁻¹).trace := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 6]
  have hD : D.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  refine ⟨D, hD, isDiag_diagonal _, hD.sum_inv_diag_eq_trace_inv_iff.mpr (isDiag_diagonal _), ?_⟩
  have hD_inv : D⁻¹ = diagonal ![1 / 2, 1 / 6] := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hD_inv]
  simp [D, Matrix.trace, Fin.sum_univ_two]
  norm_num

/-- **Isotropic equality and strict convexity witness** on `Fin 2`:
`C = (3 : ℝ) • 1` attains
`(Fintype.card (Fin 2) : ℝ) ^ 2 = RCLike.re C.trace * RCLike.re (C⁻¹).trace`,
and `B₁ = diagonal ![1, 2]`, `B₂ = diagonal ![2, 1]` exhibit strict midpoint convexity
`4 / 3 < 3 / 2` for `B ↦ RCLike.re (B⁻¹).trace`. -/
theorem exists_posDef_isotropic_trace_mul_trace_inv_eq_fin2 :
    (∃ C : Matrix (Fin 2) (Fin 2) ℝ,
      C.PosDef ∧
        (Fintype.card (Fin 2) : ℝ) ^ 2 = RCLike.re C.trace * RCLike.re (C⁻¹).trace) ∧
    (∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ,
      B₁.PosDef ∧ B₂.PosDef ∧ B₁ ≠ B₂ ∧
        RCLike.re (((1 / 2 : ℝ) • B₁ + (1 / 2 : ℝ) • B₂)⁻¹).trace <
          (1 / 2 : ℝ) * RCLike.re (B₁⁻¹).trace + (1 / 2 : ℝ) * RCLike.re (B₂⁻¹).trace) := by
  have hB1 : (diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB2 : (diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hne : (diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) ≠ diagonal ![2, 1] := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num at h00
  have hC : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    (PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)
  refine ⟨⟨(3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), hC, ?_⟩,
    ⟨diagonal ![1, 2], diagonal ![2, 1], hB1, hB2, hne,
      hB1.trace_inv_strict_convex_comb_lt hB2 hne
        (by norm_num) (by norm_num) (by norm_num)⟩⟩
  exact hC.card_sq_eq_trace_mul_trace_inv_iff.mpr (by simp [Matrix.trace])

/-- **Spectral trace-inverse minimizer witness** on `Fin 2`:
for `A = diagonal ![1, 4]` and `lam = 9`, `S_* = diagonal ![3, 3 / 2]` attains the exact minimum
`18 = 2 * Real.sqrt 9 * ∑ i, Real.sqrt (hA.1.eigenvalues i)` and satisfies
`S_* = Real.sqrt 9 • hA.1.invSqrt`, whereas `S₁ = 1` strictly exceeds the minimum (`23 > 18`). -/
theorem exists_spectralTraceInv_minimizer_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
    let Sstar : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 3 / 2]
    let S1 : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ (hA : A.PosDef), Sstar.PosDef ∧ S1.PosDef ∧
      RCLike.re (A * Sstar).trace + 9 * RCLike.re (Sstar⁻¹).trace =
        2 * Real.sqrt 9 * ∑ i : Fin 2, Real.sqrt (hA.1.eigenvalues i) ∧
      Sstar = Real.sqrt 9 • hA.1.invSqrt ∧
      2 * Real.sqrt 9 * ∑ i : Fin 2, Real.sqrt (hA.1.eigenvalues i) <
        RCLike.re (A * S1).trace + 9 * RCLike.re (S1⁻¹).trace := by
  intro A Sstar S1
  have hA : A.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hSstar : Sstar.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hS1 : S1.PosDef := PosDef.one
  have heig_sum : ∑ i : Fin 2, Real.sqrt (hA.1.eigenvalues i) = 3 := by
    have hroots : A.charpoly.roots = {(1 : ℝ), 4} := by
      rw [charpoly_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero 4)),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      rfl
    have hmap : Finset.univ.val.map hA.1.eigenvalues = {(1 : ℝ), 4} := by
      have h := hA.1.roots_charpoly_eq_eigenvalues
      rw [hroots] at h
      simpa [Function.comp_def] using h.symm
    have hsum : (Finset.univ.val.map hA.1.eigenvalues).map Real.sqrt =
        ({(1 : ℝ), 4} : Multiset ℝ).map Real.sqrt := congrArg (Multiset.map Real.sqrt) hmap
    have hsum' := congrArg Multiset.sum hsum
    simp only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum] at hsum'
    rw [hsum']
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]
    rw [Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hSstar_inv : Sstar⁻¹ = diagonal ![1 / 3, 2 / 3] := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hASstar : A * Sstar = diagonal ![3, 6] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [A, Sstar, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [A, Sstar, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [A, Sstar, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [A, Sstar, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
  have hobj_star : RCLike.re (A * Sstar).trace + 9 * RCLike.re (Sstar⁻¹).trace =
      2 * Real.sqrt 9 * ∑ i : Fin 2, Real.sqrt (hA.1.eigenvalues i) := by
    rw [hASstar, hSstar_inv, heig_sum, hsqrt9]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  refine ⟨hA, hSstar, hS1, hobj_star,
    (hA.spectralTraceInv_eq_iff hSstar (by norm_num)).mp hobj_star, ?_⟩
  rw [heig_sum, hsqrt9]
  simp only [S1, Matrix.mul_one, inv_one, A, trace_diagonal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.re_to_real]
  norm_num

end Witnesses

end Matrix
