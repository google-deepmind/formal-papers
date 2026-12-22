/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Norm and Trace Bounds for Ridge-Regularized Gram Resolvents

Elementary Euclidean spectral-norm, trace, and square-root congruence bounds for ridge-regularized
matrix resolvents `(Aᵀ * A + 1)⁻¹`, `(A * Aᵀ + 1)⁻¹`, and general positive definite regularized
forms `(Gᵀ * G + C₀⁻¹)⁻¹` and `(B * S⁻¹ * Bᵀ + D⁻¹)⁻¹` over `ℝ`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Matrix.posDef_transpose_mul_self_add_one`, `Matrix.posDef_mul_transpose_add_one`: positive
  definiteness of `Aᵀ * A + 1` and `A * Aᵀ + 1`.
* `Matrix.l2_opNorm_inv_transpose_mul_add_one_le`,
  `Matrix.l2_opNorm_inv_transpose_mul_add_one_mul_transpose_le`,
  `Matrix.l2_opNorm_inv_mul_transpose_add_one_mul_le`: spectral norm bounds `‖(Aᵀ * A + 1)⁻¹‖ ≤ 1`,
  `‖(Aᵀ * A + 1)⁻¹ * Aᵀ‖ ≤ 1 / 2`, and `‖(A * Aᵀ + 1)⁻¹ * A‖ ≤ 1 / 2`.
* `Matrix.trace_inv_transpose_mul_add_one_le`, `Matrix.trace_inv_mul_transpose_add_one_le`: trace
  bounds `((Aᵀ * A + 1)⁻¹).trace ≤ Fintype.card n` and
  `((A * Aᵀ + 1)⁻¹).trace ≤ Fintype.card m`.
* `Matrix.PosDef.cfcSqrt_inv`, `Matrix.PosSemidef.l2_opNorm_cfcSqrt_sq`,
  `Matrix.PosDef.trace_inv_transpose_mul_add_inv_mul_inv_le`,
  `Matrix.PosDef.l2_opNorm_cfcSqrt_inv_mul_inv_transpose_mul_add_inv_mul_transpose_le`,
  `Matrix.PosDef.l2_opNorm_cfcSqrt_inv_mul_inv_transpose_mul_add_inv_mul_cfcSqrt_le`,
  `Matrix.PosDef.trace_inv_mul_transpose_add_inv_mul_inv_le`,
  `Matrix.PosDef.l2_opNorm_cfcSqrt_inv_mul_inv_mul_transpose_add_inv_mul_le`: congruence trace and
  spectral-norm bounds for `(Gᵀ * G + C₀⁻¹)⁻¹` and `(B * S⁻¹ * Bᵀ + D⁻¹)⁻¹`.
* `Matrix.l2_opNorm_inv_one_add_one_fin_two`, `Matrix.trace_inv_zero_add_one_fin_two`: concrete
  `Fin 2` equality-attainment examples for `1 / 2` and `≤ 2`.

## References

* C. Meyer, *Matrix Analysis and Applied Linear Algebra*, SIAM, 2000,
  `doi:10.1137/1.9780898719512`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  `doi:10.1017/cbo9780511810817`.
* G. W. Stewart, *On the Perturbation of Pseudo-Inverses, Projections and Linear Least Squares
  Problems*, SIAM Review **19** (1977), no. 4, 634–662, `doi:10.1137/1019104`.
* C. Y. Deng, *A generalization of the Sherman–Morrison–Woodbury formula*, Appl. Math. Lett.
  **24** (2011), no. 9, 1561–1564, `doi:10.1016/j.aml.2011.03.046`.
* Austin Brown, *Geometric ergodicity of Gibbs samplers for Bayesian error-in-variable
  regression*, arXiv:2209.08301 (2022) (source licensed under CC BY 4.0).

## Tags

ridge regularization, Tikhonov regularization, Gram matrix, spectral norm, Loewner order,
matrix square root
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

section EuclideanRidge

variable {m n : Type*}

/-- For any real matrix `A`, `Aᵀ * A + 1` is symmetric positive definite. -/
theorem posDef_transpose_mul_self_add_one [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) :
    (Aᵀ * A + 1).PosDef := by
  have hgram : (Aᵀ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  exact PosDef.one.posSemidef_add hgram

/-- For any real matrix `A`, `A * Aᵀ + 1` is symmetric positive definite. -/
theorem posDef_mul_transpose_add_one [Fintype n] [DecidableEq m] (A : Matrix m n ℝ) :
    (A * Aᵀ + 1).PosDef := by
  simpa only [transpose_transpose] using posDef_transpose_mul_self_add_one Aᵀ

/-- Euclidean vector norm of `A *ᵥ x` squared equals `⟪x, (Aᵀ * A) *ᵥ x⟫` on `EuclideanSpace`. -/
private lemma norm_toEuclideanLin_sq [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ^ 2 = ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  simpa only [toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    conjTranspose_eq_transpose_of_trivial] using A.inner_toEuclideanLin_toEuclideanLin 1 x

/-- Helper: `⟪x, (Aᵀ * A + 1).toEuclideanLin x⟫ = ‖A.toEuclideanLin x‖ ^ 2 + ‖x‖ ^ 2`. -/
private lemma inner_transpose_mul_self_add_one [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ⟪x, (Aᵀ * A + 1).toEuclideanLin x⟫_ℝ = ‖A.toEuclideanLin x‖ ^ 2 + ‖x‖ ^ 2 := by
  rw [map_add, LinearMap.add_apply, inner_add_right, ← norm_toEuclideanLin_sq, toLpLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq]

/-- Helper: `(Aᵀ * A + 1).toEuclideanLin ((Aᵀ * A + 1)⁻¹.toEuclideanLin v) = v`. -/
private lemma toEuclideanLin_transpose_mul_add_one_inv [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (Aᵀ * A + 1).toEuclideanLin ((Aᵀ * A + 1)⁻¹.toEuclideanLin v) = v := by
  let _ : Invertible (Aᵀ * A + 1) := (posDef_transpose_mul_self_add_one A).isUnit.invertible
  change ((Aᵀ * A + 1).toEuclideanLin ∘ₗ (Aᵀ * A + 1)⁻¹.toEuclideanLin) v = v
  rw [← toLpLin_mul_same, Matrix.mul_inv_of_invertible, toLpLin_one, LinearMap.id_apply]

/-- Bound `‖(Aᵀ * A + 1)⁻¹ *ᵥ v‖ ≤ ‖v‖` for every `v : EuclideanSpace ℝ n`. -/
private lemma norm_inv_transpose_mul_add_one_mulVec_le [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    ‖(Aᵀ * A + 1)⁻¹.toEuclideanLin v‖ ≤ ‖v‖ := by
  set y : EuclideanSpace ℝ n := (Aᵀ * A + 1)⁻¹.toEuclideanLin v
  have hsq : ‖A.toEuclideanLin y‖ ^ 2 + ‖y‖ ^ 2 = ⟪y, v⟫_ℝ := by
    rw [← toEuclideanLin_transpose_mul_add_one_inv A v, inner_transpose_mul_self_add_one]
  have hcs : ⟪y, v⟫_ℝ ≤ ‖y‖ * ‖v‖ := real_inner_le_norm y v
  have hy_sq : ‖y‖ ^ 2 ≤ ‖y‖ * ‖v‖ := by nlinarith [sq_nonneg ‖A.toEuclideanLin y‖]
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
  · simp [← hy0]
  · exact le_of_mul_le_mul_left (by simpa [sq] using hy_sq) hy_pos

/-- Spectral norm bound `‖(Aᵀ * A + 1)⁻¹‖ ≤ 1` for every real rectangular matrix `A`. -/
theorem l2_opNorm_inv_transpose_mul_add_one_le [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ‖(Aᵀ * A + 1)⁻¹‖ ≤ 1 := by
  rw [l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro v
  change ‖(Aᵀ * A + 1)⁻¹.toEuclideanLin v‖ ≤ 1 * ‖v‖
  simpa only [one_mul] using norm_inv_transpose_mul_add_one_mulVec_le A v

/-- Spectral norm bound `‖(Aᵀ * A + 1)⁻¹ * Aᵀ‖ ≤ 1 / 2` for every real rectangular matrix `A`.
-/
theorem l2_opNorm_inv_transpose_mul_add_one_mul_transpose_le [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖(Aᵀ * A + 1)⁻¹ * Aᵀ‖ ≤ 1 / 2 := by
  rw [l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff (by norm_num)]
  intro x
  set y : EuclideanSpace ℝ n := (Aᵀ * A + 1)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin x)
  change ‖((Aᵀ * A + 1)⁻¹ * Aᵀ).toEuclideanLin x‖ ≤ (1 / 2 : ℝ) * ‖x‖
  have hy_def : ((Aᵀ * A + 1)⁻¹ * Aᵀ).toEuclideanLin x = y := by
    rw [toLpLin_mul_same, LinearMap.comp_apply]
  have hy_eq : (Aᵀ * A + 1).toEuclideanLin y = Aᵀ.toEuclideanLin x :=
    toEuclideanLin_transpose_mul_add_one_inv A (Aᵀ.toEuclideanLin x)
  have hinner : ‖A.toEuclideanLin y‖ ^ 2 + ‖y‖ ^ 2 = ⟪A.toEuclideanLin y, x⟫_ℝ := by
    rw [← inner_transpose_mul_self_add_one, hy_eq, ← conjTranspose_eq_transpose_of_trivial A,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hcs : ⟪A.toEuclideanLin y, x⟫_ℝ ≤ ‖A.toEuclideanLin y‖ * ‖x‖ :=
    real_inner_le_norm _ _
  have ham : ‖A.toEuclideanLin y‖ * ‖x‖ ≤ ‖A.toEuclideanLin y‖ ^ 2 + (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖A.toEuclideanLin y‖ - (1 / 2 : ℝ) * ‖x‖)]
  have hysq : ‖y‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by linarith
  rw [hy_def]
  exact (sq_le_sq₀ (norm_nonneg y) (by positivity)).mp (by simpa [mul_pow] using hysq)

/-- Spectral norm bound `‖(A * Aᵀ + 1)⁻¹ * A‖ ≤ 1 / 2` for every real rectangular matrix `A`. -/
theorem l2_opNorm_inv_mul_transpose_add_one_mul_le [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖(A * Aᵀ + 1)⁻¹ * A‖ ≤ 1 / 2 := by
  simpa only [transpose_transpose] using l2_opNorm_inv_transpose_mul_add_one_mul_transpose_le Aᵀ

/-- Trace bound `((Aᵀ * A + 1)⁻¹).trace ≤ Fintype.card n`. -/
theorem trace_inv_transpose_mul_add_one_le [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ((Aᵀ * A + 1)⁻¹).trace ≤ (Fintype.card n : ℝ) := by
  have h1le : (1 : Matrix n n ℝ) ≤ Aᵀ * A + 1 := by
    rw [Matrix.le_iff, add_sub_cancel_right]
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  have hinv_le : (Aᵀ * A + 1)⁻¹ ≤ (1 : Matrix n n ℝ) := by
    simpa only [inv_one] using PosDef.one.inv_le_inv h1le
  have hpsd : ((1 : Matrix n n ℝ) - (Aᵀ * A + 1)⁻¹).PosSemidef := Matrix.le_iff.mp hinv_le
  have htr : 0 ≤ ((1 : Matrix n n ℝ) - (Aᵀ * A + 1)⁻¹).trace := hpsd.trace_nonneg
  rw [trace_sub, trace_one] at htr
  linarith

/-- Trace bound `((A * Aᵀ + 1)⁻¹).trace ≤ Fintype.card m`. -/
theorem trace_inv_mul_transpose_add_one_le [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) :
    ((A * Aᵀ + 1)⁻¹).trace ≤ (Fintype.card m : ℝ) := by
  simpa only [transpose_transpose] using trace_inv_transpose_mul_add_one_le Aᵀ

end EuclideanRidge

section CfcSqrtAndCongruence

variable {m n : Type*}

/-- The square root `CFC.sqrt S⁻¹` of the inverse of a positive definite real matrix `S` is
positive definite. -/
theorem PosDef.cfcSqrt_inv [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosDef) :
    (CFC.sqrt S⁻¹).PosDef := by
  have hunit : IsUnit (CFC.sqrt S⁻¹) := hS.inv.isStrictlyPositive.isUnit_cfcSqrt S⁻¹
  exact isStrictlyPositive_iff_posDef.1
    (IsStrictlyPositive.iff_of_unital.2 ⟨CFC.sqrt_nonneg S⁻¹, hunit⟩)

/-- For a real positive semidefinite matrix `S`, `‖CFC.sqrt S‖ ^ 2 = ‖S‖`. -/
theorem PosSemidef.l2_opNorm_cfcSqrt_sq [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) :
    ‖CFC.sqrt S‖ ^ 2 = ‖S‖ := by
  have hh : (CFC.sqrt S).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  rw [pow_two, ← l2_opNorm_conjTranspose_mul_self (CFC.sqrt S),
    conjTranspose_eq_transpose_of_trivial, ← conjTranspose_eq_transpose_of_trivial (CFC.sqrt S),
    hh.eq, CFC.sqrt_mul_sqrt_self S hS.nonneg]

/-- Helper congruence identity: `(Gᵀ * G + C₀⁻¹)⁻¹` conjugated by `CFC.sqrt C₀⁻¹` equals
`((G * (CFC.sqrt C₀⁻¹)⁻¹)ᵀ * (G * (CFC.sqrt C₀⁻¹)⁻¹) + 1)⁻¹`. -/
private lemma congruence_inv_transpose_mul_add_inv [Fintype m] [Fintype n] [DecidableEq n]
    {C₀ : Matrix n n ℝ} (hC₀ : C₀.PosDef) (G : Matrix m n ℝ) :
    let R := CFC.sqrt C₀⁻¹
    let A := G * R⁻¹
    R * (Gᵀ * G + C₀⁻¹)⁻¹ * R = (Aᵀ * A + 1)⁻¹ := by
  intro R A
  have hR : R.PosDef := hC₀.cfcSqrt_inv
  have hRinv_sym : (R⁻¹)ᵀ = R⁻¹ := hR.inv.isHermitian.eq
  have hRR : R * R = C₀⁻¹ := CFC.sqrt_mul_sqrt_self C₀⁻¹ hC₀.inv.posSemidef.nonneg
  let _ : Invertible R := hR.isUnit.invertible
  let _ : Invertible (Gᵀ * G + C₀⁻¹) := by
    have hG : (Gᵀ * G).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self G
    exact (hC₀.inv.posSemidef_add hG).isUnit.invertible
  have hconj : R⁻¹ * (Gᵀ * G + C₀⁻¹) * R⁻¹ = Aᵀ * A + 1 := by
    simp only [A, Matrix.transpose_mul, hRinv_sym, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
    have hCeq : R⁻¹ * (C₀⁻¹ * R⁻¹) = 1 := by
      rw [← hRR, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one,
        Matrix.inv_mul_of_invertible]
    rw [hCeq]
  rw [← hconj, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_inv_of_invertible,
    Matrix.mul_assoc]

/-- Helper square-root factorization `B * S⁻¹ * Bᵀ = (CFC.sqrt S⁻¹ * Bᵀ)ᵀ * (CFC.sqrt S⁻¹ * Bᵀ)`
for positive definite `S`. -/
private lemma mul_inv_mul_transpose_eq_cfcSqrt [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.PosDef) (B : Matrix n m ℝ) :
    B * S⁻¹ * Bᵀ = (CFC.sqrt S⁻¹ * Bᵀ)ᵀ * (CFC.sqrt S⁻¹ * Bᵀ) := by
  have hRR : CFC.sqrt S⁻¹ * CFC.sqrt S⁻¹ = S⁻¹ :=
    CFC.sqrt_mul_sqrt_self S⁻¹ hS.inv.posSemidef.nonneg
  have hRsym : (CFC.sqrt S⁻¹)ᵀ = CFC.sqrt S⁻¹ := hS.cfcSqrt_inv.isHermitian.eq
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, hRsym, Matrix.mul_assoc,
    Matrix.mul_assoc B, ← Matrix.mul_assoc (CFC.sqrt S⁻¹), hRR]

/-- Trace bound `((Gᵀ * G + C₀⁻¹)⁻¹ * C₀⁻¹).trace ≤ Fintype.card n` for positive definite `C₀`.
-/
theorem PosDef.trace_inv_transpose_mul_add_inv_mul_inv_le [Fintype m] [Fintype n] [DecidableEq n]
    {C₀ : Matrix n n ℝ} (hC₀ : C₀.PosDef) (G : Matrix m n ℝ) :
    ((Gᵀ * G + C₀⁻¹)⁻¹ * C₀⁻¹).trace ≤ (Fintype.card n : ℝ) := by
  set R := CFC.sqrt C₀⁻¹
  have hRR : R * R = C₀⁻¹ := CFC.sqrt_mul_sqrt_self C₀⁻¹ hC₀.inv.posSemidef.nonneg
  calc ((Gᵀ * G + C₀⁻¹)⁻¹ * C₀⁻¹).trace
      = ((Gᵀ * G + C₀⁻¹)⁻¹ * R * R).trace := by rw [← hRR, Matrix.mul_assoc]
    _ = (R * (Gᵀ * G + C₀⁻¹)⁻¹ * R).trace := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((G * R⁻¹)ᵀ * (G * R⁻¹) + 1)⁻¹.trace := by
        rw [congruence_inv_transpose_mul_add_inv hC₀ G]
    _ ≤ (Fintype.card n : ℝ) := trace_inv_transpose_mul_add_one_le (G * R⁻¹)

/-- Spectral norm bound `‖CFC.sqrt C₀⁻¹ * (Gᵀ * G + C₀⁻¹)⁻¹ * Gᵀ‖ ≤ 1 / 2` for `C₀.PosDef`. -/
theorem PosDef.l2_opNorm_cfcSqrt_inv_mul_inv_transpose_mul_add_inv_mul_transpose_le
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {C₀ : Matrix n n ℝ} (hC₀ : C₀.PosDef) (G : Matrix m n ℝ) :
    ‖CFC.sqrt C₀⁻¹ * (Gᵀ * G + C₀⁻¹)⁻¹ * Gᵀ‖ ≤ 1 / 2 := by
  set R := CFC.sqrt C₀⁻¹
  have hR : R.PosDef := hC₀.cfcSqrt_inv
  have hRinv_sym : (R⁻¹)ᵀ = R⁻¹ := hR.inv.isHermitian.eq
  let _ : Invertible R := hR.isUnit.invertible
  have heq : R * (Gᵀ * G + C₀⁻¹)⁻¹ * Gᵀ = ((G * R⁻¹)ᵀ * (G * R⁻¹) + 1)⁻¹ * (G * R⁻¹)ᵀ := by
    rw [← congruence_inv_transpose_mul_add_inv hC₀ G, Matrix.transpose_mul, hRinv_sym]
    calc R * (Gᵀ * G + C₀⁻¹)⁻¹ * Gᵀ
        = R * (Gᵀ * G + C₀⁻¹)⁻¹ * ((1 : Matrix n n ℝ) * Gᵀ) := by rw [Matrix.one_mul]
      _ = R * (Gᵀ * G + C₀⁻¹)⁻¹ * ((R * R⁻¹) * Gᵀ) := by rw [Matrix.mul_inv_of_invertible]
      _ = R * (Gᵀ * G + C₀⁻¹)⁻¹ * R * (R⁻¹ * Gᵀ) := by simp only [Matrix.mul_assoc]
  rw [heq]
  exact l2_opNorm_inv_transpose_mul_add_one_mul_transpose_le (G * R⁻¹)

/-- Spectral norm bound `‖CFC.sqrt C₀⁻¹ * (Gᵀ * G + C₀⁻¹)⁻¹ * CFC.sqrt C₀⁻¹‖ ≤ 1` for
`C₀.PosDef`. -/
theorem PosDef.l2_opNorm_cfcSqrt_inv_mul_inv_transpose_mul_add_inv_mul_cfcSqrt_le
    [Fintype m] [Fintype n] [DecidableEq n] {C₀ : Matrix n n ℝ} (hC₀ : C₀.PosDef)
    (G : Matrix m n ℝ) :
    ‖CFC.sqrt C₀⁻¹ * (Gᵀ * G + C₀⁻¹)⁻¹ * CFC.sqrt C₀⁻¹‖ ≤ 1 := by
  rw [congruence_inv_transpose_mul_add_inv hC₀ G]
  exact l2_opNorm_inv_transpose_mul_add_one_le (G * (CFC.sqrt C₀⁻¹)⁻¹)

/-- Trace bound `((B * S⁻¹ * Bᵀ + D⁻¹)⁻¹ * D⁻¹).trace ≤ Fintype.card n` for `D.PosDef` and
`S.PosDef`. -/
theorem PosDef.trace_inv_mul_transpose_add_inv_mul_inv_le [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {D : Matrix n n ℝ} {S : Matrix m m ℝ}
    (hD : D.PosDef) (hS : S.PosDef) (B : Matrix n m ℝ) :
    ((B * S⁻¹ * Bᵀ + D⁻¹)⁻¹ * D⁻¹).trace ≤ (Fintype.card n : ℝ) := by
  rw [mul_inv_mul_transpose_eq_cfcSqrt hS B]
  exact hD.trace_inv_transpose_mul_add_inv_mul_inv_le (CFC.sqrt S⁻¹ * Bᵀ)

/-- Spectral norm bound
`‖CFC.sqrt D⁻¹ * (B * S⁻¹ * Bᵀ + D⁻¹)⁻¹ * B * S⁻¹‖ ≤ (1 / 2) * ‖CFC.sqrt S⁻¹‖`
for positive definite `D` and `S`. -/
theorem PosDef.l2_opNorm_cfcSqrt_inv_mul_inv_mul_transpose_add_inv_mul_le [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {D : Matrix n n ℝ} {S : Matrix m m ℝ} (hD : D.PosDef)
    (hS : S.PosDef) (B : Matrix n m ℝ) :
    ‖CFC.sqrt D⁻¹ * (B * S⁻¹ * Bᵀ + D⁻¹)⁻¹ * B * S⁻¹‖ ≤ (1 / 2 : ℝ) * ‖CFC.sqrt S⁻¹‖ := by
  set R := CFC.sqrt S⁻¹
  have hRR : R * R = S⁻¹ := CFC.sqrt_mul_sqrt_self S⁻¹ hS.inv.posSemidef.nonneg
  have hRsym : Rᵀ = R := hS.cfcSqrt_inv.isHermitian.eq
  have hBS : B * S⁻¹ = (R * Bᵀ)ᵀ * R := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hRsym, Matrix.mul_assoc, hRR]
  have heq : CFC.sqrt D⁻¹ * (B * S⁻¹ * Bᵀ + D⁻¹)⁻¹ * B * S⁻¹ =
      (CFC.sqrt D⁻¹ * ((R * Bᵀ)ᵀ * (R * Bᵀ) + D⁻¹)⁻¹ * (R * Bᵀ)ᵀ) * R := by
    rw [mul_inv_mul_transpose_eq_cfcSqrt hS B, Matrix.mul_assoc _ B S⁻¹, hBS]
    simp only [R, Matrix.mul_assoc]
  rw [heq]
  refine (l2_opNorm_mul _ R).trans ?_
  have hle := hD.l2_opNorm_cfcSqrt_inv_mul_inv_transpose_mul_add_inv_mul_transpose_le (R * Bᵀ)
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg R)

end CfcSqrtAndCongruence

section Witnesses

/-- `Fin 2` equality witness for `l2_opNorm_inv_transpose_mul_add_one_mul_transpose_le`:
for `A = 1`, `‖((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 + 1)⁻¹ * 1ᵀ‖ = 1 / 2`. -/
theorem l2_opNorm_inv_one_add_one_fin_two :
    ‖((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 + 1)⁻¹ * 1ᵀ‖ = 1 / 2 := by
  have hmul : ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 + 1) * ((1 / 2 : ℝ) • 1) = 1 := by
    rw [Matrix.transpose_one, Matrix.mul_one, ← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ),
      Algebra.smul_mul_assoc, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num
  have hinv : ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 + 1)⁻¹ = (1 / 2 : ℝ) • 1 :=
    Matrix.inv_eq_right_inv hmul
  have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 + 1)⁻¹ * 1ᵀ =
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [hinv, Matrix.transpose_one, Matrix.mul_one]
  rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num),
    show ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 from
      le_antisymm l2_opNorm_one_le (by
        simpa only [Matrix.one_apply_eq, norm_one] using
          norm_apply_le_l2_opNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
    mul_one]

/-- `Fin 2` equality witness for `trace_inv_transpose_mul_add_one_le`:
at `A = 0`, `((0ᵀ * 0 + 1)⁻¹).trace = 2`. -/
theorem trace_inv_zero_add_one_fin_two :
    (((0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 0 + 1)⁻¹).trace = 2 := by
  simp

end Witnesses

end Matrix
