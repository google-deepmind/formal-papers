/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.ErrorConstant
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import PaperLib.Analysis.Matrix.Perturbation

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Higham $\gamma_m$ Error Factors, Floating-Point Matrix Sums, and Frobenius Condition Numbers

This module develops Higham's cumulative relative-error factor $\gamma_m(u) = m u / (1 - m u)$,
left-to-right floating-point matrix summation, Frobenius-norm rounding error bounds for matrix
sums and products, and two-sided comparisons between the Euclidean spectral and Frobenius condition
numbers. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `FloatingPoint.gammaFactor`: Higham's cumulative relative-error factor
  $\gamma_m(u) = m u / (1 - m u)$.
- `FloatingPoint.flMatSum`: entrywise left-to-right floating-point sum of a finite matrix family.
- `Matrix.frobeniusCondNumber`: Frobenius condition number $\kappa_F(A) = \|A\|_F \|A^{-1}\|_F$.

## Main results

- `FloatingPoint.gammaFactor_zero_left`, `FloatingPoint.gammaFactor_zero_right`,
  `FloatingPoint.gammaFactor_nonneg`, `FloatingPoint.gammaFactor_pos`,
  `FloatingPoint.gammaFactor_mono_left`, `FloatingPoint.gammaFactor_mono_right`,
  `FloatingPoint.one_add_pow_sub_one_le_gammaFactor`,
  `FloatingPoint.gammaFactor_add_gammaFactor_add_mul_le`: algebraic properties, monotonicity,
  exponential bound $(1 + u)^m - 1 \le \gamma_m(u)$, and sub-composition inequality.
- `FloatingPoint.entryAbs_sum_sub_flMatSum_le`,
  `FloatingPoint.frobenius_sum_sub_flMatSum_le`,
  `FloatingPoint.frobenius_mul_sub_flMatMul_le`: entrywise and Frobenius-norm forward rounding-error
  bounds for floating-point matrix summation and multiplication.
- `Matrix.frobeniusCondNumber_nonneg`, `Matrix.frobeniusCondNumber_zero`,
  `Matrix.frobeniusCondNumber_eq_zero_of_det_eq_zero`, `Matrix.frobeniusCondNumber_inv`,
  `Matrix.l2CondNumber_le_frobeniusCondNumber`,
  `Matrix.frobeniusCondNumber_le_natCast_mul_l2CondNumber`: basic identities and two-sided
  comparison $\kappa_2(A) \le \kappa_F(A) \le n\,\kappa_2(A)$.

## References

* [N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, Philadelphia,
  PA, 2002, Chapter 3 and Section 6.2][higham2002], doi:10.1137/1.9780898718027,
  ISBN 978-0-89871-521-7.
* Tomoya Miyashita, Shuhei Kudo, Yusaku Yamamoto, *Roundoff error analysis of the double
  exponential formula-based method for the matrix sign function*, arXiv:2309.17228 (2023)
  (source licensed under CC BY 4.0).

## Tags

floating point, rounding error, Higham gamma factor, matrix summation, Frobenius norm,
condition number
-/

public section

namespace FloatingPoint

/-! ### Higham's $\gamma_m$ cumulative rounding-error factor -/

section GammaFactor

/-- Higham's cumulative relative rounding-error factor `γ_m(u) = (m * u) / (1 - m * u)`. -/
@[expose] noncomputable def gammaFactor (m : ℕ) (u : ℝ) : ℝ := gammaConst m u

/-- Definitional expansion of `FloatingPoint.gammaFactor`. -/
theorem gammaFactor_def (m : ℕ) (u : ℝ) :
    gammaFactor m u = (m : ℝ) * u / (1 - (m : ℝ) * u) := by rfl

/-- At `m = 0`, `FloatingPoint.gammaFactor 0 u` vanishes. -/
@[simp, grind =] theorem gammaFactor_zero_left (u : ℝ) : gammaFactor 0 u = 0 := gammaConst_zero u

/-- At `u = 0`, `FloatingPoint.gammaFactor m 0` vanishes. -/
@[simp, grind =] theorem gammaFactor_zero_right (m : ℕ) : gammaFactor m 0 = 0 :=
  gammaConst_zero_right m

/-- Nonnegativity of `FloatingPoint.gammaFactor m u` whenever `0 ≤ u` and `m * u < 1`. -/
theorem gammaFactor_nonneg {m : ℕ} {u : ℝ} (hu : 0 ≤ u) (hmu : (m : ℝ) * u < 1) :
    0 ≤ gammaFactor m u := gammaConst_nonneg m hu hmu

/-- Strict positivity of `FloatingPoint.gammaFactor m u` whenever `1 ≤ m`, `0 < u`, and
`m * u < 1`. -/
theorem gammaFactor_pos {m : ℕ} {u : ℝ} (hm : 1 ≤ m) (hu : 0 < u) (hmu : (m : ℝ) * u < 1) :
    0 < gammaFactor m u := gammaConst_pos hm hu hmu

/-- Monotonicity of `FloatingPoint.gammaFactor` in the integer count `m` for `0 ≤ u` and
`m₂ * u < 1`. -/
theorem gammaFactor_mono_left {m₁ m₂ : ℕ} {u : ℝ} (hm : m₁ ≤ m₂) (hu : 0 ≤ u)
    (hm₂u : (m₂ : ℝ) * u < 1) : gammaFactor m₁ u ≤ gammaFactor m₂ u :=
  gammaConst_mono_left hm hu hm₂u

/-- Monotonicity of `FloatingPoint.gammaFactor` in `u ≥ 0` when `m * u₂ < 1`. -/
theorem gammaFactor_mono_right {m : ℕ} {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂)
    (hmu₂ : (m : ℝ) * u₂ < 1) : gammaFactor m u₁ ≤ gammaFactor m u₂ :=
  gammaConst_mono_right m hu₁ hu hmu₂

/-- Higham's exponential-to-rational bound `(1 + u) ^ m - 1 ≤ gammaFactor m u` for `0 ≤ u` and
`m * u < 1`. -/
theorem one_add_pow_sub_one_le_gammaFactor {m : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hmu : (m : ℝ) * u < 1) : (1 + u) ^ m - 1 ≤ gammaFactor m u :=
  one_add_pow_sub_one_le_gammaConst m hu hmu

/-- Higham's sub-composition inequality
`γ_j(u) + γ_k(u) + γ_j(u) * γ_k(u) ≤ γ_{j + k}(u)` for `0 ≤ u` and `(j + k) * u < 1`. -/
theorem gammaFactor_add_gammaFactor_add_mul_le {j k : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hjku : ((j + k : ℕ) : ℝ) * u < 1) :
    gammaFactor j u + gammaFactor k u + gammaFactor j u * gammaFactor k u ≤
      gammaFactor (j + k) u := gammaConst_add_mul_le hu hjku

end GammaFactor

/-! ### Floating-point matrix summation and Frobenius-norm error bounds -/

section MatrixSumAndFrobenius

variable {I J : Type*}

/-- Entrywise left-to-right floating-point sum of a finite family of real matrices. -/
@[expose] def flMatSum {m : ℕ} (T : Fin m → Matrix I J ℝ)
    (η : Fin m → Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ flSum (fun k ↦ T k i j) (fun k ↦ η k i j)

/-- Definitional expansion of `FloatingPoint.flMatSum`. -/
theorem flMatSum_def {m : ℕ} (T : Fin m → Matrix I J ℝ) (η : Fin m → Matrix I J ℝ) :
    flMatSum T η = Matrix.of fun i j ↦ flSum (fun k ↦ T k i j) (fun k ↦ η k i j) := by rfl

/-- Entrywise evaluation of `FloatingPoint.flMatSum`. -/
@[simp, grind =] theorem flMatSum_apply {m : ℕ} (T : Fin m → Matrix I J ℝ)
    (η : Fin m → Matrix I J ℝ) (i : I) (j : J) :
    flMatSum T η i j = flSum (fun k ↦ T k i j) (fun k ↦ η k i j) := by rfl

/-- With zero rounding perturbations, `FloatingPoint.flMatSum T 0` equals `∑ k, T k`. -/
@[simp, grind =] theorem flMatSum_zero_pert {m : ℕ} (T : Fin m → Matrix I J ℝ) :
    flMatSum T 0 = ∑ k : Fin m, T k := by
  ext i j
  have h0 : (fun k : Fin m ↦ (0 : Fin m → Matrix I J ℝ) k i j) = 0 := rfl
  rw [flMatSum_apply, h0, flSum_zero_pert, Matrix.sum_apply]

/-- Entrywise error bound for left-to-right floating-point matrix summation in terms of
`gammaFactor (m - 1) u`. -/
theorem entryAbs_sum_sub_flMatSum_le {m : ℕ} (T : Fin m → Matrix I J ℝ)
    (η : Fin m → Matrix I J ℝ) {u : ℝ} (hu : 0 ≤ u) (hm1u : ((m - 1 : ℕ) : ℝ) * u < 1)
    (hη : ∀ k i j, |η k i j| ≤ u) (i : I) (j : J) :
    Matrix.entryAbs (∑ k : Fin m, T k - flMatSum T η) i j ≤
      (gammaFactor (m - 1) u • ∑ k : Fin m, Matrix.entryAbs (T k)) i j := by
  simp only [Matrix.entryAbs_apply, Matrix.sub_apply, Matrix.sum_apply, flMatSum_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hcomp := abs_sum_sub_flSum_le_mul (fun k ↦ T k i j) (fun k ↦ η k i j) hu (fun k ↦ hη k i j)
  have hsum_nn : 0 ≤ ∑ k : Fin m, |T k i j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact le_trans hcomp
    (mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_gammaFactor hu hm1u) hsum_nn)

section FrobeniusBounds

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_entryAbs [Fintype I] [Fintype J] (M : Matrix I J ℝ) :
    ‖Matrix.entryAbs M‖ = ‖M‖ := by
  have heq : Matrix.entryAbs M = M.map abs := by
    ext i j; simp [Matrix.entryAbs_apply]
  rw [heq]
  exact Matrix.frobenius_norm_map_eq M abs abs_abs

private lemma frobenius_norm_mono_of_entryAbs_le [Fintype I] [Fintype J]
    {A B : Matrix I J ℝ} (h : ∀ i j, Matrix.entryAbs A i j ≤ B i j) : ‖A‖ ≤ ‖B‖ := by
  rw [Matrix.frobenius_norm_def A, Matrix.frobenius_norm_def B]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Real.rpow_nonneg (norm_nonneg _) _) ?_ (by norm_num)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hij : |A i j| ≤ B i j := by simpa only [Matrix.entryAbs_apply] using h i j
  have hB_nn : 0 ≤ B i j := le_trans (abs_nonneg _) hij
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hB_nn]
  exact hij

/-- Frobenius-norm forward error bound for left-to-right floating-point matrix summation. -/
theorem frobenius_sum_sub_flMatSum_le [Fintype I] [Fintype J] {m : ℕ}
    (T : Fin m → Matrix I J ℝ) (η : Fin m → Matrix I J ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hm1u : ((m - 1 : ℕ) : ℝ) * u < 1) (hη : ∀ k i j, |η k i j| ≤ u) :
    ‖∑ k : Fin m, T k - flMatSum T η‖ ≤ gammaFactor (m - 1) u * ∑ k : Fin m, ‖T k‖ := by
  have hmono := frobenius_norm_mono_of_entryAbs_le
    (entryAbs_sum_sub_flMatSum_le T η hu hm1u hη)
  have hγ_nn : 0 ≤ gammaFactor (m - 1) u := gammaFactor_nonneg hu hm1u
  calc
    ‖∑ k : Fin m, T k - flMatSum T η‖
        ≤ ‖gammaFactor (m - 1) u • ∑ k : Fin m, Matrix.entryAbs (T k)‖ := hmono
    _ = gammaFactor (m - 1) u * ‖∑ k : Fin m, Matrix.entryAbs (T k)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ_nn]
    _ ≤ gammaFactor (m - 1) u * ∑ k : Fin m, ‖Matrix.entryAbs (T k)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hγ_nn
    _ = gammaFactor (m - 1) u * ∑ k : Fin m, ‖T k‖ := by
        simp_rw [frobenius_norm_entryAbs]

/-- Frobenius-norm forward error bound for conventional floating-point matrix multiplication. -/
theorem frobenius_mul_sub_flMatMul_le [Fintype I] [Fintype J] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) (B : Matrix (Fin n) J ℝ) (δ η : I → J → Fin n → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1)
    (hδ : ∀ i j k, |δ i j k| ≤ u) (hη : ∀ i j k, |η i j k| ≤ u) :
    ‖A * B - flMatMul A B δ η‖ ≤ gammaFactor n u * ‖A‖ * ‖B‖ := by
  have hγ_nn : 0 ≤ gammaFactor n u := gammaFactor_nonneg hu hnu
  have hentry : ∀ i j, Matrix.entryAbs (A * B - flMatMul A B δ η) i j ≤
      (gammaFactor n u • (Matrix.entryAbs A * Matrix.entryAbs B)) i j := fun i j ↦ by
    refine le_trans (entryAbs_mul_sub_flMatMul_le_mul A B δ η hu hδ hη i j) ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hmul_nn : 0 ≤ (Matrix.entryAbs A * Matrix.entryAbs B) i j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (Matrix.entryAbs_nonneg A i k) (Matrix.entryAbs_nonneg B k j)
    exact mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_gammaFactor hu hnu) hmul_nn
  calc
    ‖A * B - flMatMul A B δ η‖
        ≤ ‖gammaFactor n u • (Matrix.entryAbs A * Matrix.entryAbs B)‖ :=
          frobenius_norm_mono_of_entryAbs_le hentry
    _ = gammaFactor n u * ‖Matrix.entryAbs A * Matrix.entryAbs B‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ_nn]
    _ ≤ gammaFactor n u * (‖Matrix.entryAbs A‖ * ‖Matrix.entryAbs B‖) :=
        mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) hγ_nn
    _ = gammaFactor n u * ‖A‖ * ‖B‖ := by
        rw [frobenius_norm_entryAbs, frobenius_norm_entryAbs, mul_assoc]

end FrobeniusBounds

end MatrixSumAndFrobenius

end FloatingPoint

namespace Matrix

/-! ### Frobenius condition number and spectral–Frobenius comparison -/

section FrobeniusCondNumber

private lemma frobenius_norm_nonneg {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] (A : Matrix n n 𝕜) :
    0 ≤ @norm (Matrix n n 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_nonneg A

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The Frobenius condition number `‖A‖_F * ‖A⁻¹‖_F` of a square matrix over `𝕜`. -/
@[expose] noncomputable def frobeniusCondNumber (A : Matrix n n 𝕜) : ℝ :=
  @norm (Matrix n n 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A *
    @norm (Matrix n n 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A⁻¹

/-- Definitional expansion of `Matrix.frobeniusCondNumber`. -/
theorem frobeniusCondNumber_def (A : Matrix n n 𝕜) :
    A.frobeniusCondNumber =
      @norm (Matrix n n 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A *
        @norm (Matrix n n 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A⁻¹ := by rfl

private lemma opNorm_le_frobenius_norm (A : Matrix n n 𝕜) :
    (open scoped Matrix.Norms.L2Operator in ‖A‖) ≤
      @norm (Matrix n n 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
  open scoped Matrix.Norms.Frobenius in
  exact opNorm_toEuclideanLin_le_frobenius_norm A

private lemma frobenius_norm_le_sqrt_rank_mul_l2 (A : Matrix n n 𝕜) :
    @norm (Matrix n n 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A ≤
      Real.sqrt A.rank * (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
  open scoped Matrix.Norms.Frobenius in
  exact frobenius_norm_le_sqrt_rank_mul_opNorm_toEuclideanLin A

/-- The Frobenius condition number `A.frobeniusCondNumber` is always nonnegative. -/
theorem frobeniusCondNumber_nonneg (A : Matrix n n 𝕜) : 0 ≤ A.frobeniusCondNumber := by
  rw [frobeniusCondNumber_def]
  exact mul_nonneg (frobenius_norm_nonneg A) (frobenius_norm_nonneg A⁻¹)

/-- The Frobenius condition number of the zero matrix is `0`. -/
@[simp, grind =] theorem frobeniusCondNumber_zero :
    (0 : Matrix n n 𝕜).frobeniusCondNumber = 0 := by
  open scoped Matrix.Norms.Frobenius in
  simp [frobeniusCondNumber_def]

/-- Every singular matrix (`A.det = 0`) has `A.frobeniusCondNumber = 0`. -/
theorem frobeniusCondNumber_eq_zero_of_det_eq_zero {A : Matrix n n 𝕜} (hA : A.det = 0) :
    A.frobeniusCondNumber = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusCondNumber_def, nonsing_inv_apply_not_isUnit A (by simp [hA]), norm_zero, mul_zero]

/-- Inversion preserves `Matrix.frobeniusCondNumber` unconditionally. -/
@[simp, grind =] theorem frobeniusCondNumber_inv (A : Matrix n n 𝕜) :
    A⁻¹.frobeniusCondNumber = A.frobeniusCondNumber := by
  by_cases hA : IsUnit A
  · rw [frobeniusCondNumber_def, frobeniusCondNumber_def,
      Matrix.inv_eq_right_inv (nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)), mul_comm]
  · have hnotA : ¬ IsUnit A.det := mt A.isUnit_iff_isUnit_det.mpr hA
    have hdet0 : A.det = 0 := by by_contra hne; exact hnotA (Ne.isUnit hne)
    rw [nonsing_inv_apply_not_isUnit A hnotA, frobeniusCondNumber_zero,
      frobeniusCondNumber_eq_zero_of_det_eq_zero hdet0]

/-- The spectral condition number is bounded above by the Frobenius condition number:
`A.l2CondNumber ≤ A.frobeniusCondNumber`. -/
theorem l2CondNumber_le_frobeniusCondNumber (A : Matrix n n 𝕜) :
    A.l2CondNumber ≤ A.frobeniusCondNumber := by
  have h1 := opNorm_le_frobenius_norm A
  have h2 := opNorm_le_frobenius_norm A⁻¹
  rw [A.l2CondNumber_def, A.frobeniusCondNumber_def]
  open scoped Matrix.Norms.L2Operator in
  exact mul_le_mul h1 h2 (norm_nonneg A⁻¹) (frobenius_norm_nonneg A)

/-- For an `n × n` matrix, the Frobenius condition number is bounded above by
`n * A.l2CondNumber`. -/
theorem frobeniusCondNumber_le_natCast_mul_l2CondNumber {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    A.frobeniusCondNumber ≤ (n : ℝ) * A.l2CondNumber := by
  have h1 := frobenius_norm_le_sqrt_rank_mul_l2 A
  have h2 := frobenius_norm_le_sqrt_rank_mul_l2 A⁻¹
  have hr1 : Real.sqrt A.rank ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (by simpa using A.rank_le_card_height))
  have hr2 : Real.sqrt A⁻¹.rank ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (by simpa using A⁻¹.rank_le_card_height))
  rw [A.frobeniusCondNumber_def, A.l2CondNumber_def]
  open scoped Matrix.Norms.L2Operator in
  have hA_le :
      @norm (Matrix (Fin n) (Fin n) 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A ≤
        Real.sqrt n * ‖A‖ :=
    le_trans h1 (mul_le_mul_of_nonneg_right hr1 (norm_nonneg A))
  open scoped Matrix.Norms.L2Operator in
  have hAinv_le :
      @norm (Matrix (Fin n) (Fin n) 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A⁻¹ ≤
        Real.sqrt n * ‖A⁻¹‖ :=
    le_trans h2 (mul_le_mul_of_nonneg_right hr2 (norm_nonneg A⁻¹))
  open scoped Matrix.Norms.L2Operator in
  calc
    @norm (Matrix (Fin n) (Fin n) 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A *
        @norm (Matrix (Fin n) (Fin n) 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A⁻¹
        ≤ (Real.sqrt n * ‖A‖) * (Real.sqrt n * ‖A⁻¹‖) :=
          mul_le_mul hA_le hAinv_le (frobenius_norm_nonneg A⁻¹)
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A))
    _ = (Real.sqrt n * Real.sqrt n) * (‖A‖ * ‖A⁻¹‖) := by ring
    _ = (n : ℝ) * (‖A‖ * ‖A⁻¹‖) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]

end FrobeniusCondNumber

end Matrix
