/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.Matrix.PositiveLyapunov.Basic
public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.BlockCholesky

/-!
# Canonical Continuous-Time Algebraic Riccati Solution, Lyapunov Integral, and Cross-Term Reduction

This module packages the canonical stabilizing solution and optimal state-feedback gain of the
continuous-time algebraic Riccati equation (CARE) over `ℝ` under strict positive definiteness of
both state and control weights, proves its closed-loop Lyapunov integral representation, and
establishes the canonical Schur-complement reduction for cross-term (`S ≠ 0`) quadratic costs:

1. **Positive-definite state-cost observability and CARE existence/uniqueness**:
   - `Matrix.isObservable_sqrt_of_posDef`: for `Q.PosDef`, the pair `(A, CFC.sqrt Q)` is
     observable.
   - `Matrix.existsUnique_isStabilizingCARE_of_posDef` and
     `Matrix.existsUnique_posDef_isContinuousARE_of_posDef`: under `Q.PosDef`, `R.PosDef`, and
     `IsContinuousStabilizable A B`, there exists a unique stabilizing CARE solution, which
     coincides with the unique positive-definite CARE solution.
2. **Canonical CARE solution and optimal feedback API**:
   - `Matrix.careSolution` (`careSolution_def`, `careSolution_eq_of_isStabilizingCARE`,
     `careSolution_eq_zero_of_not_exists`, `isStabilizingCARE_careSolution`,
     `isContinuousARE_careSolution`, `isSymm_careSolution`, `posDef_careSolution`,
     `isHurwitzStable_careClosedLoop_careSolution`).
   - `Matrix.careOptimalFeedback` (`careOptimalFeedback_def`, `careOptimalFeedback_apply`,
     `careOptimalFeedback_eq`, `add_mul_careOptimalFeedback_eq_careClosedLoop`,
     `isHurwitzStable_add_mul_careOptimalFeedback`).
3. **Hurwitz Lyapunov integral representation**:
   - `Matrix.eq_lyapunovIntegral_of_isHurwitzStable`: every solution `X` of
     `Aᵀ * X + X * A + W = 0` with `A.IsHurwitzStable` equals the improper matrix-exponential
     integral `∫ t in Set.Ici 0, exp (t • Aᵀ) * W * exp (t • A)`.
   - `Matrix.careSolution_eq_lyapunovIntegral`: closed-loop Lyapunov integral representation of
     `careSolution A B R Q` with integrand weight `Q + Kᵀ * R * K`.
4. **Cross-term LQR Schur-complement reduction**:
   - `Matrix.lqrCrossTermDrift` (`A - B * R⁻¹ * Sᵀ`) and `Matrix.lqrSchurStateCost`
     (`Q - S * R⁻¹ * Sᵀ`) with `_def` and `_apply` APIs.
   - `Matrix.posDef_lqrSchurStateCost`, `Matrix.quadForm_fromBlocks_eq_canonical`,
     `Matrix.drift_lqrCrossTerm_eq`, and `Matrix.isContinuousStabilizable_lqrCrossTermDrift_iff`.
5. **Concrete `Fin 1` and `Fin 2` witnesses**:
   - Positive `Fin 1` cross-term and CARE witness (`Matrix.careSolution_fin_one_witness`),
     positive `Fin 2` witness (`Matrix.careSolution_fin_two_witness`), and non-stabilizable `Fin 2`
     sharpness witness (`Matrix.careSolution_nonStabilizable_fin_two_witness`).

All results are proved under standard Lean axioms.

## Main declarations

- `Matrix.isObservable_sqrt_of_posDef`, `Matrix.existsUnique_isStabilizingCARE_of_posDef`,
  `Matrix.existsUnique_posDef_isContinuousARE_of_posDef`.
- `Matrix.careSolution`, `Matrix.careSolution_def`, `Matrix.careSolution_eq_of_isStabilizingCARE`,
  `Matrix.careSolution_eq_zero_of_not_exists`, `Matrix.isStabilizingCARE_careSolution`,
  `Matrix.isContinuousARE_careSolution`, `Matrix.isSymm_careSolution`,
  `Matrix.posDef_careSolution`, `Matrix.isHurwitzStable_careClosedLoop_careSolution`.
- `Matrix.careOptimalFeedback`, `Matrix.careOptimalFeedback_def`,
  `Matrix.careOptimalFeedback_apply`, `Matrix.careOptimalFeedback_eq`,
  `Matrix.add_mul_careOptimalFeedback_eq_careClosedLoop`,
  `Matrix.isHurwitzStable_add_mul_careOptimalFeedback`.
- `Matrix.eq_lyapunovIntegral_of_isHurwitzStable`, `Matrix.careSolution_eq_lyapunovIntegral`.
- `Matrix.lqrCrossTermDrift`, `Matrix.lqrCrossTermDrift_def`, `Matrix.lqrCrossTermDrift_apply`,
  `Matrix.lqrSchurStateCost`, `Matrix.lqrSchurStateCost_def`, `Matrix.lqrSchurStateCost_apply`,
  `Matrix.posDef_lqrSchurStateCost`, `Matrix.quadForm_fromBlocks_eq_canonical`,
  `Matrix.drift_lqrCrossTerm_eq`, `Matrix.isContinuousStabilizable_lqrCrossTermDrift_iff`.
- `Matrix.careSolution_fin_one_witness`, `Matrix.careSolution_fin_two_witness`,
  `Matrix.careSolution_nonStabilizable_fin_two_witness`.
-/

public section

open MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Private Helpers -/

section PrivateHelpers

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← hM.eq, vecMul_transpose, dotProduct_comm, hM.eq]

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma closedLoop_lyapunov_eq_zero {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq m]
    {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hcare : IsContinuousARE A B R Q P) :
    let K := -(careGain B R P)
    let CL := careClosedLoop A B R P
    CLᵀ * P + P * CL + (Q + Kᵀ * R * K) = 0 := by
  intro K CL
  obtain ⟨hP_symm, hres⟩ := hcare
  have hR_unit : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_unit
  have hRinv_symm : R⁻¹.IsSymm := hR.isHermitian.isSymm.inv
  have hG_tr : (careGain B R P)ᵀ = P * B * R⁻¹ := by
    rw [careGain_def, transpose_mul, transpose_mul, transpose_transpose, hP_symm.eq,
      hRinv_symm.eq, Matrix.mul_assoc]
  have hK_quad : Kᵀ * R * K = P * B * R⁻¹ * Bᵀ * P := by
    dsimp only [K]
    rw [transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hG_tr,
      careGain_def]
    calc P * B * R⁻¹ * R * (R⁻¹ * Bᵀ * P)
        = P * B * R⁻¹ * (R * R⁻¹) * Bᵀ * P := by simp only [Matrix.mul_assoc]
      _ = P * B * R⁻¹ * Bᵀ * P := by rw [hRRinv, Matrix.mul_one]
  have hCL : CL = A - B * R⁻¹ * Bᵀ * P := by
    dsimp only [CL]
    rw [careClosedLoop_def, careGain_def]
    simp only [Matrix.mul_assoc]
  have hCL_tr : CLᵀ = Aᵀ - P * B * R⁻¹ * Bᵀ := by
    dsimp only [CL]
    rw [careClosedLoop_def, transpose_sub, transpose_mul, hG_tr, Matrix.mul_assoc]
  rw [hCL_tr, hCL, hK_quad]
  have hcare_eq : Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q = 0 := by
    simpa only [careResidual_def] using hres
  calc (Aᵀ - P * B * R⁻¹ * Bᵀ) * P + P * (A - B * R⁻¹ * Bᵀ * P) + (Q + P * B * R⁻¹ * Bᵀ * P)
      = Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    _ = 0 := hcare_eq

end PrivateHelpers

/-! ### 1. Positive-Definite Observability and CARE Existence/Uniqueness -/

section PosDefExistence

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- If `Q : Matrix n n ℝ` is positive definite, then `(A, CFC.sqrt Q)` is observable for every
drift matrix `A : Matrix n n ℝ`. -/
theorem isObservable_sqrt_of_posDef (A : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    IsObservable A (CFC.sqrt Q) := by
  have hS_symm : (CFC.sqrt Q)ᵀ = CFC.sqrt Q :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.isSymm.eq
  have hfac : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    calc (CFC.sqrt Q)ᵀ * CFC.sqrt Q = CFC.sqrt Q * (CFC.sqrt Q)ᵀ := by rw [hS_symm]
      _ = Q := hQ.posSemidef.sqrt_mul_transpose_sqrt
  rw [isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 : CFC.sqrt Q *ᵥ x = 0 := by
    simpa [pow_zero, Matrix.mul_one] using hx 0
  have hQx : Q *ᵥ x = 0 := by
    rw [← hfac, ← mulVec_mulVec, h0, mulVec_zero]
  exact hQ.mulVec_injective (by simpa [mulVec_zero] using hQx)

private lemma exists_factor_isObservable (A : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ C : Matrix n n ℝ, Cᵀ * C = Q ∧ IsObservable A C := by
  refine ⟨CFC.sqrt Q, ?_, isObservable_sqrt_of_posDef A hQ⟩
  have hS_symm : (CFC.sqrt Q)ᵀ = CFC.sqrt Q :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.isSymm.eq
  calc (CFC.sqrt Q)ᵀ * CFC.sqrt Q = CFC.sqrt Q * (CFC.sqrt Q)ᵀ := by rw [hS_symm]
    _ = Q := hQ.posSemidef.sqrt_mul_transpose_sqrt

variable [Fintype m] [DecidableEq m]

/-- **Existence and uniqueness of the stabilizing CARE solution under positive-definite weights**:
if `Q.PosDef`, `R.PosDef`, and `(A, B)` is continuously stabilizable, then there exists a unique
`P : Matrix n n ℝ` satisfying `IsStabilizingCARE A B R Q P`. -/
theorem existsUnique_isStabilizingCARE_of_posDef {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hstab : IsContinuousStabilizable A B) :
    ∃! P : Matrix n n ℝ, IsStabilizingCARE A B R Q P := by
  obtain ⟨C, hfac, hobs⟩ := exists_factor_isObservable A hQ
  obtain ⟨P, ⟨_, hP_stab⟩, _⟩ :=
    existsUnique_isStabilizingCARE_of_isContinuousStabilizable hR hstab
      (_root_.Matrix.IsObservable.isContinuousDetectable hobs)
  rw [hfac] at hP_stab
  exact ⟨P, hP_stab, fun P' hP' ↦ eq_of_isStabilizingCARE hR.isHermitian.isSymm hP' hP_stab⟩

/-- **Existence, uniqueness, and stabilization of the positive-definite CARE solution**: if
`Q.PosDef`, `R.PosDef`, and `(A, B)` is continuously stabilizable, then there exists a unique
`P : Matrix n n ℝ` with `P.PosDef ∧ IsContinuousARE A B R Q P`, and every positive-definite CARE
solution is stabilizing. -/
theorem existsUnique_posDef_isContinuousARE_of_posDef {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hstab : IsContinuousStabilizable A B) :
    (∃! P : Matrix n n ℝ, P.PosDef ∧ IsContinuousARE A B R Q P) ∧
      ∀ P : Matrix n n ℝ, P.PosDef → IsContinuousARE A B R Q P →
        IsStabilizingCARE A B R Q P := by
  obtain ⟨C, hfac, hobs⟩ := exists_factor_isObservable A hQ
  have h := existsUnique_posDef_isContinuousARE_of_isObservable hR hstab hobs
  rwa [hfac] at h

end PosDefExistence

/-! ### 2. Canonical CARE Solution and Optimal State-Feedback Gain -/

section CareSolutionAPI

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The canonical stabilizing solution of the continuous-time algebraic Riccati equation
`Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q = 0`, chosen when a stabilizing solution exists and
defaulting to `0` otherwise. -/
noncomputable def careSolution (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q : Matrix n n ℝ) : Matrix n n ℝ := by
  classical
  exact if h : ∃ P : Matrix n n ℝ, IsStabilizingCARE A B R Q P then Classical.choose h else 0

/-- Definitional formula for `Matrix.careSolution`. -/
theorem careSolution_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q : Matrix n n ℝ) :
    careSolution A B R Q =
      (by classical
          exact if h : ∃ P : Matrix n n ℝ, IsStabilizingCARE A B R Q P then
            Classical.choose h
          else 0) :=
  by rfl

/-- If `R.PosDef` and `P` is a stabilizing CARE solution, then `careSolution A B R Q = P`. -/
theorem careSolution_eq_of_isStabilizingCARE {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hR : R.PosDef) (hP : IsStabilizingCARE A B R Q P) :
    careSolution A B R Q = P := by
  classical
  rw [careSolution_def]
  split_ifs with h'
  · exact eq_of_isStabilizingCARE hR.isHermitian.isSymm (Classical.choose_spec h') hP
  · exact False.elim (h' ⟨P, hP⟩)

/-- When no stabilizing CARE solution exists, `careSolution A B R Q = 0`. -/
theorem careSolution_eq_zero_of_not_exists {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (h : ¬ ∃ P : Matrix n n ℝ, IsStabilizingCARE A B R Q P) :
    careSolution A B R Q = 0 := by
  classical
  rw [careSolution_def, dite_eq_right_iff]
  intro h'
  exact False.elim (h h')

/-- Under `Q.PosDef`, `R.PosDef`, and `IsContinuousStabilizable A B`, `careSolution A B R Q` is
a stabilizing CARE solution. -/
theorem isStabilizingCARE_careSolution {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hstab : IsContinuousStabilizable A B) :
    IsStabilizingCARE A B R Q (careSolution A B R Q) := by
  obtain ⟨P, hP, _⟩ := existsUnique_isStabilizingCARE_of_posDef hQ hR hstab
  rwa [careSolution_eq_of_isStabilizingCARE hR hP]

/-- Under `Q.PosDef`, `R.PosDef`, and `IsContinuousStabilizable A B`, `careSolution A B R Q`
solves the continuous-time algebraic Riccati equation. -/
theorem isContinuousARE_careSolution {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hstab : IsContinuousStabilizable A B) :
    IsContinuousARE A B R Q (careSolution A B R Q) :=
  (isStabilizingCARE_careSolution hQ hR hstab).1

/-- Under `Q.PosDef`, `R.PosDef`, and `IsContinuousStabilizable A B`, `careSolution A B R Q` is
symmetric. -/
theorem isSymm_careSolution {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hstab : IsContinuousStabilizable A B) :
    (careSolution A B R Q).IsSymm :=
  (isContinuousARE_careSolution hQ hR hstab).1

/-- Under `Q.PosDef`, `R.PosDef`, and `IsContinuousStabilizable A B`, `careSolution A B R Q` is
strictly positive definite. -/
theorem posDef_careSolution {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hstab : IsContinuousStabilizable A B) :
    (careSolution A B R Q).PosDef := by
  obtain ⟨⟨P, ⟨hP_pos, hP_care⟩, _⟩, hall_stab⟩ :=
    existsUnique_posDef_isContinuousARE_of_posDef hQ hR hstab
  have hP_stab : IsStabilizingCARE A B R Q P := hall_stab P hP_pos hP_care
  rwa [careSolution_eq_of_isStabilizingCARE hR hP_stab]

/-- Under `Q.PosDef`, `R.PosDef`, and `IsContinuousStabilizable A B`, the closed-loop drift
matrix `careClosedLoop A B R (careSolution A B R Q)` is Hurwitz stable. -/
theorem isHurwitzStable_careClosedLoop_careSolution {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hstab : IsContinuousStabilizable A B) :
    (careClosedLoop A B R (careSolution A B R Q)).IsHurwitzStable :=
  (isStabilizingCARE_careSolution hQ hR hstab).2

/-- The optimal LQR state-feedback matrix `-(careGain B R (careSolution A B R Q))`, giving the
optimal control law `u = careOptimalFeedback A B R Q *ᵥ x`. -/
noncomputable def careOptimalFeedback (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q : Matrix n n ℝ) : Matrix m n ℝ :=
  -(careGain B R (careSolution A B R Q))

/-- Definitional formula for `Matrix.careOptimalFeedback`. -/
theorem careOptimalFeedback_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q : Matrix n n ℝ) :
    careOptimalFeedback A B R Q = -(careGain B R (careSolution A B R Q)) := by rfl

/-- Entrywise evaluation of `Matrix.careOptimalFeedback`. -/
@[simp, grind =]
lemma careOptimalFeedback_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q : Matrix n n ℝ) (i : m) (j : n) :
    careOptimalFeedback A B R Q i j = -(careGain B R (careSolution A B R Q) i j) := by rfl

/-- Explicit matrix formula `careOptimalFeedback A B R Q = -(R⁻¹ * Bᵀ * careSolution A B R Q)`. -/
theorem careOptimalFeedback_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q : Matrix n n ℝ) :
    careOptimalFeedback A B R Q = -(R⁻¹ * Bᵀ * careSolution A B R Q) := by
  rw [careOptimalFeedback_def, careGain_def]

/-- Closed-loop identity `A + B * careOptimalFeedback A B R Q =
careClosedLoop A B R (careSolution A B R Q)`. -/
theorem add_mul_careOptimalFeedback_eq_careClosedLoop (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q : Matrix n n ℝ) :
    A + B * careOptimalFeedback A B R Q = careClosedLoop A B R (careSolution A B R Q) := by
  rw [careOptimalFeedback_def, careClosedLoop_def, Matrix.mul_neg, sub_eq_add_neg]

/-- Under `Q.PosDef`, `R.PosDef`, and `IsContinuousStabilizable A B`, the closed-loop drift
`A + B * careOptimalFeedback A B R Q` is Hurwitz stable. -/
theorem isHurwitzStable_add_mul_careOptimalFeedback {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hstab : IsContinuousStabilizable A B) :
    (A + B * careOptimalFeedback A B R Q).IsHurwitzStable := by
  rw [add_mul_careOptimalFeedback_eq_careClosedLoop]
  exact isHurwitzStable_careClosedLoop_careSolution hQ hR hstab

end CareSolutionAPI

/-! ### 3. Hurwitz Lyapunov Integral Representation -/

section LyapunovIntegral

/-- **Hurwitz Lyapunov integral representation**: if `A` is Hurwitz stable and
`Aᵀ * X + X * A + W = 0`, then `X = ∫ t in Set.Ici 0, exp (t • Aᵀ) * W * exp (t • A)`. -/
theorem eq_lyapunovIntegral_of_isHurwitzStable {n : Type*} [Fintype n] [DecidableEq n]
    {A W X : Matrix n n ℝ} (hA : A.IsHurwitzStable) (hX : Aᵀ * X + X * A + W = 0) :
    X = ∫ t in Set.Ici (0 : ℝ),
      NormedSpace.exp (t • Aᵀ) * W * NormedSpace.exp (t • A) := by
  have hAt : Aᵀ.IsHurwitzStable := hA.transpose
  have hLX : lyapunovLeftRightCLM Aᵀ X = -W := by
    rw [lyapunovLeftRightCLM_apply, transpose_transpose]
    exact eq_neg_of_add_eq_zero_left hX
  have hunit := isUnit_lyapunovLeftRightCLM_of_isHurwitzStable hAt
  have hinv_cancel := congrArg (fun g : Matrix n n ℝ →L[ℝ] Matrix n n ℝ ↦ g X)
    (Ring.inverse_mul_cancel (lyapunovLeftRightCLM Aᵀ) hunit)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    one_apply_eq_self, hLX, map_neg] at hinv_cancel
  rw [← hinv_cancel, ringInverse_lyapunovLeftRightCLM_eq_neg_integral hAt W, neg_neg]
  simp only [transpose_transpose]

/-- **Closed-loop Lyapunov integral representation of `careSolution`**: under `Q.PosDef`,
`R.PosDef`, and `IsContinuousStabilizable A B`, letting `P := careSolution A B R Q`,
`K := careOptimalFeedback A B R Q`, and `CL := careClosedLoop A B R P`,
`P = ∫ t in Set.Ici 0, exp (t • CLᵀ) * (Q + Kᵀ * R * K) * exp (t • CL)`. -/
theorem careSolution_eq_lyapunovIntegral {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hstab : IsContinuousStabilizable A B) :
    let P := careSolution A B R Q
    let K := careOptimalFeedback A B R Q
    let CL := careClosedLoop A B R P
    P = ∫ t in Set.Ici (0 : ℝ),
      NormedSpace.exp (t • CLᵀ) * (Q + Kᵀ * R * K) * NormedSpace.exp (t • CL) := by
  intro P K CL
  have hcare : IsContinuousARE A B R Q P := isContinuousARE_careSolution hQ hR hstab
  have hCL : CL.IsHurwitzStable := isHurwitzStable_careClosedLoop_careSolution hQ hR hstab
  have hlyap : CLᵀ * P + P * CL + (Q + Kᵀ * R * K) = 0 := by
    simpa only [K, CL, careOptimalFeedback_def] using closedLoop_lyapunov_eq_zero hR hcare
  exact eq_lyapunovIntegral_of_isHurwitzStable hCL hlyap

end LyapunovIntegral

/-! ### 4. Cross-Term LQR Canonical Schur-Complement Reduction -/

section CrossTermReduction

variable {n m : Type*} [Fintype m] [DecidableEq m]

/-- The shifted LQR drift matrix `A - B * R⁻¹ * Sᵀ` obtained by eliminating the cross-term `S`
via the shifted control `v = u + R⁻¹ * Sᵀ * x`. -/
noncomputable def lqrCrossTermDrift (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (S : Matrix n m ℝ) : Matrix n n ℝ :=
  A - B * R⁻¹ * Sᵀ

/-- Definitional formula for `Matrix.lqrCrossTermDrift`. -/
theorem lqrCrossTermDrift_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (S : Matrix n m ℝ) :
    lqrCrossTermDrift A B R S = A - B * R⁻¹ * Sᵀ := by rfl

/-- Entrywise evaluation of `Matrix.lqrCrossTermDrift`. -/
@[simp, grind =]
lemma lqrCrossTermDrift_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (S : Matrix n m ℝ) (i j : n) :
    lqrCrossTermDrift A B R S i j = (A - B * R⁻¹ * Sᵀ) i j := by rfl

/-- The Schur-complement state cost matrix `Q - S * R⁻¹ * Sᵀ` obtained by eliminating the
cross-term `S` from the joint state-control cost block `fromBlocks Q S Sᵀ R`. -/
noncomputable def lqrSchurStateCost (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (S : Matrix n m ℝ) : Matrix n n ℝ :=
  Q - S * R⁻¹ * Sᵀ

/-- Definitional formula for `Matrix.lqrSchurStateCost`. -/
theorem lqrSchurStateCost_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (S : Matrix n m ℝ) :
    lqrSchurStateCost Q R S = Q - S * R⁻¹ * Sᵀ := by rfl

/-- Entrywise evaluation of `Matrix.lqrSchurStateCost`. -/
@[simp, grind =]
lemma lqrSchurStateCost_apply (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (S : Matrix n m ℝ) (i j : n) :
    lqrSchurStateCost Q R S i j = (Q - S * R⁻¹ * Sᵀ) i j := by rfl

/-- Positive definiteness of the joint state-control cost matrix `fromBlocks Q S Sᵀ R` implies
`Q.PosDef`, `R.PosDef`, and `(lqrSchurStateCost Q R S).PosDef`. -/
theorem posDef_lqrSchurStateCost [Finite n] {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {S : Matrix n m ℝ} (hblock : (Matrix.fromBlocks Q S Sᵀ R).PosDef) :
    Q.PosDef ∧ R.PosDef ∧ (lqrSchurStateCost Q R S).PosDef := by
  have hsub : (Matrix.fromBlocks Q S Sᵀ R).submatrix Sum.inl Sum.inl = Q := by
    ext i j; rfl
  have hQ : Q.PosDef := hsub ▸ hblock.submatrix Sum.inl_injective
  have hschur : R.PosDef ∧ (Q - S * R⁻¹ * Sᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posDef_fromBlocks_iff₂₂ (A := Q) (B := S) (D := R)).mp
        (by simpa only [conjTranspose_eq_transpose_of_trivial] using hblock)
  exact ⟨hQ, hschur.1, by rw [lqrSchurStateCost_def]; exact hschur.2⟩

/-- **Canonical completion-of-squares identity for cross-term LQR stage cost**: under `R.PosDef`,
the joint quadratic form of `fromBlocks Q S Sᵀ R` decouples into the Schur state cost
`lqrSchurStateCost Q R S` and the control cost in the shifted input `u + R⁻¹ *ᵥ (Sᵀ *ᵥ x)`. -/
theorem quadForm_fromBlocks_eq_canonical [Fintype n] {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (S : Matrix n m ℝ) (hR : R.PosDef) (x : n → ℝ) (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (Matrix.fromBlocks Q S Sᵀ R *ᵥ Sum.elim x u) =
      x ⬝ᵥ (lqrSchurStateCost Q R S *ᵥ x) +
        (u + R⁻¹ *ᵥ (Sᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (u + R⁻¹ *ᵥ (Sᵀ *ᵥ x))) := by
  set v : m → ℝ := R⁻¹ *ᵥ (Sᵀ *ᵥ x)
  have hR_unit : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_unit
  have hRv : R *ᵥ v = Sᵀ *ᵥ x := by
    dsimp only [v]
    rw [mulVec_mulVec, hRRinv, one_mulVec]
  have hvRu : v ⬝ᵥ (R *ᵥ u) = x ⬝ᵥ (S *ᵥ u) := by
    rw [dotProduct_mulVec_symm hR.isHermitian.isSymm v u, hRv, dotProduct_comm,
      transpose_mulVec_dotProduct]
  have hvRv : v ⬝ᵥ (R *ᵥ v) = x ⬝ᵥ ((S * R⁻¹ * Sᵀ) *ᵥ x) := by
    rw [hRv, dotProduct_comm, transpose_mulVec_dotProduct]
    simp only [v, mulVec_mulVec, Matrix.mul_assoc]
  have huRv : u ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ (Sᵀ *ᵥ x) := by rw [hRv]
  have hblock_dot :
      Sum.elim x u ⬝ᵥ (Matrix.fromBlocks Q S Sᵀ R *ᵥ Sum.elim x u) =
        x ⬝ᵥ (Q *ᵥ x + S *ᵥ u) + u ⬝ᵥ (Sᵀ *ᵥ x + R *ᵥ u) := by
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [hblock_dot, lqrSchurStateCost_def, sub_mulVec, dotProduct_sub, mulVec_add, add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_add, huRv, hvRu, hvRv]
  ring

/-- **Shifted-control drift identity**: under the shifted control `v = u + R⁻¹ *ᵥ (Sᵀ *ᵥ x)`,
`A *ᵥ x + B *ᵥ u = lqrCrossTermDrift A B R S *ᵥ x + B *ᵥ v`. -/
theorem drift_lqrCrossTerm_eq [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (S : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) :
    A *ᵥ x + B *ᵥ u =
      lqrCrossTermDrift A B R S *ᵥ x + B *ᵥ (u + R⁻¹ *ᵥ (Sᵀ *ᵥ x)) := by
  rw [lqrCrossTermDrift_def, sub_mulVec, mulVec_add]
  have hassoc : (B * R⁻¹ * Sᵀ) *ᵥ x = B *ᵥ (R⁻¹ *ᵥ (Sᵀ *ᵥ x)) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [hassoc]
  abel

/-- **Stabilizability invariance under cross-term drift shift**:
`(lqrCrossTermDrift A B R S, B)` is continuously stabilizable if and only if `(A, B)` is. -/
theorem isContinuousStabilizable_lqrCrossTermDrift_iff [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (S : Matrix n m ℝ) :
    IsContinuousStabilizable (lqrCrossTermDrift A B R S) B ↔ IsContinuousStabilizable A B := by
  rw [isContinuousStabilizable_iff, isContinuousStabilizable_iff]
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨K - R⁻¹ * Sᵀ, ?_⟩, fun ⟨K, hK⟩ ↦ ⟨K + R⁻¹ * Sᵀ, ?_⟩⟩
  · have heq : A + B * (K - R⁻¹ * Sᵀ) = lqrCrossTermDrift A B R S + B * K := by
      rw [lqrCrossTermDrift_def, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rwa [heq]
  · have heq : lqrCrossTermDrift A B R S + B * (K + R⁻¹ * Sᵀ) = A + B * K := by
      rw [lqrCrossTermDrift_def, Matrix.mul_add, Matrix.mul_assoc]
      abel
    rwa [heq]

end CrossTermReduction

/-! ### 5. Concrete `Fin 1` and `Fin 2` Witnesses -/

section ConcreteWitnesses

/-- **Positive `Fin 1` CARE and cross-term witness**: for the scalar system `(A, B, R, Q, S) =
(1, 1, 1, 2, 1)`, the joint cost block `fromBlocks (2 • 1) 1 1ᵀ 1` is positive definite, its
Schur reduction gives `(lqrCrossTermDrift, lqrSchurStateCost) = (0, 1)`, and the reduced CARE
has canonical solution `careSolution 0 1 1 1 = 1` and optimal feedback `-1`. -/
theorem careSolution_fin_one_witness :
    let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • I1
    (Matrix.fromBlocks Q I1 I1ᵀ I1).PosDef ∧
      lqrCrossTermDrift I1 I1 I1 I1 = 0 ∧
      lqrSchurStateCost Q I1 I1 = I1 ∧
      careSolution (0 : Matrix (Fin 1) (Fin 1) ℝ) I1 I1 I1 = I1 ∧
      careOptimalFeedback (0 : Matrix (Fin 1) (Fin 1) ℝ) I1 I1 I1 = -I1 ∧
      (careClosedLoop (0 : Matrix (Fin 1) (Fin 1) ℝ) I1 I1 I1).IsHurwitzStable := by
  intro I1 Q
  have hdrift : lqrCrossTermDrift I1 I1 I1 I1 = 0 := by
    rw [lqrCrossTermDrift_def]
    simp [I1]
  have hschur : lqrSchurStateCost Q I1 I1 = I1 := by
    rw [lqrSchurStateCost_def]
    ext i j
    fin_cases i; fin_cases j
    simp [I1, Q]
    norm_num
  have hblock : (Matrix.fromBlocks Q I1 I1ᵀ I1).PosDef := by
    have h := (posDef_fromBlocks_iff₂₂ (A := Q) (B := I1) (D := I1)).mpr
      ⟨PosDef.one, by
        simpa only [conjTranspose_eq_transpose_of_trivial, ← lqrSchurStateCost_def, hschur]
          using (PosDef.one (n := Fin 1) (R := ℝ))⟩
    simpa only [conjTranspose_eq_transpose_of_trivial] using h
  have hcl : careClosedLoop (0 : Matrix (Fin 1) (Fin 1) ℝ) I1 I1 I1 = -I1 := by
    rw [careClosedLoop_def, careGain_def]
    simp [I1]
  have hcl_hurw : (careClosedLoop (0 : Matrix (Fin 1) (Fin 1) ℝ) I1 I1 I1).IsHurwitzStable := by
    rw [hcl]
    exact isHurwitzStable_neg_one
  have hstab1 : IsStabilizingCARE (0 : Matrix (Fin 1) (Fin 1) ℝ) I1 I1 I1 I1 := by
    refine ⟨⟨isSymm_one, ?_⟩, hcl_hurw⟩
    rw [careResidual_def]
    simp [I1]
  have hsol : careSolution (0 : Matrix (Fin 1) (Fin 1) ℝ) I1 I1 I1 = I1 :=
    careSolution_eq_of_isStabilizingCARE PosDef.one hstab1
  have hfb : careOptimalFeedback (0 : Matrix (Fin 1) (Fin 1) ℝ) I1 I1 I1 = -I1 := by
    rw [careOptimalFeedback_eq, hsol]
    simp [I1]
  exact ⟨hblock, hdrift, hschur, hsol, hfb, hcl_hurw⟩

/-- **Positive `Fin 2` canonical CARE witness**: for `(A, B, R, Q) = (I₂, I₂, I₂, I₂)`, the
canonical solution equals `(1 + √2) • I₂`, is positive definite, gives optimal feedback
`-(1 + √2) • I₂`, and stabilizes the closed-loop drift `A + B * K`. -/
theorem careSolution_fin_two_witness :
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Pstar : Matrix (Fin 2) (Fin 2) ℝ := (1 + Real.sqrt 2 : ℝ) • I2
    careSolution I2 I2 I2 I2 = Pstar ∧
      (careSolution I2 I2 I2 I2).PosDef ∧
      careOptimalFeedback I2 I2 I2 I2 = -Pstar ∧
      (I2 + I2 * careOptimalFeedback I2 I2 I2 I2).IsHurwitzStable := by
  intro I2 Pstar
  have hstab : IsStabilizingCARE I2 I2 I2 I2 Pstar := isStabilizingCARE_sqrtTwo_smul_one_fin_two
  have hsol : careSolution I2 I2 I2 I2 = Pstar :=
    careSolution_eq_of_isStabilizingCARE PosDef.one hstab
  have hpos : (careSolution I2 I2 I2 I2).PosDef := by
    rw [hsol]
    exact PosDef.one.smul (by positivity)
  have hfb : careOptimalFeedback I2 I2 I2 I2 = -Pstar := by
    rw [careOptimalFeedback_eq, hsol]
    simp [I2]
  have hhurw : (I2 + I2 * careOptimalFeedback I2 I2 I2 I2).IsHurwitzStable := by
    rw [add_mul_careOptimalFeedback_eq_careClosedLoop, hsol]
    exact hstab.2
  exact ⟨hsol, hpos, hfb, hhurw⟩

/-- **Negative `Fin 2` non-stabilizable sharpness witness**: for `A = I₂`, `B = [1; 0]`, `R = I₁`,
and `Q = I₂`, the pair `(A, B)` is not continuously stabilizable, no stabilizing CARE solution
exists, and the default value `careSolution A B R Q = 0` is neither stabilizing nor positive
definite. -/
theorem careSolution_nonStabilizable_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    ¬ IsContinuousStabilizable A B ∧
      ¬ (∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsStabilizingCARE A B R Q P) ∧
      careSolution A B R Q = 0 ∧
      ¬ IsStabilizingCARE A B R Q (careSolution A B R Q) ∧
      ¬ (careSolution A B R Q).PosDef := by
  intro A B R Q
  have hnstab : ¬ IsContinuousStabilizable A B := by
    rw [isContinuousStabilizable_iff]
    rintro ⟨K, hK⟩
    have hKt : (A + B * K)ᵀ.IsHurwitzStable := hK.transpose
    let e₁ : Fin 2 → ℂ := Pi.single 1 1
    have he₁_ne : e₁ ≠ 0 :=
      fun h0 ↦ (one_ne_zero (α := ℂ)) (by simpa [e₁] using congrFun h0 (1 : Fin 2))
    have hKt_eig : (((A + B * K)ᵀ).map (algebraMap ℝ ℂ)) *ᵥ e₁ = (1 : ℂ) • e₁ := by
      ext i
      fin_cases i <;>
        simp [A, B, e₁, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    have hre := (isHurwitzStable_iff_forall_eigenvector _).mp hKt 1 e₁ he₁_ne hKt_eig
    norm_num at hre
  have hno_ex : ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsStabilizingCARE A B R Q P := by
    rintro ⟨P, hP⟩
    refine hnstab ⟨-careGain B R P, ?_⟩
    simpa only [careClosedLoop_def, Matrix.mul_neg, sub_eq_add_neg] using hP.2
  have hsol0 : careSolution A B R Q = 0 := careSolution_eq_zero_of_not_exists hno_ex
  have hnot_stab : ¬ IsStabilizingCARE A B R Q (careSolution A B R Q) :=
    fun h ↦ hno_ex ⟨careSolution A B R Q, h⟩
  have hnot_pos : ¬ (careSolution A B R Q).PosDef := by
    rw [hsol0]
    intro h0
    have hlt := h0.dotProduct_mulVec_pos (x := Pi.single (0 : Fin 2) (1 : ℝ)) (by
      intro hx
      exact (one_ne_zero (α := ℝ)) (by simpa using congrFun hx (0 : Fin 2)))
    simp at hlt
  exact ⟨hnstab, hno_ex, hsol0, hnot_stab, hnot_pos⟩

end ConcreteWitnesses

end Matrix
