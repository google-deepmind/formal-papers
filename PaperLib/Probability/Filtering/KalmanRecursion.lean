module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.HasLawExists

/-!
# Linear-Gaussian State-Space Realizations and Two-Stage Kalman Covariance Recursion

Single-step and sequential two-stage Kalman filter recursions, algebraic equivalence of
conventional, Joseph-stabilized, Riccati, and Sherman–Morrison–Woodbury precision forms of the
posterior covariance and Kalman gain, and discrete-time linear state-space trajectories with
second-order white-noise and Gaussian realizations on canonical `Matrix` and vector sequences.

## Main declarations

- `ProbabilityTheory.kalmanInnovCov`, `ProbabilityTheory.kalmanFilterGain`,
  `ProbabilityTheory.kalmanMeasUpdateCov`, `ProbabilityTheory.kalmanTimeUpdateCov`,
  `ProbabilityTheory.kalmanCovarianceStep`: single-step innovation covariance, Kalman gain,
  measurement-updated covariance, time-updated covariance, and forward Riccati operator.
- `ProbabilityTheory.joseph_completion_of_squares_of_isUnit`,
  `ProbabilityTheory.joseph_completion_of_squares`,
  `ProbabilityTheory.kalmanMeasUpdateCov_eq_joseph`,
  `ProbabilityTheory.kalmanMeasUpdateCov_eq_inv_precision`,
  `ProbabilityTheory.inv_kalmanMeasUpdateCov_eq_precision`,
  `ProbabilityTheory.kalmanFilterGain_eq_mul_inv`: completion of squares, Joseph identity,
  Sherman–Morrison–Woodbury precision identities, and posterior gain formula.
- `ProbabilityTheory.vecMean`, `ProbabilityTheory.vecCov`, `ProbabilityTheory.IsVecUncorrelated`,
  `ProbabilityTheory.IsWellPosedStateSpaceCov`, `ProbabilityTheory.stateTrajectory`,
  `ProbabilityTheory.measurementSeq`, `ProbabilityTheory.ShockSpace`,
  `ProbabilityTheory.shockFamily`, `ProbabilityTheory.IsSecondOrderRealization`,
  `ProbabilityTheory.IsGaussianRealization`,
  `ProbabilityTheory.IsGaussianRealization.isSecondOrderRealization`: vector moments, state-space
  trajectories, shock family, and Gaussian-to-second-order realization bridge.
- `ProbabilityTheory.filteredCov`, `ProbabilityTheory.predictedCov`,
  `ProbabilityTheory.seqInnovCov`, `ProbabilityTheory.seqKalmanGain`,
  `ProbabilityTheory.filteredState`, `ProbabilityTheory.predictedState`,
  `ProbabilityTheory.seqInnovation`: sequential two-stage Kalman recursions and their positivity,
  Riccati, and Woodbury propagation theorems.

## References

* Jared Culbertson, Kirk Sturtz, *Bayesian machine learning via category theory*,
  arXiv:1312.1445 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

section SingleStepOperators
open Matrix
namespace ProbabilityTheory

section RawStepOperators
variable {nx nw nz : Type*} [Fintype nx]
/-- Innovation covariance matrix $R_e(H, R, P) = H P H^\top + R \in \mathbb{R}^{n_z \times n_z}$. -/
def kalmanInnovCov (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) :
    Matrix nz nz ℝ := H * P * Hᵀ + R

/-- Definitional unfolding of `kalmanInnovCov H R P`. -/
lemma kalmanInnovCov_def (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) :
    kalmanInnovCov H R P = H * P * Hᵀ + R := rfl

/-- Entry `(i, j)` of `kalmanInnovCov H R P`. -/
@[simp, grind =] lemma kalmanInnovCov_apply (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) (i j : nz) : kalmanInnovCov H R P i j = (H * P * Hᵀ + R) i j := rfl

/-- If $P \succeq 0$ and $R \succ 0$, then `kalmanInnovCov H R P` is symmetric positive definite. -/
theorem posDef_kalmanInnovCov [Finite nz] (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.PosSemidef) (hR : R.PosDef) : (kalmanInnovCov H R P).PosDef :=
  hR.posSemidef_add (hP.mul_mul_conjTranspose_same H)

/-- Time-update covariance $\mathcal{T}(F, G, \Theta, P) = F P F^\top + G \Theta G^\top$. -/
def kalmanTimeUpdateCov [Fintype nw] (F : Matrix nx nx ℝ) (G : Matrix nx nw ℝ)
    (Θ : Matrix nw nw ℝ) (Pfilt : Matrix nx nx ℝ) : Matrix nx nx ℝ := F * Pfilt * Fᵀ + G * Θ * Gᵀ

/-- Definitional unfolding of `kalmanTimeUpdateCov F G Θ Pfilt`. -/
lemma kalmanTimeUpdateCov_def [Fintype nw] (F : Matrix nx nx ℝ) (G : Matrix nx nw ℝ)
    (Θ : Matrix nw nw ℝ) (Pfilt : Matrix nx nx ℝ) :
    kalmanTimeUpdateCov F G Θ Pfilt = F * Pfilt * Fᵀ + G * Θ * Gᵀ := rfl

/-- Entry `(i, j)` of `kalmanTimeUpdateCov F G Θ Pfilt`. -/
@[simp, grind =] lemma kalmanTimeUpdateCov_apply [Fintype nw] (F : Matrix nx nx ℝ)
    (G : Matrix nx nw ℝ) (Θ : Matrix nw nw ℝ) (Pfilt : Matrix nx nx ℝ) (i j : nx) :
    kalmanTimeUpdateCov F G Θ Pfilt i j = (F * Pfilt * Fᵀ + G * Θ * Gᵀ) i j := rfl

/-- Positive semidefiniteness of `kalmanTimeUpdateCov` for $P_{\mathrm{filt}}, \Theta \succeq 0$. -/
theorem posSemidef_kalmanTimeUpdateCov [Fintype nw] (F : Matrix nx nx ℝ) (G : Matrix nx nw ℝ)
    {Θ : Matrix nw nw ℝ} {Pfilt : Matrix nx nx ℝ} (hP : Pfilt.PosSemidef) (hΘ : Θ.PosSemidef) :
    (kalmanTimeUpdateCov F G Θ Pfilt).PosSemidef :=
  (hP.mul_mul_conjTranspose_same F).add (hΘ.mul_mul_conjTranspose_same G)
end RawStepOperators

variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
/-- Optimal Kalman filter gain $K^*(H, R, P) = P H^\top (H P H^\top + R)^{-1}$. -/
noncomputable def kalmanFilterGain (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) : Matrix nx nz ℝ := P * Hᵀ * (H * P * Hᵀ + R)⁻¹

/-- Definitional unfolding of `kalmanFilterGain H R P`. -/
lemma kalmanFilterGain_def (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) :
    kalmanFilterGain H R P = P * Hᵀ * (H * P * Hᵀ + R)⁻¹ := rfl

/-- Entry `(i, j)` of `kalmanFilterGain H R P`. -/
@[simp, grind =] lemma kalmanFilterGain_apply (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) (i : nx) (j : nz) :
    kalmanFilterGain H R P i j = (P * Hᵀ * (H * P * Hᵀ + R)⁻¹) i j := rfl

/-- Factorized gain formula $K^*(H, R, P) = P H^\top R_e(H, R, P)^{-1}$. -/
lemma kalmanFilterGain_eq_mul_inv_kalmanInnovCov (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) : kalmanFilterGain H R P = P * Hᵀ * (kalmanInnovCov H R P)⁻¹ := rfl

/-- Forward Kalman–Riccati step $F P F^\top + Q - F P H^\top (H P H^\top + R)^{-1} H P F^\top$. -/
noncomputable def kalmanCovarianceStep (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  F * P * Fᵀ + Q - F * P * Hᵀ * (H * P * Hᵀ + R)⁻¹ * H * P * Fᵀ

/-- Definitional unfolding of `kalmanCovarianceStep F H Q R P`. -/
lemma kalmanCovarianceStep_def (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) : kalmanCovarianceStep F H Q R P =
      F * P * Fᵀ + Q - F * P * Hᵀ * (H * P * Hᵀ + R)⁻¹ * H * P * Fᵀ := rfl

/-- Entry `(i, j)` of `kalmanCovarianceStep F H Q R P`. -/
@[simp, grind =] lemma kalmanCovarianceStep_apply (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) (i j : nx) :
    kalmanCovarianceStep F H Q R P i j =
      (F * P * Fᵀ + Q - F * P * Hᵀ * (H * P * Hᵀ + R)⁻¹ * H * P * Fᵀ) i j := rfl

/-- If $P \succeq 0$ and $R \succ 0$, then $\det(H P H^\top + R) > 0$. -/
theorem det_kalmanInnovCov_pos (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) : 0 < (kalmanInnovCov H R P).det :=
  (posDef_kalmanInnovCov H hP hR).det_pos

/-- If $P \succeq 0$ and $R \succ 0$, then `kalmanInnovCov H R P` is invertible as a matrix unit. -/
theorem isUnit_kalmanInnovCov (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) : IsUnit (kalmanInnovCov H R P) :=
  (posDef_kalmanInnovCov H hP hR).isUnit

/-- Whenever `kalmanInnovCov H R P` is invertible, $K^*(H, R, P)\,R_e(H, R, P) = P H^\top$. -/
theorem kalmanFilterGain_mul_kalmanInnovCov (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hS : IsUnit (kalmanInnovCov H R P)) :
    kalmanFilterGain H R P * kalmanInnovCov H R P = P * Hᵀ := by
  have hinv := Matrix.nonsing_inv_mul _ ((kalmanInnovCov H R P).isUnit_iff_isUnit_det.mp hS)
  rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- Whenever $P, R$ are symmetric and `kalmanInnovCov H R P` is invertible, $R_e K^\top = H P$. -/
theorem kalmanInnovCov_mul_transpose_kalmanFilterGain (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.IsSymm) (hR : R.IsSymm) (hS : IsUnit (kalmanInnovCov H R P)) :
    kalmanInnovCov H R P * (kalmanFilterGain H R P)ᵀ = H * P := by
  have hS_symm : (kalmanInnovCov H R P).IsSymm := by
    rw [kalmanInnovCov_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, hR.eq, Matrix.mul_assoc]
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm.eq, hP.eq] using
    congr_arg Matrix.transpose (kalmanFilterGain_mul_kalmanInnovCov H hS)

section MeasUpdateAndWoodbury
variable [DecidableEq nx]
/-- Conventional measurement-update posterior covariance $\mathcal{U}(H, R, P) = (I - K^* H) P$. -/
noncomputable def kalmanMeasUpdateCov (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) : Matrix nx nx ℝ := (1 - kalmanFilterGain H R P * H) * P

/-- Definitional unfolding of `kalmanMeasUpdateCov H R P`. -/
lemma kalmanMeasUpdateCov_def (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) :
    kalmanMeasUpdateCov H R P = (1 - kalmanFilterGain H R P * H) * P := rfl

/-- Entry `(i, j)` of `kalmanMeasUpdateCov H R P`. -/
@[simp, grind =] lemma kalmanMeasUpdateCov_apply (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) (i j : nx) : kalmanMeasUpdateCov H R P i j =
      (((1 : Matrix nx nx ℝ) - kalmanFilterGain H R P * H) * P) i j := rfl

/-- Expanded subtraction form $(I - K H) P = P - K H P$ of `kalmanMeasUpdateCov`. -/
theorem kalmanMeasUpdateCov_eq_sub (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) :
    kalmanMeasUpdateCov H R P = P - kalmanFilterGain H R P * H * P := by
  rw [kalmanMeasUpdateCov_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- Decomposition of `kalmanCovarianceStep` as `kalmanMeasUpdateCov` conjugated by $F$ plus $Q$. -/
theorem kalmanCovarianceStep_eq_mul_measUpdateCov (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) :
    kalmanCovarianceStep F H Q R P = F * kalmanMeasUpdateCov H R P * Fᵀ + Q := by
  rw [kalmanCovarianceStep_def, kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel

/-- Factorization of `kalmanCovarianceStep` into `kalmanMeasUpdateCov` and `kalmanTimeUpdateCov`. -/
theorem kalmanCovarianceStep_eq_timeUpdate_measUpdate {nw : Type*} [Fintype nw]
    (F : Matrix nx nx ℝ) (G : Matrix nx nw ℝ) (Θ : Matrix nw nw ℝ) (H : Matrix nz nx ℝ)
    (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) : kalmanCovarianceStep F H (G * Θ * Gᵀ) R P =
      kalmanTimeUpdateCov F G Θ (kalmanMeasUpdateCov H R P) := by
  rw [kalmanCovarianceStep_eq_mul_measUpdateCov, kalmanTimeUpdateCov_def]

/-- Symmetric quadratic reduction $P - K H P = P - K R_e(P) K^\top$ for $P \succeq 0, R \succ 0$. -/
theorem kalmanMeasUpdateCov_eq_sub_quad (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.PosSemidef) (hR : R.PosDef) : kalmanMeasUpdateCov H R P =
      P - kalmanFilterGain H R P * kalmanInnovCov H R P * (kalmanFilterGain H R P)ᵀ := by
  have hSKT := kalmanInnovCov_mul_transpose_kalmanFilterGain H
    hP.isHermitian.isSymm hR.isHermitian.isSymm (isUnit_kalmanInnovCov H hP hR)
  rw [kalmanMeasUpdateCov_eq_sub, Matrix.mul_assoc (kalmanFilterGain H R P) H P, ← hSKT,
    Matrix.mul_assoc]

/-- Completion-of-squares identity for an arbitrary candidate gain $L$ under symmetry of $P, R$ and
invertibility of `kalmanInnovCov H R P`. -/
theorem joseph_completion_of_squares_of_isUnit (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.IsSymm) (hR : R.IsSymm) (hS : IsUnit (kalmanInnovCov H R P))
    (L : Matrix nx nz ℝ) : (1 - L * H) * P * (1 - L * H)ᵀ + L * R * Lᵀ = kalmanMeasUpdateCov H R P +
      (L - kalmanFilterGain H R P) * kalmanInnovCov H R P * (L - kalmanFilterGain H R P)ᵀ := by
  set S := kalmanInnovCov H R P; set K := kalmanFilterGain H R P
  have hKS : K * S = P * Hᵀ := kalmanFilterGain_mul_kalmanInnovCov H hS
  have hSKT : S * Kᵀ = H * P := kalmanInnovCov_mul_transpose_kalmanFilterGain H hP hR hS
  have hKHP : K * H * P = K * S * Kᵀ := by rw [Matrix.mul_assoc K H P, ← hSKT, Matrix.mul_assoc]
  have hLHS : (1 - L * H) * P * (1 - L * H)ᵀ + L * R * Lᵀ =
      P - L * (S * Kᵀ) - K * (S * Lᵀ) + L * (S * Lᵀ) := by
    have hLS : L * (S * Lᵀ) = L * (H * (P * (Hᵀ * Lᵀ))) + L * (R * Lᵀ) := by
      dsimp only [S]; rw [kalmanInnovCov_def, Matrix.add_mul, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
    have hKSL : K * (S * Lᵀ) = P * (Hᵀ * Lᵀ) := by
      rw [← Matrix.mul_assoc K S Lᵀ, hKS, Matrix.mul_assoc]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hSKT, hKSL, hLS]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hRHS : kalmanMeasUpdateCov H R P + (L - K) * S * (L - K)ᵀ =
      P - L * (S * Kᵀ) - K * (S * Lᵀ) + L * (S * Lᵀ) := by
    rw [kalmanMeasUpdateCov_eq_sub, hKHP, Matrix.transpose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  exact hLHS.trans hRHS.symm

/-- Completion-of-squares identity for any candidate gain $L$ when $P \succeq 0$ and $R \succ 0$. -/
theorem joseph_completion_of_squares (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) (L : Matrix nx nz ℝ) :
    (1 - L * H) * P * (1 - L * H)ᵀ + L * R * Lᵀ = kalmanMeasUpdateCov H R P +
      (L - kalmanFilterGain H R P) * kalmanInnovCov H R P * (L - kalmanFilterGain H R P)ᵀ :=
  joseph_completion_of_squares_of_isUnit H hP.isHermitian.isSymm hR.isHermitian.isSymm
    (isUnit_kalmanInnovCov H hP hR) L

/-- Stabilized Joseph identity: $(I - K H) P = (I - K H) P (I - K H)^\top + K R K^\top$. -/
theorem kalmanMeasUpdateCov_eq_joseph (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) : kalmanMeasUpdateCov H R P =
      (1 - kalmanFilterGain H R P * H) * P * (1 - kalmanFilterGain H R P * H)ᵀ +
        kalmanFilterGain H R P * R * (kalmanFilterGain H R P)ᵀ := by
  rw [joseph_completion_of_squares H hP hR (kalmanFilterGain H R P), sub_self,
    Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- Positive semidefiniteness of `kalmanMeasUpdateCov` when $P \succeq 0$ and $R \succ 0$. -/
theorem posSemidef_kalmanMeasUpdateCov (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    (kalmanMeasUpdateCov H R P).PosSemidef := by
  rw [kalmanMeasUpdateCov_eq_joseph H hP hR]
  exact (hP.mul_mul_conjTranspose_same (1 - kalmanFilterGain H R P * H)).add
    (hR.posSemidef.mul_mul_conjTranspose_same (kalmanFilterGain H R P))

/-- For $P, R \succ 0$, the posterior precision $P^{-1} + H^\top R^{-1} H$ is positive definite. -/
theorem posDef_precision_of_posDef (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosDef) (hR : R.PosDef) : (P⁻¹ + Hᵀ * R⁻¹ * H).PosDef :=
  hP.inv.add_posSemidef (hR.inv.posSemidef.conjTranspose_mul_mul_same H)

/-- Sherman–Morrison–Woodbury precision identity $(I - K H) P = (P^{-1} + H^\top R^{-1} H)^{-1}$. -/
theorem kalmanMeasUpdateCov_eq_inv_precision (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hR : R.PosDef) :
    kalmanMeasUpdateCov H R P = (P⁻¹ + Hᵀ * R⁻¹ * H)⁻¹ := by
  have hPinv : IsUnit P⁻¹ := isUnit_nonsing_inv_iff.mpr hP.isUnit
  have hRinv : IsUnit R⁻¹ := isUnit_nonsing_inv_iff.mpr hR.isUnit
  have hPii : P⁻¹⁻¹ = P := nonsing_inv_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP.isUnit)
  have hRii : R⁻¹⁻¹ = R := nonsing_inv_nonsing_inv R (R.isUnit_iff_isUnit_det.mp hR.isUnit)
  have hCap : IsUnit (R⁻¹⁻¹ + H * P⁻¹⁻¹ * Hᵀ) := by
    rw [hPii, hRii, add_comm R (H * P * Hᵀ)]; exact isUnit_kalmanInnovCov H hP.posSemidef hR
  rw [Matrix.add_mul_mul_inv_eq_sub P⁻¹ Hᵀ R⁻¹ H hPinv hRinv hCap, hPii, hRii,
    add_comm R (H * P * Hᵀ), kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def]

/-- When $P \succ 0$ and $R \succ 0$, `kalmanMeasUpdateCov H R P` is strictly positive definite. -/
theorem posDef_kalmanMeasUpdateCov_of_posDef (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hR : R.PosDef) : (kalmanMeasUpdateCov H R P).PosDef := by
  rw [kalmanMeasUpdateCov_eq_inv_precision H hP hR]; exact (posDef_precision_of_posDef H hP hR).inv

/-- Precision-matrix additive update $(P^+)^{-1} = P^{-1} + H^\top R^{-1} H$ for $P, R \succ 0$. -/
theorem inv_kalmanMeasUpdateCov_eq_precision (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hR : R.PosDef) :
    (kalmanMeasUpdateCov H R P)⁻¹ = P⁻¹ + Hᵀ * R⁻¹ * H := by
  have hPrec : IsUnit (P⁻¹ + Hᵀ * R⁻¹ * H) := (posDef_precision_of_posDef H hP hR).isUnit
  rw [kalmanMeasUpdateCov_eq_inv_precision H hP hR,
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hPrec)]

/-- Information-form gain identity $K^*(H, R, P) = \mathcal{U}(H, R, P) H^\top R^{-1}$. -/
theorem kalmanFilterGain_eq_mul_inv (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) :
    kalmanFilterGain H R P = kalmanMeasUpdateCov H R P * Hᵀ * R⁻¹ := by
  set S : Matrix nz nz ℝ := H * P * Hᵀ + R
  have hS : S.PosDef := posDef_kalmanInnovCov H hP hR
  have hSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hS.isUnit)
  have hRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (R.isUnit_iff_isUnit_det.mp hR.isUnit)
  have hId : P * Hᵀ = P * Hᵀ * S⁻¹ * S := by
    rw [Matrix.mul_assoc (P * Hᵀ) S⁻¹ S, hSinv, Matrix.mul_one]
  calc
    kalmanFilterGain H R P = P * Hᵀ * S⁻¹ * (R * R⁻¹) := by
      rw [hRinv, Matrix.mul_one, kalmanFilterGain_def]
    _ = P * Hᵀ * S⁻¹ * (S - H * P * Hᵀ) * R⁻¹ := by
      rw [add_sub_cancel_left (H * P * Hᵀ) R, Matrix.mul_assoc (P * Hᵀ * S⁻¹) R R⁻¹]
    _ = (P * Hᵀ * S⁻¹ * S - P * Hᵀ * S⁻¹ * (H * P * Hᵀ)) * R⁻¹ := by rw [Matrix.mul_sub]
    _ = (P - P * Hᵀ * S⁻¹ * H * P) * Hᵀ * R⁻¹ := by
      rw [← hId]; simp only [Matrix.sub_mul, Matrix.mul_assoc]
    _ = kalmanMeasUpdateCov H R P * Hᵀ * R⁻¹ := by
      rw [kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def]
end MeasUpdateAndWoodbury

/-- Positive semidefiniteness of `kalmanCovarianceStep` for $P, Q \succeq 0$ and $R \succ 0$. -/
theorem posSemidef_kalmanCovarianceStep (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    {Q : Matrix nx nx ℝ} {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) (hR : R.PosDef) : (kalmanCovarianceStep F H Q R P).PosSemidef := by
  classical
  rw [kalmanCovarianceStep_eq_mul_measUpdateCov]
  exact ((posSemidef_kalmanMeasUpdateCov H hP hR).mul_mul_conjTranspose_same F).add hQ
end ProbabilityTheory
end SingleStepOperators

section VectorSecondMomentsAndUncorrelatedness
open Matrix MeasureTheory
namespace ProbabilityTheory
variable {Ω ι ι' κ κ' : Type*} [MeasurableSpace Ω]
/-- Coordinatewise expectation vector $\mathbb{E}[X]_i = \int_\Omega X(\omega)_i\,dP(\omega)$. -/
noncomputable def vecMean (P : Measure Ω) (X : Ω → ι → ℝ) : ι → ℝ := fun i ↦ ∫ ω, X ω i ∂P

/-- Definitional unfolding of `vecMean P X`. -/
lemma vecMean_def (P : Measure Ω) (X : Ω → ι → ℝ) : vecMean P X = fun i ↦ ∫ ω, X ω i ∂P := rfl

/-- Coordinate `i` of `vecMean P X`. -/
@[simp, grind =] lemma vecMean_apply (P : Measure Ω) (X : Ω → ι → ℝ) (i : ι) :
    vecMean P X i = ∫ ω, X ω i ∂P := rfl

/-- Mean vector of the identically zero random vector. -/
@[simp] lemma vecMean_zero (P : Measure Ω) : vecMean P (0 : Ω → ι → ℝ) = 0 := by
  ext i; simp [vecMean_apply]

/-- On a probability space, the mean vector of a deterministic constant vector `c` is `c`. -/
@[simp] lemma vecMean_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ι → ℝ) :
    vecMean P (fun _ ↦ c) = c := by ext i; simp [vecMean_apply]

/-- Commutation of `vecMean` with negation. -/
@[simp] lemma vecMean_neg (P : Measure Ω) (X : Ω → ι → ℝ) :
    vecMean P (fun ω ↦ -X ω) = -vecMean P X := funext fun i ↦ integral_neg (fun ω ↦ X ω i)

/-- Additivity of `vecMean` for coordinatewise $P$-integrable random vectors. -/
lemma vecMean_add {P : Measure Ω} {X Y : Ω → ι → ℝ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (hY : ∀ i, Integrable (fun ω ↦ Y ω i) P) :
    vecMean P (fun ω ↦ X ω + Y ω) = vecMean P X + vecMean P Y :=
  funext fun i ↦ integral_add (hX i) (hY i)

/-- Linearity of `vecMean` under subtraction of coordinatewise $P$-integrable random vectors. -/
lemma vecMean_sub {P : Measure Ω} {X Y : Ω → ι → ℝ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (hY : ∀ i, Integrable (fun ω ↦ Y ω i) P) :
    vecMean P (fun ω ↦ X ω - Y ω) = vecMean P X - vecMean P Y :=
  funext fun i ↦ integral_sub (hX i) (hY i)

/-- Linear equivariance $\mathbb{E}[A X] = A \mathbb{E}[X]$ of `vecMean` for finite dimension. -/
lemma vecMean_mulVec [Fintype ι] {P : Measure Ω} (A : Matrix ι' ι ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) :
    vecMean P (fun ω ↦ A *ᵥ X ω) = A *ᵥ vecMean P X := by
  ext i'; simp only [vecMean_apply, Matrix.mulVec, dotProduct]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hX i).const_mul (A i' i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (A i' i) _

/-- Matrix multiplication preserves coordinatewise $L^2(P)$ membership. -/
lemma memLp_mulVec [Fintype ι] {P : Measure Ω} (A : Matrix ι' ι ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (i' : ι') : MemLp (fun ω ↦ (A *ᵥ X ω) i') 2 P :=
  memLp_finsetSum Finset.univ fun i _ ↦ (hX i).const_mul (A i' i)

/-- Coordinatewise covariance matrix $\mathrm{Cov}_P(X)_{i, j} = \mathrm{cov}_P(X_i, X_j)$. -/
noncomputable def vecCov (P : Measure Ω) (X : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]

/-- Definitional unfolding of `vecCov P X`. -/
lemma vecCov_def (P : Measure Ω) (X : Ω → ι → ℝ) :
    vecCov P X = fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] := rfl

/-- Entry `(i, j)` of `vecCov P X`. -/
@[simp, grind =] lemma vecCov_apply (P : Measure Ω) (X : Ω → ι → ℝ) (i j : ι) :
    vecCov P X i j = cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] := rfl

/-- Covariance matrix of the identically zero random vector. -/
@[simp] lemma vecCov_zero (P : Measure Ω) : vecCov P (0 : Ω → ι → ℝ) = 0 := by
  ext i j; exact covariance_zero_left

/-- On a probability space, the covariance matrix of a deterministic constant vector vanishes. -/
@[simp] lemma vecCov_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ι → ℝ) :
    vecCov P (fun _ ↦ c) = 0 := by ext i j; simp [vecCov_apply]

/-- Shift invariance of `vecCov` under addition of a constant vector on a probability space. -/
@[simp] lemma vecCov_add_const {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℝ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (c : ι → ℝ) :
    vecCov P (fun ω ↦ X ω + c) = vecCov P X := by ext i j; simp [vecCov_apply, hX i, hX j]

/-- Shift invariance of `vecCov` under subtraction of a constant vector on a probability space. -/
@[simp] lemma vecCov_sub_const {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℝ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (c : ι → ℝ) :
    vecCov P (fun ω ↦ X ω - c) = vecCov P X := by ext i j; simp [vecCov_apply, hX i, hX j]

/-- Symmetry of the coordinatewise covariance matrix `vecCov P X`. -/
lemma isSymm_vecCov (P : Measure Ω) (X : Ω → ι → ℝ) : (vecCov P X).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ covariance_comm (fun ω ↦ X ω j) (fun ω ↦ X ω i)

/-- Positive semidefiniteness of `vecCov P X` for any coordinatewise $L^2(P)$ random vector. -/
theorem posSemidef_vecCov [Finite ι] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) : (vecCov P X).PosSemidef := by
  cases nonempty_fintype ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_vecCov P X)) fun x ↦ ?_
  have hquad : star x ⬝ᵥ (vecCov P X *ᵥ x) =
      cov[fun ω ↦ ∑ i, x i * X ω i, fun ω ↦ ∑ j, x j * X ω j; P] := by
    rw [covariance_fun_sum_fun_sum (fun i ↦ (hX i).const_mul (x i))
      (fun j ↦ (hX j).const_mul (x j))]
    simp only [star_trivial, dotProduct, Matrix.mulVec, vecCov_apply, Finset.mul_sum,
      covariance_const_mul_left, covariance_const_mul_right]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]; exact integral_nonneg fun _ ↦ mul_self_nonneg _

/-- Equivariance $\mathrm{Cov}_P(A X) = A\,\mathrm{Cov}_P(X)\,A^\top$ of `vecCov`. -/
theorem vecCov_mulVec [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P] (A : Matrix ι' ι ℝ)
    {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    vecCov P (fun ω ↦ A *ᵥ X ω) = A * vecCov P X * Aᵀ := by
  ext i' j'
  simp only [vecCov_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [covariance_fun_sum_fun_sum (fun a ↦ (hX a).const_mul (A i' a))
    (fun b ↦ (hX b).const_mul (A j' b)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_comm (fun ω ↦ X ω a) (fun ω ↦ X ω b)]; ring

/-- Pairwise coordinatewise uncorrelatedness predicate between random vectors $X$ and $Y$. -/
def IsVecUncorrelated (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) : Prop :=
  ∀ i : ι, ∀ j : κ, cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; P] = 0

/-- Definitional characterization of `IsVecUncorrelated P X Y`. -/
@[simp, grind =] lemma isVecUncorrelated_iff (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    IsVecUncorrelated P X Y ↔ ∀ i : ι, ∀ j : κ, cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; P] = 0 :=
  Iff.rfl

/-- Symmetry of `IsVecUncorrelated`. -/
lemma IsVecUncorrelated.symm {P : Measure Ω} {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (h : IsVecUncorrelated P X Y) : IsVecUncorrelated P Y X :=
  fun j i ↦ (covariance_comm (fun ω ↦ Y ω j) (fun ω ↦ X ω i)).trans (h i j)

/-- On a probability space, a constant vector on the left is uncorrelated with any random vector. -/
lemma isVecUncorrelated_const_left {P : Measure Ω} [IsProbabilityMeasure P] (c : ι → ℝ)
    (Y : Ω → κ → ℝ) : IsVecUncorrelated P (fun _ ↦ c) Y := fun i _ ↦ covariance_const_left (c i)

/-- On a probability space, a constant vector on the right is uncorrelated with any vector. -/
lemma isVecUncorrelated_const_right {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → ι → ℝ)
    (c : κ → ℝ) : IsVecUncorrelated P X (fun _ ↦ c) := fun _ j ↦ covariance_const_right (c j)

/-- Bilinearity of `IsVecUncorrelated` in the left argument under vector addition. -/
lemma isVecUncorrelated_add_left {P : Measure Ω} [IsFiniteMeasure P] {A B : Ω → ι → ℝ}
    {Y : Ω → κ → ℝ} (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 P) (hB : ∀ i, MemLp (fun ω ↦ B ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hAY : IsVecUncorrelated P A Y)
    (hBY : IsVecUncorrelated P B Y) : IsVecUncorrelated P (fun ω ↦ A ω + B ω) Y := by
  intro i j; change cov[(fun ω ↦ A ω i) + (fun ω ↦ B ω i), fun ω ↦ Y ω j; P] = 0
  rw [covariance_add_left (hA i) (hB i) (hY j), hAY i j, hBY i j, add_zero]

/-- Bilinearity of `IsVecUncorrelated` in the right argument under vector addition. -/
lemma isVecUncorrelated_add_right {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℝ}
    {A B : Ω → κ → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hA : ∀ j, MemLp (fun ω ↦ A ω j) 2 P)
    (hB : ∀ j, MemLp (fun ω ↦ B ω j) 2 P) (hXA : IsVecUncorrelated P X A)
    (hXB : IsVecUncorrelated P X B) : IsVecUncorrelated P X (fun ω ↦ A ω + B ω) :=
  (isVecUncorrelated_add_left hA hB hX hXA.symm hXB.symm).symm

/-- Preservation of `IsVecUncorrelated` under negation of the left argument. -/
lemma isVecUncorrelated_neg_left {P : Measure Ω} {A : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hAY : IsVecUncorrelated P A Y) : IsVecUncorrelated P (fun ω ↦ -A ω) Y := by
  intro i j; change cov[fun ω ↦ -A ω i, fun ω ↦ Y ω j; P] = 0
  rw [covariance_fun_neg_left, hAY i j, neg_zero]

/-- Preservation of `IsVecUncorrelated` under negation of the right argument. -/
lemma isVecUncorrelated_neg_right {P : Measure Ω} {X : Ω → ι → ℝ} {B : Ω → κ → ℝ}
    (hXB : IsVecUncorrelated P X B) : IsVecUncorrelated P X (fun ω ↦ -B ω) :=
  (isVecUncorrelated_neg_left hXB.symm).symm

/-- Bilinearity of `IsVecUncorrelated` in the left argument under vector subtraction. -/
lemma isVecUncorrelated_sub_left {P : Measure Ω} [IsFiniteMeasure P] {A B : Ω → ι → ℝ}
    {Y : Ω → κ → ℝ} (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 P) (hB : ∀ i, MemLp (fun ω ↦ B ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hAY : IsVecUncorrelated P A Y)
    (hBY : IsVecUncorrelated P B Y) : IsVecUncorrelated P (fun ω ↦ A ω - B ω) Y := by
  intro i j; change cov[fun ω ↦ A ω i - B ω i, fun ω ↦ Y ω j; P] = 0
  rw [covariance_fun_sub_left (hA i) (hB i) (hY j), hAY i j, hBY i j, sub_zero]

/-- Bilinearity of `IsVecUncorrelated` in the right argument under vector subtraction. -/
lemma isVecUncorrelated_sub_right {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℝ}
    {A B : Ω → κ → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hA : ∀ j, MemLp (fun ω ↦ A ω j) 2 P)
    (hB : ∀ j, MemLp (fun ω ↦ B ω j) 2 P) (hXA : IsVecUncorrelated P X A)
    (hXB : IsVecUncorrelated P X B) : IsVecUncorrelated P X (fun ω ↦ A ω - B ω) :=
  (isVecUncorrelated_sub_left hA hB hX hXA.symm hXB.symm).symm

/-- Preservation of `IsVecUncorrelated` under left matrix-vector multiplication. -/
lemma isVecUncorrelated_mulVec_left [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hXY : IsVecUncorrelated P X Y) (A : Matrix ι' ι ℝ) :
    IsVecUncorrelated P (fun ω ↦ A *ᵥ X ω) Y := by
  intro i' j; change cov[fun ω ↦ ∑ i, A i' i * X ω i, fun ω ↦ Y ω j; P] = 0
  rw [covariance_fun_sum_left (fun i ↦ (hX i).const_mul (A i' i)) (hY j)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [covariance_const_mul_left, hXY i j, mul_zero]

/-- Preservation of `IsVecUncorrelated` under right matrix-vector multiplication. -/
lemma isVecUncorrelated_mulVec_right [Fintype κ] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hXY : IsVecUncorrelated P X Y) (A : Matrix κ' κ ℝ) :
    IsVecUncorrelated P X (fun ω ↦ A *ᵥ Y ω) :=
  (isVecUncorrelated_mulVec_left hY hX hXY.symm A).symm

/-- Additivity of `vecCov` for uncorrelated coordinatewise $L^2(P)$ random vectors. -/
theorem vecCov_add_of_isVecUncorrelated {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P)
    (hXY : IsVecUncorrelated P X Y) : vecCov P (fun ω ↦ X ω + Y ω) = vecCov P X + vecCov P Y := by
  ext i j
  change cov[(fun ω ↦ X ω i) + (fun ω ↦ Y ω i), (fun ω ↦ X ω j) + (fun ω ↦ Y ω j); P] =
    vecCov P X i j + vecCov P Y i j
  rw [covariance_add_left (hX i) (hY i) ((hX j).add (hY j)),
    covariance_add_right (hX i) (hX j) (hY j), covariance_add_right (hY i) (hX j) (hY j),
    hXY i j, hXY.symm i j, add_zero, zero_add, vecCov_apply, vecCov_apply]

/-- Independent coordinatewise $L^2(P)$ random vectors are uncorrelated. -/
lemma IndepFun.isVecUncorrelated {P : Measure Ω} {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (h : X ⟂ᵢ[P] Y) (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    IsVecUncorrelated P X Y :=
  fun i j ↦ (h.comp (measurable_pi_apply i) (measurable_pi_apply j)).covariance_eq_zero
    (hX i) (hY j)

/-- Positive witness: on the nontrivial probability space `Bool × Bool` with uniform probability
measure, there exist non-constant `Fin 2`-valued random vectors satisfying `IsVecUncorrelated`. -/
theorem exists_isVecUncorrelated_fin_two :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (X Y : Bool × Bool → Fin 2 → ℝ),
      (∃ ω₁ ω₂, X ω₁ ≠ X ω₂) ∧ (∃ ω₁ ω₂, Y ω₁ ≠ Y ω₂) ∧ IsVecUncorrelated P X Y := by
  let P : Measure (Bool × Bool) :=
    (1 / 4 : ENNReal) •
      (Measure.dirac (true, true) + Measure.dirac (true, false) +
       Measure.dirac (false, true) + Measure.dirac (false, false))
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 + 1 + 1 = 4 by norm_num]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  let X : Bool × Bool → Fin 2 → ℝ := fun p _ ↦ if p.1 then 1 else -1
  let Y : Bool × Bool → Fin 2 → ℝ := fun p _ ↦ if p.2 then 1 else -1
  refine ⟨P, hP, X, Y,
    ⟨(true, true), (false, true), fun h ↦ by
      have h0 := congr_fun h (0 : Fin 2); simp [X] at h0; norm_num at h0⟩,
    ⟨(true, true), (true, false), fun h ↦ by
      have h0 := congr_fun h (0 : Fin 2); simp [Y] at h0; norm_num at h0⟩,
    fun i j ↦ ?_⟩
  have hP_eval (f : Bool × Bool → ℝ) :
      ∫ ω, f ω ∂P = (1 / 4 : ℝ) * (f (true, true) + f (true, false) +
        f (false, true) + f (false, false)) := by
    simp only [P, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  rw [covariance, hP_eval, hP_eval, hP_eval]
  simp only [X, Y]
  norm_num

/-- Negative witness: on the nontrivial probability space `Bool` with uniform probability measure,
there exist `Fin 2`-valued random vectors failing `IsVecUncorrelated`. -/
theorem exists_not_isVecUncorrelated_fin_two :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (X Y : Bool → Fin 2 → ℝ),
      ¬ IsVecUncorrelated P X Y := by
  let P : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  let X : Bool → Fin 2 → ℝ := fun b _ ↦ if b then 1 else -1
  refine ⟨P, hP, X, X, fun h ↦ ?_⟩
  have h00 := h 0 0
  have hP_eval (f : Bool → ℝ) : ∫ ω, f ω ∂P = (1 / 2 : ℝ) * (f true + f false) := by
    simp only [P, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_dirac, integral_dirac]
  rw [covariance] at h00
  simp_rw [hP_eval] at h00
  simp only [X] at h00
  norm_num at h00

/-- Centered quadratic expectation $\mathbb{E}[(X - \mathbb{E}[X])^\top B (X - \mathbb{E}[X])] =
\mathrm{tr}(B\,\mathrm{Cov}_P(X))$. -/
theorem integral_sub_vecMean_dotProduct_mulVec [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]
    (B : Matrix ι ι ℝ) {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    ∫ ω, (X ω - vecMean P X) ⬝ᵥ (B *ᵥ (X ω - vecMean P X)) ∂P = (B * vecCov P X).trace := by
  have hc : ∀ i, MemLp (fun ω ↦ X ω i - vecMean P X i) 2 P := fun i ↦ (hX i).sub (memLp_const _)
  have hint : ∀ i j : ι,
      Integrable (fun ω ↦ B i j * ((X ω j - vecMean P X j) * (X ω i - vecMean P X i))) P :=
    fun i j ↦ ((hc j).integrable_mul (hc i)).const_mul (B i j)
  have hpt : (fun ω ↦ (X ω - vecMean P X) ⬝ᵥ (B *ᵥ (X ω - vecMean P X))) =
      fun ω ↦ ∑ i, ∑ j, B i j * ((X ω j - vecMean P X j) * (X ω i - vecMean P X i)) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecCov_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, covariance, vecMean_apply, vecMean_apply]

/-- Second-moment identity $\mathbb{E}[X^\top X] = \|\mathbb{E}[X]\|_2^2 +
\mathrm{tr}(\mathrm{Cov}_P(X))$. -/
theorem integral_dotProduct_self_eq_vecMean_add_trace_vecCov [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    ∫ ω, X ω ⬝ᵥ X ω ∂P = vecMean P X ⬝ᵥ vecMean P X + (vecCov P X).trace := by
  simp only [dotProduct, Matrix.trace, Matrix.diag_apply, vecCov_apply]
  rw [integral_finsetSum Finset.univ (f := fun i ω ↦ X ω i * X ω i)
    (fun i _ ↦ (hX i).integrable_mul (hX i)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcov := covariance_eq_sub (hX i) (hX i)
  simp only [Pi.mul_apply, vecMean_apply] at hcov ⊢; linarith
end ProbabilityTheory
end VectorSecondMomentsAndUncorrelatedness

section TrajectoriesAndRealizations
open Matrix MeasureTheory WithLp
namespace ProbabilityTheory
/-- Covariance well-posedness: $P_0 \succeq 0$, $\Theta_k \succeq 0$, and $R_k \succ 0$. -/
def IsWellPosedStateSpaceCov {nx nw nz : Type*} (P₀ : Matrix nx nx ℝ) (Θ : ℕ → Matrix nw nw ℝ)
    (R : ℕ → Matrix nz nz ℝ) : Prop :=
  P₀.PosSemidef ∧ (∀ k : ℕ, (Θ k).PosSemidef) ∧ ∀ k : ℕ, (R k).PosDef

/-- Definitional characterization of `IsWellPosedStateSpaceCov P₀ Θ R`. -/
@[simp, grind =] lemma isWellPosedStateSpaceCov_iff {nx nw nz : Type*} (P₀ : Matrix nx nx ℝ)
    (Θ : ℕ → Matrix nw nw ℝ) (R : ℕ → Matrix nz nz ℝ) : IsWellPosedStateSpaceCov P₀ Θ R ↔
      P₀.PosSemidef ∧ (∀ k : ℕ, (Θ k).PosSemidef) ∧ ∀ k : ℕ, (R k).PosDef := Iff.rfl

section SampleTrajectories
variable {nx nu nw nz Ω : Type*} [Fintype nx] [Fintype nu] [Fintype nw]
/-- State trajectory $x_k(\omega)$ evolving via $x_{k+1} = F_k x_k + B_k u_k + G_k w_k$. -/
def stateTrajectory (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ) : ℕ → Ω → nx → ℝ
  | 0 => x₀
  | k + 1 => fun ω ↦ F k *ᵥ stateTrajectory F B u G x₀ w k ω + B k *ᵥ u k + G k *ᵥ w k ω

/-- Definitional recursor form of `stateTrajectory`. -/
lemma stateTrajectory_def (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ) :
    stateTrajectory F B u G x₀ w =
      Nat.rec x₀ fun k xk ω ↦ F k *ᵥ xk ω + B k *ᵥ u k + G k *ᵥ w k ω := by
  funext k; induction k with | zero => rfl | succ k ih => funext ω; simp [stateTrajectory, ih]

/-- Initial state value `stateTrajectory ... 0 = x₀`. -/
@[simp, grind =] lemma stateTrajectory_zero (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ) :
    stateTrajectory F B u G x₀ w 0 = x₀ := rfl

/-- One-step state transition `stateTrajectory ... (k + 1) ω`. -/
@[simp, grind =] lemma stateTrajectory_succ (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ) (k : ℕ)
    (ω : Ω) : stateTrajectory F B u G x₀ w (k + 1) ω =
      F k *ᵥ stateTrajectory F B u G x₀ w k ω + B k *ᵥ u k + G k *ᵥ w k ω := rfl

/-- Measurement sequence $z_k(\omega) = H_k x_{k+1}(\omega) + v_k(\omega)$ at epoch $k + 1$. -/
def measurementSeq (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (H : ℕ → Matrix nz nx ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ)
    (v : ℕ → Ω → nz → ℝ) (k : ℕ) (ω : Ω) : nz → ℝ :=
  H k *ᵥ stateTrajectory F B u G x₀ w (k + 1) ω + v k ω

/-- Definitional unfolding of `measurementSeq`. -/
lemma measurementSeq_def (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (H : ℕ → Matrix nz nx ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ)
    (v : ℕ → Ω → nz → ℝ) : measurementSeq F B u G H x₀ w v =
      fun k ω ↦ H k *ᵥ stateTrajectory F B u G x₀ w (k + 1) ω + v k ω := rfl

/-- Pointwise evaluation of `measurementSeq ... k ω`. -/
@[simp, grind =] lemma measurementSeq_apply (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (H : ℕ → Matrix nz nx ℝ) (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nw → ℝ) (v : ℕ → Ω → nz → ℝ) (k : ℕ) (ω : Ω) :
    measurementSeq F B u G H x₀ w v k ω = H k *ᵥ stateTrajectory F B u G x₀ w (k + 1) ω + v k ω :=
  rfl
end SampleTrajectories

/-- Dependent codomain for the combined state-space shock family indexed by `Unit ⊕ ℕ ⊕ ℕ`. -/
abbrev ShockSpace.{u} (nx nw nz : Type u) : Unit ⊕ ℕ ⊕ ℕ → Type u
  | Sum.inl _ => nx → ℝ | Sum.inr (Sum.inl _) => nw → ℝ | Sum.inr (Sum.inr _) => nz → ℝ

/-- Coordinatewise product Borel measurable space on `ProbabilityTheory.ShockSpace`. -/
instance instMeasurableSpaceShockSpace.{u} (nx nw nz : Type u) :
    ∀ idx : Unit ⊕ ℕ ⊕ ℕ, MeasurableSpace (ShockSpace nx nw nz idx)
  | Sum.inl _ => inferInstanceAs (MeasurableSpace (nx → ℝ))
  | Sum.inr (Sum.inl _) => inferInstanceAs (MeasurableSpace (nw → ℝ))
  | Sum.inr (Sum.inr _) => inferInstanceAs (MeasurableSpace (nz → ℝ))

/-- Combined vector shock family indexing $x_0$, $w_k$, and $v_k$ on `Unit ⊕ ℕ ⊕ ℕ`. -/
def shockFamily.{u} {nx nw nz : Type u} {Ω : Type*} (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ)
    (v : ℕ → Ω → nz → ℝ) : (idx : Unit ⊕ ℕ ⊕ ℕ) → Ω → ShockSpace nx nw nz idx
  | Sum.inl () => x₀ | Sum.inr (Sum.inl k) => w k | Sum.inr (Sum.inr k) => v k

/-- Definitional unfolding of `shockFamily x₀ w v`. -/
lemma shockFamily_def.{u} {nx nw nz : Type u} {Ω : Type*} (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ)
    (v : ℕ → Ω → nz → ℝ) : shockFamily x₀ w v = fun idx ↦ match idx with
      | Sum.inl () => x₀ | Sum.inr (Sum.inl k) => w k | Sum.inr (Sum.inr k) => v k := rfl

/-- Initial-state component `Sum.inl ()` of `shockFamily x₀ w v`. -/
@[simp, grind =] lemma shockFamily_inl.{u} {nx nw nz : Type u} {Ω : Type*} (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nw → ℝ) (v : ℕ → Ω → nz → ℝ) : shockFamily x₀ w v (Sum.inl ()) = x₀ := rfl

/-- Process-noise component `Sum.inr (Sum.inl k)` of `shockFamily x₀ w v`. -/
@[simp, grind =] lemma shockFamily_inr_inl.{u} {nx nw nz : Type u} {Ω : Type*} (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nw → ℝ) (v : ℕ → Ω → nz → ℝ) (k : ℕ) :
    shockFamily x₀ w v (Sum.inr (Sum.inl k)) = w k := rfl

/-- Measurement-noise component `Sum.inr (Sum.inr k)` of `shockFamily x₀ w v`. -/
@[simp, grind =] lemma shockFamily_inr_inr.{u} {nx nw nz : Type u} {Ω : Type*} (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nw → ℝ) (v : ℕ → Ω → nz → ℝ) (k : ℕ) :
    shockFamily x₀ w v (Sum.inr (Sum.inr k)) = v k := rfl

/-- Second-order white-noise realization predicate for $(x_0, w, v)$ on $(\Omega, P)$. -/
def IsSecondOrderRealization {nx nw nz Ω : Type*} [MeasurableSpace Ω] (m₀ : nx → ℝ)
    (P₀ : Matrix nx nx ℝ) (Θ : ℕ → Matrix nw nw ℝ) (R : ℕ → Matrix nz nz ℝ) (P : Measure Ω)
    (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ) (v : ℕ → Ω → nz → ℝ) : Prop :=
  (∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P) ∧ (∀ k i, MemLp (fun ω ↦ w k ω i) 2 P) ∧
  (∀ k i, MemLp (fun ω ↦ v k ω i) 2 P) ∧ vecMean P x₀ = m₀ ∧
  (∀ k, vecMean P (w k) = 0) ∧ (∀ k, vecMean P (v k) = 0) ∧
  vecCov P x₀ = P₀ ∧ (∀ k, vecCov P (w k) = Θ k) ∧ (∀ k, vecCov P (v k) = R k) ∧
  (∀ k, IsVecUncorrelated P x₀ (w k)) ∧ (∀ k, IsVecUncorrelated P x₀ (v k)) ∧
  (∀ j k, IsVecUncorrelated P (w j) (v k)) ∧ (∀ j k, j ≠ k → IsVecUncorrelated P (w j) (w k)) ∧
  ∀ j k, j ≠ k → IsVecUncorrelated P (v j) (v k)

/-- Definitional characterization of `IsSecondOrderRealization`. -/
@[simp, grind =] lemma isSecondOrderRealization_iff {nx nw nz Ω : Type*} [MeasurableSpace Ω]
    (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (Θ : ℕ → Matrix nw nw ℝ) (R : ℕ → Matrix nz nz ℝ)
    (P : Measure Ω) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ) (v : ℕ → Ω → nz → ℝ) :
    IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v ↔
      (∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P) ∧ (∀ k i, MemLp (fun ω ↦ w k ω i) 2 P) ∧
      (∀ k i, MemLp (fun ω ↦ v k ω i) 2 P) ∧ vecMean P x₀ = m₀ ∧
      (∀ k, vecMean P (w k) = 0) ∧ (∀ k, vecMean P (v k) = 0) ∧
      vecCov P x₀ = P₀ ∧ (∀ k, vecCov P (w k) = Θ k) ∧ (∀ k, vecCov P (v k) = R k) ∧
      (∀ k, IsVecUncorrelated P x₀ (w k)) ∧ (∀ k, IsVecUncorrelated P x₀ (v k)) ∧
      (∀ j k, IsVecUncorrelated P (w j) (v k)) ∧
      (∀ j k, j ≠ k → IsVecUncorrelated P (w j) (w k)) ∧
      ∀ j k, j ≠ k → IsVecUncorrelated P (v j) (v k) := Iff.rfl

/-- Gaussian state-space realization predicate: `toLp 2` marginals are `multivariateGaussian` and
`shockFamily x₀ w v` is mutually independent under `P`. -/
def IsGaussianRealization.{u} {nx nw nz : Type u} {Ω : Type*} [Fintype nx] [Fintype nw]
    [Fintype nz] [DecidableEq nx] [DecidableEq nw] [DecidableEq nz] [MeasurableSpace Ω]
    (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (Θ : ℕ → Matrix nw nw ℝ) (R : ℕ → Matrix nz nz ℝ)
    (P : Measure Ω) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ) (v : ℕ → Ω → nz → ℝ) : Prop :=
  HasLaw (fun ω ↦ toLp 2 (x₀ ω)) (multivariateGaussian (toLp 2 m₀) P₀) P ∧
  (∀ k, HasLaw (fun ω ↦ toLp 2 (w k ω)) (multivariateGaussian 0 (Θ k)) P) ∧
  (∀ k, HasLaw (fun ω ↦ toLp 2 (v k ω)) (multivariateGaussian 0 (R k)) P) ∧
  iIndepFun (shockFamily x₀ w v) P

/-- Definitional characterization of `IsGaussianRealization`. -/
@[simp, grind =] lemma isGaussianRealization_iff.{u} {nx nw nz : Type u} {Ω : Type*} [Fintype nx]
    [Fintype nw] [Fintype nz] [DecidableEq nx] [DecidableEq nw] [DecidableEq nz]
    [MeasurableSpace Ω] (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (Θ : ℕ → Matrix nw nw ℝ)
    (R : ℕ → Matrix nz nz ℝ) (P : Measure Ω) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ)
    (v : ℕ → Ω → nz → ℝ) : IsGaussianRealization m₀ P₀ Θ R P x₀ w v ↔
      HasLaw (fun ω ↦ toLp 2 (x₀ ω)) (multivariateGaussian (toLp 2 m₀) P₀) P ∧
      (∀ k, HasLaw (fun ω ↦ toLp 2 (w k ω)) (multivariateGaussian 0 (Θ k)) P) ∧
      (∀ k, HasLaw (fun ω ↦ toLp 2 (v k ω)) (multivariateGaussian 0 (R k)) P) ∧
      iIndepFun (shockFamily x₀ w v) P := Iff.rfl

section TrajectoryPropagation
variable {nx nu nw nz Ω : Type*} [Fintype nx] [Fintype nu] [Fintype nw] [MeasurableSpace Ω]
/-- Every state $x_k$ in `stateTrajectory` has coordinatewise $L^2(P)$ moments whenever $x_0$ and
every $w_j$ have coordinatewise $L^2(P)$ moments on a finite measure space. -/
theorem memLp_stateTrajectory {P : Measure Ω} [IsFiniteMeasure P] (F : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) {x₀ : Ω → nx → ℝ}
    {w : ℕ → Ω → nw → ℝ} (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P) (k : ℕ) (i : nx) :
    MemLp (fun ω ↦ stateTrajectory F B u G x₀ w k ω i) 2 P := by
  induction k generalizing i with
  | zero => exact hx₀ i
  | succ k ih =>
    exact ((memLp_mulVec (F k) ih i).add (memLp_const ((B k *ᵥ u k) i))).add
      (memLp_mulVec (G k) (hw k) i)

/-- Every measurement $z_k$ in `measurementSeq` has coordinatewise $L^2(P)$ moments whenever
$x_0$, every $w_j$, and every $v_j$ have coordinatewise $L^2(P)$ moments on a finite measure
space. -/
theorem memLp_measurementSeq {P : Measure Ω} [IsFiniteMeasure P] (F : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P) (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P)
    (hv : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 P) (k : ℕ) (i : nz) :
    MemLp (fun ω ↦ measurementSeq F B u G H x₀ w v k ω i) 2 P :=
  (memLp_mulVec (H k) (memLp_stateTrajectory F B u G hx₀ hw (k + 1)) i).add (hv k i)

/-- Under `IsSecondOrderRealization`, $x_k$ is uncorrelated with $w_m$ for all $m \ge k$. -/
theorem isVecUncorrelated_stateTrajectory_processNoise {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} {Θ : ℕ → Matrix nw nw ℝ} {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hR : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) {k m : ℕ} (hkm : k ≤ m) :
    IsVecUncorrelated P (stateTrajectory F B u G x₀ w k) (w m) := by
  rcases hR with ⟨hx₀, hw, _, _, _, _, _, _, _, hx₀w, _, _, hww, _⟩
  induction k generalizing m with
  | zero => exact hx₀w m
  | succ k ih =>
    have hxk := memLp_stateTrajectory F B u G hx₀ hw k
    have hFk := memLp_mulVec (F k) hxk
    have hc : ∀ i, MemLp (fun _ : Ω ↦ (B k *ᵥ u k) i) 2 P := fun _ ↦ memLp_const _
    exact isVecUncorrelated_add_left (fun i ↦ (hFk i).add (hc i))
      (memLp_mulVec (G k) (hw k)) (hw m)
      (isVecUncorrelated_add_left hFk hc (hw m)
        (isVecUncorrelated_mulVec_left hxk (hw m) (ih (Nat.le_of_succ_le hkm)) (F k))
        (isVecUncorrelated_const_left _ _))
      (isVecUncorrelated_mulVec_left (hw k) (hw m) (hww k m (Nat.ne_of_lt hkm)) (G k))

/-- Under `IsSecondOrderRealization`, $x_k$ is uncorrelated with every measurement noise $v_m$. -/
theorem isVecUncorrelated_stateTrajectory_measNoise {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} {Θ : ℕ → Matrix nw nw ℝ} {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hR : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) (k m : ℕ) :
    IsVecUncorrelated P (stateTrajectory F B u G x₀ w k) (v m) := by
  rcases hR with ⟨hx₀, hw, hv, _, _, _, _, _, _, _, hx₀v, hwv, _, _⟩
  induction k with
  | zero => exact hx₀v m
  | succ k ih =>
    have hxk := memLp_stateTrajectory F B u G hx₀ hw k
    have hFk := memLp_mulVec (F k) hxk
    have hc : ∀ i, MemLp (fun _ : Ω ↦ (B k *ᵥ u k) i) 2 P := fun _ ↦ memLp_const _
    exact isVecUncorrelated_add_left (fun i ↦ (hFk i).add (hc i))
      (memLp_mulVec (G k) (hw k)) (hv m)
      (isVecUncorrelated_add_left hFk hc (hv m)
        (isVecUncorrelated_mulVec_left hxk (hv m) ih (F k))
        (isVecUncorrelated_const_left _ _))
      (isVecUncorrelated_mulVec_left (hw k) (hv m) (hwv k m) (G k))
end TrajectoryPropagation

private lemma moments_of_hasLaw_multivariateGaussian {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] {P : Measure Ω} {X : Ω → d → ℝ} {μ : d → ℝ} {S : Matrix d d ℝ}
    (hS : S.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ toLp 2 (X ω)) (multivariateGaussian (toLp 2 μ) S) P) :
    (∀ i, MemLp (fun ω ↦ X ω i) 2 P) ∧ vecMean P X = μ ∧ vecCov P X = S := by
  have : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
  have hXi : ∀ i : d, HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (S i i).toNNReal) P := fun i ↦
    (measurePreserving_eval_multivariateGaussian (μ := toLp 2 μ) hS (i := i)).hasLaw.comp hLaw
  refine ⟨fun i ↦ (hXi i).hasGaussianLaw.memLp_two,
    funext fun i ↦ by rw [vecMean_apply, (hXi i).integral_eq, integral_id_gaussianReal], ?_⟩
  ext i j; rw [vecCov_apply]
  have hcov := covariance_map (μ := P)
    (X := fun z : EuclideanSpace ℝ d ↦ z i) (Y := fun z : EuclideanSpace ℝ d ↦ z j)
    (Z := fun ω ↦ toLp 2 (X ω)) (by fun_prop) (by fun_prop) hLaw.aemeasurable
  simpa [Function.comp_def, hLaw.map_eq, covariance_eval_multivariateGaussian hS] using hcov.symm

/-- Every Gaussian state-space realization of well-posed covariances is a second-order white-noise
realization. -/
theorem IsGaussianRealization.isSecondOrderRealization.{u} {nx nw nz : Type u} {Ω : Type*}
    [Fintype nx] [Fintype nw] [Fintype nz] [DecidableEq nx] [DecidableEq nw] [DecidableEq nz]
    [MeasurableSpace Ω] {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} {Θ : ℕ → Matrix nw nw ℝ}
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R) {P : Measure Ω}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v) :
    IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v := by
  rcases hG with ⟨hx₀_law, hw_law, hv_law, hind⟩
  obtain ⟨hx₀_mom, hx₀_mean, hx₀_cov⟩ := moments_of_hasLaw_multivariateGaussian hCov.1 hx₀_law
  have hw := fun k ↦ moments_of_hasLaw_multivariateGaussian (μ := 0) (hCov.2.1 k)
    (by simpa using hw_law k)
  have hv := fun k ↦ moments_of_hasLaw_multivariateGaussian (μ := 0) (hCov.2.2 k).posSemidef
    (by simpa using hv_law k)
  refine ⟨hx₀_mom, fun k ↦ (hw k).1, fun k ↦ (hv k).1, hx₀_mean, fun k ↦ (hw k).2.1,
    fun k ↦ (hv k).2.1, hx₀_cov, fun k ↦ (hw k).2.2, fun k ↦ (hv k).2.2,
    fun k ↦ (hind.indepFun (i := Sum.inl ()) (j := Sum.inr (Sum.inl k)) (by simp)).isVecUncorrelated
      hx₀_mom (hw k).1,
    fun k ↦ (hind.indepFun (i := Sum.inl ()) (j := Sum.inr (Sum.inr k)) (by simp)).isVecUncorrelated
      hx₀_mom (hv k).1,
    fun j k ↦ (hind.indepFun (i := Sum.inr (Sum.inl j)) (j := Sum.inr (Sum.inr k))
      (by simp)).isVecUncorrelated (hw j).1 (hv k).1,
    fun j k hjk ↦ (hind.indepFun (i := Sum.inr (Sum.inl j)) (j := Sum.inr (Sum.inl k))
      (by simp [hjk])).isVecUncorrelated (hw j).1 (hw k).1,
    fun j k hjk ↦ (hind.indepFun (i := Sum.inr (Sum.inr j)) (j := Sum.inr (Sum.inr k))
      (by simp [hjk])).isVecUncorrelated (hv j).1 (hv k).1⟩

private def twoDimCoupledCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1

private lemma posDef_twoDimCoupledCov : twoDimCoupledCov.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [twoDimCoupledCov], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ twoDimCoupledCov *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, twoDimCoupledCov,
      Matrix.of_apply, Fin.isValue]
    norm_num; ring
  rw [hquad]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

private lemma isWellPosed_twoDimCoupledCov :
    IsWellPosedStateSpaceCov twoDimCoupledCov (fun _ ↦ twoDimCoupledCov)
      (fun _ ↦ twoDimCoupledCov) :=
  ⟨posDef_twoDimCoupledCov.posSemidef, fun _ ↦ posDef_twoDimCoupledCov.posSemidef,
    fun _ ↦ posDef_twoDimCoupledCov⟩

private def coupledF : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 2

private def coupledB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

private def coupledG : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

private def coupledH : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 1

private lemma ne_one_of_offDiag_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M 0 1 ≠ 0) :
    M ≠ 1 := fun h1 ↦ h (by simpa using congr_fun (congr_fun h1 0) 1)

/-- Positive witness: on `Fin 2`, there exist well-posed non-diagonal symmetric positive-definite
covariances satisfying `IsWellPosedStateSpaceCov`. -/
theorem exists_isWellPosedStateSpaceCov_fin_two :
    ∃ (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (Θ R : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      P₀ 0 1 ≠ 0 ∧ (∀ k, Θ k 0 1 ≠ 0) ∧ (∀ k, R k 0 1 ≠ 0) ∧
        IsWellPosedStateSpaceCov P₀ Θ R :=
  ⟨twoDimCoupledCov, fun _ ↦ twoDimCoupledCov, fun _ ↦ twoDimCoupledCov,
    by simp [twoDimCoupledCov], fun _ ↦ by simp [twoDimCoupledCov],
    fun _ ↦ by simp [twoDimCoupledCov], isWellPosed_twoDimCoupledCov⟩

/-- Positive witness: on `Fin 2`, there exist well-posed coupled linear state-space parameters with
non-diagonal symmetric positive-definite covariances and coupled non-identity `(F, B, G, H)`
matrices admitting both an `IsGaussianRealization` and an `IsSecondOrderRealization` on a
`[Nontrivial]` probability space. -/
theorem exists_isGaussianRealization_fin_two :
    ∃ (m₀ : Fin 2 → ℝ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (F B G H Θ R : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (u : ℕ → Fin 2 → ℝ)
      (_ : IsWellPosedStateSpaceCov P₀ Θ R) (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (x₀ : Ω → Fin 2 → ℝ) (w v : ℕ → Ω → Fin 2 → ℝ),
      P₀ 0 1 ≠ 0 ∧ (∀ k, Θ k 0 1 ≠ 0) ∧ (∀ k, R k 0 1 ≠ 0) ∧
      (∀ k, F k ≠ 1 ∧ B k ≠ 1 ∧ G k ≠ 1 ∧ H k ≠ 1) ∧
      (∀ k, F k 0 1 ≠ 0 ∧ B k 0 1 ≠ 0 ∧ G k 0 1 ≠ 0 ∧ H k 0 1 ≠ 0) ∧
      IsGaussianRealization m₀ P₀ Θ R P x₀ w v ∧
      IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v ∧
      (∀ k i, MemLp (fun ω ↦ stateTrajectory F B u G x₀ w k ω i) 2 P) ∧
      (∀ k i, MemLp (fun ω ↦ measurementSeq F B u G H x₀ w v k ω i) 2 P) := by
  let m₀ : Fin 2 → ℝ := ![1, -1]
  let u : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, 2]
  let μFam : Unit ⊕ ℕ ⊕ ℕ → Measure (EuclideanSpace ℝ (Fin 2))
    | Sum.inl () => multivariateGaussian (toLp 2 m₀) twoDimCoupledCov
    | Sum.inr (Sum.inl _) => multivariateGaussian 0 twoDimCoupledCov
    | Sum.inr (Sum.inr _) => multivariateGaussian 0 twoDimCoupledCov
  have hμProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟨⟩⟩ | _ | _) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, _, hX_law, hX_ind, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : Unit ⊕ ℕ ⊕ ℕ ↦ EuclideanSpace ℝ (Fin 2)) μFam
  let x₀ : Ω → Fin 2 → ℝ := fun ω ↦ (X (Sum.inl ()) ω).ofLp
  let w : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inl k)) ω).ofLp
  let v : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inr k)) ω).ofLp
  have hGauss : IsGaussianRealization m₀ twoDimCoupledCov (fun _ ↦ twoDimCoupledCov)
      (fun _ ↦ twoDimCoupledCov) P x₀ w v := by
    refine ⟨by simpa [x₀, μFam] using hX_law (Sum.inl ()),
      fun k ↦ by simpa [w, μFam] using hX_law (Sum.inr (Sum.inl k)),
      fun k ↦ by simpa [v, μFam] using hX_law (Sum.inr (Sum.inr k)), ?_⟩
    let g : (idx : Unit ⊕ ℕ ⊕ ℕ) → EuclideanSpace ℝ (Fin 2) →
        ShockSpace (Fin 2) (Fin 2) (Fin 2) idx
      | Sum.inl _ => ofLp | Sum.inr (Sum.inl _) => ofLp | Sum.inr (Sum.inr _) => ofLp
    have hg_meas : ∀ idx, Measurable (g idx) := by
      rintro (_ | _ | _) <;> exact (PiLp.continuous_ofLp 2 _).measurable
    convert hX_ind.comp g hg_meas using 1; ext idx; rcases idx with ⟨⟨⟩⟩ | k | k <;> rfl
  have hR := hGauss.isSecondOrderRealization isWellPosed_twoDimCoupledCov
  have hNontriv : Nontrivial Ω := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨ω₀⟩ := P.nonempty_of_neZero
    have hv0 : v 0 = fun _ ↦ v 0 ω₀ := funext fun ω ↦ congr_arg (v 0) (Subsingleton.elim ω ω₀)
    have h00 := congr_fun (congr_fun (hR.2.2.2.2.2.2.2.2.1 0) 0) 0
    rw [hv0, vecCov_const] at h00; simp [twoDimCoupledCov] at h00
  have hF01 : coupledF 0 1 ≠ 0 := by simp [coupledF]
  have hB01 : coupledB 0 1 ≠ 0 := by simp [coupledB]
  have hG01 : coupledG 0 1 ≠ 0 := by simp [coupledG]
  have hH01 : coupledH 0 1 ≠ 0 := by simp [coupledH]
  exact ⟨m₀, twoDimCoupledCov, fun _ ↦ coupledF, fun _ ↦ coupledB, fun _ ↦ coupledG,
    fun _ ↦ coupledH, fun _ ↦ twoDimCoupledCov, fun _ ↦ twoDimCoupledCov, u,
    isWellPosed_twoDimCoupledCov, Ω, mΩ, hNontriv, P, hP, x₀, w, v,
    by simp [twoDimCoupledCov], fun _ ↦ by simp [twoDimCoupledCov],
    fun _ ↦ by simp [twoDimCoupledCov],
    fun _ ↦ ⟨ne_one_of_offDiag_ne_zero hF01, ne_one_of_offDiag_ne_zero hB01,
      ne_one_of_offDiag_ne_zero hG01, ne_one_of_offDiag_ne_zero hH01⟩,
    fun _ ↦ ⟨hF01, hB01, hG01, hH01⟩, hGauss, hR,
    memLp_stateTrajectory (fun _ ↦ coupledF) (fun _ ↦ coupledB) u (fun _ ↦ coupledG) hR.1 hR.2.1,
    memLp_measurementSeq (fun _ ↦ coupledF) (fun _ ↦ coupledB) u (fun _ ↦ coupledG)
      (fun _ ↦ coupledH) hR.1 hR.2.1 hR.2.2.1⟩

/-- Positive witness: on `Fin 2`, there exist well-posed coupled linear state-space parameters with
non-diagonal symmetric positive-definite covariances and coupled non-identity `(F, B, G, H)`
matrices admitting an `IsSecondOrderRealization` on a `[Nontrivial]` probability space together
with state-noise uncorrelatedness. -/
theorem exists_isSecondOrderRealization_fin_two :
    ∃ (m₀ : Fin 2 → ℝ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (F B G H Θ R : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (u : ℕ → Fin 2 → ℝ)
      (_ : IsWellPosedStateSpaceCov P₀ Θ R) (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (x₀ : Ω → Fin 2 → ℝ) (w v : ℕ → Ω → Fin 2 → ℝ),
      P₀ 0 1 ≠ 0 ∧ (∀ k, Θ k 0 1 ≠ 0) ∧ (∀ k, R k 0 1 ≠ 0) ∧
      (∀ k, F k ≠ 1 ∧ B k ≠ 1 ∧ G k ≠ 1 ∧ H k ≠ 1) ∧
      (∀ k, F k 0 1 ≠ 0 ∧ B k 0 1 ≠ 0 ∧ G k 0 1 ≠ 0 ∧ H k 0 1 ≠ 0) ∧
      IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v ∧
      (∀ k m, k ≤ m → IsVecUncorrelated P (stateTrajectory F B u G x₀ w k) (w m)) ∧
      (∀ k m, IsVecUncorrelated P (stateTrajectory F B u G x₀ w k) (v m)) ∧
      (∀ k i, MemLp (fun ω ↦ measurementSeq F B u G H x₀ w v k ω i) 2 P) := by
  obtain ⟨m₀, P₀, F, B, G, H, Θ, R, u, hCov, Ω, mΩ, hNontriv, P, hP, x₀, w, v,
    hP₀, hΘ, hR01, hNeOne, hOff, _, hSO, _, hMeas⟩ := exists_isGaussianRealization_fin_two
  exact ⟨m₀, P₀, F, B, G, H, Θ, R, u, hCov, Ω, mΩ, hNontriv, P, hP, x₀, w, v,
    hP₀, hΘ, hR01, hNeOne, hOff, hSO,
    fun _ _ hkm ↦ isVecUncorrelated_stateTrajectory_processNoise F B u G hSO hkm,
    isVecUncorrelated_stateTrajectory_measNoise F B u G hSO, hMeas⟩

/-- Negative witness on `Fin 2`: $\mathrm{diag}(-2, 3)$ fails `IsWellPosedStateSpaceCov`. -/
theorem exists_not_isWellPosedStateSpaceCov_fin_two :
    ∃ (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (Θ R : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      ¬ IsWellPosedStateSpaceCov P₀ Θ R := by
  refine ⟨twoDimCoupledCov, fun _ ↦ twoDimCoupledCov, fun _ ↦ Matrix.diagonal ![-2, 3], fun h ↦ ?_⟩
  have hpos := (h.2.2 0).dotProduct_mulVec_pos (x := (![1, 0] : Fin 2 → ℝ))
    (fun h0 ↦ (one_ne_zero (α := ℝ)) (by simpa using congr_fun h0 (0 : Fin 2)))
  simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec] at hpos; linarith

/-- Negative witness on `Fin 2`: non-constant Gaussian shocks failing `IsSecondOrderRealization`. -/
theorem exists_not_isSecondOrderRealization_fin_two :
    ∃ (m₀ : Fin 2 → ℝ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (Θ R : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (_ : IsWellPosedStateSpaceCov P₀ Θ R) (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (x₀ : Ω → Fin 2 → ℝ) (w v : ℕ → Ω → Fin 2 → ℝ),
      ¬ IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v := by
  let Ω := EuclideanSpace ℝ (Fin 2); let P : Measure Ω := multivariateGaussian 0 1
  let x₀ : Ω → Fin 2 → ℝ := fun ω ↦ ω.ofLp
  refine ⟨![1, -1], twoDimCoupledCov, fun _ ↦ twoDimCoupledCov, fun _ ↦ twoDimCoupledCov,
    isWellPosed_twoDimCoupledCov, Ω, inferInstance, inferInstance, P, inferInstance, x₀,
    (fun _ ↦ x₀), (fun _ ↦ x₀), fun h ↦ ?_⟩
  have hIdLaw : HasLaw (fun ω : Ω ↦ toLp 2 (x₀ ω))
      (multivariateGaussian (toLp 2 (0 : Fin 2 → ℝ)) 1) P := by
    simp only [x₀, P, toLp_ofLp]; exact ⟨aemeasurable_id, Measure.map_id⟩
  obtain ⟨_, hmean0, _⟩ :=
    moments_of_hasLaw_multivariateGaussian Matrix.PosDef.one.posSemidef hIdLaw
  have h0 := congr_fun (hmean0.symm.trans h.2.2.2.1) (0 : Fin 2); simp at h0

/-- Negative witness: on `Fin 2`, non-constant Gaussian shocks failing `IsGaussianRealization`. -/
theorem exists_not_isGaussianRealization_fin_two :
    ∃ (m₀ : Fin 2 → ℝ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (Θ R : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (_ : IsWellPosedStateSpaceCov P₀ Θ R) (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (x₀ : Ω → Fin 2 → ℝ) (w v : ℕ → Ω → Fin 2 → ℝ),
      ¬ IsGaussianRealization m₀ P₀ Θ R P x₀ w v := by
  obtain ⟨m₀, P₀, Θ, R, hCov, Ω, mΩ, hNontriv, P, hP, x₀, w, v, hnot⟩ :=
    exists_not_isSecondOrderRealization_fin_two
  exact ⟨m₀, P₀, Θ, R, hCov, Ω, mΩ, hNontriv, P, hP, x₀, w, v,
    fun hG ↦ hnot (hG.isSecondOrderRealization hCov)⟩
end ProbabilityTheory
end TrajectoriesAndRealizations

section TwoStageKalmanRecursion
open Matrix
namespace ProbabilityTheory
variable {nx nu nw nz : Type*} [Fintype nx] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

section CovSequenceDefs
variable (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
  (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
/-- Filtered error-covariance sequence $P_{k|k}$ initialized at $P_{0|0} = \Pi_0$. -/
noncomputable def filteredCov : ℕ → Matrix nx nx ℝ
  | 0 => P₀
  | k + 1 => kalmanMeasUpdateCov (H k) (R k)
      (kalmanTimeUpdateCov (F k) (G k) (Θ k) (filteredCov k))

/-- Definitional recursor form of `filteredCov`. -/
lemma filteredCov_def : filteredCov P₀ F G Θ H R = Nat.rec P₀ fun k Pk ↦
    kalmanMeasUpdateCov (H k) (R k) (kalmanTimeUpdateCov (F k) (G k) (Θ k) Pk) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [filteredCov, ih]

/-- One-step-ahead predicted error-covariance sequence $P_{k+1|k} = \mathcal{T}_k(P_{k|k})$. -/
noncomputable def predictedCov (k : ℕ) : Matrix nx nx ℝ :=
  kalmanTimeUpdateCov (F k) (G k) (Θ k) (filteredCov P₀ F G Θ H R k)

/-- Definitional unfolding of `predictedCov`. -/
lemma predictedCov_def : predictedCov P₀ F G Θ H R =
    fun k ↦ kalmanTimeUpdateCov (F k) (G k) (Θ k) (filteredCov P₀ F G Θ H R k) := rfl

/-- Initial filtered covariance `filteredCov ... 0 = P₀`. -/
@[simp, grind =] lemma filteredCov_zero : filteredCov P₀ F G Θ H R 0 = P₀ := rfl

/-- Evaluation of `predictedCov ... k` as `kalmanTimeUpdateCov` applied to `filteredCov ... k`. -/
@[simp, grind =] lemma predictedCov_apply (k : ℕ) : predictedCov P₀ F G Θ H R k =
    kalmanTimeUpdateCov (F k) (G k) (Θ k) (filteredCov P₀ F G Θ H R k) := rfl

/-- Recursive step `filteredCov ... (k + 1)` via `kalmanMeasUpdateCov` on `predictedCov ... k`. -/
@[simp, grind =] lemma filteredCov_succ (k : ℕ) : filteredCov P₀ F G Θ H R (k + 1) =
    kalmanMeasUpdateCov (H k) (R k) (predictedCov P₀ F G Θ H R k) := rfl

/-- Innovation covariance sequence $R_{e,k} = H_k P_{k+1|k} H_k^\top + R_k$. -/
noncomputable def seqInnovCov (k : ℕ) : Matrix nz nz ℝ :=
  kalmanInnovCov (H k) (R k) (predictedCov P₀ F G Θ H R k)

/-- Definitional unfolding of `seqInnovCov`. -/
lemma seqInnovCov_def : seqInnovCov P₀ F G Θ H R =
    fun k ↦ kalmanInnovCov (H k) (R k) (predictedCov P₀ F G Θ H R k) := rfl

/-- Entry `(i, j)` of `seqInnovCov ... k`. -/
@[simp, grind =] lemma seqInnovCov_apply (k : ℕ) (i j : nz) : seqInnovCov P₀ F G Θ H R k i j =
    kalmanInnovCov (H k) (R k) (predictedCov P₀ F G Θ H R k) i j := rfl

/-- Kalman gain sequence $K_k = P_{k+1|k} H_k^\top R_{e,k}^{-1}$. -/
noncomputable def seqKalmanGain (k : ℕ) : Matrix nx nz ℝ :=
  kalmanFilterGain (H k) (R k) (predictedCov P₀ F G Θ H R k)

/-- Definitional unfolding of `seqKalmanGain`. -/
lemma seqKalmanGain_def : seqKalmanGain P₀ F G Θ H R =
    fun k ↦ kalmanFilterGain (H k) (R k) (predictedCov P₀ F G Θ H R k) := rfl

/-- Entry `(i, j)` of `seqKalmanGain ... k`. -/
@[simp, grind =] lemma seqKalmanGain_apply (k : ℕ) (i : nx) (j : nz) :
    seqKalmanGain P₀ F G Θ H R k i j =
      kalmanFilterGain (H k) (R k) (predictedCov P₀ F G Θ H R k) i j := rfl

/-- One-step forward Riccati recursion for the predicted covariances $P_{k+2|k+1}$. -/
theorem predictedCov_succ_eq_kalmanCovarianceStep (k : ℕ) :
    predictedCov P₀ F G Θ H R (k + 1) = kalmanCovarianceStep (F (k + 1)) (H k)
      (G (k + 1) * Θ (k + 1) * (G (k + 1))ᵀ) (R k) (predictedCov P₀ F G Θ H R k) := by
  rw [predictedCov_apply, filteredCov_succ, kalmanCovarianceStep_eq_timeUpdate_measUpdate]
end CovSequenceDefs

section StateEstimates
variable [Fintype nu] (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
  (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ)
  (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ) (z : ℕ → nz → ℝ)
/-- Filtered state-estimate sequence $\hat{x}_{k|k}(z)$ for measurements $z_k$. -/
noncomputable def filteredState : ℕ → nx → ℝ
  | 0 => m₀
  | k + 1 =>
      let xPred := F k *ᵥ filteredState k + B k *ᵥ u k
      xPred + seqKalmanGain P₀ F G Θ H R k *ᵥ (z k - H k *ᵥ xPred)

/-- Definitional recursor form of `filteredState`. -/
lemma filteredState_def : filteredState m₀ P₀ F B u G Θ H R z = Nat.rec m₀ fun k xk ↦
    let xPred := F k *ᵥ xk + B k *ᵥ u k
    xPred + seqKalmanGain P₀ F G Θ H R k *ᵥ (z k - H k *ᵥ xPred) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [filteredState, ih]

/-- Predicted state-estimate sequence $\hat{x}_{k+1|k}(z) = F_k \hat{x}_{k|k}(z) + B_k u_k$. -/
noncomputable def predictedState (k : ℕ) : nx → ℝ :=
  F k *ᵥ filteredState m₀ P₀ F B u G Θ H R z k + B k *ᵥ u k

/-- Definitional unfolding of `predictedState`. -/
lemma predictedState_def : predictedState m₀ P₀ F B u G Θ H R z =
    fun k ↦ F k *ᵥ filteredState m₀ P₀ F B u G Θ H R z k + B k *ᵥ u k := rfl

/-- Innovation sequence $e_k(z) = z_k - H_k \hat{x}_{k+1|k}(z)$. -/
noncomputable def seqInnovation (k : ℕ) : nz → ℝ :=
  z k - H k *ᵥ predictedState m₀ P₀ F B u G Θ H R z k

/-- Definitional unfolding of `seqInnovation`. -/
lemma seqInnovation_def : seqInnovation m₀ P₀ F B u G Θ H R z =
    fun k ↦ z k - H k *ᵥ predictedState m₀ P₀ F B u G Θ H R z k := rfl

/-- Initial filtered state estimate `filteredState ... 0 = m₀`. -/
@[simp, grind =] lemma filteredState_zero : filteredState m₀ P₀ F B u G Θ H R z 0 = m₀ := rfl

/-- Evaluation of `predictedState ... k` as $F_k \hat{x}_{k|k} + B_k u_k$. -/
@[simp, grind =] lemma predictedState_apply (k : ℕ) : predictedState m₀ P₀ F B u G Θ H R z k =
    F k *ᵥ filteredState m₀ P₀ F B u G Θ H R z k + B k *ᵥ u k := rfl

/-- Evaluation of `seqInnovation ... k` as $z_k - H_k \hat{x}_{k+1|k}$. -/
@[simp, grind =] lemma seqInnovation_apply (k : ℕ) : seqInnovation m₀ P₀ F B u G Θ H R z k =
    z k - H k *ᵥ predictedState m₀ P₀ F B u G Θ H R z k := rfl

/-- Measurement update recursion $\hat{x}_{k+1|k+1} = \hat{x}_{k+1|k} + K_k e_k$. -/
@[simp, grind =] lemma filteredState_succ (k : ℕ) :
    filteredState m₀ P₀ F B u G Θ H R z (k + 1) = predictedState m₀ P₀ F B u G Θ H R z k +
      seqKalmanGain P₀ F G Θ H R k *ᵥ seqInnovation m₀ P₀ F B u G Θ H R z k := rfl
end StateEstimates

/-- Under `IsWellPosedStateSpaceCov`, $P_{k|k} \succeq 0$ for every $k \in \mathbb{N}$. -/
theorem posSemidef_filteredCov {P₀ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (k : ℕ) :
    (filteredCov P₀ F G Θ H R k).PosSemidef := by
  induction k with
  | zero => exact hCov.1
  | succ k ih =>
    rw [filteredCov_succ]
    exact posSemidef_kalmanMeasUpdateCov (H k)
      (posSemidef_kalmanTimeUpdateCov (F k) (G k) ih (hCov.2.1 k)) (hCov.2.2 k)

/-- Under `IsWellPosedStateSpaceCov`, $P_{k+1|k} \succeq 0$ for every $k \in \mathbb{N}$. -/
theorem posSemidef_predictedCov {P₀ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (k : ℕ) :
    (predictedCov P₀ F G Θ H R k).PosSemidef :=
  posSemidef_kalmanTimeUpdateCov (F k) (G k) (posSemidef_filteredCov F G H hCov k) (hCov.2.1 k)

/-- Under `IsWellPosedStateSpaceCov`, $R_{e,k} \succ 0$ for every $k \in \mathbb{N}$. -/
theorem posDef_seqInnovCov {P₀ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (k : ℕ) :
    (seqInnovCov P₀ F G Θ H R k).PosDef := by
  rw [seqInnovCov_def]
  exact posDef_kalmanInnovCov (H k) (posSemidef_predictedCov F G H hCov k) (hCov.2.2 k)

/-- If $P_{k|k} \succ 0$ and $F_k$ is nonsingular (`IsUnit`), then $P_{k+1|k} \succ 0$. -/
theorem posDef_predictedCov_of_isUnit_transition {P₀ : Matrix nx nx ℝ} {F : ℕ → Matrix nx nx ℝ}
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R) {k : ℕ}
    (hPk : (filteredCov P₀ F G Θ H R k).PosDef) (hFk : IsUnit (F k)) :
    (predictedCov P₀ F G Θ H R k).PosDef := by
  have hFdet : (F k).det ≠ 0 := ((F k).isUnit_iff_isUnit_det.mp hFk).ne_zero
  have hFPF : (F k * filteredCov P₀ F G Θ H R k * (F k)ᵀ).PosDef := by
    have hTdet : (F k)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    simpa using hPk.conjTranspose_mul_mul_same (B := (F k)ᵀ)
      (Matrix.mulVec_injective_of_isUnit ((F k)ᵀ.isUnit_iff_isUnit_det.mpr (Ne.isUnit hTdet)))
  exact hFPF.add_posSemidef ((hCov.2.1 k).mul_mul_conjTranspose_same (G k))

/-- Under `IsWellPosedStateSpaceCov`, $G_k \Theta_k G_k^\top \succ 0$ gives $P_{k+1|k} \succ 0$. -/
theorem posDef_predictedCov_of_posDef_noise {P₀ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ)
    {G : ℕ → Matrix nx nw ℝ} {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R) {k : ℕ}
    (hGQG : (G k * Θ k * (G k)ᵀ).PosDef) : (predictedCov P₀ F G Θ H R k).PosDef :=
  hGQG.posSemidef_add ((posSemidef_filteredCov F G H hCov k).mul_mul_conjTranspose_same (F k))

/-- Under `IsWellPosedStateSpaceCov`, if $P_{k+1|k} \succ 0$, then $P_{k+1|k+1} \succ 0$. -/
theorem posDef_filteredCov_succ_of_posDef_predictedCov {P₀ : Matrix nx nx ℝ}
    {F : ℕ → Matrix nx nx ℝ} {G : ℕ → Matrix nx nw ℝ} {Θ : ℕ → Matrix nw nw ℝ}
    {H : ℕ → Matrix nz nx ℝ} {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    {k : ℕ} (hPpred : (predictedCov P₀ F G Θ H R k).PosDef) :
    (filteredCov P₀ F G Θ H R (k + 1)).PosDef := by
  rw [filteredCov_succ]; exact posDef_kalmanMeasUpdateCov_of_posDef (H k) hPpred (hCov.2.2 k)

/-- Under `IsWellPosedStateSpaceCov`, if $P_{k+1|k} \succ 0$, then
$P_{k+1|k+1} = (P_{k+1|k}^{-1} + H_k^\top R_k^{-1} H_k)^{-1}$. -/
theorem filteredCov_succ_eq_inv_precision {P₀ : Matrix nx nx ℝ} {F : ℕ → Matrix nx nx ℝ}
    {G : ℕ → Matrix nx nw ℝ} {Θ : ℕ → Matrix nw nw ℝ} {H : ℕ → Matrix nz nx ℝ}
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R) {k : ℕ}
    (hPpred : (predictedCov P₀ F G Θ H R k).PosDef) : filteredCov P₀ F G Θ H R (k + 1) =
      ((predictedCov P₀ F G Θ H R k)⁻¹ + (H k)ᵀ * (R k)⁻¹ * H k)⁻¹ := by
  rw [filteredCov_succ]; exact kalmanMeasUpdateCov_eq_inv_precision (H k) hPpred (hCov.2.2 k)

/-- Under `IsWellPosedStateSpaceCov`, $K_k = P_{k+1|k+1} H_k^\top R_k^{-1}$ for all $k$. -/
theorem seqKalmanGain_eq_filteredCov_succ_mul_inv {P₀ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (k : ℕ) :
    seqKalmanGain P₀ F G Θ H R k = filteredCov P₀ F G Θ H R (k + 1) * (H k)ᵀ * (R k)⁻¹ := by
  rw [seqKalmanGain_def, filteredCov_succ]
  exact kalmanFilterGain_eq_mul_inv (H k) (posSemidef_predictedCov F G H hCov k) (hCov.2.2 k)
end ProbabilityTheory
end TwoStageKalmanRecursion

