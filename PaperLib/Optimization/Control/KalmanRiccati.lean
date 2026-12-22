module

public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Discrete-Time Kalman Filtering, Riccati Duality, and Schur-Complement LMIs

Foundational theory for the discrete-time Kalman filter error covariance recursion, its exact
transposition duality with discrete-time LQR Riccati equations, the noiseless (`R = 0`) algebraic
Riccati lower bound, and Schur-complement / Woodbury linear matrix inequality (LMI) equivalences
on canonical real `Matrix` carriers:

1. **Kalman filter covariance recursion and LQR duality**: innovation covariance
   `Matrix.kalmanInnovationCov`, Kalman gain `Matrix.kalmanGain`, posterior covariance update
   `Matrix.kalmanCovUpdate`, one-step prior covariance propagation `Matrix.kalmanCovStep`,
   Joseph stabilized form, Loewner monotonicity, and exact duality
   `Matrix.kalmanCovStep F H Q R Sigma = Matrix.riccatiStep Fᵀ Hᵀ Q R Sigma`.
2. **Steady-state Kalman DARE and dissipation upper bound**: `Matrix.IsStabilizingKalmanDARE`,
   `Matrix.kalmanSteadyCov`, existence, uniqueness, and strict positivity under detectability of
   `(F, H)` and stabilizability of `(F, Q^{1/2})`, and the fundamental implication that any
   positive-semidefinite solution to the one-step Riccati dissipation inequality
   `kalmanCovStep F H Q R Sigma ≤ Sigma` upper-bounds `kalmanSteadyCov F H Q R ≤ Sigma`.
3. **Noiseless Kalman DARE (`R = 0`) and universal steady-state lower bound**:
   `Matrix.IsStabilizingNoiselessKalmanDARE`, uniqueness of stabilizing solutions, and the universal
   Loewner lower bound `Sigma0 ≤ SigmaR` comparing any noiseless DARE fixed point against
   any stabilizing noisy steady-state covariance (`R ≥ 0`).
4. **Non-commutative Woodbury matrix-inversion identities and Schur-complement LMIs**:
   exact identities `L⁻¹ - (L + L * Ups * L)⁻¹ = (L + Ups⁻¹)⁻¹` and
   `L⁻¹ - (L + L * Ups * L)⁻¹ = Ups * (1 + L * Ups)⁻¹`, together with exact Schur-complement
   equivalences for both the Riccati dissipation LMI and the single-step covariance lower-bound
   LMI.

## Main declarations

- `Matrix.kalmanInnovationCov`, `Matrix.kalmanGain`, `Matrix.kalmanCovUpdate`,
  `Matrix.kalmanCovStep`, `Matrix.kalmanCovStep_eq_riccatiStep`,
  `Matrix.kalmanCovUpdate_eq_joseph`, `Matrix.posSemidef_kalmanCovUpdate`,
  `Matrix.posSemidef_kalmanCovStep`, `Matrix.posSemidef_kalmanCovStep_sub_kalmanCovStep`.
- `Matrix.IsStabilizingKalmanDARE`, `Matrix.kalmanSteadyCov`,
  `Matrix.isStabilizingKalmanDARE_iff_isStabilizingDARE`, `Matrix.eq_of_isStabilizingKalmanDARE`,
  `Matrix.existsUnique_isStabilizingKalmanDARE`, `Matrix.isStabilizingKalmanDARE_kalmanSteadyCov`,
  `Matrix.posSemidef_sub_of_kalmanCovStep_le`,
  `Matrix.posSemidef_kalmanSteadyCov_sub_of_kalmanCovStep_le`.
- `Matrix.IsStabilizingNoiselessKalmanDARE`,
  `Matrix.posSemidef_sub_noiseless_of_kalmanCovStep_eq`,
  `Matrix.posSemidef_sub_noiseless_of_isStabilizingKalmanDARE`,
  `Matrix.eq_of_isStabilizingNoiselessKalmanDARE`.
- `Matrix.inv_add_inv_eq_inv_sub`, `Matrix.inv_sub_inv_mul_eq`,
  `Matrix.posSemidef_fromBlocks₂₂_iff`, `Matrix.posSemidef_kalmanUtilityLMI_iff`,
  `Matrix.posSemidef_kalmanPrivacyLMI_iff`.

## References

* Niladri Das, Raktim Bhattacharya, *Utility and Privacy in Object Tracking from Video Stream
  using Kalman Filter*, arXiv:2006.08098 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Matrix

section PrivateHelpers

private lemma isSymm_mul_mul_transpose {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    {S : Matrix n n ℝ} (hS : S.IsSymm) : (M * S * Mᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_mul_mul_transpose {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.mul_mul_conjTranspose_same M

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma inv_le_inv_of_posDef_of_posSemidef_sub {p : Type*} [Fintype p] [DecidableEq p]
    {A B : Matrix p p ℝ} (hA : A.PosDef) (hBA : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := posDef_of_posDef_of_posSemidef_sub hA hBA
  have hAinv : A⁻¹.IsSymm := hA.isHermitian.isSymm.inv
  have hBinv : B⁻¹.IsSymm := hB.isHermitian.isSymm.inv
  have hAunit : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hBunit : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB.isUnit
  have h2 : (B⁻¹ * (B - A) * B⁻¹).PosSemidef := by
    simpa [hBinv.eq] using posSemidef_mul_mul_transpose B⁻¹ hBA
  have hAB : A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * A⁻¹ := by
    calc A⁻¹ - B⁻¹ = B⁻¹ * B * A⁻¹ - B⁻¹ * A * A⁻¹ := by
          rw [Matrix.nonsing_inv_mul B hBunit, Matrix.one_mul,
            Matrix.mul_assoc B⁻¹ A A⁻¹, Matrix.mul_nonsing_inv A hAunit, Matrix.mul_one]
      _ = B⁻¹ * (B - A) * A⁻¹ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have hmid : (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹) = B⁻¹ * (B - A) * A⁻¹ - B⁻¹ * (B - A) * B⁻¹ := by
    calc (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹)
        = (B⁻¹ * (B - A) * A⁻¹) * A * (A⁻¹ - B⁻¹) := by rw [hAB]
      _ = B⁻¹ * (B - A) * (A⁻¹ * A) * (A⁻¹ - B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (B - A) * (A⁻¹ - B⁻¹) := by rw [Matrix.nonsing_inv_mul A hAunit, Matrix.mul_one]
      _ = B⁻¹ * (B - A) * A⁻¹ - B⁻¹ * (B - A) * B⁻¹ := by rw [Matrix.mul_sub]
  have hid : A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * B⁻¹ + (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹) := by
    calc A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * A⁻¹ := hAB
      _ = B⁻¹ * (B - A) * B⁻¹ + (B⁻¹ * (B - A) * A⁻¹ - B⁻¹ * (B - A) * B⁻¹) := by abel
      _ = B⁻¹ * (B - A) * B⁻¹ + (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹) := by rw [hmid]
  rw [hid]
  refine h2.add ?_
  simpa [(hAinv.sub hBinv).eq] using posSemidef_mul_mul_transpose (A⁻¹ - B⁻¹) hA.posSemidef

open scoped MatrixOrder Classical in
private lemma mul_transpose_cfc_sqrt_of_posSemidef {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) : CFC.sqrt Q * (CFC.sqrt Q)ᵀ = Q :=
  hQ.sqrt_mul_transpose_sqrt

private lemma kalman_isSchurStable_zero {n : Type*} [Fintype n] [DecidableEq n] :
    (0 : Matrix n n ℝ).IsSchurStable := by
  rw [isSchurStable_iff]
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ, mul_zero]

open scoped MatrixOrder in
private lemma isStabilizable_cfc_sqrt_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    IsStabilizable F (CFC.sqrt Q) := by
  have hfac : CFC.sqrt Q * (CFC.sqrt Q)ᵀ = Q := hQ.posSemidef.sqrt_mul_transpose_sqrt
  have hdet_sq : (CFC.sqrt Q).det * (CFC.sqrt Q).det = Q.det := by
    have h := congrArg Matrix.det hfac
    rwa [det_mul, det_transpose] at h
  have hdet_ne : (CFC.sqrt Q).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_sq
    exact hQ.det_pos.ne' hdet_sq.symm
  rw [isStabilizable_iff]
  refine ⟨(CFC.sqrt Q)⁻¹ * F, ?_⟩
  have hzero : F - CFC.sqrt Q * ((CFC.sqrt Q)⁻¹ * F) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mul, sub_self]
  rw [hzero]
  exact kalman_isSchurStable_zero

private lemma tendsto_pow_mulVec_zero_of_isSchurStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (x : n → ℝ) :
    Tendsto (fun k : ℕ ↦ (A ^ k) *ᵥ x) atTop (𝓝 0) := by
  simpa only [Function.comp_def, zero_mulVec] using
    ((by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M *ᵥ x).tendsto 0).comp
      (isSchurStable_iff.mp hA)

private lemma tendsto_quad_zero_of_tendsto {n : Type*} [Fintype n] {v : ℕ → n → ℝ}
    (hv : Tendsto v atTop (𝓝 0)) (P : Matrix n n ℝ) :
    Tendsto (fun k : ℕ ↦ v k ⬝ᵥ (P *ᵥ v k)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, mulVec_zero, dotProduct_zero] using
    ((by fun_prop : Continuous fun w : n → ℝ ↦ w ⬝ᵥ (P *ᵥ w)).tendsto 0).comp hv

private lemma quad_step_expansion_with_invertible_inner {n p : Type*} [Fintype n] [Fintype p]
    (F : Matrix n n ℝ) (H : Matrix p n ℝ) (R S : Matrix p p ℝ)
    (Sigma : Matrix n n ℝ) (K K0 : Matrix n p ℝ)
    (hSigma : Sigma.IsSymm) (hS : S.IsSymm) (hSdef : S = H * Sigma * Hᵀ + R)
    (hKS : K * S = Sigma * Hᵀ) :
    (F - F * K0 * H) * Sigma * (F - F * K0 * H)ᵀ + F * K0 * R * (F * K0)ᵀ =
      (F - F * K * H) * Sigma * (F - F * K * H)ᵀ + F * K * R * (F * K)ᵀ +
        F * (K0 - K) * S * (K0 - K)ᵀ * Fᵀ := by
  classical
  have hSKT : S * Kᵀ = H * Sigma := by
    have htr := congrArg Matrix.transpose hKS
    rw [Matrix.transpose_mul, hS.eq, Matrix.transpose_mul, transpose_transpose, hSigma.eq] at htr
    exact htr
  have hKHS : K * H * Sigma = Sigma * Hᵀ * Kᵀ := by
    rw [Matrix.mul_assoc, ← hSKT, ← Matrix.mul_assoc, hKS]
  have hinner : ∀ J : Matrix n p ℝ,
      (1 - J * H) * Sigma * (1 - J * H)ᵀ + J * R * Jᵀ =
        Sigma - J * H * Sigma - Sigma * Hᵀ * Jᵀ + J * S * Jᵀ := by
    intro J
    rw [transpose_sub, transpose_one, transpose_mul, hSdef]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    simp_rw [← Matrix.mul_assoc _ H Sigma]
    abel
  have hJ : (1 - K0 * H) * Sigma * (1 - K0 * H)ᵀ + K0 * R * K0ᵀ =
      (1 - K * H) * Sigma * (1 - K * H)ᵀ + K * R * Kᵀ + (K0 - K) * S * (K0 - K)ᵀ := by
    rw [hinner K0, hinner K]
    have hcross : (K0 - K) * S * (K0 - K)ᵀ =
        K0 * S * K0ᵀ - K * S * K0ᵀ - K0 * S * Kᵀ + K * S * Kᵀ := by
      rw [transpose_sub]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hcross, hKS, Matrix.mul_assoc K0 S Kᵀ, hSKT, hKHS, ← Matrix.mul_assoc K0 H Sigma]
    abel
  have hleft : ∀ J : Matrix n p ℝ,
      (F - F * J * H) * Sigma * (F - F * J * H)ᵀ + F * J * R * (F * J)ᵀ =
        F * ((1 - J * H) * Sigma * (1 - J * H)ᵀ + J * R * Jᵀ) * Fᵀ := by
    intro J
    have hFJ : F - F * J * H = F * (1 - J * H) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    rw [hFJ, Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [hleft K0, hleft K, hJ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

private lemma posSemidef_sub_loewnerLim_riccatiIter {n m : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {P_D : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hD : P_D.PosSemidef) (hdiss : (P_D - riccatiStep A B Q R P_D).PosSemidef) :
    (P_D - loewnerLim (riccatiIter A B Q R 0)).PosSemidef := by
  classical
  have hmono : ∀ k, (riccatiIter A B Q R 0 (k + 1) - riccatiIter A B Q R 0 k).PosSemidef :=
    posSemidef_riccatiIter_succ_sub A B hQ hR
  have hbdd : ∀ k, (P_D - riccatiIter A B Q R 0 k).PosSemidef := by
    intro k
    induction k with
    | zero => simpa using hD
    | succ k ih =>
      rw [riccatiIter_succ]
      have hsm := posSemidef_riccatiStep_sub_riccatiStep A B hQ hR
        (posSemidef_riccatiIter A B hQ hR PosSemidef.zero k) ih
      have hdecomp : P_D - riccatiStep A B Q R (riccatiIter A B Q R 0 k) =
          (P_D - riccatiStep A B Q R P_D) +
            (riccatiStep A B Q R P_D - riccatiStep A B Q R (riccatiIter A B Q R 0 k)) := by abel
      rw [hdecomp]
      exact hdiss.add hsm
  exact posSemidef_sub_loewnerLim hmono hbdd

private lemma loewnerLim_riccatiIter_eq_of_isStabilizingDARE_of_factor {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    {PInf : Matrix n n ℝ} (hR : R.PosDef) (hdet : IsDetectable A C)
    (hInf : IsStabilizingDARE A B (Cᵀ * C) R PInf) :
    loewnerLim (riccatiIter A B (Cᵀ * C) R 0) = PInf := by
  classical
  have hstab : IsStabilizable A B :=
    isStabilizable_iff.mpr ⟨lqrGain A B R PInf, (isStabilizingDARE_iff.mp hInf).2.2⟩
  have hCC : (Cᵀ * C).PosSemidef := by
    simpa using posSemidef_mul_mul_transpose Cᵀ PosDef.one.posSemidef
  exact eq_of_isStabilizingDARE hCC hR
    (isStabilizingDARE_loewnerLim_riccatiIter hR hstab hdet) hInf

end PrivateHelpers

/-! ### Real Schur complement helper -/

section SchurComplementReal

variable {m p : Type*} [Finite m] [Fintype p]

/-- Schur complement characterization of positive semidefiniteness for real `2 × 2` block
matrices with positive-definite bottom-right block `D`. -/
theorem posSemidef_fromBlocks₂₂_iff [DecidableEq p] {A : Matrix m m ℝ}
    (B : Matrix m p ℝ) {D : Matrix p p ℝ} (hD : D.PosDef) :
    (fromBlocks A B Bᵀ D).PosSemidef ↔ (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  have := Fintype.ofFinite m
  let _ := hD.isUnit.invertible
  simpa [conjTranspose_eq_transpose_of_trivial] using PosDef.fromBlocks₂₂ A B hD

end SchurComplementReal

/-! ### Discrete-time Kalman filter covariance recursion and LQR duality -/

section KalmanRecursion

variable {n p : Type*} [Fintype n]

/-- The **Kalman innovation covariance**
$S_{\mathrm{innov}}(H, \Sigma, R) = H \Sigma H^\top + R$. -/
def kalmanInnovationCov (H : Matrix p n ℝ) (Sigma : Matrix n n ℝ) (R : Matrix p p ℝ) :
    Matrix p p ℝ :=
  H * Sigma * Hᵀ + R

/-- Definitional formula for `Matrix.kalmanInnovationCov`. -/
theorem kalmanInnovationCov_def (H : Matrix p n ℝ) (Sigma : Matrix n n ℝ) (R : Matrix p p ℝ) :
    kalmanInnovationCov H Sigma R = H * Sigma * Hᵀ + R := rfl

/-- Entrywise evaluation of `Matrix.kalmanInnovationCov`. -/
@[simp, grind =]
lemma kalmanInnovationCov_apply (H : Matrix p n ℝ) (Sigma : Matrix n n ℝ)
    (R : Matrix p p ℝ) (i j : p) :
    kalmanInnovationCov H Sigma R i j = (H * Sigma * Hᵀ + R) i j := rfl

/-- Symmetry of `Matrix.kalmanInnovationCov H Sigma R` when `Sigma` and `R` are symmetric. -/
theorem isSymm_kalmanInnovationCov (H : Matrix p n ℝ) {Sigma : Matrix n n ℝ}
    {R : Matrix p p ℝ} (hSigma : Sigma.IsSymm) (hR : R.IsSymm) :
    (kalmanInnovationCov H Sigma R).IsSymm :=
  (isSymm_mul_mul_transpose H hSigma).add hR

/-- Positive definiteness of `kalmanInnovationCov H Sigma R` when `Sigma ≥ 0` and `R > 0`. -/
theorem posDef_kalmanInnovationCov [Finite p] (H : Matrix p n ℝ) {Sigma : Matrix n n ℝ}
    {R : Matrix p p ℝ} (hSigma : Sigma.PosSemidef) (hR : R.PosDef) :
    (kalmanInnovationCov H Sigma R).PosDef := by
  rw [kalmanInnovationCov_def]
  exact hR.posSemidef_add (posSemidef_mul_mul_transpose H hSigma)

/-- Positive definiteness of `kalmanInnovationCov H Sigma R` when `H * Sigma * Hᵀ > 0` and
`R ≥ 0`. -/
theorem posDef_kalmanInnovationCov_of_posDef_left {H : Matrix p n ℝ}
    {Sigma : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hHS : (H * Sigma * Hᵀ).PosDef) (hR : R.PosSemidef) :
    (kalmanInnovationCov H Sigma R).PosDef := by
  rw [kalmanInnovationCov_def]
  exact hHS.add_posSemidef hR

variable [Fintype p] [DecidableEq p]

/-- The **Kalman filter gain**
$K(H, \Sigma, R) = \Sigma H^\top (H \Sigma H^\top + R)^{-1}$. -/
noncomputable def kalmanGain (H : Matrix p n ℝ) (Sigma : Matrix n n ℝ) (R : Matrix p p ℝ) :
    Matrix n p ℝ :=
  Sigma * Hᵀ * (kalmanInnovationCov H Sigma R)⁻¹

/-- Definitional formula for `Matrix.kalmanGain`. -/
theorem kalmanGain_def (H : Matrix p n ℝ) (Sigma : Matrix n n ℝ) (R : Matrix p p ℝ) :
    kalmanGain H Sigma R = Sigma * Hᵀ * (kalmanInnovationCov H Sigma R)⁻¹ := rfl

/-- Entrywise evaluation of `Matrix.kalmanGain`. -/
@[simp, grind =]
lemma kalmanGain_apply (H : Matrix p n ℝ) (Sigma : Matrix n n ℝ) (R : Matrix p p ℝ)
    (i : n) (j : p) :
    kalmanGain H Sigma R i j = (Sigma * Hᵀ * (kalmanInnovationCov H Sigma R)⁻¹) i j := rfl

/-- Right multiplication `kalmanGain H Sigma R * kalmanInnovationCov H Sigma R = Sigma * Hᵀ`
when the innovation covariance is invertible. -/
theorem kalmanGain_mul_kalmanInnovationCov (H : Matrix p n ℝ) {Sigma : Matrix n n ℝ}
    {R : Matrix p p ℝ} (hS : IsUnit (kalmanInnovationCov H Sigma R)) :
    kalmanGain H Sigma R * kalmanInnovationCov H Sigma R = Sigma * Hᵀ := by
  rw [kalmanGain_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS), Matrix.mul_one]

variable [DecidableEq n]

/-- The **Kalman posterior error covariance update**
$\Sigma^+ = (I - K H) \Sigma$. -/
noncomputable def kalmanCovUpdate (H : Matrix p n ℝ) (Sigma : Matrix n n ℝ)
    (R : Matrix p p ℝ) : Matrix n n ℝ :=
  (1 - kalmanGain H Sigma R * H) * Sigma

/-- Definitional formula for `Matrix.kalmanCovUpdate`. -/
theorem kalmanCovUpdate_def (H : Matrix p n ℝ) (Sigma : Matrix n n ℝ)
    (R : Matrix p p ℝ) :
    kalmanCovUpdate H Sigma R = (1 - kalmanGain H Sigma R * H) * Sigma := rfl

/-- Entrywise evaluation of `Matrix.kalmanCovUpdate`. -/
@[simp, grind =]
lemma kalmanCovUpdate_apply (H : Matrix p n ℝ) (Sigma : Matrix n n ℝ)
    (R : Matrix p p ℝ) (i j : n) :
    kalmanCovUpdate H Sigma R i j =
      (((1 - kalmanGain H Sigma R * H) * Sigma : Matrix n n ℝ) i j) := rfl

/-- Expanded subtraction form
`kalmanCovUpdate H Sigma R = Sigma - Sigma * Hᵀ * (H * Sigma * Hᵀ + R)⁻¹ * H * Sigma`. -/
theorem kalmanCovUpdate_eq_sub (H : Matrix p n ℝ) (Sigma : Matrix n n ℝ)
    (R : Matrix p p ℝ) :
    kalmanCovUpdate H Sigma R =
      Sigma - Sigma * Hᵀ * (kalmanInnovationCov H Sigma R)⁻¹ * H * Sigma := by
  rw [kalmanCovUpdate_def, kalmanGain_def, Matrix.sub_mul, Matrix.one_mul]

/-- Stabilized **Joseph form** of `Matrix.kalmanCovUpdate`:
$(I - K H) \Sigma (I - K H)^\top + K R K^\top$ whenever `kalmanInnovationCov H Sigma R` is
invertible. -/
theorem kalmanCovUpdate_eq_joseph (H : Matrix p n ℝ) {Sigma : Matrix n n ℝ}
    {R : Matrix p p ℝ} (hS : IsUnit (kalmanInnovationCov H Sigma R)) :
    kalmanCovUpdate H Sigma R =
      (1 - kalmanGain H Sigma R * H) * Sigma * (1 - kalmanGain H Sigma R * H)ᵀ +
        kalmanGain H Sigma R * R * (kalmanGain H Sigma R)ᵀ := by
  set K := kalmanGain H Sigma R
  have hKS : K * kalmanInnovationCov H Sigma R = Sigma * Hᵀ :=
    kalmanGain_mul_kalmanInnovationCov H hS
  have hKRK : K * (H * Sigma * Hᵀ + R) * Kᵀ = Sigma * Hᵀ * Kᵀ := by
    calc K * (H * Sigma * Hᵀ + R) * Kᵀ
        = (K * kalmanInnovationCov H Sigma R) * Kᵀ := rfl
      _ = Sigma * Hᵀ * Kᵀ := by rw [hKS]
  have htr : (1 - K * H)ᵀ = 1 - Hᵀ * Kᵀ := by
    rw [transpose_sub, transpose_one, transpose_mul]
  calc kalmanCovUpdate H Sigma R
      = (1 - K * H) * Sigma := rfl
    _ = (1 - K * H) * Sigma - Sigma * Hᵀ * Kᵀ + K * (H * Sigma * Hᵀ + R) * Kᵀ := by
          rw [hKRK]
          abel
    _ = (1 - K * H) * Sigma - Sigma * Hᵀ * Kᵀ +
          (K * (H * Sigma * Hᵀ) * Kᵀ + K * R * Kᵀ) := by
          simp only [Matrix.mul_add, Matrix.add_mul]
    _ = (1 - K * H) * Sigma - (Sigma * Hᵀ * Kᵀ - K * (H * Sigma * Hᵀ) * Kᵀ) + K * R * Kᵀ := by
          abel
    _ = (1 - K * H) * Sigma - (1 - K * H) * Sigma * (Hᵀ * Kᵀ) + K * R * Kᵀ := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
    _ = (1 - K * H) * Sigma * (1 - Hᵀ * Kᵀ) + K * R * Kᵀ := by
          rw [Matrix.mul_sub, Matrix.mul_one]
    _ = (1 - K * H) * Sigma * (1 - K * H)ᵀ + K * R * Kᵀ := by
          rw [htr]

/-- When `Sigma ≥ 0` and `R > 0`, `kalmanCovUpdate H Sigma R` is positive semidefinite. -/
theorem posSemidef_kalmanCovUpdate (H : Matrix p n ℝ) {Sigma : Matrix n n ℝ}
    {R : Matrix p p ℝ} (hSigma : Sigma.PosSemidef) (hR : R.PosDef) :
    (kalmanCovUpdate H Sigma R).PosSemidef := by
  have hS : IsUnit (kalmanInnovationCov H Sigma R) :=
    (posDef_kalmanInnovationCov H hSigma hR).isUnit
  rw [kalmanCovUpdate_eq_joseph H hS]
  exact (posSemidef_mul_mul_transpose _ hSigma).add
    (posSemidef_mul_mul_transpose _ hR.posSemidef)

/-- One-step **Kalman prior error covariance propagation**
$\mathcal{K}_{F, H, Q, R}(\Sigma) = F (I - K H) \Sigma F^\top + Q$. -/
noncomputable def kalmanCovStep (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (Sigma : Matrix n n ℝ) : Matrix n n ℝ :=
  F * kalmanCovUpdate H Sigma R * Fᵀ + Q

/-- Definitional formula for `Matrix.kalmanCovStep`. -/
theorem kalmanCovStep_def (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (Sigma : Matrix n n ℝ) :
    kalmanCovStep F H Q R Sigma = F * kalmanCovUpdate H Sigma R * Fᵀ + Q := rfl

/-- Entrywise evaluation of `Matrix.kalmanCovStep`. -/
@[simp, grind =]
lemma kalmanCovStep_apply (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (Sigma : Matrix n n ℝ) (i j : n) :
    kalmanCovStep F H Q R Sigma i j = (F * kalmanCovUpdate H Sigma R * Fᵀ + Q) i j := rfl

/-- **Exact Kalman–LQR Riccati transposition duality**: for all matrices `F, H, Q, R, Sigma`,
`kalmanCovStep F H Q R Sigma = riccatiStep Fᵀ Hᵀ Q R Sigma`. -/
theorem kalmanCovStep_eq_riccatiStep (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (Sigma : Matrix n n ℝ) :
    kalmanCovStep F H Q R Sigma = riccatiStep Fᵀ Hᵀ Q R Sigma := by
  rw [kalmanCovStep_def, kalmanCovUpdate_eq_sub, riccatiStep_def, lqrControlHessian_def,
    kalmanInnovationCov_def, transpose_transpose, transpose_transpose,
    add_comm (H * Sigma * Hᵀ) R]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- **Joseph representation of `Matrix.kalmanCovStep`**: whenever
`kalmanInnovationCov H Sigma R` is invertible, `kalmanCovStep F H Q R Sigma` equals
`(F - F * K * H) * Sigma * (F - F * K * H)ᵀ + F * K * R * (F * K)ᵀ + Q`. -/
theorem kalmanCovStep_eq_joseph (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) {R : Matrix p p ℝ} {Sigma : Matrix n n ℝ}
    (hS : IsUnit (kalmanInnovationCov H Sigma R)) :
    kalmanCovStep F H Q R Sigma =
      (F - F * kalmanGain H Sigma R * H) * Sigma * (F - F * kalmanGain H Sigma R * H)ᵀ +
        F * kalmanGain H Sigma R * R * (F * kalmanGain H Sigma R)ᵀ + Q := by
  rw [kalmanCovStep_def, kalmanCovUpdate_eq_joseph H hS]
  have hFK : F - F * kalmanGain H Sigma R * H = F * (1 - kalmanGain H Sigma R * H) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  rw [hFK, Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Symmetry preservation of `Matrix.kalmanCovStep`. -/
theorem isSymm_kalmanCovStep (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    {Q : Matrix n n ℝ} {R : Matrix p p ℝ} {Sigma : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hSigma : Sigma.IsSymm) :
    (kalmanCovStep F H Q R Sigma).IsSymm := by
  rw [kalmanCovStep_eq_riccatiStep]
  exact isSymm_riccatiStep Fᵀ Hᵀ hQ hR hSigma

/-- Positive semidefiniteness of `kalmanCovStep F H Q R Sigma` when
`Q ≥ 0`, `R > 0`, and `Sigma ≥ 0`. -/
theorem posSemidef_kalmanCovStep (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    {Q : Matrix n n ℝ} {R : Matrix p p ℝ} {Sigma : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hSigma : Sigma.PosSemidef) :
    (kalmanCovStep F H Q R Sigma).PosSemidef := by
  rw [kalmanCovStep_eq_riccatiStep]
  exact posSemidef_riccatiStep Fᵀ Hᵀ hQ hR hSigma

/-- **Loewner monotonicity of the Kalman covariance step** in `Sigma`:
if `0 ≤ Sigma₁ ≤ Sigma₂` and `Q ≥ 0, R > 0`, then
`kalmanCovStep F H Q R Sigma₁ ≤ kalmanCovStep F H Q R Sigma₂`. -/
theorem posSemidef_kalmanCovStep_sub_kalmanCovStep (F : Matrix n n ℝ)
    (H : Matrix p n ℝ) {Q : Matrix n n ℝ} {R : Matrix p p ℝ} {Sigma₁ Sigma₂ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hS₁ : Sigma₁.PosSemidef)
    (hS₂₁ : (Sigma₂ - Sigma₁).PosSemidef) :
    (kalmanCovStep F H Q R Sigma₂ - kalmanCovStep F H Q R Sigma₁).PosSemidef := by
  rw [kalmanCovStep_eq_riccatiStep, kalmanCovStep_eq_riccatiStep]
  exact posSemidef_riccatiStep_sub_riccatiStep Fᵀ Hᵀ hQ hR hS₁ hS₂₁

/-- **Loewner monotonicity of the Kalman covariance step in sensor noise `R`**:
if `Sigma ≥ 0`, `R₁ > 0`, and `R₁ ≤ R₂`, then
`kalmanCovStep F H Q R₁ Sigma ≤ kalmanCovStep F H Q R₂ Sigma`. -/
theorem posSemidef_kalmanCovStep_sub_of_noise_le (F : Matrix n n ℝ)
    (H : Matrix p n ℝ) (Q : Matrix n n ℝ) {R₁ R₂ : Matrix p p ℝ} {Sigma : Matrix n n ℝ}
    (hSigma : Sigma.PosSemidef) (hR₁ : R₁.PosDef) (hR₂₁ : (R₂ - R₁).PosSemidef) :
    (kalmanCovStep F H Q R₂ Sigma - kalmanCovStep F H Q R₁ Sigma).PosSemidef := by
  have hS₁ : (kalmanInnovationCov H Sigma R₁).PosDef :=
    posDef_kalmanInnovationCov H hSigma hR₁
  have hSdiff : (kalmanInnovationCov H Sigma R₂ - kalmanInnovationCov H Sigma R₁).PosSemidef := by
    rw [kalmanInnovationCov_def, kalmanInnovationCov_def]
    have heq : H * Sigma * Hᵀ + R₂ - (H * Sigma * Hᵀ + R₁) = R₂ - R₁ := by abel
    rwa [heq]
  have hinv : ((kalmanInnovationCov H Sigma R₁)⁻¹ -
      (kalmanInnovationCov H Sigma R₂)⁻¹).PosSemidef :=
    inv_le_inv_of_posDef_of_posSemidef_sub hS₁ hSdiff
  have hdiff : kalmanCovStep F H Q R₂ Sigma - kalmanCovStep F H Q R₁ Sigma =
      (F * Sigma * Hᵀ) *
        ((kalmanInnovationCov H Sigma R₁)⁻¹ - (kalmanInnovationCov H Sigma R₂)⁻¹) *
        (F * Sigma * Hᵀ)ᵀ := by
    rw [kalmanCovStep_def, kalmanCovStep_def, kalmanCovUpdate_eq_sub, kalmanCovUpdate_eq_sub]
    have htr : (F * Sigma * Hᵀ)ᵀ = H * Sigma * Fᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
        hSigma.isHermitian.isSymm.eq, Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hdiff]
  exact posSemidef_mul_mul_transpose (F * Sigma * Hᵀ) hinv

end KalmanRecursion

/-! ### Steady-state Kalman DARE and Riccati dissipation bound -/

section KalmanDARE

section SteadyCovDef

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]

/-- Canonical steady-state prior error covariance for the Kalman filter on `(F, H, Q, R)`, defined
as the Loewner limit of zero-initialized dual Riccati value iteration
`loewnerLim (riccatiIter Fᵀ Hᵀ Q R 0)`. -/
noncomputable def kalmanSteadyCov (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix p p ℝ) : Matrix n n ℝ :=
  loewnerLim (riccatiIter Fᵀ Hᵀ Q R 0)

/-- Definitional formula for `Matrix.kalmanSteadyCov`. -/
theorem kalmanSteadyCov_def (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix p p ℝ) :
    kalmanSteadyCov F H Q R = loewnerLim (riccatiIter Fᵀ Hᵀ Q R 0) := rfl

end SteadyCovDef

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- A matrix `Sigma : Matrix n n ℝ` is a **stabilizing steady-state Kalman DARE solution** for
`(F, H, Q, R)` if `Sigma.PosSemidef`, `kalmanCovStep F H Q R Sigma = Sigma`, and the closed-loop
predictor matrix `F - F * kalmanGain H Sigma R * H` is Schur stable. -/
def IsStabilizingKalmanDARE (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix p p ℝ) (Sigma : Matrix n n ℝ) : Prop :=
  Sigma.PosSemidef ∧ kalmanCovStep F H Q R Sigma = Sigma ∧
    (F - F * kalmanGain H Sigma R * H).IsSchurStable

/-- Definitional unfolding of `Matrix.IsStabilizingKalmanDARE`. -/
theorem isStabilizingKalmanDARE_def (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix p p ℝ) (Sigma : Matrix n n ℝ) :
    IsStabilizingKalmanDARE F H Q R Sigma =
      (Sigma.PosSemidef ∧ kalmanCovStep F H Q R Sigma = Sigma ∧
        (F - F * kalmanGain H Sigma R * H).IsSchurStable) := rfl

/-- Characterization of `Matrix.IsStabilizingKalmanDARE`. -/
@[simp, grind =]
lemma isStabilizingKalmanDARE_iff {F : Matrix n n ℝ} {H : Matrix p n ℝ} {Q : Matrix n n ℝ}
    {R : Matrix p p ℝ} {Sigma : Matrix n n ℝ} :
    IsStabilizingKalmanDARE F H Q R Sigma ↔
      Sigma.PosSemidef ∧ kalmanCovStep F H Q R Sigma = Sigma ∧
        (F - F * kalmanGain H Sigma R * H).IsSchurStable := Iff.rfl

/-- Exact transpose duality between `Matrix.IsStabilizingKalmanDARE` and
`Matrix.IsStabilizingDARE`: when `R` is symmetric,
`IsStabilizingKalmanDARE F H Q R Sigma ↔ IsStabilizingDARE Fᵀ Hᵀ Q R Sigma`. -/
theorem isStabilizingKalmanDARE_iff_isStabilizingDARE {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix p p ℝ} {Sigma : Matrix n n ℝ} (hR : R.IsSymm) :
    IsStabilizingKalmanDARE F H Q R Sigma ↔ IsStabilizingDARE Fᵀ Hᵀ Q R Sigma := by
  rw [isStabilizingKalmanDARE_iff, isStabilizingDARE_iff, kalmanCovStep_eq_riccatiStep]
  refine and_congr_right fun hSigma ↦ and_congr_right fun _ ↦ ?_
  have hcl : (Fᵀ - Hᵀ * lqrGain Fᵀ Hᵀ R Sigma)ᵀ = F - F * kalmanGain H Sigma R * H := by
    have hSsymm : (kalmanInnovationCov H Sigma R)⁻¹.IsSymm :=
      (isSymm_kalmanInnovationCov H hSigma.isHermitian.isSymm hR).inv
    rw [kalmanInnovationCov_def] at hSsymm
    rw [transpose_sub, transpose_transpose, Matrix.transpose_mul, transpose_transpose,
      lqrGain_def, lqrControlHessian_def]
    simp only [Matrix.transpose_mul, transpose_transpose]
    rw [hSigma.isHermitian.isSymm.eq, kalmanGain_def, kalmanInnovationCov_def,
      add_comm R (H * Sigma * Hᵀ), hSsymm.eq]
    simp only [Matrix.mul_assoc]
  rw [← hcl, isSchurStable_transpose_iff]

/-- Uniqueness of the stabilizing Kalman DARE solution for `Q ≥ 0` and `R > 0`. -/
theorem eq_of_isStabilizingKalmanDARE {F : Matrix n n ℝ} {H : Matrix p n ℝ} {Q : Matrix n n ℝ}
    {R : Matrix p p ℝ} {Sigma₁ Sigma₂ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (h₁ : IsStabilizingKalmanDARE F H Q R Sigma₁)
    (h₂ : IsStabilizingKalmanDARE F H Q R Sigma₂) : Sigma₁ = Sigma₂ := by
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  exact eq_of_isStabilizingDARE hQ hR
    ((isStabilizingKalmanDARE_iff_isStabilizingDARE hRsymm).mp h₁)
    ((isStabilizingKalmanDARE_iff_isStabilizingDARE hRsymm).mp h₂)

/-- Under `R > 0`, detectability of `(F, H)`, and stabilizability of `(F, G)` for a factor `G`
with `Q = G * Gᵀ`, `kalmanSteadyCov F H Q R` is the unique stabilizing Kalman DARE solution. -/
theorem isStabilizingKalmanDARE_kalmanSteadyCov_of_factor [Fintype m]
    {F : Matrix n n ℝ} {H : Matrix p n ℝ} {G : Matrix n m ℝ} {R : Matrix p p ℝ}
    (hR : R.PosDef) (hdet : IsDetectable F H) (hstab : IsStabilizable F G) :
    IsStabilizingKalmanDARE F H (G * Gᵀ) R (kalmanSteadyCov F H (G * Gᵀ) R) := by
  rw [isStabilizingKalmanDARE_iff_isStabilizingDARE hR.isHermitian.isSymm, kalmanSteadyCov_def]
  have hGG : G * Gᵀ = (Gᵀ)ᵀ * Gᵀ := by rw [transpose_transpose]
  rw [hGG]
  exact isStabilizingDARE_loewnerLim_riccatiIter hR
    (isDetectable_iff_isStabilizable_transpose.mp hdet)
    (isStabilizable_iff_isDetectable_transpose.mp hstab)

/-- Existence and uniqueness of the stabilizing steady-state Kalman DARE solution under
`R > 0`, detectability of `(F, H)`, and stabilizability of `(F, G)` for `Q = G * Gᵀ`. -/
theorem existsUnique_isStabilizingKalmanDARE_of_factor [Fintype m]
    {F : Matrix n n ℝ} {H : Matrix p n ℝ} {G : Matrix n m ℝ} {R : Matrix p p ℝ}
    (hR : R.PosDef) (hdet : IsDetectable F H) (hstab : IsStabilizable F G) :
    ∃! Sigma : Matrix n n ℝ, IsStabilizingKalmanDARE F H (G * Gᵀ) R Sigma := by
  classical
  have hQ : (G * Gᵀ).PosSemidef := by
    simpa using posSemidef_mul_mul_transpose G PosDef.one.posSemidef
  exact ⟨kalmanSteadyCov F H (G * Gᵀ) R,
    isStabilizingKalmanDARE_kalmanSteadyCov_of_factor hR hdet hstab,
    fun _ hS ↦ eq_of_isStabilizingKalmanDARE hQ hR hS
      (isStabilizingKalmanDARE_kalmanSteadyCov_of_factor hR hdet hstab)⟩

open scoped MatrixOrder in
/-- Under `Q ≥ 0`, `R > 0`, detectability of `(F, H)`, and stabilizability of `(F, CFC.sqrt Q)`,
`kalmanSteadyCov F H Q R` is a stabilizing Kalman DARE solution. -/
theorem isStabilizingKalmanDARE_kalmanSteadyCov {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix p p ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hdet : IsDetectable F H) (hstab : IsStabilizable F (CFC.sqrt Q)) :
    IsStabilizingKalmanDARE F H Q R (kalmanSteadyCov F H Q R) := by
  obtain ⟨G, hG⟩ : ∃ G, G = CFC.sqrt Q := ⟨_, rfl⟩
  have hfac : G * Gᵀ = Q := hG ▸ mul_transpose_cfc_sqrt_of_posSemidef hQ
  have hres := isStabilizingKalmanDARE_kalmanSteadyCov_of_factor hR hdet (hG ▸ hstab)
  rwa [hfac] at hres

open scoped MatrixOrder in
/-- Existence and uniqueness of the stabilizing steady-state Kalman DARE solution under
`Q ≥ 0`, `R > 0`, detectability of `(F, H)`, and stabilizability of `(F, CFC.sqrt Q)`. -/
theorem existsUnique_isStabilizingKalmanDARE {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix p p ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hdet : IsDetectable F H) (hstab : IsStabilizable F (CFC.sqrt Q)) :
    ∃! Sigma : Matrix n n ℝ, IsStabilizingKalmanDARE F H Q R Sigma :=
  ⟨kalmanSteadyCov F H Q R,
    isStabilizingKalmanDARE_kalmanSteadyCov hQ hR hdet hstab,
    fun _ hS ↦ eq_of_isStabilizingKalmanDARE hQ hR hS
      (isStabilizingKalmanDARE_kalmanSteadyCov hQ hR hdet hstab)⟩

/-- Any stabilizing Kalman DARE solution `Sigma` is strictly positive definite when `Q > 0`. -/
theorem posDef_of_isStabilizingKalmanDARE {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix p p ℝ} {Sigma : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hSigma : IsStabilizingKalmanDARE F H Q R Sigma) :
    Sigma.PosDef := by
  obtain ⟨hSigma_psd, hdare, -⟩ := isStabilizingKalmanDARE_iff.mp hSigma
  have hstep : Sigma = kalmanCovStep F H Q R Sigma := hdare.symm
  have hsub : (Sigma - Q).PosSemidef := by
    rw [kalmanCovStep_def] at hstep
    have heq : Sigma - Q = F * kalmanCovUpdate H Sigma R * Fᵀ := by
      conv_lhs => rw [hstep]
      rw [add_sub_cancel_right]
    rw [heq]
    exact posSemidef_mul_mul_transpose F (posSemidef_kalmanCovUpdate H hSigma_psd hR)
  exact posDef_of_posDef_of_posSemidef_sub hQ hsub

/-- **Fundamental Riccati dissipation bound** (factor form): if `R > 0`, `(F, G)` is stabilizable
with `Q = G * Gᵀ`, `SigmaInf` is a stabilizing Kalman DARE solution for `(F, H, Q, R)`, and
`SigmaD ≥ 0` satisfies `kalmanCovStep F H Q R SigmaD ≤ SigmaD`, then `SigmaInf ≤ SigmaD`. -/
theorem posSemidef_sub_of_kalmanCovStep_le_of_factor [Fintype m]
    {F : Matrix n n ℝ} {H : Matrix p n ℝ} {G : Matrix n m ℝ} {R : Matrix p p ℝ}
    {SigmaInf SigmaD : Matrix n n ℝ} (hR : R.PosDef) (hstab : IsStabilizable F G)
    (hInf : IsStabilizingKalmanDARE F H (G * Gᵀ) R SigmaInf)
    (hD : SigmaD.PosSemidef)
    (hdiss : (SigmaD - kalmanCovStep F H (G * Gᵀ) R SigmaD).PosSemidef) :
    (SigmaD - SigmaInf).PosSemidef := by
  classical
  have hQ : (G * Gᵀ).PosSemidef := by
    simpa using posSemidef_mul_mul_transpose G PosDef.one.posSemidef
  have hInfDARE : IsStabilizingDARE Fᵀ Hᵀ (G * Gᵀ) R SigmaInf :=
    (isStabilizingKalmanDARE_iff_isStabilizingDARE hR.isHermitian.isSymm).mp hInf
  have hdiss' : (SigmaD - riccatiStep Fᵀ Hᵀ (G * Gᵀ) R SigmaD).PosSemidef := by
    rwa [← kalmanCovStep_eq_riccatiStep]
  have hsubLim := posSemidef_sub_loewnerLim_riccatiIter hQ hR hD hdiss'
  have hGG : G * Gᵀ = (Gᵀ)ᵀ * Gᵀ := by rw [transpose_transpose]
  rw [hGG] at hsubLim hInfDARE
  rwa [loewnerLim_riccatiIter_eq_of_isStabilizingDARE_of_factor hR
    (isStabilizable_iff_isDetectable_transpose.mp hstab) hInfDARE] at hsubLim

open scoped MatrixOrder in
/-- **Fundamental Riccati dissipation bound**: if `Q ≥ 0`, `R > 0`, `(F, CFC.sqrt Q)` is
stabilizable, `SigmaInf` is a stabilizing Kalman DARE solution for `(F, H, Q, R)`, and
`SigmaD ≥ 0` satisfies the one-step Riccati dissipation inequality
`kalmanCovStep F H Q R SigmaD ≤ SigmaD`, then `SigmaInf ≤ SigmaD`. -/
theorem posSemidef_sub_of_kalmanCovStep_le {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix p p ℝ} {SigmaInf SigmaD : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : IsStabilizable F (CFC.sqrt Q))
    (hInf : IsStabilizingKalmanDARE F H Q R SigmaInf)
    (hD : SigmaD.PosSemidef) (hdiss : (SigmaD - kalmanCovStep F H Q R SigmaD).PosSemidef) :
    (SigmaD - SigmaInf).PosSemidef := by
  obtain ⟨G, hG⟩ : ∃ G, G = CFC.sqrt Q := ⟨_, rfl⟩
  have hfac : G * Gᵀ = Q := hG ▸ mul_transpose_cfc_sqrt_of_posSemidef hQ
  rw [← hfac] at hInf hdiss
  exact posSemidef_sub_of_kalmanCovStep_le_of_factor hR (hG ▸ hstab) hInf hD hdiss

/-- Strict-process-noise (`Q > 0`) specialization of `Matrix.posSemidef_sub_of_kalmanCovStep_le`,
where stabilizability of `(F, CFC.sqrt Q)` holds automatically. -/
theorem posSemidef_sub_of_kalmanCovStep_le_of_posDef {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix p p ℝ} {SigmaInf SigmaD : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (hInf : IsStabilizingKalmanDARE F H Q R SigmaInf)
    (hD : SigmaD.PosSemidef) (hdiss : (SigmaD - kalmanCovStep F H Q R SigmaD).PosSemidef) :
    (SigmaD - SigmaInf).PosSemidef :=
  posSemidef_sub_of_kalmanCovStep_le hQ.posSemidef hR
    (isStabilizable_cfc_sqrt_of_posDef F hQ) hInf hD hdiss

/-- Factor form of `Matrix.posSemidef_sub_of_kalmanCovStep_le` for `kalmanSteadyCov`:
under `R > 0`, detectability of `(F, H)`, and stabilizability of `(F, G)` with `Q = G * Gᵀ`,
any `SigmaD ≥ 0` with `kalmanCovStep F H (G * Gᵀ) R SigmaD ≤ SigmaD` satisfies
`kalmanSteadyCov F H (G * Gᵀ) R ≤ SigmaD`. -/
theorem posSemidef_kalmanSteadyCov_sub_of_kalmanCovStep_le_of_factor [Fintype m]
    {F : Matrix n n ℝ} {H : Matrix p n ℝ} {G : Matrix n m ℝ} {R : Matrix p p ℝ}
    {SigmaD : Matrix n n ℝ} (hR : R.PosDef) (hdet : IsDetectable F H)
    (hstab : IsStabilizable F G) (hD : SigmaD.PosSemidef)
    (hdiss : (SigmaD - kalmanCovStep F H (G * Gᵀ) R SigmaD).PosSemidef) :
    (SigmaD - kalmanSteadyCov F H (G * Gᵀ) R).PosSemidef :=
  posSemidef_sub_of_kalmanCovStep_le_of_factor hR hstab
    (isStabilizingKalmanDARE_kalmanSteadyCov_of_factor hR hdet hstab) hD hdiss

open scoped MatrixOrder in
/-- Corollary of `Matrix.posSemidef_sub_of_kalmanCovStep_le` for the canonical steady-state
covariance `kalmanSteadyCov F H Q R`: under `Q ≥ 0`, `R > 0`, detectability of `(F, H)`, and
stabilizability of `(F, CFC.sqrt Q)`, any `SigmaD ≥ 0` with `kalmanCovStep F H Q R SigmaD ≤ SigmaD`
satisfies `kalmanSteadyCov F H Q R ≤ SigmaD`. -/
theorem posSemidef_kalmanSteadyCov_sub_of_kalmanCovStep_le {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix p p ℝ} {SigmaD : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hdet : IsDetectable F H)
    (hstab : IsStabilizable F (CFC.sqrt Q)) (hD : SigmaD.PosSemidef)
    (hdiss : (SigmaD - kalmanCovStep F H Q R SigmaD).PosSemidef) :
    (SigmaD - kalmanSteadyCov F H Q R).PosSemidef :=
  posSemidef_sub_of_kalmanCovStep_le hQ hR hstab
    (isStabilizingKalmanDARE_kalmanSteadyCov hQ hR hdet hstab) hD hdiss

end KalmanDARE

/-! ### Noiseless Kalman DARE (`R = 0`) and universal steady-state lower bound -/

section NoiselessKalmanDARE

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- A matrix `Sigma : Matrix n n ℝ` is a **stabilizing noiseless Kalman DARE solution** (`R = 0`)
for `(F, H, Q)` if `Sigma.PosSemidef`, `H * Sigma * Hᵀ` is positive definite,
`kalmanCovStep F H Q 0 Sigma = Sigma`, and the noiseless closed-loop predictor
`F - F * kalmanGain H Sigma 0 * H` is Schur stable. -/
def IsStabilizingNoiselessKalmanDARE (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (Sigma : Matrix n n ℝ) : Prop :=
  Sigma.PosSemidef ∧ (H * Sigma * Hᵀ).PosDef ∧ kalmanCovStep F H Q 0 Sigma = Sigma ∧
    (F - F * kalmanGain H Sigma 0 * H).IsSchurStable

/-- Definitional unfolding of `Matrix.IsStabilizingNoiselessKalmanDARE`. -/
theorem isStabilizingNoiselessKalmanDARE_def (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (Sigma : Matrix n n ℝ) :
    IsStabilizingNoiselessKalmanDARE F H Q Sigma =
      (Sigma.PosSemidef ∧ (H * Sigma * Hᵀ).PosDef ∧ kalmanCovStep F H Q 0 Sigma = Sigma ∧
        (F - F * kalmanGain H Sigma 0 * H).IsSchurStable) := rfl

/-- Characterization of `Matrix.IsStabilizingNoiselessKalmanDARE`. -/
@[simp, grind =]
lemma isStabilizingNoiselessKalmanDARE_iff {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q : Matrix n n ℝ} {Sigma : Matrix n n ℝ} :
    IsStabilizingNoiselessKalmanDARE F H Q Sigma ↔
      Sigma.PosSemidef ∧ (H * Sigma * Hᵀ).PosDef ∧ kalmanCovStep F H Q 0 Sigma = Sigma ∧
        (F - F * kalmanGain H Sigma 0 * H).IsSchurStable := Iff.rfl

/-- **Universal steady-state covariance lower bound**: if `Sigma0 ≥ 0` solves the noiseless
Kalman DARE `kalmanCovStep F H Q 0 Sigma0 = Sigma0` with `H * Sigma0 * Hᵀ > 0`, and `SigmaR ≥ 0`
is a stabilizing Kalman DARE solution for any noise `R ≥ 0` (`kalmanCovStep F H Q R SigmaR = SigmaR`
with `H * SigmaR * Hᵀ + R > 0` and Schur-stable closed-loop predictor
`F - F * kalmanGain H SigmaR R * H`), then `Sigma0 ≤ SigmaR`
(i.e. `(SigmaR - Sigma0).PosSemidef`). -/
theorem posSemidef_sub_noiseless_of_kalmanCovStep_eq {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix p p ℝ} {Sigma0 SigmaR : Matrix n n ℝ}
    (h0_psd : Sigma0.PosSemidef) (hHS0 : (H * Sigma0 * Hᵀ).PosDef)
    (hdare0 : kalmanCovStep F H Q 0 Sigma0 = Sigma0)
    (hR : R.PosSemidef) (hSigmaR : SigmaR.PosSemidef)
    (hSR_pos : (H * SigmaR * Hᵀ + R).PosDef)
    (hdareR : kalmanCovStep F H Q R SigmaR = SigmaR)
    (hstabR : (F - F * kalmanGain H SigmaR R * H).IsSchurStable) :
    (SigmaR - Sigma0).PosSemidef := by
  have h0_symm : Sigma0.IsSymm := h0_psd.isHermitian.isSymm
  have hSR_symm : SigmaR.IsSymm := hSigmaR.isHermitian.isSymm
  have hS0_unit : IsUnit (kalmanInnovationCov H Sigma0 0) := by
    simpa [kalmanInnovationCov_def] using hHS0.isUnit
  have hSR_unit : IsUnit (kalmanInnovationCov H SigmaR R) := by
    simpa [kalmanInnovationCov_def] using hSR_pos.isUnit
  set K0 := kalmanGain H Sigma0 0
  set KR := kalmanGain H SigmaR R
  set FR := F - F * KR * H
  set S0 := kalmanInnovationCov H Sigma0 0
  set E := F * KR * R * (F * KR)ᵀ + F * (KR - K0) * S0 * (KR - K0)ᵀ * Fᵀ
  have hj0 := kalmanCovStep_eq_joseph F H Q hS0_unit
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero] at hj0
  have hdare0' : (F - F * K0 * H) * Sigma0 * (F - F * K0 * H)ᵀ + Q = Sigma0 :=
    hj0.symm.trans hdare0
  have hjR := kalmanCovStep_eq_joseph F H Q hSR_unit
  have hdareR' : FR * SigmaR * FRᵀ + F * KR * R * (F * KR)ᵀ + Q = SigmaR :=
    hjR.symm.trans hdareR
  have hquad0 := quad_step_expansion_with_invertible_inner F H 0
    S0 Sigma0 K0 KR h0_symm (isSymm_kalmanInnovationCov H h0_symm isSymm_zero) rfl
    (kalmanGain_mul_kalmanInnovationCov H hS0_unit)
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero] at hquad0
  have hstep_eq : SigmaR - Sigma0 - FR * (SigmaR - Sigma0) * FRᵀ = E := by
    have h1 : SigmaR = FR * SigmaR * FRᵀ + F * KR * R * (F * KR)ᵀ + Q := hdareR'.symm
    have h2 : Sigma0 = FR * Sigma0 * FRᵀ - F * (KR - K0) * S0 * (KR - K0)ᵀ * Fᵀ + Q := by
      calc Sigma0 = (F - F * K0 * H) * Sigma0 * (F - F * K0 * H)ᵀ + Q := hdare0'.symm
        _ = FR * Sigma0 * FRᵀ - F * (KR - K0) * S0 * (KR - K0)ᵀ * Fᵀ + Q := by
              rw [hquad0]
              abel
    rw [Matrix.mul_sub, Matrix.sub_mul]
    calc SigmaR - Sigma0 - (FR * SigmaR * FRᵀ - FR * Sigma0 * FRᵀ)
        = (FR * SigmaR * FRᵀ + F * KR * R * (F * KR)ᵀ + Q) -
            (FR * Sigma0 * FRᵀ - F * (KR - K0) * S0 * (KR - K0)ᵀ * Fᵀ + Q) -
            (FR * SigmaR * FRᵀ - FR * Sigma0 * FRᵀ) := by rw [← h1, ← h2]
      _ = E := by
            dsimp only [E]
            abel
  have hW_psd : (SigmaR - Sigma0 - FR * (SigmaR - Sigma0) * FRᵀ).PosSemidef := by
    rw [hstep_eq]
    have hterm1 : (F * KR * R * (F * KR)ᵀ).PosSemidef :=
      posSemidef_mul_mul_transpose (F * KR) hR
    have hterm2 : (F * (KR - K0) * S0 * (KR - K0)ᵀ * Fᵀ).PosSemidef := by
      have hassoc : F * (KR - K0) * S0 * (KR - K0)ᵀ * Fᵀ =
          (F * (KR - K0)) * S0 * (F * (KR - K0))ᵀ := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [hassoc]
      have hS0_psd : S0.PosSemidef := by
        simpa [S0, kalmanInnovationCov_def] using hHS0.posSemidef
      exact posSemidef_mul_mul_transpose (F * (KR - K0)) hS0_psd
    exact hterm1.add hterm2
  set W := SigmaR - Sigma0 - FR * (SigmaR - Sigma0) * FRᵀ
  set Delta := SigmaR - Sigma0
  have hFRT : FRᵀ.IsSchurStable := isSchurStable_transpose_iff.mpr hstabR
  have hpow : ∀ (N : ℕ) (v : n → ℝ),
      ((FRᵀ ^ N) *ᵥ v) ⬝ᵥ (Delta *ᵥ ((FRᵀ ^ N) *ᵥ v)) ≤ v ⬝ᵥ (Delta *ᵥ v) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro v
      refine le_trans ?_ (ih v)
      set u := (FRᵀ ^ N) *ᵥ v
      have hw : 0 ≤ u ⬝ᵥ (W *ᵥ u) := posSemidef_quad_nonneg hW_psd u
      have hW_u : W *ᵥ u = Delta *ᵥ u - (FR * Delta * FRᵀ) *ᵥ u := by
        simp only [W, Delta, sub_mulVec]
      have hquad_u : u ⬝ᵥ ((FR * Delta * FRᵀ) *ᵥ u) = (FRᵀ *ᵥ u) ⬝ᵥ (Delta *ᵥ (FRᵀ *ᵥ u)) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec u FR (Delta *ᵥ (FRᵀ *ᵥ u)), ← mulVec_transpose]
      rw [hW_u, dotProduct_sub, hquad_u, sub_nonneg] at hw
      have hstep_u : (FRᵀ ^ (N + 1)) *ᵥ v = FRᵀ *ᵥ u := by
        rw [pow_succ', mulVec_mulVec]
      rw [hstep_u]
      exact hw
  have hDelta_symm : Delta.IsSymm := hSR_symm.sub h0_symm
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hDelta_symm) fun v ↦ ?_
  have hlim : Tendsto (fun N : ℕ ↦ ((FRᵀ ^ N) *ᵥ v) ⬝ᵥ (Delta *ᵥ ((FRᵀ ^ N) *ᵥ v)))
      atTop (𝓝 0) :=
    tendsto_quad_zero_of_tendsto (tendsto_pow_mulVec_zero_of_isSchurStable hFRT v) Delta
  simpa using le_of_tendsto hlim (Eventually.of_forall fun N ↦ hpow N v)

/-- Steady-state specialization of `Matrix.posSemidef_sub_noiseless_of_kalmanCovStep_eq` when
both `Sigma0` (for `R = 0`) and `SigmaR` (for `R ≥ 0`) are stabilizing Kalman DARE solutions. -/
theorem posSemidef_sub_noiseless_of_isStabilizingKalmanDARE {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix p p ℝ} {Sigma0 SigmaR : Matrix n n ℝ}
    (h0 : IsStabilizingNoiselessKalmanDARE F H Q Sigma0)
    (hR : R.PosSemidef) (hSR_pos : (H * SigmaR * Hᵀ + R).PosDef)
    (hSigmaR : IsStabilizingKalmanDARE F H Q R SigmaR) :
    (SigmaR - Sigma0).PosSemidef :=
  posSemidef_sub_noiseless_of_kalmanCovStep_eq h0.1 h0.2.1 h0.2.2.1
    hR hSigmaR.1 hSR_pos hSigmaR.2.1 hSigmaR.2.2

/-- Uniqueness of the stabilizing noiseless Kalman DARE solution (`R = 0`). -/
theorem eq_of_isStabilizingNoiselessKalmanDARE {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q : Matrix n n ℝ} {Sigma₁ Sigma₂ : Matrix n n ℝ}
    (h₁ : IsStabilizingNoiselessKalmanDARE F H Q Sigma₁)
    (h₂ : IsStabilizingNoiselessKalmanDARE F H Q Sigma₂) : Sigma₁ = Sigma₂ := by
  open scoped MatrixOrder in
  have h21 : (Sigma₂ - Sigma₁).PosSemidef :=
    posSemidef_sub_noiseless_of_kalmanCovStep_eq h₁.1 h₁.2.1 h₁.2.2.1
      PosSemidef.zero h₂.1 (by simpa using h₂.2.1) h₂.2.2.1 h₂.2.2.2
  have h12 : (Sigma₁ - Sigma₂).PosSemidef :=
    posSemidef_sub_noiseless_of_kalmanCovStep_eq h₂.1 h₂.2.1 h₂.2.2.1
      PosSemidef.zero h₁.1 (by simpa using h₁.2.1) h₁.2.2.1 h₁.2.2.2
  exact le_antisymm h21 h12

end NoiselessKalmanDARE

/-! ### Woodbury matrix-inversion lemma and Schur-complement Kalman LMIs -/

section WoodburyAndLMI

section Woodbury

variable {p : Type*} [Fintype p]

/-- Positive definiteness of `L + L * Ups * L` whenever `L > 0` and `Ups ≥ 0`. -/
theorem posDef_add_mul_mul_of_posDef_of_posSemidef {L Ups : Matrix p p ℝ}
    (hL : L.PosDef) (hUps : Ups.PosSemidef) : (L + L * Ups * L).PosDef := by
  have hLsymm : L.IsSymm := hL.isHermitian.isSymm
  have hquad : (L * Ups * L).PosSemidef := by
    simpa [hLsymm.eq] using posSemidef_mul_mul_transpose L hUps
  exact hL.add_posSemidef hquad

variable [DecidableEq p]

/-- **Non-commutative Woodbury matrix-inversion identity** over a ring:
for invertible matrices `L`, `Ups`, and `L + Ups⁻¹`,
`(L + Ups⁻¹)⁻¹ = L⁻¹ - (L + L * Ups * L)⁻¹`. -/
theorem inv_add_inv_eq_inv_sub {R : Type*} [CommRing R] (L Ups : Matrix p p R)
    (hL : IsUnit L) (hUps : IsUnit Ups) (hLUps : IsUnit (L + Ups⁻¹)) :
    (L + Ups⁻¹)⁻¹ = L⁻¹ - (L + L * Ups * L)⁻¹ := by
  have hL_det : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL
  have hUps_det : IsUnit Ups.det := (isUnit_iff_isUnit_det Ups).mp hUps
  have hUL_det : IsUnit (Ups * L).det := (isUnit_iff_isUnit_det _).mp (hUps.mul hL)
  have hprod : L + L * Ups * L = (L + Ups⁻¹) * (Ups * L) := by
    calc L + L * Ups * L
        = L * (Ups * L) + (Ups⁻¹ * Ups) * L := by
          rw [Matrix.nonsing_inv_mul Ups hUps_det, Matrix.one_mul, add_comm, Matrix.mul_assoc]
      _ = (L + Ups⁻¹) * (Ups * L) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
  have hprod_det : IsUnit (L + L * Ups * L).det :=
    (isUnit_iff_isUnit_det _).mp (hprod ▸ hLUps.mul (hUps.mul hL))
  have h1 : (L⁻¹ - (L + L * Ups * L)⁻¹) * (L + L * Ups * L) = Ups * L := by
    rw [Matrix.sub_mul, Matrix.nonsing_inv_mul _ hprod_det, Matrix.mul_add,
      Matrix.nonsing_inv_mul L hL_det, ← Matrix.mul_assoc L⁻¹ (L * Ups) L,
      ← Matrix.mul_assoc L⁻¹ L Ups, Matrix.nonsing_inv_mul L hL_det, Matrix.one_mul,
      add_sub_cancel_left]
  have h2 : (L⁻¹ - (L + L * Ups * L)⁻¹) * (L + Ups⁻¹) = 1 := by
    calc (L⁻¹ - (L + L * Ups * L)⁻¹) * (L + Ups⁻¹)
        = (L⁻¹ - (L + L * Ups * L)⁻¹) * (L + Ups⁻¹) * 1 := (Matrix.mul_one _).symm
      _ = (L⁻¹ - (L + L * Ups * L)⁻¹) * (L + Ups⁻¹) * ((Ups * L) * (Ups * L)⁻¹) := by
          rw [Matrix.mul_nonsing_inv (Ups * L) hUL_det]
      _ = ((L⁻¹ - (L + L * Ups * L)⁻¹) * ((L + Ups⁻¹) * (Ups * L))) * (Ups * L)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = ((L⁻¹ - (L + L * Ups * L)⁻¹) * (L + L * Ups * L)) * (Ups * L)⁻¹ := by rw [← hprod]
      _ = (Ups * L) * (Ups * L)⁻¹ := by rw [h1]
      _ = 1 := Matrix.mul_nonsing_inv (Ups * L) hUL_det
  exact Matrix.inv_eq_left_inv h2

/-- **Nonsingular Woodbury identity** valid even when `Ups` is singular:
for invertible `L` and `1 + L * Ups`,
`L⁻¹ - (L + L * Ups * L)⁻¹ = Ups * (1 + L * Ups)⁻¹`. -/
theorem inv_sub_inv_mul_eq {R : Type*} [CommRing R] (L Ups : Matrix p p R)
    (hL : IsUnit L) (hILU : IsUnit (1 + L * Ups)) :
    L⁻¹ - (L + L * Ups * L)⁻¹ = Ups * (1 + L * Ups)⁻¹ := by
  have hL_det : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL
  have hILU_det : IsUnit (1 + L * Ups).det := (isUnit_iff_isUnit_det (1 + L * Ups)).mp hILU
  have hprod : L + L * Ups * L = (1 + L * Ups) * L := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hprod_det : IsUnit (L + L * Ups * L).det :=
    (isUnit_iff_isUnit_det _).mp (hprod ▸ hILU.mul hL)
  have h1 : (L⁻¹ - (L + L * Ups * L)⁻¹) * (L + L * Ups * L) = Ups * L := by
    rw [Matrix.sub_mul, Matrix.nonsing_inv_mul _ hprod_det, Matrix.mul_add,
      Matrix.nonsing_inv_mul L hL_det, ← Matrix.mul_assoc L⁻¹ (L * Ups) L,
      ← Matrix.mul_assoc L⁻¹ L Ups, Matrix.nonsing_inv_mul L hL_det, Matrix.one_mul,
      add_sub_cancel_left]
  have h2 : (L⁻¹ - (L + L * Ups * L)⁻¹) * (1 + L * Ups) = Ups := by
    calc (L⁻¹ - (L + L * Ups * L)⁻¹) * (1 + L * Ups)
        = (L⁻¹ - (L + L * Ups * L)⁻¹) * (1 + L * Ups) * 1 := (Matrix.mul_one _).symm
      _ = (L⁻¹ - (L + L * Ups * L)⁻¹) * (1 + L * Ups) * (L * L⁻¹) := by
          rw [Matrix.mul_nonsing_inv L hL_det]
      _ = ((L⁻¹ - (L + L * Ups * L)⁻¹) * ((1 + L * Ups) * L)) * L⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = ((L⁻¹ - (L + L * Ups * L)⁻¹) * (L + L * Ups * L)) * L⁻¹ := by rw [← hprod]
      _ = (Ups * L) * L⁻¹ := by rw [h1]
      _ = Ups := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv L hL_det, Matrix.mul_one]
  calc L⁻¹ - (L + L * Ups * L)⁻¹
      = (L⁻¹ - (L + L * Ups * L)⁻¹) * 1 := (Matrix.mul_one _).symm
    _ = (L⁻¹ - (L + L * Ups * L)⁻¹) * ((1 + L * Ups) * (1 + L * Ups)⁻¹) := by
        rw [Matrix.mul_nonsing_inv (1 + L * Ups) hILU_det]
    _ = ((L⁻¹ - (L + L * Ups * L)⁻¹) * (1 + L * Ups)) * (1 + L * Ups)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = Ups * (1 + L * Ups)⁻¹ := by rw [h2]

/-- Positive definiteness of `1 + L * Ups` when `L > 0` and `Ups ≥ 0` (via `IsUnit`). -/
theorem isUnit_one_add_mul_of_posDef_of_posSemidef {L Ups : Matrix p p ℝ}
    (hL : L.PosDef) (hUps : Ups.PosSemidef) : IsUnit (1 + L * Ups) := by
  have hprod : L + L * Ups * L = (1 + L * Ups) * L := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hunit : IsUnit ((1 + L * Ups) * L) := by
    rw [← hprod]
    exact (posDef_add_mul_mul_of_posDef_of_posSemidef hL hUps).isUnit
  exact isUnit_of_mul_isUnit_left hunit

end Woodbury

section LMI

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]

/-- **Schur-complement equivalence for the utility Kalman LMI**:
given symmetric `SigmaD`, `Ups ≥ 0`, and positive-definite `L := H * SigmaD * Hᵀ`,
the `2 × 2` block LMI
`fromBlocks (SigmaD - F * SigmaD * Fᵀ - Q + F * SigmaD * Hᵀ * L⁻¹ * H * SigmaD * Fᵀ)`
`  (F * SigmaD * Hᵀ) (H * SigmaD * Fᵀ) (L + L * Ups * L)`
is positive semidefinite if and only if
`SigmaD - F * SigmaD * Fᵀ - Q + F * SigmaD * Hᵀ * (Ups * (1 + L * Ups)⁻¹) * H * SigmaD * Fᵀ`
is positive semidefinite. When `Ups > 0`, this is equivalent to
`(SigmaD - kalmanCovStep F H Q Ups⁻¹ SigmaD).PosSemidef`. -/
theorem posSemidef_kalmanUtilityLMI_iff (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    {Q SigmaD : Matrix n n ℝ} {Ups : Matrix p p ℝ}
    (hSigmaD : SigmaD.IsSymm) (hUps : Ups.PosSemidef)
    (hL : (H * SigmaD * Hᵀ).PosDef) :
    let L := H * SigmaD * Hᵀ
    let M11 := SigmaD - F * SigmaD * Fᵀ - Q + F * SigmaD * Hᵀ * L⁻¹ * H * SigmaD * Fᵀ
    (fromBlocks M11 (F * SigmaD * Hᵀ) (H * SigmaD * Fᵀ) (L + L * Ups * L)).PosSemidef ↔
      (SigmaD - F * SigmaD * Fᵀ - Q +
        F * SigmaD * Hᵀ * (Ups * (1 + L * Ups)⁻¹) * H * SigmaD * Fᵀ).PosSemidef := by
  intro L M11
  have hD : (L + L * Ups * L).PosDef := posDef_add_mul_mul_of_posDef_of_posSemidef hL hUps
  have htr : (F * SigmaD * Hᵀ)ᵀ = H * SigmaD * Fᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      hSigmaD.eq, Matrix.mul_assoc]
  have hschur := posSemidef_fromBlocks₂₂_iff (A := M11) (F * SigmaD * Hᵀ) hD
  rw [htr] at hschur
  rw [hschur]
  have hwood := inv_sub_inv_mul_eq L Ups hL.isUnit
    (isUnit_one_add_mul_of_posDef_of_posSemidef hL hUps)
  have heq : M11 - F * SigmaD * Hᵀ * (L + L * Ups * L)⁻¹ * (H * SigmaD * Fᵀ) =
      SigmaD - F * SigmaD * Fᵀ - Q +
        F * SigmaD * Hᵀ * (Ups * (1 + L * Ups)⁻¹) * H * SigmaD * Fᵀ := by
    dsimp only [M11]
    rw [← hwood]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [heq]

variable [DecidableEq n]

/-- Positive-definite precision specialization (`Ups > 0`) of
`Matrix.posSemidef_kalmanUtilityLMI_iff`: the `2 × 2` block LMI is positive semidefinite
if and only if `(SigmaD - kalmanCovStep F H Q Ups⁻¹ SigmaD).PosSemidef`. -/
theorem posSemidef_kalmanUtilityLMI_iff_of_posDef (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    {Q SigmaD : Matrix n n ℝ} {Ups : Matrix p p ℝ}
    (hSigmaD : SigmaD.IsSymm) (hUps : Ups.PosDef)
    (hL : (H * SigmaD * Hᵀ).PosDef) :
    let L := H * SigmaD * Hᵀ
    let M11 := SigmaD - F * SigmaD * Fᵀ - Q + F * SigmaD * Hᵀ * L⁻¹ * H * SigmaD * Fᵀ
    (fromBlocks M11 (F * SigmaD * Hᵀ) (H * SigmaD * Fᵀ) (L + L * Ups * L)).PosSemidef ↔
      (SigmaD - kalmanCovStep F H Q Ups⁻¹ SigmaD).PosSemidef := by
  intro L M11
  have hD : (L + L * Ups * L).PosDef :=
    posDef_add_mul_mul_of_posDef_of_posSemidef hL hUps.posSemidef
  have htr : (F * SigmaD * Hᵀ)ᵀ = H * SigmaD * Fᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      hSigmaD.eq, Matrix.mul_assoc]
  have hschur := posSemidef_fromBlocks₂₂_iff (A := M11) (F * SigmaD * Hᵀ) hD
  rw [htr] at hschur
  rw [hschur]
  have hLUps : (L + Ups⁻¹).PosDef := hL.add hUps.inv
  have hwood := inv_add_inv_eq_inv_sub L Ups hL.isUnit hUps.isUnit hLUps.isUnit
  have heq : M11 - F * SigmaD * Hᵀ * (L + L * Ups * L)⁻¹ * (H * SigmaD * Fᵀ) =
      SigmaD - kalmanCovStep F H Q Ups⁻¹ SigmaD := by
    dsimp only [M11]
    rw [kalmanCovStep_def, kalmanCovUpdate_eq_sub, kalmanInnovationCov_def]
    change SigmaD - F * SigmaD * Fᵀ - Q + F * SigmaD * Hᵀ * L⁻¹ * H * SigmaD * Fᵀ -
        F * SigmaD * Hᵀ * (L + L * Ups * L)⁻¹ * (H * SigmaD * Fᵀ) =
      SigmaD - (F * (SigmaD - SigmaD * Hᵀ * (L + Ups⁻¹)⁻¹ * H * SigmaD) * Fᵀ + Q)
    rw [hwood]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [heq]

/-- **Schur-complement equivalence for the privacy Kalman LMI**:
given symmetric `SigmaK` and positive-definite innovation matrix
`L₂ + Rp = H * SigmaK * Hᵀ + Rs + Rp`, the `2 × 2` block LMI
`fromBlocks (-SigmaD + F * SigmaK * Fᵀ + Q) (F * SigmaK * Hᵀ) (H * SigmaK * Fᵀ) (L₂ + Rp)`
is positive semidefinite if and only if
`(kalmanCovStep F H Q (Rs + Rp) SigmaK - SigmaD).PosSemidef`. -/
theorem posSemidef_kalmanPrivacyLMI_iff (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (Rs : Matrix p p ℝ) {SigmaK SigmaD : Matrix n n ℝ}
    (Rp : Matrix p p ℝ) (hSigmaK : SigmaK.IsSymm)
    (hS : (H * SigmaK * Hᵀ + Rs + Rp).PosDef) :
    let L1 := F * SigmaK * Hᵀ
    let L2 := H * SigmaK * Hᵀ + Rs
    let M11 := -SigmaD + F * SigmaK * Fᵀ + Q
    (fromBlocks M11 L1 L1ᵀ (L2 + Rp)).PosSemidef ↔
      (kalmanCovStep F H Q (Rs + Rp) SigmaK - SigmaD).PosSemidef := by
  intro L1 L2 M11
  have htr : L1ᵀ = H * SigmaK * Fᵀ := by
    dsimp only [L1]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      hSigmaK.eq, Matrix.mul_assoc]
  have hL2Rp : L2 + Rp = H * SigmaK * Hᵀ + (Rs + Rp) := by
    dsimp only [L2]
    abel
  have hD : (L2 + Rp).PosDef := by
    rw [hL2Rp, ← add_assoc]
    exact hS
  rw [posSemidef_fromBlocks₂₂_iff (A := M11) L1 hD, htr, hL2Rp]
  have heq : M11 - L1 * (H * SigmaK * Hᵀ + (Rs + Rp))⁻¹ * (H * SigmaK * Fᵀ) =
      kalmanCovStep F H Q (Rs + Rp) SigmaK - SigmaD := by
    dsimp only [M11, L1]
    rw [kalmanCovStep_def, kalmanCovUpdate_eq_sub, kalmanInnovationCov_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [heq]

end LMI

end WoodburyAndLMI

end Matrix
