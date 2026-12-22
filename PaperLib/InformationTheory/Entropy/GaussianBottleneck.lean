module

public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Variational Theory of the Gaussian Information Bottleneck: Objective and First-Order Calculus

Matrix-analytic formulation, output whitening, differential-entropy bridges, first-order Fréchet
calculus, generalized eigenvector stationarity, critical trade-off thresholds, and water-filling
scale invariance for the Gaussian Information Bottleneck (Chechik, Globerson, Tishby, and Weiss,
*Journal of Machine Learning Research* 6 (2005), 165--188) under standard Lean axioms. The
canonical spectral solver, Fiedler determinant global optimality, closed-form rate--information
formulas, and two-dimensional witnesses reside in
`PaperLib.InformationTheory.Entropy.GaussianBottleneckOptimality`.

## References

* Parinaz Farajiparvar, Ahmad Beirami, Matthew Nokleby, *Information Bottleneck Methods for
  Distributed Learning*, arXiv:1810.11499 (2018) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Matrix MatrixOrder

namespace InformationTheory

/-! ### 1. Linear Gaussian Channel Rate, Relevant Information, and IB Objective -/

section ChannelObjective

private lemma posDef_mul_transpose_add {ι κ : Type*} [Fintype ι] [Finite κ]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {N : Matrix κ κ ℝ} (hN : N.PosDef)
    (A : Matrix κ ι ℝ) : (A * S * Aᵀ + N).PosDef := by
  classical let _ : Fintype κ := Fintype.ofFinite κ
  rw [add_comm]
  exact hN.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same A)

private lemma posDef_mul_transpose_add_one {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (A : Matrix κ ι ℝ) : (A * S * Aᵀ + 1).PosDef :=
  posDef_mul_transpose_add hS Matrix.PosDef.one A

private lemma one_le_det_one_add_posSemidef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Matrix κ κ ℝ} (hP : P.PosSemidef) : 1 ≤ (1 + P).det := by
  rw [show (1 : Matrix κ κ ℝ) + P = 1 - (-1 : ℝ) • P by simp, hP.isHermitian.det_one_sub_smul]
  exact Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i _ ↦ by
      simp only [RCLike.ofReal_real_eq_id, id_eq, neg_mul, one_mul, sub_neg_eq_add]
      linarith [hP.eigenvalues_nonneg i]

private lemma det_posDef_le_det_add_posSemidef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q E : Matrix κ κ ℝ} (hQ : Q.PosDef) (hE : E.PosSemidef) : Q.det ≤ (Q + E).det := by
  have hroot := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)).isHermitian
  have hN : (CFC.sqrt E * Q⁻¹ * CFC.sqrt E).PosSemidef := by
    simpa only [hroot.eq] using hQ.posSemidef.inv.mul_mul_conjTranspose_same (CFC.sqrt E)
  have hp := hE.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul Q⁻¹ (-1)
  simp only [neg_smul, one_smul, sub_neg_eq_add] at hp
  rw [show Q + E = Q * (1 + Q⁻¹ * E) by
      simp [mul_add, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ.det_pos.ne')],
    Matrix.det_mul, ← hp]
  exact le_mul_of_one_le_right hQ.det_pos.le (one_le_det_one_add_posSemidef hN)

private lemma posDef_cfcSqrt_and_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).PosDef ∧ ((CFC.sqrt S)⁻¹).PosDef ∧ (CFC.sqrt S)ᵀ = CFC.sqrt S ∧
      ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ ∧ CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 ∧
      (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 := by
  have hpsd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hdet : (CFC.sqrt S).det ≠ 0 := fun h0 ↦ by
    have h := hS.det_pos
    rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.det_mul, h0, mul_zero] at h
    exact lt_irrefl 0 h
  have hpd := hpsd.posDef_iff_det_ne_zero.mpr hdet; have hu := isUnit_iff_ne_zero.mpr hdet
  exact ⟨hpd, hpd.inv,
    by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hpd.isHermitian.eq],
    by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hpd.inv.isHermitian.eq],
    Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Compression rate `2⁻¹ * (log det(A Σ_U Aᵀ + Σ_ξ) - log det Σ_ξ)` (in nats) of
`T = A U + ξ`. -/
def gaussianLinearChannelRate (covU : Matrix ι ι ℝ) (covNoise : Matrix κ κ ℝ)
    (A : Matrix κ ι ℝ) : ℝ :=
  2⁻¹ * (Real.log (A * covU * Aᵀ + covNoise).det - Real.log covNoise.det)

theorem gaussianLinearChannelRate_def (covU : Matrix ι ι ℝ) (covNoise : Matrix κ κ ℝ)
    (A : Matrix κ ι ℝ) : gaussianLinearChannelRate covU covNoise A =
      2⁻¹ * (Real.log (A * covU * Aᵀ + covNoise).det - Real.log covNoise.det) := by
  dsimp [gaussianLinearChannelRate]

@[simp, grind =] theorem gaussianLinearChannelRate_zero (covU : Matrix ι ι ℝ)
    (covNoise : Matrix κ κ ℝ) :
    gaussianLinearChannelRate covU covNoise (0 : Matrix κ ι ℝ) = 0 := by
  simp [gaussianLinearChannelRate_def]

/-- Unit-noise Gaussian linear channel rate `2⁻¹ * log det(A Σ_U Aᵀ + 1)` (in nats). -/
def gaussianLinearRate (covU : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) : ℝ :=
  2⁻¹ * Real.log (A * covU * Aᵀ + 1).det

theorem gaussianLinearRate_def (covU : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    gaussianLinearRate covU A = 2⁻¹ * Real.log (A * covU * Aᵀ + 1).det := by
  dsimp [gaussianLinearRate]

@[simp, grind =] theorem gaussianLinearChannelRate_one (covU : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    gaussianLinearChannelRate covU 1 A = gaussianLinearRate covU A := by
  simp [gaussianLinearChannelRate_def, gaussianLinearRate_def]

@[simp, grind =] theorem gaussianLinearRate_zero (covU : Matrix ι ι ℝ) :
    gaussianLinearRate covU (0 : Matrix κ ι ℝ) = 0 := by simp [gaussianLinearRate_def]

/-- Relevant mutual information `I(T; Y) = I(U; T) - I(U; T | Y)` (in nats). -/
def gaussianLinearRelInfo (covU covUY : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) : ℝ :=
  gaussianLinearRate covU A - gaussianLinearRate covUY A

theorem gaussianLinearRelInfo_def (covU covUY : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    gaussianLinearRelInfo covU covUY A =
      gaussianLinearRate covU A - gaussianLinearRate covUY A := by
  dsimp [gaussianLinearRelInfo]

@[simp, grind =] theorem gaussianLinearRelInfo_zero (covU covUY : Matrix ι ι ℝ) :
    gaussianLinearRelInfo covU covUY (0 : Matrix κ ι ℝ) = 0 := by
  simp [gaussianLinearRelInfo_def]

@[simp, grind =] theorem gaussianLinearRelInfo_self (covU : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    gaussianLinearRelInfo covU covU A = 0 := by simp [gaussianLinearRelInfo_def]

/-- Gaussian Information Bottleneck Lagrangian `I(U; T) - β I(T; Y)`. -/
def gaussianIBObjective (covU covUY : Matrix ι ι ℝ) (β : ℝ) (A : Matrix κ ι ℝ) : ℝ :=
  gaussianLinearRate covU A - β * gaussianLinearRelInfo covU covUY A

theorem gaussianIBObjective_def (covU covUY : Matrix ι ι ℝ) (β : ℝ) (A : Matrix κ ι ℝ) :
    gaussianIBObjective covU covUY β A =
      gaussianLinearRate covU A - β * gaussianLinearRelInfo covU covUY A := by
  dsimp [gaussianIBObjective]

@[simp, grind =] theorem gaussianIBObjective_zero (covU covUY : Matrix ι ι ℝ) (β : ℝ) :
    gaussianIBObjective covU covUY β (0 : Matrix κ ι ℝ) = 0 := by
  simp [gaussianIBObjective_def]

/-- Decomposition `gaussianIBObjective covU covUY β A = (1 - β) * I(U; T) + β * I(U; T | Y)`.
-/
theorem gaussianIBObjective_eq_linear_comb (covU covUY : Matrix ι ι ℝ) (β : ℝ)
    (A : Matrix κ ι ℝ) :
    gaussianIBObjective covU covUY β A =
      (1 - β) * gaussianLinearRate covU A + β * gaussianLinearRate covUY A := by
  rw [gaussianIBObjective_def, gaussianLinearRelInfo_def]; ring

/-- Log-determinant representation of `gaussianIBObjective`. -/
theorem gaussianIBObjective_eq_log_det (covU covUY : Matrix ι ι ℝ) (β : ℝ) (A : Matrix κ ι ℝ) :
    gaussianIBObjective covU covUY β A =
      2⁻¹ * ((1 - β) * Real.log (A * covU * Aᵀ + 1).det +
        β * Real.log (A * covUY * Aᵀ + 1).det) := by
  rw [gaussianIBObjective_eq_linear_comb, gaussianLinearRate_def, gaussianLinearRate_def]; ring

/-- Invariance of `gaussianLinearChannelRate` under invertible output congruence. -/
theorem gaussianLinearChannelRate_mul_congr {covU : Matrix ι ι ℝ} (hU : covU.PosSemidef)
    {covNoise : Matrix κ κ ℝ} (hξ : covNoise.PosDef) (A : Matrix κ ι ℝ)
    {C : Matrix κ κ ℝ} (hC : C.det ≠ 0) :
    gaussianLinearChannelRate covU (C * covNoise * Cᵀ) (C * A) =
      gaussianLinearChannelRate covU covNoise A := by
  have hpd := posDef_mul_transpose_add hU hξ A
  rw [gaussianLinearChannelRate_def, gaussianLinearChannelRate_def, show
    C * A * covU * (C * A)ᵀ + C * covNoise * Cᵀ = C * (A * covU * Aᵀ + covNoise) * Cᵀ by
      simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]]
  simp only [Matrix.det_mul, Matrix.det_transpose]
  rw [show C.det * (A * covU * Aᵀ + covNoise).det * C.det =
      C.det ^ 2 * (A * covU * Aᵀ + covNoise).det by ring,
    show C.det * covNoise.det * C.det = C.det ^ 2 * covNoise.det by ring,
    Real.log_mul (pow_ne_zero 2 hC) hpd.det_pos.ne',
    Real.log_mul (pow_ne_zero 2 hC) hξ.det_pos.ne']; ring

/-- Output-whitening reduction of `gaussianLinearChannelRate` to `gaussianLinearRate`. -/
theorem gaussianLinearChannelRate_eq_gaussianLinearRate {covU : Matrix ι ι ℝ}
    (hU : covU.PosSemidef) {covNoise : Matrix κ κ ℝ} (hξ : covNoise.PosDef) (A : Matrix κ ι ℝ) :
    gaussianLinearChannelRate covU covNoise A =
      gaussianLinearRate covU ((CFC.sqrt covNoise)⁻¹ * A) := by
  obtain ⟨_, hinv_pd, _, htr_inv, hmul_inv, hinv_mul⟩ := posDef_cfcSqrt_and_inv hξ
  have hsq : CFC.sqrt covNoise * CFC.sqrt covNoise = covNoise :=
    CFC.sqrt_mul_sqrt_self covNoise hξ.posSemidef.nonneg
  rw [← gaussianLinearChannelRate_mul_congr hU hξ A hinv_pd.det_pos.ne', show
    (CFC.sqrt covNoise)⁻¹ * covNoise * ((CFC.sqrt covNoise)⁻¹)ᵀ = 1 by
      calc (CFC.sqrt covNoise)⁻¹ * covNoise * ((CFC.sqrt covNoise)⁻¹)ᵀ
          = ((CFC.sqrt covNoise)⁻¹ * (CFC.sqrt covNoise * CFC.sqrt covNoise)) *
              (CFC.sqrt covNoise)⁻¹ := by
            conv_lhs => arg 1; arg 2; rw [← hsq]
            rw [htr_inv]
        _ = ((CFC.sqrt covNoise)⁻¹ * CFC.sqrt covNoise) *
              (CFC.sqrt covNoise * (CFC.sqrt covNoise)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hinv_mul, hmul_inv, Matrix.one_mul],
    gaussianLinearChannelRate_one]

/-- Differential-entropy bridge for `gaussianLinearChannelRate`. -/
theorem gaussianLinearChannelRate_eq_multivariateDiffEntropy {covU : Matrix ι ι ℝ}
    (hU : covU.PosSemidef) {covNoise : Matrix κ κ ℝ} (hξ : covNoise.PosDef)
    (A : Matrix κ ι ℝ) (m_T m_ξ : EuclideanSpace ℝ κ) :
    multivariateDiffEntropy (multivariateGaussian m_T (A * covU * Aᵀ + covNoise)) -
        multivariateDiffEntropy (multivariateGaussian m_ξ covNoise) =
      (gaussianLinearChannelRate covU covNoise A : EReal) := by
  rw [multivariateDiffEntropy_multivariateGaussian m_T (posDef_mul_transpose_add hU hξ A),
    multivariateDiffEntropy_multivariateGaussian m_ξ hξ,
    ← EReal.coe_sub, EReal.coe_eq_coe_iff, gaussianLinearChannelRate_def]; ring

/-- Differential-entropy bridge for `gaussianLinearRate`. -/
theorem gaussianLinearRate_eq_multivariateDiffEntropy {covU : Matrix ι ι ℝ}
    (hU : covU.PosSemidef) (A : Matrix κ ι ℝ) (m_T m_ξ : EuclideanSpace ℝ κ) :
    multivariateDiffEntropy (multivariateGaussian m_T (A * covU * Aᵀ + 1)) -
        multivariateDiffEntropy (multivariateGaussian m_ξ 1) =
      (gaussianLinearRate covU A : EReal) := by
  simpa only [gaussianLinearChannelRate_one] using
    gaussianLinearChannelRate_eq_multivariateDiffEntropy hU Matrix.PosDef.one A m_T m_ξ

/-- Nonnegativity of `gaussianLinearRate` for positive-semidefinite `covU`. -/
theorem gaussianLinearRate_nonneg {covU : Matrix ι ι ℝ} (hU : covU.PosSemidef)
    (A : Matrix κ ι ℝ) :
    0 ≤ gaussianLinearRate covU A := by
  rw [gaussianLinearRate_def, add_comm]
  exact mul_nonneg (by norm_num) (Real.log_nonneg (one_le_det_one_add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hU.mul_mul_conjTranspose_same A)))

/-- Sylvester determinant reduction of `gaussianLinearRate` to `Matrix ι ι ℝ`. -/
theorem gaussianLinearRate_eq_det_transpose_mul [DecidableEq ι] (covU : Matrix ι ι ℝ)
    (A : Matrix κ ι ℝ) :
    gaussianLinearRate covU A = 2⁻¹ * Real.log (1 + Aᵀ * A * covU).det := by
  rw [gaussianLinearRate_def]; congr 2
  rw [add_comm, Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.mul_assoc,
    Matrix.det_one_add_mul_comm covU (Aᵀ * A), Matrix.mul_assoc]

/-- Symmetric square-root sandwich form of `gaussianLinearRate`. -/
theorem gaussianLinearRate_eq_sqrt_sandwich [DecidableEq ι] {covU : Matrix ι ι ℝ}
    (hU : covU.PosSemidef) (A : Matrix κ ι ℝ) :
    gaussianLinearRate covU A =
      2⁻¹ * Real.log (1 + CFC.sqrt covU * (Aᵀ * A) * CFC.sqrt covU).det := by
  rw [gaussianLinearRate_eq_det_transpose_mul]
  simpa only [neg_smul, one_smul, sub_neg_eq_add] using congrArg (fun x ↦ 2⁻¹ * Real.log x)
    (hU.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul (Aᵀ * A) (-1 : ℝ)).symm

/-- Left-isometric invariance of `gaussianLinearRate` under `Uᵀ * U = 1`. -/
theorem gaussianLinearRate_isometry_left {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (covU : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) {U : Matrix κ' κ ℝ} (hU_iso : Uᵀ * U = 1) :
    gaussianLinearRate covU (U * A) = gaussianLinearRate covU A := by
  classical
  rw [gaussianLinearRate_eq_det_transpose_mul, gaussianLinearRate_eq_det_transpose_mul,
    show (U * A)ᵀ * (U * A) = Aᵀ * A by
      simp only [Matrix.transpose_mul, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc Aᵀ, hU_iso, Matrix.mul_one]]

/-- Differential-entropy bridge for `gaussianLinearRelInfo`. -/
theorem gaussianLinearRelInfo_eq_multivariateDiffEntropy {covU covUY : Matrix ι ι ℝ}
    (hU : covU.PosSemidef) (hUY : covUY.PosSemidef) (A : Matrix κ ι ℝ)
    (m_T m_TY : EuclideanSpace ℝ κ) :
    multivariateDiffEntropy (multivariateGaussian m_T (A * covU * Aᵀ + 1)) -
        multivariateDiffEntropy (multivariateGaussian m_TY (A * covUY * Aᵀ + 1)) =
      (gaussianLinearRelInfo covU covUY A : EReal) := by
  rw [multivariateDiffEntropy_multivariateGaussian m_T (posDef_mul_transpose_add_one hU A),
    multivariateDiffEntropy_multivariateGaussian m_TY (posDef_mul_transpose_add_one hUY A),
    ← EReal.coe_sub, EReal.coe_eq_coe_iff, gaussianLinearRelInfo_def,
    gaussianLinearRate_def, gaussianLinearRate_def]; ring

/-- Nonnegativity of `gaussianLinearRelInfo` when `covUY, covU - covUY` are PSD. -/
theorem gaussianLinearRelInfo_nonneg {covU covUY : Matrix ι ι ℝ}
    (hUY : covUY.PosSemidef) (hdiff : (covU - covUY).PosSemidef) (A : Matrix κ ι ℝ) :
    0 ≤ gaussianLinearRelInfo covU covUY A := by
  have hQ := posDef_mul_transpose_add_one hUY A
  have hE : (A * (covU - covUY) * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiff.mul_mul_conjTranspose_same A
  have hsum : A * covU * Aᵀ + 1 = (A * covUY * Aᵀ + 1) + A * (covU - covUY) * Aᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [gaussianLinearRelInfo_def, gaussianLinearRate_def, gaussianLinearRate_def]
  linarith [Real.log_le_log hQ.det_pos (hsum ▸ det_posDef_le_det_add_posSemidef hQ hE)]

/-- Data-processing upper bound `I(T; Y) ≤ I(U; T)` for positive-semidefinite `covUY`. -/
theorem gaussianLinearRelInfo_le_gaussianLinearRate {covU covUY : Matrix ι ι ℝ}
    (hUY : covUY.PosSemidef) (A : Matrix κ ι ℝ) :
    gaussianLinearRelInfo covU covUY A ≤ gaussianLinearRate covU A := by
  rw [gaussianLinearRelInfo_def]; linarith [gaussianLinearRate_nonneg hUY A]

/-- Left-isometric invariance of `gaussianLinearRelInfo`. -/
theorem gaussianLinearRelInfo_isometry_left {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (covU covUY : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) {U : Matrix κ' κ ℝ} (hU_iso : Uᵀ * U = 1) :
    gaussianLinearRelInfo covU covUY (U * A) = gaussianLinearRelInfo covU covUY A := by
  rw [gaussianLinearRelInfo_def, gaussianLinearRelInfo_def,
    gaussianLinearRate_isometry_left covU A hU_iso,
    gaussianLinearRate_isometry_left covUY A hU_iso]

/-- Left-isometric invariance of `gaussianIBObjective`. -/
theorem gaussianIBObjective_isometry_left {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (covU covUY : Matrix ι ι ℝ) (β : ℝ) (A : Matrix κ ι ℝ)
    {U : Matrix κ' κ ℝ} (hU_iso : Uᵀ * U = 1) :
    gaussianIBObjective covU covUY β (U * A) = gaussianIBObjective covU covUY β A := by
  rw [gaussianIBObjective_def, gaussianIBObjective_def,
    gaussianLinearRate_isometry_left covU A hU_iso,
    gaussianLinearRelInfo_isometry_left covU covUY A hU_iso]

end ChannelObjective

/-! ### 2. First-Order Fréchet Calculus and Generalized Eigenvalue Stationarity -/

section FirstOrderCalculus

section MulTransposeMulHelpers
variable {ι κ : Type*} [Fintype ι]

private lemma mulTransposeMul_add (S : Matrix ι ι ℝ) (A H₁ H₂ : Matrix κ ι ℝ) :
    (H₁ + H₂) * S * Aᵀ + A * S * (H₁ + H₂)ᵀ =
      (H₁ * S * Aᵀ + A * S * H₁ᵀ) + (H₂ * S * Aᵀ + A * S * H₂ᵀ) := by
  simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel

private lemma mulTransposeMul_smul (S : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (c : ℝ)
    (H : Matrix κ ι ℝ) :
    (c • H) * S * Aᵀ + A * S * (c • H)ᵀ = c • (H * S * Aᵀ + A * S * Hᵀ) := by
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add]

private lemma mulTransposeMul_sub_rem [DecidableEq κ] (S : Matrix ι ι ℝ) (A H : Matrix κ ι ℝ) :
    ((A + H) * S * (A + H)ᵀ + 1) - (A * S * Aᵀ + 1) - (H * S * Aᵀ + A * S * Hᵀ) =
      H * S * Hᵀ := by
  simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel

end MulTransposeMulHelpers

open scoped Matrix.Norms.Operator

section GradCLM
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Continuous linear functional `H ↦ trace (G * Hᵀ)` on `Matrix κ ι ℝ`. -/
def gaussianRateGradCLM (G : Matrix κ ι ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun H : Matrix κ ι ℝ ↦ (G * Hᵀ).trace
      map_add' := fun H₁ H₂ ↦ by rw [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun (c : ℝ) H ↦ by
        rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
    ((Fintype.card κ : ℝ) * ‖G‖) fun H ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      calc |∑ k : κ, ∑ i : ι, G k i * H k i|
          ≤ ∑ k : κ, ∑ i : ι, |G k i * H k i| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ k : κ, ∑ i : ι, ‖G‖ * |H k i| := Finset.sum_le_sum fun k _ ↦
            Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right
                (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm G k i)
                (abs_nonneg _)
        _ = ‖G‖ * ∑ k : κ, ∑ i : ι, |H k i| := by simp_rw [← Finset.mul_sum]
        _ ≤ ‖G‖ * ∑ _k : κ, ‖H‖ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
            have h := Finset.le_sup (f := fun r : κ ↦ ∑ j : ι, ‖H r j‖₊) (Finset.mem_univ k)
            rw [← Matrix.linfty_opNNNorm_def] at h
            simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using
              NNReal.coe_le_coe.mpr h) (norm_nonneg _)
        _ = (Fintype.card κ : ℝ) * ‖G‖ * ‖H‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

@[simp, grind =] theorem gaussianRateGradCLM_apply (G H : Matrix κ ι ℝ) :
    gaussianRateGradCLM G H = (G * Hᵀ).trace := by
  dsimp [gaussianRateGradCLM]

private lemma transpose_linfty_opNorm_le (H : Matrix κ ι ℝ) :
    ‖Hᵀ‖ ≤ (Fintype.card κ : ℝ) * ‖H‖ := by
  have hnn : ‖Hᵀ‖₊ ≤ (Fintype.card κ : NNReal) * ‖H‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]; refine Finset.sup_le fun i _ ↦ ?_
    calc ∑ j : κ, ‖Hᵀ i j‖₊ ≤ ∑ _j : κ, ‖H‖₊ := Finset.sum_le_sum fun j _ ↦ by
          rw [Matrix.transpose_apply, Matrix.linfty_opNNNorm_def]
          exact (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans
            (Finset.le_sup (f := fun k : κ ↦ ∑ r : ι, ‖H k r‖₊) (Finset.mem_univ j))
      _ = (Fintype.card κ : NNReal) * ‖H‖₊ := by simp
  exact_mod_cast hnn

end GradCLM

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

private noncomputable def mulTransposeMulDeriv (S : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun H : Matrix κ ι ℝ ↦ H * S * Aᵀ + A * S * Hᵀ
      map_add' := fun H₁ H₂ ↦ mulTransposeMul_add S A H₁ H₂
      map_smul' := fun (c : ℝ) H ↦ by
        rw [RingHom.id_apply]; exact mulTransposeMul_smul S A c H }
    (‖S‖ * ‖Aᵀ‖ + ‖A * S‖ * (Fintype.card κ : ℝ)) fun H ↦ by
      have h1 : ‖H * S * Aᵀ‖ ≤ ‖S‖ * ‖Aᵀ‖ * ‖H‖ := by
        calc ‖H * S * Aᵀ‖ ≤ ‖H * S‖ * ‖Aᵀ‖ := Matrix.linfty_opNorm_mul _ _
          _ ≤ (‖H‖ * ‖S‖) * ‖Aᵀ‖ :=
              mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _)
          _ = ‖S‖ * ‖Aᵀ‖ * ‖H‖ := by ring
      have h2 : ‖A * S * Hᵀ‖ ≤ ‖A * S‖ * (Fintype.card κ : ℝ) * ‖H‖ := by
        calc ‖A * S * Hᵀ‖ ≤ ‖A * S‖ * ‖Hᵀ‖ := Matrix.linfty_opNorm_mul _ _
          _ ≤ ‖A * S‖ * ((Fintype.card κ : ℝ) * ‖H‖) :=
              mul_le_mul_of_nonneg_left (transpose_linfty_opNorm_le H) (norm_nonneg _)
          _ = ‖A * S‖ * (Fintype.card κ : ℝ) * ‖H‖ := by ring
      exact (norm_add_le _ _).trans (by linarith)

private lemma mulTransposeMulDeriv_apply (S : Matrix ι ι ℝ) (A H : Matrix κ ι ℝ) :
    mulTransposeMulDeriv S A H = H * S * Aᵀ + A * S * Hᵀ := by
  dsimp [mulTransposeMulDeriv]

private lemma hasFDerivAt_mul_transpose_mul (S : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    HasFDerivAt (fun B : Matrix κ ι ℝ ↦ B * S * Bᵀ + 1) (mulTransposeMulDeriv S A) A := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [show (fun H : Matrix κ ι ℝ ↦
      ((A + H) * S * (A + H)ᵀ + 1) - (A * S * Aᵀ + 1) - mulTransposeMulDeriv S A H) =
    fun H ↦ H * S * Hᵀ from funext fun H ↦ by
      rw [mulTransposeMulDeriv_apply]; exact mulTransposeMul_sub_rem S A H]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  refine Metric.eventually_nhds_iff.mpr ⟨c / (‖S‖ * (Fintype.card κ : ℝ) + 1),
    div_pos hc (by positivity), fun {H} hH ↦ ?_⟩
  rw [dist_zero_right] at hH
  have hbound : ‖H * S * Hᵀ‖ ≤ (‖S‖ * (Fintype.card κ : ℝ) * ‖H‖) * ‖H‖ := by
    calc ‖H * S * Hᵀ‖ ≤ ‖H * S‖ * ‖Hᵀ‖ := Matrix.linfty_opNorm_mul _ _
      _ ≤ (‖H‖ * ‖S‖) * ((Fintype.card κ : ℝ) * ‖H‖) :=
          mul_le_mul (Matrix.linfty_opNorm_mul H S) (transpose_linfty_opNorm_le H)
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖S‖ * (Fintype.card κ : ℝ) * ‖H‖) * ‖H‖ := by ring
  have h1 : ‖S‖ * (Fintype.card κ : ℝ) * ‖H‖ ≤ c := by
    have hlt :=
      mul_le_mul_of_nonneg_left hH.le (show 0 ≤ ‖S‖ * (Fintype.card κ : ℝ) by positivity)
    have hden : 0 < ‖S‖ * (Fintype.card κ : ℝ) + 1 := by positivity
    have hle : (‖S‖ * (Fintype.card κ : ℝ)) * (c / (‖S‖ * (Fintype.card κ : ℝ) + 1)) ≤ c := by
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith [hc.le]
    exact hlt.trans hle
  exact hbound.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

private lemma trace_inv_mul_grad_eq {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (A H : Matrix κ ι ℝ) :
    2⁻¹ * ((A * S * Aᵀ + 1)⁻¹ * (H * S * Aᵀ + A * S * Hᵀ)).trace =
      (((A * S * Aᵀ + 1)⁻¹ * A * S) * Hᵀ).trace := by
  have hMinv : (A * S * Aᵀ + 1)⁻¹ᵀ = (A * S * Aᵀ + 1)⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_mul_transpose_add_one hS A).inv.isHermitian
  have hSs : Sᵀ = S := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian
  set M := (A * S * Aᵀ + 1)⁻¹
  have h1 : (M * (H * S * Aᵀ)).trace = ((M * A * S) * Hᵀ).trace := by
    rw [← Matrix.trace_transpose]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      hMinv, hSs]; rw [Matrix.trace_mul_comm _ M]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.trace_add, h1,
    show (M * (A * S * Hᵀ)).trace = ((M * A * S) * Hᵀ).trace by
      simp only [Matrix.mul_assoc]]
  ring

/-- Fréchet derivative of `gaussianLinearRate` at `A`. -/
theorem hasFDerivAt_gaussianLinearRate {covU : Matrix ι ι ℝ} (hU : covU.PosSemidef)
    (A : Matrix κ ι ℝ) :
    HasFDerivAt (gaussianLinearRate covU)
      (gaussianRateGradCLM ((A * covU * Aᵀ + 1)⁻¹ * A * covU)) A := by
  have h1 := hasFDerivAt_mul_transpose_mul covU A
  have h2 := Matrix.hasFDerivAt_log_det_of_posDef (posDef_mul_transpose_add_one hU A)
  have h3 := (h2.comp A h1).const_mul (2⁻¹ : ℝ)
  rw [show gaussianLinearRate covU = fun B ↦ 2⁻¹ * Real.log (B * covU * Bᵀ + 1).det from
    funext (gaussianLinearRate_def covU)]
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul, mulTransposeMulDeriv_apply, gaussianRateGradCLM_apply]
  exact trace_inv_mul_grad_eq hU A H

/-- Fréchet derivative of `gaussianIBObjective` at `A`. -/
theorem hasFDerivAt_gaussianIBObjective {covU covUY : Matrix ι ι ℝ} (hU : covU.PosSemidef)
    (hUY : covUY.PosSemidef) (β : ℝ) (A : Matrix κ ι ℝ) :
    HasFDerivAt (gaussianIBObjective covU covUY β)
      (gaussianRateGradCLM ((1 - β) • ((A * covU * Aᵀ + 1)⁻¹ * A * covU) +
        β • ((A * covUY * Aᵀ + 1)⁻¹ * A * covUY))) A := by
  rw [show gaussianIBObjective covU covUY β =
      fun B ↦ (1 - β) * gaussianLinearRate covU B + β * gaussianLinearRate covUY B from
    funext (gaussianIBObjective_eq_linear_comb covU covUY β)]
  refine (((hasFDerivAt_gaussianLinearRate hU A).const_mul (1 - β)).add
    ((hasFDerivAt_gaussianLinearRate hUY A).const_mul β)).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  rw [add_apply, smul_apply, smul_apply, gaussianRateGradCLM_apply, gaussianRateGradCLM_apply,
    gaussianRateGradCLM_apply, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

private lemma hasDerivAt_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {A H : E} (hf : HasFDerivAt f f' A) :
    HasDerivAt (fun t : ℝ ↦ f (A + t • H)) (f' H) 0 := by
  have hpath : HasDerivAt (fun t : ℝ ↦ A + t • H) H (0 : ℝ) :=
    HasDerivAt.const_add A
      (by simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const H)
  have h0 : A + (0 : ℝ) • H = A := by simp
  exact (h0 ▸ hf).comp_hasDerivAt (0 : ℝ) hpath

/-- Directional derivative of `gaussianIBObjective` along `t ↦ A + t • H` at `t = 0`. -/
theorem hasDerivAt_gaussianIBObjective_add_smul {covU covUY : Matrix ι ι ℝ} (hU : covU.PosSemidef)
    (hUY : covUY.PosSemidef) (β : ℝ) (A H : Matrix κ ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ gaussianIBObjective covU covUY β (A + t • H))
      ((((1 - β) • ((A * covU * Aᵀ + 1)⁻¹ * A * covU) +
          β • ((A * covUY * Aᵀ + 1)⁻¹ * A * covUY)) * Hᵀ).trace) 0 := by
  simpa only [gaussianRateGradCLM_apply] using
    hasDerivAt_comp_add_smul (H := H) (hasFDerivAt_gaussianIBObjective hU hUY β A)

/-- First-order stationarity characterization `fderiv ℝ (gaussianIBObjective ...) A = 0`. -/
theorem fderiv_gaussianIBObjective_eq_zero_iff {covU covUY : Matrix ι ι ℝ} (hU : covU.PosSemidef)
    (hUY : covUY.PosSemidef) (β : ℝ) (A : Matrix κ ι ℝ) :
    fderiv ℝ (gaussianIBObjective covU covUY β) A = 0 ↔
      (1 - β) • ((A * covU * Aᵀ + 1)⁻¹ * A * covU) +
        β • ((A * covUY * Aᵀ + 1)⁻¹ * A * covUY) = 0 := by
  set G := (1 - β) • ((A * covU * Aᵀ + 1)⁻¹ * A * covU) +
    β • ((A * covUY * Aᵀ + 1)⁻¹ * A * covUY)
  have hfev : ∀ H : Matrix κ ι ℝ,
      fderiv ℝ (gaussianIBObjective covU covUY β) A H = (G * Hᵀ).trace := fun H ↦ by
    rw [← gaussianRateGradCLM_apply]
    exact DFunLike.congr_fun (hasFDerivAt_gaussianIBObjective hU hUY β A).fderiv H
  refine ⟨fun h0 ↦ ?_, fun hG ↦ ?_⟩
  · have hG0 : (G * Gᵀ).trace = 0 := by
      have h2 := DFunLike.congr_fun h0 G
      rw [hfev G] at h2
      simpa using h2
    have hsum : ∑ k : κ, ∑ i : ι, G k i ^ 2 = 0 := by
      simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq] using hG0
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      Finset.sum_nonneg fun i _ ↦ sq_nonneg (G k i)).mp hsum
    ext k i
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (G k j)).mp
      (hsq0 k (Finset.mem_univ k)) i (Finset.mem_univ i))
  · ext H
    rw [hfev H, hG, Matrix.zero_mul, Matrix.trace_zero, zero_apply]

/-- Generalized eigenvalue stationarity equivalence (Chechik--Globerson--Tishby--Weiss). -/
theorem gaussianIB_stationarity_iff_eigenEquation [DecidableEq ι] {covU covUY : Matrix ι ι ℝ}
    (hU : covU.PosDef) (hUY : covUY.PosSemidef) {β : ℝ} (hβ : β ≠ 0) (A : Matrix κ ι ℝ) :
    ((1 - β) • ((A * covU * Aᵀ + 1)⁻¹ * A * covU) +
        β • ((A * covUY * Aᵀ + 1)⁻¹ * A * covUY) = 0) ↔
      ((β - 1) / β) • ((A * covUY * Aᵀ + 1) * (A * covU * Aᵀ + 1)⁻¹ * A) =
        A * (covUY * covU⁻¹) := by
  have huU := isUnit_iff_ne_zero.mpr hU.det_pos.ne'
  have huMUY := isUnit_iff_ne_zero.mpr (posDef_mul_transpose_add_one hUY A).det_pos.ne'
  set MU := A * covU * Aᵀ + 1; set MUY := A * covUY * Aᵀ + 1
  refine ⟨fun hstat ↦ ?_, fun heig ↦ ?_⟩
  · have h1 : β • (MUY⁻¹ * A * covUY) = (β - 1) • (MU⁻¹ * A * covU) := sub_eq_zero.mp (by
      rw [← hstat]; module)
    have h2 : A * covUY = ((β - 1) / β) • (MUY * (MU⁻¹ * A * covU)) := by
      calc A * covUY = β⁻¹ • (MUY * (β • (MUY⁻¹ * A * covUY))) := by
            rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hβ, one_smul]
            simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv MUY huMUY, Matrix.one_mul]
        _ = ((β - 1) / β) • (MUY * (MU⁻¹ * A * covU)) := by
            rw [h1, Matrix.mul_smul, smul_smul, div_eq_mul_inv, mul_comm]
    calc ((β - 1) / β) • (MUY * MU⁻¹ * A)
        = (((β - 1) / β) • (MUY * (MU⁻¹ * A * covU))) * covU⁻¹ := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv covU huU,
            Matrix.mul_one]
      _ = A * (covUY * covU⁻¹) := by rw [← h2, Matrix.mul_assoc]
  · have h1 : ((β - 1) / β) • (MUY * (MU⁻¹ * A * covU)) = A * covUY := by
      calc ((β - 1) / β) • (MUY * (MU⁻¹ * A * covU))
          = (((β - 1) / β) • (MUY * MU⁻¹ * A)) * covU := by
            simp only [Matrix.smul_mul, Matrix.mul_assoc]
        _ = A * covUY := by
            rw [heig]
            simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul covU huU, Matrix.mul_one]
    have h2 : (β - 1) • (MU⁻¹ * A * covU) = β • (MUY⁻¹ * A * covUY) := by
      calc (β - 1) • (MU⁻¹ * A * covU)
          = β • (MUY⁻¹ * (((β - 1) / β) • (MUY * (MU⁻¹ * A * covU)))) := by
            rw [Matrix.mul_smul, smul_smul, mul_div_cancel₀ _ hβ, ← Matrix.mul_assoc,
              Matrix.nonsing_inv_mul MUY huMUY, Matrix.one_mul]
        _ = β • (MUY⁻¹ * A * covUY) := by rw [h1]; simp only [Matrix.mul_assoc]
    rw [← h2]; module

end FirstOrderCalculus

/-! ### 3. Critical Trade-off Thresholds and Water-Filling Scale -/

section CritAndScale

/-- Critical trade-off threshold `β_c(λ) = (1 - λ)⁻¹`. -/
def gaussianIBCritBeta (lam : ℝ) : ℝ := (1 - lam)⁻¹

theorem gaussianIBCritBeta_def (lam : ℝ) : gaussianIBCritBeta lam = (1 - lam)⁻¹ := by
  dsimp [gaussianIBCritBeta]

/-- For `lam < 1`, `gaussianIBCritBeta lam < β ↔ 1 < β * (1 - lam)`. -/
theorem gaussianIBCritBeta_lt_iff {lam β : ℝ} (hlam : lam < 1) :
    gaussianIBCritBeta lam < β ↔ 1 < β * (1 - lam) := by
  rw [gaussianIBCritBeta_def, inv_lt_iff_one_lt_mul₀ (sub_pos.mpr hlam), mul_comm]

/-- For `lam < 1`, `β ≤ gaussianIBCritBeta lam ↔ β * (1 - lam) ≤ 1`. -/
theorem le_gaussianIBCritBeta_iff {lam β : ℝ} (hlam : lam < 1) :
    β ≤ gaussianIBCritBeta lam ↔ β * (1 - lam) ≤ 1 := by
  rw [← not_lt, ← not_lt, gaussianIBCritBeta_lt_iff hlam]

/-- Water-filling scale `√((β * (1 - λ) - 1) / (λ * normSq))` if `1 < β * (1 - λ)`, else `0`.
-/
def gaussianIBScale (β lam normSq : ℝ) : ℝ :=
  if 1 < β * (1 - lam) then Real.sqrt ((β * (1 - lam) - 1) / (lam * normSq)) else 0

theorem gaussianIBScale_def (β lam normSq : ℝ) : gaussianIBScale β lam normSq =
    if 1 < β * (1 - lam) then Real.sqrt ((β * (1 - lam) - 1) / (lam * normSq)) else 0 := by
  dsimp [gaussianIBScale]

/-- Nonnegativity of `gaussianIBScale`. -/
theorem gaussianIBScale_nonneg (β lam normSq : ℝ) : 0 ≤ gaussianIBScale β lam normSq := by
  rw [gaussianIBScale_def]; split_ifs <;> positivity

/-- Evaluation of `gaussianIBScale` when `β * (1 - lam) ≤ 1`. -/
theorem gaussianIBScale_of_le {β lam : ℝ} (h : β * (1 - lam) ≤ 1) (normSq : ℝ) :
    gaussianIBScale β lam normSq = 0 := by
  rw [gaussianIBScale_def, ite_eq_right_iff]; intro hlt; linarith

/-- Evaluation of `gaussianIBScale` when `1 < β * (1 - lam)`. -/
theorem gaussianIBScale_of_lt {β lam : ℝ} (h : 1 < β * (1 - lam)) (normSq : ℝ) :
    gaussianIBScale β lam normSq = Real.sqrt ((β * (1 - lam) - 1) / (lam * normSq)) := by
  rw [gaussianIBScale_def, ite_eq_left_iff]; intro hnot; exact absurd h hnot

/-- Eigenvector-normalization invariance of `gaussianIBScale` under `v ↦ c • v` (`0 < c`). -/
theorem gaussianIBScale_smul_vec {ι : Type*} [Fintype ι] (β lam : ℝ) (covU : Matrix ι ι ℝ)
    (v : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    gaussianIBScale β lam ((c • v) ⬝ᵥ (covU *ᵥ (c • v))) • (c • v) =
      gaussianIBScale β lam (v ⬝ᵥ (covU *ᵥ v)) • v := by
  have hq : (c • v) ⬝ᵥ (covU *ᵥ (c • v)) = c ^ 2 * (v ⬝ᵥ (covU *ᵥ v)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  rw [gaussianIBScale_def, gaussianIBScale_def]; split_ifs with hact
  · rw [hq, smul_smul]; congr 1
    rw [show (β * (1 - lam) - 1) / (lam * (c ^ 2 * (v ⬝ᵥ (covU *ᵥ v)))) =
        ((β * (1 - lam) - 1) / (lam * (v ⬝ᵥ (covU *ᵥ v)))) * (c⁻¹ * c⁻¹) by
      have hc0 := hc.ne'; field_simp [hc0],
      Real.sqrt_mul' _ (mul_self_nonneg c⁻¹), Real.sqrt_mul_self (inv_nonneg.mpr hc.le),
      mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  · simp

end CritAndScale

end InformationTheory
