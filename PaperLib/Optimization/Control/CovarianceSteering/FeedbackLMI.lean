module

public import TauCeti.Analysis.Matrix.SchurComplement

/-!
# Affine-Feedback Covariance Steering LMI Reparametrization

This module develops domain-agnostic discrete-time affine-feedback covariance steering and its
exact semidefinite-programming linear matrix inequality (LMI) reparametrization over arbitrary
finite state and control coordinate types `ι` and `κ`, including rank-deficient state covariances
via the Moore–Penrose covariance pseudoinverse `Matrix.covariancePseudoInverse`:

1. **Feedback-step covariance dynamics and stage costs**: closed-loop covariance update
   `PaperLib.Matrix.covSteeringStep`, reparametrized affine SDP covariance update
   `PaperLib.Matrix.covSteeringAffineStep`, quadratic feedback control stage cost
   `PaperLib.Matrix.covSteeringFeedbackCost`, SDP stage cost
   `PaperLib.Matrix.covSteeringSdpStageCost`, and pseudoinverse gain/noise recovery maps
   `PaperLib.Matrix.covSteeringGainOfLMI` and `PaperLib.Matrix.covSteeringNoiseOfLMI` with
   nonsingular specializations for positive-definite state covariance `C`.
2. **Exact bidirectional LMI equivalence**: forward lifting `(K, Cu) ↦ (K * C, K * C * Kᵀ + Cu)`
   into `(Matrix.fromBlocks Y S Sᵀ C).PosSemidef`, backward generalized Schur-complement recovery
   without assuming `C.PosDef`, and the exact existential equivalence
   `PaperLib.Matrix.exists_covSteering_feedback_iff_fromBlocks_posSemidef`.
3. **Convexity and Frobenius/entrywise compactness bounds**: convexity of the block LMI cone
   `PaperLib.Matrix.convex_setOf_fromBlocks_posSemidef` and SDP stage cost
   `PaperLib.Matrix.convexOn_covSteeringSdpStageCost`, together with entrywise Cauchy–Schwarz
   bounds `S i j ^ 2 ≤ Y i i * C j j` and `M i j ^ 2 ≤ M i i * M j j` and Frobenius-trace bounds
   `(Sᵀ * S).trace ≤ Y.trace * C.trace` and `(Mᵀ * M).trace ≤ M.trace ^ 2`.
4. **Concrete witnesses**: a singular `Fin 2` covariance transition (`C = diagonal ![1, 0]`,
   `det C = 0`) steered in one step to `1` with exact pseudoinverse gain/noise recovery, and a
   `Fin 1` sharpness witness showing that dropping `(Matrix.fromBlocks Y S Sᵀ C).PosSemidef` makes
   the affine-step stage cost unbounded below.

## Main declarations

* Operators and costs: `PaperLib.Matrix.covSteeringStep`, `PaperLib.Matrix.covSteeringAffineStep`,
  `PaperLib.Matrix.covSteeringFeedbackCost`, `PaperLib.Matrix.covSteeringSdpStageCost`,
  `PaperLib.Matrix.covSteeringGainOfLMI`, `PaperLib.Matrix.covSteeringNoiseOfLMI`,
  `PaperLib.Matrix.posSemidef_covSteeringStep`, `PaperLib.Matrix.covSteeringFeedbackCost_nonneg`.
* Bidirectional LMI equivalence: `PaperLib.Matrix.posSemidef_fromBlocks_covSteering`,
  `PaperLib.Matrix.covSteeringAffineStep_mul_eq_of_isSymm`,
  `PaperLib.Matrix.covSteeringAffineStep_mul_eq`,
  `PaperLib.Matrix.covSteeringSdpStageCost_eq_feedbackCost`,
  `PaperLib.Matrix.posSemidef_topLeft_of_fromBlocks`,
  `PaperLib.Matrix.posSemidef_botRight_of_fromBlocks`,
  `PaperLib.Matrix.posSemidef_covSteeringNoiseOfLMI`,
  `PaperLib.Matrix.covSteeringGainOfLMI_mul_self`,
  `PaperLib.Matrix.covSteeringGainOfLMI_quad_add_noise`,
  `PaperLib.Matrix.covSteeringStep_of_posSemidef_fromBlocks`,
  `PaperLib.Matrix.covSteeringFeedbackCost_of_posSemidef_fromBlocks`,
  `PaperLib.Matrix.posSemidef_covSteeringAffineStep`,
  `PaperLib.Matrix.covSteeringSdpStageCost_nonneg_of_posSemidef_fromBlocks`,
  `PaperLib.Matrix.exists_covSteering_feedback_iff_fromBlocks_posSemidef`,
  `PaperLib.Matrix.exists_covSteering_feedback_iff_fromBlocks_posSemidef_of_posSemidef`.
* Convexity and compactness bounds: `PaperLib.Matrix.convex_setOf_fromBlocks_posSemidef`,
  `PaperLib.Matrix.convexOn_covSteeringSdpStageCost`,
  `PaperLib.Matrix.sq_apply_le_of_posSemidef_fromBlocks`,
  `PaperLib.Matrix.trace_transpose_mul_self_le_of_posSemidef_fromBlocks`,
  `PaperLib.Matrix.sq_apply_le_diag_mul_diag_of_posSemidef`,
  `PaperLib.Matrix.trace_transpose_mul_self_le_sq_trace_of_posSemidef`.
* Concrete witnesses: `PaperLib.Matrix.exists_singular_covSteering_lmi_recovery_fin_two`,
  `PaperLib.Matrix.exists_covSteeringAffineStep_stageCost_lt_fin_one`.

## References

* Haruto Nakashima, Siddhartha Ganguly, Kenji Kashima, *Unbalanced Optimal Transport and Density
  Control for Discrete-Time Linear Systems*, arXiv:2605.06391 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Feedback-step covariance operators, stage costs, and LMI recovery maps -/

section StepAndCost

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- One-step state covariance propagation `(A + B * K) * C * (A + B * K)ᵀ + B * Cu * Bᵀ` under
discrete-time linear state feedback `K` and independent control noise covariance `Cu`. -/
def covSteeringStep (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (K : Matrix κ ι ℝ)
    (C : Matrix ι ι ℝ) (Cu : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  (A + B * K) * C * (A + B * K)ᵀ + B * Cu * Bᵀ

/-- Definitional expansion of `PaperLib.Matrix.covSteeringStep`. -/
lemma covSteeringStep_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (K : Matrix κ ι ℝ)
    (C : Matrix ι ι ℝ) (Cu : Matrix κ κ ℝ) :
    covSteeringStep A B K C Cu = (A + B * K) * C * (A + B * K)ᵀ + B * Cu * Bᵀ := by
  rfl

@[simp, grind =]
lemma covSteeringStep_zero_cov (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (K : Matrix κ ι ℝ)
    (Cu : Matrix κ κ ℝ) :
    covSteeringStep A B K 0 Cu = B * Cu * Bᵀ := by
  simp [covSteeringStep_def]

@[simp, grind =]
lemma covSteeringStep_zero_noise (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (K : Matrix κ ι ℝ)
    (C : Matrix ι ι ℝ) :
    covSteeringStep A B K C 0 = (A + B * K) * C * (A + B * K)ᵀ := by
  simp [covSteeringStep_def]

@[simp, grind =]
lemma covSteeringStep_zero_gain (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C : Matrix ι ι ℝ) (Cu : Matrix κ κ ℝ) :
    covSteeringStep A B 0 C Cu = A * C * Aᵀ + B * Cu * Bᵀ := by
  simp [covSteeringStep_def]

@[simp, grind =]
lemma covSteeringStep_zero_input (A : Matrix ι ι ℝ) (K : Matrix κ ι ℝ)
    (C : Matrix ι ι ℝ) (Cu : Matrix κ κ ℝ) :
    covSteeringStep A (0 : Matrix ι κ ℝ) K C Cu = A * C * Aᵀ := by
  simp [covSteeringStep_def]

/-- Linearized SDP covariance propagation `A * C * Aᵀ + B * S * Aᵀ + A * Sᵀ * Bᵀ + B * Y * Bᵀ`
in the cross-moment variable `S = K * C` and total control-moment variable
`Y = K * C * Kᵀ + Cu`. -/
def covSteeringAffineStep (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C : Matrix ι ι ℝ) (S : Matrix κ ι ℝ) (Y : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  A * C * Aᵀ + B * S * Aᵀ + A * Sᵀ * Bᵀ + B * Y * Bᵀ

/-- Definitional expansion of `PaperLib.Matrix.covSteeringAffineStep`. -/
lemma covSteeringAffineStep_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C : Matrix ι ι ℝ) (S : Matrix κ ι ℝ) (Y : Matrix κ κ ℝ) :
    covSteeringAffineStep A B C S Y =
      A * C * Aᵀ + B * S * Aᵀ + A * Sᵀ * Bᵀ + B * Y * Bᵀ := by
  rfl

/-- At zero moment matrices `(0, 0, 0)`, `PaperLib.Matrix.covSteeringAffineStep A B 0 0 0`
vanishes. -/
@[grind =]
lemma covSteeringAffineStep_zero (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) :
    covSteeringAffineStep A B (0 : Matrix ι ι ℝ) (0 : Matrix κ ι ℝ) (0 : Matrix κ κ ℝ) = 0 := by
  simp [covSteeringAffineStep_def]

@[simp, grind =]
lemma covSteeringAffineStep_zero_cross (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C : Matrix ι ι ℝ) (Y : Matrix κ κ ℝ) :
    covSteeringAffineStep A B C 0 Y = A * C * Aᵀ + B * Y * Bᵀ := by
  simp [covSteeringAffineStep_def]

@[simp, grind =]
lemma covSteeringAffineStep_zero_input (A : Matrix ι ι ℝ)
    (C : Matrix ι ι ℝ) (S : Matrix κ ι ℝ) (Y : Matrix κ κ ℝ) :
    covSteeringAffineStep A (0 : Matrix ι κ ℝ) C S Y = A * C * Aᵀ := by
  simp [covSteeringAffineStep_def]

/-- `PaperLib.Matrix.covSteeringAffineStep A B` is additive in the moment triple `(C, S, Y)`. -/
theorem covSteeringAffineStep_add (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C₁ C₂ : Matrix ι ι ℝ) (S₁ S₂ : Matrix κ ι ℝ) (Y₁ Y₂ : Matrix κ κ ℝ) :
    covSteeringAffineStep A B (C₁ + C₂) (S₁ + S₂) (Y₁ + Y₂) =
      covSteeringAffineStep A B C₁ S₁ Y₁ + covSteeringAffineStep A B C₂ S₂ Y₂ := by
  simp only [covSteeringAffineStep_def, transpose_add, Matrix.mul_add, Matrix.add_mul]
  abel

/-- `PaperLib.Matrix.covSteeringAffineStep A B` commutes with scalar multiplication in
`(C, S, Y)`. -/
theorem covSteeringAffineStep_smul (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (c : ℝ)
    (C : Matrix ι ι ℝ) (S : Matrix κ ι ℝ) (Y : Matrix κ κ ℝ) :
    covSteeringAffineStep A B (c • C) (c • S) (c • Y) =
      c • covSteeringAffineStep A B C S Y := by
  simp only [covSteeringAffineStep_def, transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add]

/-- Expected squared Euclidean control stage cost `‖v‖ ^ 2 + (K * C * Kᵀ).trace + Cu.trace` for
feedforward mean `v`, feedback gain `K`, state covariance `C`, and injected noise covariance
`Cu`. -/
def covSteeringFeedbackCost (v : EuclideanSpace ℝ κ) (K : Matrix κ ι ℝ)
    (C : Matrix ι ι ℝ) (Cu : Matrix κ κ ℝ) : ℝ :=
  ‖v‖ ^ 2 + (K * C * Kᵀ).trace + Cu.trace

/-- Definitional expansion of `PaperLib.Matrix.covSteeringFeedbackCost`. -/
lemma covSteeringFeedbackCost_def (v : EuclideanSpace ℝ κ) (K : Matrix κ ι ℝ)
    (C : Matrix ι ι ℝ) (Cu : Matrix κ κ ℝ) :
    covSteeringFeedbackCost v K C Cu = ‖v‖ ^ 2 + (K * C * Kᵀ).trace + Cu.trace := by
  rfl

@[simp, grind =]
lemma covSteeringFeedbackCost_zero_mean (K : Matrix κ ι ℝ)
    (C : Matrix ι ι ℝ) (Cu : Matrix κ κ ℝ) :
    covSteeringFeedbackCost 0 K C Cu = (K * C * Kᵀ).trace + Cu.trace := by
  simp [covSteeringFeedbackCost_def]

@[simp, grind =]
lemma covSteeringFeedbackCost_zero_gain (v : EuclideanSpace ℝ κ)
    (C : Matrix ι ι ℝ) (Cu : Matrix κ κ ℝ) :
    covSteeringFeedbackCost v (0 : Matrix κ ι ℝ) C Cu = ‖v‖ ^ 2 + Cu.trace := by
  simp [covSteeringFeedbackCost_def]

@[simp, grind =]
lemma covSteeringFeedbackCost_zero_cov (v : EuclideanSpace ℝ κ) (K : Matrix κ ι ℝ)
    (Cu : Matrix κ κ ℝ) :
    covSteeringFeedbackCost v K 0 Cu = ‖v‖ ^ 2 + Cu.trace := by
  simp [covSteeringFeedbackCost_def]

@[simp, grind =]
lemma covSteeringFeedbackCost_zero_noise (v : EuclideanSpace ℝ κ) (K : Matrix κ ι ℝ)
    (C : Matrix ι ι ℝ) :
    covSteeringFeedbackCost v K C 0 = ‖v‖ ^ 2 + (K * C * Kᵀ).trace := by
  simp [covSteeringFeedbackCost_def]

/-- Positive semidefiniteness of `C` and `Cu` is preserved by `PaperLib.Matrix.covSteeringStep`. -/
theorem posSemidef_covSteeringStep (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (K : Matrix κ ι ℝ)
    {C : Matrix ι ι ℝ} {Cu : Matrix κ κ ℝ} (hC : C.PosSemidef) (hCu : Cu.PosSemidef) :
    (covSteeringStep A B K C Cu).PosSemidef := by
  rw [covSteeringStep_def, ← conjTranspose_eq_transpose_of_trivial (A + B * K),
    ← conjTranspose_eq_transpose_of_trivial B]
  exact (hC.mul_mul_conjTranspose_same (A + B * K)).add (hCu.mul_mul_conjTranspose_same B)

/-- Alias for `PaperLib.Matrix.posSemidef_covSteeringStep`. -/
theorem PosSemidef.covSteeringStep (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (K : Matrix κ ι ℝ)
    {C : Matrix ι ι ℝ} {Cu : Matrix κ κ ℝ} (hC : C.PosSemidef) (hCu : Cu.PosSemidef) :
    (covSteeringStep A B K C Cu).PosSemidef :=
  posSemidef_covSteeringStep A B K hC hCu

/-- When `C` and `Cu` are positive semidefinite, the feedback control stage cost
`PaperLib.Matrix.covSteeringFeedbackCost v K C Cu` is nonnegative. -/
theorem covSteeringFeedbackCost_nonneg (v : EuclideanSpace ℝ κ) (K : Matrix κ ι ℝ)
    {C : Matrix ι ι ℝ} {Cu : Matrix κ κ ℝ} (hC : C.PosSemidef) (hCu : Cu.PosSemidef) :
    0 ≤ covSteeringFeedbackCost v K C Cu := by
  rw [covSteeringFeedbackCost_def, ← conjTranspose_eq_transpose_of_trivial K]
  exact add_nonneg (add_nonneg (sq_nonneg ‖v‖) (hC.mul_mul_conjTranspose_same K).trace_nonneg)
    hCu.trace_nonneg

end StepAndCost

section SdpStageCost

variable {κ : Type*} [Fintype κ]

/-- Convex SDP stage cost `‖v‖ ^ 2 + Y.trace` in the feedforward control mean `v` and upper-left
moment matrix `Y`. -/
def covSteeringSdpStageCost (v : EuclideanSpace ℝ κ) (Y : Matrix κ κ ℝ) : ℝ :=
  ‖v‖ ^ 2 + Y.trace

/-- Definitional expansion of `PaperLib.Matrix.covSteeringSdpStageCost`. -/
lemma covSteeringSdpStageCost_def (v : EuclideanSpace ℝ κ) (Y : Matrix κ κ ℝ) :
    covSteeringSdpStageCost v Y = ‖v‖ ^ 2 + Y.trace := by
  rfl

@[simp, grind =]
lemma covSteeringSdpStageCost_zero_mean (Y : Matrix κ κ ℝ) :
    covSteeringSdpStageCost 0 Y = Y.trace := by
  simp [covSteeringSdpStageCost_def]

@[simp, grind =]
lemma covSteeringSdpStageCost_zero_matrix (v : EuclideanSpace ℝ κ) :
    covSteeringSdpStageCost v 0 = ‖v‖ ^ 2 := by
  simp [covSteeringSdpStageCost_def]

/-- When `Y` is positive semidefinite, `PaperLib.Matrix.covSteeringSdpStageCost v Y` is
nonnegative. -/
theorem covSteeringSdpStageCost_nonneg (v : EuclideanSpace ℝ κ) {Y : Matrix κ κ ℝ}
    (hY : Y.PosSemidef) :
    0 ≤ covSteeringSdpStageCost v Y :=
  add_nonneg (sq_nonneg ‖v‖) hY.trace_nonneg

end SdpStageCost

section RecoveryMaps

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Feedback gain `S * C.covariancePseudoInverse` recovered from an LMI pair `(S, C)`, handling
singular state covariances via the Moore–Penrose covariance pseudoinverse. -/
def covSteeringGainOfLMI (S : Matrix κ ι ℝ) (C : Matrix ι ι ℝ) : Matrix κ ι ℝ :=
  S * C.covariancePseudoInverse

/-- Definitional expansion of `PaperLib.Matrix.covSteeringGainOfLMI`. -/
lemma covSteeringGainOfLMI_def (S : Matrix κ ι ℝ) (C : Matrix ι ι ℝ) :
    covSteeringGainOfLMI S C = S * C.covariancePseudoInverse := by
  rfl

@[simp, grind =]
lemma covSteeringGainOfLMI_zero_left (C : Matrix ι ι ℝ) :
    covSteeringGainOfLMI (0 : Matrix κ ι ℝ) C = 0 := by
  simp [covSteeringGainOfLMI_def]

@[simp, grind =]
lemma covSteeringGainOfLMI_zero_right (S : Matrix κ ι ℝ) :
    covSteeringGainOfLMI S (0 : Matrix ι ι ℝ) = 0 := by
  simp [covSteeringGainOfLMI_def]

@[simp]
lemma covSteeringGainOfLMI_of_not_posSemidef (S : Matrix κ ι ℝ) {C : Matrix ι ι ℝ}
    (hC : ¬ C.PosSemidef) :
    covSteeringGainOfLMI S C = 0 := by
  simp [covSteeringGainOfLMI_def, hC]

/-- For positive-definite `C`, `PaperLib.Matrix.covSteeringGainOfLMI S C` reduces to `S * C⁻¹`. -/
@[simp]
theorem covSteeringGainOfLMI_of_posDef (S : Matrix κ ι ℝ) {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    covSteeringGainOfLMI S C = S * C⁻¹ := by
  rw [covSteeringGainOfLMI_def, covariancePseudoInverse_of_posDef hC]

/-- Injected control-noise covariance `Y - S * C.covariancePseudoInverse * Sᵀ` recovered as the
generalized Schur complement of `C` in `Matrix.fromBlocks Y S Sᵀ C`. -/
def covSteeringNoiseOfLMI (Y : Matrix κ κ ℝ) (S : Matrix κ ι ℝ) (C : Matrix ι ι ℝ) :
    Matrix κ κ ℝ :=
  Y - S * C.covariancePseudoInverse * Sᵀ

/-- Definitional expansion of `PaperLib.Matrix.covSteeringNoiseOfLMI`. -/
lemma covSteeringNoiseOfLMI_def (Y : Matrix κ κ ℝ) (S : Matrix κ ι ℝ) (C : Matrix ι ι ℝ) :
    covSteeringNoiseOfLMI Y S C = Y - S * C.covariancePseudoInverse * Sᵀ := by
  rfl

@[simp, grind =]
lemma covSteeringNoiseOfLMI_zero_cross (Y : Matrix κ κ ℝ) (C : Matrix ι ι ℝ) :
    covSteeringNoiseOfLMI Y (0 : Matrix κ ι ℝ) C = Y := by
  simp [covSteeringNoiseOfLMI_def]

@[simp, grind =]
lemma covSteeringNoiseOfLMI_zero_cov (Y : Matrix κ κ ℝ) (S : Matrix κ ι ℝ) :
    covSteeringNoiseOfLMI Y S (0 : Matrix ι ι ℝ) = Y := by
  simp [covSteeringNoiseOfLMI_def]

@[simp]
lemma covSteeringNoiseOfLMI_of_not_posSemidef (Y : Matrix κ κ ℝ) (S : Matrix κ ι ℝ)
    {C : Matrix ι ι ℝ} (hC : ¬ C.PosSemidef) :
    covSteeringNoiseOfLMI Y S C = Y := by
  simp [covSteeringNoiseOfLMI_def, hC]

/-- For positive-definite `C`, `PaperLib.Matrix.covSteeringNoiseOfLMI Y S C` reduces to
`Y - S * C⁻¹ * Sᵀ`. -/
@[simp]
theorem covSteeringNoiseOfLMI_of_posDef (Y : Matrix κ κ ℝ) (S : Matrix κ ι ℝ)
    {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    covSteeringNoiseOfLMI Y S C = Y - S * C⁻¹ * Sᵀ := by
  rw [covSteeringNoiseOfLMI_def, covariancePseudoInverse_of_posDef hC]

end RecoveryMaps

/-! ### 2. Exact bidirectional LMI reparametrization -/

section ForwardLMI

/-- Forward LMI lifting: for positive-semidefinite `C` and `Cu` and any feedback gain `K`, the
partitioned moment matrix `Matrix.fromBlocks (K * C * Kᵀ + Cu) (K * C) (K * C)ᵀ C` is positive
semidefinite. -/
theorem posSemidef_fromBlocks_covSteering {ι κ : Type*} [Fintype ι] [Finite κ] (K : Matrix κ ι ℝ)
    {C : Matrix ι ι ℝ} {Cu : Matrix κ κ ℝ} (hC : C.PosSemidef) (hCu : Cu.PosSemidef) :
    (fromBlocks (K * C * Kᵀ + Cu) (K * C) (K * C)ᵀ C).PosSemidef := by
  have := Fintype.ofFinite κ
  have hCsym : Cᵀ = C := isHermitian_iff_isSymm.mp hC.isHermitian
  have hKC : (K * C * Kᵀ + Cu).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial K]
    exact ((hC.mul_mul_conjTranspose_same K).add hCu).isHermitian
  have hHerm : (fromBlocks (K * C * Kᵀ + Cu) (K * C) (K * C)ᵀ C).IsHermitian := by
    rw [isHermitian_fromBlocks_iff]
    exact ⟨hKC, conjTranspose_eq_transpose_of_trivial (K * C),
      (conjTranspose_eq_transpose_of_trivial (K * C)ᵀ).trans (transpose_transpose _),
      hC.isHermitian⟩
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
  let w₁ : κ → ℝ := w ∘ Sum.inl
  let w₂ : ι → ℝ := w ∘ Sum.inr
  have hw : w = Sum.elim w₁ w₂ := by
    ext x; cases x <;> rfl
  rw [hw, star_trivial, fromBlocks_mulVec, dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hquad :
      w₁ ⬝ᵥ ((K * C * Kᵀ + Cu) *ᵥ w₁ + (K * C) *ᵥ w₂) +
          w₂ ⬝ᵥ ((K * C)ᵀ *ᵥ w₁ + C *ᵥ w₂) =
        star (Kᵀ *ᵥ w₁ + w₂) ⬝ᵥ (C *ᵥ (Kᵀ *ᵥ w₁ + w₂)) +
          star w₁ ⬝ᵥ (Cu *ᵥ w₁) := by
    simp only [star_trivial, transpose_mul, hCsym, add_mulVec, dotProduct_add,
      ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, add_vecMul, add_dotProduct]
    abel
  rw [hquad]
  exact add_nonneg (hC.dotProduct_mulVec_nonneg (Kᵀ *ᵥ w₁ + w₂)) (hCu.dotProduct_mulVec_nonneg w₁)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Under the reparametrization `S = K * C` and `Y = K * C * Kᵀ + Cu` with symmetric `C`,
`PaperLib.Matrix.covSteeringAffineStep` agrees identically with
`PaperLib.Matrix.covSteeringStep`. -/
theorem covSteeringAffineStep_mul_eq_of_isSymm (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (K : Matrix κ ι ℝ) {C : Matrix ι ι ℝ} (hC : C.IsSymm) (Cu : Matrix κ κ ℝ) :
    covSteeringAffineStep A B C (K * C) (K * C * Kᵀ + Cu) =
      covSteeringStep A B K C Cu := by
  have hCsym : Cᵀ = C := hC
  simp only [covSteeringAffineStep_def, covSteeringStep_def, transpose_add, transpose_mul, hCsym,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- Under the reparametrization `S = K * C` and `Y = K * C * Kᵀ + Cu` with symmetric
positive-semidefinite `C`, `PaperLib.Matrix.covSteeringAffineStep` agrees identically with
`PaperLib.Matrix.covSteeringStep`. -/
theorem covSteeringAffineStep_mul_eq (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (K : Matrix κ ι ℝ)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (Cu : Matrix κ κ ℝ) :
    covSteeringAffineStep A B C (K * C) (K * C * Kᵀ + Cu) =
      covSteeringStep A B K C Cu :=
  covSteeringAffineStep_mul_eq_of_isSymm A B K (isHermitian_iff_isSymm.mp hC.isHermitian) Cu

/-- Under `Y = K * C * Kᵀ + Cu`, the SDP stage cost `PaperLib.Matrix.covSteeringSdpStageCost v Y`
equals `PaperLib.Matrix.covSteeringFeedbackCost v K C Cu`. -/
theorem covSteeringSdpStageCost_eq_feedbackCost (v : EuclideanSpace ℝ κ) (K : Matrix κ ι ℝ)
    (C : Matrix ι ι ℝ) (Cu : Matrix κ κ ℝ) :
    covSteeringSdpStageCost v (K * C * Kᵀ + Cu) = covSteeringFeedbackCost v K C Cu := by
  simp [covSteeringSdpStageCost_def, covSteeringFeedbackCost_def, add_assoc]

end ForwardLMI

section BackwardPrincipalBlocks

variable {ι κ : Type*}

/-- Positive semidefiniteness of `Matrix.fromBlocks Y S Sᵀ C` implies `Y.PosSemidef`. -/
theorem posSemidef_topLeft_of_fromBlocks {Y : Matrix κ κ ℝ} {S : Matrix κ ι ℝ} {C : Matrix ι ι ℝ}
    (hLMI : (fromBlocks Y S Sᵀ C).PosSemidef) :
    Y.PosSemidef := by
  simpa using hLMI.toBlocks₁₁

/-- Positive semidefiniteness of `Matrix.fromBlocks Y S Sᵀ C` implies `C.PosSemidef`. -/
theorem posSemidef_botRight_of_fromBlocks {Y : Matrix κ κ ℝ} {S : Matrix κ ι ℝ} {C : Matrix ι ι ℝ}
    (hLMI : (fromBlocks Y S Sᵀ C).PosSemidef) :
    C.PosSemidef := by
  simpa using hLMI.toBlocks₂₂

end BackwardPrincipalBlocks

section BackwardRecovery

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Generalized Schur-complement positivity: if `(Matrix.fromBlocks Y S Sᵀ C).PosSemidef`, then
`PaperLib.Matrix.covSteeringNoiseOfLMI Y S C` is positive semidefinite without requiring
`C.PosDef`. -/
theorem posSemidef_covSteeringNoiseOfLMI {Y : Matrix κ κ ℝ} {S : Matrix κ ι ℝ} {C : Matrix ι ι ℝ}
    (hLMI : (fromBlocks Y S Sᵀ C).PosSemidef) :
    (covSteeringNoiseOfLMI Y S C).PosSemidef := by
  have hLMI' : (fromBlocks Y S Sᴴ C).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hLMI
  simpa only [covSteeringNoiseOfLMI_def, conjTranspose_eq_transpose_of_trivial] using
    hLMI'.schur_complement₂₂_covariancePseudoInverse

/-- Kernel-inclusion cancellation: if `(Matrix.fromBlocks Y S Sᵀ C).PosSemidef`, then
`PaperLib.Matrix.covSteeringGainOfLMI S C * C = S` even when `C` is singular. -/
theorem covSteeringGainOfLMI_mul_self {Y : Matrix κ κ ℝ} {S : Matrix κ ι ℝ} {C : Matrix ι ι ℝ}
    (hLMI : (fromBlocks Y S Sᵀ C).PosSemidef) :
    covSteeringGainOfLMI S C * C = S := by
  simpa only [covSteeringGainOfLMI_def, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂] using
    hLMI.toBlocks₁₂_mul_covariancePseudoInverse_mul

/-- Exact decomposition `K * C * Kᵀ + Cu = Y` for the pseudoinverse gain and generalized Schur
complement extracted from `(Matrix.fromBlocks Y S Sᵀ C).PosSemidef`. -/
theorem covSteeringGainOfLMI_quad_add_noise {Y : Matrix κ κ ℝ} {S : Matrix κ ι ℝ}
    {C : Matrix ι ι ℝ} (hLMI : (fromBlocks Y S Sᵀ C).PosSemidef) :
    covSteeringGainOfLMI S C * C * (covSteeringGainOfLMI S C)ᵀ +
        covSteeringNoiseOfLMI Y S C = Y := by
  have hpinv_sym : C.covariancePseudoInverseᵀ = C.covariancePseudoInverse :=
    isHermitian_iff_isSymm.mp (posSemidef_covariancePseudoInverse C).isHermitian
  calc
    covSteeringGainOfLMI S C * C * (covSteeringGainOfLMI S C)ᵀ + covSteeringNoiseOfLMI Y S C
      = S * (covSteeringGainOfLMI S C)ᵀ + covSteeringNoiseOfLMI Y S C := by
          rw [covSteeringGainOfLMI_mul_self hLMI]
    _ = S * C.covariancePseudoInverse * Sᵀ + (Y - S * C.covariancePseudoInverse * Sᵀ) := by
          rw [covSteeringGainOfLMI_def, covSteeringNoiseOfLMI_def, transpose_mul, hpinv_sym,
            Matrix.mul_assoc]
    _ = Y := add_sub_cancel _ _

end BackwardRecovery

section BackwardStepAndEquivalence

/-- If `(Matrix.fromBlocks Y S Sᵀ C).PosSemidef`, then
`0 ≤ PaperLib.Matrix.covSteeringSdpStageCost v Y`. -/
theorem covSteeringSdpStageCost_nonneg_of_posSemidef_fromBlocks {ι κ : Type*} [Fintype κ]
    (v : EuclideanSpace ℝ κ) {Y : Matrix κ κ ℝ} {S : Matrix κ ι ℝ} {C : Matrix ι ι ℝ}
    (hLMI : (fromBlocks Y S Sᵀ C).PosSemidef) :
    0 ≤ covSteeringSdpStageCost v Y :=
  covSteeringSdpStageCost_nonneg v (posSemidef_topLeft_of_fromBlocks hLMI)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Exact covariance-step recovery: when `(Matrix.fromBlocks Y S Sᵀ C).PosSemidef`, evaluating
`PaperLib.Matrix.covSteeringStep` at `PaperLib.Matrix.covSteeringGainOfLMI S C` and
`PaperLib.Matrix.covSteeringNoiseOfLMI Y S C` reproduces
`PaperLib.Matrix.covSteeringAffineStep A B C S Y`. -/
theorem covSteeringStep_of_posSemidef_fromBlocks [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {Y : Matrix κ κ ℝ} {S : Matrix κ ι ℝ} {C : Matrix ι ι ℝ}
    (hLMI : (fromBlocks Y S Sᵀ C).PosSemidef) :
    covSteeringStep A B (covSteeringGainOfLMI S C) C (covSteeringNoiseOfLMI Y S C) =
      covSteeringAffineStep A B C S Y := by
  rw [← covSteeringAffineStep_mul_eq A B (covSteeringGainOfLMI S C)
    (posSemidef_botRight_of_fromBlocks hLMI) (covSteeringNoiseOfLMI Y S C),
    covSteeringGainOfLMI_quad_add_noise hLMI, covSteeringGainOfLMI_mul_self hLMI]

/-- Exact stage-cost recovery: when `(Matrix.fromBlocks Y S Sᵀ C).PosSemidef`, evaluating
`PaperLib.Matrix.covSteeringFeedbackCost` at `PaperLib.Matrix.covSteeringGainOfLMI S C` and
`PaperLib.Matrix.covSteeringNoiseOfLMI Y S C` reproduces
`PaperLib.Matrix.covSteeringSdpStageCost v Y`. -/
theorem covSteeringFeedbackCost_of_posSemidef_fromBlocks [DecidableEq ι]
    (v : EuclideanSpace ℝ κ) {Y : Matrix κ κ ℝ} {S : Matrix κ ι ℝ} {C : Matrix ι ι ℝ}
    (hLMI : (fromBlocks Y S Sᵀ C).PosSemidef) :
    covSteeringFeedbackCost v (covSteeringGainOfLMI S C) C (covSteeringNoiseOfLMI Y S C) =
      covSteeringSdpStageCost v Y := by
  rw [← covSteeringSdpStageCost_eq_feedbackCost, covSteeringGainOfLMI_quad_add_noise hLMI]

/-- If `(Matrix.fromBlocks Y S Sᵀ C).PosSemidef`, then
`PaperLib.Matrix.covSteeringAffineStep A B C S Y` is positive semidefinite. -/
theorem posSemidef_covSteeringAffineStep (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {Y : Matrix κ κ ℝ} {S : Matrix κ ι ℝ} {C : Matrix ι ι ℝ}
    (hLMI : (fromBlocks Y S Sᵀ C).PosSemidef) :
    (covSteeringAffineStep A B C S Y).PosSemidef := by
  classical
  rw [← covSteeringStep_of_posSemidef_fromBlocks A B hLMI]
  exact posSemidef_covSteeringStep A B (covSteeringGainOfLMI S C)
    (posSemidef_botRight_of_fromBlocks hLMI) (posSemidef_covSteeringNoiseOfLMI hLMI)

/-- **Exact affine-feedback covariance steering LMI equivalence**: a target next-step covariance
`C_next` and stage cost `c_stage` are realizable from `C` via some feedback gain `K` and
positive-semidefinite control-noise covariance `Cu` if and only if they are realizable via some
LMI-feasible moment pair `(S, Y)` with `(Matrix.fromBlocks Y S Sᵀ C).PosSemidef`. -/
theorem exists_covSteering_feedback_iff_fromBlocks_posSemidef
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ)
    (C C_next : Matrix ι ι ℝ) (c_stage : ℝ) :
    (∃ (K : Matrix κ ι ℝ) (Cu : Matrix κ κ ℝ),
        C.PosSemidef ∧ Cu.PosSemidef ∧
          covSteeringStep A B K C Cu = C_next ∧
          covSteeringFeedbackCost v K C Cu = c_stage) ↔
      (∃ (S : Matrix κ ι ℝ) (Y : Matrix κ κ ℝ),
        (fromBlocks Y S Sᵀ C).PosSemidef ∧
          covSteeringAffineStep A B C S Y = C_next ∧
          covSteeringSdpStageCost v Y = c_stage) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨K, Cu, hC, hCu, hstep, hcost⟩
    exact ⟨K * C, K * C * Kᵀ + Cu, posSemidef_fromBlocks_covSteering K hC hCu,
      (covSteeringAffineStep_mul_eq A B K hC Cu).trans hstep,
      (covSteeringSdpStageCost_eq_feedbackCost v K C Cu).trans hcost⟩
  · rintro ⟨S, Y, hLMI, hstep, hcost⟩
    exact ⟨covSteeringGainOfLMI S C, covSteeringNoiseOfLMI Y S C,
      posSemidef_botRight_of_fromBlocks hLMI, posSemidef_covSteeringNoiseOfLMI hLMI,
      (covSteeringStep_of_posSemidef_fromBlocks A B hLMI).trans hstep,
      (covSteeringFeedbackCost_of_posSemidef_fromBlocks v hLMI).trans hcost⟩

/-- Variant of `PaperLib.Matrix.exists_covSteering_feedback_iff_fromBlocks_posSemidef` taking
`hC : C.PosSemidef` as an explicit hypothesis. -/
theorem exists_covSteering_feedback_iff_fromBlocks_posSemidef_of_posSemidef
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (C_next : Matrix ι ι ℝ) (c_stage : ℝ) :
    (∃ (K : Matrix κ ι ℝ) (Cu : Matrix κ κ ℝ),
        Cu.PosSemidef ∧
          covSteeringStep A B K C Cu = C_next ∧
          covSteeringFeedbackCost v K C Cu = c_stage) ↔
      (∃ (S : Matrix κ ι ℝ) (Y : Matrix κ κ ℝ),
        (fromBlocks Y S Sᵀ C).PosSemidef ∧
          covSteeringAffineStep A B C S Y = C_next ∧
          covSteeringSdpStageCost v Y = c_stage) := by
  rw [← exists_covSteering_feedback_iff_fromBlocks_posSemidef A B v C C_next c_stage]
  refine ⟨?_, ?_⟩
  · rintro ⟨K, Cu, hCu, hstep, hcost⟩
    exact ⟨K, Cu, hC, hCu, hstep, hcost⟩
  · rintro ⟨K, Cu, _, hCu, hstep, hcost⟩
    exact ⟨K, Cu, hCu, hstep, hcost⟩

end BackwardStepAndEquivalence

/-! ### 3. Convexity and entrywise/Frobenius compactness bounds -/

section Convexity

variable {ι κ : Type*}

/-- The set of moment triples `(Y, S, C)` satisfying `(Matrix.fromBlocks Y S Sᵀ C).PosSemidef` is
convex over `ℝ`. -/
theorem convex_setOf_fromBlocks_posSemidef :
    Convex ℝ {p : Matrix κ κ ℝ × Matrix κ ι ℝ × Matrix ι ι ℝ |
      (fromBlocks p.1 p.2.1 p.2.1ᵀ p.2.2).PosSemidef} := by
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have hlin :
      fromBlocks (a • p.1 + b • q.1) (a • p.2.1 + b • q.2.1)
          (a • p.2.1 + b • q.2.1)ᵀ (a • p.2.2 + b • q.2.2) =
        a • fromBlocks p.1 p.2.1 p.2.1ᵀ p.2.2 +
          b • fromBlocks q.1 q.2.1 q.2.1ᵀ q.2.2 := by
    rw [transpose_add, transpose_smul, transpose_smul, ← fromBlocks_add, ← fromBlocks_smul,
      ← fromBlocks_smul]
  change (fromBlocks (a • p.1 + b • q.1) (a • p.2.1 + b • q.2.1)
    (a • p.2.1 + b • q.2.1)ᵀ (a • p.2.2 + b • q.2.2)).PosSemidef
  rw [hlin]
  exact (hp.smul ha).add (hq.smul hb)

/-- The SDP stage cost `(v, Y) ↦ PaperLib.Matrix.covSteeringSdpStageCost v Y` is convex on the
entire product space `EuclideanSpace ℝ κ × Matrix κ κ ℝ`. -/
theorem convexOn_covSteeringSdpStageCost [Fintype κ] :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ κ × Matrix κ κ ℝ ↦ covSteeringSdpStageCost p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, covSteeringSdpStageCost_def,
    trace_add, trace_smul, smul_eq_mul]
  have htri : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := by
    calc
      ‖a • p.1 + b • q.1‖ ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
      _ = a * ‖p.1‖ + b * ‖q.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq₁ : ‖a • p.1 + b • q.1‖ ^ 2 ≤ (a * ‖p.1‖ + b * ‖q.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq₂ : (a * ‖p.1‖ + b * ‖q.1‖) ^ 2 ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 := by
    have hdiff :
        a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 - (a * ‖p.1‖ + b * ‖q.1‖) ^ 2 =
          a * b * (‖p.1‖ - ‖q.1‖) ^ 2 := by
      linear_combination -(a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2) * hab
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖p.1‖ - ‖q.1‖))]
  linarith

end Convexity

section CompactnessBounds

private lemma sq_le_mul_of_bivariate_quad_nonneg {α β γ : ℝ}
    (hq : ∀ a b : ℝ, 0 ≤ a ^ 2 * α + 2 * a * b * β + b ^ 2 * γ) :
    β ^ 2 ≤ α * γ := by
  have hα : 0 ≤ α := by simpa using hq 1 0
  rcases hα.eq_or_lt with rfl | hαpos
  · have h₀ := hq (-(γ + 1)) (2 * β)
    nlinarith
  · have h₁ : 0 ≤ α * (α * γ - β ^ 2) := by
      have h := hq (-β) α
      linarith
    linarith [nonneg_of_mul_nonneg_right h₁ hαpos]

section EntrywiseBounds

variable {ι κ : Type*}

/-- Entrywise Cauchy–Schwarz bound for a positive-semidefinite block matrix: if
`(Matrix.fromBlocks Y S Sᵀ C).PosSemidef`, then `S i j ^ 2 ≤ Y i i * C j j` for all `i` and `j`. -/
theorem sq_apply_le_of_posSemidef_fromBlocks
    {Y : Matrix κ κ ℝ} {S : Matrix κ ι ℝ} {C : Matrix ι ι ℝ}
    (hLMI : (fromBlocks Y S Sᵀ C).PosSemidef) (i : κ) (j : ι) :
    S i j ^ 2 ≤ Y i i * C j j := by
  let f : Bool → κ ⊕ ι := fun b ↦ match b with
    | false => Sum.inl i
    | true => Sum.inr j
  have hsub := hLMI.submatrix f
  refine sq_le_mul_of_bivariate_quad_nonneg fun a b ↦ ?_
  let x : Bool → ℝ := fun k ↦ match k with
    | false => a
    | true => b
  have hx := hsub.dotProduct_mulVec_nonneg x
  refine hx.trans_eq ?_
  simp only [star_trivial, dotProduct, mulVec, Fintype.sum_bool, submatrix_apply, x, f,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    transpose_apply]
  ring

/-- Entrywise Cauchy–Schwarz bound for a real positive-semidefinite matrix: if `M.PosSemidef`,
then `M i j ^ 2 ≤ M i i * M j j` for all `i` and `j`. -/
theorem sq_apply_le_diag_mul_diag_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (i j : ι) :
    M i j ^ 2 ≤ M i i * M j j := by
  have hMsym : Mᵀ = M := isHermitian_iff_isSymm.mp hM.isHermitian
  have hblk : (fromBlocks M M Mᵀ M).PosSemidef := by
    convert hM.submatrix (Sum.elim id id) using 1
    ext (a | a) (b | b) <;> simp [hMsym]
  exact sq_apply_le_of_posSemidef_fromBlocks hblk i j

end EntrywiseBounds

section TraceBounds

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Frobenius-trace compactness bound for a positive-semidefinite block matrix: if
`(Matrix.fromBlocks Y S Sᵀ C).PosSemidef`, then `(Sᵀ * S).trace ≤ Y.trace * C.trace`. -/
theorem trace_transpose_mul_self_le_of_posSemidef_fromBlocks
    {Y : Matrix κ κ ℝ} {S : Matrix κ ι ℝ} {C : Matrix ι ι ℝ}
    (hLMI : (fromBlocks Y S Sᵀ C).PosSemidef) :
    (Sᵀ * S).trace ≤ Y.trace * C.trace := by
  have htr : (Sᵀ * S).trace = ∑ i : κ, ∑ j : ι, S i j ^ 2 := by
    simp only [trace, diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  have hprod : Y.trace * C.trace = ∑ i : κ, ∑ j : ι, Y i i * C j j := by
    simp only [trace, diag_apply, Finset.sum_mul_sum]
  rw [htr, hprod]
  exact Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ sq_apply_le_of_posSemidef_fromBlocks hLMI i j

/-- Frobenius-trace bound for a real positive-semidefinite matrix: if `M.PosSemidef`, then
`(Mᵀ * M).trace ≤ M.trace ^ 2`. -/
theorem trace_transpose_mul_self_le_sq_trace_of_posSemidef {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) :
    (Mᵀ * M).trace ≤ M.trace ^ 2 := by
  have hMsym : Mᵀ = M := isHermitian_iff_isSymm.mp hM.isHermitian
  have hblk : (fromBlocks M M Mᵀ M).PosSemidef := by
    convert hM.submatrix (Sum.elim id id) using 1
    ext (a | a) (b | b) <;> simp [hMsym]
  simpa only [sq] using trace_transpose_mul_self_le_of_posSemidef_fromBlocks hblk

end TraceBounds

end CompactnessBounds

/-! ### 4. Concrete singular-covariance and LMI-sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` singular-covariance steering witness: starting from the rank-one singular
state covariance `C = Matrix.diagonal ![1, 0]` (`det C = 0`, `¬ C.PosDef`), there exist a nonzero
cross-moment `S` and moment `Y` satisfying `(Matrix.fromBlocks Y S Sᵀ C).PosSemidef` that steer `C`
in one step to `1` while `PaperLib.Matrix.covSteeringGainOfLMI` and
`PaperLib.Matrix.covSteeringNoiseOfLMI` recover both `PaperLib.Matrix.covSteeringAffineStep` and
`PaperLib.Matrix.covSteeringSdpStageCost` exactly. -/
theorem exists_singular_covSteering_lmi_recovery_fin_two
    (v : EuclideanSpace ℝ (Fin 2)) :
    let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    C.det = 0 ∧ ¬ C.PosDef ∧
      ∃ (S Y : Matrix (Fin 2) (Fin 2) ℝ),
        S ≠ 0 ∧
        (fromBlocks Y S Sᵀ C).PosSemidef ∧
        (covSteeringNoiseOfLMI Y S C).PosSemidef ∧
        covSteeringAffineStep 1 1 C S Y = 1 ∧
        covSteeringStep 1 1 (covSteeringGainOfLMI S C) C (covSteeringNoiseOfLMI Y S C) =
          covSteeringAffineStep 1 1 C S Y ∧
        covSteeringFeedbackCost v (covSteeringGainOfLMI S C) C (covSteeringNoiseOfLMI Y S C) =
          covSteeringSdpStageCost v Y := by
  intro C
  have hdet : C.det = 0 := by
    simp [C, det_diagonal, Fin.prod_univ_two]
  have hnotPosDef : ¬ C.PosDef := fun hpd ↦ hpd.det_pos.ne' hdet
  have hCpsd : C.PosSemidef :=
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let K₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 0]
  let S : Matrix (Fin 2) (Fin 2) ℝ := K₀ * C
  let Y : Matrix (Fin 2) (Fin 2) ℝ := K₀ * C * K₀ᵀ + 1
  have hS_ne : S ≠ 0 := by
    intro h0
    have h00 : S 0 0 = 0 := by rw [h0]; rfl
    have hval : S 0 0 = -1 := by
      simp [S, K₀, C]
    linarith
  have hLMI : (fromBlocks Y S Sᵀ C).PosSemidef :=
    posSemidef_fromBlocks_covSteering K₀ hCpsd PosSemidef.one
  have hstep1 : covSteeringAffineStep 1 1 C S Y = 1 := by
    rw [covSteeringAffineStep_mul_eq 1 1 K₀ hCpsd 1, covSteeringStep_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K₀, C, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hdet, hnotPosDef, S, Y, hS_ne, hLMI, posSemidef_covSteeringNoiseOfLMI hLMI, hstep1,
    covSteeringStep_of_posSemidef_fromBlocks 1 1 hLMI,
    covSteeringFeedbackCost_of_posSemidef_fromBlocks v hLMI⟩

/-- `Fin 1` LMI-sharpness witness: for `A = 1`, `B = 1`, `C = 1`, and `C_next = 1`, omitting the
block positive-semidefiniteness constraint `(Matrix.fromBlocks Y S Sᵀ C).PosSemidef` allows
feasible affine covariance transitions `PaperLib.Matrix.covSteeringAffineStep 1 1 1 S Y = 1` with
`PaperLib.Matrix.covSteeringSdpStageCost 0 Y < B₀` for every real threshold `B₀`. -/
theorem exists_covSteeringAffineStep_stageCost_lt_fin_one (B₀ : ℝ) :
    ∃ S Y : Matrix (Fin 1) (Fin 1) ℝ,
      covSteeringAffineStep 1 1 1 S Y = 1 ∧
      covSteeringSdpStageCost 0 Y < B₀ := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := (-(B₀ - 1) / 2) • 1
  let Y : Matrix (Fin 1) (Fin 1) ℝ := (B₀ - 1) • 1
  refine ⟨S, Y, ?_, ?_⟩
  · simp only [covSteeringAffineStep_def, S, Y, transpose_one, mul_one, one_mul, transpose_smul]
    module
  · simp only [covSteeringSdpStageCost_zero_mean, Y, trace_smul, trace_one, Fintype.card_fin,
      Nat.cast_one, smul_eq_mul, mul_one]
    linarith

end Witnesses

end PaperLib.Matrix
