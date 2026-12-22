module

public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Filtering.KalmanRecursion
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Implicit Sampling, Gaussian Quadratic-Form Completion, and Inverse-CDF Resampling

Reusable infrastructure for implicit particle filtering, Gaussian quadratic-form completion,
Woodbury determinant/remainder factorizations, standard-Gaussian change-of-variables importance
weighting on `EuclideanSpace ℝ (Fin m)`, and unbiased inverse-CDF resampling.

## Main declarations

- `ProbabilityTheory.kalmanPosteriorMean`, `ProbabilityTheory.kalmanPosteriorMean_eq_add_gain`,
  `ProbabilityTheory.kalmanRemainderQuadForm`, `ProbabilityTheory.kalmanRemainderQuadForm_nonneg`,
  `ProbabilityTheory.quadForm_add_meas_eq_posterior_add_remainder`,
  `ProbabilityTheory.quadForm_add_obsQuadraticForm_eq`,
  `ProbabilityTheory.det_kalmanMeasUpdateCov_mul_det_kalmanInnovCov`,
  `ProbabilityTheory.multivariateGaussianPDFReal_prior_mul_obs_eq`,
  `ProbabilityTheory.multivariateGaussianPDFReal_mul_gaussianObsLikelihood_eq`,
  `ProbabilityTheory.quadForm_factor_solve`, `ProbabilityTheory.quadForm_threeTerm_bridge`,
  `ProbabilityTheory.quadForm_twoStep_bridge`.
- `ProbabilityTheory.implicitWeight`, `ProbabilityTheory.implicitExactWeight`,
  `ProbabilityTheory.lintegral_pushforward_stdGaussian_mul_implicitExactWeight`,
  `ProbabilityTheory.integral_pushforward_stdGaussian_mul_implicitExactWeight`,
  `ProbabilityTheory.integral_pushforward_stdGaussian_mul_implicitWeight`,
  `ProbabilityTheory.integrableOn_implicitWeight_mul_iff`,
  `ProbabilityTheory.integral_pushforward_stdGaussian_ratio_eq`,
  `ProbabilityTheory.implicitSampling_normalizingConst_pos_and_integrable`,
  `ProbabilityTheory.lintegral_affine_stdGaussian_mul_implicitExactWeight`,
  `ProbabilityTheory.integral_affine_stdGaussian_eq`.
- `ProbabilityTheory.resamplingCumWeight`, `ProbabilityTheory.resamplingIndex`,
  `ProbabilityTheory.measurable_resamplingIndex`,
  `ProbabilityTheory.uniformMeasure_resamplingIndex_eq`, `ProbabilityTheory.integral_resampling_eq`,
  `ProbabilityTheory.integral_avg_resampling_eq`, `ProbabilityTheory.normalizeWeights_const_mul`,
  `ProbabilityTheory.uniformMeasure_resamplingIndex_normalizeWeights_eq`,
  `ProbabilityTheory.integral_avg_resampling_implicitWeight_eq`.
- `ProbabilityTheory.exists_implicitSampling_coupled_fin_two_witness`,
  `ProbabilityTheory.exists_quadForm_completion_fails_of_singular_prior`,
  `ProbabilityTheory.exists_quadForm_completion_fails_of_indefinite_prior`,
  `ProbabilityTheory.exists_quadForm_completion_fails_of_singular_meas`.

## References

* Alexandre J. Chorin, Xuemin Tu, *Interpolation and Iteration for Nonlinear Filters*,
  arXiv:0910.3241 (2009) (source licensed under CC BY 3.0).
-/

public section

open Matrix MeasureTheory WithLp
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Gaussian quadratic-form completion and Woodbury remainder identities -/

section QuadraticFormCompletion

section RemainderDefs
variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]

/-- Innovation-space remainder quadratic form
$\frac{1}{2}(z - H \mu)^\top (H P H^\top + R)^{-1} (z - H \mu)$. -/
@[expose]
noncomputable def kalmanRemainderQuadForm (H : Matrix nz nx ℝ) (P : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (μ : nx → ℝ) (z : nz → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (z - H *ᵥ μ) ((kalmanInnovCov H R P)⁻¹ *ᵥ (z - H *ᵥ μ))

/-- Definitional unfolding of `kalmanRemainderQuadForm H P R μ`. -/
lemma kalmanRemainderQuadForm_def (H : Matrix nz nx ℝ) (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (μ : nx → ℝ) : kalmanRemainderQuadForm H P R μ = fun z ↦
      (1 / 2 : ℝ) * dotProduct (z - H *ᵥ μ) ((kalmanInnovCov H R P)⁻¹ *ᵥ (z - H *ᵥ μ)) := rfl

/-- Pointwise evaluation of `kalmanRemainderQuadForm H P R μ z`. -/
@[simp, grind =]
lemma kalmanRemainderQuadForm_apply (H : Matrix nz nx ℝ) (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (μ : nx → ℝ) (z : nz → ℝ) : kalmanRemainderQuadForm H P R μ z =
      (1 / 2 : ℝ) * dotProduct (z - H *ᵥ μ) ((kalmanInnovCov H R P)⁻¹ *ᵥ (z - H *ᵥ μ)) := rfl

/-- Nonnegativity of `kalmanRemainderQuadForm H P R μ z` when $P \succeq 0$ and $R \succ 0$. -/
theorem kalmanRemainderQuadForm_nonneg (H : Matrix nz nx ℝ) {P : Matrix nx nx ℝ}
    {R : Matrix nz nz ℝ} (hP : P.PosSemidef) (hR : R.PosDef) (μ : nx → ℝ) (z : nz → ℝ) :
    0 ≤ kalmanRemainderQuadForm H P R μ z := by
  rw [kalmanRemainderQuadForm_apply]
  have hS : (kalmanInnovCov H R P)⁻¹.PosSemidef := (posDef_kalmanInnovCov H hP hR).inv.posSemidef
  exact mul_nonneg (by positivity) (by simpa using hS.dotProduct_mulVec_nonneg (z - H *ᵥ μ))

end RemainderDefs

section PosteriorCompletion
variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]

/-- Information-form Kalman posterior mean
$m^+ = P^+ (P^{-1} \mu + H^\top R^{-1} z)$ where $P^+ = \mathcal{U}(H, R, P)$. -/
@[expose]
noncomputable def kalmanPosteriorMean (H : Matrix nz nx ℝ) (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (μ : nx → ℝ) (z : nz → ℝ) : nx → ℝ :=
  kalmanMeasUpdateCov H R P *ᵥ (P⁻¹ *ᵥ μ + Hᵀ *ᵥ (R⁻¹ *ᵥ z))

/-- Definitional unfolding of `kalmanPosteriorMean H P R μ z`. -/
lemma kalmanPosteriorMean_def (H : Matrix nz nx ℝ) (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (μ : nx → ℝ) (z : nz → ℝ) : kalmanPosteriorMean H P R μ z =
      kalmanMeasUpdateCov H R P *ᵥ (P⁻¹ *ᵥ μ + Hᵀ *ᵥ (R⁻¹ *ᵥ z)) := rfl

/-- Coordinate `i` of `kalmanPosteriorMean H P R μ z`. -/
@[simp, grind =]
lemma kalmanPosteriorMean_apply (H : Matrix nz nx ℝ) (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (μ : nx → ℝ) (z : nz → ℝ) (i : nx) : kalmanPosteriorMean H P R μ z i =
      (kalmanMeasUpdateCov H R P *ᵥ (P⁻¹ *ᵥ μ + Hᵀ *ᵥ (R⁻¹ *ᵥ z))) i := rfl

/-- Gain-form equivalence for `kalmanPosteriorMean` when $P \succ 0$ and $R \succ 0$:
$m^+ = \mu + K^*(H, R, P)(z - H \mu)$. -/
theorem kalmanPosteriorMean_eq_add_gain (H : Matrix nz nx ℝ) {P : Matrix nx nx ℝ}
    {R : Matrix nz nz ℝ} (hP : P.PosDef) (hR : R.PosDef) (μ : nx → ℝ) (z : nz → ℝ) :
    kalmanPosteriorMean H P R μ z = μ + kalmanFilterGain H R P *ᵥ (z - H *ᵥ μ) := by
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP.isUnit)
  have h1 : kalmanMeasUpdateCov H R P *ᵥ (P⁻¹ *ᵥ μ) = μ - kalmanFilterGain H R P *ᵥ (H *ᵥ μ) := by
    rw [kalmanMeasUpdateCov_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, hPinv, Matrix.mul_one,
      Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have h2 : kalmanMeasUpdateCov H R P *ᵥ (Hᵀ *ᵥ (R⁻¹ *ᵥ z)) = kalmanFilterGain H R P *ᵥ z := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← kalmanFilterGain_eq_mul_inv H hP.posSemidef hR]
  rw [kalmanPosteriorMean_def, Matrix.mulVec_add, h1, h2, Matrix.mulVec_sub]; abel

private lemma dotProduct_sub_mulVec_of_isSymm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (u v : ι → ℝ) : dotProduct (u - v) (A *ᵥ (u - v)) =
      dotProduct u (A *ᵥ u) - 2 * dotProduct u (A *ᵥ v) + dotProduct v (A *ᵥ v) := by
  have hsym : dotProduct v (A *ᵥ u) = dotProduct u (A *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsym]; ring

/-- **Gaussian quadratic-form completion of squares**: for $P \succ 0$ and $R \succ 0$, the sum of
the prior and observation Mahalanobis quadratic forms factors into the posterior quadratic form at
`kalmanPosteriorMean` with covariance `kalmanMeasUpdateCov` plus `kalmanRemainderQuadForm`. -/
theorem quadForm_add_meas_eq_posterior_add_remainder (H : Matrix nz nx ℝ) {P : Matrix nx nx ℝ}
    {R : Matrix nz nz ℝ} (hP : P.PosDef) (hR : R.PosDef) (μ x : nx → ℝ) (z : nz → ℝ) :
    (1 / 2 : ℝ) * dotProduct (x - μ) (P⁻¹ *ᵥ (x - μ)) +
        (1 / 2 : ℝ) * dotProduct (H *ᵥ x - z) (R⁻¹ *ᵥ (H *ᵥ x - z)) =
      (1 / 2 : ℝ) * dotProduct (x - kalmanPosteriorMean H P R μ z)
          ((kalmanMeasUpdateCov H R P)⁻¹ *ᵥ (x - kalmanPosteriorMean H P R μ z)) +
        kalmanRemainderQuadForm H P R μ z := by
  set Pplus := kalmanMeasUpdateCov H R P; set K := kalmanFilterGain H R P
  set S := kalmanInnovCov H R P; set u := x - μ; set δ := z - H *ᵥ μ
  have hPplus : Pplus.PosDef := posDef_kalmanMeasUpdateCov_of_posDef H hP hR
  have hS : S.PosDef := posDef_kalmanInnovCov H hP.posSemidef hR
  have hPplus_inv_mul : Pplus⁻¹ * Pplus = 1 :=
    Matrix.nonsing_inv_mul Pplus (Pplus.isUnit_iff_isUnit_det.mp hPplus.isUnit)
  have hK_info : K = Pplus * Hᵀ * R⁻¹ := kalmanFilterGain_eq_mul_inv H hP.posSemidef hR
  have hPplusInv_K : Pplus⁻¹ * K = Hᵀ * R⁻¹ := by
    rw [hK_info, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPplus_inv_mul, Matrix.one_mul]
  have hKT_PplusInv_K : Kᵀ * Pplus⁻¹ * K = R⁻¹ - S⁻¹ := by
    have hKT : Kᵀ = R⁻¹ * H * Pplus := by
      rw [hK_info, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hR.inv.isHermitian.isSymm.eq, hPplus.isHermitian.isSymm.eq, Matrix.mul_assoc]
    have hHPHT : H * P * Hᵀ = S - R := by dsimp [S]; rw [kalmanInnovCov_def]; abel
    have hK_in : K = P * Hᵀ * S⁻¹ := kalmanFilterGain_eq_mul_inv_kalmanInnovCov H R P
    calc Kᵀ * Pplus⁻¹ * K = R⁻¹ * H * (Pplus * Pplus⁻¹) * K := by
          rw [hKT]; simp only [Matrix.mul_assoc]
      _ = R⁻¹ * ((H * P * Hᵀ) * S⁻¹) := by
          rw [Matrix.mul_nonsing_inv Pplus (Pplus.isUnit_iff_isUnit_det.mp hPplus.isUnit),
            Matrix.mul_one, hK_in]; simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (1 - R * S⁻¹) := by
          rw [hHPHT, Matrix.sub_mul,
            Matrix.mul_nonsing_inv S (S.isUnit_iff_isUnit_det.mp hS.isUnit)]
      _ = R⁻¹ - S⁻¹ := by
          rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
            Matrix.nonsing_inv_mul R (R.isUnit_iff_isUnit_det.mp hR.isUnit), Matrix.one_mul]
  have hxm : x - kalmanPosteriorMean H P R μ z = u - K *ᵥ δ := by
    rw [kalmanPosteriorMean_eq_add_gain H hP hR μ z]; dsimp [u, δ]; abel
  have hHxz : H *ᵥ x - z = H *ᵥ u - δ := by dsimp [u, δ]; rw [Matrix.mulVec_sub]; abel
  have hquad_u : dotProduct u (Pplus⁻¹ *ᵥ u) =
      dotProduct u (P⁻¹ *ᵥ u) + dotProduct (H *ᵥ u) (R⁻¹ *ᵥ (H *ᵥ u)) := by
    rw [inv_kalmanMeasUpdateCov_eq_precision H hP hR, Matrix.add_mulVec, dotProduct_add]; congr 1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hlin_u : dotProduct u (Pplus⁻¹ *ᵥ (K *ᵥ δ)) = dotProduct (H *ᵥ u) (R⁻¹ *ᵥ δ) := by
    rw [Matrix.mulVec_mulVec, hPplusInv_K, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have hconst_δ : dotProduct δ (R⁻¹ *ᵥ δ) - dotProduct (K *ᵥ δ) (Pplus⁻¹ *ᵥ (K *ᵥ δ)) =
      dotProduct δ (S⁻¹ *ᵥ δ) := by
    have hKquad : dotProduct δ ((Kᵀ * Pplus⁻¹ * K) *ᵥ δ) =
        dotProduct (K *ᵥ δ) (Pplus⁻¹ *ᵥ (K *ᵥ δ)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [← hKquad, hKT_PplusInv_K, Matrix.sub_mulVec, dotProduct_sub]; ring
  rw [hHxz, hxm, kalmanRemainderQuadForm_apply,
    dotProduct_sub_mulVec_of_isSymm hR.inv.isHermitian.isSymm (H *ᵥ u) δ,
    dotProduct_sub_mulVec_of_isSymm hPplus.inv.isHermitian.isSymm u (K *ᵥ δ), hquad_u, hlin_u]
  linarith [hconst_δ]

/-- Bridge expressing `quadForm_add_meas_eq_posterior_add_remainder` in terms of
`ProbabilityTheory.obsQuadraticForm`. -/
theorem quadForm_add_obsQuadraticForm_eq (H : Matrix nz nx ℝ) {P : Matrix nx nx ℝ}
    {R : Matrix nz nz ℝ} (hP : P.PosDef) (hR : R.PosDef) (μ x : nx → ℝ) (z : nz → ℝ) :
    (1 / 2 : ℝ) * dotProduct (x - μ) (P⁻¹ *ᵥ (x - μ)) +
        obsQuadraticForm R⁻¹ (fun y ↦ H *ᵥ y) z x =
      (1 / 2 : ℝ) * dotProduct (x - kalmanPosteriorMean H P R μ z)
          ((kalmanMeasUpdateCov H R P)⁻¹ *ᵥ (x - kalmanPosteriorMean H P R μ z)) +
        kalmanRemainderQuadForm H P R μ z := by
  simpa only [obsQuadraticForm_apply] using
    quadForm_add_meas_eq_posterior_add_remainder H hP hR μ x z

/-- Determinant factorization $\det(\mathcal{U}(H, R, P)) \det(R_e(H, R, P)) = \det P \det R$
via the Weinstein–Aronszajn identity `Matrix.det_one_add_mul_comm`. -/
theorem det_kalmanMeasUpdateCov_mul_det_kalmanInnovCov (H : Matrix nz nx ℝ) {P : Matrix nx nx ℝ}
    {R : Matrix nz nz ℝ} (hP : P.PosDef) (hR : R.PosDef) :
    (kalmanMeasUpdateCov H R P).det * (kalmanInnovCov H R P).det = P.det * R.det := by
  set Pplus := kalmanMeasUpdateCov H R P; set S := kalmanInnovCov H R P
  have hPplus_ne : Pplus.det ≠ 0 := (posDef_kalmanMeasUpdateCov_of_posDef H hP hR).det_pos.ne'
  have hR_ne : R.det ≠ 0 := hR.det_pos.ne'
  have h1 : P * Pplus⁻¹ = 1 + (P * Hᵀ * R⁻¹) * H := by
    rw [inv_kalmanMeasUpdateCov_eq_precision H hP hR, Matrix.mul_add,
      Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP.isUnit)]
    simp only [Matrix.mul_assoc]
  have h2 : S * R⁻¹ = 1 + H * (P * Hᵀ * R⁻¹) := by
    dsimp [S]; rw [kalmanInnovCov_def, Matrix.add_mul,
      Matrix.mul_nonsing_inv R (R.isUnit_iff_isUnit_det.mp hR.isUnit), add_comm _ 1]
    simp only [Matrix.mul_assoc]
  have hdet_eq : (P * Pplus⁻¹).det = (S * R⁻¹).det := by
    rw [h1, h2, Matrix.det_one_add_mul_comm]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv] at hdet_eq
  simp only [Ring.inverse_eq_inv'] at hdet_eq
  have hdiv := congrArg (· * (Pplus.det * R.det)) hdet_eq
  have hl : P.det * Pplus.det⁻¹ * (Pplus.det * R.det) = P.det * R.det := by field_simp
  have hr : S.det * R.det⁻¹ * (Pplus.det * R.det) = Pplus.det * S.det := by field_simp
  linarith

private lemma inner_sub_inv_toLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    ⟪toLp 2 u - toLp 2 v, A⁻¹.toEuclideanLin (toLp 2 u - toLp 2 v)⟫ =
      dotProduct (u - v) (A⁻¹ *ᵥ (u - v)) := by
  rw [← toLp_sub]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mulVec, toLpLin_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Gaussian Bayes product factorization**: for $P \succ 0$ and $R \succ 0$, the product of the
prior Gaussian density at $x$ and the observation Gaussian density at $z$ given $x$ equals the
product of the Kalman posterior density at $x$ and the marginal innovation density at $z$. -/
theorem multivariateGaussianPDFReal_prior_mul_obs_eq (H : Matrix nz nx ℝ) {P : Matrix nx nx ℝ}
    {R : Matrix nz nz ℝ} (hP : P.PosDef) (hR : R.PosDef) (μ x : nx → ℝ) (z : nz → ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal (toLp 2 μ) P (toLp 2 x) *
        TauCeti.Probability.multivariateGaussianPDFReal (toLp 2 (H *ᵥ x)) R (toLp 2 z) =
      TauCeti.Probability.multivariateGaussianPDFReal
          (toLp 2 (kalmanPosteriorMean H P R μ z)) (kalmanMeasUpdateCov H R P) (toLp 2 x) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (toLp 2 (H *ᵥ μ)) (kalmanInnovCov H R P) (toLp 2 z) := by
  set Pplus := kalmanMeasUpdateCov H R P; set S := kalmanInnovCov H R P
  have hdet_rpow : P.det ^ (-(1 : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2) =
      Pplus.det ^ (-(1 : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow hP.det_pos.le hR.det_pos.le,
      ← Real.mul_rpow (posDef_kalmanMeasUpdateCov_of_posDef H hP hR).det_pos.le
        (posDef_kalmanInnovCov H hP.posSemidef hR).det_pos.le,
      det_kalmanMeasUpdateCov_mul_det_kalmanInnovCov H hP hR]
  have hq2 : dotProduct (z - H *ᵥ x) (R⁻¹ *ᵥ (z - H *ᵥ x)) =
      dotProduct (H *ᵥ x - z) (R⁻¹ *ᵥ (H *ᵥ x - z)) := by
    have hz : z - H *ᵥ x = -(H *ᵥ x - z) := by abel
    rw [hz, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hexp :
      Real.exp (-dotProduct (x - μ) (P⁻¹ *ᵥ (x - μ)) / 2) *
          Real.exp (-dotProduct (H *ᵥ x - z) (R⁻¹ *ᵥ (H *ᵥ x - z)) / 2) =
        Real.exp (-dotProduct (x - kalmanPosteriorMean H P R μ z)
            (Pplus⁻¹ *ᵥ (x - kalmanPosteriorMean H P R μ z)) / 2) *
          Real.exp (-dotProduct (z - H *ᵥ μ) (S⁻¹ *ᵥ (z - H *ᵥ μ)) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have hcomp := quadForm_add_meas_eq_posterior_add_remainder H hP hR μ x z
    rw [kalmanRemainderQuadForm_apply] at hcomp; linarith
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, inner_sub_inv_toLp, hq2]
  calc _ = (2 * Real.pi) ^ (-(Fintype.card nx : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card nz : ℝ) / 2) *
          (P.det ^ (-(1 : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-dotProduct (x - μ) (P⁻¹ *ᵥ (x - μ)) / 2) *
            Real.exp (-dotProduct (H *ᵥ x - z) (R⁻¹ *ᵥ (H *ᵥ x - z)) / 2)) := by ring
    _ = _ := by rw [hdet_rpow, hexp]; ring

/-- Bridge factoring `multivariateGaussianPDFReal (toLp 2 μ) P (toLp 2 x)` multiplied by the
unnormalized likelihood `gaussianObsLikelihood R⁻¹ (fun y ↦ H *ᵥ y) z x`. -/
theorem multivariateGaussianPDFReal_mul_gaussianObsLikelihood_eq (H : Matrix nz nx ℝ)
    {P : Matrix nx nx ℝ} {R : Matrix nz nz ℝ} (hP : P.PosDef) (hR : R.PosDef)
    (μ x : nx → ℝ) (z : nz → ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal (toLp 2 μ) P (toLp 2 x) *
        gaussianObsLikelihood R⁻¹ (fun y ↦ H *ᵥ y) z x =
      TauCeti.Probability.multivariateGaussianPDFReal
          (toLp 2 (kalmanPosteriorMean H P R μ z)) (kalmanMeasUpdateCov H R P) (toLp 2 x) *
        ((2 * Real.pi) ^ ((Fintype.card nz : ℝ) / 2) * R.det ^ ((1 : ℝ) / 2) *
          TauCeti.Probability.multivariateGaussianPDFReal
            (toLp 2 (H *ᵥ μ)) (kalmanInnovCov H R P) (toLp 2 z)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hobs : TauCeti.Probability.multivariateGaussianPDFReal (toLp 2 (H *ᵥ x)) R (toLp 2 z) =
      (2 * Real.pi) ^ (-(Fintype.card nz : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2) *
        gaussianObsLikelihood R⁻¹ (fun y ↦ H *ᵥ y) z x := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
    rw [gaussianObsLikelihood_apply, obsQuadraticForm_apply, inner_sub_inv_toLp]
    have hz : z - H *ᵥ x = -(H *ᵥ x - z) := by abel
    rw [hz, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]; ring_nf
  have hpi : (2 * Real.pi) ^ ((Fintype.card nz : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Fintype.card nz : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add h2pi, show (Fintype.card nz : ℝ) / 2 + -(Fintype.card nz : ℝ) / 2 = 0 by
      ring, Real.rpow_zero]
  have hR_pow : R.det ^ ((1 : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hR.det_pos, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hscaled := congrArg ((2 * Real.pi) ^ ((Fintype.card nz : ℝ) / 2) * R.det ^ ((1 : ℝ) / 2) * ·)
    (multivariateGaussianPDFReal_prior_mul_obs_eq H hP hR μ x z)
  rw [hobs] at hscaled
  calc TauCeti.Probability.multivariateGaussianPDFReal (toLp 2 μ) P (toLp 2 x) *
        gaussianObsLikelihood R⁻¹ (fun y ↦ H *ᵥ y) z x
      = ((2 * Real.pi) ^ ((Fintype.card nz : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Fintype.card nz : ℝ) / 2)) *
          (R.det ^ ((1 : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2)) *
          (TauCeti.Probability.multivariateGaussianPDFReal (toLp 2 μ) P (toLp 2 x) *
            gaussianObsLikelihood R⁻¹ (fun y ↦ H *ᵥ y) z x) := by
          rw [hpi, hR_pow, one_mul, one_mul]
    _ = ((2 * Real.pi) ^ ((Fintype.card nz : ℝ) / 2) * R.det ^ ((1 : ℝ) / 2)) *
          (TauCeti.Probability.multivariateGaussianPDFReal (toLp 2 μ) P (toLp 2 x) *
            ((2 * Real.pi) ^ (-(Fintype.card nz : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2) *
              gaussianObsLikelihood R⁻¹ (fun y ↦ H *ᵥ y) z x)) := by ring
    _ = _ := by rw [hscaled]; ring

/-- Quadratic-form whitening under a matrix factorization $L L^\top = S$ with invertible $L$:
when $x = m + L \xi$, $\frac{1}{2}(x - m)^\top S^{-1}(x - m) = \frac{1}{2} \xi^\top \xi$. -/
theorem quadForm_factor_solve {L S : Matrix nx nx ℝ} (hL : IsUnit L) (hfac : L * Lᵀ = S)
    {x m ξ : nx → ℝ} (hx : x = m + L *ᵥ ξ) :
    (1 / 2 : ℝ) * dotProduct (x - m) (S⁻¹ *ᵥ (x - m)) = (1 / 2 : ℝ) * dotProduct ξ ξ := by
  have hLT : IsUnit Lᵀ := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  have hLinv : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L (L.isUnit_iff_isUnit_det.mp hL)
  have hLTinv : Lᵀ * (Lᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Lᵀ (Lᵀ.isUnit_iff_isUnit_det.mp hLT)
  rw [show x - m = L *ᵥ ξ by rw [hx, add_sub_cancel_left], ← hfac, Matrix.mul_inv_rev,
    Matrix.mulVec_mulVec, Matrix.mul_assoc (Lᵀ)⁻¹ L⁻¹ L, hLinv, Matrix.mul_one,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hLTinv,
    Matrix.vecMul_one]

/-- Three-term Gaussian quadratic-form bridge combining prior mismatch, forward transition
mismatch, and observation mismatch in a single state vector $x$ into a single posterior
quadratic form in $x$ plus two nonnegative remainder terms. -/
theorem quadForm_threeTerm_bridge (H : Matrix nz nx ℝ) {P₁ P₂ : Matrix nx nx ℝ}
    {R : Matrix nz nz ℝ} (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef) (hR : R.PosDef)
    (μ₁ x x₂ f₂ : nx → ℝ) (z : nz → ℝ) :
    (1 / 2 : ℝ) * dotProduct (x - μ₁) (P₁⁻¹ *ᵥ (x - μ₁)) +
        (1 / 2 : ℝ) * dotProduct (x₂ - x - f₂) (P₂⁻¹ *ᵥ (x₂ - x - f₂)) +
        (1 / 2 : ℝ) * dotProduct (H *ᵥ x - z) (R⁻¹ *ᵥ (H *ᵥ x - z)) =
      (1 / 2 : ℝ) * dotProduct
          (x - kalmanPosteriorMean 1 (kalmanMeasUpdateCov H R P₁) P₂
            (kalmanPosteriorMean H P₁ R μ₁ z) (x₂ - f₂))
          ((kalmanMeasUpdateCov 1 P₂ (kalmanMeasUpdateCov H R P₁))⁻¹ *ᵥ
            (x - kalmanPosteriorMean 1 (kalmanMeasUpdateCov H R P₁) P₂
              (kalmanPosteriorMean H P₁ R μ₁ z) (x₂ - f₂))) +
        kalmanRemainderQuadForm 1 (kalmanMeasUpdateCov H R P₁) P₂
          (kalmanPosteriorMean H P₁ R μ₁ z) (x₂ - f₂) +
        kalmanRemainderQuadForm H P₁ R μ₁ z := by
  have h1 := quadForm_add_meas_eq_posterior_add_remainder H hP₁ hR μ₁ x z
  have h2 := quadForm_add_meas_eq_posterior_add_remainder (1 : Matrix nx nx ℝ)
    (posDef_kalmanMeasUpdateCov_of_posDef H hP₁ hR) hP₂ (kalmanPosteriorMean H P₁ R μ₁ z) x
    (x₂ - f₂)
  have htrans : dotProduct (x₂ - x - f₂) (P₂⁻¹ *ᵥ (x₂ - x - f₂)) =
      dotProduct ((1 : Matrix nx nx ℝ) *ᵥ x - (x₂ - f₂))
        (P₂⁻¹ *ᵥ ((1 : Matrix nx nx ℝ) *ᵥ x - (x₂ - f₂))) := by
    have hneg : x₂ - x - f₂ = -((1 : Matrix nx nx ℝ) *ᵥ x - (x₂ - f₂)) := by
      rw [Matrix.one_mulVec]; abel
    rw [hneg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [htrans]; linarith

/-- Two-step Gaussian quadratic-form bridge combining prior mismatch in $x_1$, transition mismatch
in $x_2 - x_1 - f_2$, and measurement mismatch in $H x_2 - z$ into the conditional posterior
quadratic form in $x_2$ given $x_1$, the marginalized posterior quadratic form in $x_1$, and the
marginal innovation remainder $\Phi_1$. -/
theorem quadForm_twoStep_bridge (H : Matrix nz nx ℝ) {P₁ P₂ : Matrix nx nx ℝ}
    {R : Matrix nz nz ℝ} (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef) (hR : R.PosDef)
    (μ₁ x₁ x₂ f₂ : nx → ℝ) (z : nz → ℝ) :
    (1 / 2 : ℝ) * dotProduct (x₁ - μ₁) (P₁⁻¹ *ᵥ (x₁ - μ₁)) +
        (1 / 2 : ℝ) * dotProduct (x₂ - x₁ - f₂) (P₂⁻¹ *ᵥ (x₂ - x₁ - f₂)) +
        (1 / 2 : ℝ) * dotProduct (H *ᵥ x₂ - z) (R⁻¹ *ᵥ (H *ᵥ x₂ - z)) =
      (1 / 2 : ℝ) * dotProduct (x₂ - kalmanPosteriorMean H P₂ R (x₁ + f₂) z)
          ((kalmanMeasUpdateCov H R P₂)⁻¹ *ᵥ (x₂ - kalmanPosteriorMean H P₂ R (x₁ + f₂) z)) +
        (1 / 2 : ℝ) * dotProduct
          (x₁ - kalmanPosteriorMean H P₁ (kalmanInnovCov H R P₂) μ₁ (z - H *ᵥ f₂))
          ((kalmanMeasUpdateCov H (kalmanInnovCov H R P₂) P₁)⁻¹ *ᵥ
            (x₁ - kalmanPosteriorMean H P₁ (kalmanInnovCov H R P₂) μ₁ (z - H *ᵥ f₂))) +
        kalmanRemainderQuadForm H P₁ (kalmanInnovCov H R P₂) μ₁ (z - H *ᵥ f₂) := by
  have hS₂ : (kalmanInnovCov H R P₂).PosDef := posDef_kalmanInnovCov H hP₂.posSemidef hR
  have hstep2 := quadForm_add_meas_eq_posterior_add_remainder H hP₂ hR (x₁ + f₂) x₂ z
  have hrem2 : kalmanRemainderQuadForm H P₂ R (x₁ + f₂) z =
      (1 / 2 : ℝ) * dotProduct (H *ᵥ x₁ - (z - H *ᵥ f₂))
        ((kalmanInnovCov H R P₂)⁻¹ *ᵥ (H *ᵥ x₁ - (z - H *ᵥ f₂))) := by
    rw [kalmanRemainderQuadForm_apply]
    have hneg : z - H *ᵥ (x₁ + f₂) = -(H *ᵥ x₁ - (z - H *ᵥ f₂)) := by
      rw [Matrix.mulVec_add]; abel
    rw [hneg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hstep1 := quadForm_add_meas_eq_posterior_add_remainder H hP₁ hS₂ μ₁ x₁ (z - H *ᵥ f₂)
  rw [show x₂ - x₁ - f₂ = x₂ - (x₁ + f₂) by abel]; linarith

end PosteriorCompletion
end QuadraticFormCompletion

/-! ### 2. Implicit importance sampling change-of-variables on Euclidean space -/

section ImplicitImportanceSampling

/-- Unnormalized implicit importance weight $\exp(-\Phi(\xi))\,|J(\xi)|$. -/
@[expose]
noncomputable def implicitWeight {E : Type*} (Φ : E → ℝ) (J : E → ℝ) (ξ : E) : ℝ :=
  Real.exp (-Φ ξ) * |J ξ|

/-- Definitional unfolding of `implicitWeight Φ J`. -/
lemma implicitWeight_def {E : Type*} (Φ : E → ℝ) (J : E → ℝ) :
    implicitWeight Φ J = fun ξ ↦ Real.exp (-Φ ξ) * |J ξ| := rfl

/-- Pointwise evaluation of `implicitWeight Φ J ξ`. -/
@[simp, grind =]
lemma implicitWeight_apply {E : Type*} (Φ : E → ℝ) (J : E → ℝ) (ξ : E) :
    implicitWeight Φ J ξ = Real.exp (-Φ ξ) * |J ξ| := rfl

/-- Nonnegativity of `implicitWeight Φ J ξ`. -/
lemma implicitWeight_nonneg {E : Type*} (Φ : E → ℝ) (J : E → ℝ) (ξ : E) :
    0 ≤ implicitWeight Φ J ξ := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

/-- Exact normalized implicit importance weight
$(2\pi)^{m/2} \exp(-\Phi(\xi))\,|J(\xi)|$ on `EuclideanSpace ℝ (Fin m)`. -/
@[expose]
noncomputable def implicitExactWeight (m : ℕ) (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : EuclideanSpace ℝ (Fin m) → ℝ) (ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (-Φ ξ) * |J ξ|

/-- Definitional unfolding of `implicitExactWeight m Φ J`. -/
lemma implicitExactWeight_def (m : ℕ) (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : EuclideanSpace ℝ (Fin m) → ℝ) : implicitExactWeight m Φ J =
      fun ξ ↦ (2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (-Φ ξ) * |J ξ| := rfl

/-- Pointwise evaluation of `implicitExactWeight m Φ J ξ`. -/
@[simp, grind =]
lemma implicitExactWeight_apply (m : ℕ) (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : EuclideanSpace ℝ (Fin m) → ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    implicitExactWeight m Φ J ξ = (2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (-Φ ξ) * |J ξ| := rfl

/-- Nonnegativity of `implicitExactWeight m Φ J ξ`. -/
lemma implicitExactWeight_nonneg (m : ℕ) (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : EuclideanSpace ℝ (Fin m) → ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ implicitExactWeight m Φ J ξ :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) (abs_nonneg _)

/-- Factorization `implicitExactWeight m Φ J ξ = (2 * π)^(m/2) * implicitWeight Φ J ξ`. -/
lemma implicitExactWeight_eq_mul_implicitWeight (m : ℕ) (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : EuclideanSpace ℝ (Fin m) → ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    implicitExactWeight m Φ J ξ = (2 * Real.pi) ^ ((m : ℝ) / 2) * implicitWeight Φ J ξ := by
  rw [implicitExactWeight_apply, implicitWeight_apply, mul_assoc]

private noncomputable def stdGaussianRawDensity (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2)

private lemma stdGaussianRawDensity_pos (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    0 < stdGaussianRawDensity m ξ :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

private lemma measurable_ofReal_stdGaussianRawDensity (m : ℕ) :
    Measurable (fun ξ ↦ ENNReal.ofReal (stdGaussianRawDensity m ξ)) := by
  unfold stdGaussianRawDensity; fun_prop

private lemma stdGaussian_eq_withDensity_raw (m : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin m)) =
      volume.withDensity fun ξ ↦ ENNReal.ofReal (stdGaussianRawDensity m ξ) :=
  TauCeti.Probability.stdGaussian_eq_withDensity

private lemma stdGaussian_density_eq_of_potential {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin m))}
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ψ' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {Φ V : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦV : ∀ ξ ∈ s, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + Φ ξ = V (ψ ξ))
    {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ∈ s) :
    stdGaussianRawDensity m ξ * implicitExactWeight m Φ (fun y ↦ (ψ' y).det) ξ =
      |(ψ' ξ).det| * Real.exp (-V (ψ ξ)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi : (2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) *
      (2 * Real.pi) ^ ((m : ℝ) / 2) = 1 := by
    rw [Fintype.card_fin, ← Real.rpow_add h2pi, neg_div, neg_add_cancel, Real.rpow_zero]
  have hexp : Real.exp (-‖ξ‖ ^ 2 / 2) * Real.exp (-Φ ξ) = Real.exp (-V (ψ ξ)) := by
    rw [← Real.exp_add]; congr 1; linarith [hΦV ξ hξ]
  rw [stdGaussianRawDensity, implicitExactWeight_apply]
  calc _ = ((2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * (2 * Real.pi) ^ ((m : ℝ) / 2)) *
          (Real.exp (-‖ξ‖ ^ 2 / 2) * Real.exp (-Φ ξ)) * |(ψ' ξ).det| := by ring
    _ = _ := by rw [hpi, hexp, one_mul, mul_comm]

private lemma const_mul_implicitWeight_eq {m : ℕ} (Φ J : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) : c * implicitWeight Φ J ξ =
      (c * (2 * Real.pi) ^ (-(m : ℝ) / 2)) * implicitExactWeight m Φ J ξ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpow : (2 * Real.pi) ^ (-(m : ℝ) / 2) * (2 * Real.pi) ^ ((m : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add h2pi, neg_div, neg_add_cancel, Real.rpow_zero]
  rw [implicitExactWeight_eq_mul_implicitWeight]
  calc c * implicitWeight Φ J ξ = c * 1 * implicitWeight Φ J ξ := by ring
    _ = _ := by rw [← hpow]; ring

section PushforwardTheorems
variable {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin m))}
  {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {ψ' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {Φ V : EuclideanSpace ℝ (Fin m) → ℝ}

/-- **Implicit importance sampling change-of-variables (`lintegral` form)**: pushing the standard
Gaussian measure on `EuclideanSpace ℝ (Fin m)` forward along an injective differentiable map
$\psi$ on a measurable set $s$ with potential bridge
$\frac{1}{2}\|\xi\|^2 + \Phi(\xi) = V(\psi(\xi))$ and Jacobian weight `implicitExactWeight`
equals Lebesgue integration against $\exp(-V)$ on $\psi(s)$. -/
theorem lintegral_pushforward_stdGaussian_mul_implicitExactWeight (hs : MeasurableSet s)
    (hψ : Set.InjOn ψ s) (hψ' : ∀ ξ ∈ s, HasFDerivWithinAt ψ (ψ' ξ) s ξ)
    (hΦV : ∀ ξ ∈ s, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + Φ ξ = V (ψ ξ))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ≥0∞) :
    ∫⁻ ξ in s, φ (ψ ξ) * ENNReal.ofReal (implicitExactWeight m Φ (fun y ↦ (ψ' y).det) ξ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ∫⁻ x in ψ '' s, φ x * ENNReal.ofReal (Real.exp (-V x)) ∂volume := by
  rw [stdGaussian_eq_withDensity_raw,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
      (measurable_ofReal_stdGaussianRawDensity m) _ hs
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr :
      ∫⁻ ξ in s, ((fun ξ ↦ ENNReal.ofReal (stdGaussianRawDensity m ξ)) * fun ξ ↦
          φ (ψ ξ) * ENNReal.ofReal (implicitExactWeight m Φ (fun y ↦ (ψ' y).det) ξ)) ξ ∂volume =
        ∫⁻ ξ in s, ENNReal.ofReal |(ψ' ξ).det| * (φ (ψ ξ) * ENNReal.ofReal (Real.exp (-V (ψ ξ))))
          ∂volume := by
    refine setLIntegral_congr_fun hs fun ξ hξ ↦ ?_
    simp only [Pi.mul_apply]
    calc ENNReal.ofReal (stdGaussianRawDensity m ξ) *
          (φ (ψ ξ) * ENNReal.ofReal (implicitExactWeight m Φ (fun y ↦ (ψ' y).det) ξ))
        = φ (ψ ξ) * (ENNReal.ofReal (stdGaussianRawDensity m ξ) *
            ENNReal.ofReal (implicitExactWeight m Φ (fun y ↦ (ψ' y).det) ξ)) := by ring
      _ = φ (ψ ξ) * ENNReal.ofReal (|(ψ' ξ).det| * Real.exp (-V (ψ ξ))) := by
          rw [← ENNReal.ofReal_mul (stdGaussianRawDensity_pos m ξ).le,
            stdGaussian_density_eq_of_potential hΦV hξ]
      _ = ENNReal.ofReal |(ψ' ξ).det| * (φ (ψ ξ) * ENNReal.ofReal (Real.exp (-V (ψ ξ)))) := by
          rw [ENNReal.ofReal_mul (abs_nonneg _)]; ring
  rw [hcongr, ← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hψ' hψ
    (fun x ↦ φ x * ENNReal.ofReal (Real.exp (-V x)))]

/-- **Implicit importance sampling change-of-variables (Bochner integral form with exact weight)**:
for any real observable $\varphi$, integrating `implicitExactWeight m Φ J ξ * φ (ψ ξ)` over $s$
against `stdGaussian` equals the Lebesgue integral of $\exp(-V(x))\,\varphi(x)$ over $\psi(s)$. -/
theorem integral_pushforward_stdGaussian_mul_implicitExactWeight (hs : MeasurableSet s)
    (hψ : Set.InjOn ψ s) (hψ' : ∀ ξ ∈ s, HasFDerivWithinAt ψ (ψ' ξ) s ξ)
    (hΦV : ∀ ξ ∈ s, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + Φ ξ = V (ψ ξ)) (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ ξ in s, implicitExactWeight m Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ∫ x in ψ '' s, Real.exp (-V x) * φ x ∂volume := by
  rw [stdGaussian_eq_withDensity_raw,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_ofReal_stdGaussianRawDensity m)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ hs]
  have hcongr :
      ∫ ξ in s, (ENNReal.ofReal (stdGaussianRawDensity m ξ)).toReal •
          (implicitExactWeight m Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ)) ∂volume =
        ∫ ξ in s, |(ψ' ξ).det| • (Real.exp (-V (ψ ξ)) * φ (ψ ξ)) ∂volume := by
    refine setIntegral_congr_fun hs fun ξ hξ ↦ ?_
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (stdGaussianRawDensity_pos m ξ).le]
    rw [← mul_assoc, stdGaussian_density_eq_of_potential hΦV hξ, mul_assoc]
  rw [hcongr, ← integral_image_eq_integral_abs_det_fderiv_smul volume hs hψ' hψ
    (fun x ↦ Real.exp (-V x) * φ x)]

/-- Scaled Bochner integral identity for `c * implicitWeight Φ J ξ * φ (ψ ξ)` over $s$ against
`stdGaussian`. -/
theorem integral_pushforward_stdGaussian_mul_implicitWeight (hs : MeasurableSet s)
    (hψ : Set.InjOn ψ s) (hψ' : ∀ ξ ∈ s, HasFDerivWithinAt ψ (ψ' ξ) s ξ)
    (hΦV : ∀ ξ ∈ s, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + Φ ξ = V (ψ ξ))
    (c : ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ ξ in s, c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
      c * (2 * Real.pi) ^ (-(m : ℝ) / 2) * ∫ x in ψ '' s, Real.exp (-V x) * φ x ∂volume := by
  have hfac : ∀ ξ, c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ) =
      (c * (2 * Real.pi) ^ (-(m : ℝ) / 2)) *
        (implicitExactWeight m Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ)) := fun ξ ↦ by
    rw [const_mul_implicitWeight_eq, mul_assoc]
  simp_rw [hfac]
  rw [integral_const_mul, integral_pushforward_stdGaussian_mul_implicitExactWeight hs hψ hψ' hΦV φ]

/-- Integrability transfer between the implicit-sampling integrand on $s$ under `stdGaussian` and
the target integrand $\exp(-V(x))\,\varphi(x)$ on $\psi(s)$ under Lebesgue measure (`c ≠ 0`). -/
theorem integrableOn_implicitWeight_mul_iff (hs : MeasurableSet s)
    (hψ : Set.InjOn ψ s) (hψ' : ∀ ξ ∈ s, HasFDerivWithinAt ψ (ψ' ξ) s ξ)
    (hΦV : ∀ ξ ∈ s, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + Φ ξ = V (ψ ξ))
    {c : ℝ} (hc : c ≠ 0) (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    IntegrableOn (fun ξ ↦ c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ)) s
        (stdGaussian (EuclideanSpace ℝ (Fin m))) ↔
      IntegrableOn (fun x ↦ Real.exp (-V x) * φ x) (ψ '' s) volume := by
  rw [IntegrableOn, stdGaussian_eq_withDensity_raw, restrict_withDensity hs,
    integrable_withDensity_iff_integrable_smul' (measurable_ofReal_stdGaussianRawDensity m)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hscale_ne : c * (2 * Real.pi) ^ (-(m : ℝ) / 2) ≠ 0 :=
    mul_ne_zero hc (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hcongr :
      Integrable (fun ξ ↦ (ENNReal.ofReal (stdGaussianRawDensity m ξ)).toReal •
          (c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ))) (volume.restrict s) ↔
        Integrable (fun ξ ↦ (c * (2 * Real.pi) ^ (-(m : ℝ) / 2)) *
          (|(ψ' ξ).det| • (Real.exp (-V (ψ ξ)) * φ (ψ ξ)))) (volume.restrict s) := by
    refine integrable_congr ?_
    filter_upwards [ae_restrict_mem hs] with ξ hξ
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (stdGaussianRawDensity_pos m ξ).le]
    rw [const_mul_implicitWeight_eq]
    have hdens := stdGaussian_density_eq_of_potential (ψ' := ψ') hΦV hξ
    calc _ = (c * (2 * Real.pi) ^ (-(m : ℝ) / 2)) * (stdGaussianRawDensity m ξ *
            implicitExactWeight m Φ (fun y ↦ (ψ' y).det) ξ) * φ (ψ ξ) := by ring
      _ = _ := by rw [hdens]; ring
  rw [hcongr, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hscale_ne)]
  exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hψ' hψ
    (fun x ↦ Real.exp (-V x) * φ x)).symm

/-- **Self-normalized implicit importance sampling ratio identity**: for any scaling constant
$c > 0$, the ratio of `stdGaussian` expectations over $s$ weighted by
$c\,\mathrm{implicitWeight}(\Phi, \det\psi', \xi)$ equals the ratio of target Lebesgue integrals
weighted by $\exp(-V(x))$ on $\psi(s)$. -/
theorem integral_pushforward_stdGaussian_ratio_eq (hs : MeasurableSet s)
    (hψ : Set.InjOn ψ s) (hψ' : ∀ ξ ∈ s, HasFDerivWithinAt ψ (ψ' ξ) s ξ)
    (hΦV : ∀ ξ ∈ s, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + Φ ξ = V (ψ ξ))
    {c : ℝ} (hc : 0 < c) (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    (∫ ξ in s, c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) /
        (∫ ξ in s, c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ
          ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) =
      (∫ x in ψ '' s, Real.exp (-V x) * φ x ∂volume) /
        (∫ x in ψ '' s, Real.exp (-V x) ∂volume) := by
  have hnum := integral_pushforward_stdGaussian_mul_implicitWeight hs hψ hψ' hΦV c φ
  have hden := integral_pushforward_stdGaussian_mul_implicitWeight hs hψ hψ' hΦV c (fun _ ↦ 1)
  simp only [mul_one] at hden
  rw [hnum, hden, mul_div_mul_left _ _
    (mul_ne_zero hc.ne' (Real.rpow_pos_of_pos (by positivity) _).ne')]

/-- Well-posedness and ratio bridge for implicit importance sampling when the target unnormalized
density $\exp(-V)$ on $\psi(s)$ is almost-everywhere measurable with finite positive partition
function $0 < \int_{\psi(s)} \exp(-V) < \infty$ and $\exp(-V)\,\varphi$ is integrable on
$\psi(s)$. -/
theorem implicitSampling_normalizingConst_pos_and_integrable (hs : MeasurableSet s)
    (hψ : Set.InjOn ψ s) (hψ' : ∀ ξ ∈ s, HasFDerivWithinAt ψ (ψ' ξ) s ξ)
    (hΦV : ∀ ξ ∈ s, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + Φ ξ = V (ψ ξ)) {c : ℝ} (hc : 0 < c)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hV_meas : AEStronglyMeasurable (fun x ↦ Real.exp (-V x)) (volume.restrict (ψ '' s)))
    (hZ_pos : 0 < ∫⁻ x in ψ '' s, ENNReal.ofReal (Real.exp (-V x)) ∂volume)
    (hZ_lt_top : ∫⁻ x in ψ '' s, ENNReal.ofReal (Real.exp (-V x)) ∂volume < ⊤)
    (hφ_int : IntegrableOn (fun x ↦ Real.exp (-V x) * φ x) (ψ '' s) volume) :
    IntegrableOn (fun ξ ↦ c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ) s
        (stdGaussian (EuclideanSpace ℝ (Fin m))) ∧
      IntegrableOn (fun ξ ↦ c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ)) s
        (stdGaussian (EuclideanSpace ℝ (Fin m))) ∧
      0 < ∫ ξ in s, c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) ∧
      0 < ∫ x in ψ '' s, Real.exp (-V x) ∂volume ∧
      (∫ ξ in s, c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ * φ (ψ ξ)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) /
          (∫ ξ in s, c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ
            ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) =
        (∫ x in ψ '' s, Real.exp (-V x) * φ x ∂volume) /
          (∫ x in ψ '' s, Real.exp (-V x) ∂volume) := by
  have hZ_fin : HasFiniteIntegral (fun x ↦ Real.exp (-V x)) (volume.restrict (ψ '' s)) := by
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using hZ_lt_top
  have hZ_int : IntegrableOn (fun x ↦ Real.exp (-V x)) (ψ '' s) volume := ⟨hV_meas, hZ_fin⟩
  have hZ_real_pos : 0 < ∫ x in ψ '' s, Real.exp (-V x) ∂volume := by
    have hof := ofReal_integral_eq_lintegral_ofReal hZ_int
      (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le)
    exact ENNReal.ofReal_pos.mp (hof ▸ hZ_pos)
  have hw_int : IntegrableOn (fun ξ ↦ c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ) s
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
    simpa only [mul_one] using
      (integrableOn_implicitWeight_mul_iff hs hψ hψ' hΦV hc.ne' (fun _ ↦ 1)).mpr
        (by simpa only [mul_one] using hZ_int)
  have hden := integral_pushforward_stdGaussian_mul_implicitWeight hs hψ hψ' hΦV c (fun _ ↦ 1)
  simp only [mul_one] at hden
  have hden_pos : 0 < ∫ ξ in s, c * implicitWeight Φ (fun y ↦ (ψ' y).det) ξ
      ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) := by
    rw [hden]; exact mul_pos (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)) hZ_real_pos
  exact ⟨hw_int, (integrableOn_implicitWeight_mul_iff hs hψ hψ' hΦV hc.ne' φ).mpr hφ_int,
    hden_pos, hZ_real_pos, integral_pushforward_stdGaussian_ratio_eq hs hψ hψ' hΦV hc φ⟩

end PushforwardTheorems

private lemma hasFDerivAt_affine_toEuclideanLin {m : ℕ} (μ : EuclideanSpace ℝ (Fin m))
    (L : Matrix (Fin m) (Fin m) ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ μ + L.toEuclideanLin y)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) L) ξ := by
  have hlin : (fun y : EuclideanSpace ℝ (Fin m) ↦ L.toEuclideanLin y) =
      ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) L) := funext fun y ↦ (Matrix.toEuclideanCLM_apply L y).symm
  simpa only [hlin] using (Matrix.toEuclideanCLM (𝕜 := ℝ) L).hasFDerivAt.const_add μ

private lemma injective_affine_toEuclideanLin {m : ℕ} (μ : EuclideanSpace ℝ (Fin m))
    {L : Matrix (Fin m) (Fin m) ℝ} (hLdet : L.det ≠ 0) :
    Function.Injective (fun ξ : EuclideanSpace ℝ (Fin m) ↦ μ + L.toEuclideanLin ξ) := by
  have hfn : (fun ξ : EuclideanSpace ℝ (Fin m) ↦ μ + L.toEuclideanLin ξ) =
      fun ξ ↦ μ + L.toEuclideanCLE hLdet ξ := funext fun ξ ↦ by simp
  rw [hfn]; exact (add_right_injective μ).comp (L.toEuclideanCLE hLdet).injective

/-- Affine specialization of `lintegral_pushforward_stdGaussian_mul_implicitExactWeight` for
$\psi(\xi) = \mu + L \xi$ with invertible $L$. -/
theorem lintegral_affine_stdGaussian_mul_implicitExactWeight {m : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin m))} (hs : MeasurableSet s)
    (μ : EuclideanSpace ℝ (Fin m)) {L : Matrix (Fin m) (Fin m) ℝ} (hL : IsUnit L)
    {Φ V : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦV : ∀ ξ ∈ s, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + Φ ξ = V (μ + L.toEuclideanLin ξ))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ≥0∞) :
    ∫⁻ ξ in s,
        φ (μ + L.toEuclideanLin ξ) * ENNReal.ofReal (implicitExactWeight m Φ (fun _ ↦ L.det) ξ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ∫⁻ x in (fun ξ ↦ μ + L.toEuclideanLin ξ) '' s,
        φ x * ENNReal.ofReal (Real.exp (-V x)) ∂volume := by
  have hLdet : L.det ≠ 0 := ((L.isUnit_iff_isUnit_det).mp hL).ne_zero
  simpa only [Matrix.det_toEuclideanCLM] using
    lintegral_pushforward_stdGaussian_mul_implicitExactWeight hs
      (injective_affine_toEuclideanLin μ hLdet).injOn
      (fun ξ _ ↦ (hasFDerivAt_affine_toEuclideanLin μ L ξ).hasFDerivWithinAt) hΦV φ

/-- Cholesky/factorization specialization of implicit importance sampling on the full space: when
$L L^\top = S$ with invertible $L$, pushing `stdGaussian` forward along
$\psi(\xi) = \mu + L \xi$ recovers the target integral with potential
$\frac{1}{2}(x - \mu)^\top S^{-1}(x - \mu) + U(x)$. -/
theorem integral_affine_stdGaussian_eq {m : ℕ} (μ : EuclideanSpace ℝ (Fin m))
    {L S : Matrix (Fin m) (Fin m) ℝ} (hL : IsUnit L) (hfac : L * Lᵀ = S)
    (U φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ ξ, implicitExactWeight m (fun y ↦ U (μ + L.toEuclideanLin y)) (fun _ ↦ L.det) ξ *
        φ (μ + L.toEuclideanLin ξ) ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ∫ x, Real.exp
          (-((1 / 2 : ℝ) * dotProduct (x.ofLp - μ.ofLp) (S⁻¹ *ᵥ (x.ofLp - μ.ofLp)) + U x)) *
          φ x ∂volume := by
  have hLdet : L.det ≠ 0 := ((L.isUnit_iff_isUnit_det).mp hL).ne_zero
  let ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun ξ ↦ μ + L.toEuclideanLin ξ
  have himg : ψ '' Set.univ = Set.univ := by
    rw [Set.image_univ, Set.range_eq_univ]
    refine fun x ↦ ⟨(L.toEuclideanCLE hLdet).symm (x - μ), ?_⟩
    dsimp [ψ]; rw [← Matrix.toEuclideanCLE_apply L hLdet, ContinuousLinearEquiv.apply_symm_apply]
    abel
  let V : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦
    (1 / 2 : ℝ) * dotProduct (x.ofLp - μ.ofLp) (S⁻¹ *ᵥ (x.ofLp - μ.ofLp)) + U x
  have hΦV : ∀ ξ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin m))),
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + U (ψ ξ) = V (ψ ξ) := by
    intro ξ _
    have hnorm : (1 / 2 : ℝ) * ‖ξ‖ ^ 2 = (1 / 2 : ℝ) * dotProduct ξ.ofLp ξ.ofLp := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq]
    have hx : (ψ ξ).ofLp = μ.ofLp + L *ᵥ ξ.ofLp := by
      simp only [ψ, ofLp_add, Matrix.ofLp_toLpLin]
    have hq := quadForm_factor_solve hL hfac hx
    dsimp [V]; linarith
  have hres := integral_pushforward_stdGaussian_mul_implicitExactWeight MeasurableSet.univ
    (injective_affine_toEuclideanLin μ hLdet).injOn
    (fun ξ _ ↦ (hasFDerivAt_affine_toEuclideanLin μ L ξ).hasFDerivWithinAt) hΦV φ
  rw [setIntegral_univ, himg, setIntegral_univ] at hres
  simpa only [Matrix.det_toEuclideanCLM] using hres

end ImplicitImportanceSampling

/-! ### 3. Inverse-CDF cumulative weight resampling -/

section InverseCDFResampling

/-- Cumulative sum $C_i(w) = \sum_{j < i} w_j$ of importance weights
$w : \mathrm{Fin}\,M \to \mathbb{R}$. -/
@[expose]
def resamplingCumWeight {M : ℕ} (w : Fin M → ℝ) (i : ℕ) : ℝ :=
  ∑ j : Fin M with j.val < i, w j

/-- Definitional unfolding of `resamplingCumWeight w`. -/
lemma resamplingCumWeight_def {M : ℕ} (w : Fin M → ℝ) :
    resamplingCumWeight w = fun i ↦ ∑ j : Fin M with j.val < i, w j := rfl

/-- Pointwise evaluation of `resamplingCumWeight w i`. -/
@[simp, grind =]
lemma resamplingCumWeight_apply {M : ℕ} (w : Fin M → ℝ) (i : ℕ) :
    resamplingCumWeight w i = ∑ j : Fin M with j.val < i, w j := rfl

/-- At `i = 0`, the cumulative weight vanishes. -/
lemma resamplingCumWeight_zero {M : ℕ} (w : Fin M → ℝ) : resamplingCumWeight w 0 = 0 := by
  simp [resamplingCumWeight_apply]

/-- Step recursion for `resamplingCumWeight` at `i < M`. -/
lemma resamplingCumWeight_succ {M : ℕ} (w : Fin M → ℝ) {i : ℕ} (hi : i < M) :
    resamplingCumWeight w (i + 1) = resamplingCumWeight w i + w ⟨i, hi⟩ := by
  rw [resamplingCumWeight_apply, resamplingCumWeight_apply]
  have hset : (Finset.univ.filter fun j : Fin M ↦ j.val < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter fun j : Fin M ↦ j.val < i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

/-- For `M ≤ i`, `resamplingCumWeight w i` equals the total weight sum $\sum_j w_j$. -/
lemma resamplingCumWeight_eq_sum_of_le {M : ℕ} (w : Fin M → ℝ) {i : ℕ} (hi : M ≤ i) :
    resamplingCumWeight w i = ∑ j : Fin M, w j := by
  rw [resamplingCumWeight_apply]
  have hset : (Finset.univ.filter fun j : Fin M ↦ j.val < i) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_of_lt_of_le j.isLt hi
  rw [hset]

/-- Monotonicity of `resamplingCumWeight w` when all weights are nonnegative. -/
lemma resamplingCumWeight_mono {M : ℕ} {w : Fin M → ℝ} (hw : ∀ j, 0 ≤ w j) {i₁ i₂ : ℕ}
    (h : i₁ ≤ i₂) : resamplingCumWeight w i₁ ≤ resamplingCumWeight w i₂ := by
  rw [resamplingCumWeight_apply, resamplingCumWeight_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact lt_of_lt_of_le hj h)
    (fun j _ _ ↦ hw j)

/-- Nonnegativity of `resamplingCumWeight w i` when all weights are nonnegative. -/
lemma resamplingCumWeight_nonneg {M : ℕ} {w : Fin M → ℝ} (hw : ∀ j, 0 ≤ w j) (i : ℕ) :
    0 ≤ resamplingCumWeight w i := Finset.sum_nonneg fun j _ ↦ hw j

/-- Under `IsProbDist w`, `resamplingCumWeight w M = 1`. -/
lemma IsProbDist.resamplingCumWeight_eq_one {M : ℕ} {w : Fin M → ℝ} (hw : IsProbDist w) :
    resamplingCumWeight w M = 1 := by
  rw [resamplingCumWeight_eq_sum_of_le w le_rfl, hw.sum_eq_one]

/-- Under `IsProbDist w`, every cumulative weight is at most $1$. -/
lemma IsProbDist.resamplingCumWeight_le_one {M : ℕ} {w : Fin M → ℝ} (hw : IsProbDist w) (i : ℕ) :
    resamplingCumWeight w i ≤ 1 := by
  rw [← hw.sum_eq_one, resamplingCumWeight_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ hw.nonneg j

/-- Inverse-CDF resampling index selecting the first index $i \in \mathrm{Fin}\,M$ with
$C_i(w) < \theta \le C_{i+1}(w)$, defaulting to $0$ outside the weight range. -/
@[expose]
noncomputable def resamplingIndex {M : ℕ} [NeZero M] (w : Fin M → ℝ) (θ : ℝ) : Fin M := by
  classical
  exact if h : ∃ i : Fin M, resamplingCumWeight w i.val < θ ∧ θ ≤ resamplingCumWeight w (i.val + 1)
    then Fin.find (fun i ↦ resamplingCumWeight w i.val < θ ∧
        θ ≤ resamplingCumWeight w (i.val + 1)) h
    else 0

/-- Definitional unfolding of `resamplingIndex w`. -/
lemma resamplingIndex_def {M : ℕ} [NeZero M] (w : Fin M → ℝ) : resamplingIndex w = fun θ ↦ by
    classical
    exact if h : ∃ i : Fin M, resamplingCumWeight w i.val < θ ∧
        θ ≤ resamplingCumWeight w (i.val + 1)
      then Fin.find (fun i ↦ resamplingCumWeight w i.val < θ ∧
          θ ≤ resamplingCumWeight w (i.val + 1)) h
      else 0 := rfl

private lemma exists_resamplingInterval_of_mem_Ioc {M : ℕ} {w : Fin M → ℝ}
    (hw : IsProbDist w) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ i : Fin M, resamplingCumWeight w i.val < θ ∧ θ ≤ resamplingCumWeight w (i.val + 1) := by
  classical
  have hM_exists : ∃ k : ℕ, k ≤ M ∧ θ ≤ resamplingCumWeight w k :=
    ⟨M, le_rfl, hw.resamplingCumWeight_eq_one ▸ hθ.2⟩
  set k := Nat.find hM_exists
  have hk_spec : k ≤ M ∧ θ ≤ resamplingCumWeight w k := Nat.find_spec hM_exists
  have hk_pos : 0 < k := by
    by_contra hk0
    have hle := hk_spec.2
    rw [Nat.eq_zero_of_not_pos hk0, resamplingCumWeight_zero] at hle
    linarith [hθ.1]
  refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
  · by_contra hle; exact Nat.find_min hM_exists (m := k - 1) (by omega) ⟨by omega, not_lt.mp hle⟩
  · simpa [Nat.sub_add_cancel hk_pos] using hk_spec.2

private lemma unique_resamplingInterval {M : ℕ} {w : Fin M → ℝ} (hw : ∀ j, 0 ≤ w j) {θ : ℝ}
    {i₁ i₂ : Fin M}
    (h1 : resamplingCumWeight w i₁.val < θ ∧ θ ≤ resamplingCumWeight w (i₁.val + 1))
    (h2 : resamplingCumWeight w i₂.val < θ ∧ θ ≤ resamplingCumWeight w (i₂.val + 1)) : i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · linarith [resamplingCumWeight_mono hw (Nat.succ_le_of_lt hlt), h1.2, h2.1]
  · rfl
  · linarith [resamplingCumWeight_mono hw (Nat.succ_le_of_lt hgt), h2.2, h1.1]

/-- For nonnegative weights $w$, if $C_i(w) < \theta \le C_{i+1}(w)$ then
`resamplingIndex w θ = i`. -/
lemma resamplingIndex_eq_of_mem_Ioc {M : ℕ} [NeZero M] {w : Fin M → ℝ} (hw : ∀ j, 0 ≤ w j)
    {θ : ℝ} {i : Fin M} (hlo : resamplingCumWeight w i.val < θ)
    (hhi : θ ≤ resamplingCumWeight w (i.val + 1)) : resamplingIndex w θ = i := by
  classical
  rw [resamplingIndex_def]; dsimp only; split_ifs with h
  · exact unique_resamplingInterval hw (by convert Fin.find_spec h) ⟨hlo, hhi⟩
  · exact absurd ⟨i, hlo, hhi⟩ h

/-- Equivalence characterizing `resamplingIndex w θ = i` for $\theta \in (0, 1]$ under
`IsProbDist w`. -/
lemma resamplingIndex_eq_iff_of_isProbDist {M : ℕ} [NeZero M] {w : Fin M → ℝ} (hw : IsProbDist w)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (i : Fin M) :
    resamplingIndex w θ = i ↔
      resamplingCumWeight w i.val < θ ∧ θ ≤ resamplingCumWeight w (i.val + 1) := by
  refine ⟨fun hi ↦ ?_, fun hmem ↦ resamplingIndex_eq_of_mem_Ioc hw.nonneg hmem.1 hmem.2⟩
  classical
  rw [resamplingIndex_def] at hi; dsimp only at hi; split_ifs at hi with hex
  · rw [← hi]; convert Fin.find_spec hex
  · exact absurd (exists_resamplingInterval_of_mem_Ioc hw hθ) hex

/-- Measurability of `resamplingIndex w` for any weight vector
$w : \mathrm{Fin}\,M \to \mathbb{R}$. -/
@[fun_prop]
theorem measurable_resamplingIndex {M : ℕ} [NeZero M] (w : Fin M → ℝ) :
    Measurable (resamplingIndex w) := by
  classical
  refine measurable_to_countable' fun i ↦ ?_
  let J : Fin M → Set ℝ := fun j ↦
    Set.Ioc (resamplingCumWeight w j.val) (resamplingCumWeight w (j.val + 1))
  have hIoc : ∀ j : Fin M, MeasurableSet (J j) := fun _ ↦ measurableSet_Ioc
  have hex_meas : MeasurableSet {θ : ℝ | ∃ j : Fin M, θ ∈ J j} := by
    rw [show {θ : ℝ | ∃ j : Fin M, θ ∈ J j} = ⋃ j : Fin M, J j by ext θ; simp]
    exact MeasurableSet.iUnion hIoc
  have hfind : ∀ θ, (resamplingIndex w θ = i) ↔
      ((∃ j : Fin M, θ ∈ J j) ∧ θ ∈ J i ∧ ∀ j < i, θ ∉ J j) ∨
        (¬ (∃ j : Fin M, θ ∈ J j) ∧ i = 0) := by
    intro θ; rw [resamplingIndex_def]; dsimp only; split_ifs with hex
    · have heq : Fin.find (fun k ↦ resamplingCumWeight w k.val < θ ∧
          θ ≤ resamplingCumWeight w (k.val + 1)) hex = i ↔ θ ∈ J i ∧ ∀ j < i, θ ∉ J j := by
        convert Fin.find_eq_iff hex (i := i) <;> simp only [J, Set.mem_Ioc]
      rw [heq]; simp only [J, Set.mem_Ioc] at hex ⊢
      simp only [hex, true_and, not_true_eq_false, false_and, or_false]
    · simp only [J, Set.mem_Ioc] at hex ⊢
      simp only [hex, not_false_eq_true, true_and, false_and, false_or, eq_comm]
  have hpre : resamplingIndex w ⁻¹' {i} =
      ({θ : ℝ | ∃ j : Fin M, θ ∈ J j} ∩ (J i ∩ ⋂ j : Fin M, ⋂ (_ : j < i), (J j)ᶜ)) ∪
        ({θ : ℝ | ∃ j : Fin M, θ ∈ J j}ᶜ ∩ {θ : ℝ | i = 0}) := by
    ext θ; simp only [Set.mem_preimage, Set.mem_singleton_iff, hfind θ, Set.mem_union,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
  rw [hpre]
  refine (hex_meas.inter ((hIoc i).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hIoc j).compl))).union
    (hex_meas.compl.inter ?_)
  by_cases hi0 : i = 0 <;> simp [hi0]

/-- **Inverse-CDF resampling law**: under the standard uniform measure on $(0, 1]$, the probability
of drawing index $i$ via `resamplingIndex w` equals `ENNReal.ofReal (w i)`. -/
theorem uniformMeasure_resamplingIndex_eq {M : ℕ} [NeZero M] {w : Fin M → ℝ} (hw : IsProbDist w)
    (i : Fin M) :
    TauCeti.Probability.uniformMeasure 0 1 {θ | resamplingIndex w θ = i} =
      ENNReal.ofReal (w i) := by
  have hinter : {θ | resamplingIndex w θ = i} ∩ Set.Ioc (0 : ℝ) 1 =
      Set.Ioc (resamplingCumWeight w i.val) (resamplingCumWeight w (i.val + 1)) := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
    constructor
    · rintro ⟨hidx, h0, h1⟩; exact (resamplingIndex_eq_iff_of_isProbDist hw ⟨h0, h1⟩ i).mp hidx
    · rintro ⟨hlo, hhi⟩
      have h0 : 0 < θ := lt_of_le_of_lt (resamplingCumWeight_nonneg hw.nonneg i.val) hlo
      have h1 : θ ≤ 1 := hhi.trans (hw.resamplingCumWeight_le_one (i.val + 1))
      exact ⟨(resamplingIndex_eq_iff_of_isProbDist hw ⟨h0, h1⟩ i).mpr ⟨hlo, hhi⟩, h0, h1⟩
  rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one, inv_one, one_mul, resamplingCumWeight_succ w i.isLt, add_sub_cancel_left]

private lemma resampling_comp_eq_sum_indicator {M : ℕ} [NeZero M] {X : Type*} (w : Fin M → ℝ)
    (x : Fin M → X) (φ : X → ℝ) : (fun θ ↦ φ (x (resamplingIndex w θ))) = fun θ ↦
      ∑ i : Fin M, ({θ' : ℝ | resamplingIndex w θ' = i}.indicator (fun _ ↦ φ (x i))) θ := by
  funext θ; rw [Finset.sum_eq_single (resamplingIndex w θ)]
  · simp
  · intro i _ hi; simp [Set.indicator_of_notMem, ne_comm.mp hi]
  · simp

private lemma integrable_resampling_indicator {M : ℕ} [NeZero M] {X : Type*} (w : Fin M → ℝ)
    (x : Fin M → X) (φ : X → ℝ) (i : Fin M) :
    Integrable ({θ' : ℝ | resamplingIndex w θ' = i}.indicator (fun _ ↦ φ (x i)))
      (TauCeti.Probability.uniformMeasure 0 1) :=
  (integrable_indicator_iff ((measurable_resamplingIndex w) (measurableSet_singleton i))).mpr
    integrableOn_const

/-- **Unbiased single-draw resampling expectation**: integrating
$\varphi(x(\mathrm{resamplingIndex}(w, \theta)))$ against the standard uniform measure equals the
weighted sum $\sum_i w_i \varphi(x_i)$. -/
theorem integral_resampling_eq {M : ℕ} [NeZero M] {X : Type*} {w : Fin M → ℝ} (hw : IsProbDist w)
    (x : Fin M → X) (φ : X → ℝ) :
    ∫ θ, φ (x (resamplingIndex w θ)) ∂(TauCeti.Probability.uniformMeasure 0 1) =
      ∑ i : Fin M, w i * φ (x i) := by
  rw [resampling_comp_eq_sum_indicator w x φ,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_resampling_indicator w x φ i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmeas : MeasurableSet {θ : ℝ | resamplingIndex w θ = i} :=
    (measurable_resamplingIndex w) (measurableSet_singleton i)
  rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, Measure.real,
    uniformMeasure_resamplingIndex_eq hw i, ENNReal.toReal_ofReal (hw.nonneg i)]

/-- **Unbiased empirical-average resampling expectation**: for $N \ge 1$ i.i.d. standard uniform
draws $\theta_0, \dots, \theta_{N-1}$, the resampled empirical average
$N^{-1} \sum_{k=0}^{N-1} \varphi(x(\mathrm{resamplingIndex}(w, \theta_k)))$ has expectation
$\sum_{i=0}^{M-1} w_i \varphi(x_i)$. -/
theorem integral_avg_resampling_eq {M N : ℕ} [NeZero M] (hN : 0 < N) {X : Type*} {w : Fin M → ℝ}
    (hw : IsProbDist w) (x : Fin M → X) (φ : X → ℝ) :
    ∫ θ : Fin N → ℝ, (N : ℝ)⁻¹ * ∑ k : Fin N, φ (x (resamplingIndex w (θ k)))
        ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1) =
      ∑ i : Fin M, w i * φ (x i) := by
  let μ := Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1
  have hint_comp : Integrable (fun θ ↦ φ (x (resamplingIndex w θ)))
      (TauCeti.Probability.uniformMeasure 0 1) := by
    rw [resampling_comp_eq_sum_indicator w x φ]
    exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_resampling_indicator w x φ i
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun θ : Fin N → ℝ ↦ φ (x (resamplingIndex w (θ k)))) μ := fun k _ ↦
    ((measurePreserving_eval _ k).integrable_comp_of_integrable hint_comp :
      Integrable ((fun u ↦ φ (x (resamplingIndex w u))) ∘ Function.eval k) μ)
  rw [integral_const_mul, integral_finsetSum Finset.univ hterm]
  have hg_sm : StronglyMeasurable ((fun i : Fin M ↦ φ (x i)) ∘ resamplingIndex w) :=
    (StronglyMeasurable.of_discrete (f := fun i : Fin M ↦ φ (x i))).comp_measurable
      (measurable_resamplingIndex w)
  have heval : ∀ k : Fin N,
      ∫ θ : Fin N → ℝ, φ (x (resamplingIndex w (θ k))) ∂μ = ∑ i : Fin M, w i * φ (x i) :=
    fun k ↦ by
      have hmp := measurePreserving_eval
        (fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1) k
      have heq : ∫ θ : Fin N → ℝ, φ (x (resamplingIndex w (θ k))) ∂μ =
          ∫ y, ((fun i : Fin M ↦ φ (x i)) ∘ resamplingIndex w) y ∂(μ.map (Function.eval k)) :=
        (integral_map hmp.measurable.aemeasurable hg_sm.aestronglyMeasurable).symm
      rw [heq, hmp.map_eq]
      exact integral_resampling_eq hw x φ
  simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne') _

/-- Nonzero constant scaling invariance of `ProbabilityTheory.normalizeWeights`. -/
theorem normalizeWeights_const_mul {κ : Type*} [Fintype κ] {c : ℝ} (hc : c ≠ 0)
    (wHat : κ → ℝ) : normalizeWeights (fun i ↦ c * wHat i) = normalizeWeights wHat := by
  ext i; simp only [normalizeWeights_apply, ← Finset.mul_sum]; exact mul_div_mul_left _ _ hc

/-- Resampling law for unnormalized nonnegative importance weights normalized via
`ProbabilityTheory.normalizeWeights`. -/
theorem uniformMeasure_resamplingIndex_normalizeWeights_eq {M : ℕ} [NeZero M] {wHat : Fin M → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ wHat i) (hw_pos : ∃ i, 0 < wHat i) (i : Fin M) :
    TauCeti.Probability.uniformMeasure 0 1 {θ | resamplingIndex (normalizeWeights wHat) θ = i} =
      ENNReal.ofReal (normalizeWeights wHat i) :=
  uniformMeasure_resamplingIndex_eq (isProbDist_normalizeWeights hw_nonneg hw_pos) i

/-- **End-to-end implicit-weight resampling and ESS bridge**: given particles $x$, latent samples
$\xi$, and unnormalized implicit weights $c \cdot \mathrm{implicitWeight}(\Phi, J, \xi_i)$ with
$c > 0$ and at least one nonvanishing Jacobian $J(\xi_{i_0}) \neq 0$, the normalized weights $w$
satisfy `IsProbDist w`, are invariant under $c$, satisfy $1 \le \mathrm{ESS}(w) \le M$, and yield
unbiased $N$-draw resampling expectation $\sum_i w_i \varphi(x_i)$. -/
theorem integral_avg_resampling_implicitWeight_eq {M N : ℕ} [NeZero M] (hN : 0 < N)
    {E X : Type*} (Φ : E → ℝ) (J : E → ℝ) (ξ : Fin M → E) {c : ℝ} (hc : 0 < c)
    (hJ : ∃ i₀ : Fin M, J (ξ i₀) ≠ 0) (x : Fin M → X) (φ : X → ℝ) :
    let w := normalizeWeights (fun i ↦ c * implicitWeight Φ J (ξ i))
    IsProbDist w ∧ w = normalizeWeights (fun i ↦ implicitWeight Φ J (ξ i)) ∧
      1 ≤ effectiveSampleSize w ∧ effectiveSampleSize w ≤ M ∧
      ∫ θ : Fin N → ℝ, (N : ℝ)⁻¹ * ∑ k : Fin N, φ (x (resamplingIndex w (θ k)))
          ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1) =
        ∑ i : Fin M, normalizeWeights (fun j ↦ implicitWeight Φ J (ξ j)) i * φ (x i) := by
  have hw_nonneg : ∀ i : Fin M, 0 ≤ c * implicitWeight Φ J (ξ i) := fun i ↦
    mul_nonneg hc.le (implicitWeight_nonneg Φ J (ξ i))
  have hw_pos : ∃ i : Fin M, 0 < c * implicitWeight Φ J (ξ i) := by
    rcases hJ with ⟨i₀, hi₀⟩
    exact ⟨i₀, mul_pos hc (mul_pos (Real.exp_pos _) (abs_pos.mpr hi₀))⟩
  have hprob := isProbDist_normalizeWeights hw_nonneg hw_pos
  have hinv := normalizeWeights_const_mul hc.ne' (fun i ↦ implicitWeight Φ J (ξ i))
  refine ⟨hprob, hinv, hprob.one_le_effectiveSampleSize, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using hprob.effectiveSampleSize_le_card
  · rw [integral_avg_resampling_eq hN hprob x φ, hinv]

end InverseCDFResampling

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private def witnessCholeskyL : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else if i = j then 2 else 1

private def witnessPriorCov : Matrix (Fin 2) (Fin 2) ℝ := witnessCholeskyL * witnessCholeskyLᵀ

private def witnessMeasCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 4 else 2) else 2

private def witnessObsH : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else 1

private lemma isUnit_witnessCholeskyL : IsUnit witnessCholeskyL := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; norm_num [witnessCholeskyL]

private lemma posDef_witnessPriorCov : witnessPriorCov.PosDef := by
  rw [witnessPriorCov]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self witnessCholeskyL
      (Matrix.vecMul_injective_of_isUnit isUnit_witnessCholeskyL)

private lemma posDef_witnessMeasCov : witnessMeasCov.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMeasCov], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ witnessMeasCov *ᵥ x = (2 * x 0 + x 1) ^ 2 + x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, witnessMeasCov,
      Matrix.of_apply, Fin.isValue]; norm_num; ring
  rw [hquad]
  rcases hne with h0 | h1
  · by_cases h1' : x 1 = 0
    · simp only [h1', add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      nlinarith [sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (2 * x 0 + x 1), sq_pos_of_ne_zero h1']
  · nlinarith [sq_nonneg (2 * x 0 + x 1), sq_pos_of_ne_zero h1]

/-- **Positive coupled `Fin 2` witness**: there exist coupled non-diagonal symmetric
positive-definite matrices `P, R`, a coupled observation matrix `H`, a lower-triangular Cholesky
factor `L` with positive diagonal satisfying `L * Lᵀ = P` and `IsUnit L`, nonzero vectors
`μ, ξ, z` with `x = μ + L *ᵥ ξ`, and non-uniform probability weights `w` simultaneously realizing
`quadForm_add_meas_eq_posterior_add_remainder`, `multivariateGaussianPDFReal_prior_mul_obs_eq`,
`quadForm_factor_solve`, and `uniformMeasure_resamplingIndex_eq`. -/
theorem exists_implicitSampling_coupled_fin_two_witness :
    ∃ (L P R H : Matrix (Fin 2) (Fin 2) ℝ) (μ ξ x z w : Fin 2 → ℝ)
      (_ : P.PosDef) (_ : R.PosDef),
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L ∧ L * Lᵀ = P ∧
      P 0 1 ≠ 0 ∧ R 0 1 ≠ 0 ∧ H 0 1 ≠ 0 ∧ x = μ + L *ᵥ ξ ∧
      (1 / 2 : ℝ) * dotProduct (x - μ) (P⁻¹ *ᵥ (x - μ)) +
          (1 / 2 : ℝ) * dotProduct (H *ᵥ x - z) (R⁻¹ *ᵥ (H *ᵥ x - z)) =
        (1 / 2 : ℝ) * dotProduct (x - kalmanPosteriorMean H P R μ z)
            ((kalmanMeasUpdateCov H R P)⁻¹ *ᵥ (x - kalmanPosteriorMean H P R μ z)) +
          kalmanRemainderQuadForm H P R μ z ∧
      TauCeti.Probability.multivariateGaussianPDFReal (toLp 2 μ) P (toLp 2 x) *
          TauCeti.Probability.multivariateGaussianPDFReal (toLp 2 (H *ᵥ x)) R (toLp 2 z) =
        TauCeti.Probability.multivariateGaussianPDFReal
            (toLp 2 (kalmanPosteriorMean H P R μ z)) (kalmanMeasUpdateCov H R P) (toLp 2 x) *
          TauCeti.Probability.multivariateGaussianPDFReal
            (toLp 2 (H *ᵥ μ)) (kalmanInnovCov H R P) (toLp 2 z) ∧
      (1 / 2 : ℝ) * dotProduct (x - μ) (P⁻¹ *ᵥ (x - μ)) = (1 / 2 : ℝ) * dotProduct ξ ξ ∧
      IsProbDist w ∧ resamplingIndex w (1 / 4) = 0 ∧ resamplingIndex w (3 / 4) = 1 ∧
      ∀ i : Fin 2,
        TauCeti.Probability.uniformMeasure 0 1 {θ | resamplingIndex w θ = i} =
          ENNReal.ofReal (w i) := by
  let μ : Fin 2 → ℝ := ![1, -1]; let ξ : Fin 2 → ℝ := ![1, 1]
  let x : Fin 2 → ℝ := μ + witnessCholeskyL *ᵥ ξ; let z : Fin 2 → ℝ := ![2, 1]
  let w : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  have hL_tri : witnessCholeskyL.IsLowerTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [witnessCholeskyL]
  have hL_pos : ∀ i : Fin 2, 0 < witnessCholeskyL i i := fun i ↦ by
    fin_cases i <;> norm_num [witnessCholeskyL]
  have hP01 : witnessPriorCov 0 1 ≠ 0 := by
    simp [witnessPriorCov, witnessCholeskyL, Matrix.mul_apply, Fin.sum_univ_two]
  have hw_prob : IsProbDist w := by
    rw [isProbDist_iff, Fin.sum_univ_two]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [w], by norm_num [w]⟩
  have hres0 : resamplingIndex w (1 / 4) = 0 := by
    refine resamplingIndex_eq_of_mem_Ioc hw_prob.nonneg ?_ ?_
    · rw [Fin.val_zero, resamplingCumWeight_zero]; norm_num
    · rw [Fin.val_zero, resamplingCumWeight_succ w (by decide : 0 < 2), resamplingCumWeight_zero]
      norm_num [w]
  have hres1 : resamplingIndex w (3 / 4) = 1 := by
    refine resamplingIndex_eq_of_mem_Ioc hw_prob.nonneg ?_ ?_
    · rw [Fin.val_one, resamplingCumWeight_succ w (by decide : 0 < 2), resamplingCumWeight_zero]
      norm_num [w]
    · rw [Fin.val_one, resamplingCumWeight_eq_sum_of_le w (by omega : 2 ≤ 1 + 1),
        hw_prob.sum_eq_one]; norm_num
  exact ⟨witnessCholeskyL, witnessPriorCov, witnessMeasCov, witnessObsH, μ, ξ, x, z, w,
    posDef_witnessPriorCov, posDef_witnessMeasCov, hL_tri, hL_pos, isUnit_witnessCholeskyL, rfl,
    hP01, by simp [witnessMeasCov], by simp [witnessObsH], rfl,
    quadForm_add_meas_eq_posterior_add_remainder witnessObsH posDef_witnessPriorCov
      posDef_witnessMeasCov μ x z,
    multivariateGaussianPDFReal_prior_mul_obs_eq witnessObsH posDef_witnessPriorCov
      posDef_witnessMeasCov μ x z,
    quadForm_factor_solve isUnit_witnessCholeskyL rfl rfl,
    hw_prob, hres0, hres1, fun i ↦ uniformMeasure_resamplingIndex_eq hw_prob i⟩

private lemma diag_fin_two_inv_zero_snd (a : ℝ) :
    (Matrix.diagonal (![a, 0] : Fin 2 → ℝ))⁻¹ = 0 :=
  Matrix.nonsing_inv_apply_not_isUnit _ (by simp [Matrix.det_diagonal])

private lemma diag_fin_two_inv_ne_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal (![a, b] : Fin 2 → ℝ))⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

private lemma kalmanInnovCov_one_one_diag (a b : ℝ) :
    kalmanInnovCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (Matrix.diagonal ![a, b]) =
      Matrix.diagonal ![a + 1, b + 1] := by
  rw [kalmanInnovCov_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma kalmanInnovCov_one_diag_one (c d : ℝ) :
    kalmanInnovCov (1 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.diagonal ![c, d]) 1 =
      Matrix.diagonal ![1 + c, 1 + d] := by
  rw [kalmanInnovCov_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Sharpness witness (singular prior covariance)**: on `Fin 2`, taking the singular
positive-semidefinite prior covariance `P = diag(1, 0)` with `R = I₂` and `H = I₂` violates
`quadForm_add_meas_eq_posterior_add_remainder`. -/
theorem exists_quadForm_completion_fails_of_singular_prior :
    ∃ (H P R : Matrix (Fin 2) (Fin 2) ℝ) (μ x z : Fin 2 → ℝ),
      P.PosSemidef ∧ ¬ P.PosDef ∧ R.PosDef ∧
      (1 / 2 : ℝ) * dotProduct (x - μ) (P⁻¹ *ᵥ (x - μ)) +
          (1 / 2 : ℝ) * dotProduct (H *ᵥ x - z) (R⁻¹ *ᵥ (H *ᵥ x - z)) ≠
        (1 / 2 : ℝ) * dotProduct (x - kalmanPosteriorMean H P R μ z)
            ((kalmanMeasUpdateCov H R P)⁻¹ *ᵥ (x - kalmanPosteriorMean H P R μ z)) +
          kalmanRemainderQuadForm H P R μ z := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hP_psd : P.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hP_not_pd : ¬ P.PosDef := fun h ↦ by have := h.diag_pos (i := 1); simp [P] at this
  have hSinv : (kalmanInnovCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 P)⁻¹ =
      Matrix.diagonal ![1 / 2, 1] := by
    rw [kalmanInnovCov_one_one_diag, diag_fin_two_inv_ne_zero (by norm_num) (by norm_num)]; norm_num
  have hK : kalmanFilterGain (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 P =
      Matrix.diagonal ![1 / 2, 0] := by
    rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, hSinv, Matrix.transpose_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hPplus_inv : (kalmanMeasUpdateCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 P)⁻¹ = 0 := by
    have hPplus : kalmanMeasUpdateCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 P =
        Matrix.diagonal ![1 / 2, 0] := by
      rw [kalmanMeasUpdateCov_def, hK, Matrix.mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [hPplus, diag_fin_two_inv_zero_snd]
  refine ⟨1, P, 1, 0, ![1, 0], ![2, 0], hP_psd, hP_not_pd, Matrix.PosDef.one, ?_⟩
  rw [kalmanRemainderQuadForm_apply, hPplus_inv, diag_fin_two_inv_zero_snd, hSinv]
  simp only [Matrix.one_mulVec, inv_one, zero_mulVec, dotProduct_zero, mul_zero, zero_add, sub_zero]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]; norm_num

/-- **Sharpness witness (invertible indefinite prior covariance)**: on `Fin 2`, taking the
invertible symmetric indefinite matrix `P = diag(1, -1)` with `R = I₂` and `H = I₂` produces a
singular innovation covariance `P + R = diag(2, 0)` and violates
`quadForm_add_meas_eq_posterior_add_remainder`. -/
theorem exists_quadForm_completion_fails_of_indefinite_prior :
    ∃ (H P R : Matrix (Fin 2) (Fin 2) ℝ) (μ x z : Fin 2 → ℝ),
      IsUnit P ∧ P.IsSymm ∧ ¬ P.PosSemidef ∧ R.PosDef ∧
      (1 / 2 : ℝ) * dotProduct (x - μ) (P⁻¹ *ᵥ (x - μ)) +
          (1 / 2 : ℝ) * dotProduct (H *ᵥ x - z) (R⁻¹ *ᵥ (H *ᵥ x - z)) ≠
        (1 / 2 : ℝ) * dotProduct (x - kalmanPosteriorMean H P R μ z)
            ((kalmanMeasUpdateCov H R P)⁻¹ *ᵥ (x - kalmanPosteriorMean H P R μ z)) +
          kalmanRemainderQuadForm H P R μ z := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  have hP_unit : IsUnit P := by rw [Matrix.isUnit_iff_isUnit_det]; simp [P, Matrix.det_diagonal]
  have hP_not_psd : ¬ P.PosSemidef := fun h ↦ by
    have := Matrix.posSemidef_diagonal_iff.mp h 1; norm_num at this
  have hPinv : P⁻¹ = P := by
    rw [diag_fin_two_inv_ne_zero (by norm_num) (by norm_num)]; norm_num [P]
  have hSinv : (kalmanInnovCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 P)⁻¹ = 0 := by
    rw [kalmanInnovCov_one_one_diag, show (1 : ℝ) + 1 = 2 by ring,
      show (-1 : ℝ) + 1 = 0 by ring, diag_fin_two_inv_zero_snd]
  have hPplus : kalmanMeasUpdateCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 P = P := by
    rw [kalmanMeasUpdateCov_def, kalmanFilterGain_eq_mul_inv_kalmanInnovCov, hSinv,
      Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.one_mul]
  have hm : kalmanPosteriorMean (1 : Matrix (Fin 2) (Fin 2) ℝ) P 1 0 ![0, 1] = ![0, -1] := by
    rw [kalmanPosteriorMean_def, hPplus, hPinv]
    ext i; fin_cases i <;> simp [P, Matrix.mulVec_diagonal]
  refine ⟨1, P, 1, 0, ![0, 1], ![0, 1], hP_unit, Matrix.isSymm_diagonal _, hP_not_psd,
    Matrix.PosDef.one, ?_⟩
  rw [kalmanRemainderQuadForm_apply, hm, hPplus, hPinv, hSinv]
  simp only [Matrix.one_mulVec, inv_one, zero_mulVec, dotProduct_zero, mul_zero, add_zero, sub_zero]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, P]; norm_num

/-- **Sharpness witness (singular measurement covariance)**: on `Fin 2`, taking `P = I₂`,
`H = I₂`, and the singular positive-semidefinite measurement covariance `R = diag(1, 0)` violates
`quadForm_add_meas_eq_posterior_add_remainder`. -/
theorem exists_quadForm_completion_fails_of_singular_meas :
    ∃ (H P R : Matrix (Fin 2) (Fin 2) ℝ) (μ x z : Fin 2 → ℝ),
      P.PosDef ∧ R.PosSemidef ∧ ¬ R.PosDef ∧
      (1 / 2 : ℝ) * dotProduct (x - μ) (P⁻¹ *ᵥ (x - μ)) +
          (1 / 2 : ℝ) * dotProduct (H *ᵥ x - z) (R⁻¹ *ᵥ (H *ᵥ x - z)) ≠
        (1 / 2 : ℝ) * dotProduct (x - kalmanPosteriorMean H P R μ z)
            ((kalmanMeasUpdateCov H R P)⁻¹ *ᵥ (x - kalmanPosteriorMean H P R μ z)) +
          kalmanRemainderQuadForm H P R μ z := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hR_psd : R.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hR_not_pd : ¬ R.PosDef := fun h ↦ by have := h.diag_pos (i := 1); simp [R] at this
  have hSinv : (kalmanInnovCov (1 : Matrix (Fin 2) (Fin 2) ℝ) R 1)⁻¹ =
      Matrix.diagonal ![1 / 2, 1] := by
    rw [kalmanInnovCov_one_diag_one, diag_fin_two_inv_ne_zero (by norm_num) (by norm_num)]; norm_num
  have hK : kalmanFilterGain (1 : Matrix (Fin 2) (Fin 2) ℝ) R 1 = Matrix.diagonal ![1 / 2, 1] := by
    rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, hSinv, Matrix.transpose_one, Matrix.one_mul,
      Matrix.one_mul]
  have hPplus_inv : (kalmanMeasUpdateCov (1 : Matrix (Fin 2) (Fin 2) ℝ) R 1)⁻¹ = 0 := by
    have hPplus : kalmanMeasUpdateCov (1 : Matrix (Fin 2) (Fin 2) ℝ) R 1 =
        Matrix.diagonal ![1 / 2, 0] := by
      rw [kalmanMeasUpdateCov_def, hK, Matrix.mul_one, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
    rw [hPplus, diag_fin_two_inv_zero_snd]
  refine ⟨1, 1, R, 0, ![1, 0], ![2, 0], Matrix.PosDef.one, hR_psd, hR_not_pd, ?_⟩
  rw [kalmanRemainderQuadForm_apply, hPplus_inv, diag_fin_two_inv_zero_snd, hSinv]
  simp only [Matrix.one_mulVec, inv_one, zero_mulVec, dotProduct_zero, mul_zero, zero_add, sub_zero]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]; norm_num

end Witnesses

end ProbabilityTheory
