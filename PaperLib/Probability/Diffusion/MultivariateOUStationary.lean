module

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Probability.Diffusion.MultivariateOrnsteinUhlenbeck
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Stationary Distributions, Lyapunov Convergence, and Invariance for OU Diffusions

This module bridges the finite-horizon Ornstein–Uhlenbeck covariance to the continuous
controllability Gramian, constructs the stationary Gaussian mean, covariance, and probability
measure, proves exponential convergence of means, covariances, and second moments under Hurwitz
stability, characterizes the stationary covariance as the unique solution of the continuous
algebraic Lyapunov equation, and establishes stationary invariance under the transition kernel for
$$\mathrm{d}X_t = (-M X_t + b)\,\mathrm{d}t + \sigma_0\,\mathrm{d}B_t$$
on `EuclideanSpace ℝ ι` under standard Lean axioms.

## Main declarations
* `ProbabilityTheory.multivariateOUCov_eq_continuousControllabilityGramian`: exact bridge
  identifying `multivariateOUCov M σ₀ t` with
  `Matrix.continuousControllabilityGramian (-M) (σ₀ • 1) t` for all $t \ge 0$.
* `ProbabilityTheory.multivariateOUStationaryMean`,
  `ProbabilityTheory.multivariateOUStationaryMean_def`,
  `ProbabilityTheory.multivariateOUStationaryMean_apply`,
  `ProbabilityTheory.multivariateOUStationaryMean_zero`,
  `ProbabilityTheory.mulVec_ofLp_multivariateOUStationaryMean`,
  `ProbabilityTheory.toEuclideanLin_multivariateOUStationaryMean`,
  `ProbabilityTheory.multivariateOUStationaryCov`,
  `ProbabilityTheory.multivariateOUStationaryCov_def`,
  `ProbabilityTheory.multivariateOUStationaryCov_apply`,
  `ProbabilityTheory.multivariateOUStationaryCov_zero_vol`,
  `ProbabilityTheory.isSymm_multivariateOUStationaryCov`,
  `ProbabilityTheory.posSemidef_multivariateOUStationaryCov`,
  `ProbabilityTheory.posDef_multivariateOUStationaryCov`,
  `ProbabilityTheory.multivariateOUStationaryMeasure`,
  `ProbabilityTheory.multivariateOUStationaryMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureMultivariateOUStationaryMeasure`,
  `ProbabilityTheory.integral_id_multivariateOUStationaryMeasure`,
  `ProbabilityTheory.covMatrix_multivariateOUStationaryMeasure`: stationary mean
  $\mu_\infty = M^{-1} b$, infinite-horizon Gramian covariance $\Sigma_\infty$, and Gaussian
  stationary probability measure $\pi = \mathcal{N}(\mu_\infty, \Sigma_\infty)$ with strict
  positive definiteness when $-M$ is Hurwitz stable and $\sigma_0 \ne 0$.
* `ProbabilityTheory.multivariateOUMean_sub_multivariateOUStationaryMean`,
  `ProbabilityTheory.multivariateOUMean_multivariateOUStationaryMean`,
  `ProbabilityTheory.exists_norm_multivariateOUMean_sub_le`,
  `ProbabilityTheory.tendsto_multivariateOUMean`,
  `ProbabilityTheory.tendsto_multivariateOUCov`,
  `ProbabilityTheory.multivariateOUStationaryCov_eq_add_propagator`,
  `ProbabilityTheory.exists_l2_opNorm_multivariateOUCov_sub_le`: Hurwitz exponential contraction
  and convergence of deterministic means and finite-horizon covariances.
* `ProbabilityTheory.mul_multivariateOUStationaryCov_add_mul_transpose`,
  `ProbabilityTheory.eq_multivariateOUStationaryCov_of_mul_add_mul_transpose_eq`,
  `ProbabilityTheory.existsUnique_mul_add_mul_transpose_eq`,
  `ProbabilityTheory.integral_norm_sq_multivariateOUStationaryMeasure`,
  `ProbabilityTheory.exists_abs_integral_norm_sq_multivariateOUKernel_sub_le`,
  `ProbabilityTheory.tendsto_integral_norm_sq_multivariateOUKernel`: continuous algebraic Lyapunov
  equation existence and uniqueness, stationary second moment, and exponential second-moment
  convergence.
* `ProbabilityTheory.invariant_multivariateOUKernel`: invariance of the stationary Gaussian measure
  $\pi$ under the Ornstein–Uhlenbeck transition kernel $P_t$ for $t \ge 0$ when $-M$ is Hurwitz
  stable.

## References

* Sriram Nagaraj, *Joint Lyapunov Certificates for K-Agent Generative AI Governance: Stochastic
  Stability, Emergent Ensemble Risk, and Zero-Knowledge Governance Attestation*,
  arXiv:2608.09087 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

section BridgeAndStationaryDefs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma smul_one_mul_transpose_smul_one (σ₀ : ℝ) :
    (σ₀ • (1 : Matrix ι ι ℝ)) * (σ₀ • (1 : Matrix ι ι ℝ))ᵀ =
      σ₀ ^ 2 • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, sq]

private lemma toEuclideanCLM_exp_neg_smul (M : Matrix ι ι ℝ) (s : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • (-M))) =
      NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M) := by
  open scoped Matrix.Norms.L2Operator in
  let instRatMat : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let instRatCLM : NormedAlgebra ℚ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    .restrictScalars ℚ ℝ _
  have hmap := NormedSpace.map_exp (toEuclideanCLM (n := ι) (𝕜 := ℝ))
    (Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := ℝ)) (s • (-M))
  rw [map_smul, map_neg] at hmap
  rw [hmap, smul_neg, ← neg_smul]

private lemma multivariateOUPropagator_eq_exp (M : Matrix ι ι ℝ) (s : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    multivariateOUPropagator M s = NormedSpace.exp (s • (-M)) := by
  open scoped Matrix.Norms.L2Operator in
  refine (toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective ?_
  change toEuclideanCLM (𝕜 := ℝ) (multivariateOUPropagator M s) =
    toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • (-M)))
  rw [toEuclideanCLM_multivariateOUPropagator, toEuclideanCLM_exp_neg_smul]

/-- Exact Gramian bridge: for all $t \ge 0$, `multivariateOUCov M σ₀ t` equals the finite-horizon
continuous controllability Gramian `Matrix.continuousControllabilityGramian (-M) (σ₀ • 1) t`. -/
theorem multivariateOUCov_eq_continuousControllabilityGramian (M : Matrix ι ι ℝ) (σ₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    multivariateOUCov M σ₀ t =
      Matrix.continuousControllabilityGramian (-M) (σ₀ • (1 : Matrix ι ι ℝ)) t := by
  open scoped Matrix.Norms.L2Operator in
  ext i j
  rw [multivariateOUCov_apply_of_nonneg M σ₀ ht i j,
    Matrix.continuousControllabilityGramian_apply]
  have hintegrand : ∀ s : ℝ,
      σ₀ ^ 2 * (multivariateOUPropagator M s * (multivariateOUPropagator M s)ᵀ) i j =
        (NormedSpace.exp (s • (-M)) *
          ((σ₀ • (1 : Matrix ι ι ℝ)) * (σ₀ • (1 : Matrix ι ι ℝ))ᵀ) *
          NormedSpace.exp (s • (-M)ᵀ)) i j := by
    intro s
    rw [smul_one_mul_transpose_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul, multivariateOUPropagator_eq_exp,
      ← Matrix.exp_transpose, Matrix.transpose_smul]
  simp_rw [← hintegrand]
  rw [intervalIntegral.integral_const_mul]

/-- Stationary mean $\mu_\infty = M^{-1} b$ of the multivariate Ornstein–Uhlenbeck process on
`EuclideanSpace ℝ ι`. -/
def multivariateOUStationaryMean (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (M⁻¹ *ᵥ b.ofLp)

/-- Unapplied definitional equality for `ProbabilityTheory.multivariateOUStationaryMean`. -/
theorem multivariateOUStationaryMean_def (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    multivariateOUStationaryMean M b = WithLp.toLp 2 (M⁻¹ *ᵥ b.ofLp) := by
  unfold multivariateOUStationaryMean; rfl

/-- Coordinate evaluation of `ProbabilityTheory.multivariateOUStationaryMean`. -/
@[simp, grind =]
theorem multivariateOUStationaryMean_apply (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (i : ι) :
    multivariateOUStationaryMean M b i = (M⁻¹ *ᵥ b.ofLp) i := by
  unfold multivariateOUStationaryMean; rfl

/-- Stationary mean vanishes when the affine forcing vector $b = 0$. -/
@[simp]
theorem multivariateOUStationaryMean_zero (M : Matrix ι ι ℝ) :
    multivariateOUStationaryMean M 0 = 0 := by
  ext i; simp [multivariateOUStationaryMean_apply]

/-- When $-M$ is Hurwitz stable, $M$ is invertible and $M \mu_\infty = b$ at the coordinate
level. -/
theorem mulVec_ofLp_multivariateOUStationaryMean {M : Matrix ι ι ℝ}
    (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) :
    M *ᵥ (multivariateOUStationaryMean M b).ofLp = b.ofLp := by
  have hunitM : IsUnit M := by
    simpa only [neg_neg] using hM.isUnit.neg
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunitM
  rw [multivariateOUStationaryMean_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]

/-- When $-M$ is Hurwitz stable, `M.toEuclideanLin (multivariateOUStationaryMean M b) = b`. -/
theorem toEuclideanLin_multivariateOUStationaryMean {M : Matrix ι ι ℝ}
    (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) :
    M.toEuclideanLin (multivariateOUStationaryMean M b) = b := by
  ext i
  exact congrFun (mulVec_ofLp_multivariateOUStationaryMean hM b) i

/-- Stationary covariance
$\Sigma_\infty = \int_0^\infty e^{-s M} (\sigma_0^2 I) e^{-s M^{\mathsf{T}}}\,\mathrm{d}s$
defined via `Matrix.infiniteControllabilityGramian`. -/
def multivariateOUStationaryCov (M : Matrix ι ι ℝ) (σ₀ : ℝ) : Matrix ι ι ℝ :=
  Matrix.infiniteControllabilityGramian (-M) (σ₀ • (1 : Matrix ι ι ℝ))

/-- Unapplied definitional equality for `ProbabilityTheory.multivariateOUStationaryCov`. -/
theorem multivariateOUStationaryCov_def (M : Matrix ι ι ℝ) (σ₀ : ℝ) :
    multivariateOUStationaryCov M σ₀ =
      Matrix.infiniteControllabilityGramian (-M) (σ₀ • (1 : Matrix ι ι ℝ)) := by
  unfold multivariateOUStationaryCov; rfl

/-- Entrywise evaluation of `ProbabilityTheory.multivariateOUStationaryCov`. -/
@[simp, grind =]
theorem multivariateOUStationaryCov_apply (M : Matrix ι ι ℝ) (σ₀ : ℝ) (i j : ι) :
    multivariateOUStationaryCov M σ₀ i j =
      Matrix.infiniteControllabilityGramian (-M) (σ₀ • (1 : Matrix ι ι ℝ)) i j := by
  unfold multivariateOUStationaryCov; rfl

/-- Vanishing of `ProbabilityTheory.multivariateOUStationaryCov` when $\sigma_0 = 0$. -/
@[simp]
theorem multivariateOUStationaryCov_zero_vol (M : Matrix ι ι ℝ) :
    multivariateOUStationaryCov M 0 = 0 := by
  rw [multivariateOUStationaryCov_def, Matrix.infiniteControllabilityGramian_def]
  simp

/-- Symmetry of `ProbabilityTheory.multivariateOUStationaryCov`. -/
theorem isSymm_multivariateOUStationaryCov (M : Matrix ι ι ℝ) (σ₀ : ℝ) :
    (multivariateOUStationaryCov M σ₀).IsSymm :=
  Matrix.isSymm_infiniteControllabilityGramian (-M) (σ₀ • (1 : Matrix ι ι ℝ))

/-- Positive semidefiniteness of `ProbabilityTheory.multivariateOUStationaryCov`. -/
theorem posSemidef_multivariateOUStationaryCov (M : Matrix ι ι ℝ) (σ₀ : ℝ) :
    (multivariateOUStationaryCov M σ₀).PosSemidef :=
  Matrix.posSemidef_infiniteControllabilityGramian (-M) (σ₀ • (1 : Matrix ι ι ℝ))

/-- Strict positive definiteness of `multivariateOUStationaryCov` whenever $-M$ is Hurwitz
stable and $\sigma_0 \ne 0$. -/
theorem posDef_multivariateOUStationaryCov {M : Matrix ι ι ℝ} (hM : (-M).IsHurwitzStable)
    {σ₀ : ℝ} (hσ : σ₀ ≠ 0) :
    (multivariateOUStationaryCov M σ₀).PosDef := by
  have hpd1 : (multivariateOUCov M σ₀ 1).PosDef :=
    posDef_multivariateOUCov_of_pos M hσ zero_lt_one
  rw [multivariateOUCov_eq_continuousControllabilityGramian M σ₀ zero_le_one] at hpd1
  have hsub :
      (multivariateOUStationaryCov M σ₀ -
        Matrix.continuousControllabilityGramian (-M) (σ₀ • (1 : Matrix ι ι ℝ)) 1).PosSemidef :=
    hM.posSemidef_infiniteControllabilityGramian_sub (σ₀ • (1 : Matrix ι ι ℝ)) 1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      (isSymm_multivariateOUStationaryCov M σ₀).eq]) fun v hv ↦ ?_
  have h1 : 0 < v ⬝ᵥ
      Matrix.continuousControllabilityGramian (-M) (σ₀ • (1 : Matrix ι ι ℝ)) 1 *ᵥ v := by
    simpa [star_trivial] using hpd1.dotProduct_mulVec_pos hv
  have h2 : 0 ≤ v ⬝ᵥ
      (multivariateOUStationaryCov M σ₀ -
        Matrix.continuousControllabilityGramian (-M) (σ₀ • (1 : Matrix ι ι ℝ)) 1) *ᵥ v := by
    simpa [star_trivial] using hsub.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h2
  simpa [star_trivial] using lt_of_lt_of_le h1 h2

/-- Stationary Gaussian probability distribution
$\pi = \mathcal{N}(\mu_\infty, \Sigma_\infty)$ of the multivariate Ornstein–Uhlenbeck process. -/
def multivariateOUStationaryMeasure (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (multivariateOUStationaryMean M b) (multivariateOUStationaryCov M σ₀)

/-- Definitional expansion of `ProbabilityTheory.multivariateOUStationaryMeasure`. -/
theorem multivariateOUStationaryMeasure_def (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) :
    multivariateOUStationaryMeasure M b σ₀ =
      multivariateGaussian (multivariateOUStationaryMean M b)
        (multivariateOUStationaryCov M σ₀) := by
  unfold multivariateOUStationaryMeasure; rfl

/-- `multivariateOUStationaryMeasure` is always a probability measure. -/
instance instIsProbabilityMeasureMultivariateOUStationaryMeasure (M : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) :
    IsProbabilityMeasure (multivariateOUStationaryMeasure M b σ₀) := by
  rw [multivariateOUStationaryMeasure_def]
  infer_instance

/-- First moment of `multivariateOUStationaryMeasure`. -/
theorem integral_id_multivariateOUStationaryMeasure (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) :
    ∫ y, y ∂(multivariateOUStationaryMeasure M b σ₀) = multivariateOUStationaryMean M b := by
  rw [multivariateOUStationaryMeasure_def, integral_id_multivariateGaussian]

/-- Covariance matrix of `multivariateOUStationaryMeasure`. -/
theorem covMatrix_multivariateOUStationaryMeasure (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) :
    TauCeti.covMatrix (multivariateOUStationaryMeasure M b σ₀) =
      multivariateOUStationaryCov M σ₀ := by
  rw [multivariateOUStationaryMeasure_def]
  exact TauCeti.Probability.covMatrix_multivariateGaussian _
    (posSemidef_multivariateOUStationaryCov M σ₀)

end BridgeAndStationaryDefs

section HurwitzConvergence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integrable_and_integral_finset_sum {α Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} (s : Finset α) {f : α → Ω → E}
    (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun ω ↦ ∑ k ∈ s, f k ω) μ ∧
      (∫ ω, ∑ k ∈ s, f k ω ∂μ) = ∑ k ∈ s, ∫ ω, f k ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hk := hf k (Finset.mem_insert_self k s)
    simp_rw [Finset.sum_insert hks]
    exact ⟨hk.add hs_int, by rw [integral_add hk hs_int, hs_eq]⟩

private lemma integral_norm_sq_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ y, ‖y‖ ^ 2 ∂(multivariateGaussian μ S) = ‖μ‖ ^ 2 + S.trace := by
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hG : HasGaussianLaw (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (multivariateGaussian μ S) := IsGaussian.hasGaussianLaw_id
  have hmem (i : ι) : MemLp (fun y : EuclideanSpace ℝ ι ↦ y i) 2 (multivariateGaussian μ S) :=
    (hG.map_fun (EuclideanSpace.proj (𝕜 := ℝ) i)).memLp_two
  rw [(integrable_and_integral_finset_sum Finset.univ fun i _ ↦ (hmem i).integrable_sq).2]
  have hcoord (i : ι) : (∫ y : EuclideanSpace ℝ ι, y i ^ 2 ∂multivariateGaussian μ S) =
      μ i ^ 2 + S i i := by
    have hvar := variance_eq_sub (hmem i)
    rw [variance_eval_multivariateGaussian hS i] at hvar
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hG.integrable
    dsimp only [id] at hcomm
    rw [integral_id_multivariateGaussian] at hcomm
    rw [show (∫ y : EuclideanSpace ℝ ι, y i ∂multivariateGaussian μ S) = μ i from hcomm] at hvar
    change (∫ y : EuclideanSpace ℝ ι, y i ^ 2 ∂multivariateGaussian μ S) = μ i ^ 2 + S i i
    linarith [show (∫ y : EuclideanSpace ℝ ι, ((fun z : EuclideanSpace ℝ ι ↦ z i) ^ 2) y
      ∂multivariateGaussian μ S) = ∫ y, y i ^ 2 ∂multivariateGaussian μ S from rfl]
  simp_rw [hcoord, Finset.sum_add_distrib]
  rfl

/-- Exact exponential-contraction identity for the mean deviation:
$m(t, x_0) - \mu_\infty = \exp(-t M)(x_0 - \mu_\infty)$ for all $t \in \mathbb{R}$. -/
theorem multivariateOUMean_sub_multivariateOUStationaryMean {M : Matrix ι ι ℝ}
    (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) (t : ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    multivariateOUMean M b t x₀ - multivariateOUStationaryMean M b =
      NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M)
        (x₀ - multivariateOUStationaryMean M b) := by
  let A := toEuclideanCLM (𝕜 := ℝ) M
  let μ := multivariateOUStationaryMean M b
  have hb : A μ = b := by
    rw [toEuclideanCLM_apply]
    exact toEuclideanLin_multivariateOUStationaryMean hM b
  have hint :
      ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • A) b = μ - NormedSpace.exp (-t • A) μ := by
    let instRat : NormedAlgebra ℚ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
      .restrictScalars ℚ ℝ _
    have hc : Continuous fun s : ℝ ↦ NormedSpace.exp (-s • A) b :=
      (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)).clm_apply
        continuous_const
    have hd (s : ℝ) :
        HasDerivAt (fun u : ℝ ↦ -NormedSpace.exp (-u • A) μ) (NormedSpace.exp (-s • A) b) s := by
      have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-A)))
          (NormedSpace.exp (s • (-A)) * (-A)) s :=
        hasDerivAt_exp_smul_const (-A) s
      have hvec : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-u • A) μ)
          ((NormedSpace.exp (-s • A) * (-A)) μ) s := by
        simpa only [smul_neg, ← neg_smul, map_zero, add_zero] using
          hexp.clm_apply (hasDerivAt_const s μ)
      refine hvec.neg.congr_deriv ?_
      change -(NormedSpace.exp (-s • A) (-A μ)) = NormedSpace.exp (-s • A) b
      rw [map_neg, neg_neg, hb]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (hc.intervalIntegrable 0 t)
    rw [neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, sub_neg_eq_add,
      add_comm, ← sub_eq_add_neg] at hftc
    exact hftc
  rw [multivariateOUMean_apply, map_sub]
  change (NormedSpace.exp (-t • A) x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • A) b) - μ =
    NormedSpace.exp (-t • A) x₀ - NormedSpace.exp (-t • A) μ
  rw [hint]
  abel

/-- Stationarity of $\mu_\infty$ under the deterministic affine flow:
$m(t, \mu_\infty) = \mu_\infty$ for all $t \in \mathbb{R}$. -/
theorem multivariateOUMean_multivariateOUStationaryMean {M : Matrix ι ι ℝ}
    (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) (t : ℝ) :
    multivariateOUMean M b t (multivariateOUStationaryMean M b) =
      multivariateOUStationaryMean M b := by
  have h := multivariateOUMean_sub_multivariateOUStationaryMean hM b t
    (multivariateOUStationaryMean M b)
  rw [sub_self, map_zero, sub_eq_zero] at h
  exact h

/-- Uniform exponential decay of the deterministic mean $m(t, x_0) \to \mu_\infty$ when $-M$ is
Hurwitz stable. -/
theorem exists_norm_multivariateOUMean_sub_le {M : Matrix ι ι ℝ} (hM : (-M).IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ (b : EuclideanSpace ℝ ι) (t : ℝ) (x₀ : EuclideanSpace ℝ ι), 0 ≤ t →
        ‖multivariateOUMean M b t x₀ - multivariateOUStationaryMean M b‖ ≤
          K * Real.exp (-α * t) * ‖x₀ - multivariateOUStationaryMean M b‖ := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨K, α, hK, hα, hdecay⟩ := hM.exists_l2_opNorm_exp_smul_le
  refine ⟨K, α, hK, hα, fun b t x₀ ht ↦ ?_⟩
  rw [multivariateOUMean_sub_multivariateOUStationaryMean hM b t x₀,
    ← toEuclideanCLM_exp_neg_smul M t]
  calc
    ‖toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • (-M)))
        (x₀ - multivariateOUStationaryMean M b)‖
      ≤ ‖toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • (-M)))‖ *
          ‖x₀ - multivariateOUStationaryMean M b‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖NormedSpace.exp (t • (-M))‖ * ‖x₀ - multivariateOUStationaryMean M b‖ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
    _ ≤ (K * Real.exp (-α * t)) * ‖x₀ - multivariateOUStationaryMean M b‖ :=
        mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg _)

/-- Convergence of the deterministic mean $m(t, x_0) \to \mu_\infty$ as $t \to +\infty$ when
$-M$ is Hurwitz stable. -/
theorem tendsto_multivariateOUMean {M : Matrix ι ι ℝ} (hM : (-M).IsHurwitzStable)
    (b x₀ : EuclideanSpace ℝ ι) :
    Tendsto (fun t : ℝ ↦ multivariateOUMean M b t x₀) atTop
      (𝓝 (multivariateOUStationaryMean M b)) := by
  obtain ⟨K, α, _, hα, hbound⟩ := exists_norm_multivariateOUMean_sub_le hM
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm'
    (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x₀ - multivariateOUStationaryMean M b‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbound b t x₀ ht
  · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα)
    simpa [mul_zero, zero_mul] using ((Real.tendsto_exp_atBot.comp harg).const_mul K).mul_const
      ‖x₀ - multivariateOUStationaryMean M b‖

/-- Convergence of the finite-horizon covariance $\Sigma_t \to \Sigma_\infty$ as $t \to +\infty$
when $-M$ is Hurwitz stable. -/
theorem tendsto_multivariateOUCov {M : Matrix ι ι ℝ} (hM : (-M).IsHurwitzStable) (σ₀ : ℝ) :
    Tendsto (multivariateOUCov M σ₀) atTop (𝓝 (multivariateOUStationaryCov M σ₀)) := by
  have hlim := hM.tendsto_continuousControllabilityGramian (σ₀ • (1 : Matrix ι ι ℝ))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (multivariateOUCov_eq_continuousControllabilityGramian M σ₀ ht).symm

/-- Tail covariance semigroup identity: for all $t \ge 0$,
$\Sigma_\infty = \Sigma_t + E_t \Sigma_\infty E_t^{\mathsf{T}}$ when $-M$ is Hurwitz stable. -/
theorem multivariateOUStationaryCov_eq_add_propagator {M : Matrix ι ι ℝ}
    (hM : (-M).IsHurwitzStable) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    multivariateOUStationaryCov M σ₀ =
      multivariateOUCov M σ₀ t +
        multivariateOUPropagator M t * multivariateOUStationaryCov M σ₀ *
          (multivariateOUPropagator M t)ᵀ := by
  have hL : Tendsto (fun s : ℝ ↦ multivariateOUCov M σ₀ (s + t)) atTop
      (𝓝 (multivariateOUStationaryCov M σ₀)) :=
    (tendsto_multivariateOUCov hM σ₀).comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  have hR_base : Tendsto (fun s : ℝ ↦ multivariateOUCov M σ₀ t +
      multivariateOUPropagator M t * multivariateOUCov M σ₀ s *
        (multivariateOUPropagator M t)ᵀ) atTop
      (𝓝 (multivariateOUCov M σ₀ t +
        multivariateOUPropagator M t * multivariateOUStationaryCov M σ₀ *
          (multivariateOUPropagator M t)ᵀ)) := by
    refine tendsto_const_nhds.add ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds)
    exact tendsto_multivariateOUCov hM σ₀
  have hR : Tendsto (fun s : ℝ ↦ multivariateOUCov M σ₀ (s + t)) atTop
      (𝓝 (multivariateOUCov M σ₀ t +
        multivariateOUPropagator M t * multivariateOUStationaryCov M σ₀ *
          (multivariateOUPropagator M t)ᵀ)) := by
    refine hR_base.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact (multivariateOUCov_add M σ₀ hs ht).symm
  exact tendsto_nhds_unique hL hR

open scoped Matrix.Norms.L2Operator in
/-- Exponential decay of the covariance matrix error $\lVert \Sigma_t - \Sigma_\infty \rVert$ in
the $\ell^2$-operator norm when $-M$ is Hurwitz stable. -/
theorem exists_l2_opNorm_multivariateOUCov_sub_le {M : Matrix ι ι ℝ}
    (hM : (-M).IsHurwitzStable) (σ₀ : ℝ) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖multivariateOUCov M σ₀ t - multivariateOUStationaryCov M σ₀‖ ≤
          C * Real.exp (-2 * α * t) := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hM.exists_l2_opNorm_exp_smul_le
  let C : ℝ := K ^ 2 * (‖multivariateOUStationaryCov M σ₀‖ + 1)
  have hC : 0 < C := mul_pos (sq_pos_of_pos hK) (by positivity)
  refine ⟨C, α, hC, hα, fun t ht ↦ ?_⟩
  have htail : multivariateOUCov M σ₀ t - multivariateOUStationaryCov M σ₀ =
      -(multivariateOUPropagator M t * multivariateOUStationaryCov M σ₀ *
        (multivariateOUPropagator M t)ᵀ) := by
    have heq := multivariateOUStationaryCov_eq_add_propagator hM σ₀ ht
    conv_lhs => rw [heq]
    abel
  have hE : ‖multivariateOUPropagator M t‖ ≤ K * Real.exp (-α * t) := by
    rw [multivariateOUPropagator_eq_exp]
    exact hdecay t ht
  have hET : ‖(multivariateOUPropagator M t)ᵀ‖ ≤ K * Real.exp (-α * t) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose (multivariateOUPropagator M t)).le.trans hE
  have hexp : Real.exp (-α * t) * Real.exp (-α * t) = Real.exp (-2 * α * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [htail, norm_neg]
  calc
    ‖multivariateOUPropagator M t * multivariateOUStationaryCov M σ₀ *
        (multivariateOUPropagator M t)ᵀ‖
      ≤ ‖multivariateOUPropagator M t * multivariateOUStationaryCov M σ₀‖ *
          ‖(multivariateOUPropagator M t)ᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖multivariateOUPropagator M t‖ * ‖multivariateOUStationaryCov M σ₀‖) *
          ‖(multivariateOUPropagator M t)ᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ((K * Real.exp (-α * t)) * ‖multivariateOUStationaryCov M σ₀‖) *
          (K * Real.exp (-α * t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hE (norm_nonneg _)) hET (norm_nonneg _)
          (by positivity)
    _ = K ^ 2 * ‖multivariateOUStationaryCov M σ₀‖ * Real.exp (-2 * α * t) := by
        rw [← hexp]; ring
    _ ≤ C * Real.exp (-2 * α * t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sq_nonneg K))
          (Real.exp_pos _).le

/-- **Continuous algebraic Lyapunov equation**: when $-M$ is Hurwitz stable,
$M \Sigma_\infty + \Sigma_\infty M^{\mathsf{T}} = \sigma_0^2 I$. -/
theorem mul_multivariateOUStationaryCov_add_mul_transpose {M : Matrix ι ι ℝ}
    (hM : (-M).IsHurwitzStable) (σ₀ : ℝ) :
    M * multivariateOUStationaryCov M σ₀ + multivariateOUStationaryCov M σ₀ * Mᵀ =
      σ₀ ^ 2 • (1 : Matrix ι ι ℝ) := by
  have h := hM.mul_infiniteControllabilityGramian_add_mul_transpose (σ₀ • (1 : Matrix ι ι ℝ))
  rw [smul_one_mul_transpose_smul_one, ← multivariateOUStationaryCov_def, Matrix.neg_mul,
    Matrix.transpose_neg, Matrix.mul_neg, ← neg_add] at h
  exact neg_inj.mp h

/-- **Uniqueness of solutions to the continuous OU Lyapunov equation**: if $-M$ is Hurwitz stable
and $M X + X M^{\mathsf{T}} = \sigma_0^2 I$, then $X = \Sigma_\infty$. -/
theorem eq_multivariateOUStationaryCov_of_mul_add_mul_transpose_eq {M X : Matrix ι ι ℝ}
    (hM : (-M).IsHurwitzStable) {σ₀ : ℝ}
    (hX : M * X + X * Mᵀ = σ₀ ^ 2 • (1 : Matrix ι ι ℝ)) :
    X = multivariateOUStationaryCov M σ₀ := by
  refine hM.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_
  rw [smul_one_mul_transpose_smul_one, Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg,
    ← neg_add, hX]

/-- Existence and uniqueness of the solution to $M X + X M^{\mathsf{T}} = \sigma_0^2 I$ when
$-M$ is Hurwitz stable. -/
theorem existsUnique_mul_add_mul_transpose_eq {M : Matrix ι ι ℝ} (hM : (-M).IsHurwitzStable)
    (σ₀ : ℝ) :
    ∃! X : Matrix ι ι ℝ, M * X + X * Mᵀ = σ₀ ^ 2 • (1 : Matrix ι ι ℝ) :=
  ⟨multivariateOUStationaryCov M σ₀,
    mul_multivariateOUStationaryCov_add_mul_transpose hM σ₀,
    fun _ hX ↦ eq_multivariateOUStationaryCov_of_mul_add_mul_transpose_eq hM hX⟩

/-- Exact stationary second moment:
$\int \lVert y \rVert^2\,\mathrm{d}\pi(y) =
\lVert \mu_\infty \rVert^2 + \mathrm{tr}(\Sigma_\infty)$. -/
theorem integral_norm_sq_multivariateOUStationaryMeasure (M : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) :
    ∫ y, ‖y‖ ^ 2 ∂(multivariateOUStationaryMeasure M b σ₀) =
      ‖multivariateOUStationaryMean M b‖ ^ 2 + (multivariateOUStationaryCov M σ₀).trace := by
  rw [multivariateOUStationaryMeasure_def]
  exact integral_norm_sq_multivariateGaussian (multivariateOUStationaryMean M b)
    (posSemidef_multivariateOUStationaryCov M σ₀)

/-- Exponential convergence of second moments $\int \lVert y \rVert^2\,P_t(x_0, \mathrm{d}y)$ to
$\int \lVert y \rVert^2\,\mathrm{d}\pi(y)$ when $-M$ is Hurwitz stable. -/
theorem exists_abs_integral_norm_sq_multivariateOUKernel_sub_le {M : Matrix ι ι ℝ}
    (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t →
        |∫ y, ‖y‖ ^ 2 ∂(multivariateOUKernel M b σ₀ t x₀) -
            ∫ y, ‖y‖ ^ 2 ∂(multivariateOUStationaryMeasure M b σ₀)| ≤
          C * Real.exp (-α * t) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨K, α₁, hK, hα₁, hmean⟩ := exists_norm_multivariateOUMean_sub_le hM
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨C₂, α₂, hC₂, hα₂, hcov⟩ := exists_l2_opNorm_multivariateOUCov_sub_le hM σ₀
  let α : ℝ := min α₁ (2 * α₂)
  have hα : 0 < α := lt_min hα₁ (by positivity)
  let μ := multivariateOUStationaryMean M b
  let d₀ : ℝ := ‖x₀ - μ‖
  let Cmean : ℝ := K * d₀ * (K * d₀ + 2 * ‖μ‖)
  let Ctr : ℝ := (Fintype.card ι : ℝ) * C₂
  let C : ℝ := Cmean + Ctr + 1
  have hC : 0 < C := by
    have h1 : 0 ≤ Cmean := by dsimp [Cmean, d₀]; positivity
    have h2 : 0 ≤ Ctr := by dsimp [Ctr]; positivity
    linarith
  refine ⟨C, α, hC, hα, fun t ht ↦ ?_⟩
  rw [integral_norm_sq_multivariateOUKernel M b σ₀ ht x₀,
    integral_norm_sq_multivariateOUStationaryMeasure M b σ₀]
  have hm_bd : ‖multivariateOUMean M b t x₀ - μ‖ ≤ K * Real.exp (-α₁ * t) * d₀ :=
    hmean b t x₀ ht
  have hexp₁_le_one : Real.exp (-α₁ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp₁_le : Real.exp (-α₁ * t) ≤ Real.exp (-α * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left α₁ (2 * α₂)])
  have hexp₂_le : Real.exp (-2 * α₂ * t) ≤ Real.exp (-α * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right α₁ (2 * α₂)])
  have hnorm_diff :
      |‖multivariateOUMean M b t x₀‖ - ‖μ‖| ≤ K * Real.exp (-α₁ * t) * d₀ :=
    (abs_norm_sub_norm_le _ _).trans hm_bd
  have hnorm_sum : ‖multivariateOUMean M b t x₀‖ + ‖μ‖ ≤ K * d₀ + 2 * ‖μ‖ := by
    have htri : ‖multivariateOUMean M b t x₀‖ ≤ ‖multivariateOUMean M b t x₀ - μ‖ + ‖μ‖ := by
      simpa using norm_add_le (multivariateOUMean M b t x₀ - μ) μ
    have hm1 : ‖multivariateOUMean M b t x₀ - μ‖ ≤ K * d₀ :=
      hm_bd.trans (by
        calc K * Real.exp (-α₁ * t) * d₀ ≤ K * 1 * d₀ := by gcongr
          _ = K * d₀ := by ring)
    linarith
  have hsq_mean :
      |‖multivariateOUMean M b t x₀‖ ^ 2 - ‖μ‖ ^ 2| ≤ Cmean * Real.exp (-α * t) := by
    rw [show ‖multivariateOUMean M b t x₀‖ ^ 2 - ‖μ‖ ^ 2 =
        (‖multivariateOUMean M b t x₀‖ - ‖μ‖) * (‖multivariateOUMean M b t x₀‖ + ‖μ‖) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖multivariateOUMean M b t x₀‖ + ‖μ‖)]
    calc
      |‖multivariateOUMean M b t x₀‖ - ‖μ‖| * (‖multivariateOUMean M b t x₀‖ + ‖μ‖)
        ≤ (K * Real.exp (-α₁ * t) * d₀) * (K * d₀ + 2 * ‖μ‖) :=
          mul_le_mul hnorm_diff hnorm_sum (by positivity) (by positivity)
      _ = Cmean * Real.exp (-α₁ * t) := by dsimp [Cmean]; ring
      _ ≤ Cmean * Real.exp (-α * t) :=
          mul_le_mul_of_nonneg_left hexp₁_le (by dsimp [Cmean, d₀]; positivity)
  have htr_cov :
      |(multivariateOUCov M σ₀ t).trace - (multivariateOUStationaryCov M σ₀).trace| ≤
        Ctr * Real.exp (-α * t) := by
    rw [← Matrix.trace_sub]
    open scoped Matrix.Norms.L2Operator in
    have hnt := Matrix.norm_trace_le_card_mul_l2_opNorm
      (multivariateOUCov M σ₀ t - multivariateOUStationaryCov M σ₀)
    rw [Real.norm_eq_abs] at hnt
    calc
      |(multivariateOUCov M σ₀ t - multivariateOUStationaryCov M σ₀).trace|
        ≤ (Fintype.card ι : ℝ) *
            ‖multivariateOUCov M σ₀ t - multivariateOUStationaryCov M σ₀‖ := hnt
      _ ≤ (Fintype.card ι : ℝ) * (C₂ * Real.exp (-2 * α₂ * t)) :=
          mul_le_mul_of_nonneg_left (hcov t ht) (Nat.cast_nonneg _)
      _ = Ctr * Real.exp (-2 * α₂ * t) := by dsimp [Ctr]; ring
      _ ≤ Ctr * Real.exp (-α * t) :=
          mul_le_mul_of_nonneg_left hexp₂_le (by dsimp [Ctr]; positivity)
  have hdiff_eq :
      ‖multivariateOUMean M b t x₀‖ ^ 2 + (multivariateOUCov M σ₀ t).trace -
          (‖μ‖ ^ 2 + (multivariateOUStationaryCov M σ₀).trace) =
        (‖multivariateOUMean M b t x₀‖ ^ 2 - ‖μ‖ ^ 2) +
          ((multivariateOUCov M σ₀ t).trace - (multivariateOUStationaryCov M σ₀).trace) := by
    ring
  rw [hdiff_eq]
  calc
    |(‖multivariateOUMean M b t x₀‖ ^ 2 - ‖μ‖ ^ 2) +
        ((multivariateOUCov M σ₀ t).trace - (multivariateOUStationaryCov M σ₀).trace)|
      ≤ |‖multivariateOUMean M b t x₀‖ ^ 2 - ‖μ‖ ^ 2| +
          |(multivariateOUCov M σ₀ t).trace - (multivariateOUStationaryCov M σ₀).trace| :=
        abs_add_le _ _
    _ ≤ Cmean * Real.exp (-α * t) + Ctr * Real.exp (-α * t) := add_le_add hsq_mean htr_cov
    _ ≤ C * Real.exp (-α * t) := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.exp_pos _).le

/-- Convergence of second moments $\int \lVert y \rVert^2\,P_t(x_0, \mathrm{d}y)$ to
$\int \lVert y \rVert^2\,\mathrm{d}\pi(y)$ as $t \to +\infty$ when $-M$ is Hurwitz stable. -/
theorem tendsto_integral_norm_sq_multivariateOUKernel {M : Matrix ι ι ℝ}
    (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    Tendsto (fun t : ℝ ↦ ∫ y, ‖y‖ ^ 2 ∂(multivariateOUKernel M b σ₀ t x₀)) atTop
      (𝓝 (∫ y, ‖y‖ ^ 2 ∂(multivariateOUStationaryMeasure M b σ₀))) := by
  obtain ⟨C, α, _, hα, hbound⟩ :=
    exists_abs_integral_norm_sq_multivariateOUKernel_sub_le hM b σ₀ x₀
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ C * Real.exp (-α * t)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [Real.norm_eq_abs] using hbound t ht
  · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul C

end HurwitzConvergence

section InvarianceAndTV
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma charFun_bind_multivariateOUKernel (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (ξ : EuclideanSpace ℝ ι) :
    let A := toEuclideanCLM (𝕜 := ℝ) M
    let E_t := NormedSpace.exp (-t • A)
    let c_t : EuclideanSpace ℝ ι := ∫ u in (0 : ℝ)..t, NormedSpace.exp (-u • A) b
    charFun (ν.bind (multivariateOUKernel M b σ₀ t)) ξ =
      Complex.exp (⟪ξ, c_t⟫_ℝ * Complex.I -
          (ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp : ℝ) / 2) *
        charFun ν (E_t.adjoint ξ) := by
  intro A E_t c_t
  let κ := multivariateOUKernel M b σ₀ t
  have hchar_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ Complex.exp (⟪z, ξ⟫_ℝ * Complex.I))
      (ν.bind κ) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])
  rw [charFun_apply, Measure.integral_bind (κ.measurable.aemeasurable) hchar_int]
  have hinner (y : EuclideanSpace ℝ ι) :
      ∫ z, Complex.exp (⟪z, ξ⟫_ℝ * Complex.I) ∂(κ y) =
        Complex.exp (⟪ξ, c_t⟫_ℝ * Complex.I -
            (ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp : ℝ) / 2) *
          Complex.exp (⟪y, E_t.adjoint ξ⟫_ℝ * Complex.I) := by
    rw [← charFun_apply, multivariateOUKernel_of_nonneg M b σ₀ ht y,
      charFun_multivariateGaussian (posSemidef_multivariateOUCov M σ₀ t) ξ,
      multivariateOUMean_apply, inner_add_right, ← ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm (E_t.adjoint ξ) y, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hinner]
  rw [integral_const_mul, ← charFun_apply]

private lemma norm_charFun_le_of_invariant (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hinv : (multivariateOUKernel M b σ₀ t).Invariant ν) (ξ : EuclideanSpace ℝ ι) :
    ‖charFun ν ξ‖ ≤ Real.exp (-(ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp) / 2) := by
  have hbind : charFun ν ξ = charFun (ν.bind (multivariateOUKernel M b σ₀ t)) ξ := by
    rw [hinv.def]
  rw [hbind, charFun_bind_multivariateOUKernel M b σ₀ ht ν ξ, norm_mul]
  have hnorm_char :
      ‖charFun ν ((NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M)).adjoint ξ)‖ ≤ 1 :=
    norm_charFun_le_one _
  have hnorm_exp :
      ‖Complex.exp (⟪ξ, ∫ u in (0 : ℝ)..t,
          NormedSpace.exp (-u • toEuclideanCLM (𝕜 := ℝ) M) b⟫_ℝ * Complex.I -
          (ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp : ℝ) / 2)‖ =
        Real.exp (-(ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp) / 2) := by
    rw [Complex.norm_exp]
    simp [neg_div]
  calc
    ‖Complex.exp (⟪ξ, ∫ u in (0 : ℝ)..t,
          NormedSpace.exp (-u • toEuclideanCLM (𝕜 := ℝ) M) b⟫_ℝ * Complex.I -
          (ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp : ℝ) / 2)‖ *
        ‖charFun ν ((NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M)).adjoint ξ)‖
      ≤ Real.exp (-(ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp) / 2) * 1 :=
        mul_le_mul hnorm_exp.le hnorm_char (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (-(ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp) / 2) := mul_one _

/-- **Stationary invariance**: when $-M$ is Hurwitz stable, for every $t \ge 0$ the stationary
Gaussian measure $\pi = \mathcal{N}(\mu_\infty, \Sigma_\infty)$ is invariant under the
Ornstein–Uhlenbeck transition kernel $P_t$. -/
theorem invariant_multivariateOUKernel {M : Matrix ι ι ℝ} (hM : (-M).IsHurwitzStable)
    (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (multivariateOUKernel M b σ₀ t).Invariant (multivariateOUStationaryMeasure M b σ₀) := by
  rw [Kernel.Invariant]
  apply Measure.ext_of_charFun
  ext ξ
  let A := toEuclideanCLM (𝕜 := ℝ) M
  let E_t := NormedSpace.exp (-t • A)
  let c_t : EuclideanSpace ℝ ι := ∫ u in (0 : ℝ)..t, NormedSpace.exp (-u • A) b
  let μ := multivariateOUStationaryMean M b
  let S_inf := multivariateOUStationaryCov M σ₀
  rw [charFun_bind_multivariateOUKernel M b σ₀ ht (multivariateOUStationaryMeasure M b σ₀) ξ]
  rw [multivariateOUStationaryMeasure_def,
    charFun_multivariateGaussian (posSemidef_multivariateOUStationaryCov M σ₀) (E_t.adjoint ξ),
    charFun_multivariateGaussian (posSemidef_multivariateOUStationaryCov M σ₀) ξ,
    ← Complex.exp_add]
  congr 1
  have hmean : ⟪E_t.adjoint ξ, μ⟫_ℝ + ⟪ξ, c_t⟫_ℝ = ⟪ξ, μ⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, ← inner_add_right]
    have hm : E_t μ + c_t = μ := by
      simpa [E_t, A, c_t, μ, multivariateOUMean_apply] using
        multivariateOUMean_multivariateOUStationaryMean hM b t
    rw [hm]
  have hquad :
      ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp +
        (E_t.adjoint ξ).ofLp ⬝ᵥ S_inf *ᵥ (E_t.adjoint ξ).ofLp =
      ξ.ofLp ⬝ᵥ S_inf *ᵥ ξ.ofLp := by
    have hadj_vec : (E_t.adjoint ξ).ofLp = (multivariateOUPropagator M t)ᵀ *ᵥ ξ.ofLp := by
      rw [show E_t.adjoint = toEuclideanCLM (𝕜 := ℝ) (multivariateOUPropagator M t)ᵀ by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.adjoint_toEuclideanCLM,
          toEuclideanCLM_multivariateOUPropagator], Matrix.ofLp_toEuclideanCLM]
    have hcov_eq : S_inf = multivariateOUCov M σ₀ t +
        multivariateOUPropagator M t * S_inf * (multivariateOUPropagator M t)ᵀ :=
      multivariateOUStationaryCov_eq_add_propagator hM σ₀ ht
    conv_rhs => rw [hcov_eq, Matrix.add_mulVec, dotProduct_add]
    congr 1
    rw [hadj_vec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec ξ.ofLp (multivariateOUPropagator M t),
      ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
  have hmeanC := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hmean
  have hquadC := congrArg (fun r : ℝ ↦ (r : ℂ) / 2) hquad
  push_cast at hmeanC hquadC ⊢
  linear_combination hmeanC - hquadC

private lemma abs_finset_prod_le_pow {α : Type*} (s : Finset α) {f : α → ℝ} {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hf : ∀ a ∈ s, |f a| ≤ M₀) :
    |∏ a ∈ s, f a| ≤ M₀ ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, abs_mul, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)) (abs_nonneg _) hM₀

private lemma norm_finset_prod_sub_le {α : Type*} (s : Finset α) {f g : α → ℝ}
    {M₀ δ : ℝ} (hM₀ : 1 ≤ M₀) (hδ : 0 ≤ δ)
    (hf : ∀ a ∈ s, |f a| ≤ M₀) (hg : ∀ a ∈ s, |g a| ≤ M₀)
    (hdiff : ∀ a ∈ s, |f a - g a| ≤ δ) :
    |∏ a ∈ s, f a - ∏ a ∈ s, g a| ≤ (s.card : ℝ) * M₀ ^ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_s : ∀ x ∈ s, |f x| ≤ M₀ := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hg_s : ∀ x ∈ s, |g x| ≤ M₀ := fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)
    have hd_s : ∀ x ∈ s, |f x - g x| ≤ δ := fun x hx ↦ hdiff x (Finset.mem_insert_of_mem hx)
    have hih := ih hf_s hg_s hd_s
    have hpf : |∏ x ∈ s, f x| ≤ M₀ ^ s.card :=
      abs_finset_prod_le_pow s (zero_le_one.trans hM₀) hf_s
    have hga : |g a| ≤ M₀ := hg a (Finset.mem_insert_self a s)
    have hda : |f a - g a| ≤ δ := hdiff a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hsplit : f a * ∏ x ∈ s, f x - g a * ∏ x ∈ s, g x =
        (f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x) := by ring
    rw [hsplit]
    have hpow_le : M₀ ^ s.card ≤ M₀ ^ (s.card + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hM₀
    calc
      |(f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x)|
        ≤ |(f a - g a) * ∏ x ∈ s, f x| + |g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x)| :=
          abs_add_le _ _
      _ = |f a - g a| * |∏ x ∈ s, f x| + |g a| * |∏ x ∈ s, f x - ∏ x ∈ s, g x| := by
          rw [abs_mul, abs_mul]
      _ ≤ δ * M₀ ^ s.card + M₀ * ((s.card : ℝ) * M₀ ^ s.card * δ) :=
          add_le_add (mul_le_mul hda hpf (abs_nonneg _) hδ)
            (mul_le_mul hga hih (abs_nonneg _) (by positivity))
      _ ≤ δ * M₀ ^ (s.card + 1) + (s.card : ℝ) * M₀ ^ (s.card + 1) * δ := by
          have h1 : δ * M₀ ^ s.card ≤ δ * M₀ ^ (s.card + 1) :=
            mul_le_mul_of_nonneg_left hpow_le hδ
          have h2 : M₀ * ((s.card : ℝ) * M₀ ^ s.card * δ) =
              (s.card : ℝ) * M₀ ^ (s.card + 1) * δ := by
            rw [pow_succ]; ring
          linarith
      _ = ((s.card + 1 : ℕ) : ℝ) * M₀ ^ (s.card + 1) * δ := by push_cast; ring

private lemma abs_det_sub_det_le {A B : Matrix ι ι ℝ} {M₀ : ℝ}
    (hM₀ : 1 ≤ M₀)
    (hA : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ M₀)
    (hB : open scoped Matrix.Norms.L2Operator in ‖B‖ ≤ M₀) :
    open scoped Matrix.Norms.L2Operator in
    |A.det - B.det| ≤
      (Fintype.card (Equiv.Perm ι) : ℝ) * (Fintype.card ι : ℝ) * M₀ ^ (Fintype.card ι) *
        ‖A - B‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (σ : Equiv.Perm ι) :
      |(Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A (σ i) i -
          (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, B (σ i) i| ≤
        (Fintype.card ι : ℝ) * M₀ ^ (Fintype.card ι) * ‖A - B‖ := by
    rw [← mul_sub, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
    have hprod := norm_finset_prod_sub_le (Finset.univ : Finset ι)
      (f := fun i ↦ A (σ i) i) (g := fun i ↦ B (σ i) i) hM₀ (norm_nonneg (A - B))
      (fun i _ ↦ (by simpa [Real.norm_eq_abs] using
        (Matrix.norm_apply_le_l2_opNorm A (σ i) i).trans hA))
      (fun i _ ↦ (by simpa [Real.norm_eq_abs] using
        (Matrix.norm_apply_le_l2_opNorm B (σ i) i).trans hB))
      (fun i _ ↦ (by simpa [Real.norm_eq_abs, Matrix.sub_apply] using
        Matrix.norm_apply_le_l2_opNorm (A - B) (σ i) i))
    simpa [Finset.card_univ] using hprod
  calc
    ∑ σ : Equiv.Perm ι,
        |(Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A (σ i) i -
          (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, B (σ i) i|
      ≤ ∑ _σ : Equiv.Perm ι, (Fintype.card ι : ℝ) * M₀ ^ (Fintype.card ι) * ‖A - B‖ :=
        Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = (Fintype.card (Equiv.Perm ι) : ℝ) * (Fintype.card ι : ℝ) * M₀ ^ (Fintype.card ι) *
          ‖A - B‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma exists_pos_det_le_multivariateOUCov {M : Matrix ι ι ℝ} (hM : (-M).IsHurwitzStable)
    {σ₀ : ℝ} (hσ : σ₀ ≠ 0) :
    ∃ c_det : ℝ, 0 < c_det ∧ ∀ t : ℝ, 1 ≤ t → c_det ≤ (multivariateOUCov M σ₀ t).det := by
  let S_inf := multivariateOUStationaryCov M σ₀
  have hS_pos : 0 < S_inf.det := (posDef_multivariateOUStationaryCov hM hσ).det_pos
  have hdet_lim : Tendsto (fun t : ℝ ↦ (multivariateOUCov M σ₀ t).det) atTop (𝓝 S_inf.det) :=
    (continuous_id.matrix_det.continuousAt.tendsto).comp (tendsto_multivariateOUCov hM σ₀)
  have hev : ∀ᶠ t in atTop, S_inf.det / 2 < (multivariateOUCov M σ₀ t).det :=
    hdet_lim.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  let T : ℝ := max 1 T₀
  have hT1 : 1 ≤ T := le_max_left 1 T₀
  have hcontOn : ContinuousOn (fun t : ℝ ↦ (multivariateOUCov M σ₀ t).det) (Icc 1 T) := by
    have hcontG : Continuous fun t : ℝ ↦
        (Matrix.continuousControllabilityGramian (-M) (σ₀ • (1 : Matrix ι ι ℝ)) t).det :=
      (Matrix.continuous_continuousControllabilityGramian (-M)
        (σ₀ • (1 : Matrix ι ι ℝ))).matrix_det
    exact hcontG.continuousOn.congr fun t ht ↦
      congrArg Matrix.det (multivariateOUCov_eq_continuousControllabilityGramian M σ₀
        (by linarith [ht.1]))
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, left_mem_Icc.mpr hT1⟩ hcontOn
  let c₁ : ℝ := (multivariateOUCov M σ₀ t₀).det
  have hc₁ : 0 < c₁ := (posDef_multivariateOUCov_of_pos M hσ (by linarith [ht₀_mem.1])).det_pos
  refine ⟨min c₁ (S_inf.det / 2), lt_min hc₁ (by linarith), fun t ht ↦ ?_⟩
  by_cases htT : t ≤ T
  · exact (min_le_left _ _).trans (ht₀_min ⟨ht, htT⟩)
  · have hT0 : T₀ ≤ t := le_trans (le_max_right 1 T₀) (not_le.mp htT).le
    exact (min_le_right _ _).trans (hT₀ t hT0).le

end InvarianceAndTV
end ProbabilityTheory
end
