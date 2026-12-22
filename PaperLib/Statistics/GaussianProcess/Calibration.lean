module

public import PaperLib.Probability.Distributions.GaussianSum
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Process Bayesian Calibration, Discrepancy Laws, and Empirical Bayes Priors

This module develops general Gaussian process (GP) and multivariate normal infrastructure for
Kennedy–O'Hagan Bayesian model calibration, surrogate-discrepancy-noise marginalization,
multi-target simple-kriging GP conditioning, multivariate Gaussian negative log-likelihood Gibbs
posteriors and maximum a posteriori (MAP) estimation, and empirical Bayes Gamma hyperprior moment
matching:

1. **Mean-covariance Gaussian processes (`ProbabilityTheory.IsMeanCovGaussianProcess`)**: joint
   predicate packaging `ProbabilityTheory.IsGaussianProcess` with specified mean function `m` and
   covariance kernel `K`, canonical path-space realization via
   `ProbabilityTheory.gaussianProcessLaw`, automatic covariance-kernel positive semidefiniteness,
   and finite-sample `EuclideanSpace` marginal laws (`IsMeanCovGaussianProcess.hasLaw_toLp`,
   `IsMeanCovGaussianProcess.hasLaw_toLp_fin`).
2. **Kennedy–O'Hagan additive observation-discrepancy-noise laws**: deterministic mean shifts of
   multivariate Gaussian random vectors (`HasLaw.const_add_multivariateGaussian`), marginal law of
   parametric model plus GP discrepancy plus isotropic Gaussian noise (`kohObservation_hasLaw`),
   hierarchical and mutually independent surrogate-discrepancy-noise marginal laws
   (`surrogateDiscrepancyObservation_hasLaw`,
   `iIndepFun.surrogateDiscrepancyObservation_hasLaw`), strict positive definiteness for nonzero
   noise scale (`posDef_add_add_smul_one`), and Loewner / quadratic-form covariance dominance over
   surrogate-only and discrepancy-only models.
3. **Multi-target simple-kriging GP conditioning (`ProbabilityTheory.simpleKrigingPredMean`,
   `ProbabilityTheory.simpleKrigingPredCov`)**: block predictive mean and Schur-complement
   predictive covariance over arbitrary observation and target index types, exact bridges to scalar
   `ProbabilityTheory.simpleKrigingMean` and `ProbabilityTheory.simpleKrigingVar`, Schur-complement
   positive semidefiniteness (`posSemidef_simpleKrigingPredCov`), and Loewner variance reduction
   (`simpleKrigingPredCov_le`).
4. **Multivariate Gaussian negative log-likelihood and Gibbs Bayes posteriors
   (`ProbabilityTheory.mvnNegLogLik`)**: exact exponential and logarithmic identities with
   `TauCeti.Probability.multivariateGaussianPDFReal` on positive-definite covariances, isotropic
   diagonal reduction at `σ ^ 2 • 1` (`mvnNegLogLik_smul_one`), properness of weighted and
   unweighted Gibbs posteriors (`isProbabilityMeasure_weightedGibbsPosterior_mvnNegLogLik`,
   `isProbabilityMeasure_gibbsPosterior_mvnNegLogLik`), and MAP optimality equivalences
   (`isMaxOn_gibbsDensity_iff_isMinOn_potential`,
   `isMaxOn_weightedGibbsDensity_iff_isMinOn_sub_log`).
5. **Gamma empirical Bayes hyperprior moment matching (`ProbabilityTheory.gammaMeanMatchRate`,
   `ProbabilityTheory.gammaMeanStdShape`, `ProbabilityTheory.gammaMeanStdRate`)**: closed-form rate
   and shape-rate parameterizations matching prescribed prior mean and standard deviation, verified
   via `TauCeti.Probability.integral_id_gammaMeasure` and
   `TauCeti.Probability.variance_id_gammaMeasure`, together with concrete `Fin 2` and empirical
   Bayes non-vacuity and sharpness witnesses.

## Main declarations

* `ProbabilityTheory.IsMeanCovGaussianProcess`, `ProbabilityTheory.isMeanCovGaussianProcess_iff`,
  `ProbabilityTheory.isMeanCovGaussianProcess_gaussianProcessLaw`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.hasLaw_toLp`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.hasLaw_toLp_fin`.
* `ProbabilityTheory.map_const_add_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.const_add_multivariateGaussian`,
  `ProbabilityTheory.kohObservation_hasLaw`,
  `ProbabilityTheory.surrogateDiscrepancyObservation_hasLaw`,
  `ProbabilityTheory.iIndepFun.surrogateDiscrepancyObservation_hasLaw`,
  `ProbabilityTheory.posDef_add_add_smul_one`, `ProbabilityTheory.le_add_add_smul_one_left`,
  `ProbabilityTheory.le_add_add_smul_one_right`,
  `ProbabilityTheory.dotProduct_mulVec_le_add_add_smul_one_left`,
  `ProbabilityTheory.dotProduct_mulVec_le_add_add_smul_one_right`.
* `ProbabilityTheory.simpleKrigingPredMean`, `ProbabilityTheory.simpleKrigingPredCov`,
  `ProbabilityTheory.simpleKrigingPredMean_const_apply`,
  `ProbabilityTheory.simpleKrigingPredMean_replicateRow_apply`,
  `ProbabilityTheory.simpleKrigingPredCov_replicateRow_apply`,
  `ProbabilityTheory.posSemidef_simpleKrigingPredCov_iff`,
  `ProbabilityTheory.posSemidef_simpleKrigingPredCov`, `ProbabilityTheory.simpleKrigingPredCov_le`.
* `ProbabilityTheory.mvnNegLogLik`,
  `ProbabilityTheory.multivariateGaussianPDFReal_eq_exp_neg_mvnNegLogLik`,
  `ProbabilityTheory.log_multivariateGaussianPDFReal_eq_neg_mvnNegLogLik`,
  `ProbabilityTheory.mvnNegLogLik_smul_one`,
  `ProbabilityTheory.isProbabilityMeasure_weightedGibbsPosterior_mvnNegLogLik`,
  `ProbabilityTheory.isProbabilityMeasure_gibbsPosterior_mvnNegLogLik`,
  `ProbabilityTheory.isMaxOn_gibbsDensity_iff_isMinOn_potential`,
  `ProbabilityTheory.isMaxOn_weightedGibbsDensity_iff_isMinOn_sub_log`.
* `ProbabilityTheory.gammaMeanMatchRate`, `ProbabilityTheory.gammaMeanStdShape`,
  `ProbabilityTheory.gammaMeanStdRate`, `ProbabilityTheory.integral_id_gammaMeasure_meanMatch`,
  `ProbabilityTheory.variance_id_gammaMeasure_meanMatch`,
  `ProbabilityTheory.integral_id_gammaMeasure_meanStd`,
  `ProbabilityTheory.variance_id_gammaMeasure_meanStd`.
* `ProbabilityTheory.exists_kohObservation_fin_two_witness`,
  `ProbabilityTheory.exists_not_posDef_add_add_zero_smul_one_fin_two`,
  `ProbabilityTheory.exists_posSemidef_simpleKrigingPredCov_fin_two_witness`,
  `ProbabilityTheory.exists_gammaMeasure_momentMatch_witness`.

## References

* Christina Schenk, Jacobo Ayensa Jiménez, Ignacio Romero, *Bayesian Calibration and Model
  Assessment of Cell Migration Dynamics with Surrogate Model Integration*, arXiv:2509.18998
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators InnerProductSpace Matrix MatrixOrder NNReal

namespace ProbabilityTheory

/-! ### 1. Mean-covariance Gaussian process predicate and finite-sample laws -/

section MeanCovGaussianProcess

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω}

/-- A real-valued stochastic process `X : T → Ω → ℝ` on `(Ω, P)` is a **Gaussian process with mean
function `m` and covariance kernel `K`** if `X` is a Gaussian process under `P` with coordinatewise
expectations `m t` and pairwise covariances `K s t`. -/
def IsMeanCovGaussianProcess (X : T → Ω → ℝ) (m : T → ℝ) (K : T → T → ℝ) (P : Measure Ω) : Prop :=
  IsGaussianProcess X P ∧ (∀ t, ∫ ω, X t ω ∂P = m t) ∧ (∀ s t, cov[X s, X t; P] = K s t)

/-- Unfolding equation for `ProbabilityTheory.IsMeanCovGaussianProcess`. -/
theorem isMeanCovGaussianProcess_def (X : T → Ω → ℝ) (m : T → ℝ) (K : T → T → ℝ) (P : Measure Ω) :
    IsMeanCovGaussianProcess X m K P =
      (IsGaussianProcess X P ∧ (∀ t, ∫ ω, X t ω ∂P = m t) ∧ (∀ s t, cov[X s, X t; P] = K s t)) :=
  rfl

/-- Equivalence characterization of `ProbabilityTheory.IsMeanCovGaussianProcess`. -/
@[simp, grind =]
theorem isMeanCovGaussianProcess_iff {X : T → Ω → ℝ} {m : T → ℝ} {K : T → T → ℝ} {P : Measure Ω} :
    IsMeanCovGaussianProcess X m K P ↔
      IsGaussianProcess X P ∧ (∀ t, ∫ ω, X t ω ∂P = m t) ∧ (∀ s t, cov[X s, X t; P] = K s t) :=
  Iff.rfl

namespace IsMeanCovGaussianProcess

variable {X : T → Ω → ℝ} {m : T → ℝ} {K : T → T → ℝ} {P : Measure Ω}

/-- Extract the underlying `IsGaussianProcess` witness. -/
theorem isGaussianProcess (h : IsMeanCovGaussianProcess X m K P) : IsGaussianProcess X P := h.1

/-- Coordinate expectation of a mean-covariance Gaussian process equals `m t`. -/
theorem integral_eq (h : IsMeanCovGaussianProcess X m K P) (t : T) : ∫ ω, X t ω ∂P = m t := h.2.1 t

/-- Pairwise coordinate covariance of a mean-covariance Gaussian process equals `K s t`. -/
theorem covariance_eq (h : IsMeanCovGaussianProcess X m K P) (s t : T) :
    cov[X s, X t; P] = K s t := h.2.2 s t

/-- Coordinate variance of a mean-covariance Gaussian process equals the diagonal entry `K t t`. -/
theorem variance_eq (h : IsMeanCovGaussianProcess X m K P) (t : T) :
    Var[X t; P] = K t t := by
  have _ : IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure
  rw [← covariance_self (h.isGaussianProcess.aemeasurable t), h.covariance_eq]

/-- Any kernel realized as the covariance of a mean-covariance Gaussian process satisfies
`IsCovarianceKernel`. -/
theorem isCovarianceKernel (h : IsMeanCovGaussianProcess X m K P) : IsCovarianceKernel K := by
  have _ : IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure
  have hcov_eq : K = fun s t ↦ cov[X s, X t; P] :=
    funext fun s ↦ funext fun t ↦ (h.covariance_eq s t).symm
  exact hcov_eq ▸
    isCovarianceKernel_covariance P fun t ↦ (h.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- One-dimensional marginal law `gaussianReal (m t) (K t t).toNNReal` at index `t`. -/
theorem hasLaw_eval (h : IsMeanCovGaussianProcess X m K P) (t : T) :
    HasLaw (X t) (gaussianReal (m t) (K t t).toNNReal) P := by
  have _ : IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure
  refine ⟨h.isGaussianProcess.aemeasurable t, ?_⟩
  rw [(h.isGaussianProcess.hasGaussianLaw_eval t).map_eq_gaussianReal, h.integral_eq, h.variance_eq]

/-- Evaluating a mean-covariance Gaussian process along an arbitrary finite tuple `xs : ι → T`
(allowing repeated sample sites) produces a `EuclideanSpace ℝ ι` random vector with law
`multivariateGaussian (toLp 2 (m ∘ xs)) (Matrix.of fun i j ↦ K (xs i) (xs j))`. -/
theorem hasLaw_toLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : IsMeanCovGaussianProcess X m K P) (xs : ι → T) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ X (xs i) ω)
      (multivariateGaussian (WithLp.toLp 2 fun i ↦ m (xs i))
        (Matrix.of fun i j ↦ K (xs i) (xs j))) P := by
  classical
  have _ : IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure
  have hK : IsCovarianceKernel K := h.isCovarianceKernel
  have hKxs : (Matrix.of fun i j : ι ↦ K (xs i) (xs j)).PosSemidef :=
    (hK.comp xs Finset.univ).submatrix fun i : ι ↦ ⟨i, Finset.mem_univ i⟩
  let I : Finset T := Finset.univ.image xs
  let projI : (I → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i : ι ↦
      ContinuousLinearMap.proj (R := ℝ) ⟨xs i, Finset.mem_image_of_mem xs (Finset.mem_univ i)⟩
  let eLp : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm
  let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ ι := eLp.toContinuousLinearMap.comp projI
  have hZ_eq : (fun ω ↦ WithLp.toLp 2 fun i ↦ X (xs i) ω) =
      L ∘ fun ω ↦ I.restrict (X · ω) := by
    ext ω i
    rfl
  have hZ_gauss : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ X (xs i) ω) P := by
    rw [hZ_eq]
    exact (h.isGaussianProcess.hasGaussianLaw I).map L
  refine ⟨hZ_gauss.aemeasurable, ?_⟩
  have _ : IsGaussian (P.map fun ω ↦ WithLp.toLp 2 fun i ↦ X (xs i) ω) := hZ_gauss.isGaussian_map
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [integral_map hZ_gauss.aemeasurable (f := fun u : EuclideanSpace ℝ ι ↦ u) (by fun_prop),
      integral_id_multivariateGaussian]
    ext i
    have hproj := (EuclideanSpace.proj i).integral_comp_comm hZ_gauss.integrable
    simpa [EuclideanSpace.proj, h.integral_eq (xs i)] using hproj.symm
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hKxs,
      covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
        (Measurable.aestronglyMeasurable (by fun_prop)) hZ_gauss.aemeasurable]
    have hcoord (k : ι) :
        (fun u : EuclideanSpace ℝ ι ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis k, u⟫_ℝ) ∘
          (fun ω ↦ WithLp.toLp 2 fun r ↦ X (xs r) ω) = X (xs k) := by
      ext ω
      simp [PiLp.inner_apply]
    rw [hcoord i, hcoord j, h.covariance_eq (xs i) (xs j)]
    simp

/-- Specialization of `IsMeanCovGaussianProcess.hasLaw_toLp` to finite sequences `xs : Fin M → T`.
-/
theorem hasLaw_toLp_fin {M : ℕ} (h : IsMeanCovGaussianProcess X m K P) (xs : Fin M → T) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ X (xs i) ω)
      (multivariateGaussian (WithLp.toLp 2 fun i ↦ m (xs i))
        (Matrix.of fun i j ↦ K (xs i) (xs j))) P :=
  h.hasLaw_toLp xs

end IsMeanCovGaussianProcess

/-- The canonical coordinate evaluation process on `(T → ℝ, gaussianProcessLaw m K hK)` satisfies
`IsMeanCovGaussianProcess` with mean `m` and covariance kernel `K`. -/
theorem isMeanCovGaussianProcess_gaussianProcessLaw (m : T → ℝ) {K : T → T → ℝ}
    (hK : IsCovarianceKernel K) :
    IsMeanCovGaussianProcess (fun t (ω : T → ℝ) ↦ ω t) m K (gaussianProcessLaw m K hK) :=
  ⟨isGaussianProcess_eval_gaussianProcessLaw m K hK,
    integral_eval_gaussianProcessLaw m K hK,
    covariance_eval_gaussianProcessLaw m K hK⟩

end MeanCovGaussianProcess

/-! ### 2. Additive Gaussian observation-discrepancy-noise marginal laws (Kennedy–O'Hagan) -/

section KennedyOHaganLaws

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]

/-- Pushing `multivariateGaussian m S` forward along left translation by `μ` shifts the mean to
`μ + m` unconditionally (including non-positive-semidefinite `S`). -/
@[simp]
theorem map_const_add_multivariateGaussian (μ m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    (multivariateGaussian m S).map (fun x ↦ μ + x) = multivariateGaussian (μ + m) S := by
  by_cases hS : S.PosSemidef
  · simpa using TauCeti.Probability.map_add_smul_multivariateGaussian m hS μ 1
  · rw [multivariateGaussian_of_not_posSemidef m hS,
      multivariateGaussian_of_not_posSemidef (μ + m) hS, Measure.map_dirac' (by fun_prop)]

/-- Adding a deterministic vector `μ : EuclideanSpace ℝ ι` to a random vector with law
`multivariateGaussian m S` yields law `multivariateGaussian (μ + m) S`. -/
theorem HasLaw.const_add_multivariateGaussian
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (μ : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ μ + X ω) (multivariateGaussian (μ + m) S) P where
  aemeasurable := (measurable_const_add μ).comp_aemeasurable hX.aemeasurable
  map_eq := by
    change P.map ((fun x ↦ μ + x) ∘ X) = multivariateGaussian (μ + m) S
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_add μ).aemeasurable
      hX.aemeasurable, hX.map_eq, map_const_add_multivariateGaussian]

/-- **Kennedy–O'Hagan marginal observation law**: if the discrepancy vector `Δ` has centered
Gaussian law `multivariateGaussian 0 K` (`K.PosSemidef`) and is independent of isotropic Gaussian
observation noise `E ~ multivariateGaussian 0 (σ ^ 2 • 1)`, then `ω ↦ μ + Δ ω + E ω` has law
`multivariateGaussian μ (nuggetMatrix K (σ ^ 2))`. -/
theorem kohObservation_hasLaw
    {Δ E : Ω → EuclideanSpace ℝ ι} {K : Matrix ι ι ℝ} {σ : ℝ}
    (hΔ : HasLaw Δ (multivariateGaussian 0 K) P)
    (hE : HasLaw E (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hΔE : IndepFun Δ E P) (hK : K.PosSemidef) (μ : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ μ + Δ ω + E ω) (multivariateGaussian μ (nuggetMatrix K (σ ^ 2))) P := by
  have hsum : HasLaw (Δ + E) (multivariateGaussian 0 (K + σ ^ 2 • (1 : Matrix ι ι ℝ))) P :=
    hΔE.hasLaw_add_multivariateGaussian_zero hΔ hE hK (Matrix.PosSemidef.one.smul (sq_nonneg σ))
  have hshift : HasLaw (fun ω ↦ μ + (Δ + E) ω)
      (multivariateGaussian μ (K + σ ^ 2 • (1 : Matrix ι ι ℝ))) P := by
    simpa using hsum.const_add_multivariateGaussian μ
  have hfun : (fun ω ↦ μ + (Δ + E) ω) = fun ω ↦ μ + Δ ω + E ω :=
    funext fun ω ↦ (add_assoc μ (Δ ω) (E ω)).symm
  rwa [hfun, ← nuggetMatrix_def] at hshift

/-- **Surrogate-discrepancy-noise marginal law (hierarchical independence)**: if
`S_pred ~ multivariateGaussian μ_s K_s` (`K_s.PosSemidef`) is independent of
`Δ ~ multivariateGaussian 0 K_d` (`K_d.PosSemidef`), and `S_pred + Δ` is independent of
`E ~ multivariateGaussian 0 (σ ^ 2 • 1)`, then `ω ↦ S_pred ω + Δ ω + E ω` has law
`multivariateGaussian μ_s (K_s + K_d + σ ^ 2 • 1)`. -/
theorem surrogateDiscrepancyObservation_hasLaw
    {S_pred Δ E : Ω → EuclideanSpace ℝ ι} {μ_s : EuclideanSpace ℝ ι}
    {K_s K_d : Matrix ι ι ℝ} {σ : ℝ}
    (hS : HasLaw S_pred (multivariateGaussian μ_s K_s) P)
    (hΔ : HasLaw Δ (multivariateGaussian 0 K_d) P)
    (hE : HasLaw E (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hSΔ : IndepFun S_pred Δ P) (hSΔ_E : IndepFun (S_pred + Δ) E P)
    (hKs : K_s.PosSemidef) (hKd : K_d.PosSemidef) :
    HasLaw (fun ω ↦ S_pred ω + Δ ω + E ω)
      (multivariateGaussian μ_s (K_s + K_d + σ ^ 2 • (1 : Matrix ι ι ℝ))) P := by
  have h1 : HasLaw (S_pred + Δ) (multivariateGaussian μ_s (K_s + K_d)) P := by
    simpa using hSΔ.hasLaw_add_multivariateGaussian hS hΔ hKs hKd
  have h2 : HasLaw (S_pred + Δ + E)
      (multivariateGaussian μ_s (K_s + K_d + σ ^ 2 • (1 : Matrix ι ι ℝ))) P := by
    simpa using hSΔ_E.hasLaw_add_multivariateGaussian h1 hE (hKs.add hKd)
      (Matrix.PosSemidef.one.smul (sq_nonneg σ))
  exact h2

/-- **Surrogate-discrepancy-noise marginal law (mutual independence)**: specialization of
`surrogateDiscrepancyObservation_hasLaw` when `![S_pred, Δ, E]` are mutually independent under `P`.
-/
theorem iIndepFun.surrogateDiscrepancyObservation_hasLaw
    {S_pred Δ E : Ω → EuclideanSpace ℝ ι} {μ_s : EuclideanSpace ℝ ι}
    {K_s K_d : Matrix ι ι ℝ} {σ : ℝ}
    (hindep : iIndepFun ![S_pred, Δ, E] P)
    (hS : HasLaw S_pred (multivariateGaussian μ_s K_s) P)
    (hΔ : HasLaw Δ (multivariateGaussian 0 K_d) P)
    (hE : HasLaw E (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hKs : K_s.PosSemidef) (hKd : K_d.PosSemidef) :
    HasLaw (fun ω ↦ S_pred ω + Δ ω + E ω)
      (multivariateGaussian μ_s (K_s + K_d + σ ^ 2 • (1 : Matrix ι ι ℝ))) P := by
  have hm : ∀ j : Fin 3, AEMeasurable (![S_pred, Δ, E] j) P := fun j ↦ by
    fin_cases j
    · exact hS.aemeasurable
    · exact hΔ.aemeasurable
    · exact hE.aemeasurable
  have hSΔ : IndepFun S_pred Δ P := hindep.indepFun (i := 0) (j := 1) (by decide)
  have hsum : (∑ j ∈ ({0, 1} : Finset (Fin 3)), ![S_pred, Δ, E] j) = S_pred + Δ := by
    rw [Finset.sum_pair (by decide)]
    rfl
  have hSΔ_E : IndepFun (S_pred + Δ) E P := by
    rw [← hsum]
    exact hindep.indepFun_finsetSum_of_notMem₀ hm (i := 2) (s := {0, 1}) (by decide)
  exact ProbabilityTheory.surrogateDiscrepancyObservation_hasLaw hS hΔ hE hSΔ hSΔ_E hKs hKd

end KennedyOHaganLaws

section CovarianceOrder

variable {ι : Type*}

/-- For positive-semidefinite matrices `K_s` and `K_d` and any nonzero noise scale `σ ≠ 0`, the
combined surrogate-discrepancy-noise covariance `K_s + K_d + σ ^ 2 • 1` is positive definite. -/
theorem posDef_add_add_smul_one [DecidableEq ι] {K_s K_d : Matrix ι ι ℝ}
    (hKs : K_s.PosSemidef) (hKd : K_d.PosSemidef) {σ : ℝ} (hσ : σ ≠ 0) :
    (K_s + K_d + σ ^ 2 • (1 : Matrix ι ι ℝ)).PosDef := by
  rw [← nuggetMatrix_def]
  exact posDef_nuggetMatrix_of_posSemidef (hKs.add hKd) (sq_pos_of_ne_zero hσ)

/-- Loewner order dominance of the combined covariance `K_s + K_d + σ ^ 2 • 1` over the
discrepancy-plus-noise covariance `K_d + σ ^ 2 • 1` whenever `K_s.PosSemidef`. -/
theorem le_add_add_smul_one_left [DecidableEq ι] {K_s : Matrix ι ι ℝ} (hKs : K_s.PosSemidef)
    (K_d : Matrix ι ι ℝ) (σ : ℝ) :
    K_d + σ ^ 2 • (1 : Matrix ι ι ℝ) ≤ K_s + K_d + σ ^ 2 • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff]
  have hsub : K_s + K_d + σ ^ 2 • (1 : Matrix ι ι ℝ) - (K_d + σ ^ 2 • (1 : Matrix ι ι ℝ)) = K_s :=
    by abel
  rwa [hsub]

/-- Loewner order dominance of the combined covariance `K_s + K_d + σ ^ 2 • 1` over the
surrogate-plus-noise covariance `K_s + σ ^ 2 • 1` whenever `K_d.PosSemidef`. -/
theorem le_add_add_smul_one_right [DecidableEq ι] (K_s : Matrix ι ι ℝ) {K_d : Matrix ι ι ℝ}
    (hKd : K_d.PosSemidef) (σ : ℝ) :
    K_s + σ ^ 2 • (1 : Matrix ι ι ℝ) ≤ K_s + K_d + σ ^ 2 • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff]
  have hsub : K_s + K_d + σ ^ 2 • (1 : Matrix ι ι ℝ) - (K_s + σ ^ 2 • (1 : Matrix ι ι ℝ)) = K_d :=
    by abel
  rwa [hsub]

/-- Quadratic-form dominance of `K_s + K_d + σ ^ 2 • 1` over `K_d + σ ^ 2 • 1` whenever
`K_s.PosSemidef`. -/
theorem dotProduct_mulVec_le_add_add_smul_one_left [Fintype ι] [DecidableEq ι]
    {K_s : Matrix ι ι ℝ} (hKs : K_s.PosSemidef) (K_d : Matrix ι ι ℝ) (σ : ℝ) (v : ι → ℝ) :
    v ⬝ᵥ ((K_d + σ ^ 2 • (1 : Matrix ι ι ℝ)) *ᵥ v) ≤
      v ⬝ᵥ ((K_s + K_d + σ ^ 2 • (1 : Matrix ι ι ℝ)) *ᵥ v) := by
  have hnn : 0 ≤ v ⬝ᵥ (K_s *ᵥ v) := by simpa using hKs.dotProduct_mulVec_nonneg v
  simp only [Matrix.add_mulVec, dotProduct_add]
  linarith

/-- Quadratic-form dominance of `K_s + K_d + σ ^ 2 • 1` over `K_s + σ ^ 2 • 1` whenever
`K_d.PosSemidef`. -/
theorem dotProduct_mulVec_le_add_add_smul_one_right [Fintype ι] [DecidableEq ι]
    (K_s : Matrix ι ι ℝ) {K_d : Matrix ι ι ℝ} (hKd : K_d.PosSemidef) (σ : ℝ) (v : ι → ℝ) :
    v ⬝ᵥ ((K_s + σ ^ 2 • (1 : Matrix ι ι ℝ)) *ᵥ v) ≤
      v ⬝ᵥ ((K_s + K_d + σ ^ 2 • (1 : Matrix ι ι ℝ)) *ᵥ v) := by
  have hnn : 0 ≤ v ⬝ᵥ (K_d *ᵥ v) := by simpa using hKd.dotProduct_mulVec_nonneg v
  simp only [Matrix.add_mulVec, dotProduct_add]
  linarith

end CovarianceOrder

/-! ### 3. Multi-target simple-kriging predictive GP conditioning -/

section SimpleKrigingPred

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Multi-target simple-kriging conditional mean vector
`μ_m + K_mn *ᵥ (K_nn⁻¹ *ᵥ (y - μ_n))` predicting target locations `m` from observations `y : n → ℝ`
with prior means `μ_n`, `μ_m` and covariance blocks `K_nn`, `K_mn`. -/
noncomputable def simpleKrigingPredMean
    (K_nn : Matrix n n ℝ) (K_mn : Matrix m n ℝ) (y : n → ℝ) (μ_n : n → ℝ) (μ_m : m → ℝ) : m → ℝ :=
  μ_m + K_mn *ᵥ (K_nn⁻¹ *ᵥ (y - μ_n))

/-- Unfolding equation for `ProbabilityTheory.simpleKrigingPredMean`. -/
theorem simpleKrigingPredMean_def
    (K_nn : Matrix n n ℝ) (K_mn : Matrix m n ℝ) (y : n → ℝ) (μ_n : n → ℝ) (μ_m : m → ℝ) :
    simpleKrigingPredMean K_nn K_mn y μ_n μ_m = μ_m + K_mn *ᵥ (K_nn⁻¹ *ᵥ (y - μ_n)) := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.simpleKrigingPredMean`. -/
@[simp, grind =]
theorem simpleKrigingPredMean_apply
    (K_nn : Matrix n n ℝ) (K_mn : Matrix m n ℝ) (y : n → ℝ) (μ_n : n → ℝ) (μ_m : m → ℝ) (i : m) :
    simpleKrigingPredMean K_nn K_mn y μ_n μ_m i =
      μ_m i + (K_mn *ᵥ (K_nn⁻¹ *ᵥ (y - μ_n))) i := rfl

/-- When the observations equal the prior mean `y = μ_n`, `simpleKrigingPredMean` returns `μ_m`. -/
@[simp, grind =]
theorem simpleKrigingPredMean_self_obs
    (K_nn : Matrix n n ℝ) (K_mn : Matrix m n ℝ) (μ_n : n → ℝ) (μ_m : m → ℝ) :
    simpleKrigingPredMean K_nn K_mn μ_n μ_n μ_m = μ_m := by simp [simpleKrigingPredMean_def]

/-- At zero cross-covariance `K_mn = 0`, `simpleKrigingPredMean` returns the prior mean `μ_m`. -/
@[simp, grind =]
theorem simpleKrigingPredMean_zero_cross
    (K_nn : Matrix n n ℝ) (y : n → ℝ) (μ_n : n → ℝ) (μ_m : m → ℝ) :
    simpleKrigingPredMean K_nn (0 : Matrix m n ℝ) y μ_n μ_m = μ_m := by
  simp [simpleKrigingPredMean_def]

/-- Multi-target simple-kriging Schur-complement predictive covariance matrix
`K_mm - K_mn * K_nn⁻¹ * K_mnᵀ`. -/
noncomputable def simpleKrigingPredCov
    (K_mm : Matrix m m ℝ) (K_mn : Matrix m n ℝ) (K_nn : Matrix n n ℝ) : Matrix m m ℝ :=
  K_mm - K_mn * K_nn⁻¹ * K_mnᵀ

/-- Unfolding equation for `ProbabilityTheory.simpleKrigingPredCov`. -/
theorem simpleKrigingPredCov_def
    (K_mm : Matrix m m ℝ) (K_mn : Matrix m n ℝ) (K_nn : Matrix n n ℝ) :
    simpleKrigingPredCov K_mm K_mn K_nn = K_mm - K_mn * K_nn⁻¹ * K_mnᵀ := rfl

/-- Entrywise evaluation of `ProbabilityTheory.simpleKrigingPredCov`. -/
@[simp, grind =]
theorem simpleKrigingPredCov_apply
    (K_mm : Matrix m m ℝ) (K_mn : Matrix m n ℝ) (K_nn : Matrix n n ℝ) (i j : m) :
    simpleKrigingPredCov K_mm K_mn K_nn i j = K_mm i j - (K_mn * K_nn⁻¹ * K_mnᵀ) i j := rfl

/-- At zero cross-covariance `K_mn = 0`, `simpleKrigingPredCov` equals the prior covariance `K_mm`.
-/
@[simp, grind =]
theorem simpleKrigingPredCov_zero_cross (K_mm : Matrix m m ℝ) (K_nn : Matrix n n ℝ) :
    simpleKrigingPredCov K_mm (0 : Matrix m n ℝ) K_nn = K_mm := by simp [simpleKrigingPredCov_def]

/-- Coordinatewise bridge to scalar `simpleKrigingMean`: when `Ψ` is symmetric and the prior means
are constant `μ`, coordinate `i` of `simpleKrigingPredMean` coincides with
`simpleKrigingMean Ψ (K_mn i) y μ`. -/
theorem simpleKrigingPredMean_const_apply
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.IsSymm) (K_mn : Matrix m n ℝ) (y : n → ℝ) (μ : ℝ) (i : m) :
    simpleKrigingPredMean Ψ K_mn y (fun _ ↦ μ) (fun _ ↦ μ) i =
      simpleKrigingMean Ψ (K_mn i) y μ := by
  have hsymm : (Ψ⁻¹)ᵀ = Ψ⁻¹ := hΨ.inv.eq
  have hmu : (fun _ : n ↦ μ) = μ • fun _ : n ↦ (1 : ℝ) := by ext; simp
  rw [simpleKrigingPredMean_apply, simpleKrigingMean_def, hmu]
  congr 1
  change K_mn i ⬝ᵥ (Ψ⁻¹ *ᵥ (y - μ • fun _ ↦ 1)) = (y - μ • fun _ ↦ 1) ⬝ᵥ (Ψ⁻¹ *ᵥ K_mn i)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]

/-- Singleton `Fin 1` bridge from `simpleKrigingPredMean` to scalar `simpleKrigingMean`. -/
theorem simpleKrigingPredMean_replicateRow_apply
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.IsSymm) (v y : n → ℝ) (μ : ℝ) :
    simpleKrigingPredMean Ψ (Matrix.replicateRow (Fin 1) v) y (fun _ ↦ μ) (fun _ ↦ μ) 0 =
      simpleKrigingMean Ψ v y μ :=
  simpleKrigingPredMean_const_apply hΨ (Matrix.replicateRow (Fin 1) v) y μ 0

private lemma inv_smul_real {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) {c : ℝ} (hc : c ≠ 0) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hdet : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul A hdet]
  · have hA0 : A.det = 0 := by simpa [isUnit_iff_ne_zero] using hdet
    have hcA : ¬ IsUnit (c • A).det := by rw [Matrix.det_smul, hA0, mul_zero]; exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      smul_zero]

/-- Diagonal coordinate bridge from `simpleKrigingPredCov` to scalar `simpleKrigingVar` at unit
process scale when `K_mm i i = 1`. -/
theorem simpleKrigingPredCov_diag_eq_simpleKrigingVar
    {K_mm : Matrix m m ℝ} (K_mn : Matrix m n ℝ) (Ψ : Matrix n n ℝ) {i : m} (hii : K_mm i i = 1) :
    simpleKrigingPredCov K_mm K_mn Ψ i i = simpleKrigingVar Ψ (K_mn i) 1 := by
  rw [simpleKrigingPredCov_apply, simpleKrigingVar_def, one_mul, hii]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Singleton `Fin 1` bridge from `simpleKrigingPredCov` to scalar `simpleKrigingVar` for scaled
correlation blocks `σSq • 1`, `σSq • replicateRow (Fin 1) v`, and `σSq • Ψ` (`σSq ≠ 0`). -/
theorem simpleKrigingPredCov_replicateRow_apply
    (Ψ : Matrix n n ℝ) (v : n → ℝ) {σSq : ℝ} (hσ : σSq ≠ 0) :
    simpleKrigingPredCov (σSq • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (σSq • Matrix.replicateRow (Fin 1) v) (σSq • Ψ) 0 0 = simpleKrigingVar Ψ v σSq := by
  have hscale : simpleKrigingPredCov (σSq • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (σSq • Matrix.replicateRow (Fin 1) v) (σSq • Ψ) =
      σSq • simpleKrigingPredCov (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (Matrix.replicateRow (Fin 1) v) Ψ := by
    rw [simpleKrigingPredCov_def, simpleKrigingPredCov_def, inv_smul_real Ψ hσ,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul, mul_inv_cancel_right₀ hσ, smul_sub]
  rw [hscale, Matrix.smul_apply, smul_eq_mul,
    simpleKrigingPredCov_diag_eq_simpleKrigingVar _ _ (Matrix.one_apply_eq 0),
    simpleKrigingVar_def, simpleKrigingVar_def, one_mul]; rfl

/-- **Schur-complement positive-semidefinite equivalence** for `simpleKrigingPredCov`: when
`K_nn.PosDef`, the joint block covariance matrix `Matrix.fromBlocks K_nn K_mnᵀ K_mn K_mm` is
positive semidefinite if and only if `simpleKrigingPredCov K_mm K_mn K_nn` is positive semidefinite.
-/
theorem posSemidef_simpleKrigingPredCov_iff [Finite m]
    (K_mm : Matrix m m ℝ) (K_mn : Matrix m n ℝ) {K_nn : Matrix n n ℝ} (hK_nn : K_nn.PosDef) :
    (simpleKrigingPredCov K_mm K_mn K_nn).PosSemidef ↔
      (Matrix.fromBlocks K_nn K_mnᵀ K_mn K_mm).PosSemidef := by
  cases hK_nn.isUnit.nonempty_invertible
  have hct : (K_mnᵀ)ᴴ = K_mn := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  simpa [simpleKrigingPredCov_def, hct] using (hK_nn.fromBlocks₁₁ K_mnᵀ K_mm).symm

/-- When `K_nn` is positive definite and the joint covariance block matrix
`Matrix.fromBlocks K_nn K_mnᵀ K_mn K_mm` is positive semidefinite, the simple-kriging predictive
covariance `simpleKrigingPredCov K_mm K_mn K_nn` is positive semidefinite. -/
theorem posSemidef_simpleKrigingPredCov [Finite m]
    {K_mm : Matrix m m ℝ} {K_mn : Matrix m n ℝ} {K_nn : Matrix n n ℝ}
    (hK_nn : K_nn.PosDef)
    (hblock : (Matrix.fromBlocks K_nn K_mnᵀ K_mn K_mm).PosSemidef) :
    (simpleKrigingPredCov K_mm K_mn K_nn).PosSemidef :=
  (posSemidef_simpleKrigingPredCov_iff K_mm K_mn hK_nn).mpr hblock

/-- Conditioning reduces covariance in Loewner order: when `K_nn.PosSemidef`,
`simpleKrigingPredCov K_mm K_mn K_nn ≤ K_mm`. -/
theorem simpleKrigingPredCov_le [Finite m]
    (K_mm : Matrix m m ℝ) (K_mn : Matrix m n ℝ) {K_nn : Matrix n n ℝ} (hK_nn : K_nn.PosSemidef) :
    simpleKrigingPredCov K_mm K_mn K_nn ≤ K_mm := by
  have _ := Fintype.ofFinite m
  rw [Matrix.le_iff, simpleKrigingPredCov_def, sub_sub_cancel]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hK_nn.inv.mul_mul_conjTranspose_same K_mn

end SimpleKrigingPred

/-! ### 4. Multivariate Gaussian negative log-likelihood, Gibbs posteriors, and MAP optimality -/

section MvnNegLogLikAndGibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multivariate Gaussian negative log-likelihood potential
`(|ι| * log (2π) + log (det S) + ⟪y - μ, S⁻¹ (y - μ)⟫) / 2` on `EuclideanSpace ℝ ι`. -/
noncomputable def mvnNegLogLik
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det +
    ⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫_ℝ) / 2

/-- Unfolding equation for `ProbabilityTheory.mvnNegLogLik`. -/
theorem mvnNegLogLik_def
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    mvnNegLogLik μ S y =
      ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det +
        ⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫_ℝ) / 2 :=
  rfl

/-- Evaluation of `mvnNegLogLik` at zero residual `y = μ`. -/
@[simp, grind =]
theorem mvnNegLogLik_self (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    mvnNegLogLik μ S μ = ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det) / 2 := by
  simp [mvnNegLogLik_def]

/-- When `S` is positive definite, the multivariate Gaussian density
`TauCeti.Probability.multivariateGaussianPDFReal μ S y` equals `Real.exp (-mvnNegLogLik μ S y)`. -/
theorem multivariateGaussianPDFReal_eq_exp_neg_mvnNegLogLik
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (y : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal μ S y = Real.exp (-mvnNegLogLik μ S y) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hdet : 0 < S.det := hS.det_pos
  have h1 := Real.rpow_def_of_pos h2pi (-(Fintype.card ι : ℝ) / 2)
  have h2 := Real.rpow_def_of_pos hdet (-(1 : ℝ) / 2)
  rw [ funext_iff.mp (TauCeti.Probability.multivariateGaussianPDFReal_def μ S) y,
    h1, h2, ← Real.exp_add, ← Real.exp_add, mvnNegLogLik_def]
  congr 1
  ring

/-- When `S` is positive definite, the log-density
`Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S y)` equals `-mvnNegLogLik μ S y`. -/
theorem log_multivariateGaussianPDFReal_eq_neg_mvnNegLogLik
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (y : EuclideanSpace ℝ ι) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S y) = -mvnNegLogLik μ S y := by
  rw [multivariateGaussianPDFReal_eq_exp_neg_mvnNegLogLik μ hS y, Real.log_exp]

/-- Isotropic diagonal reduction of `mvnNegLogLik` at `S = σ ^ 2 • 1` for `σ ≠ 0`. -/
theorem mvnNegLogLik_smul_one
    (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (y : EuclideanSpace ℝ ι) :
    mvnNegLogLik μ (σ ^ 2 • (1 : Matrix ι ι ℝ)) y =
      ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * σ ^ 2) + ‖y - μ‖ ^ 2 / σ ^ 2) / 2 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h1lin : (1 : Matrix ι ι ℝ).toEuclideanLin (y - μ) = y - μ := by
    ext i; simp [Matrix.toEuclideanLin]
  have hquad : ⟪y - μ, (σ ^ 2 • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (y - μ)⟫_ℝ =
      ‖y - μ‖ ^ 2 / σ ^ 2 := by
    rw [inv_smul_real 1 hσ2.ne', inv_one, map_smul, LinearMap.smul_apply, h1lin,
      real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]
  rw [mvnNegLogLik_def, Matrix.det_smul, Matrix.det_one, mul_one, Real.log_pow, hquad,
    Real.log_mul h2pi.ne' hσ2.ne']
  ring

/-- Coordinate-sum form of `mvnNegLogLik_smul_one` at `S = σ ^ 2 • 1` for `σ ≠ 0`. -/
theorem mvnNegLogLik_smul_one_eq_sum
    (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (y : EuclideanSpace ℝ ι) :
    mvnNegLogLik μ (σ ^ 2 • (1 : Matrix ι ι ℝ)) y =
      ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * σ ^ 2) +
        (∑ i, (y i - μ i) ^ 2) / σ ^ 2) / 2 := by
  rw [mvnNegLogLik_smul_one μ hσ y, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply]

private lemma inner_toEuclideanLin_inv_nonneg
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ := by
  have hdot : ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ (S⁻¹ *ᵥ v.ofLp) := by
    rw [PiLp.inner_apply, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]
  rw [hdot]
  exact hS.inv.dotProduct_mulVec_nonneg v.ofLp

/-- When `S.PosSemidef`, the Mahalanobis term is nonnegative, so `mvnNegLogLik μ S y` is bounded
below by `(|ι| * log (2π) + log (det S)) / 2`. -/
theorem mvnNegLogLik_ge_half_log_det
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (y : EuclideanSpace ℝ ι) :
    ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det) / 2 ≤ mvnNegLogLik μ S y := by
  rw [mvnNegLogLik_def]
  linarith [inner_toEuclideanLin_inv_nonneg hS (y - μ)]

/-- Pointwise identification of `weightedGibbsLikelihood` at potential
`θ ↦ mvnNegLogLik (μ θ) (S θ) y` with `A θ * multivariateGaussianPDFReal (μ θ) (S θ) y` whenever
`(S θ).PosDef`. -/
theorem weightedGibbsLikelihood_mvnNegLogLik {Θ : Type*}
    (A : Θ → ℝ) (μ : Θ → EuclideanSpace ℝ ι) {S : Θ → Matrix ι ι ℝ}
    (y : EuclideanSpace ℝ ι) {θ : Θ} (hS : (S θ).PosDef) :
    weightedGibbsLikelihood A (fun θ' ↦ mvnNegLogLik (μ θ') (S θ') y) θ =
      A θ * TauCeti.Probability.multivariateGaussianPDFReal (μ θ) (S θ) y := by
  rw [weightedGibbsLikelihood_apply, multivariateGaussianPDFReal_eq_exp_neg_mvnNegLogLik (μ θ) hS y]

section GibbsBayes

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Integrability of the weighted Gaussian likelihood
`weightedGibbsLikelihood A (fun θ ↦ mvnNegLogLik (μ θ) (S θ) y)` when `A` is `ψ₀`-integrable, the
potential is `ψ₀`-a.e. strongly measurable, `(S θ).PosSemidef` holds `ψ₀`-a.e., and
`Real.log (S θ).det` is bounded below `ψ₀`-a.e. -/
theorem integrable_weightedGibbsLikelihood_mvnNegLogLik
    {ψ₀ : Measure Θ} {A : Θ → ℝ} {μ : Θ → EuclideanSpace ℝ ι} {S : Θ → Matrix ι ι ℝ}
    {y : EuclideanSpace ℝ ι} {c : ℝ}
    (hA : Integrable A ψ₀)
    (hΦ_meas : AEStronglyMeasurable (fun θ ↦ mvnNegLogLik (μ θ) (S θ) y) ψ₀)
    (hS_psd : ∀ᵐ θ ∂ψ₀, (S θ).PosSemidef)
    (hdet_bdd : ∀ᵐ θ ∂ψ₀, c ≤ Real.log (S θ).det) :
    Integrable (weightedGibbsLikelihood A (fun θ ↦ mvnNegLogLik (μ θ) (S θ) y)) ψ₀ := by
  refine integrable_weightedGibbsLikelihood hA hΦ_meas
    (c := ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + c) / 2) ?_
  filter_upwards [hS_psd, hdet_bdd] with θ hpsd hdet
  have h1 := mvnNegLogLik_ge_half_log_det (μ θ) hpsd y
  linarith

/-- Properness (`IsProbabilityMeasure`) of the weighted Gibbs posterior for a multivariate Gaussian
negative log-likelihood potential on a nonzero reference measure `ψ₀`. -/
theorem isProbabilityMeasure_weightedGibbsPosterior_mvnNegLogLik
    {ψ₀ : Measure Θ} [NeZero ψ₀] {A : Θ → ℝ} {μ : Θ → EuclideanSpace ℝ ι}
    {S : Θ → Matrix ι ι ℝ} {y : EuclideanSpace ℝ ι} {c : ℝ}
    (hA_pos : ∀ᵐ θ ∂ψ₀, 0 < A θ) (hA_int : Integrable A ψ₀)
    (hΦ_meas : AEStronglyMeasurable (fun θ ↦ mvnNegLogLik (μ θ) (S θ) y) ψ₀)
    (hS_psd : ∀ᵐ θ ∂ψ₀, (S θ).PosSemidef)
    (hdet_bdd : ∀ᵐ θ ∂ψ₀, c ≤ Real.log (S θ).det) :
    IsProbabilityMeasure
      (weightedGibbsPosterior ψ₀ A (fun θ ↦ mvnNegLogLik (μ θ) (S θ) y)) :=
  isProbabilityMeasure_weightedGibbsPosterior hA_pos
    (integrable_weightedGibbsLikelihood_mvnNegLogLik hA_int hΦ_meas hS_psd hdet_bdd)

/-- Properness (`IsProbabilityMeasure`) of the unweighted Bayesian Gibbs posterior
`gibbsPosterior ψ₀ (fun θ ↦ mvnNegLogLik (μ θ) (S θ) y)` under any nonzero finite prior measure `ψ₀`
(in particular any probability prior). -/
theorem isProbabilityMeasure_gibbsPosterior_mvnNegLogLik
    {ψ₀ : Measure Θ} [IsFiniteMeasure ψ₀] [NeZero ψ₀]
    {μ : Θ → EuclideanSpace ℝ ι} {S : Θ → Matrix ι ι ℝ} {y : EuclideanSpace ℝ ι} {c : ℝ}
    (hΦ_meas : AEStronglyMeasurable (fun θ ↦ mvnNegLogLik (μ θ) (S θ) y) ψ₀)
    (hS_psd : ∀ᵐ θ ∂ψ₀, (S θ).PosSemidef)
    (hdet_bdd : ∀ᵐ θ ∂ψ₀, c ≤ Real.log (S θ).det) :
    IsProbabilityMeasure (gibbsPosterior ψ₀ (fun θ ↦ mvnNegLogLik (μ θ) (S θ) y)) := by
  rw [gibbsPosterior_def]
  exact isProbabilityMeasure_weightedGibbsPosterior_mvnNegLogLik
    (ae_of_all _ fun _ ↦ zero_lt_one) (integrable_const 1) hΦ_meas hS_psd hdet_bdd

/-- Specialization of `isProbabilityMeasure_gibbsPosterior_mvnNegLogLik` to a fixed
positive-semidefinite covariance matrix `S` and `ψ₀`-a.e. strongly measurable forward model `μ`. -/
theorem isProbabilityMeasure_gibbsPosterior_mvnNegLogLik_constCov
    {ψ₀ : Measure Θ} [IsFiniteMeasure ψ₀] [NeZero ψ₀]
    {μ : Θ → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hμ : AEStronglyMeasurable μ ψ₀) (hS : S.PosSemidef) (y : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (gibbsPosterior ψ₀ (fun θ ↦ mvnNegLogLik (μ θ) S y)) := by
  have hcont : Continuous (fun m : EuclideanSpace ℝ ι ↦ mvnNegLogLik m S y) := by
    have heq : (fun m : EuclideanSpace ℝ ι ↦ mvnNegLogLik m S y) =
        fun m ↦ ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det +
          ⟪y - m, Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (y - m)⟫_ℝ) / 2 := by
      ext m; simp [mvnNegLogLik_def, Matrix.toEuclideanCLM_apply]
    rw [heq]; fun_prop
  exact isProbabilityMeasure_gibbsPosterior_mvnNegLogLik
    (hcont.comp_aestronglyMeasurable hμ) (ae_of_all _ fun _ ↦ hS) (ae_of_all _ fun _ ↦ le_rfl)

/-- Pointwise anti-monotonicity equivalence of `gibbsDensity` when `0 < gibbsPartition ψ₀ Φ`:
`gibbsDensity ψ₀ Φ θ ≤ gibbsDensity ψ₀ Φ θ₀ ↔ Φ θ₀ ≤ Φ θ`. -/
theorem gibbsDensity_le_iff
    {ψ₀ : Measure Θ} {Φ : Θ → ℝ} (hZ : 0 < gibbsPartition ψ₀ Φ) (θ θ₀ : Θ) :
    gibbsDensity ψ₀ Φ θ ≤ gibbsDensity ψ₀ Φ θ₀ ↔ Φ θ₀ ≤ Φ θ := by
  rw [gibbsDensity_apply, gibbsDensity_apply, mul_le_mul_iff_of_pos_left (inv_pos.mpr hZ),
    Real.exp_le_exp, neg_le_neg_iff]

/-- **MAP optimality equivalence for unweighted Gibbs posteriors**: when `0 < gibbsPartition ψ₀ Φ`,
a parameter `θ₀` maximizes `gibbsDensity ψ₀ Φ` over `s` if and only if `θ₀` minimizes the potential
`Φ` over `s`. -/
theorem isMaxOn_gibbsDensity_iff_isMinOn_potential
    {ψ₀ : Measure Θ} {Φ : Θ → ℝ} (hZ : 0 < gibbsPartition ψ₀ Φ) (s : Set Θ) (θ₀ : Θ) :
    IsMaxOn (gibbsDensity ψ₀ Φ) s θ₀ ↔ IsMinOn Φ s θ₀ :=
  forall₂_congr fun θ _ ↦ gibbsDensity_le_iff hZ θ θ₀

/-- **MAP optimality equivalence for weighted Gibbs posteriors**: when
`0 < weightedGibbsPartition ψ₀ A Φ`, `θ₀ ∈ s`, and the prior weight `A` is strictly positive on `s`,
maximizing `weightedGibbsDensity ψ₀ A Φ` on `s` is equivalent to minimizing the penalized negative
log-posterior `θ ↦ Φ θ - Real.log (A θ)` on `s`. -/
theorem isMaxOn_weightedGibbsDensity_iff_isMinOn_sub_log
    {ψ₀ : Measure Θ} {A Φ : Θ → ℝ} {s : Set Θ} {θ₀ : Θ}
    (hZ : 0 < weightedGibbsPartition ψ₀ A Φ) (hA : ∀ θ ∈ s, 0 < A θ) (hθ₀ : θ₀ ∈ s) :
    IsMaxOn (weightedGibbsDensity ψ₀ A Φ) s θ₀ ↔ IsMinOn (fun θ ↦ Φ θ - Real.log (A θ)) s θ₀ := by
  have hA₀ : 0 < A θ₀ := hA θ₀ hθ₀
  refine forall₂_congr fun θ hθ ↦ ?_
  change weightedGibbsDensity ψ₀ A Φ θ ≤ weightedGibbsDensity ψ₀ A Φ θ₀ ↔
    Φ θ₀ - Real.log (A θ₀) ≤ Φ θ - Real.log (A θ)
  have hAθ : 0 < A θ := hA θ hθ
  have hexp (u : Θ) (hu : 0 < A u) :
      weightedGibbsLikelihood A Φ u = Real.exp (-(Φ u - Real.log (A u))) := by
    rw [weightedGibbsLikelihood_apply, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hu]
  rw [weightedGibbsDensity_apply, weightedGibbsDensity_apply,
    mul_le_mul_iff_of_pos_left (inv_pos.mpr hZ), hexp θ hAθ, hexp θ₀ hA₀,
    Real.exp_le_exp, neg_le_neg_iff]

end GibbsBayes

end MvnNegLogLikAndGibbs

/-! ### 5. Gamma empirical Bayes hyperprior moment matching -/

section GammaMomentMatching

/-- Rate parameter `β = α / μ₀` of a `Gamma(α, β)` hyperprior with fixed shape `α` and target mean
`μ₀`. -/
noncomputable def gammaMeanMatchRate (α μ₀ : ℝ) : ℝ := α / μ₀

/-- Unfolding equation for `ProbabilityTheory.gammaMeanMatchRate`. -/
theorem gammaMeanMatchRate_def (α μ₀ : ℝ) : gammaMeanMatchRate α μ₀ = α / μ₀ := rfl

/-- Strict positivity of `gammaMeanMatchRate α μ₀` for `0 < α` and `0 < μ₀`. -/
theorem gammaMeanMatchRate_pos {α μ₀ : ℝ} (hα : 0 < α) (hμ₀ : 0 < μ₀) :
    0 < gammaMeanMatchRate α μ₀ := div_pos hα hμ₀

/-- Shape parameter `α = (μ₀ / s₀) ^ 2` of a `Gamma(α, β)` hyperprior matching target mean `μ₀` and
target standard deviation `s₀`. -/
noncomputable def gammaMeanStdShape (μ₀ s₀ : ℝ) : ℝ := (μ₀ / s₀) ^ 2

/-- Unfolding equation for `ProbabilityTheory.gammaMeanStdShape`. -/
theorem gammaMeanStdShape_def (μ₀ s₀ : ℝ) : gammaMeanStdShape μ₀ s₀ = (μ₀ / s₀) ^ 2 := rfl

/-- Strict positivity of `gammaMeanStdShape μ₀ s₀` for `0 < μ₀` and `0 < s₀`. -/
theorem gammaMeanStdShape_pos {μ₀ s₀ : ℝ} (hμ₀ : 0 < μ₀) (hs₀ : 0 < s₀) :
    0 < gammaMeanStdShape μ₀ s₀ := pow_pos (div_pos hμ₀ hs₀) 2

/-- Rate parameter `β = μ₀ / s₀ ^ 2` of a `Gamma(α, β)` hyperprior matching target mean `μ₀` and
target standard deviation `s₀`. -/
noncomputable def gammaMeanStdRate (μ₀ s₀ : ℝ) : ℝ := μ₀ / s₀ ^ 2

/-- Unfolding equation for `ProbabilityTheory.gammaMeanStdRate`. -/
theorem gammaMeanStdRate_def (μ₀ s₀ : ℝ) : gammaMeanStdRate μ₀ s₀ = μ₀ / s₀ ^ 2 := rfl

/-- Strict positivity of `gammaMeanStdRate μ₀ s₀` for `0 < μ₀` and `0 < s₀`. -/
theorem gammaMeanStdRate_pos {μ₀ s₀ : ℝ} (hμ₀ : 0 < μ₀) (hs₀ : 0 < s₀) :
    0 < gammaMeanStdRate μ₀ s₀ := div_pos hμ₀ (pow_pos hs₀ 2)

/-- `gammaMeasure α (gammaMeanMatchRate α μ₀)` is a probability measure whenever `0 < α` and
`0 < μ₀`. -/
theorem isProbabilityMeasure_gammaMeasure_meanMatch {α μ₀ : ℝ} (hα : 0 < α) (hμ₀ : 0 < μ₀) :
    IsProbabilityMeasure (gammaMeasure α (gammaMeanMatchRate α μ₀)) :=
  isProbabilityMeasure_gammaMeasure hα (gammaMeanMatchRate_pos hα hμ₀)

/-- `gammaMeasure (gammaMeanStdShape μ₀ s₀) (gammaMeanStdRate μ₀ s₀)` is a probability measure
whenever `0 < μ₀` and `0 < s₀`. -/
theorem isProbabilityMeasure_gammaMeasure_meanStd {μ₀ s₀ : ℝ} (hμ₀ : 0 < μ₀) (hs₀ : 0 < s₀) :
    IsProbabilityMeasure (gammaMeasure (gammaMeanStdShape μ₀ s₀) (gammaMeanStdRate μ₀ s₀)) :=
  isProbabilityMeasure_gammaMeasure (gammaMeanStdShape_pos hμ₀ hs₀) (gammaMeanStdRate_pos hμ₀ hs₀)

/-- Mean matching for fixed-shape Gamma hyperpriors: for `0 < α` and `0 < μ₀`,
`∫ x, x ∂gammaMeasure α (gammaMeanMatchRate α μ₀) = μ₀`. -/
@[simp]
theorem integral_id_gammaMeasure_meanMatch {α μ₀ : ℝ} (hα : 0 < α) (hμ₀ : 0 < μ₀) :
    ∫ x, x ∂gammaMeasure α (gammaMeanMatchRate α μ₀) = μ₀ := by
  rw [TauCeti.Probability.integral_id_gammaMeasure hα (gammaMeanMatchRate_pos hα hμ₀),
    gammaMeanMatchRate_def]
  field_simp

/-- Variance of a mean-matched fixed-shape Gamma hyperprior: for `0 < α` and `0 < μ₀`,
`Var[id; gammaMeasure α (gammaMeanMatchRate α μ₀)] = μ₀ ^ 2 / α`. -/
@[simp]
theorem variance_id_gammaMeasure_meanMatch {α μ₀ : ℝ} (hα : 0 < α) (hμ₀ : 0 < μ₀) :
    Var[id; gammaMeasure α (gammaMeanMatchRate α μ₀)] = μ₀ ^ 2 / α := by
  rw [TauCeti.Probability.variance_id_gammaMeasure hα (gammaMeanMatchRate_pos hα hμ₀),
    gammaMeanMatchRate_def]
  field_simp

/-- Exact first-moment matching for `(gammaMeanStdShape μ₀ s₀, gammaMeanStdRate μ₀ s₀)`: for
`0 < μ₀` and `0 < s₀`, `∫ x, x ∂gammaMeasure (gammaMeanStdShape μ₀ s₀) (gammaMeanStdRate μ₀ s₀) =
μ₀`. -/
@[simp]
theorem integral_id_gammaMeasure_meanStd {μ₀ s₀ : ℝ} (hμ₀ : 0 < μ₀) (hs₀ : 0 < s₀) :
    ∫ x, x ∂gammaMeasure (gammaMeanStdShape μ₀ s₀) (gammaMeanStdRate μ₀ s₀) = μ₀ := by
  rw [TauCeti.Probability.integral_id_gammaMeasure (gammaMeanStdShape_pos hμ₀ hs₀)
    (gammaMeanStdRate_pos hμ₀ hs₀), gammaMeanStdShape_def, gammaMeanStdRate_def]
  field_simp

/-- Exact variance matching for `(gammaMeanStdShape μ₀ s₀, gammaMeanStdRate μ₀ s₀)`: for
`0 < μ₀` and `0 < s₀`,
`Var[id; gammaMeasure (gammaMeanStdShape μ₀ s₀) (gammaMeanStdRate μ₀ s₀)] = s₀ ^ 2`. -/
@[simp]
theorem variance_id_gammaMeasure_meanStd {μ₀ s₀ : ℝ} (hμ₀ : 0 < μ₀) (hs₀ : 0 < s₀) :
    Var[id; gammaMeasure (gammaMeanStdShape μ₀ s₀) (gammaMeanStdRate μ₀ s₀)] = s₀ ^ 2 := by
  rw [TauCeti.Probability.variance_id_gammaMeasure (gammaMeanStdShape_pos hμ₀ hs₀)
    (gammaMeanStdRate_pos hμ₀ hs₀), gammaMeanStdShape_def, gammaMeanStdRate_def]
  field_simp

end GammaMomentMatching

/-! ### 6. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness for `kohObservation_hasLaw`: a nonzero, rank-deficient
correlated discrepancy covariance `K_d = 1` (all-ones matrix, `¬ K_d.PosDef`) combined with unit
measurement noise `σ = 1` produces a strictly positive-definite regularized covariance
`nuggetMatrix K_d (1 ^ 2)` and exact Gaussian marginal law on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_kohObservation_fin_two_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Δ E : Ω → EuclideanSpace ℝ (Fin 2)) (μ : EuclideanSpace ℝ (Fin 2))
      (K_d : Matrix (Fin 2) (Fin 2) ℝ),
      K_d ≠ 0 ∧ K_d 0 1 ≠ 0 ∧ K_d.PosSemidef ∧ ¬ K_d.PosDef ∧ IndepFun Δ E P ∧
      HasLaw Δ (multivariateGaussian 0 K_d) P ∧
      HasLaw E (multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P ∧
      HasLaw (fun ω ↦ μ + Δ ω + E ω) (multivariateGaussian μ (nuggetMatrix K_d ((1 : ℝ) ^ 2))) P ∧
      (nuggetMatrix K_d ((1 : ℝ) ^ 2)).PosDef := by
  let K_d : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hKd_ne : K_d ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [K_d] at h00
  have hKd_off : K_d 0 1 ≠ 0 := by norm_num [K_d]
  have hKd_psd : K_d.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun _ _ ↦ rfl) fun v ↦ ?_
    have hsq : star v ⬝ᵥ (K_d *ᵥ v) = (v 0 + v 1) ^ 2 := by
      simp only [K_d, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply]
      ring
    rw [hsq]
    exact sq_nonneg _
  have hKd_npd : ¬ K_d.PosDef := fun hpd ↦ by
    have hdet : K_d.det = 0 := by simp [K_d, Matrix.det_fin_two]
    exact hpd.det_pos.ne' hdet
  let μ₁ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 K_d
  let μ₂ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 5]
  have hind : IndepFun Prod.fst Prod.snd (μ₁.prod μ₂) :=
    indepFun_prod measurable_id measurable_id
  have hΔ : HasLaw Prod.fst (multivariateGaussian 0 K_d) (μ₁.prod μ₂) :=
    measurePreserving_fst.hasLaw
  have hE : HasLaw Prod.snd
      (multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) (μ₁.prod μ₂) :=
    measurePreserving_snd.hasLaw
  refine ⟨EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), inferInstance, μ₁.prod μ₂,
    inferInstance, Prod.fst, Prod.snd, μ, K_d, hKd_ne, hKd_off, hKd_psd, hKd_npd, hind, hΔ, hE,
    kohObservation_hasLaw hΔ hE hind hKd_psd μ,
    posDef_nuggetMatrix_of_posSemidef hKd_psd (by norm_num)⟩

/-- Sharpness witness for `hσ : σ ≠ 0` in `posDef_add_add_smul_one`: on `Fin 2`, positive
semidefinite `K_s = 0` and rank-one `K_d = 1` fail to make `K_s + K_d + 0 ^ 2 • 1` positive
definite. -/
theorem exists_not_posDef_add_add_zero_smul_one_fin_two :
    ∃ K_s K_d : Matrix (Fin 2) (Fin 2) ℝ,
      K_s.PosSemidef ∧ K_d.PosSemidef ∧ K_d ≠ 0 ∧
      ¬ (K_s + K_d + (0 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  refine ⟨0, Matrix.of fun _ _ ↦ 1, Matrix.PosSemidef.zero, ?_, ?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun _ _ ↦ rfl) fun v ↦ ?_
    have hsq : star v ⬝ᵥ ((Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) *ᵥ v) = (v 0 + v 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply]; ring
    rw [hsq]; exact sq_nonneg _
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; norm_num at h00
  · intro hpd
    have hdet : ((0 : Matrix (Fin 2) (Fin 2) ℝ) + (Matrix.of fun _ _ ↦ 1) +
        (0 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by simp [Matrix.det_fin_two]
    exact hpd.det_pos.ne' hdet

/-- Concrete two-observation, two-target (`Fin 2` × `Fin 2`) witness for
`posSemidef_simpleKrigingPredCov` with nonzero cross-covariance `K_mn = 1`, strict covariance
reduction `simpleKrigingPredCov K_mm K_mn K_nn = (3 / 2 : ℝ) • 1 ≠ K_mm`, and positive-semidefinite
joint block covariance. -/
theorem exists_posSemidef_simpleKrigingPredCov_fin_two_witness :
    ∃ (K_nn K_mn K_mm : Matrix (Fin 2) (Fin 2) ℝ),
      K_nn.PosDef ∧ K_mn ≠ 0 ∧
      (Matrix.fromBlocks K_nn K_mnᵀ K_mn K_mm).PosSemidef ∧
      (simpleKrigingPredCov K_mm K_mn K_nn).PosSemidef ∧
      simpleKrigingPredCov K_mm K_mn K_nn = (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      simpleKrigingPredCov K_mm K_mn K_nn ≠ K_mm := by
  let K_nn : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let K_mn : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K_mm : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hKnn_pd : K_nn.PosDef := by
    have heq : K_nn = nuggetMatrix 0 2 := by rw [nuggetMatrix_def, zero_add]
    rw [heq]; exact posDef_nuggetMatrix_of_posSemidef Matrix.PosSemidef.zero zero_lt_two
  have hKmn_ne : K_mn ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; norm_num [K_mn] at h00
  have hblock : (Matrix.fromBlocks K_nn K_mnᵀ K_mn K_mm).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · refine Matrix.IsHermitian.ext fun i j ↦ ?_
      cases i <;> cases j <;> simp [K_nn, K_mn, K_mm, Matrix.one_apply, eq_comm]
    · have hquad : star z ⬝ᵥ (Matrix.fromBlocks K_nn K_mnᵀ K_mn K_mm *ᵥ z) =
          ∑ i : Fin 2, ((z (Sum.inl i) + z (Sum.inr i)) ^ 2 +
            z (Sum.inl i) ^ 2 + z (Sum.inr i) ^ 2) := by
        simp only [K_nn, K_mn, K_mm, star_trivial, Matrix.transpose_one, Matrix.fromBlocks_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Function.comp]
        ring
      rw [hquad]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have heval : simpleKrigingPredCov K_mm K_mn K_nn =
      (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [simpleKrigingPredCov_apply, inv_smul_real 1 two_ne_zero, inv_one]
    simp only [K_mm, K_mn, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij; norm_num
    · simp [Matrix.one_apply_ne hij]
  have hne : simpleKrigingPredCov K_mm K_mn K_nn ≠ K_mm := by
    rw [heval]; intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; norm_num [K_mm] at h00
  exact ⟨K_nn, K_mn, K_mm, hKnn_pd, hKmn_ne, hblock,
    posSemidef_simpleKrigingPredCov hKnn_pd hblock, heval, hne⟩

/-- Empirical Bayes Gamma hyperprior witness combining fixed-shape mean matching (`α = 5`) and
ten-percent relative-amplitude noise hyperprior (`μ₀ = 0.1 * yBar`, `s₀ = 0.1 * μ₀`) for any
`yBar > 0`, yielding shape `100`, rate `1000 / yBar`, exact expectation `μ₀`, and exact variance
`s₀ ^ 2`. -/
theorem exists_gammaMeasure_momentMatch_witness :
    (∀ d > (0 : ℝ),
      IsProbabilityMeasure (gammaMeasure 5 (gammaMeanMatchRate 5 d)) ∧
      (∫ x, x ∂gammaMeasure 5 (gammaMeanMatchRate 5 d) = d) ∧
      Var[id; gammaMeasure 5 (gammaMeanMatchRate 5 d)] = d ^ 2 / 5) ∧
    (∀ yBar > (0 : ℝ),
      let μ₀ := (0.1 : ℝ) * yBar
      let s₀ := (0.1 : ℝ) * μ₀
      gammaMeanStdShape μ₀ s₀ = 100 ∧
      gammaMeanStdRate μ₀ s₀ = 1000 / yBar ∧
      IsProbabilityMeasure (gammaMeasure (gammaMeanStdShape μ₀ s₀) (gammaMeanStdRate μ₀ s₀)) ∧
      (∫ x, x ∂gammaMeasure (gammaMeanStdShape μ₀ s₀) (gammaMeanStdRate μ₀ s₀) = μ₀) ∧
      Var[id; gammaMeasure (gammaMeanStdShape μ₀ s₀) (gammaMeanStdRate μ₀ s₀)] = s₀ ^ 2) := by
  refine ⟨fun d hd ↦ ⟨isProbabilityMeasure_gammaMeasure_meanMatch (by norm_num) hd,
    integral_id_gammaMeasure_meanMatch (by norm_num) hd,
    variance_id_gammaMeasure_meanMatch (by norm_num) hd⟩, fun yBar hy ↦ ?_⟩
  intro μ₀ s₀
  have hμ₀ : 0 < μ₀ := mul_pos (by norm_num) hy
  have hs₀ : 0 < s₀ := mul_pos (by norm_num) hμ₀
  refine ⟨?_, ?_, isProbabilityMeasure_gammaMeasure_meanStd hμ₀ hs₀,
    integral_id_gammaMeasure_meanStd hμ₀ hs₀, variance_id_gammaMeasure_meanStd hμ₀ hs₀⟩
  · rw [gammaMeanStdShape_def]; dsimp [s₀]; field_simp [hμ₀.ne']; norm_num
  · rw [gammaMeanStdRate_def]; dsimp [s₀, μ₀]; field_simp [hy.ne']; norm_num

end Witnesses

end ProbabilityTheory
