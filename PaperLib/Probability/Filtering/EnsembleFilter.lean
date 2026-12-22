module

public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real

/-!
# Bayesian Tempering Schedules, Ensemble Square Root Filters, and Effective Sample Size

Foundational theory for nonlinear Bayesian ensemble data assimilation:
1. **Gaussian observation mismatches, likelihoods, and tempering schedules**: Mahalanobis losses
   `obsQuadraticForm`, Gaussian likelihoods `gaussianObsLikelihood`, $T$-step schedules
   `IsTemperingSchedule` and `uniformTemperingSchedule`, bridge densities
   `artificialMeasureDensity`, and transition factors `intermediateLikelihoodFactor`.
2. **Ensemble moments, covariance inflation, and rejuvenation**: empirical means `ensembleMean`,
   centered covariances `centeredEnsembleCov`, anomalies `ensembleAnomalyMatrix`, Bessel-corrected
   covariances `ensembleCovarianceMatrix`, multiplicative inflation `inflateEnsemble`, and subspace
   rejuvenation `rejuvenationPerturbationMatrix` and `rejuvenateEnsemble`.
3. **Tempered Ensemble Square Root Filters (ESRF) and Kong's Effective Sample Size (ESS)**:
   precision matrices `esrfPrecisionMatrix`, unbiased square roots `IsUnbiasedEnsembleSquareRoot`,
   Kalman–Woodbury identities, ESRF updates `esrfWeights`, `esrfFilterCoeffs`, and
   `esrfAnalysisEnsemble`, importance weights `normalizeWeights` valued in finite probability
   distributions `IsProbDist` (reused from `PaperLib.Probability.ProbabilityMassFunction.Basic`),
   Kong's ESS `effectiveSampleSize`, and ESS triggers `IsESSTriggered`.

## Main declarations
* `ProbabilityTheory.obsQuadraticForm`, `ProbabilityTheory.gaussianObsLikelihood`,
  `ProbabilityTheory.IsTemperingSchedule`, `ProbabilityTheory.uniformTemperingSchedule`,
  `ProbabilityTheory.artificialMeasureDensity`, `ProbabilityTheory.intermediateLikelihoodFactor`.
* `ProbabilityTheory.ensembleMean`, `ProbabilityTheory.centeredEnsembleCov`,
  `ProbabilityTheory.ensembleAnomalyMatrix`, `ProbabilityTheory.ensembleCovarianceMatrix`,
  `ProbabilityTheory.ensembleCovarianceMatrix_eq_div_mul_centeredEnsembleCov`,
  `ProbabilityTheory.inflateEnsemble`, `ProbabilityTheory.rejuvenationPerturbationMatrix`,
  `ProbabilityTheory.rejuvenateEnsemble`,
  `ProbabilityTheory.rejuvenationPerturbationMatrix_mul_transpose_eq_sq_smul_cov`.
* `ProbabilityTheory.esrfPrecisionMatrix`, `ProbabilityTheory.IsUnbiasedEnsembleSquareRoot`,
  `ProbabilityTheory.exists_isUnbiasedEnsembleSquareRoot_esrfPrecisionMatrix_fin_two`,
  `ProbabilityTheory.kalman_woodbury_ensemble_precision_identity`,
  `ProbabilityTheory.kalman_posterior_covariance_eq_sub_gain_mul`, `ProbabilityTheory.esrfWeights`,
  `ProbabilityTheory.esrfFilterCoeffs`, `ProbabilityTheory.esrfAnalysisEnsemble`,
  `ProbabilityTheory.ensembleCovarianceMatrix_esrfAnalysisEnsemble_kalman_identity`.
* `ProbabilityTheory.normalizeWeights`, `ProbabilityTheory.isProbDist_normalizeWeights`,
  `ProbabilityTheory.effectiveSampleSize`, `ProbabilityTheory.IsESSTriggered`,
  `ProbabilityTheory.IsProbDist.one_le_effectiveSampleSize`,
  `ProbabilityTheory.IsProbDist.effectiveSampleSize_le_card`.

## References

* Anant Joshi, Amirhossein Taghvaei, Prashant G. Mehta, Sean P. Meyn, *Controlled Interacting
  Particle Algorithms for Simulation-based Reinforcement Learning*, arXiv:2107.01244 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Bayesian observation likelihoods and tempering schedules -/
section BayesianFilteringAndTempering

variable {Z ny : Type*}

/-- Quadratic Mahalanobis mismatch $\frac{1}{2}\langle H(z) - y, R^{-1}(H(z) - y)\rangle$. -/
noncomputable def obsQuadraticForm [Fintype ny] (Rinv : Matrix ny ny ℝ) (H : Z → ny → ℝ)
    (y : ny → ℝ) (z : Z) : ℝ := (1 / 2 : ℝ) * dotProduct (H z - y) (Rinv.mulVec (H z - y))

/-- Definitional unfolding of `obsQuadraticForm Rinv H y`. -/
lemma obsQuadraticForm_def [Fintype ny] (Rinv : Matrix ny ny ℝ) (H : Z → ny → ℝ) (y : ny → ℝ) :
    obsQuadraticForm Rinv H y =
      fun z ↦ (1 / 2 : ℝ) * dotProduct (H z - y) (Rinv.mulVec (H z - y)) := rfl

/-- Pointwise evaluation of `obsQuadraticForm Rinv H y z`. -/
@[simp, grind =] lemma obsQuadraticForm_apply [Fintype ny] (Rinv : Matrix ny ny ℝ) (H : Z → ny → ℝ)
    (y : ny → ℝ) (z : Z) :
    obsQuadraticForm Rinv H y z = (1 / 2 : ℝ) * dotProduct (H z - y) (Rinv.mulVec (H z - y)) := rfl

/-- Unnormalized Gaussian observation likelihood $\exp(-\mathcal{J}_{R^{-1}}(H, y, z))$. -/
noncomputable def gaussianObsLikelihood [Fintype ny] (Rinv : Matrix ny ny ℝ) (H : Z → ny → ℝ)
    (y : ny → ℝ) (z : Z) : ℝ := Real.exp (-obsQuadraticForm Rinv H y z)

/-- Definitional unfolding of `gaussianObsLikelihood Rinv H y`. -/
lemma gaussianObsLikelihood_def [Fintype ny] (Rinv : Matrix ny ny ℝ) (H : Z → ny → ℝ)
    (y : ny → ℝ) :
    gaussianObsLikelihood Rinv H y = fun z ↦ Real.exp (-obsQuadraticForm Rinv H y z) := rfl

/-- Pointwise evaluation of `gaussianObsLikelihood Rinv H y z`. -/
@[simp, grind =] lemma gaussianObsLikelihood_apply [Fintype ny] (Rinv : Matrix ny ny ℝ)
    (H : Z → ny → ℝ) (y : ny → ℝ) (z : Z) :
    gaussianObsLikelihood Rinv H y z = Real.exp (-obsQuadraticForm Rinv H y z) := rfl

/-- Nonnegativity of `obsQuadraticForm Rinv H y z` when $R^{-1}$ is positive semidefinite. -/
theorem obsQuadraticForm_nonneg [Fintype ny] {Rinv : Matrix ny ny ℝ} (hR : Rinv.PosSemidef)
    (H : Z → ny → ℝ) (y : ny → ℝ) (z : Z) : 0 ≤ obsQuadraticForm Rinv H y z :=
  mul_nonneg (by positivity) (by simpa using hR.dotProduct_mulVec_nonneg (H z - y))

/-- Strict positivity of the unnormalized Gaussian observation likelihood for every $z \in Z$. -/
theorem gaussianObsLikelihood_pos [Fintype ny] (Rinv : Matrix ny ny ℝ) (H : Z → ny → ℝ)
    (y : ny → ℝ) (z : Z) : 0 < gaussianObsLikelihood Rinv H y z := Real.exp_pos _

/-- Upper bound $L_{R^{-1}}(H, y, z) \le 1$ when $R^{-1}$ is positive semidefinite. -/
theorem gaussianObsLikelihood_le_one [Fintype ny] {Rinv : Matrix ny ny ℝ} (hR : Rinv.PosSemidef)
    (H : Z → ny → ℝ) (y : ny → ℝ) (z : Z) : gaussianObsLikelihood Rinv H y z ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (obsQuadraticForm_nonneg hR H y z))

/-- $T$-step tempering schedule: $\tau_0 = 0$, $\tau_T = 1$, and $\tau$ strictly increasing. -/
def IsTemperingSchedule (T : ℕ) (τ : Fin (T + 1) → ℝ) : Prop :=
  τ 0 = 0 ∧ τ (Fin.last T) = 1 ∧ StrictMono τ

/-- Definitional characterization of `IsTemperingSchedule T τ`. -/
@[simp, grind =] lemma isTemperingSchedule_iff (T : ℕ) (τ : Fin (T + 1) → ℝ) :
    IsTemperingSchedule T τ ↔ τ 0 = 0 ∧ τ (Fin.last T) = 1 ∧ StrictMono τ := Iff.rfl

/-- Uniform $T$-step tempering sequence $\tau_r = r / T$ for $r \in \mathrm{Fin}(T + 1)$. -/
noncomputable def uniformTemperingSchedule (T : ℕ) (r : Fin (T + 1)) : ℝ := (r.val : ℝ) / (T : ℝ)

/-- Definitional unfolding of `uniformTemperingSchedule T`. -/
lemma uniformTemperingSchedule_def (T : ℕ) :
    uniformTemperingSchedule T = fun r : Fin (T + 1) ↦ (r.val : ℝ) / (T : ℝ) := rfl

/-- Pointwise evaluation of `uniformTemperingSchedule T r`. -/
@[simp, grind =] lemma uniformTemperingSchedule_apply (T : ℕ) (r : Fin (T + 1)) :
    uniformTemperingSchedule T r = (r.val : ℝ) / (T : ℝ) := rfl

/-- For every $T \ge 1$, `uniformTemperingSchedule T` satisfies `IsTemperingSchedule T`. -/
theorem isTemperingSchedule_uniformTemperingSchedule {T : ℕ} (hT : 0 < T) :
    IsTemperingSchedule T (uniformTemperingSchedule T) := by
  have hTPos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  refine ⟨by simp, by simp [div_self hTPos.ne'], fun i j hij ↦ ?_⟩
  simpa using div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hTPos

/-- For every $T \in \mathbb{N}$, the constant zero sequence is not a $T$-step schedule. -/
theorem not_isTemperingSchedule_zero (T : ℕ) : ¬ IsTemperingSchedule T 0 :=
  fun h ↦ one_ne_zero h.2.1.symm

/-- Existence of a $T$-step tempering schedule for every $T \ge 1$. -/
theorem exists_isTemperingSchedule {T : ℕ} (hT : 0 < T) :
    ∃ τ : Fin (T + 1) → ℝ, IsTemperingSchedule T τ :=
  ⟨uniformTemperingSchedule T, isTemperingSchedule_uniformTemperingSchedule hT⟩

/-- Existence of a non-schedule sequence for every $T \in \mathbb{N}$. -/
theorem exists_not_isTemperingSchedule (T : ℕ) :
    ∃ τ : Fin (T + 1) → ℝ, ¬ IsTemperingSchedule T τ := ⟨0, not_isTemperingSchedule_zero T⟩

/-- Artificial intermediate measure density $\mu_\tau(z) = L(z)^\tau\,p_0(z)$. -/
noncomputable def artificialMeasureDensity (prior likelihood : Z → ℝ) (τ : ℝ) (z : Z) : ℝ :=
  (likelihood z) ^ τ * prior z

/-- Definitional unfolding of `artificialMeasureDensity prior likelihood τ`. -/
lemma artificialMeasureDensity_def (prior likelihood : Z → ℝ) (τ : ℝ) :
    artificialMeasureDensity prior likelihood τ = fun z ↦ (likelihood z) ^ τ * prior z := rfl

/-- Pointwise evaluation of `artificialMeasureDensity prior likelihood τ z`. -/
@[simp, grind =] lemma artificialMeasureDensity_apply (prior likelihood : Z → ℝ) (τ : ℝ) (z : Z) :
    artificialMeasureDensity prior likelihood τ z = (likelihood z) ^ τ * prior z := rfl

/-- Incremental transition factor $L(z)^{\tau_{\mathrm{curr}} - \tau_{\mathrm{prev}}}$. -/
noncomputable def intermediateLikelihoodFactor (likelihood : Z → ℝ) (τPrev τCurr : ℝ) (z : Z) : ℝ :=
  (likelihood z) ^ (τCurr - τPrev)

/-- Definitional unfolding of `intermediateLikelihoodFactor likelihood τPrev τCurr`. -/
lemma intermediateLikelihoodFactor_def (likelihood : Z → ℝ) (τPrev τCurr : ℝ) :
    intermediateLikelihoodFactor likelihood τPrev τCurr =
      fun z ↦ (likelihood z) ^ (τCurr - τPrev) := rfl

/-- Pointwise evaluation of `intermediateLikelihoodFactor likelihood τPrev τCurr z`. -/
@[simp, grind =] lemma intermediateLikelihoodFactor_apply (likelihood : Z → ℝ) (τPrev τCurr : ℝ)
    (z : Z) :
    intermediateLikelihoodFactor likelihood τPrev τCurr z = (likelihood z) ^ (τCurr - τPrev) := rfl

/-- At $\tau = 0$, the tempered bridge density equals the prior density $p_0(z)$. -/
theorem artificialMeasureDensity_zero (prior likelihood : Z → ℝ) (z : Z) :
    artificialMeasureDensity prior likelihood 0 z = prior z := by simp

/-- At $\tau = 1$, the tempered bridge density equals the unnormalized posterior $L(z) p_0(z)$. -/
theorem artificialMeasureDensity_one (prior likelihood : Z → ℝ) (z : Z) :
    artificialMeasureDensity prior likelihood 1 z = likelihood z * prior z := by simp

/-- Initial boundary identity $\mu_{\tau_0}(z) = p_0(z)$ along a $T$-step tempering schedule. -/
theorem artificialMeasureDensity_schedule_zero {T : ℕ} {τ : Fin (T + 1) → ℝ}
    (hτ : IsTemperingSchedule T τ) (prior likelihood : Z → ℝ) (z : Z) :
    artificialMeasureDensity prior likelihood (τ 0) z = prior z := by simp [hτ.1]

/-- Terminal boundary identity $\mu_{\tau_T}(z) = L(z)\,p_0(z)$ along a $T$-step schedule. -/
theorem artificialMeasureDensity_schedule_last {T : ℕ} {τ : Fin (T + 1) → ℝ}
    (hτ : IsTemperingSchedule T τ) (prior likelihood : Z → ℝ) (z : Z) :
    artificialMeasureDensity prior likelihood (τ (Fin.last T)) z = likelihood z * prior z := by
  simp [hτ.2.1]

/-- Single-step multiplicative recursion for the tempered bridge density whenever $L(z) > 0$. -/
theorem artificialMeasureDensity_step (prior likelihood : Z → ℝ) (τPrev τCurr : ℝ) {z : Z}
    (hL : 0 < likelihood z) :
    artificialMeasureDensity prior likelihood τCurr z =
      intermediateLikelihoodFactor likelihood τPrev τCurr z *
        artificialMeasureDensity prior likelihood τPrev z := by
  rw [artificialMeasureDensity_apply, artificialMeasureDensity_apply,
    intermediateLikelihoodFactor_apply, ← mul_assoc, ← Real.rpow_add hL, sub_add_cancel]

/-- Telescoping product of incremental transition factors across $T$ steps when $L(z) > 0$. -/
theorem prod_intermediateLikelihoodFactor_eq_rpow_sub (likelihood : Z → ℝ) {T : ℕ}
    (τ : Fin (T + 1) → ℝ) {z : Z} (hL : 0 < likelihood z) :
    (∏ r : Fin T, intermediateLikelihoodFactor likelihood (τ r.castSucc) (τ r.succ) z) =
      (likelihood z) ^ (τ (Fin.last T) - τ 0) := by
  induction T with
  | zero => simp [Fin.last]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    have hIh := ih (fun i ↦ τ i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hIh
    rw [hIh, intermediateLikelihoodFactor_apply, ← Real.rpow_add hL, Fin.succ_last]; congr 1; ring

/-- Along a $T$-step schedule, the transition product times the prior equals $L(z) p_0(z)$. -/
theorem prod_intermediateLikelihoodFactor_mul_prior (prior likelihood : Z → ℝ) {T : ℕ}
    {τ : Fin (T + 1) → ℝ} (hτ : IsTemperingSchedule T τ) {z : Z} (hL : 0 < likelihood z) :
    (∏ r : Fin T, intermediateLikelihoodFactor likelihood (τ r.castSucc) (τ r.succ) z) * prior z =
      likelihood z * prior z := by
  rw [prod_intermediateLikelihoodFactor_eq_rpow_sub likelihood τ hL, hτ.2.1, hτ.1, sub_zero,
    Real.rpow_one]

/-- Two-step real power splitting identity $L^\alpha\,L^{1 - \alpha} = L$ for $L > 0$. -/
theorem rpow_mul_rpow_one_sub {L : ℝ} (hL : 0 < L) (α : ℝ) : L ^ α * L ^ (1 - α) = L := by
  rw [← Real.rpow_add hL, add_sub_cancel, Real.rpow_one]

/-- Two-step Gaussian likelihood splitting identity across $\alpha$ and $1 - \alpha$. -/
theorem exp_neg_mul_obsQuadraticForm_mul_one_sub [Fintype ny] (Rinv : Matrix ny ny ℝ)
    (H : Z → ny → ℝ) (y : ny → ℝ) (z : Z) (α : ℝ) :
    Real.exp (-α * obsQuadraticForm Rinv H y z) *
        Real.exp (-(1 - α) * obsQuadraticForm Rinv H y z) =
      gaussianObsLikelihood Rinv H y z := by
  rw [gaussianObsLikelihood_apply, ← Real.exp_add]; congr 1; ring

end BayesianFilteringAndTempering
/-! ### Ensemble moments, covariance inflation, and particle rejuvenation -/
section EnsembleMomentsInflationAndRejuvenation

open scoped Matrix

variable {N : ℕ} {ι : Type*}

private lemma cast_sub_one_pos (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma cast_sub_one_ne_zero (hN : 2 ≤ N) : (N : ℝ) - 1 ≠ 0 := (cast_sub_one_pos hN).ne'

/-- Empirical ensemble mean $\bar{z}(x) = N^{-1} \sum_{i \in \mathrm{Fin}(N)} z_i(x)$. -/
noncomputable def ensembleMean (z : Fin N → ι → ℝ) (x : ι) : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, z i x

/-- Definitional unfolding of `ensembleMean z`. -/
lemma ensembleMean_def (z : Fin N → ι → ℝ) :
    ensembleMean z = fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, z i x := rfl

/-- Pointwise evaluation of `ensembleMean z x`. -/
@[simp, grind =] lemma ensembleMean_apply (z : Fin N → ι → ℝ) (x : ι) :
    ensembleMean z x = (N : ℝ)⁻¹ * ∑ i : Fin N, z i x := rfl

/-- Centered $N^{-1}$-normalized empirical ensemble covariance matrix $\widehat{\Sigma}_z$. -/
noncomputable def centeredEnsembleCov (z : Fin N → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun x y ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (z i x - ensembleMean z x) *
    (z i y - ensembleMean z y)

/-- Definitional unfolding of `centeredEnsembleCov z`. -/
lemma centeredEnsembleCov_def (z : Fin N → ι → ℝ) :
    centeredEnsembleCov z = Matrix.of fun x y ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
      (z i x - ensembleMean z x) * (z i y - ensembleMean z y) := rfl

/-- Entry `(x, y)` of `centeredEnsembleCov z`. -/
@[simp, grind =] lemma centeredEnsembleCov_apply (z : Fin N → ι → ℝ) (x y : ι) :
    centeredEnsembleCov z x y =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (z i x - ensembleMean z x) * (z i y - ensembleMean z y) := rfl

/-- Ensemble anomaly matrix $A(z)_{x, i} = z_i(x) - \bar{z}(x)$ centered around `ensembleMean z`. -/
noncomputable def ensembleAnomalyMatrix (z : Fin N → ι → ℝ) : Matrix ι (Fin N) ℝ :=
  Matrix.of fun x i ↦ z i x - ensembleMean z x

/-- Definitional unfolding of `ensembleAnomalyMatrix z`. -/
lemma ensembleAnomalyMatrix_def (z : Fin N → ι → ℝ) :
    ensembleAnomalyMatrix z = Matrix.of fun x i ↦ z i x - ensembleMean z x := rfl

/-- Entry `(x, i)` of `ensembleAnomalyMatrix z`. -/
@[simp, grind =] lemma ensembleAnomalyMatrix_apply (z : Fin N → ι → ℝ) (x : ι) (i : Fin N) :
    ensembleAnomalyMatrix z x i = z i x - ensembleMean z x := rfl

/-- Bessel-corrected sample covariance matrix $P(z) = \frac{1}{N - 1} A(z) A(z)^\top$. -/
noncomputable def ensembleCovarianceMatrix (z : Fin N → ι → ℝ) : Matrix ι ι ℝ :=
  ((N : ℝ) - 1)⁻¹ • (ensembleAnomalyMatrix z * (ensembleAnomalyMatrix z)ᵀ)

/-- Definitional unfolding of `ensembleCovarianceMatrix z`. -/
lemma ensembleCovarianceMatrix_def (z : Fin N → ι → ℝ) :
    ensembleCovarianceMatrix z =
      ((N : ℝ) - 1)⁻¹ • (ensembleAnomalyMatrix z * (ensembleAnomalyMatrix z)ᵀ) := rfl

/-- Entry `(x, y)` of `ensembleCovarianceMatrix z`. -/
@[simp, grind =] lemma ensembleCovarianceMatrix_apply (z : Fin N → ι → ℝ) (x y : ι) :
    ensembleCovarianceMatrix z x y = ((N : ℝ) - 1)⁻¹ *
      ∑ i : Fin N, (z i x - ensembleMean z x) * (z i y - ensembleMean z y) := by
  simp [ensembleCovarianceMatrix, Matrix.mul_apply]

private lemma anomaly_mul_transpose_eq_smul_centeredEnsembleCov (hN : 0 < N) (z : Fin N → ι → ℝ) :
    ensembleAnomalyMatrix z * (ensembleAnomalyMatrix z)ᵀ = (N : ℝ) • centeredEnsembleCov z := by
  have hNNe : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext x y; simp [Matrix.mul_apply, mul_inv_cancel_left₀ hNNe]

/-- Cleared-denominator covariance identity $(N - 1) P(z) = A(z) A(z)^\top$ for $N \ge 2$. -/
theorem smul_ensembleCovarianceMatrix_eq_mul_transpose (hN : 2 ≤ N) (z : Fin N → ι → ℝ) :
    ((N : ℝ) - 1) • ensembleCovarianceMatrix z =
      ensembleAnomalyMatrix z * (ensembleAnomalyMatrix z)ᵀ := by
  rw [ensembleCovarianceMatrix_def, smul_inv_smul₀ (cast_sub_one_ne_zero hN)]

/-- Bessel-correction scaling identity $(N - 1) P(z) = N \widehat{\Sigma}_z$ for $N \ge 2$. -/
theorem smul_ensembleCovarianceMatrix_eq_smul_centeredEnsembleCov (hN : 2 ≤ N)
    (z : Fin N → ι → ℝ) :
    ((N : ℝ) - 1) • ensembleCovarianceMatrix z = (N : ℝ) • centeredEnsembleCov z := by
  rw [smul_ensembleCovarianceMatrix_eq_mul_transpose hN z,
    anomaly_mul_transpose_eq_smul_centeredEnsembleCov (by omega : 0 < N) z]

/-- Normalized Bessel relation $P(z) = \frac{N}{N - 1} \widehat{\Sigma}_z$ for $N \ge 2$. -/
theorem ensembleCovarianceMatrix_eq_div_mul_centeredEnsembleCov (hN : 2 ≤ N) (z : Fin N → ι → ℝ) :
    ensembleCovarianceMatrix z = ((N : ℝ) / ((N : ℝ) - 1)) • centeredEnsembleCov z := by
  rw [← inv_smul_smul₀ (cast_sub_one_ne_zero hN) (ensembleCovarianceMatrix z),
    smul_ensembleCovarianceMatrix_eq_smul_centeredEnsembleCov hN z, smul_smul, inv_mul_eq_div]

/-- Symmetry of `centeredEnsembleCov z`. -/
theorem isSymm_centeredEnsembleCov (z : Fin N → ι → ℝ) : (centeredEnsembleCov z).IsSymm := by
  ext x y; simp [mul_comm]

/-- Symmetry of `ensembleCovarianceMatrix z`. -/
theorem isSymm_ensembleCovarianceMatrix (z : Fin N → ι → ℝ) :
    (ensembleCovarianceMatrix z).IsSymm := by
  rw [ensembleCovarianceMatrix_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Positive semidefiniteness of `centeredEnsembleCov z` over a finite state index type $\iota$. -/
theorem posSemidef_centeredEnsembleCov (z : Fin N → ι → ℝ) :
    (centeredEnsembleCov z).PosSemidef := by
  have hEq : centeredEnsembleCov z =
      (N : ℝ)⁻¹ • (ensembleAnomalyMatrix z * (ensembleAnomalyMatrix z)ᵀ) := by
    ext x y; simp [Matrix.mul_apply]
  rw [hEq]
  have hGram : (ensembleAnomalyMatrix z * (ensembleAnomalyMatrix z)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (ensembleAnomalyMatrix z)
  exact hGram.smul (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Positive semidefiniteness of `ensembleCovarianceMatrix z` for $N \ge 2$ over finite $\iota$. -/
theorem posSemidef_ensembleCovarianceMatrix (hN : 2 ≤ N) (z : Fin N → ι → ℝ) :
    (ensembleCovarianceMatrix z).PosSemidef := by
  rw [ensembleCovarianceMatrix_eq_div_mul_centeredEnsembleCov hN z]
  exact (posSemidef_centeredEnsembleCov z).smul
    (div_nonneg (Nat.cast_nonneg N) (cast_sub_one_pos hN).le)

/-- Nonnegativity of the quadratic form $\langle v, P(z) v \rangle \ge 0$ for $N \ge 2$. -/
theorem dotProduct_ensembleCovarianceMatrix_nonneg [Fintype ι] (hN : 2 ≤ N) (z : Fin N → ι → ℝ)
    (v : ι → ℝ) : 0 ≤ dotProduct v ((ensembleCovarianceMatrix z).mulVec v) := by
  simpa using (posSemidef_ensembleCovarianceMatrix hN z).dotProduct_mulVec_nonneg v

/-- Row-sum centering identity $\sum_{i=1}^N A(z)_{x, i} = 0$ for $N \ge 1$. -/
theorem sum_ensembleAnomalyMatrix_eq_zero (hN : 0 < N) (z : Fin N → ι → ℝ) (x : ι) :
    ∑ i : Fin N, ensembleAnomalyMatrix z x i = 0 := by
  simp only [ensembleAnomalyMatrix_apply, ensembleMean_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul, sub_self]

/-- Matrix-vector centering identity $A(z)\mathbf{1}_N = 0$ for $N \ge 1$. -/
theorem ensembleAnomalyMatrix_mulVec_ones (hN : 0 < N) (z : Fin N → ι → ℝ) :
    (ensembleAnomalyMatrix z).mulVec (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by
  ext x; simpa [Matrix.mulVec, dotProduct] using sum_ensembleAnomalyMatrix_eq_zero hN z x

/-- Multiplicative ensemble inflation $\bar{z}(x) + \gamma(z_i(x) - \bar{z}(x))$. -/
noncomputable def inflateEnsemble (γ : ℝ) (z : Fin N → ι → ℝ) (i : Fin N) (x : ι) : ℝ :=
  ensembleMean z x + γ * (z i x - ensembleMean z x)

/-- Definitional unfolding of `inflateEnsemble γ z`. -/
lemma inflateEnsemble_def (γ : ℝ) (z : Fin N → ι → ℝ) :
    inflateEnsemble γ z = fun i x ↦ ensembleMean z x + γ * (z i x - ensembleMean z x) := rfl

/-- Pointwise evaluation of `inflateEnsemble γ z i x`. -/
@[simp, grind =] lemma inflateEnsemble_apply (γ : ℝ) (z : Fin N → ι → ℝ) (i : Fin N) (x : ι) :
    inflateEnsemble γ z i x = ensembleMean z x + γ * (z i x - ensembleMean z x) := rfl

/-- Mean invariance `ensembleMean (inflateEnsemble γ z) = ensembleMean z` for $N \ge 1$. -/
theorem ensembleMean_inflateEnsemble (hN : 0 < N) (γ : ℝ) (z : Fin N → ι → ℝ) :
    ensembleMean (inflateEnsemble γ z) = ensembleMean z := by
  ext x
  have hsum : ∑ i : Fin N, (z i x - ensembleMean z x) = 0 :=
    sum_ensembleAnomalyMatrix_eq_zero hN z x
  rw [ensembleMean_apply]
  simp only [inflateEnsemble_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- Linear anomaly scaling $A(\mathrm{Infl}_\gamma(z)) = \gamma A(z)$ for $N \ge 1$. -/
theorem ensembleAnomalyMatrix_inflateEnsemble (hN : 0 < N) (γ : ℝ) (z : Fin N → ι → ℝ) :
    ensembleAnomalyMatrix (inflateEnsemble γ z) = γ • ensembleAnomalyMatrix z := by
  ext x i
  rw [ensembleAnomalyMatrix_apply, ensembleMean_inflateEnsemble hN γ z, inflateEnsemble_apply,
    Matrix.smul_apply, smul_eq_mul, ensembleAnomalyMatrix_apply]; ring

/-- Quadratic sample-covariance scaling $P(\mathrm{Infl}_\gamma(z)) = \gamma^2 P(z)$ ($N \ge 1$). -/
theorem ensembleCovarianceMatrix_inflateEnsemble (hN : 0 < N) (γ : ℝ) (z : Fin N → ι → ℝ) :
    ensembleCovarianceMatrix (inflateEnsemble γ z) = (γ ^ 2) • ensembleCovarianceMatrix z := by
  rw [ensembleCovarianceMatrix_def, ensembleCovarianceMatrix_def,
    ensembleAnomalyMatrix_inflateEnsemble hN γ z, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]; congr 1; ring

/-- Strict directional variance growth under multiplicative inflation ($N \ge 1$, $\gamma > 1$). -/
theorem lt_dotProduct_ensembleCovarianceMatrix_inflateEnsemble [Fintype ι] (hN : 0 < N) {γ : ℝ}
    (hγ : 1 < γ) (z : Fin N → ι → ℝ) {v : ι → ℝ}
    (hv : 0 < dotProduct v ((ensembleCovarianceMatrix z).mulVec v)) :
    dotProduct v ((ensembleCovarianceMatrix z).mulVec v) <
      dotProduct v ((ensembleCovarianceMatrix (inflateEnsemble γ z)).mulVec v) := by
  rw [ensembleCovarianceMatrix_inflateEnsemble hN γ z, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  exact lt_mul_of_one_lt_left hv (one_lt_pow₀ hγ two_ne_zero)

/-- Rejuvenation perturbation matrix $E(\tau, z^f, \xi) = \frac{\tau}{\sqrt{N - 1}} A(z^f)\xi$. -/
noncomputable def rejuvenationPerturbationMatrix (τ : ℝ) (zf : Fin N → ι → ℝ)
    (ξ : Matrix (Fin N) (Fin N) ℝ) : Matrix ι (Fin N) ℝ :=
  (τ / Real.sqrt ((N : ℝ) - 1)) • (ensembleAnomalyMatrix zf * ξ)

/-- Definitional unfolding of `rejuvenationPerturbationMatrix τ zf ξ`. -/
lemma rejuvenationPerturbationMatrix_def (τ : ℝ) (zf : Fin N → ι → ℝ)
    (ξ : Matrix (Fin N) (Fin N) ℝ) :
    rejuvenationPerturbationMatrix τ zf ξ =
      (τ / Real.sqrt ((N : ℝ) - 1)) • (ensembleAnomalyMatrix zf * ξ) := rfl

/-- Entry `(x, j)` of `rejuvenationPerturbationMatrix τ zf ξ`. -/
@[simp, grind =] lemma rejuvenationPerturbationMatrix_apply (τ : ℝ) (zf : Fin N → ι → ℝ)
    (ξ : Matrix (Fin N) (Fin N) ℝ) (x : ι) (j : Fin N) :
    rejuvenationPerturbationMatrix τ zf ξ x j =
      (τ / Real.sqrt ((N : ℝ) - 1)) * ∑ i : Fin N, (zf i x - ensembleMean zf x) * ξ i j := by
  simp [rejuvenationPerturbationMatrix, Matrix.mul_apply]

/-- Particle rejuvenation update $z_j^a(x) + E(\tau, z^f, \xi)_{x, j}$. -/
noncomputable def rejuvenateEnsemble (τ : ℝ) (za zf : Fin N → ι → ℝ)
    (ξ : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) (x : ι) : ℝ :=
  za j x + rejuvenationPerturbationMatrix τ zf ξ x j

/-- Definitional unfolding of `rejuvenateEnsemble τ za zf ξ`. -/
lemma rejuvenateEnsemble_def (τ : ℝ) (za zf : Fin N → ι → ℝ) (ξ : Matrix (Fin N) (Fin N) ℝ) :
    rejuvenateEnsemble τ za zf ξ =
      fun j x ↦ za j x + rejuvenationPerturbationMatrix τ zf ξ x j := rfl

/-- Pointwise evaluation of `rejuvenateEnsemble τ za zf ξ j x`. -/
@[simp, grind =] lemma rejuvenateEnsemble_apply (τ : ℝ) (za zf : Fin N → ι → ℝ)
    (ξ : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) (x : ι) :
    rejuvenateEnsemble τ za zf ξ j x = za j x +
      (τ / Real.sqrt ((N : ℝ) - 1)) * ∑ i : Fin N, (zf i x - ensembleMean zf x) * ξ i j := by
  rw [rejuvenateEnsemble, rejuvenationPerturbationMatrix_apply]

/-- Cleared-denominator scaling $\sqrt{N - 1}\,E(\tau, z^f, \xi) = \tau A(z^f)\xi$ for $N \ge 2$. -/
theorem sqrt_smul_rejuvenationPerturbationMatrix (hN : 2 ≤ N) (τ : ℝ) (zf : Fin N → ι → ℝ)
    (ξ : Matrix (Fin N) (Fin N) ℝ) :
    Real.sqrt ((N : ℝ) - 1) • rejuvenationPerturbationMatrix τ zf ξ =
      τ • (ensembleAnomalyMatrix zf * ξ) := by
  rw [rejuvenationPerturbationMatrix_def, smul_smul,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (cast_sub_one_pos hN)).ne']

/-- For $N \ge 2$, rejuvenation preserves `ensembleMean` whenever all rows of $\xi$ sum to $0$. -/
theorem ensembleMean_rejuvenateEnsemble_of_row_sum_zero (hN : 2 ≤ N) (τ : ℝ)
    (za zf : Fin N → ι → ℝ) {ξ : Matrix (Fin N) (Fin N) ℝ}
    (hξ : ∀ i : Fin N, ∑ j : Fin N, ξ i j = 0) :
    ensembleMean (rejuvenateEnsemble τ za zf ξ) = ensembleMean za := by
  have hsqrt : Real.sqrt ((N : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr (cast_sub_one_pos hN)).ne'
  have hsum_pert : ∀ x : ι, ∑ j : Fin N, rejuvenationPerturbationMatrix τ zf ξ x j = 0 := by
    intro x; apply mul_left_cancel₀ hsqrt; rw [mul_zero, Finset.mul_sum]
    have h1 : ∀ j : Fin N, Real.sqrt ((N : ℝ) - 1) * rejuvenationPerturbationMatrix τ zf ξ x j =
        τ * ∑ i : Fin N, ensembleAnomalyMatrix zf x i * ξ i j := fun j ↦ by
      simpa [Matrix.mul_apply] using
        congrFun (congrFun (sqrt_smul_rejuvenationPerturbationMatrix hN τ zf ξ) x) j
    simp_rw [h1, ← Finset.mul_sum]; rw [Finset.sum_comm]; simp [← Finset.mul_sum, hξ]
  ext x; rw [ensembleMean_apply, ensembleMean_apply, rejuvenateEnsemble_def]
  simp only [Finset.sum_add_distrib, hsum_pert x, add_zero]

/-- For $N \ge 2$ and row-centered $\xi$, $A(\mathrm{Rej}_\tau(z^a, z^f, \xi)) = A(z^a) + E$. -/
theorem ensembleAnomalyMatrix_rejuvenateEnsemble_of_row_sum_zero (hN : 2 ≤ N) (τ : ℝ)
    (za zf : Fin N → ι → ℝ) {ξ : Matrix (Fin N) (Fin N) ℝ}
    (hξ : ∀ i : Fin N, ∑ j : Fin N, ξ i j = 0) :
    ensembleAnomalyMatrix (rejuvenateEnsemble τ za zf ξ) =
      ensembleAnomalyMatrix za + rejuvenationPerturbationMatrix τ zf ξ := by
  ext x j
  rw [ensembleAnomalyMatrix_apply, ensembleMean_rejuvenateEnsemble_of_row_sum_zero hN τ za zf hξ,
    Matrix.add_apply, ensembleAnomalyMatrix_apply, rejuvenateEnsemble]; ring

/-- For $N \ge 2$, column-constant perturbations produce zero rejuvenation displacement. -/
theorem rejuvenateEnsemble_of_const_col (hN : 2 ≤ N) (τ : ℝ) (za zf : Fin N → ι → ℝ)
    (c : Fin N → ℝ) : rejuvenateEnsemble τ za zf (Matrix.of fun _ j ↦ c j) = za := by
  have hsqrt : Real.sqrt ((N : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr (cast_sub_one_pos hN)).ne'
  have hpert : rejuvenationPerturbationMatrix τ zf (Matrix.of fun _ j ↦ c j) = 0 := by
    have hmul := sqrt_smul_rejuvenationPerturbationMatrix hN τ zf (Matrix.of fun _ j ↦ c j)
    have hrhs : τ • (ensembleAnomalyMatrix zf * Matrix.of fun _ j ↦ c j) =
        (0 : Matrix ι (Fin N) ℝ) := by
      ext x j
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, ← Finset.sum_mul,
        sum_ensembleAnomalyMatrix_eq_zero (by omega : 0 < N) zf x, zero_mul, smul_zero,
        Matrix.zero_apply]
    rw [hrhs] at hmul; exact (smul_eq_zero.mp hmul).resolve_left hsqrt
  ext j x; rw [rejuvenateEnsemble, hpert, Matrix.zero_apply, add_zero]

/-- Orthogonal perturbation covariance $E E^\top = \tau^2 P(z^f)$ when $\xi \xi^\top = I_N$. -/
theorem rejuvenationPerturbationMatrix_mul_transpose_eq_sq_smul_cov (hN : 2 ≤ N) (τ : ℝ)
    (zf : Fin N → ι → ℝ) {ξ : Matrix (Fin N) (Fin N) ℝ} (hξ : ξ * ξᵀ = 1) :
    rejuvenationPerturbationMatrix τ zf ξ * (rejuvenationPerturbationMatrix τ zf ξ)ᵀ =
      (τ ^ 2) • ensembleCovarianceMatrix zf := by
  rw [rejuvenationPerturbationMatrix_def, ensembleCovarianceMatrix_def, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  have hprod : ensembleAnomalyMatrix zf * ξ * (ξᵀ * (ensembleAnomalyMatrix zf)ᵀ) =
      ensembleAnomalyMatrix zf * (ensembleAnomalyMatrix zf)ᵀ := by
    rw [← Matrix.mul_assoc (ensembleAnomalyMatrix zf * ξ),
      Matrix.mul_assoc (ensembleAnomalyMatrix zf), hξ, Matrix.mul_one]
  rw [hprod]; congr 1
  rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (cast_sub_one_pos hN).le, div_eq_mul_inv]

end EnsembleMomentsInflationAndRejuvenation
/-! ### Tempered ESRF precision matrices and Kalman–Woodbury identities -/
section EnsembleSquareRootPrecisionAndWoodbury

open scoped Matrix

/-- Tempered ESRF precision matrix $M(\alpha) = I_N + \frac{1 - \alpha}{N - 1} Y^\top R^{-1} Y$. -/
noncomputable def esrfPrecisionMatrix {N : ℕ} {ny : Type*} [Fintype ny] (α : ℝ)
    (Rinv : Matrix ny ny ℝ) (HA : Matrix ny (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 + ((1 - α) / ((N : ℝ) - 1)) • (HAᵀ * Rinv * HA)

/-- Definitional unfolding of `esrfPrecisionMatrix α Rinv HA`. -/
lemma esrfPrecisionMatrix_def {N : ℕ} {ny : Type*} [Fintype ny] (α : ℝ)
    (Rinv : Matrix ny ny ℝ) (HA : Matrix ny (Fin N) ℝ) :
    esrfPrecisionMatrix α Rinv HA = 1 + ((1 - α) / ((N : ℝ) - 1)) • (HAᵀ * Rinv * HA) := rfl

/-- Entry `(i, j)` of `esrfPrecisionMatrix α Rinv HA`. -/
@[simp, grind =] lemma esrfPrecisionMatrix_apply {N : ℕ} {ny : Type*} [Fintype ny] (α : ℝ)
    (Rinv : Matrix ny ny ℝ) (HA : Matrix ny (Fin N) ℝ) (i j : Fin N) :
    esrfPrecisionMatrix α Rinv HA i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j +
      ((1 - α) / ((N : ℝ) - 1)) * (HAᵀ * Rinv * HA) i j := rfl

/-- Unbiased ensemble square root condition: $S^\top = S$, $M S^2 = I_\kappa$, and unit row sums. -/
def IsUnbiasedEnsembleSquareRoot {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M S : Matrix κ κ ℝ) : Prop := S.IsSymm ∧ M * (S * S) = 1 ∧ ∀ i : κ, ∑ j : κ, S i j = 1

/-- Definitional characterization of `IsUnbiasedEnsembleSquareRoot M S`. -/
@[simp, grind =] lemma isUnbiasedEnsembleSquareRoot_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M S : Matrix κ κ ℝ) : IsUnbiasedEnsembleSquareRoot M S ↔
      S.IsSymm ∧ M * (S * S) = 1 ∧ ∀ i : κ, ∑ j : κ, S i j = 1 := Iff.rfl

/-- Right-to-left inverse identity $S^2 M = I_\kappa$ of an unbiased ensemble square root. -/
theorem IsUnbiasedEnsembleSquareRoot.sq_mul_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M S : Matrix κ κ ℝ} (hS : IsUnbiasedEnsembleSquareRoot M S) : (S * S) * M = 1 :=
  mul_eq_one_comm.mp hS.2.1

/-- Unit column-sum property $\sum_{i \in \kappa} S_{ij} = 1$ of an unbiased square root. -/
theorem IsUnbiasedEnsembleSquareRoot.sum_col_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M S : Matrix κ κ ℝ} (hS : IsUnbiasedEnsembleSquareRoot M S) (j : κ) : ∑ i : κ, S i j = 1 := by
  have hsymm : ∀ i : κ, S i j = S j i := fun i ↦ by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hS.1 j) i
  simp_rw [hsymm]; exact hS.2.2 j

/-- Right eigenvector identity $S \mathbf{1}_\kappa = \mathbf{1}_\kappa$ of an unbiased root. -/
theorem IsUnbiasedEnsembleSquareRoot.mulVec_ones {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M S : Matrix κ κ ℝ} (hS : IsUnbiasedEnsembleSquareRoot M S) :
    S.mulVec (fun _ : κ ↦ (1 : ℝ)) = fun _ : κ ↦ (1 : ℝ) := by
  ext i; simp [Matrix.mulVec, dotProduct, hS.2.2 i]

/-- Left eigenvector identity $\mathbf{1}_\kappa^\top S = \mathbf{1}_\kappa^\top$. -/
theorem IsUnbiasedEnsembleSquareRoot.vecMul_ones {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M S : Matrix κ κ ℝ} (hS : IsUnbiasedEnsembleSquareRoot M S) :
    S.vecMul (fun _ : κ ↦ (1 : ℝ)) = fun _ : κ ↦ (1 : ℝ) := by
  ext j; simp [Matrix.vecMul, dotProduct, hS.sum_col_eq_one j]

/-- The identity matrix $I_\kappa$ is an unbiased ensemble square root relative to $I_\kappa$. -/
theorem isUnbiasedEnsembleSquareRoot_one (κ : Type*) [Fintype κ] [DecidableEq κ] :
    IsUnbiasedEnsembleSquareRoot (1 : Matrix κ κ ℝ) 1 :=
  ⟨Matrix.isSymm_one, by simp, fun i ↦ by simp [Matrix.one_apply]⟩

/-- Over any nonempty finite index type $\kappa$, the zero matrix is not an unbiased square root. -/
theorem not_isUnbiasedEnsembleSquareRoot_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (M : Matrix κ κ ℝ) : ¬ IsUnbiasedEnsembleSquareRoot M 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›; intro h; simpa using h.2.2 i₀

/-- Coupled non-identity witness on `Fin 2` with centered nonzero anomalies $HA\mathbf{1}_2 = 0$. -/
theorem exists_isUnbiasedEnsembleSquareRoot_esrfPrecisionMatrix_fin_two :
    ∃ (Rinv : Matrix (Fin 1) (Fin 1) ℝ) (HA : Matrix (Fin 1) (Fin 2) ℝ)
      (S : Matrix (Fin 2) (Fin 2) ℝ), HA.mulVec (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 ∧ S ≠ 1 ∧
        S 0 1 ≠ 0 ∧ IsUnbiasedEnsembleSquareRoot (esrfPrecisionMatrix 0 Rinv HA) S := by
  let Rinv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 3 / 2
  let HA : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => -1
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun
    | 0, 0 => 3 / 4 | 0, 1 => 1 / 4 | 1, 0 => 1 / 4 | 1, 1 => 3 / 4
  refine ⟨Rinv, HA, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i; simp [HA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro hS; have := congrFun (congrFun hS 0) 1; norm_num [S] at this
  · norm_num [S]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [esrfPrecisionMatrix_def, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one,
        Fin.sum_univ_two, Fin.isValue, Rinv, HA, S, smul_eq_mul] <;> norm_num
  · intro i; fin_cases i <;> simp [S, Fin.sum_univ_two] <;> norm_num

/-- Over nonempty finite $\kappa$, some matrix fails `IsUnbiasedEnsembleSquareRoot M`. -/
theorem exists_not_isUnbiasedEnsembleSquareRoot {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (M : Matrix κ κ ℝ) : ∃ S : Matrix κ κ ℝ, ¬ IsUnbiasedEnsembleSquareRoot M S :=
  ⟨0, not_isUnbiasedEnsembleSquareRoot_zero M⟩

/-- Cleared-denominator identity for $(N - 1) M(\alpha)$ when $N \ge 2$. -/
theorem smul_esrfPrecisionMatrix {N : ℕ} {ny : Type*} [Fintype ny] (hN : 2 ≤ N) (α : ℝ)
    (Rinv : Matrix ny ny ℝ) (HA : Matrix ny (Fin N) ℝ) :
    ((N : ℝ) - 1) • esrfPrecisionMatrix α Rinv HA =
      ((N : ℝ) - 1) • (1 : Matrix (Fin N) (Fin N) ℝ) + (1 - α) • (HAᵀ * Rinv * HA) := by
  rw [esrfPrecisionMatrix_def, smul_add, smul_smul, mul_div_cancel₀ _ (cast_sub_one_ne_zero hN)]

/-- Symmetry of `esrfPrecisionMatrix α Rinv HA` when $R^{-1}$ is symmetric. -/
theorem isSymm_esrfPrecisionMatrix {N : ℕ} {ny : Type*} [Fintype ny] (α : ℝ)
    {Rinv : Matrix ny ny ℝ} (hR : Rinv.IsSymm) (HA : Matrix ny (Fin N) ℝ) :
    (esrfPrecisionMatrix α Rinv HA).IsSymm := by
  rw [esrfPrecisionMatrix_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hR.eq, Matrix.mul_assoc]

/-- Strict positive definiteness of `esrfPrecisionMatrix` when $\alpha \le 1$ and $N \ge 2$. -/
theorem posDef_esrfPrecisionMatrix {N : ℕ} {ny : Type*} [Fintype ny] {α : ℝ} (hα : α ≤ 1)
    (hN : 2 ≤ N) {Rinv : Matrix ny ny ℝ} (hR : Rinv.PosSemidef) (HA : Matrix ny (Fin N) ℝ) :
    (esrfPrecisionMatrix α Rinv HA).PosDef := by
  rw [esrfPrecisionMatrix_def]
  have hQuad : (HAᵀ * Rinv * HA).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.conjTranspose_mul_mul_same HA
  exact Matrix.PosDef.one.add_posSemidef
    (hQuad.smul (div_nonneg (sub_nonneg.mpr hα) (cast_sub_one_pos hN).le))

/-- Eigenvector identity $M(\alpha)\mathbf{1}_N = \mathbf{1}_N$ when $(H A^f)\mathbf{1}_N = 0$. -/
theorem esrfPrecisionMatrix_mulVec_ones {N : ℕ} {ny : Type*} [Fintype ny] (α : ℝ)
    (Rinv : Matrix ny ny ℝ) {HA : Matrix ny (Fin N) ℝ}
    (hHA : HA.mulVec (fun _ : Fin N ↦ (1 : ℝ)) = 0) :
    (esrfPrecisionMatrix α Rinv HA).mulVec (fun _ : Fin N ↦ (1 : ℝ)) =
      fun _ : Fin N ↦ (1 : ℝ) := by
  rw [esrfPrecisionMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hHA, Matrix.mulVec_zero, smul_zero, add_zero]

/-- Subspace Kalman–Woodbury identity $P^a(I_{n_z} + H^\top R^{-1} H P^f) = P^f$. -/
theorem kalman_woodbury_ensemble_precision_identity {κ nz ny : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype nz] [Fintype ny] [DecidableEq nz] (c : ℝ) (Af : Matrix nz κ ℝ) (H : Matrix ny nz ℝ)
    (Rinv : Matrix ny ny ℝ) {T : Matrix κ κ ℝ}
    (hTM : T * (1 + c • ((H * Af)ᵀ * Rinv * (H * Af))) = 1) :
    (c • (Af * T * Afᵀ)) * (1 + Hᵀ * Rinv * H * (c • (Af * Afᵀ))) = c • (Af * Afᵀ) := by
  have hComm : Afᵀ * (1 + Hᵀ * Rinv * H * (c • (Af * Afᵀ))) =
      (1 + c • ((H * Af)ᵀ * Rinv * (H * Af))) * Afᵀ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  calc (c • (Af * T * Afᵀ)) * (1 + Hᵀ * Rinv * H * (c • (Af * Afᵀ)))
      = c • (Af * T * (Afᵀ * (1 + Hᵀ * Rinv * H * (c • (Af * Afᵀ))))) := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = c • (Af * (T * (1 + c • ((H * Af)ᵀ * Rinv * (H * Af)))) * Afᵀ) := by
          rw [hComm]; simp only [Matrix.mul_assoc]
    _ = c • (Af * Afᵀ) := by rw [hTM, Matrix.mul_one]

/-- Kalman-gain posterior covariance identity $P^a = P^f - K H P^f$ with $K = P^f H^\top Q$. -/
theorem kalman_posterior_covariance_eq_sub_gain_mul {nz ny : Type*} [Fintype nz] [Fintype ny]
    [DecidableEq nz] [DecidableEq ny] (Pf Pa : Matrix nz nz ℝ) (H : Matrix ny nz ℝ)
    (R Rinv Q : Matrix ny ny ℝ) (hPa : Pa * (1 + Hᵀ * Rinv * H * Pf) = Pf)
    (hR : Rinv * R = 1) (hQ : (H * Pf * Hᵀ + R) * Q = 1) :
    Pa = Pf - (Pf * Hᵀ * Q) * H * Pf := by
  have hRinvQ : Rinv * (H * Pf * Hᵀ) * Q + Q = Rinv := by
    have h1 : Rinv * (H * Pf * Hᵀ) * Q + Rinv * R * Q = Rinv := by
      calc Rinv * (H * Pf * Hᵀ) * Q + Rinv * R * Q
          = Rinv * ((H * Pf * Hᵀ + R) * Q) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Rinv := by rw [hQ, Matrix.mul_one]
    rwa [hR, Matrix.one_mul] at h1
  have hInv : (1 + Hᵀ * Rinv * H * Pf) * (1 - Hᵀ * Q * H * Pf) = 1 := by
    calc (1 + Hᵀ * Rinv * H * Pf) * (1 - Hᵀ * Q * H * Pf)
        = 1 - Hᵀ * Q * H * Pf + Hᵀ * Rinv * H * Pf -
            Hᵀ * (Rinv * (H * Pf * Hᵀ) * Q) * H * Pf := by
            simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_assoc]; abel
      _ = 1 + Hᵀ * Rinv * H * Pf - Hᵀ * (Rinv * (H * Pf * Hᵀ) * Q + Q) * H * Pf := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = 1 := by rw [hRinvQ, add_sub_cancel_right]
  calc Pa
      = Pa * ((1 + Hᵀ * Rinv * H * Pf) * (1 - Hᵀ * Q * H * Pf)) := by rw [hInv, Matrix.mul_one]
    _ = Pf * (1 - Hᵀ * Q * H * Pf) := by rw [← Matrix.mul_assoc, hPa]
    _ = Pf - (Pf * Hᵀ * Q) * H * Pf := by
        simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

end EnsembleSquareRootPrecisionAndWoodbury
/-! ### ESRF linear analysis updates, importance weights, and Effective Sample Size -/
section EnsembleSquareRootAnalysisAndImportance

open scoped Matrix

/-- Tempered ESRF weights $N^{-1} - \frac{1 - \alpha}{N - 1}(S^2 Y^\top R^{-1} \delta)_i$. -/
noncomputable def esrfWeights {N : ℕ} {ny : Type*} [Fintype ny] (α : ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (HA : Matrix ny (Fin N) ℝ) (Rinv : Matrix ny ny ℝ)
    (innovation : ny → ℝ) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ - ((1 - α) / ((N : ℝ) - 1)) * ((S * S * HAᵀ * Rinv).mulVec innovation i)

/-- Definitional unfolding of `esrfWeights α S HA Rinv innovation`. -/
lemma esrfWeights_def {N : ℕ} {ny : Type*} [Fintype ny] (α : ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (HA : Matrix ny (Fin N) ℝ) (Rinv : Matrix ny ny ℝ)
    (innovation : ny → ℝ) :
    esrfWeights α S HA Rinv innovation = fun i ↦ (N : ℝ)⁻¹ - ((1 - α) / ((N : ℝ) - 1)) *
      ((S * S * HAᵀ * Rinv).mulVec innovation i) := rfl

/-- Pointwise evaluation of `esrfWeights α S HA Rinv innovation i`. -/
@[simp, grind =] lemma esrfWeights_apply {N : ℕ} {ny : Type*} [Fintype ny] (α : ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (HA : Matrix ny (Fin N) ℝ) (Rinv : Matrix ny ny ℝ)
    (innovation : ny → ℝ) (i : Fin N) :
    esrfWeights α S HA Rinv innovation i =
      (N : ℝ)⁻¹ - ((1 - α) / ((N : ℝ) - 1)) * ((S * S * HAᵀ * Rinv).mulVec innovation i) := rfl

/-- ESRF filter coefficient matrix $D(\alpha)_{ij} = \hat{w}_i(\alpha) - N^{-1} + S_{ij}$. -/
noncomputable def esrfFilterCoeffs {N : ℕ} {ny : Type*} [Fintype ny] (α : ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (HA : Matrix ny (Fin N) ℝ) (Rinv : Matrix ny ny ℝ)
    (innovation : ny → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ esrfWeights α S HA Rinv innovation i - (N : ℝ)⁻¹ + S i j

/-- Definitional unfolding of `esrfFilterCoeffs α S HA Rinv innovation`. -/
lemma esrfFilterCoeffs_def {N : ℕ} {ny : Type*} [Fintype ny] (α : ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (HA : Matrix ny (Fin N) ℝ) (Rinv : Matrix ny ny ℝ)
    (innovation : ny → ℝ) : esrfFilterCoeffs α S HA Rinv innovation =
      Matrix.of fun i j ↦ esrfWeights α S HA Rinv innovation i - (N : ℝ)⁻¹ + S i j := rfl

/-- Entry `(i, j)` of `esrfFilterCoeffs α S HA Rinv innovation`. -/
@[simp, grind =] lemma esrfFilterCoeffs_apply {N : ℕ} {ny : Type*} [Fintype ny] (α : ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (HA : Matrix ny (Fin N) ℝ) (Rinv : Matrix ny ny ℝ)
    (innovation : ny → ℝ) (i j : Fin N) : esrfFilterCoeffs α S HA Rinv innovation i j =
      esrfWeights α S HA Rinv innovation i - (N : ℝ)⁻¹ + S i j := rfl

/-- Linearly updated ESRF analysis ensemble $z_j^a(x) = \sum_{i=1}^N z_i^f(x)\,D_{ij}$. -/
noncomputable def esrfAnalysisEnsemble {N : ℕ} {ι : Type*} (zf : Fin N → ι → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) (x : ι) : ℝ := ∑ i : Fin N, zf i x * D i j

/-- Definitional unfolding of `esrfAnalysisEnsemble zf D`. -/
lemma esrfAnalysisEnsemble_def {N : ℕ} {ι : Type*} (zf : Fin N → ι → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    esrfAnalysisEnsemble zf D = fun j x ↦ ∑ i : Fin N, zf i x * D i j := rfl

/-- Pointwise evaluation of `esrfAnalysisEnsemble zf D j x`. -/
@[simp, grind =] lemma esrfAnalysisEnsemble_apply {N : ℕ} {ι : Type*} (zf : Fin N → ι → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) (x : ι) :
    esrfAnalysisEnsemble zf D j x = ∑ i : Fin N, zf i x * D i j := rfl

private lemma sum_mulVec_sq_transpose_eq_zero {N : ℕ} {ny : Type*} [Fintype ny]
    {S : Matrix (Fin N) (Fin N) ℝ} (hSCol : ∀ j : Fin N, ∑ i : Fin N, S i j = 1)
    {HA : Matrix ny (Fin N) ℝ} (hHA : HA.mulVec (fun _ : Fin N ↦ (1 : ℝ)) = 0)
    (Rinv : Matrix ny ny ℝ) (innovation : ny → ℝ) :
    ∑ i : Fin N, (S * S * HAᵀ * Rinv).mulVec innovation i = 0 := by
  have hSVec : S.vecMul (fun _ : Fin N ↦ (1 : ℝ)) = fun _ : Fin N ↦ (1 : ℝ) := by
    ext j; simp [Matrix.vecMul, dotProduct, hSCol j]
  have hHAVec : HAᵀ.vecMul (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by rw [Matrix.vecMul_transpose, hHA]
  have hZero : (S * S * HAᵀ * Rinv).vecMul (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      hSVec, hSVec, hHAVec, Matrix.zero_vecMul]
  calc ∑ i : Fin N, (S * S * HAᵀ * Rinv).mulVec innovation i
      = dotProduct (fun _ : Fin N ↦ (1 : ℝ)) ((S * S * HAᵀ * Rinv).mulVec innovation) := by
          simp [dotProduct]
    _ = dotProduct ((S * S * HAᵀ * Rinv).vecMul (fun _ : Fin N ↦ (1 : ℝ))) innovation := by
          rw [Matrix.dotProduct_mulVec]
    _ = 0 := by rw [hZero, zero_dotProduct]

/-- Cleared-denominator identity for $(N - 1)\hat{w}_i(\alpha)$ when $N \ge 2$. -/
theorem mul_esrfWeights {N : ℕ} {ny : Type*} [Fintype ny] (hN : 2 ≤ N) (α : ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (HA : Matrix ny (Fin N) ℝ) (Rinv : Matrix ny ny ℝ)
    (innovation : ny → ℝ) (i : Fin N) :
    ((N : ℝ) - 1) * esrfWeights α S HA Rinv innovation i =
      ((N : ℝ) - 1) * (N : ℝ)⁻¹ - (1 - α) * ((S * S * HAᵀ * Rinv).mulVec innovation i) := by
  rw [esrfWeights_apply, mul_sub, ← mul_assoc, mul_div_cancel₀ _ (cast_sub_one_ne_zero hN)]

/-- Unit sum $\sum_i \hat{w}_i(\alpha) = 1$ under unit column sums and $Y\mathbf{1}_N = 0$. -/
theorem sum_esrfWeights_eq_one {N : ℕ} {ny : Type*} [Fintype ny] (hN : 2 ≤ N) (α : ℝ)
    {S : Matrix (Fin N) (Fin N) ℝ} (hSCol : ∀ j : Fin N, ∑ i : Fin N, S i j = 1)
    {HA : Matrix ny (Fin N) ℝ} (hHA : HA.mulVec (fun _ : Fin N ↦ (1 : ℝ)) = 0)
    (Rinv : Matrix ny ny ℝ) (innovation : ny → ℝ) :
    ∑ i : Fin N, esrfWeights α S HA Rinv innovation i = 1 := by
  have hNNe : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ (cast_sub_one_ne_zero hN)
  rw [Finset.mul_sum, mul_one]
  simp only [mul_esrfWeights hN α S HA Rinv innovation, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_mulVec_sq_transpose_eq_zero hSCol hHA Rinv innovation, mul_zero, sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm (N : ℝ), inv_mul_cancel₀ hNNe, mul_one]

/-- Unit column sums $\sum_i D(\alpha)_{ij} = 1$ under unit column sums and $Y\mathbf{1}_N = 0$. -/
theorem sum_esrfFilterCoeffs_eq_one {N : ℕ} {ny : Type*} [Fintype ny] (hN : 2 ≤ N) (α : ℝ)
    {S : Matrix (Fin N) (Fin N) ℝ} (hSCol : ∀ j : Fin N, ∑ i : Fin N, S i j = 1)
    {HA : Matrix ny (Fin N) ℝ} (hHA : HA.mulVec (fun _ : Fin N ↦ (1 : ℝ)) = 0)
    (Rinv : Matrix ny ny ℝ) (innovation : ny → ℝ) (j : Fin N) :
    ∑ i : Fin N, esrfFilterCoeffs α S HA Rinv innovation i j = 1 := by
  have hNNe : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw := sum_esrfWeights_eq_one hN α hSCol hHA Rinv innovation
  simp only [esrfFilterCoeffs_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, hw, hSCol j,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hNNe,
    sub_self, zero_add]

/-- Analysis mean identity $\bar{z}^a(x) = \sum_i \hat{w}_i(\alpha) z_i^f(x)$ when $N \ge 2$. -/
theorem esrfAnalysisEnsemble_mean_eq_sum_weights {N : ℕ} {ι ny : Type*} [Fintype ny] (hN : 2 ≤ N)
    (α : ℝ) {S : Matrix (Fin N) (Fin N) ℝ} (hSRow : ∀ i : Fin N, ∑ j : Fin N, S i j = 1)
    (HA : Matrix ny (Fin N) ℝ) (Rinv : Matrix ny ny ℝ) (innovation : ny → ℝ)
    (zf : Fin N → ι → ℝ) (x : ι) :
    ensembleMean (esrfAnalysisEnsemble zf (esrfFilterCoeffs α S HA Rinv innovation)) x =
      ∑ i : Fin N, esrfWeights α S HA Rinv innovation i * zf i x := by
  have hNNe : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD : ∀ i j : Fin N, ((N : ℝ) - 1) * esrfFilterCoeffs α S HA Rinv innovation i j =
      ((N : ℝ) - 1) * S i j - (1 - α) * ((S * S * HAᵀ * Rinv).mulVec innovation i) := fun i j ↦ by
    rw [esrfFilterCoeffs_apply, mul_add, mul_sub, mul_esrfWeights hN α S HA Rinv innovation i]; ring
  apply mul_left_cancel₀ (cast_sub_one_ne_zero hN)
  rw [ensembleMean_apply, ← mul_assoc, mul_comm ((N : ℝ) - 1), mul_assoc, Finset.mul_sum]
  simp only [esrfAnalysisEnsemble_apply]; rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  have hsum : (∑ i : Fin N, ((N : ℝ) - 1) *
        ∑ j : Fin N, zf i x * esrfFilterCoeffs α S HA Rinv innovation i j) =
      (N : ℝ) * ∑ i : Fin N,
        (((N : ℝ) - 1) * esrfWeights α S HA Rinv innovation i) * zf i x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : ∑ j : Fin N, ((N : ℝ) - 1) * esrfFilterCoeffs α S HA Rinv innovation i j =
        (N : ℝ) * (((N : ℝ) - 1) * esrfWeights α S HA Rinv innovation i) := by
      simp only [hD i, Finset.sum_sub_distrib, ← Finset.mul_sum, hSRow i, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_esrfWeights hN α S HA Rinv innovation i]; field_simp
    calc ((N : ℝ) - 1) * ∑ j : Fin N, zf i x * esrfFilterCoeffs α S HA Rinv innovation i j
        = zf i x * ∑ j : Fin N, ((N : ℝ) - 1) * esrfFilterCoeffs α S HA Rinv innovation i j := by
            rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((N : ℝ) - 1), mul_assoc, Finset.mul_sum]
      _ = (N : ℝ) * (((N : ℝ) - 1) * esrfWeights α S HA Rinv innovation i * zf i x) := by
            rw [hrow]; ring
  rw [hsum, inv_mul_cancel_left₀ hNNe, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- ESRF innovation update for the empirical analysis mean $\bar{z}^a(x)$ ($N \ge 2$). -/
theorem esrfAnalysisEnsemble_mean_eq_forecast_sub {N : ℕ} {ι ny : Type*} [Fintype ny]
    (hN : 2 ≤ N) (α : ℝ) {S : Matrix (Fin N) (Fin N) ℝ}
    (hSRow : ∀ i : Fin N, ∑ j : Fin N, S i j = 1) (hSCol : ∀ j : Fin N, ∑ i : Fin N, S i j = 1)
    {HA : Matrix ny (Fin N) ℝ} (hHA : HA.mulVec (fun _ : Fin N ↦ (1 : ℝ)) = 0)
    (Rinv : Matrix ny ny ℝ) (innovation : ny → ℝ) (zf : Fin N → ι → ℝ) (x : ι) :
    ensembleMean (esrfAnalysisEnsemble zf (esrfFilterCoeffs α S HA Rinv innovation)) x =
      ensembleMean zf x - ((1 - α) / ((N : ℝ) - 1)) *
        ((ensembleAnomalyMatrix zf * S * S * HAᵀ * Rinv).mulVec innovation x) := by
  rw [esrfAnalysisEnsemble_mean_eq_sum_weights hN α hSRow HA Rinv innovation zf x]
  have hzero := sum_mulVec_sq_transpose_eq_zero hSCol hHA Rinv innovation
  have hAnom : ((ensembleAnomalyMatrix zf * S * S * HAᵀ * Rinv).mulVec innovation x) =
      ∑ i : Fin N, zf i x * ((S * S * HAᵀ * Rinv).mulVec innovation i) := by
    have hAssoc : ensembleAnomalyMatrix zf * S * S * HAᵀ * Rinv =
        ensembleAnomalyMatrix zf * (S * S * HAᵀ * Rinv) := by simp only [Matrix.mul_assoc]
    rw [hAssoc, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    simp only [ensembleAnomalyMatrix_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hzero, mul_zero, sub_zero]
  rw [hAnom]
  simp only [esrfWeights_apply, sub_mul, Finset.sum_sub_distrib, ensembleMean_apply, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Anomaly transformation $A(z^a) = A(z^f) S$ when $N \ge 2$ and row/column sums equal $1$. -/
theorem ensembleAnomalyMatrix_esrfAnalysisEnsemble {N : ℕ} {ι ny : Type*} [Fintype ny]
    (hN : 2 ≤ N) (α : ℝ) {S : Matrix (Fin N) (Fin N) ℝ}
    (hSRow : ∀ i : Fin N, ∑ j : Fin N, S i j = 1) (hSCol : ∀ j : Fin N, ∑ i : Fin N, S i j = 1)
    (HA : Matrix ny (Fin N) ℝ) (Rinv : Matrix ny ny ℝ) (innovation : ny → ℝ)
    (zf : Fin N → ι → ℝ) :
    ensembleAnomalyMatrix (esrfAnalysisEnsemble zf (esrfFilterCoeffs α S HA Rinv innovation)) =
      ensembleAnomalyMatrix zf * S := by
  ext x j
  rw [ensembleAnomalyMatrix_apply,
    esrfAnalysisEnsemble_mean_eq_sum_weights hN α hSRow HA Rinv innovation zf x,
    esrfAnalysisEnsemble_apply, Matrix.mul_apply]
  simp only [esrfFilterCoeffs_apply, ensembleAnomalyMatrix_apply]
  have h1 : (∑ i : Fin N, zf i x * (esrfWeights α S HA Rinv innovation i - (N : ℝ)⁻¹ + S i j)) -
      (∑ i : Fin N, esrfWeights α S HA Rinv innovation i * zf i x) =
      (∑ i : Fin N, zf i x * S i j) - (N : ℝ)⁻¹ * ∑ i : Fin N, zf i x := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : Fin N, (zf i x - ((N : ℝ)⁻¹ * ∑ k : Fin N, zf k x)) * S i j) =
      (∑ i : Fin N, zf i x * S i j) - (N : ℝ)⁻¹ * ∑ i : Fin N, zf i x := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hSCol j, mul_one]
  simp only [ensembleMean_apply] at h2 ⊢; rw [h1, h2]

/-- Cleared-denominator covariance $(N - 1) P(z^a) = A(z^f)(S S^\top) A(z^f)^\top$ ($N \ge 2$). -/
theorem smul_ensembleCovarianceMatrix_esrfAnalysisEnsemble {N : ℕ} {ι ny : Type*} [Fintype ny]
    (hN : 2 ≤ N) (α : ℝ) {S : Matrix (Fin N) (Fin N) ℝ}
    (hSRow : ∀ i : Fin N, ∑ j : Fin N, S i j = 1) (hSCol : ∀ j : Fin N, ∑ i : Fin N, S i j = 1)
    (HA : Matrix ny (Fin N) ℝ) (Rinv : Matrix ny ny ℝ) (innovation : ny → ℝ)
    (zf : Fin N → ι → ℝ) :
    ((N : ℝ) - 1) • ensembleCovarianceMatrix
        (esrfAnalysisEnsemble zf (esrfFilterCoeffs α S HA Rinv innovation)) =
      ensembleAnomalyMatrix zf * (S * Sᵀ) * (ensembleAnomalyMatrix zf)ᵀ := by
  rw [smul_ensembleCovarianceMatrix_eq_mul_transpose hN,
    ensembleAnomalyMatrix_esrfAnalysisEnsemble hN α hSRow hSCol HA Rinv innovation zf,
    Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Sample covariance $P(z^a) = \frac{1}{N - 1} A(z^f)(S S^\top) A(z^f)^\top$ ($N \ge 2$). -/
theorem ensembleCovarianceMatrix_esrfAnalysisEnsemble {N : ℕ} {ι ny : Type*} [Fintype ny]
    (hN : 2 ≤ N) (α : ℝ) {S : Matrix (Fin N) (Fin N) ℝ}
    (hSRow : ∀ i : Fin N, ∑ j : Fin N, S i j = 1) (hSCol : ∀ j : Fin N, ∑ i : Fin N, S i j = 1)
    (HA : Matrix ny (Fin N) ℝ) (Rinv : Matrix ny ny ℝ) (innovation : ny → ℝ)
    (zf : Fin N → ι → ℝ) :
    ensembleCovarianceMatrix (esrfAnalysisEnsemble zf (esrfFilterCoeffs α S HA Rinv innovation)) =
      ((N : ℝ) - 1)⁻¹ • (ensembleAnomalyMatrix zf * (S * Sᵀ) * (ensembleAnomalyMatrix zf)ᵀ) := by
  rw [ensembleCovarianceMatrix_def,
    ensembleAnomalyMatrix_esrfAnalysisEnsemble hN α hSRow hSCol HA Rinv innovation zf,
    Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Tempered Kalman identity $P(z^a)(I_{n_z} + (1 - \alpha) H^\top R^{-1} H P(z^f)) = P(z^f)$. -/
theorem ensembleCovarianceMatrix_esrfAnalysisEnsemble_kalman_identity {N : ℕ} {nz ny : Type*}
    [Fintype nz] [Fintype ny] [DecidableEq nz] (hN : 2 ≤ N) (α : ℝ) (H : Matrix ny nz ℝ)
    (Rinv : Matrix ny ny ℝ) (innovation : ny → ℝ) (zf : Fin N → nz → ℝ)
    {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : IsUnbiasedEnsembleSquareRoot
      (esrfPrecisionMatrix α Rinv (H * ensembleAnomalyMatrix zf)) S) :
    ensembleCovarianceMatrix (esrfAnalysisEnsemble zf
        (esrfFilterCoeffs α S (H * ensembleAnomalyMatrix zf) Rinv innovation)) *
      (1 + (1 - α) • (Hᵀ * Rinv * H * ensembleCovarianceMatrix zf)) =
      ensembleCovarianceMatrix zf := by
  have hTM : (S * S) * (1 + ((N : ℝ) - 1)⁻¹ •
      ((H * ensembleAnomalyMatrix zf)ᵀ * ((1 - α) • Rinv) *
        (H * ensembleAnomalyMatrix zf))) = 1 := by
    have hEq : 1 + ((N : ℝ) - 1)⁻¹ • ((H * ensembleAnomalyMatrix zf)ᵀ * ((1 - α) • Rinv) *
        (H * ensembleAnomalyMatrix zf)) =
        esrfPrecisionMatrix α Rinv (H * ensembleAnomalyMatrix zf) := by
      rw [esrfPrecisionMatrix_def]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, div_eq_inv_mul]
    rw [hEq]; exact hS.sq_mul_eq_one
  have hid := kalman_woodbury_ensemble_precision_identity (((N : ℝ) - 1)⁻¹)
    (ensembleAnomalyMatrix zf) H ((1 - α) • Rinv) hTM
  rw [ensembleCovarianceMatrix_esrfAnalysisEnsemble hN α hS.2.2 hS.sum_col_eq_one _ Rinv
      innovation zf, hS.1.eq, ensembleCovarianceMatrix_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul] at hid ⊢; rwa [smul_comm] at hid

/-- Normalized importance weights $w_i = \tilde{w}_i / \sum_{l \in \kappa} \tilde{w}_l$. -/
noncomputable def normalizeWeights {κ : Type*} [Fintype κ] (wHat : κ → ℝ) (i : κ) : ℝ :=
  wHat i / ∑ l : κ, wHat l

/-- Definitional unfolding of `normalizeWeights wHat`. -/
lemma normalizeWeights_def {κ : Type*} [Fintype κ] (wHat : κ → ℝ) :
    normalizeWeights wHat = fun i ↦ wHat i / ∑ l : κ, wHat l := rfl

/-- Pointwise evaluation of `normalizeWeights wHat i`. -/
@[simp, grind =] lemma normalizeWeights_apply {κ : Type*} [Fintype κ] (wHat : κ → ℝ) (i : κ) :
    normalizeWeights wHat i = wHat i / ∑ l : κ, wHat l := rfl

/-- Kong's Effective Sample Size $\mathrm{ESS}(w) = (\sum_{i \in \kappa} w_i^2)^{-1}$. -/
noncomputable def effectiveSampleSize {κ : Type*} [Fintype κ] (w : κ → ℝ) : ℝ :=
  (∑ i : κ, w i ^ 2)⁻¹

/-- Evaluation of `effectiveSampleSize w` as $(\sum_{i \in \kappa} w_i^2)^{-1}$. -/
@[simp, grind =] lemma effectiveSampleSize_apply {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    effectiveSampleSize w = (∑ i : κ, w i ^ 2)⁻¹ := rfl

/-- Effective Sample Size tempering trigger predicate $\mathrm{ESS}(w) < \theta |\kappa|$. -/
def IsESSTriggered {κ : Type*} [Fintype κ] (θ : ℝ) (w : κ → ℝ) : Prop :=
  effectiveSampleSize w < θ * (Fintype.card κ : ℝ)

/-- Definitional characterization of `IsESSTriggered θ w`. -/
@[simp, grind =] lemma isESSTriggered_iff {κ : Type*} [Fintype κ] (θ : ℝ) (w : κ → ℝ) :
    IsESSTriggered θ w ↔ effectiveSampleSize w < θ * (Fintype.card κ : ℝ) := Iff.rfl

/-- Strict positivity of `normalizeWeights wHat i` when all unnormalized weights are positive. -/
theorem normalizeWeights_pos {κ : Type*} [Fintype κ] {wHat : κ → ℝ} (hw : ∀ i : κ, 0 < wHat i)
    (i : κ) : 0 < normalizeWeights wHat i :=
  div_pos (hw i) (Finset.sum_pos (fun l _ ↦ hw l) ⟨i, Finset.mem_univ i⟩)

/-- Nonnegativity of `normalizeWeights wHat i` when all unnormalized weights are nonnegative. -/
theorem normalizeWeights_nonneg {κ : Type*} [Fintype κ] {wHat : κ → ℝ} (hw : ∀ i : κ, 0 ≤ wHat i)
    (i : κ) : 0 ≤ normalizeWeights wHat i :=
  div_nonneg (hw i) (Finset.sum_nonneg fun l _ ↦ hw l)

/-- Unit sum $\sum_{i \in \kappa} w_i = 1$ when $\sum_{l \in \kappa} \tilde{w}_l \ne 0$. -/
theorem sum_normalizeWeights_eq_one {κ : Type*} [Fintype κ] {wHat : κ → ℝ}
    (hsum : ∑ l : κ, wHat l ≠ 0) : ∑ i : κ, normalizeWeights wHat i = 1 := by
  simp only [normalizeWeights_apply, div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hsum

/-- Nonnegative unnormalized weights with a positive entry normalize into `IsProbDist`. -/
theorem isProbDist_normalizeWeights {κ : Type*} [Fintype κ] {wHat : κ → ℝ}
    (hw_nonneg : ∀ i : κ, 0 ≤ wHat i) (hw_pos : ∃ i : κ, 0 < wHat i) :
    IsProbDist (normalizeWeights wHat) := by
  rcases hw_pos with ⟨i₀, hi₀⟩
  have hsum_pos : 0 < ∑ l : κ, wHat l :=
    Finset.sum_pos' (fun l _ ↦ hw_nonneg l) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  exact ⟨normalizeWeights_nonneg hw_nonneg, sum_normalizeWeights_eq_one hsum_pos.ne'⟩

private lemma IsProbDist.inv_card_le_sum_sq {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsProbDist w) : (Fintype.card κ : ℝ)⁻¹ ≤ ∑ i : κ, w i ^ 2 := by
  have : Nonempty κ := hw.nonempty
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w)
  rw [Finset.card_univ, hw.sum_eq_one, one_pow] at h
  exact (inv_le_iff_one_le_mul₀' (Nat.cast_pos.mpr Fintype.card_pos)).mpr h

/-- Sharp lower bound $1 \le \mathrm{ESS}(w)$ for any finite probability distribution $w$. -/
theorem IsProbDist.one_le_effectiveSampleSize {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsProbDist w) : 1 ≤ effectiveSampleSize w := by
  have : Nonempty κ := hw.nonempty
  have hpos : 0 < ∑ i : κ, w i ^ 2 :=
    lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) hw.inv_card_le_sum_sq
  have hle : ∑ i : κ, w i ^ 2 ≤ 1 := by
    rw [← hw.sum_eq_one]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]; exact mul_le_of_le_one_right (hw.nonneg i) (hw.le_one i)
  rw [effectiveSampleSize_apply]; exact (one_le_inv₀ hpos).mpr hle

/-- Sharp upper bound $\mathrm{ESS}(w) \le |\kappa|$ for any finite probability distribution $w$. -/
theorem IsProbDist.effectiveSampleSize_le_card {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsProbDist w) : effectiveSampleSize w ≤ (Fintype.card κ : ℝ) := by
  have : Nonempty κ := hw.nonempty
  rw [effectiveSampleSize_apply]
  have h := inv_anti₀ (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) hw.inv_card_le_sum_sq
  rwa [inv_inv] at h

/-- Sharp lower bound $1 \le \mathrm{ESS}(w)$ for normalized importance weights. -/
theorem one_le_effectiveSampleSize_normalizeWeights {κ : Type*} [Fintype κ] {wHat : κ → ℝ}
    (hw_nonneg : ∀ i : κ, 0 ≤ wHat i) (hw_pos : ∃ i : κ, 0 < wHat i) :
    1 ≤ effectiveSampleSize (normalizeWeights wHat) :=
  (isProbDist_normalizeWeights hw_nonneg hw_pos).one_le_effectiveSampleSize

/-- Sharp upper bound $\mathrm{ESS}(w) \le |\kappa|$ for normalized importance weights. -/
theorem effectiveSampleSize_normalizeWeights_le_card {κ : Type*} [Fintype κ] {wHat : κ → ℝ}
    (hw_nonneg : ∀ i : κ, 0 ≤ wHat i) (hw_pos : ∃ i : κ, 0 < wHat i) :
    effectiveSampleSize (normalizeWeights wHat) ≤ (Fintype.card κ : ℝ) :=
  (isProbDist_normalizeWeights hw_nonneg hw_pos).effectiveSampleSize_le_card

/-- At $\kappa = \mathrm{Fin}(4)$ and $\theta = 1 / 2$, every simplex vertex $e_{i_0}$ triggers. -/
theorem isESSTriggered_vertex_fin_four (i₀ : Fin 4) :
    IsESSTriggered (1 / 2 : ℝ) (fun i : Fin 4 ↦ if i = i₀ then 1 else 0) := by
  fin_cases i₀ <;> simp <;> norm_num

/-- At $\kappa = \mathrm{Fin}(4)$ and $\theta = 1 / 2$, the uniform weight does not trigger. -/
theorem not_isESSTriggered_uniform_fin_four :
    ¬ IsESSTriggered (1 / 2 : ℝ) (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) := by simp; norm_num

/-- Existence of a finite probability distribution on `Fin 4` satisfying
`IsESSTriggered (1 / 2)`. -/
theorem exists_isESSTriggered :
    ∃ w : Fin 4 → ℝ, IsProbDist w ∧ IsESSTriggered (1 / 2 : ℝ) w :=
  ⟨fun i ↦ if i = 0 then 1 else 0, isProbDist_ite_eq 0, isESSTriggered_vertex_fin_four 0⟩

/-- Existence of a finite probability distribution on `Fin 4` failing
`IsESSTriggered (1 / 2)`. -/
theorem exists_not_isESSTriggered :
    ∃ w : Fin 4 → ℝ, IsProbDist w ∧ ¬ IsESSTriggered (1 / 2 : ℝ) w :=
  ⟨fun _ ↦ 1 / 4, ⟨fun _ ↦ by norm_num, by norm_num⟩, not_isESSTriggered_uniform_fin_four⟩

end EnsembleSquareRootAnalysisAndImportance

end ProbabilityTheory
