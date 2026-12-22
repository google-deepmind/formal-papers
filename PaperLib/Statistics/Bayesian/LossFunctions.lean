module

public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Asymmetric and Scale-Invariant Bayesian Loss Functions and Pitman Closeness

This module develops general Bayesian decision-theoretic risk and optimality for three standard
parametric loss families on arbitrary probability spaces $(\Theta, \mu)$, together with Pitman's
closeness dominance criterion and empirical integrated mean-square error:

1. **Generalized quadratic (weighted squared-error) loss**:
   $L_{\mathrm{GQ}}(\lambda, \delta) = \tau(\lambda)(\lambda - \delta)^2$ and power-weighted
   specialization $\tau(\lambda) = \lambda^{\alpha - 1}$, proving the orthogonal bias–variance
   identity, global Bayes optimality and uniqueness of
   $\hat{\delta}_{\mathrm{GQ}} = \mathbb{E}_\mu[\tau(\lambda)\lambda] /
   \mathbb{E}_\mu[\tau(\lambda)]$,
   posterior risk expansions, reduction to posterior mean and variance at $\alpha = 1$, and strict
   Chebyshev covariance ordering relative to the posterior mean for $\alpha \ne 1$.
2. **Entropy (scale-invariant power-divergence) loss**:
   $L_E(\lambda, \delta) = (\delta / \lambda)^p - p \log(\delta / \lambda) - 1$ ($p \ne 0$),
   proving nonnegativity, exact Bregman divergence identity relative to
   $\hat{\delta}_E = (\mathbb{E}_\mu[\lambda^{-p}])^{-1/p}$, global Bayes optimality and uniqueness
   on $(0, \infty)$, and the logarithmic posterior risk formula
   $p\,\mathbb{E}_\mu[\log \lambda - \log \hat{\delta}_E]$.
3. **LINEX (linear-exponential) asymmetric loss**:
   $L_L(\lambda, \delta) = \exp(r(\delta - \lambda)) - r(\delta - \lambda) - 1$ ($r \ne 0$),
   proving nonnegativity, exact Bregman divergence identity relative to
   $\hat{\delta}_L = -r^{-1}\log \mathbb{E}_\mu[\exp(-r\lambda)]$, global Bayes optimality and
   uniqueness on $\mathbb{R}$, and the posterior risk identity
   $r(\mathbb{E}_\mu[\lambda] - \hat{\delta}_L)$.
4. **Pitman closeness and empirical mean-square error**:
   `ProbabilityTheory.PitmanDominates` and `Statistics.empiricalMSE` with its bridge to
   `PaperLib.Statistics.sampleMSE`.

## Main declarations

- `ProbabilityTheory.genQuadLoss`, `ProbabilityTheory.genQuadBayesEst`,
  `ProbabilityTheory.genQuadRisk`, `ProbabilityTheory.powerQuadBayesEst`,
  `ProbabilityTheory.powerQuadRisk`: generalized quadratic loss, Bayes estimator, and risk.
- `ProbabilityTheory.genQuadRisk_eq_add_sq`, `ProbabilityTheory.genQuadRisk_ge_genQuadBayesEst`,
  `ProbabilityTheory.genQuadRisk_eq_iff`, `ProbabilityTheory.genQuadRisk_genQuadBayesEst_eq`,
  `ProbabilityTheory.powerQuadBayesEst_one_eq_integral`,
  `ProbabilityTheory.powerQuadRisk_one_eq_variance`,
  `ProbabilityTheory.powerQuadBayesEst_lt_integral_of_lt_one`,
  `ProbabilityTheory.integral_lt_powerQuadBayesEst_of_one_lt`: optimality, uniqueness, and moment
  ordering for generalized quadratic Bayes estimators.
- `ProbabilityTheory.entropyLoss`, `ProbabilityTheory.entropyBayesEst`,
  `ProbabilityTheory.entropyRisk`, `ProbabilityTheory.entropyLoss_nonneg`,
  `ProbabilityTheory.entropyRisk_sub_entropyBayesEst_eq`,
  `ProbabilityTheory.entropyRisk_ge_entropyBayesEst`,
  `ProbabilityTheory.entropyRisk_eq_iff`, `ProbabilityTheory.entropyRisk_entropyBayesEst_eq`:
  entropy loss, Bayes estimator, Bregman identity, uniqueness, and posterior risk.
- `ProbabilityTheory.linexLoss`, `ProbabilityTheory.linexBayesEst`,
  `ProbabilityTheory.linexRisk`, `ProbabilityTheory.linexLoss_nonneg`,
  `ProbabilityTheory.linexRisk_sub_linexBayesEst_eq`,
  `ProbabilityTheory.linexRisk_ge_linexBayesEst`,
  `ProbabilityTheory.linexRisk_eq_iff`, `ProbabilityTheory.linexRisk_linexBayesEst_eq`:
  LINEX loss, Bayes estimator, Bregman identity, uniqueness, and posterior risk.
- `ProbabilityTheory.PitmanDominates`, `Statistics.empiricalMSE`: Pitman closeness dominance and
  empirical mean-square error.

## References

* Hamida Talhi, Hiba Aiachi, Nadji Rahmania, *Bayesian estimation of a competing risk model
  based on Weibull and exponential distributions under right censored data*, arXiv:2101.03550
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Generalized quadratic loss and power-weighted Bayes estimation -/

section GeneralizedQuadratic

/-- Generalized quadratic loss $L_{\mathrm{GQ}}(\theta, d) = \tau(\theta)(\theta - d)^2$ with
weight function $\tau : \mathbb{R} \to \mathbb{R}$. -/
def genQuadLoss (τ : ℝ → ℝ) (θ d : ℝ) : ℝ := τ θ * (θ - d) ^ 2

/-- Definitional expansion of `genQuadLoss`. -/
theorem genQuadLoss_def (τ : ℝ → ℝ) (θ d : ℝ) :
    genQuadLoss τ θ d = τ θ * (θ - d) ^ 2 := by rfl

/-- Pointwise evaluation of `genQuadLoss`. -/
@[grind =]
theorem genQuadLoss_apply (τ : ℝ → ℝ) (θ d : ℝ) :
    genQuadLoss τ θ d = τ θ * (θ - d) ^ 2 := by rfl

/-- Generalized quadratic loss vanishes when the estimate equals the parameter. -/
@[simp]
theorem genQuadLoss_self (τ : ℝ → ℝ) (θ : ℝ) : genQuadLoss τ θ θ = 0 := by
  simp [genQuadLoss_def]

/-- Generalized quadratic loss is nonnegative whenever the weight $\tau(\theta)$ is nonnegative. -/
theorem genQuadLoss_nonneg {τ : ℝ → ℝ} {θ : ℝ} (hτ : 0 ≤ τ θ) (d : ℝ) :
    0 ≤ genQuadLoss τ θ d :=
  mul_nonneg hτ (sq_nonneg _)

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Bayes estimator under generalized quadratic loss $\tau$:
$\hat{\delta}_{\mathrm{GQ}} = \mathbb{E}_\mu[\tau(g) g] / \mathbb{E}_\mu[\tau(g)]$. -/
noncomputable def genQuadBayesEst (μ : Measure Θ) (τ : ℝ → ℝ) (g : Θ → ℝ) : ℝ :=
  (∫ θ, τ (g θ) * g θ ∂μ) / ∫ θ, τ (g θ) ∂μ

/-- Definitional expansion of `genQuadBayesEst`. -/
theorem genQuadBayesEst_def (μ : Measure Θ) (τ : ℝ → ℝ) (g : Θ → ℝ) :
    genQuadBayesEst μ τ g = (∫ θ, τ (g θ) * g θ ∂μ) / ∫ θ, τ (g θ) ∂μ := by rfl

/-- Posterior risk of decision $d$ under generalized quadratic loss $\tau$ and prior/posterior
measure $\mu$. -/
noncomputable def genQuadRisk (μ : Measure Θ) (τ : ℝ → ℝ) (g : Θ → ℝ) (d : ℝ) : ℝ :=
  ∫ θ, genQuadLoss τ (g θ) d ∂μ

/-- Definitional expansion of `genQuadRisk`. -/
theorem genQuadRisk_def (μ : Measure Θ) (τ : ℝ → ℝ) (g : Θ → ℝ) (d : ℝ) :
    genQuadRisk μ τ g d = ∫ θ, genQuadLoss τ (g θ) d ∂μ := by rfl

/-- Quadratic expansion of `genQuadRisk` in terms of the zeroth, first, and second weighted moments.
-/
theorem genQuadRisk_eq (μ : Measure Θ) {τ : ℝ → ℝ} {g : Θ → ℝ}
    (h0 : Integrable (fun θ ↦ τ (g θ)) μ)
    (h1 : Integrable (fun θ ↦ τ (g θ) * g θ) μ)
    (h2 : Integrable (fun θ ↦ τ (g θ) * g θ ^ 2) μ) (d : ℝ) :
    genQuadRisk μ τ g d =
      (∫ θ, τ (g θ) * g θ ^ 2 ∂μ) - 2 * d * (∫ θ, τ (g θ) * g θ ∂μ) +
        d ^ 2 * (∫ θ, τ (g θ) ∂μ) := by
  have hfun : (fun θ ↦ genQuadLoss τ (g θ) d) =
      fun θ ↦ (τ (g θ) * g θ ^ 2 - 2 * d * (τ (g θ) * g θ)) + d ^ 2 * τ (g θ) := by
    ext θ
    simp only [genQuadLoss_apply]
    ring
  have hsub1 : Integrable (fun θ ↦ τ (g θ) * g θ ^ 2 - 2 * d * (τ (g θ) * g θ)) μ :=
    h2.sub (h1.const_mul (2 * d))
  rw [genQuadRisk_def, hfun, integral_add hsub1 (h0.const_mul (d ^ 2)),
    integral_sub h2 (h1.const_mul (2 * d)), integral_const_mul, integral_const_mul]

/-- Orthogonal bias–variance decomposition of generalized quadratic risk around
`genQuadBayesEst`. -/
theorem genQuadRisk_eq_add_sq (μ : Measure Θ) {τ : ℝ → ℝ} {g : Θ → ℝ}
    (h0 : Integrable (fun θ ↦ τ (g θ)) μ)
    (h1 : Integrable (fun θ ↦ τ (g θ) * g θ) μ)
    (h2 : Integrable (fun θ ↦ τ (g θ) * g θ ^ 2) μ)
    (hne : ∫ θ, τ (g θ) ∂μ ≠ 0) (d : ℝ) :
    genQuadRisk μ τ g d =
      genQuadRisk μ τ g (genQuadBayesEst μ τ g) +
        (∫ θ, τ (g θ) ∂μ) * (d - genQuadBayesEst μ τ g) ^ 2 := by
  have hd₀ : ∫ θ, τ (g θ) * g θ ∂μ = genQuadBayesEst μ τ g * ∫ θ, τ (g θ) ∂μ := by
    rw [genQuadBayesEst_def, div_mul_cancel₀ _ hne]
  rw [genQuadRisk_eq μ h0 h1 h2 d, genQuadRisk_eq μ h0 h1 h2 (genQuadBayesEst μ τ g), hd₀]
  ring

/-- Global Bayes optimality of `genQuadBayesEst` whenever the expected weight is positive. -/
theorem genQuadRisk_ge_genQuadBayesEst (μ : Measure Θ) {τ : ℝ → ℝ} {g : Θ → ℝ}
    (h0 : Integrable (fun θ ↦ τ (g θ)) μ)
    (h1 : Integrable (fun θ ↦ τ (g θ) * g θ) μ)
    (h2 : Integrable (fun θ ↦ τ (g θ) * g θ ^ 2) μ)
    (hpos : 0 < ∫ θ, τ (g θ) ∂μ) (d : ℝ) :
    genQuadRisk μ τ g (genQuadBayesEst μ τ g) ≤ genQuadRisk μ τ g d := by
  rw [genQuadRisk_eq_add_sq μ h0 h1 h2 hpos.ne' d]
  linarith [mul_nonneg hpos.le (sq_nonneg (d - genQuadBayesEst μ τ g))]

/-- Strict uniqueness of the generalized quadratic Bayes estimator when the expected weight is
positive. -/
theorem genQuadRisk_eq_iff (μ : Measure Θ) {τ : ℝ → ℝ} {g : Θ → ℝ}
    (h0 : Integrable (fun θ ↦ τ (g θ)) μ)
    (h1 : Integrable (fun θ ↦ τ (g θ) * g θ) μ)
    (h2 : Integrable (fun θ ↦ τ (g θ) * g θ ^ 2) μ)
    (hpos : 0 < ∫ θ, τ (g θ) ∂μ) (d : ℝ) :
    genQuadRisk μ τ g d = genQuadRisk μ τ g (genQuadBayesEst μ τ g) ↔
      d = genQuadBayesEst μ τ g := by
  rw [genQuadRisk_eq_add_sq μ h0 h1 h2 hpos.ne' d, add_eq_left, mul_eq_zero,
    or_iff_right hpos.ne', sq_eq_zero_iff, sub_eq_zero]

/-- Closed-form minimum generalized quadratic posterior risk in terms of weighted moments. -/
theorem genQuadRisk_genQuadBayesEst_eq (μ : Measure Θ) {τ : ℝ → ℝ} {g : Θ → ℝ}
    (h0 : Integrable (fun θ ↦ τ (g θ)) μ)
    (h1 : Integrable (fun θ ↦ τ (g θ) * g θ) μ)
    (h2 : Integrable (fun θ ↦ τ (g θ) * g θ ^ 2) μ)
    (hne : ∫ θ, τ (g θ) ∂μ ≠ 0) :
    genQuadRisk μ τ g (genQuadBayesEst μ τ g) =
      (∫ θ, τ (g θ) * g θ ^ 2 ∂μ) -
        (genQuadBayesEst μ τ g) ^ 2 * (∫ θ, τ (g θ) ∂μ) := by
  have hd₀ : ∫ θ, τ (g θ) * g θ ∂μ = genQuadBayesEst μ τ g * ∫ θ, τ (g θ) ∂μ := by
    rw [genQuadBayesEst_def, div_mul_cancel₀ _ hne]
  rw [genQuadRisk_eq μ h0 h1 h2 (genQuadBayesEst μ τ g), hd₀]
  ring

/-- Power-weighted generalized quadratic Bayes estimator with weight
$\tau(\lambda) = \lambda^{\alpha - 1}$. -/
noncomputable def powerQuadBayesEst (μ : Measure Θ) (g : Θ → ℝ) (α : ℝ) : ℝ :=
  genQuadBayesEst μ (fun x ↦ x ^ (α - 1)) g

/-- Definitional expansion of `powerQuadBayesEst`. -/
theorem powerQuadBayesEst_def (μ : Measure Θ) (g : Θ → ℝ) (α : ℝ) :
    powerQuadBayesEst μ g α =
      (∫ θ, g θ ^ (α - 1) * g θ ∂μ) / ∫ θ, g θ ^ (α - 1) ∂μ := by rfl

/-- Power-weighted generalized quadratic risk with weight $\tau(\lambda) = \lambda^{\alpha - 1}$. -/
noncomputable def powerQuadRisk (μ : Measure Θ) (g : Θ → ℝ) (α d : ℝ) : ℝ :=
  genQuadRisk μ (fun x ↦ x ^ (α - 1)) g d

/-- Definitional expansion of `powerQuadRisk`. -/
theorem powerQuadRisk_def (μ : Measure Θ) (g : Θ → ℝ) (α d : ℝ) :
    powerQuadRisk μ g α d = ∫ θ, g θ ^ (α - 1) * (g θ - d) ^ 2 ∂μ := by rfl

/-- On a positive almost-everywhere random variable, `powerQuadBayesEst μ g α` equals the moment
ratio $\mathbb{E}_\mu[g^\alpha] / \mathbb{E}_\mu[g^{\alpha - 1}]$. -/
theorem powerQuadBayesEst_eq_div_rpow (μ : Measure Θ) {g : Θ → ℝ}
    (hg : ∀ᵐ θ ∂μ, 0 < g θ) (α : ℝ) :
    powerQuadBayesEst μ g α = (∫ θ, g θ ^ α ∂μ) / ∫ θ, g θ ^ (α - 1) ∂μ := by
  rw [powerQuadBayesEst_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hg] with θ hθ
  rw [← Real.rpow_add_one hθ.ne', sub_add_cancel]

/-- Expanded posterior risk formula for `powerQuadBayesEst`:
$\mathbb{E}_\mu[g^{\alpha+1}] - 2\hat{\delta}_{\mathrm{GQ}}\mathbb{E}_\mu[g^\alpha] +
\hat{\delta}_{\mathrm{GQ}}^2\mathbb{E}_\mu[g^{\alpha-1}]$. -/
theorem powerQuadRisk_powerQuadBayesEst_eq_expanded (μ : Measure Θ) {g : Θ → ℝ}
    (hg : ∀ᵐ θ ∂μ, 0 < g θ) (α : ℝ)
    (h0 : Integrable (fun θ ↦ g θ ^ (α - 1)) μ)
    (h1 : Integrable (fun θ ↦ g θ ^ α) μ)
    (h2 : Integrable (fun θ ↦ g θ ^ (α + 1)) μ) :
    powerQuadRisk μ g α (powerQuadBayesEst μ g α) =
      (∫ θ, g θ ^ (α + 1) ∂μ) -
        2 * powerQuadBayesEst μ g α * (∫ θ, g θ ^ α ∂μ) +
        (powerQuadBayesEst μ g α) ^ 2 * (∫ θ, g θ ^ (α - 1) ∂μ) := by
  have h1' : Integrable (fun θ ↦ g θ ^ (α - 1) * g θ) μ := by
    refine h1.congr ?_
    filter_upwards [hg] with θ hθ
    rw [← Real.rpow_add_one hθ.ne', sub_add_cancel]
  have h2' : Integrable (fun θ ↦ g θ ^ (α - 1) * g θ ^ 2) μ := by
    refine h2.congr ?_
    filter_upwards [hg] with θ hθ
    rw [← Real.rpow_natCast (g θ) 2, ← Real.rpow_add hθ]
    congr 1
    ring
  rw [powerQuadRisk, genQuadRisk_eq μ h0 h1' h2' (powerQuadBayesEst μ g α)]
  have hint1 : ∫ θ, g θ ^ (α - 1) * g θ ∂μ = ∫ θ, g θ ^ α ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with θ hθ
    rw [← Real.rpow_add_one hθ.ne', sub_add_cancel]
  have hint2 : ∫ θ, g θ ^ (α - 1) * g θ ^ 2 ∂μ = ∫ θ, g θ ^ (α + 1) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with θ hθ
    rw [← Real.rpow_natCast (g θ) 2, ← Real.rpow_add hθ]
    congr 1
    ring
  rw [hint1, hint2]

/-- At $\alpha = 1$, the generalized quadratic Bayes estimator reduces to the posterior mean. -/
@[simp]
theorem powerQuadBayesEst_one_eq_integral (μ : Measure Θ) [IsProbabilityMeasure μ] (g : Θ → ℝ) :
    powerQuadBayesEst μ g 1 = ∫ θ, g θ ∂μ := by
  simp [powerQuadBayesEst_def]

/-- At $\alpha = 1$, the minimum generalized quadratic posterior risk reduces to the posterior
variance. -/
theorem powerQuadRisk_one_eq_variance (μ : Measure Θ) [IsProbabilityMeasure μ] {g : Θ → ℝ}
    (hg : AEMeasurable g μ) :
    powerQuadRisk μ g 1 (powerQuadBayesEst μ g 1) = variance g μ := by
  rw [powerQuadRisk_def, powerQuadBayesEst_one_eq_integral, variance_eq_integral hg]
  simp

private lemma integral_rpow_pos (μ : Measure Θ) [IsProbabilityMeasure μ] {g : Θ → ℝ}
    (hg : ∀ᵐ θ ∂μ, 0 < g θ) (s : ℝ) (hint : Integrable (fun θ ↦ g θ ^ s) μ) :
    0 < ∫ θ, g θ ^ s ∂μ := by
  refine (integral_pos_iff_support_of_nonneg_ae ?_ hint).2 ?_
  · filter_upwards [hg] with θ hθ
    exact (Real.rpow_pos_of_pos hθ _).le
  · have hsupp : Function.support (fun θ ↦ g θ ^ s) =ᵐ[μ] (Set.univ : Set Θ) := by
      filter_upwards [hg] with θ hθ
      simp only [Function.mem_support, Set.mem_univ]
      exact iff_true_intro (Real.rpow_pos_of_pos hθ _).ne'
    rw [measure_congr hsupp, measure_univ]
    exact zero_lt_one

private lemma integral_rpow_sub_mul_integral_lt_or_gt (μ : Measure Θ) [IsProbabilityMeasure μ]
    {g : Θ → ℝ} (hg : ∀ᵐ θ ∂μ, 0 < g θ) (hnc : ¬ ∃ c : ℝ, g =ᵐ[μ] fun _ ↦ c)
    {α : ℝ} (h1 : Integrable g μ) (hα1 : Integrable (fun θ ↦ g θ ^ (α - 1)) μ)
    (hα : Integrable (fun θ ↦ g θ ^ α) μ) :
    (α < 1 → ∫ θ, g θ ^ α ∂μ < (∫ θ, g θ ∂μ) * ∫ θ, g θ ^ (α - 1) ∂μ) ∧
      (1 < α → (∫ θ, g θ ∂μ) * ∫ θ, g θ ^ (α - 1) ∂μ < ∫ θ, g θ ^ α ∂μ) := by
  let ν := μ.prod μ
  have hfst : ∀ᵐ p ∂ν, 0 < g p.1 := Measure.quasiMeasurePreserving_fst.ae hg
  have hsnd : ∀ᵐ p ∂ν, 0 < g p.2 := Measure.quasiMeasurePreserving_snd.ae hg
  have hint_a1 : Integrable (fun p : Θ × Θ ↦ g p.1 ^ α) ν := by
    simpa using hα.mul_prod (integrable_const (1 : ℝ))
  have hint_a2 : Integrable (fun p : Θ × Θ ↦ g p.2 ^ α) ν := by
    simpa using (integrable_const (1 : ℝ)).mul_prod hα
  have hint_m1 : Integrable (fun p : Θ × Θ ↦ g p.1 * g p.2 ^ (α - 1)) ν :=
    h1.mul_prod hα1
  have hint_m2 : Integrable (fun p : Θ × Θ ↦ g p.2 * g p.1 ^ (α - 1)) ν :=
    (hα1.mul_prod h1).congr (ae_of_all _ fun p ↦ mul_comm _ _)
  let H : Θ × Θ → ℝ := fun p ↦ (g p.1 - g p.2) * (g p.1 ^ (α - 1) - g p.2 ^ (α - 1))
  have hH_eq : H =ᵐ[ν] fun p ↦
      (g p.1 ^ α + g p.2 ^ α) - (g p.1 * g p.2 ^ (α - 1) + g p.2 * g p.1 ^ (α - 1)) := by
    filter_upwards [hfst, hsnd] with p hp1 hp2
    have h1a : g p.1 * g p.1 ^ (α - 1) = g p.1 ^ α := by
      rw [mul_comm, ← Real.rpow_add_one hp1.ne', sub_add_cancel]
    have h2a : g p.2 * g p.2 ^ (α - 1) = g p.2 ^ α := by
      rw [mul_comm, ← Real.rpow_add_one hp2.ne', sub_add_cancel]
    dsimp only [H]
    linear_combination h1a + h2a
  have hint_a : Integrable (fun p : Θ × Θ ↦ g p.1 ^ α + g p.2 ^ α) ν := hint_a1.add hint_a2
  have hint_m : Integrable (fun p : Θ × Θ ↦ g p.1 * g p.2 ^ (α - 1) + g p.2 * g p.1 ^ (α - 1)) ν :=
    hint_m1.add hint_m2
  have hint_H : Integrable H ν := (hint_a.sub hint_m).congr hH_eq.symm
  have hint_H_val : ∫ p, H p ∂ν =
      2 * (∫ θ, g θ ^ α ∂μ) - 2 * ((∫ θ, g θ ∂μ) * ∫ θ, g θ ^ (α - 1) ∂μ) := by
    rw [integral_congr_ae hH_eq, integral_sub hint_a hint_m,
      integral_add hint_a1 hint_a2, integral_add hint_m1 hint_m2]
    have ia1 : ∫ p : Θ × Θ, g p.1 ^ α ∂ν = ∫ θ, g θ ^ α ∂μ := by
      simpa using integral_prod_mul (μ := μ) (ν := μ) (fun θ ↦ g θ ^ α) (fun _ ↦ (1 : ℝ))
    have ia2 : ∫ p : Θ × Θ, g p.2 ^ α ∂ν = ∫ θ, g θ ^ α ∂μ := by
      simpa using integral_prod_mul (μ := μ) (ν := μ) (fun _ ↦ (1 : ℝ)) (fun θ ↦ g θ ^ α)
    have im1 : ∫ p : Θ × Θ, g p.1 * g p.2 ^ (α - 1) ∂ν =
        (∫ θ, g θ ∂μ) * ∫ θ, g θ ^ (α - 1) ∂μ :=
      integral_prod_mul g (fun θ ↦ g θ ^ (α - 1))
    have im2 : ∫ p : Θ × Θ, g p.2 * g p.1 ^ (α - 1) ∂ν =
        (∫ θ, g θ ∂μ) * ∫ θ, g θ ^ (α - 1) ∂μ := by
      rw [integral_congr_ae (ae_of_all _ fun p : Θ × Θ ↦ mul_comm (g p.2) (g p.1 ^ (α - 1))),
        integral_prod_mul (fun θ ↦ g θ ^ (α - 1)) g, mul_comm]
    rw [ia1, ia2, im1, im2]
    ring
  have hnot_ae_eq : ¬ (∀ᵐ p ∂ν, g p.1 = g p.2) := by
    intro hae
    have hae2 : ∀ᵐ θ₁ ∂μ, ∀ᵐ θ₂ ∂μ, g θ₁ = g θ₂ := Measure.ae_ae_of_ae_prod hae
    obtain ⟨θ₁, hθ₁⟩ := hae2.exists
    exact hnc ⟨g θ₁, hθ₁.mono fun _ h ↦ h.symm⟩
  constructor
  · intro hlt
    have hnonpos : ∀ᵐ p ∂ν, H p ≤ 0 := by
      filter_upwards [hfst, hsnd] with p hp1 hp2
      rcases lt_trichotomy (g p.1) (g p.2) with h | h | h
      · have hrpow : g p.2 ^ (α - 1) < g p.1 ^ (α - 1) :=
          Real.rpow_lt_rpow_of_neg hp1 h (sub_neg.mpr hlt)
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sub_nonneg.mpr hrpow.le)
      · simp [H, h]
      · have hrpow : g p.1 ^ (α - 1) < g p.2 ^ (α - 1) :=
          Real.rpow_lt_rpow_of_neg hp2 h (sub_neg.mpr hlt)
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) (sub_nonpos.mpr hrpow.le)
    have hneg : ∫ p, H p ∂ν < 0 := by
      by_contra hge
      have heq0 : ∫ p, -H p ∂ν = 0 := by
        rw [integral_neg, le_antisymm (integral_nonpos_of_ae hnonpos) (not_lt.mp hge), neg_zero]
      have hnonneg_neg : ∀ᵐ p ∂ν, 0 ≤ (-H) p :=
        hnonpos.mono fun p hp ↦ neg_nonneg.mpr hp
      have hae0 : ∀ᵐ p ∂ν, (-H) p = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg_neg hint_H.neg).1 heq0
      apply hnot_ae_eq
      filter_upwards [hae0, hfst, hsnd] with p hp hp1 hp2
      have hp' : H p = 0 := neg_eq_zero.mp hp
      rcases mul_eq_zero.mp hp' with hsub | hsub
      · exact sub_eq_zero.mp hsub
      · have hrpow_eq : g p.1 ^ (α - 1) = g p.2 ^ (α - 1) := sub_eq_zero.mp hsub
        rcases lt_trichotomy (g p.1) (g p.2) with h | h | h
        · exact absurd hrpow_eq (Real.rpow_lt_rpow_of_neg hp1 h (sub_neg.mpr hlt)).ne'
        · exact h
        · exact absurd hrpow_eq (Real.rpow_lt_rpow_of_neg hp2 h (sub_neg.mpr hlt)).ne
    linarith
  · intro hgt
    have hnonneg : ∀ᵐ p ∂ν, 0 ≤ H p := by
      filter_upwards [hfst, hsnd] with p hp1 hp2
      rcases lt_trichotomy (g p.1) (g p.2) with h | h | h
      · have hrpow : g p.1 ^ (α - 1) < g p.2 ^ (α - 1) :=
          Real.rpow_lt_rpow hp1.le h (sub_pos.mpr hgt)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) (sub_nonpos.mpr hrpow.le)
      · simp [H, h]
      · have hrpow : g p.2 ^ (α - 1) < g p.1 ^ (α - 1) :=
          Real.rpow_lt_rpow hp2.le h (sub_pos.mpr hgt)
        exact mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hrpow.le)
    have hpos_int : 0 < ∫ p, H p ∂ν := by
      by_contra hle
      have heq0 : ∫ p, H p ∂ν = 0 :=
        le_antisymm (not_lt.mp hle) (integral_nonneg_of_ae hnonneg)
      have hae0 : ∀ᵐ p ∂ν, H p = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_H).1 heq0
      apply hnot_ae_eq
      filter_upwards [hae0, hfst, hsnd] with p hp hp1 hp2
      rcases mul_eq_zero.mp hp with hsub | hsub
      · exact sub_eq_zero.mp hsub
      · have hrpow_eq : g p.1 ^ (α - 1) = g p.2 ^ (α - 1) := sub_eq_zero.mp hsub
        rcases lt_trichotomy (g p.1) (g p.2) with h | h | h
        · exact absurd hrpow_eq (Real.rpow_lt_rpow hp1.le h (sub_pos.mpr hgt)).ne
        · exact h
        · exact absurd hrpow_eq (Real.rpow_lt_rpow hp2.le h (sub_pos.mpr hgt)).ne'
    linarith

/-- For $\alpha < 1$, the generalized quadratic Bayes estimator of a non-degenerate positive random
variable is strictly smaller than its posterior mean (Chebyshev covariance inequality). -/
theorem powerQuadBayesEst_lt_integral_of_lt_one (μ : Measure Θ) [IsProbabilityMeasure μ]
    {g : Θ → ℝ} (hg : ∀ᵐ θ ∂μ, 0 < g θ) (hnc : ¬ ∃ c : ℝ, g =ᵐ[μ] fun _ ↦ c)
    {α : ℝ} (hlt : α < 1) (h1 : Integrable g μ)
    (hα1 : Integrable (fun θ ↦ g θ ^ (α - 1)) μ) (hα : Integrable (fun θ ↦ g θ ^ α) μ) :
    powerQuadBayesEst μ g α < ∫ θ, g θ ∂μ := by
  have hpos := integral_rpow_pos μ hg (α - 1) hα1
  have hint_lt := (integral_rpow_sub_mul_integral_lt_or_gt μ hg hnc h1 hα1 hα).1 hlt
  rw [powerQuadBayesEst_eq_div_rpow μ hg α, div_lt_iff₀ hpos]
  simpa only [mul_comm] using hint_lt

/-- For $\alpha > 1$, the generalized quadratic Bayes estimator of a non-degenerate positive random
variable is strictly larger than its posterior mean (Chebyshev covariance inequality). -/
theorem integral_lt_powerQuadBayesEst_of_one_lt (μ : Measure Θ) [IsProbabilityMeasure μ]
    {g : Θ → ℝ} (hg : ∀ᵐ θ ∂μ, 0 < g θ) (hnc : ¬ ∃ c : ℝ, g =ᵐ[μ] fun _ ↦ c)
    {α : ℝ} (hgt : 1 < α) (h1 : Integrable g μ)
    (hα1 : Integrable (fun θ ↦ g θ ^ (α - 1)) μ) (hα : Integrable (fun θ ↦ g θ ^ α) μ) :
    ∫ θ, g θ ∂μ < powerQuadBayesEst μ g α := by
  have hpos := integral_rpow_pos μ hg (α - 1) hα1
  have hint_gt := (integral_rpow_sub_mul_integral_lt_or_gt μ hg hnc h1 hα1 hα).2 hgt
  rw [powerQuadBayesEst_eq_div_rpow μ hg α, lt_div_iff₀ hpos]
  simpa only [mul_comm] using hint_gt

/-- For any $\alpha \ne 1$, the generalized quadratic Bayes estimator of a non-degenerate positive
random variable differs strictly from its posterior mean. -/
theorem powerQuadBayesEst_ne_integral_of_ne_one (μ : Measure Θ) [IsProbabilityMeasure μ]
    {g : Θ → ℝ} (hg : ∀ᵐ θ ∂μ, 0 < g θ) (hnc : ¬ ∃ c : ℝ, g =ᵐ[μ] fun _ ↦ c)
    {α : ℝ} (hne : α ≠ 1) (h1 : Integrable g μ)
    (hα1 : Integrable (fun θ ↦ g θ ^ (α - 1)) μ) (hα : Integrable (fun θ ↦ g θ ^ α) μ) :
    powerQuadBayesEst μ g α ≠ ∫ θ, g θ ∂μ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (powerQuadBayesEst_lt_integral_of_lt_one μ hg hnc hlt h1 hα1 hα).ne
  · exact (integral_lt_powerQuadBayesEst_of_one_lt μ hg hnc hgt h1 hα1 hα).ne'

end GeneralizedQuadratic

/-! ### Entropy (scale-invariant power-divergence) loss and Bayes estimation -/

section EntropyLoss

/-- Scale-invariant entropy loss $L_E(\theta, d) = (d / \theta)^p - p \log(d / \theta) - 1$ for
$p \ne 0$. -/
noncomputable def entropyLoss (p θ d : ℝ) : ℝ :=
  (d / θ) ^ p - p * Real.log (d / θ) - 1

/-- Definitional expansion of `entropyLoss`. -/
theorem entropyLoss_def (p θ d : ℝ) :
    entropyLoss p θ d = (d / θ) ^ p - p * Real.log (d / θ) - 1 := by rfl

/-- Pointwise evaluation of `entropyLoss`. -/
@[grind =]
theorem entropyLoss_apply (p θ d : ℝ) :
    entropyLoss p θ d = (d / θ) ^ p - p * Real.log (d / θ) - 1 := by rfl

/-- Entropy loss vanishes when the estimate equals a positive parameter. -/
@[simp]
theorem entropyLoss_self (p : ℝ) {θ : ℝ} (hθ : 0 < θ) : entropyLoss p θ θ = 0 := by
  simp [entropyLoss_def, hθ.ne']

/-- Entropy loss is nonnegative on positive parameters and positive decisions. -/
theorem entropyLoss_nonneg (p : ℝ) {θ d : ℝ} (hθ : 0 < θ) (hd : 0 < d) :
    0 ≤ entropyLoss p θ d := by
  have hpos : 0 < (d / θ) ^ p := Real.rpow_pos_of_pos (div_pos hd hθ) p
  have hlog : Real.log ((d / θ) ^ p) ≤ (d / θ) ^ p - 1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_rpow (div_pos hd hθ)] at hlog
  rw [entropyLoss_def]
  linarith

private lemma rpow_eq_one_of_pos_ne {u p : ℝ} (hu : 0 < u) (hp : p ≠ 0) (h : u ^ p = 1) :
    u = 1 := by
  have h1 : (u ^ p) ^ p⁻¹ = 1 ^ p⁻¹ := congrArg (· ^ p⁻¹) h
  rw [← Real.rpow_mul hu.le, mul_inv_cancel₀ hp, Real.rpow_one, Real.one_rpow] at h1
  exact h1

/-- For $p \ne 0$ and $\theta, d > 0$, `entropyLoss p θ d = 0` if and only if $d = \theta$. -/
theorem entropyLoss_eq_zero_iff {p : ℝ} (hp : p ≠ 0) {θ d : ℝ} (hθ : 0 < θ) (hd : 0 < d) :
    entropyLoss p θ d = 0 ↔ d = θ := by
  constructor
  · intro heq
    have hpos : 0 < (d / θ) ^ p := Real.rpow_pos_of_pos (div_pos hd hθ) p
    have hone : (d / θ) ^ p = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos hpos hne
      rw [Real.log_rpow (div_pos hd hθ)] at hlt
      rw [entropyLoss_def] at heq
      linarith
    exact (div_eq_one_iff_eq hθ.ne').1 (rpow_eq_one_of_pos_ne (div_pos hd hθ) hp hone)
  · rintro rfl
    exact entropyLoss_self p hθ

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Bayes estimator under entropy loss with exponent $p \ne 0$:
$\hat{\delta}_E = (\mathbb{E}_\mu[g^{-p}])^{-1/p}$. -/
noncomputable def entropyBayesEst (μ : Measure Θ) (p : ℝ) (g : Θ → ℝ) : ℝ :=
  (∫ θ, g θ ^ (-p) ∂μ) ^ (-p⁻¹)

/-- Definitional expansion of `entropyBayesEst`. -/
theorem entropyBayesEst_def (μ : Measure Θ) (p : ℝ) (g : Θ → ℝ) :
    entropyBayesEst μ p g = (∫ θ, g θ ^ (-p) ∂μ) ^ (-p⁻¹) := by rfl

/-- Posterior risk of decision $d$ under entropy loss with exponent $p$. -/
noncomputable def entropyRisk (μ : Measure Θ) (p : ℝ) (g : Θ → ℝ) (d : ℝ) : ℝ :=
  ∫ θ, entropyLoss p (g θ) d ∂μ

/-- Definitional expansion of `entropyRisk`. -/
theorem entropyRisk_def (μ : Measure Θ) (p : ℝ) (g : Θ → ℝ) (d : ℝ) :
    entropyRisk μ p g d = ∫ θ, entropyLoss p (g θ) d ∂μ := by rfl

/-- `entropyBayesEst μ p g` is strictly positive whenever $g > 0$ almost everywhere and $g^{-p}$ is
integrable on a probability space. -/
theorem entropyBayesEst_pos (μ : Measure Θ) [IsProbabilityMeasure μ] (p : ℝ) {g : Θ → ℝ}
    (hg : ∀ᵐ θ ∂μ, 0 < g θ) (hint : Integrable (fun θ ↦ g θ ^ (-p)) μ) :
    0 < entropyBayesEst μ p g :=
  Real.rpow_pos_of_pos (integral_rpow_pos μ hg (-p) hint) _

/-- Closed-form evaluation of `entropyRisk μ p g d` in terms of $\mathbb{E}_\mu[g^{-p}]$ and
$\mathbb{E}_\mu[\log g]$. -/
theorem entropyRisk_eq (μ : Measure Θ) [IsProbabilityMeasure μ] (p : ℝ) {g : Θ → ℝ}
    (hg : ∀ᵐ θ ∂μ, 0 < g θ) (hint_neg_p : Integrable (fun θ ↦ g θ ^ (-p)) μ)
    (hint_log : Integrable (fun θ ↦ Real.log (g θ)) μ) {d : ℝ} (hd : 0 < d) :
    entropyRisk μ p g d =
      d ^ p * (∫ θ, g θ ^ (-p) ∂μ) - p * Real.log d + p * (∫ θ, Real.log (g θ) ∂μ) - 1 := by
  have hfun : (fun θ ↦ entropyLoss p (g θ) d) =ᵐ[μ]
      fun θ ↦ ((d ^ p * g θ ^ (-p) - p * Real.log d) + p * Real.log (g θ)) - 1 := by
    filter_upwards [hg] with θ hθ
    rw [entropyLoss_def, Real.div_rpow hd.le hθ.le, div_eq_mul_inv, ← Real.rpow_neg hθ.le,
      Real.log_div hd.ne' hθ.ne']
    ring
  have hsub1 : Integrable (fun θ ↦ d ^ p * g θ ^ (-p) - p * Real.log d) μ :=
    (hint_neg_p.const_mul (d ^ p)).sub (integrable_const _)
  have hadd1 : Integrable (fun θ ↦ (d ^ p * g θ ^ (-p) - p * Real.log d) + p * Real.log (g θ)) μ :=
    hsub1.add (hint_log.const_mul p)
  rw [entropyRisk_def, integral_congr_ae hfun,
    integral_sub hadd1 (integrable_const _),
    integral_add hsub1 (hint_log.const_mul p),
    integral_sub (hint_neg_p.const_mul (d ^ p)) (integrable_const _)]
  simp_rw [integral_const_mul]
  simp

/-- Exact Bregman divergence identity for `entropyRisk` relative to `entropyBayesEst`. -/
theorem entropyRisk_sub_entropyBayesEst_eq (μ : Measure Θ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ≠ 0) {g : Θ → ℝ} (hg : ∀ᵐ θ ∂μ, 0 < g θ)
    (hint_neg_p : Integrable (fun θ ↦ g θ ^ (-p)) μ)
    (hint_log : Integrable (fun θ ↦ Real.log (g θ)) μ) {d : ℝ} (hd : 0 < d) :
    entropyRisk μ p g d - entropyRisk μ p g (entropyBayesEst μ p g) =
      (d / entropyBayesEst μ p g) ^ p - Real.log ((d / entropyBayesEst μ p g) ^ p) - 1 := by
  set d₀ := entropyBayesEst μ p g
  have hd₀ : 0 < d₀ := entropyBayesEst_pos μ p hg hint_neg_p
  have hI_pos : 0 < ∫ θ, g θ ^ (-p) ∂μ := integral_rpow_pos μ hg (-p) hint_neg_p
  have hd₀_pow : d₀ ^ p = (∫ θ, g θ ^ (-p) ∂μ)⁻¹ := by
    dsimp only [d₀]
    rw [entropyBayesEst_def, ← Real.rpow_mul hI_pos.le, neg_mul, inv_mul_cancel₀ hp,
      Real.rpow_neg_one]
  have hI_eq : ∫ θ, g θ ^ (-p) ∂μ = (d₀ ^ p)⁻¹ := by rw [hd₀_pow, inv_inv]
  rw [entropyRisk_eq μ p hg hint_neg_p hint_log hd,
    entropyRisk_eq μ p hg hint_neg_p hint_log hd₀,
    Real.log_rpow (div_pos hd hd₀), Real.log_div hd.ne' hd₀.ne',
    Real.div_rpow hd.le hd₀.le, hI_eq, mul_inv_cancel₀ (Real.rpow_pos_of_pos hd₀ p).ne',
    div_eq_mul_inv]
  ring

/-- Global Bayes optimality of `entropyBayesEst` over all positive decisions $d > 0$ for any
$p \ne 0$. -/
theorem entropyRisk_ge_entropyBayesEst (μ : Measure Θ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ≠ 0) {g : Θ → ℝ} (hg : ∀ᵐ θ ∂μ, 0 < g θ)
    (hint_neg_p : Integrable (fun θ ↦ g θ ^ (-p)) μ)
    (hint_log : Integrable (fun θ ↦ Real.log (g θ)) μ) {d : ℝ} (hd : 0 < d) :
    entropyRisk μ p g (entropyBayesEst μ p g) ≤ entropyRisk μ p g d := by
  have hd₀ : 0 < entropyBayesEst μ p g := entropyBayesEst_pos μ p hg hint_neg_p
  have hpos : 0 < (d / entropyBayesEst μ p g) ^ p := Real.rpow_pos_of_pos (div_pos hd hd₀) p
  have hsub := entropyRisk_sub_entropyBayesEst_eq μ hp hg hint_neg_p hint_log hd
  have hlog := Real.log_le_sub_one_of_pos hpos
  linarith

/-- Strict uniqueness of the entropy Bayes estimator among positive decisions $d > 0$. -/
theorem entropyRisk_eq_iff (μ : Measure Θ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ≠ 0) {g : Θ → ℝ} (hg : ∀ᵐ θ ∂μ, 0 < g θ)
    (hint_neg_p : Integrable (fun θ ↦ g θ ^ (-p)) μ)
    (hint_log : Integrable (fun θ ↦ Real.log (g θ)) μ) {d : ℝ} (hd : 0 < d) :
    entropyRisk μ p g d = entropyRisk μ p g (entropyBayesEst μ p g) ↔
      d = entropyBayesEst μ p g := by
  set d₀ := entropyBayesEst μ p g
  have hd₀ : 0 < d₀ := entropyBayesEst_pos μ p hg hint_neg_p
  constructor
  · intro heq
    have hsub := entropyRisk_sub_entropyBayesEst_eq μ hp hg hint_neg_p hint_log hd
    rw [heq, sub_self] at hsub
    have hpos : 0 < (d / d₀) ^ p := Real.rpow_pos_of_pos (div_pos hd hd₀) p
    have hone : (d / d₀) ^ p = 1 := by
      by_contra hne
      linarith [Real.log_lt_sub_one_of_pos hpos hne]
    exact (div_eq_one_iff_eq hd₀.ne').1 (rpow_eq_one_of_pos_ne (div_pos hd hd₀) hp hone)
  · rintro rfl
    rfl

/-- Exact posterior risk formula for `entropyBayesEst`:
$PR(\hat{\delta}_E) = p\,\mathbb{E}_\mu[\log g - \log \hat{\delta}_E]$. -/
theorem entropyRisk_entropyBayesEst_eq (μ : Measure Θ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ≠ 0) {g : Θ → ℝ} (hg : ∀ᵐ θ ∂μ, 0 < g θ)
    (hint_neg_p : Integrable (fun θ ↦ g θ ^ (-p)) μ)
    (hint_log : Integrable (fun θ ↦ Real.log (g θ)) μ) :
    entropyRisk μ p g (entropyBayesEst μ p g) =
      p * ∫ θ, (Real.log (g θ) - Real.log (entropyBayesEst μ p g)) ∂μ := by
  set d₀ := entropyBayesEst μ p g
  have hd₀ : 0 < d₀ := entropyBayesEst_pos μ p hg hint_neg_p
  have hI_pos : 0 < ∫ θ, g θ ^ (-p) ∂μ := integral_rpow_pos μ hg (-p) hint_neg_p
  have hd₀_pow : d₀ ^ p = (∫ θ, g θ ^ (-p) ∂μ)⁻¹ := by
    dsimp only [d₀]
    rw [entropyBayesEst_def, ← Real.rpow_mul hI_pos.le, neg_mul, inv_mul_cancel₀ hp,
      Real.rpow_neg_one]
  rw [entropyRisk_eq μ p hg hint_neg_p hint_log hd₀, hd₀_pow, inv_mul_cancel₀ hI_pos.ne',
    integral_sub hint_log (integrable_const _)]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul]
  ring

end EntropyLoss

/-! ### LINEX (linear-exponential) asymmetric loss and Bayes estimation -/

section LinexLoss

/-- LINEX (linear-exponential) asymmetric loss
$L_L(\theta, d) = \exp(r(d - \theta)) - r(d - \theta) - 1$ for $r \ne 0$. -/
noncomputable def linexLoss (r θ d : ℝ) : ℝ :=
  Real.exp (r * (d - θ)) - r * (d - θ) - 1

/-- Definitional expansion of `linexLoss`. -/
theorem linexLoss_def (r θ d : ℝ) :
    linexLoss r θ d = Real.exp (r * (d - θ)) - r * (d - θ) - 1 := by rfl

/-- Pointwise evaluation of `linexLoss`. -/
@[grind =]
theorem linexLoss_apply (r θ d : ℝ) :
    linexLoss r θ d = Real.exp (r * (d - θ)) - r * (d - θ) - 1 := by rfl

/-- LINEX loss vanishes when the estimate equals the parameter. -/
@[simp]
theorem linexLoss_self (r θ : ℝ) : linexLoss r θ θ = 0 := by
  simp [linexLoss_def]

/-- LINEX loss is everywhere nonnegative. -/
theorem linexLoss_nonneg (r θ d : ℝ) : 0 ≤ linexLoss r θ d := by
  rw [linexLoss_def]
  linarith [Real.add_one_le_exp (r * (d - θ))]

/-- For $r \ne 0$, `linexLoss r θ d = 0` if and only if $d = \theta$. -/
theorem linexLoss_eq_zero_iff {r : ℝ} (hr : r ≠ 0) (θ d : ℝ) :
    linexLoss r θ d = 0 ↔ d = θ := by
  constructor
  · intro heq
    rw [linexLoss_def] at heq
    have hzero : r * (d - θ) = 0 := by
      by_contra hne
      linarith [Real.add_one_lt_exp hne]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hr)
  · rintro rfl
    exact linexLoss_self r d

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Bayes estimator under LINEX loss with asymmetry parameter $r \ne 0$:
$\hat{\delta}_L = -r^{-1}\log \mathbb{E}_\mu[\exp(-r g)]$. -/
noncomputable def linexBayesEst (μ : Measure Θ) (r : ℝ) (g : Θ → ℝ) : ℝ :=
  -(r⁻¹) * Real.log (∫ θ, Real.exp (-r * g θ) ∂μ)

/-- Definitional expansion of `linexBayesEst`. -/
theorem linexBayesEst_def (μ : Measure Θ) (r : ℝ) (g : Θ → ℝ) :
    linexBayesEst μ r g = -(r⁻¹) * Real.log (∫ θ, Real.exp (-r * g θ) ∂μ) := by rfl

/-- Posterior risk of decision $d$ under LINEX loss with parameter $r$. -/
noncomputable def linexRisk (μ : Measure Θ) (r : ℝ) (g : Θ → ℝ) (d : ℝ) : ℝ :=
  ∫ θ, linexLoss r (g θ) d ∂μ

/-- Definitional expansion of `linexRisk`. -/
theorem linexRisk_def (μ : Measure Θ) (r : ℝ) (g : Θ → ℝ) (d : ℝ) :
    linexRisk μ r g d = ∫ θ, linexLoss r (g θ) d ∂μ := by rfl

/-- Closed-form evaluation of `linexRisk μ r g d` in terms of $\mathbb{E}_\mu[\exp(-rg)]$ and
$\mathbb{E}_\mu[g]$. -/
theorem linexRisk_eq (μ : Measure Θ) [IsProbabilityMeasure μ] (r : ℝ) {g : Θ → ℝ}
    (hint_exp : Integrable (fun θ ↦ Real.exp (-r * g θ)) μ)
    (hint_id : Integrable g μ) (d : ℝ) :
    linexRisk μ r g d =
      Real.exp (r * d) * (∫ θ, Real.exp (-r * g θ) ∂μ) - r * d +
        r * (∫ θ, g θ ∂μ) - 1 := by
  have hfun : (fun θ ↦ linexLoss r (g θ) d) =
      fun θ ↦ ((Real.exp (r * d) * Real.exp (-r * g θ) - r * d) + r * g θ) - 1 := by
    ext θ
    rw [linexLoss_def, ← Real.exp_add]
    ring_nf
  have hsub1 : Integrable (fun θ ↦ Real.exp (r * d) * Real.exp (-r * g θ) - r * d) μ :=
    (hint_exp.const_mul (Real.exp (r * d))).sub (integrable_const _)
  have hadd1 : Integrable
      (fun θ ↦ (Real.exp (r * d) * Real.exp (-r * g θ) - r * d) + r * g θ) μ :=
    hsub1.add (hint_id.const_mul r)
  rw [linexRisk_def, hfun,
    integral_sub hadd1 (integrable_const _),
    integral_add hsub1 (hint_id.const_mul r),
    integral_sub (hint_exp.const_mul (Real.exp (r * d))) (integrable_const _)]
  simp_rw [integral_const_mul]
  simp

private lemma integral_exp_neg_mul_pos (μ : Measure Θ) [IsProbabilityMeasure μ] (r : ℝ)
    {g : Θ → ℝ} (hint_exp : Integrable (fun θ ↦ Real.exp (-r * g θ)) μ) :
    0 < ∫ θ, Real.exp (-r * g θ) ∂μ := by
  refine (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun θ ↦ (Real.exp_pos _).le) hint_exp).2 ?_
  have hsupp : Function.support (fun θ ↦ Real.exp (-r * g θ)) = (Set.univ : Set Θ) := by
    ext θ
    simp only [Function.mem_support, Set.mem_univ]
    exact iff_true_intro (Real.exp_pos _).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Exact Bregman divergence identity for `linexRisk` relative to `linexBayesEst`. -/
theorem linexRisk_sub_linexBayesEst_eq (μ : Measure Θ) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : r ≠ 0) {g : Θ → ℝ} (hint_exp : Integrable (fun θ ↦ Real.exp (-r * g θ)) μ)
    (hint_id : Integrable g μ) (d : ℝ) :
    linexRisk μ r g d - linexRisk μ r g (linexBayesEst μ r g) =
      Real.exp (r * (d - linexBayesEst μ r g)) - r * (d - linexBayesEst μ r g) - 1 := by
  set d₀ := linexBayesEst μ r g
  have hJ_pos : 0 < ∫ θ, Real.exp (-r * g θ) ∂μ := integral_exp_neg_mul_pos μ r hint_exp
  have hd₀_exp : Real.exp (r * d₀) = (∫ θ, Real.exp (-r * g θ) ∂μ)⁻¹ := by
    have hrd₀ : r * d₀ = -Real.log (∫ θ, Real.exp (-r * g θ) ∂μ) := by
      dsimp only [d₀]
      rw [linexBayesEst_def]
      calc r * (-(r⁻¹) * Real.log (∫ θ, Real.exp (-r * g θ) ∂μ))
          = -(r * r⁻¹) * Real.log (∫ θ, Real.exp (-r * g θ) ∂μ) := by ring
      _ = -Real.log (∫ θ, Real.exp (-r * g θ) ∂μ) := by rw [mul_inv_cancel₀ hr, neg_one_mul]
    rw [hrd₀, Real.exp_neg, Real.exp_log hJ_pos]
  have hJ_eq : ∫ θ, Real.exp (-r * g θ) ∂μ = (Real.exp (r * d₀))⁻¹ := by
    rw [hd₀_exp, inv_inv]
  rw [linexRisk_eq μ r hint_exp hint_id d, linexRisk_eq μ r hint_exp hint_id d₀,
    hJ_eq, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_sub r d d₀, Real.exp_sub, div_eq_mul_inv]
  ring

/-- Global Bayes optimality of `linexBayesEst` over all real decisions $d \in \mathbb{R}$ for any
$r \ne 0$. -/
theorem linexRisk_ge_linexBayesEst (μ : Measure Θ) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : r ≠ 0) {g : Θ → ℝ} (hint_exp : Integrable (fun θ ↦ Real.exp (-r * g θ)) μ)
    (hint_id : Integrable g μ) (d : ℝ) :
    linexRisk μ r g (linexBayesEst μ r g) ≤ linexRisk μ r g d := by
  have hsub := linexRisk_sub_linexBayesEst_eq μ hr hint_exp hint_id d
  have hexp := Real.add_one_le_exp (r * (d - linexBayesEst μ r g))
  linarith

/-- Strict uniqueness of the LINEX Bayes estimator over all $d \in \mathbb{R}$. -/
theorem linexRisk_eq_iff (μ : Measure Θ) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : r ≠ 0) {g : Θ → ℝ} (hint_exp : Integrable (fun θ ↦ Real.exp (-r * g θ)) μ)
    (hint_id : Integrable g μ) (d : ℝ) :
    linexRisk μ r g d = linexRisk μ r g (linexBayesEst μ r g) ↔
      d = linexBayesEst μ r g := by
  set d₀ := linexBayesEst μ r g
  constructor
  · intro heq
    have hsub := linexRisk_sub_linexBayesEst_eq μ hr hint_exp hint_id d
    rw [heq, sub_self] at hsub
    have hzero : r * (d - d₀) = 0 := by
      by_contra hne
      linarith [Real.add_one_lt_exp hne]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hr)
  · rintro rfl
    rfl

/-- Exact posterior risk formula for `linexBayesEst`:
$PR(\hat{\delta}_L) = r(\mathbb{E}_\mu[g] - \hat{\delta}_L)$. -/
theorem linexRisk_linexBayesEst_eq (μ : Measure Θ) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : r ≠ 0) {g : Θ → ℝ} (hint_exp : Integrable (fun θ ↦ Real.exp (-r * g θ)) μ)
    (hint_id : Integrable g μ) :
    linexRisk μ r g (linexBayesEst μ r g) =
      r * ((∫ θ, g θ ∂μ) - linexBayesEst μ r g) := by
  set d₀ := linexBayesEst μ r g
  have hJ_pos : 0 < ∫ θ, Real.exp (-r * g θ) ∂μ := integral_exp_neg_mul_pos μ r hint_exp
  have hd₀_exp : Real.exp (r * d₀) = (∫ θ, Real.exp (-r * g θ) ∂μ)⁻¹ := by
    have hrd₀ : r * d₀ = -Real.log (∫ θ, Real.exp (-r * g θ) ∂μ) := by
      dsimp only [d₀]
      rw [linexBayesEst_def]
      calc r * (-(r⁻¹) * Real.log (∫ θ, Real.exp (-r * g θ) ∂μ))
          = -(r * r⁻¹) * Real.log (∫ θ, Real.exp (-r * g θ) ∂μ) := by ring
      _ = -Real.log (∫ θ, Real.exp (-r * g θ) ∂μ) := by rw [mul_inv_cancel₀ hr, neg_one_mul]
    rw [hrd₀, Real.exp_neg, Real.exp_log hJ_pos]
  rw [linexRisk_eq μ r hint_exp hint_id d₀, hd₀_exp, inv_mul_cancel₀ hJ_pos.ne']
  ring

/-- For any $\alpha \ne 1$ and $r \ne 0$ on a non-degenerate positive random variable, substituting
`powerQuadBayesEst μ g α` for the posterior mean in $r(\mathbb{E}_\mu[g] - \hat{\delta}_L)$
disagrees strictly with `linexRisk μ r g (linexBayesEst μ r g)`. -/
theorem linexRisk_linexBayesEst_ne_powerQuad_diff (μ : Measure Θ) [IsProbabilityMeasure μ]
    {g : Θ → ℝ} (hg : ∀ᵐ θ ∂μ, 0 < g θ) (hnc : ¬ ∃ c : ℝ, g =ᵐ[μ] fun _ ↦ c)
    {α r : ℝ} (hα : α ≠ 1) (hr : r ≠ 0) (h1 : Integrable g μ)
    (hα1 : Integrable (fun θ ↦ g θ ^ (α - 1)) μ) (hα_int : Integrable (fun θ ↦ g θ ^ α) μ)
    (hint_exp : Integrable (fun θ ↦ Real.exp (-r * g θ)) μ) :
    r * (powerQuadBayesEst μ g α - linexBayesEst μ r g) ≠
      linexRisk μ r g (linexBayesEst μ r g) := by
  rw [linexRisk_linexBayesEst_eq μ hr hint_exp h1]
  intro heq
  have hsub_eq : powerQuadBayesEst μ g α - linexBayesEst μ r g =
      (∫ θ, g θ ∂μ) - linexBayesEst μ r g :=
    mul_left_cancel₀ hr heq
  have hest_eq : powerQuadBayesEst μ g α = ∫ θ, g θ ∂μ := sub_left_inj.mp hsub_eq
  exact powerQuadBayesEst_ne_integral_of_ne_one μ hg hnc hα h1 hα1 hα_int hest_eq

end LinexLoss

/-! ### Pitman closeness dominance -/

section PitmanCloseness

/-- Estimator $\theta_1$ dominates estimator $\theta_2$ in the sense of Pitman's closeness criterion
over parameter set $\Theta \subseteq \mathbb{R}$ under parametric family $\{P_\theta\}_{\theta \in
\Theta}$ if $\mathbb{P}_\theta(|\theta_1 - \theta| < |\theta_2 - \theta|) > 1/2$ for all
$\theta \in \Theta$. -/
def PitmanDominates {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) (Θ : Set ℝ) (θ₁ θ₂ : Ω → ℝ) : Prop :=
  ∀ θ ∈ Θ, (1 / 2 : ℝ) < (P θ).real {ω | |θ₁ ω - θ| < |θ₂ ω - θ|}

/-- Definitional expansion of `PitmanDominates`. -/
theorem pitmanDominates_def {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) (Θ : Set ℝ) (θ₁ θ₂ : Ω → ℝ) :
    PitmanDominates P Θ θ₁ θ₂ ↔
      ∀ θ ∈ Θ, (1 / 2 : ℝ) < (P θ).real {ω | |θ₁ ω - θ| < |θ₂ ω - θ|} := by rfl

/-- Pitman closeness dominance is irreflexive whenever the parameter set $\Theta$ is nonempty. -/
theorem not_pitmanDominates_self {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) {Θ : Set ℝ} (hΘ : Θ.Nonempty) (θ₁ : Ω → ℝ) :
    ¬ PitmanDominates P Θ θ₁ θ₁ := by
  intro h
  obtain ⟨θ₀, hθ₀⟩ := hΘ
  have hlt := h θ₀ hθ₀
  simp only [lt_self_iff_false, Set.ofPred_false, measureReal_empty] at hlt
  norm_num at hlt

end PitmanCloseness

end ProbabilityTheory

namespace Statistics

/-- Empirical integrated mean-square error
$\mathrm{IMSE} = \frac{1}{N} \sum_{i=1}^N (\hat{\theta}_i - \theta)^2$ of $N$ Monte Carlo
replicates `est : Fin N → ℝ` against true scalar parameter `truth : ℝ`. -/
noncomputable def empiricalMSE {N : ℕ} (est : Fin N → ℝ) (truth : ℝ) : ℝ :=
  (∑ i : Fin N, (est i - truth) ^ 2) / N

/-- Definitional expansion of `Statistics.empiricalMSE`. -/
theorem empiricalMSE_def {N : ℕ} (est : Fin N → ℝ) (truth : ℝ) :
    empiricalMSE est truth = (∑ i : Fin N, (est i - truth) ^ 2) / N := by rfl

/-- `Statistics.empiricalMSE` coincides with `PaperLib.Statistics.sampleMSE` over `Finset.univ`. -/
theorem empiricalMSE_eq_sampleMSE {N : ℕ} (est : Fin N → ℝ) (truth : ℝ) :
    empiricalMSE est truth = PaperLib.Statistics.sampleMSE Finset.univ est (fun _ ↦ truth) := by
  simp [empiricalMSE_def, PaperLib.Statistics.sampleMSE_apply, div_eq_inv_mul]

/-- `Statistics.empiricalMSE` is always nonnegative. -/
theorem empiricalMSE_nonneg {N : ℕ} (est : Fin N → ℝ) (truth : ℝ) :
    0 ≤ empiricalMSE est truth := by
  rw [empiricalMSE_eq_sampleMSE]
  exact PaperLib.Statistics.sampleMSE_nonneg Finset.univ est (fun _ ↦ truth)

end Statistics
