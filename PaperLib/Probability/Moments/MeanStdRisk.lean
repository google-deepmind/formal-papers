module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Mean–Standard-Deviation Risk Functional, Sensitivity Weights, and Pareto Trade-Offs

Reusable probability-theoretic and analytic infrastructure for the mean–standard-deviation risk
functional $\mathcal{R}_\alpha(X) = \mathbb{E}[X] + \alpha \sqrt{\mathrm{Var}(X)}$, its smoothed
regularization $\mathcal{R}_{\alpha,\delta}(X) = \mathbb{E}[X] + \alpha(\sqrt{\mathrm{Var}(X) +
\delta^2} - \delta)$, and their dual sensitivity weights on general probability spaces and finite
quadrature / Monte Carlo ensembles: coherent-risk algebraic and convex properties, dual weight
moments and Euler representation, first-order differentiation (including an $L^2$-dominated
differentiation bridge), measurability-free finite-ensemble calculus, Pareto trade-off
monotonicity, and concrete `Fin 2` witnesses (positive-variance active derivative vs.
zero-variance non-differentiability).

## Main declarations

- `ProbabilityTheory.meanStdRisk`, `ProbabilityTheory.meanStdWeight`,
  `ProbabilityTheory.meanStdRiskSmooth`, `ProbabilityTheory.meanStdWeightSmooth`:
  general risk functionals and dual sensitivity weights.
- `ProbabilityTheory.meanStdRisk_const`, `ProbabilityTheory.meanStdRisk_add_const`,
  `ProbabilityTheory.meanStdRiskSmooth_add_const`, `ProbabilityTheory.meanStdRisk_const_mul`,
  `ProbabilityTheory.meanStdRisk_mono_alpha`, `ProbabilityTheory.meanStdRiskSmooth_le_meanStdRisk`,
  `ProbabilityTheory.le_meanStdRiskSmooth`, `ProbabilityTheory.sqrt_variance_add_le`,
  `ProbabilityTheory.meanStdRisk_add_le`, `ProbabilityTheory.meanStdRisk_convex`:
  coherent-risk algebraic, approximation, subadditivity, and convexity laws.
- `ProbabilityTheory.integral_meanStdWeight`, `ProbabilityTheory.integral_meanStdWeightSmooth`,
  `ProbabilityTheory.variance_meanStdWeight`,
  `ProbabilityTheory.integral_meanStdWeight_mul_eq_meanStdRisk`:
  dual sensitivity weight moments and Euler representation.
- `ProbabilityTheory.hasDerivAt_variance_zero`,
  `ProbabilityTheory.hasDerivAt_sqrt_variance_zero`,
  `ProbabilityTheory.hasDerivAt_meanStdRisk_zero`,
  `ProbabilityTheory.hasDerivAt_meanStdRiskSmooth_zero`,
  `ProbabilityTheory.hasDerivAt_variance_zero_of_dominated`,
  `ProbabilityTheory.hasDerivAt_meanStdRisk_zero_of_dominated`,
  `ProbabilityTheory.hasDerivAt_meanStdRiskSmooth_zero_of_dominated`:
  first-order differentiation on general probability spaces.
- `ProbabilityTheory.finMean`, `ProbabilityTheory.finVariance`,
  `ProbabilityTheory.finMeanStdRisk`, `ProbabilityTheory.finMeanStdWeight`,
  `ProbabilityTheory.finMeanStdRiskSmooth`, `ProbabilityTheory.finMeanStdWeightSmooth`,
  `ProbabilityTheory.finVariance_nonneg`, `ProbabilityTheory.finVariance_eq_sub_sq`,
  `ProbabilityTheory.finMean_finMeanStdWeight`,
  `ProbabilityTheory.finMean_finMeanStdWeightSmooth`,
  `ProbabilityTheory.finMean_finMeanStdWeight_mul`,
  `ProbabilityTheory.hasDerivAt_finMean`, `ProbabilityTheory.hasDerivAt_finVariance`,
  `ProbabilityTheory.hasDerivAt_finMeanStdRisk`,
  `ProbabilityTheory.hasDerivAt_finMeanStdRiskSmooth`:
  finite-ensemble specialization and measurability-free exact derivatives.
- `ProbabilityTheory.pareto_stdDev_antitone`, `ProbabilityTheory.pareto_mean_monotone`,
  `ProbabilityTheory.finPareto_stdDev_antitone`, `ProbabilityTheory.finPareto_mean_monotone`:
  Pareto trade-off monotonicity theorems.
- `ProbabilityTheory.finVariance_twoPoint_uniform`,
  `ProbabilityTheory.finMeanStdRisk_twoPoint_uniform`,
  `ProbabilityTheory.hasDerivAt_finMeanStdRisk_twoPoint_uniform`,
  `ProbabilityTheory.not_differentiableAt_sqrt_finVariance_zero`,
  `ProbabilityTheory.not_differentiableAt_finMeanStdRisk_zero`,
  `ProbabilityTheory.hasDerivAt_finMeanStdRiskSmooth_zero_variance`:
  concrete `Fin 2` positive and zero-variance boundary witnesses.

## References

* Pierre Clavier, Stéphanie Allassonière, Erwan Le Pennec, *Robust Reinforcement Learning with
  Distributional Risk-averse formulation*, arXiv:2206.06841 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Topology

namespace ProbabilityTheory

/-! ### General probability-space definitions and coherent-risk API -/

section GeneralDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean–standard-deviation risk functional
$\mathcal{R}_\alpha(X) = \int X\,d\mu + \alpha \sqrt{\mathrm{Var}_\mu(X)}$. -/
noncomputable def meanStdRisk (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∫ ω, X ω ∂μ) + α * √(variance X μ)

/-- The dual sensitivity weight
$r_\alpha(X)(\omega) = 1 + \frac{\alpha}{\sqrt{\mathrm{Var}_\mu(X)}}(X(\omega) - \int X\,d\mu)$
associated with `meanStdRisk`. -/
noncomputable def meanStdWeight (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) (ω : Ω) : ℝ :=
  1 + (α / √(variance X μ)) * (X ω - ∫ ω', X ω' ∂μ)

/-- The smoothed mean–standard-deviation risk functional
$\mathcal{R}_{\alpha,\delta}(X) = \int X\,d\mu + \alpha (\sqrt{\mathrm{Var}_\mu(X) + \delta^2}
- \delta)$. -/
noncomputable def meanStdRiskSmooth (δ α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∫ ω, X ω ∂μ) + α * (√(variance X μ + δ ^ 2) - δ)

/-- The smoothed dual sensitivity weight
$1 + (\alpha / \sqrt{\mathrm{Var}_\mu(X) + \delta^2})(X(\omega) - \int X\,d\mu)$
associated with `meanStdRiskSmooth`. -/
noncomputable def meanStdWeightSmooth (δ α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) (ω : Ω) : ℝ :=
  1 + (α / √(variance X μ + δ ^ 2)) * (X ω - ∫ ω', X ω' ∂μ)

lemma meanStdRisk_def (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    meanStdRisk α X μ = (∫ ω, X ω ∂μ) + α * √(variance X μ) := rfl

lemma meanStdWeight_def (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) (ω : Ω) :
    meanStdWeight α X μ ω = 1 + (α / √(variance X μ)) * (X ω - ∫ ω', X ω' ∂μ) := rfl

lemma meanStdRiskSmooth_def (δ α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    meanStdRiskSmooth δ α X μ = (∫ ω, X ω ∂μ) + α * (√(variance X μ + δ ^ 2) - δ) := rfl

lemma meanStdWeightSmooth_def (δ α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) (ω : Ω) :
    meanStdWeightSmooth δ α X μ ω =
      1 + (α / √(variance X μ + δ ^ 2)) * (X ω - ∫ ω', X ω' ∂μ) := rfl

@[simp] lemma meanStdRisk_zero_alpha (X : Ω → ℝ) (μ : Measure Ω) :
    meanStdRisk 0 X μ = ∫ ω, X ω ∂μ := by simp [meanStdRisk]

@[simp] lemma meanStdWeight_zero_alpha (X : Ω → ℝ) (μ : Measure Ω) (ω : Ω) :
    meanStdWeight 0 X μ ω = 1 := by simp [meanStdWeight]

@[simp] lemma meanStdRiskSmooth_zero_delta (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    meanStdRiskSmooth 0 α X μ = meanStdRisk α X μ := by simp [meanStdRiskSmooth, meanStdRisk]

@[simp] lemma meanStdRiskSmooth_zero_alpha (δ : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    meanStdRiskSmooth δ 0 X μ = ∫ ω, X ω ∂μ := by simp [meanStdRiskSmooth]

@[simp] lemma meanStdWeightSmooth_zero_delta (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) (ω : Ω) :
    meanStdWeightSmooth 0 α X μ ω = meanStdWeight α X μ ω := by
  simp [meanStdWeightSmooth, meanStdWeight]

@[simp] lemma meanStdWeightSmooth_zero_alpha (δ : ℝ) (X : Ω → ℝ) (μ : Measure Ω) (ω : Ω) :
    meanStdWeightSmooth δ 0 X μ ω = 1 := by simp [meanStdWeightSmooth]

/-- Positive homogeneity of `meanStdRisk` for any nonnegative scalar `c`. -/
theorem meanStdRisk_const_mul (α : ℝ) {c : ℝ} (hc : 0 ≤ c) (X : Ω → ℝ) (μ : Measure Ω) :
    meanStdRisk α (fun ω ↦ c * X ω) μ = c * meanStdRisk α X μ := by
  rw [meanStdRisk_def, meanStdRisk_def, integral_const_mul, variance_const_mul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  ring

/-- Monotonicity of `meanStdRisk` in the risk-aversion weight `α`. -/
theorem meanStdRisk_mono_alpha {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (X : Ω → ℝ) (μ : Measure Ω) :
    meanStdRisk α₁ X μ ≤ meanStdRisk α₂ X μ := by
  rw [meanStdRisk_def, meanStdRisk_def]; gcongr

/-- For `0 ≤ δ` and `0 ≤ α`, the smoothed risk functional never exceeds the unsmoothed risk
functional: `meanStdRiskSmooth δ α X μ ≤ meanStdRisk α X μ`. -/
theorem meanStdRiskSmooth_le_meanStdRisk {δ α : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (X : Ω → ℝ) (μ : Measure Ω) :
    meanStdRiskSmooth δ α X μ ≤ meanStdRisk α X μ := by
  rw [meanStdRiskSmooth_def, meanStdRisk_def]
  have hsq : √(variance X μ + δ ^ 2) ≤ √(variance X μ) + δ := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) hδ)]
    apply Real.sqrt_le_sqrt
    have hcross : 0 ≤ 2 * √(variance X μ) * δ := by positivity
    nlinarith [Real.sq_sqrt (variance_nonneg X μ)]
  nlinarith

/-- For `0 ≤ δ` and `0 ≤ α`, the smoothed risk functional is bounded below by the expectation and
lies within `α * δ` of `meanStdRisk α X μ`. -/
theorem le_meanStdRiskSmooth {δ α : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (X : Ω → ℝ) (μ : Measure Ω) :
    max (∫ ω, X ω ∂μ) (meanStdRisk α X μ - α * δ) ≤ meanStdRiskSmooth δ α X μ := by
  rw [meanStdRiskSmooth_def, meanStdRisk_def, max_le_iff]
  constructor
  · have h1 : δ ≤ √(variance X μ + δ ^ 2) :=
      calc δ = √(δ ^ 2) := (Real.sqrt_sq hδ).symm
        _ ≤ √(variance X μ + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [variance_nonneg X μ])
    nlinarith
  · have h2 : √(variance X μ) ≤ √(variance X μ + δ ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    nlinarith

private lemma variance_const_prob {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) :
    variance (fun _ : Ω ↦ c) μ = 0 := by
  rw [variance_eq_integral aemeasurable_const]; simp

/-- On a probability space, `meanStdRisk α` evaluates any constant random variable `c` to `c`. -/
@[simp] theorem meanStdRisk_const {μ : Measure Ω} [IsProbabilityMeasure μ] (α c : ℝ) :
    meanStdRisk α (fun _ ↦ c) μ = c := by
  simp [meanStdRisk, variance_const_prob]

/-- Translation equivariance of `meanStdRisk` on a probability space. -/
theorem meanStdRisk_add_const {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Integrable X μ) (α c : ℝ) :
    meanStdRisk α (fun ω ↦ X ω + c) μ = meanStdRisk α X μ + c := by
  rw [meanStdRisk_def, meanStdRisk_def, integral_add hX (integrable_const c),
    variance_add_const hX.aestronglyMeasurable c]
  simp [add_assoc, add_comm]

/-- Translation equivariance of `meanStdRiskSmooth` on a probability space. -/
theorem meanStdRiskSmooth_add_const {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Integrable X μ) (δ α c : ℝ) :
    meanStdRiskSmooth δ α (fun ω ↦ X ω + c) μ = meanStdRiskSmooth δ α X μ + c := by
  rw [meanStdRiskSmooth_def, meanStdRiskSmooth_def, integral_add hX (integrable_const c),
    variance_add_const hX.aestronglyMeasurable c]
  simp [add_assoc, add_comm]

private lemma covariance_le_sqrt_mul_sqrt {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    covariance X Y μ ≤ √(variance X μ) * √(variance Y μ) := by
  have hquad : ∀ t : ℝ, 0 ≤ variance X μ - 2 * t * covariance X Y μ + t ^ 2 * variance Y μ := by
    intro t
    have hnonneg : 0 ≤ variance (fun ω ↦ X ω - t * Y ω) μ := variance_nonneg _ μ
    have hsub := variance_fun_sub hX (hY.const_mul t)
    rw [covariance_const_mul_right, variance_const_mul] at hsub
    linarith
  have hsq : covariance X Y μ ^ 2 ≤ variance X μ * variance Y μ := by
    by_cases hY0 : variance Y μ = 0
    · have hcov0 : covariance X Y μ = 0 := by
        by_contra hne
        have hlt := hquad ((variance X μ + 1) / (2 * covariance X Y μ))
        rw [hY0, mul_zero, add_zero] at hlt
        have hmul : 2 * ((variance X μ + 1) / (2 * covariance X Y μ)) * covariance X Y μ =
            variance X μ + 1 := by field_simp [mul_ne_zero two_ne_zero hne]
        linarith
      simp [hcov0, hY0]
    · have hYpos : 0 < variance Y μ := lt_of_le_of_ne (variance_nonneg Y μ) (Ne.symm hY0)
      have hspec := hquad (covariance X Y μ / variance Y μ)
      have hcalc : variance X μ - 2 * (covariance X Y μ / variance Y μ) * covariance X Y μ +
          (covariance X Y μ / variance Y μ) ^ 2 * variance Y μ =
          (variance X μ * variance Y μ - covariance X Y μ ^ 2) / variance Y μ := by
        field_simp [hY0]; ring
      rw [hcalc] at hspec
      have hnum := mul_nonneg hspec hYpos.le
      rw [div_mul_cancel₀ _ hY0] at hnum
      linarith
  calc covariance X Y μ ≤ |covariance X Y μ| := le_abs_self _
    _ = √(covariance X Y μ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √(variance X μ * variance Y μ) := Real.sqrt_le_sqrt hsq
    _ = √(variance X μ) * √(variance Y μ) := Real.sqrt_mul (variance_nonneg X μ) _

/-- Subadditivity of the standard deviation on any finite measure space:
`√(variance (X + Y) μ) ≤ √(variance X μ) + √(variance Y μ)`. -/
theorem sqrt_variance_add_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    √(variance (X + Y) μ) ≤ √(variance X μ) + √(variance Y μ) := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [variance_add hX hY]
  have hcov := covariance_le_sqrt_mul_sqrt hX hY
  nlinarith [Real.sq_sqrt (variance_nonneg X μ), Real.sq_sqrt (variance_nonneg Y μ)]

/-- Subadditivity of `meanStdRisk` for `0 ≤ α` and square-integrable random variables. -/
theorem meanStdRisk_add_le {μ : Measure Ω} [IsFiniteMeasure μ] {α : ℝ} (hα : 0 ≤ α)
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    meanStdRisk α (X + Y) μ ≤ meanStdRisk α X μ + meanStdRisk α Y μ := by
  rw [meanStdRisk_def, meanStdRisk_def, meanStdRisk_def]
  simp_rw [Pi.add_apply]
  rw [integral_add (hX.integrable one_le_two) (hY.integrable one_le_two)]
  nlinarith [sqrt_variance_add_le hX hY]

/-- Convexity of `meanStdRisk` for `0 ≤ α` on $L^2(\mu)$. -/
theorem meanStdRisk_convex {μ : Measure Ω} [IsFiniteMeasure μ] {α t : ℝ}
    (hα : 0 ≤ α) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    meanStdRisk α (fun ω ↦ t * X ω + (1 - t) * Y ω) μ ≤
      t * meanStdRisk α X μ + (1 - t) * meanStdRisk α Y μ := by
  have hadd := meanStdRisk_add_le hα (hX.const_mul t) (hY.const_mul (1 - t))
  rw [meanStdRisk_const_mul α ht0, meanStdRisk_const_mul α (sub_nonneg.mpr ht1)] at hadd
  exact hadd

end GeneralDefs

/-! ### Dual sensitivity weight moments and Euler representation -/

section DualWeights

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integral_one_add_mul_centered {X : Ω → ℝ} (hX : Integrable X μ) (c : ℝ) :
    ∫ ω, (1 + c * (X ω - ∫ ω', X ω' ∂μ)) ∂μ = 1 := by
  have hsub : Integrable (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) μ := hX.sub (integrable_const _)
  rw [integral_add (integrable_const 1) (hsub.const_mul c), integral_const_mul,
    integral_sub hX (integrable_const _)]
  simp

/-- The dual sensitivity weight `meanStdWeight α X μ` has expectation `1`. -/
theorem integral_meanStdWeight {X : Ω → ℝ} (hX : Integrable X μ) (α : ℝ) :
    ∫ ω, meanStdWeight α X μ ω ∂μ = 1 :=
  integral_one_add_mul_centered hX _

/-- The smoothed dual sensitivity weight `meanStdWeightSmooth δ α X μ` has expectation `1`. -/
theorem integral_meanStdWeightSmooth {X : Ω → ℝ} (hX : Integrable X μ) (δ α : ℝ) :
    ∫ ω, meanStdWeightSmooth δ α X μ ω ∂μ = 1 :=
  integral_one_add_mul_centered hX _

/-- When `0 < variance X μ`, the dual sensitivity weight `meanStdWeight α X μ` has variance
`α ^ 2`. -/
theorem variance_meanStdWeight {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hvar : 0 < variance X μ) (α : ℝ) :
    variance (meanStdWeight α X μ) μ = α ^ 2 := by
  have hdef : meanStdWeight α X μ =
      fun ω ↦ 1 + (α / √(variance X μ)) * (X ω - ∫ ω', X ω' ∂μ) := rfl
  have hm : AEStronglyMeasurable
      (fun ω ↦ (α / √(variance X μ)) * (X ω - ∫ ω', X ω' ∂μ)) μ :=
    (hX.sub aestronglyMeasurable_const).const_mul _
  rw [hdef, variance_const_add hm 1, variance_const_mul, variance_sub_const hX _,
    div_pow, Real.sq_sqrt hvar.le]
  exact div_mul_cancel₀ (α ^ 2) hvar.ne'

/-- Euler representation of `meanStdRisk`: for `X ∈ L²(μ)` with `0 < variance X μ`,
`∫ ω, meanStdWeight α X μ ω * X ω ∂μ = meanStdRisk α X μ`. -/
theorem integral_meanStdWeight_mul_eq_meanStdRisk {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (hvar : 0 < variance X μ) (α : ℝ) :
    ∫ ω, meanStdWeight α X μ ω * X ω ∂μ = meanStdRisk α X μ := by
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hsub : MemLp (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) 2 μ := hX.sub (memLp_const _)
  have hprod : Integrable (fun ω ↦ (X ω - ∫ ω', X ω' ∂μ) * X ω) μ := hsub.integrable_mul hX
  have hrew : (fun ω ↦ meanStdWeight α X μ ω * X ω) =
      fun ω ↦ X ω + (α / √(variance X μ)) * ((X ω - ∫ ω', X ω' ∂μ) * X ω) := by
    ext ω; rw [meanStdWeight_def]; ring
  have hcov : ∫ ω, (X ω - ∫ ω', X ω' ∂μ) * X ω ∂μ = variance X μ := by
    have hsplit : (fun ω ↦ (X ω - ∫ ω', X ω' ∂μ) * X ω) =
        fun ω ↦ (X ω - ∫ ω', X ω' ∂μ) ^ 2 + (∫ ω', X ω' ∂μ) * (X ω - ∫ ω', X ω' ∂μ) := by
      ext ω; ring
    rw [hsplit, integral_add hsub.integrable_sq ((hsub.integrable one_le_two).const_mul _),
      ← variance_eq_integral hX.aemeasurable, integral_const_mul,
      integral_sub hX1 (integrable_const _)]
    simp
  rw [hrew, integral_add hX1 (hprod.const_mul _), integral_const_mul, hcov, meanStdRisk_def]
  have hsq : √(variance X μ) ≠ 0 := (Real.sqrt_pos.mpr hvar).ne'
  have hdiv : α / √(variance X μ) * variance X μ = α * √(variance X μ) := by
    rw [div_mul_eq_mul_div, div_eq_iff hsq, mul_assoc, Real.mul_self_sqrt hvar.le]
  rw [hdiv]

end DualWeights

/-! ### First-order differentiation on general probability spaces -/

section GeneralDifferentiation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- First-order derivative of `t ↦ variance (X t) μ` at `0` from the derivatives of the first and
second raw moments. -/
theorem hasDerivAt_variance_zero {X : ℝ → Ω → ℝ} {X' : Ω → ℝ}
    (hX_mem : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (X t) 2 μ)
    (hX'_mem : MemLp X' 2 μ)
    (hd1 : HasDerivAt (fun t ↦ ∫ ω, X t ω ∂μ) (∫ ω, X' ω ∂μ) 0)
    (hd2 : HasDerivAt (fun t ↦ ∫ ω, (X t ω) ^ 2 ∂μ) (2 * ∫ ω, X 0 ω * X' ω ∂μ) 0) :
    HasDerivAt (fun t ↦ variance (X t) μ)
      (2 * ∫ ω, (X 0 ω - ∫ ω', X 0 ω' ∂μ) * X' ω ∂μ) 0 := by
  have hX0 : MemLp (X 0) 2 μ := hX_mem.self_of_nhds
  have heq : (fun t ↦ variance (X t) μ) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ (∫ ω, (X t ω) ^ 2 ∂μ) - (∫ ω, X t ω ∂μ) ^ 2 :=
    hX_mem.mono fun t ht ↦ variance_eq_sub ht
  have hd_sub := hd2.sub (hd1.pow 2)
  have hval : 2 * ∫ ω, X 0 ω * X' ω ∂μ -
        (2 : ℕ) * (∫ ω, X 0 ω ∂μ) ^ (2 - 1) * ∫ ω, X' ω ∂μ =
      2 * ∫ ω, (X 0 ω - ∫ ω', X 0 ω' ∂μ) * X' ω ∂μ := by
    have h1 : Integrable (fun ω ↦ X 0 ω * X' ω) μ := hX0.integrable_mul hX'_mem
    have hsub_int : ∫ ω, (X 0 ω - ∫ ω', X 0 ω' ∂μ) * X' ω ∂μ =
        (∫ ω, X 0 ω * X' ω ∂μ) - (∫ ω', X 0 ω' ∂μ) * ∫ ω, X' ω ∂μ := by
      simp_rw [sub_mul]
      rw [integral_sub h1 ((hX'_mem.integrable one_le_two).const_mul _), integral_const_mul]
    rw [hsub_int]; norm_num; ring
  rw [hval] at hd_sub
  exact hd_sub.congr_of_eventuallyEq heq

private lemma integral_add_centered_mul {X₀ X' : Ω → ℝ}
    (hX0 : MemLp X₀ 2 μ) (hX' : MemLp X' 2 μ) (α s : ℝ) :
    (∫ ω, X' ω ∂μ) + α * (1 / (2 * s) * (2 * ∫ ω, (X₀ ω - ∫ ω', X₀ ω' ∂μ) * X' ω ∂μ)) =
      ∫ ω, (1 + (α / s) * (X₀ ω - ∫ ω', X₀ ω' ∂μ)) * X' ω ∂μ := by
  have hint2 : Integrable (fun ω ↦ (α / s) * ((X₀ ω - ∫ ω', X₀ ω' ∂μ) * X' ω)) μ :=
    ((hX0.sub (memLp_const _)).integrable_mul hX').const_mul (α / s)
  have hcoeff : α * (1 / (2 * s) * (2 * ∫ ω, (X₀ ω - ∫ ω', X₀ ω' ∂μ) * X' ω ∂μ)) =
      (α / s) * ∫ ω, (X₀ ω - ∫ ω', X₀ ω' ∂μ) * X' ω ∂μ := by ring
  rw [hcoeff, ← integral_const_mul, ← integral_add (hX'.integrable one_le_two) hint2]
  congr 1; ext ω; ring

/-- First-order derivative of `t ↦ √(variance (X t) μ)` at `0` when `0 < variance (X 0) μ`. -/
theorem hasDerivAt_sqrt_variance_zero {X : ℝ → Ω → ℝ} {X' : Ω → ℝ}
    (hX_mem : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (X t) 2 μ)
    (hX'_mem : MemLp X' 2 μ)
    (hd1 : HasDerivAt (fun t ↦ ∫ ω, X t ω ∂μ) (∫ ω, X' ω ∂μ) 0)
    (hd2 : HasDerivAt (fun t ↦ ∫ ω, (X t ω) ^ 2 ∂μ) (2 * ∫ ω, X 0 ω * X' ω ∂μ) 0)
    (hvar : 0 < variance (X 0) μ) :
    HasDerivAt (fun t ↦ √(variance (X t) μ))
      (∫ ω, ((X 0 ω - ∫ ω', X 0 ω' ∂μ) / √(variance (X 0) μ)) * X' ω ∂μ) 0 := by
  have hd_sqrt := (Real.hasDerivAt_sqrt hvar.ne').comp (0 : ℝ)
    (hasDerivAt_variance_zero hX_mem hX'_mem hd1 hd2)
  have hval : 1 / (2 * √(variance (X 0) μ)) *
        (2 * ∫ ω, (X 0 ω - ∫ ω', X 0 ω' ∂μ) * X' ω ∂μ) =
      ∫ ω, ((X 0 ω - ∫ ω', X 0 ω' ∂μ) / √(variance (X 0) μ)) * X' ω ∂μ := by
    have hsimp : 1 / (2 * √(variance (X 0) μ)) *
        (2 * ∫ ω, (X 0 ω - ∫ ω', X 0 ω' ∂μ) * X' ω ∂μ) =
        (1 / √(variance (X 0) μ)) * ∫ ω, (X 0 ω - ∫ ω', X 0 ω' ∂μ) * X' ω ∂μ := by ring
    rw [hsimp, ← integral_const_mul]; congr 1; ext ω; ring
  rwa [hval] at hd_sqrt

/-- First-order derivative of `t ↦ meanStdRisk α (X t) μ` at `0` when `0 < variance (X 0) μ`,
expressed as the `meanStdWeight`-weighted expectation of `X'`. -/
theorem hasDerivAt_meanStdRisk_zero {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} (α : ℝ)
    (hX_mem : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (X t) 2 μ) (hX'_mem : MemLp X' 2 μ)
    (hd1 : HasDerivAt (fun t ↦ ∫ ω, X t ω ∂μ) (∫ ω, X' ω ∂μ) 0)
    (hd2 : HasDerivAt (fun t ↦ ∫ ω, (X t ω) ^ 2 ∂μ) (2 * ∫ ω, X 0 ω * X' ω ∂μ) 0)
    (hvar : 0 < variance (X 0) μ) :
    HasDerivAt (fun t ↦ meanStdRisk α (X t) μ)
      (∫ ω, meanStdWeight α (X 0) μ ω * X' ω ∂μ) 0 := by
  have hd_var := hasDerivAt_variance_zero hX_mem hX'_mem hd1 hd2
  have hd_risk := hd1.add (((Real.hasDerivAt_sqrt hvar.ne').comp (0 : ℝ) hd_var).const_mul α)
  rw [integral_add_centered_mul hX_mem.self_of_nhds hX'_mem] at hd_risk
  exact hd_risk

/-- First-order derivative of `t ↦ meanStdRiskSmooth δ α (X t) μ` at `0` for any `δ ≠ 0`
(without requiring `0 < variance (X 0) μ`). -/
theorem hasDerivAt_meanStdRiskSmooth_zero {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {δ : ℝ} (hδ : δ ≠ 0)
    (α : ℝ) (hX_mem : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (X t) 2 μ) (hX'_mem : MemLp X' 2 μ)
    (hd1 : HasDerivAt (fun t ↦ ∫ ω, X t ω ∂μ) (∫ ω, X' ω ∂μ) 0)
    (hd2 : HasDerivAt (fun t ↦ ∫ ω, (X t ω) ^ 2 ∂μ) (2 * ∫ ω, X 0 ω * X' ω ∂μ) 0) :
    HasDerivAt (fun t ↦ meanStdRiskSmooth δ α (X t) μ)
      (∫ ω, meanStdWeightSmooth δ α (X 0) μ ω * X' ω ∂μ) 0 := by
  have hpos : 0 < variance (X 0) μ + δ ^ 2 :=
    add_pos_of_nonneg_of_pos (variance_nonneg _ _) (sq_pos_of_ne_zero hδ)
  have hd_var := hasDerivAt_variance_zero hX_mem hX'_mem hd1 hd2
  have hd_sqrt := ((Real.hasDerivAt_sqrt hpos.ne').comp (0 : ℝ)
    (hd_var.add_const (δ ^ 2))).sub_const δ
  have hd_risk := hd1.add (hd_sqrt.const_mul α)
  rw [integral_add_centered_mul hX_mem.self_of_nhds hX'_mem] at hd_risk
  exact hd_risk

private lemma hasDerivAt_moments_zero_of_dominated {X X' : ℝ → Ω → ℝ} {bound : Ω → ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ))
    (hX_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (X t) μ)
    (hX0 : MemLp (X 0) 2 μ) (hX'_meas : AEStronglyMeasurable (X' 0) μ)
    (h_bound : ∀ᵐ ω ∂μ, ∀ t ∈ s, ‖X' t ω‖ ≤ bound ω) (hbound : MemLp bound 2 μ)
    (h_diff : ∀ᵐ ω ∂μ, ∀ t ∈ s, HasDerivAt (fun u ↦ X u ω) (X' t ω) t) :
    (∀ᶠ t in 𝓝 (0 : ℝ), MemLp (X t) 2 μ) ∧ MemLp (X' 0) 2 μ ∧
      HasDerivAt (fun t ↦ ∫ ω, X t ω ∂μ) (∫ ω, X' 0 ω ∂μ) 0 ∧
      HasDerivAt (fun t ↦ ∫ ω, (X t ω) ^ 2 ∂μ) (2 * ∫ ω, X 0 ω * X' 0 ω ∂μ) 0 := by
  rcases Metric.mem_nhds_iff.mp hs with ⟨ε, hε, hball⟩
  have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball_self hε
  have hball_nhds : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hε
  have hX_bound : ∀ᵐ ω ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) ε, ‖X t ω‖ ≤ ‖X 0 ω‖ + ε * bound ω := by
    filter_upwards [h_diff, h_bound] with ω hω_diff hω_bound t ht
    have hlip := (convex_ball (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hω_diff u (hball hu)).hasDerivWithinAt)
      (fun u hu ↦ hω_bound u (hball hu)) h0_mem ht
    have hbound_nn : 0 ≤ bound ω := (norm_nonneg _).trans (hω_bound 0 (hball h0_mem))
    have ht_lt : ‖t - 0‖ ≤ ε := by
      rw [sub_zero, ← dist_zero_right]; exact (Metric.mem_ball.mp ht).le
    have htri : ‖X t ω‖ ≤ ‖X t ω - X 0 ω‖ + ‖X 0 ω‖ := by
      simpa using norm_add_le (X t ω - X 0 ω) (X 0 ω)
    have hmul : bound ω * ‖t - 0‖ ≤ ε * bound ω := by
      rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left ht_lt hbound_nn
    linarith
  have hB_mem : MemLp (fun ω ↦ ‖X 0 ω‖ + ε * bound ω) 2 μ := hX0.norm.add (hbound.const_mul ε)
  have hX_mem : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (X t) 2 μ := by
    filter_upwards [hX_meas, hball_nhds] with t ht_meas ht_ball
    exact hB_mem.mono' ht_meas (hX_bound.mono fun ω hω ↦ hω t ht_ball)
  have hX'_mem : MemLp (X' 0) 2 μ :=
    hbound.mono' hX'_meas (h_bound.mono fun ω hω ↦ hω 0 (hball h0_mem))
  have hd1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hX_meas
    (hX0.integrable one_le_two) hX'_meas h_bound (hbound.integrable one_le_two) h_diff).2
  have hd2_raw : HasDerivAt (fun t ↦ ∫ ω, (X t ω) ^ 2 ∂μ)
      (∫ ω, 2 * X 0 ω * X' 0 ω ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball 0 ε)
      (F := fun t ω ↦ (X t ω) ^ 2) (F' := fun t ω ↦ 2 * X t ω * X' t ω)
      (bound := fun ω ↦ 2 * (‖X 0 ω‖ + ε * bound ω) * bound ω)
      hball_nhds (hX_meas.mono fun t ht ↦ ht.pow 2) hX0.integrable_sq
      ((hX0.aestronglyMeasurable.const_mul 2).mul hX'_meas) ?_ ?_ ?_).2
    · filter_upwards [hX_bound, h_bound] with ω hωX hωX' t ht
      have h1 := hωX t ht
      have h2 := hωX' t (hball ht)
      rw [norm_mul, norm_mul, Real.norm_ofNat]
      exact mul_le_mul (by linarith) h2 (norm_nonneg _) (by linarith [norm_nonneg (X t ω)])
    · have heq : (fun ω ↦ 2 * (‖X 0 ω‖ + ε * bound ω) * bound ω) =
          fun ω ↦ 2 * ((‖X 0 ω‖ + ε * bound ω) * bound ω) := by ext ω; ring
      rw [heq]
      exact (hB_mem.integrable_mul hbound).const_mul 2
    · filter_upwards [h_diff] with ω hω t ht
      simpa [pow_one, mul_assoc] using (hω t (hball ht)).fun_pow 2
  have hd2 : HasDerivAt (fun t ↦ ∫ ω, (X t ω) ^ 2 ∂μ) (2 * ∫ ω, X 0 ω * X' 0 ω ∂μ) 0 := by
    have hmul : ∫ ω, 2 * X 0 ω * X' 0 ω ∂μ = 2 * ∫ ω, X 0 ω * X' 0 ω ∂μ := by
      simp_rw [mul_assoc]; exact integral_const_mul 2 _
    rwa [hmul] at hd2_raw
  exact ⟨hX_mem, hX'_mem, hd1, hd2⟩

/-- $L^2$-dominated differentiation of `t ↦ variance (X t) μ` at `0`. -/
theorem hasDerivAt_variance_zero_of_dominated {X X' : ℝ → Ω → ℝ} {bound : Ω → ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ)) (hX_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (X t) μ)
    (hX0 : MemLp (X 0) 2 μ) (hX'_meas : AEStronglyMeasurable (X' 0) μ)
    (h_bound : ∀ᵐ ω ∂μ, ∀ t ∈ s, ‖X' t ω‖ ≤ bound ω) (hbound : MemLp bound 2 μ)
    (h_diff : ∀ᵐ ω ∂μ, ∀ t ∈ s, HasDerivAt (fun u ↦ X u ω) (X' t ω) t) :
    HasDerivAt (fun t ↦ variance (X t) μ)
      (2 * ∫ ω, (X 0 ω - ∫ ω', X 0 ω' ∂μ) * X' 0 ω ∂μ) 0 := by
  obtain ⟨hX_mem, hX'_mem, hd1, hd2⟩ :=
    hasDerivAt_moments_zero_of_dominated hs hX_meas hX0 hX'_meas h_bound hbound h_diff
  exact hasDerivAt_variance_zero hX_mem hX'_mem hd1 hd2

/-- $L^2$-dominated differentiation of `t ↦ meanStdRisk α (X t) μ` at `0` when
`0 < variance (X 0) μ`. -/
theorem hasDerivAt_meanStdRisk_zero_of_dominated {X X' : ℝ → Ω → ℝ} {bound : Ω → ℝ} {s : Set ℝ}
    (α : ℝ) (hs : s ∈ 𝓝 (0 : ℝ)) (hX_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (X t) μ)
    (hX0 : MemLp (X 0) 2 μ) (hX'_meas : AEStronglyMeasurable (X' 0) μ)
    (h_bound : ∀ᵐ ω ∂μ, ∀ t ∈ s, ‖X' t ω‖ ≤ bound ω) (hbound : MemLp bound 2 μ)
    (h_diff : ∀ᵐ ω ∂μ, ∀ t ∈ s, HasDerivAt (fun u ↦ X u ω) (X' t ω) t)
    (hvar : 0 < variance (X 0) μ) :
    HasDerivAt (fun t ↦ meanStdRisk α (X t) μ)
      (∫ ω, meanStdWeight α (X 0) μ ω * X' 0 ω ∂μ) 0 := by
  obtain ⟨hX_mem, hX'_mem, hd1, hd2⟩ :=
    hasDerivAt_moments_zero_of_dominated hs hX_meas hX0 hX'_meas h_bound hbound h_diff
  exact hasDerivAt_meanStdRisk_zero α hX_mem hX'_mem hd1 hd2 hvar

/-- $L^2$-dominated differentiation of `t ↦ meanStdRiskSmooth δ α (X t) μ` at `0` for `δ ≠ 0`. -/
theorem hasDerivAt_meanStdRiskSmooth_zero_of_dominated {X X' : ℝ → Ω → ℝ} {bound : Ω → ℝ}
    {s : Set ℝ} {δ : ℝ} (hδ : δ ≠ 0) (α : ℝ) (hs : s ∈ 𝓝 (0 : ℝ))
    (hX_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (X t) μ)
    (hX0 : MemLp (X 0) 2 μ) (hX'_meas : AEStronglyMeasurable (X' 0) μ)
    (h_bound : ∀ᵐ ω ∂μ, ∀ t ∈ s, ‖X' t ω‖ ≤ bound ω) (hbound : MemLp bound 2 μ)
    (h_diff : ∀ᵐ ω ∂μ, ∀ t ∈ s, HasDerivAt (fun u ↦ X u ω) (X' t ω) t) :
    HasDerivAt (fun t ↦ meanStdRiskSmooth δ α (X t) μ)
      (∫ ω, meanStdWeightSmooth δ α (X 0) μ ω * X' 0 ω ∂μ) 0 := by
  obtain ⟨hX_mem, hX'_mem, hd1, hd2⟩ :=
    hasDerivAt_moments_zero_of_dominated hs hX_meas hX0 hX'_meas h_bound hbound h_diff
  exact hasDerivAt_meanStdRiskSmooth_zero hδ α hX_mem hX'_mem hd1 hd2

end GeneralDifferentiation

/-! ### Finite-ensemble (Monte Carlo / quadrature) specialization -/

section FiniteEnsemble

variable {ι : Type*} [Fintype ι]

/-- Weighted mean `∑ i, w i * x i` on a finite ensemble `ι`. -/
def finMean (w x : ι → ℝ) : ℝ := ∑ i, w i * x i

/-- Weighted variance `∑ i, w i * (x i - finMean w x) ^ 2` on a finite ensemble `ι`. -/
def finVariance (w x : ι → ℝ) : ℝ := ∑ i, w i * (x i - finMean w x) ^ 2

/-- Finite-ensemble mean–standard-deviation risk functional
`finMean w x + α * √(finVariance w x)`. -/
noncomputable def finMeanStdRisk (α : ℝ) (w x : ι → ℝ) : ℝ :=
  finMean w x + α * √(finVariance w x)

/-- Finite-ensemble dual sensitivity weight
`1 + (α / √(finVariance w x)) * (x i - finMean w x)`. -/
noncomputable def finMeanStdWeight (α : ℝ) (w x : ι → ℝ) (i : ι) : ℝ :=
  1 + (α / √(finVariance w x)) * (x i - finMean w x)

/-- Finite-ensemble smoothed mean–standard-deviation risk functional
`finMean w x + α * (√(finVariance w x + δ ^ 2) - δ)`. -/
noncomputable def finMeanStdRiskSmooth (δ α : ℝ) (w x : ι → ℝ) : ℝ :=
  finMean w x + α * (√(finVariance w x + δ ^ 2) - δ)

/-- Finite-ensemble smoothed dual sensitivity weight
`1 + (α / √(finVariance w x + δ ^ 2)) * (x i - finMean w x)`. -/
noncomputable def finMeanStdWeightSmooth (δ α : ℝ) (w x : ι → ℝ) (i : ι) : ℝ :=
  1 + (α / √(finVariance w x + δ ^ 2)) * (x i - finMean w x)

lemma finMean_def (w x : ι → ℝ) : finMean w x = ∑ i, w i * x i := rfl

lemma finVariance_def (w x : ι → ℝ) :
    finVariance w x = ∑ i, w i * (x i - finMean w x) ^ 2 := rfl

lemma finMeanStdRisk_def (α : ℝ) (w x : ι → ℝ) :
    finMeanStdRisk α w x = finMean w x + α * √(finVariance w x) := rfl

lemma finMeanStdWeight_def (α : ℝ) (w x : ι → ℝ) (i : ι) :
    finMeanStdWeight α w x i = 1 + (α / √(finVariance w x)) * (x i - finMean w x) := rfl

lemma finMeanStdRiskSmooth_def (δ α : ℝ) (w x : ι → ℝ) :
    finMeanStdRiskSmooth δ α w x = finMean w x + α * (√(finVariance w x + δ ^ 2) - δ) := rfl

lemma finMeanStdWeightSmooth_def (δ α : ℝ) (w x : ι → ℝ) (i : ι) :
    finMeanStdWeightSmooth δ α w x i =
      1 + (α / √(finVariance w x + δ ^ 2)) * (x i - finMean w x) := rfl

@[simp] lemma finMeanStdRisk_zero_alpha (w x : ι → ℝ) :
    finMeanStdRisk 0 w x = finMean w x := by simp [finMeanStdRisk]

@[simp] lemma finMeanStdWeight_zero_alpha (w x : ι → ℝ) (i : ι) :
    finMeanStdWeight 0 w x i = 1 := by simp [finMeanStdWeight]

@[simp] lemma finMeanStdRiskSmooth_zero_delta (α : ℝ) (w x : ι → ℝ) :
    finMeanStdRiskSmooth 0 α w x = finMeanStdRisk α w x := by
  simp [finMeanStdRiskSmooth, finMeanStdRisk]

@[simp] lemma finMeanStdRiskSmooth_zero_alpha (δ : ℝ) (w x : ι → ℝ) :
    finMeanStdRiskSmooth δ 0 w x = finMean w x := by simp [finMeanStdRiskSmooth]

@[simp] lemma finMeanStdWeightSmooth_zero_delta (α : ℝ) (w x : ι → ℝ) (i : ι) :
    finMeanStdWeightSmooth 0 α w x i = finMeanStdWeight α w x i := by
  simp [finMeanStdWeightSmooth, finMeanStdWeight]

@[simp] lemma finMeanStdWeightSmooth_zero_alpha (δ : ℝ) (w x : ι → ℝ) (i : ι) :
    finMeanStdWeightSmooth δ 0 w x i = 1 := by simp [finMeanStdWeightSmooth]

/-- Nonnegativity of `finVariance` for nonnegative ensemble weights. -/
theorem finVariance_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ι → ℝ) :
    0 ≤ finVariance w x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Parallel-axis identity for `finVariance` under normalized weights `∑ i, w i = 1`. -/
theorem finVariance_eq_sub_sq {w : ι → ℝ} (hw1 : ∑ i, w i = 1) (x : ι → ℝ) :
    finVariance w x = (∑ i, w i * x i ^ 2) - (finMean w x) ^ 2 := by
  rw [finVariance_def]
  have h1 : ∑ i, w i * (2 * x i * finMean w x) = 2 * finMean w x * finMean w x := by
    rw [finMean_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have h2 : ∑ i, w i * finMean w x ^ 2 = finMean w x ^ 2 := by
    rw [← Finset.sum_mul, hw1, one_mul]
  simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2]; ring

private lemma finMean_one_add_mul_centered {w : ι → ℝ} (hw1 : ∑ i, w i = 1)
    (c : ℝ) (x : ι → ℝ) :
    finMean w (fun i ↦ 1 + c * (x i - finMean w x)) = 1 := by
  rw [finMean_def]
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
  have hzero : ∑ i, w i * (c * (x i - finMean w x)) = 0 := by
    have hpull : ∑ i, w i * (c * (x i - finMean w x)) =
        c * ∑ i, (w i * x i - w i * finMean w x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hpull, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← finMean_def, sub_self,
      mul_zero]
  rw [hw1, hzero, add_zero]

/-- The finite-ensemble dual sensitivity weight has weighted mean `1`. -/
theorem finMean_finMeanStdWeight {w : ι → ℝ} (hw1 : ∑ i, w i = 1) (α : ℝ) (x : ι → ℝ) :
    finMean w (finMeanStdWeight α w x) = 1 :=
  finMean_one_add_mul_centered hw1 _ x

/-- The smoothed finite-ensemble dual sensitivity weight has weighted mean `1`. -/
theorem finMean_finMeanStdWeightSmooth {w : ι → ℝ} (hw1 : ∑ i, w i = 1) (δ α : ℝ) (x : ι → ℝ) :
    finMean w (finMeanStdWeightSmooth δ α w x) = 1 :=
  finMean_one_add_mul_centered hw1 _ x

/-- Finite-ensemble Euler representation: when `∑ i, w i = 1` and `0 < finVariance w x`,
`finMean w (fun i ↦ finMeanStdWeight α w x i * x i) = finMeanStdRisk α w x`. -/
theorem finMean_finMeanStdWeight_mul {w : ι → ℝ} (hw1 : ∑ i, w i = 1) (α : ℝ)
    {x : ι → ℝ} (hvar : 0 < finVariance w x) :
    finMean w (fun i ↦ finMeanStdWeight α w x i * x i) = finMeanStdRisk α w x := by
  rw [finMean_def, finMeanStdRisk_def]
  have hrew : ∑ i, w i * (finMeanStdWeight α w x i * x i) =
      finMean w x + (α / √(finVariance w x)) * ∑ i, w i * ((x i - finMean w x) * x i) := by
    have hterm : ∀ i, w i * (finMeanStdWeight α w x i * x i) =
        w i * x i + (α / √(finVariance w x)) * (w i * ((x i - finMean w x) * x i)) := by
      intro i; rw [finMeanStdWeight_def]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← finMean_def]
  have hcov : ∑ i, w i * ((x i - finMean w x) * x i) = finVariance w x := by
    have hsplit : ∀ i, w i * ((x i - finMean w x) * x i) =
        w i * (x i - finMean w x) ^ 2 + finMean w x * (w i * x i - w i * finMean w x) := by
      intro i; ring
    have h0 : ∑ i, (w i * x i - w i * finMean w x) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← finMean_def, sub_self]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero, finVariance_def]
  rw [hrew, hcov]
  have hsq : √(finVariance w x) ≠ 0 := (Real.sqrt_pos.mpr hvar).ne'
  have hdiv : α / √(finVariance w x) * finVariance w x = α * √(finVariance w x) := by
    rw [div_mul_eq_mul_div, div_eq_iff hsq, mul_assoc, Real.mul_self_sqrt hvar.le]
  rw [hdiv]

/-- Exact derivative of `t ↦ finMean w (x t)` at `t₀`. -/
theorem hasDerivAt_finMean {w : ι → ℝ} {x : ℝ → ι → ℝ} {x' : ι → ℝ} {t₀ : ℝ}
    (hx : ∀ i, HasDerivAt (fun t ↦ x t i) (x' i) t₀) :
    HasDerivAt (fun t ↦ finMean w (x t)) (finMean w x') t₀ := by
  simpa [finMean_def] using
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hx i).const_mul (w i)

/-- Exact derivative of `t ↦ finVariance w (x t)` at `t₀` under `∑ i, w i = 1`, with zero
measurability hypotheses. -/
theorem hasDerivAt_finVariance {w : ι → ℝ} (hw1 : ∑ i, w i = 1)
    {x : ℝ → ι → ℝ} {x' : ι → ℝ} {t₀ : ℝ}
    (hx : ∀ i, HasDerivAt (fun t ↦ x t i) (x' i) t₀) :
    HasDerivAt (fun t ↦ finVariance w (x t))
      (2 * ∑ i, w i * (x t₀ i - finMean w (x t₀)) * x' i) t₀ := by
  have hm := hasDerivAt_finMean (w := w) hx
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (((hx i).fun_sub hm).fun_pow 2).const_mul (w i)
  have hval : ∑ i, w i * ((2 : ℕ) * (x t₀ i - finMean w (x t₀)) ^ (2 - 1) *
        (x' i - finMean w x')) =
      2 * ∑ i, w i * (x t₀ i - finMean w (x t₀)) * x' i := by
    have hsplit : ∀ i, w i * ((2 : ℕ) * (x t₀ i - finMean w (x t₀)) ^ (2 - 1) *
          (x' i - finMean w x')) =
        2 * (w i * (x t₀ i - finMean w (x t₀)) * x' i) -
          2 * finMean w x' * (w i * x t₀ i - w i * finMean w (x t₀)) := by
      intro i; norm_num; ring
    have h0 : ∑ i, (w i * x t₀ i - w i * finMean w (x t₀)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← finMean_def, sub_self]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0, mul_zero, sub_zero]
  rw [hval] at hsum
  simpa only [finVariance_def] using hsum

private lemma finMean_add_centered_mul {w x₀ x' : ι → ℝ} (α s : ℝ) :
    finMean w x' + α * (1 / (2 * s) * (2 * ∑ i, w i * (x₀ i - finMean w x₀) * x' i)) =
      finMean w (fun i ↦ (1 + (α / s) * (x₀ i - finMean w x₀)) * x' i) := by
  have hcoeff : α * (1 / (2 * s) * (2 * ∑ i, w i * (x₀ i - finMean w x₀) * x' i)) =
      (α / s) * ∑ i, w i * (x₀ i - finMean w x₀) * x' i := by ring
  rw [hcoeff, finMean_def w x', finMean_def w (fun i ↦ _), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Exact derivative of `t ↦ finMeanStdRisk α w (x t)` at `t₀` when `∑ i, w i = 1` and
`0 < finVariance w (x t₀)`, with zero measurability hypotheses. -/
theorem hasDerivAt_finMeanStdRisk {w : ι → ℝ} (hw1 : ∑ i, w i = 1) (α : ℝ)
    {x : ℝ → ι → ℝ} {x' : ι → ℝ} {t₀ : ℝ}
    (hx : ∀ i, HasDerivAt (fun t ↦ x t i) (x' i) t₀)
    (hvar : 0 < finVariance w (x t₀)) :
    HasDerivAt (fun t ↦ finMeanStdRisk α w (x t))
      (finMean w (fun i ↦ finMeanStdWeight α w (x t₀) i * x' i)) t₀ := by
  have hrisk := (hasDerivAt_finMean (w := w) hx).fun_add
    (((Real.hasDerivAt_sqrt hvar.ne').comp t₀ (hasDerivAt_finVariance hw1 hx)).const_mul α)
  rw [finMean_add_centered_mul] at hrisk
  exact hrisk

/-- Exact derivative of `t ↦ finMeanStdRiskSmooth δ α w (x t)` at `t₀` for any `δ ≠ 0`,
nonnegative normalized weights `w`, and zero variance-positivity requirement. -/
theorem hasDerivAt_finMeanStdRiskSmooth {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {δ : ℝ} (hδ : δ ≠ 0) (α : ℝ)
    {x : ℝ → ι → ℝ} {x' : ι → ℝ} {t₀ : ℝ}
    (hx : ∀ i, HasDerivAt (fun t ↦ x t i) (x' i) t₀) :
    HasDerivAt (fun t ↦ finMeanStdRiskSmooth δ α w (x t))
      (finMean w (fun i ↦ finMeanStdWeightSmooth δ α w (x t₀) i * x' i)) t₀ := by
  have hpos : 0 < finVariance w (x t₀) + δ ^ 2 :=
    add_pos_of_nonneg_of_pos (finVariance_nonneg hw _) (sq_pos_of_ne_zero hδ)
  have hstd := ((Real.hasDerivAt_sqrt hpos.ne').comp t₀
    ((hasDerivAt_finVariance hw1 hx).add_const (δ ^ 2))).sub_const δ
  have hrisk := (hasDerivAt_finMean (w := w) hx).fun_add (hstd.const_mul α)
  rw [finMean_add_centered_mul] at hrisk
  exact hrisk

end FiniteEnsemble

/-! ### Pareto trade-off monotonicity -/

section ParetoTradeOff

private lemma pareto_antitone_aux {m₁ m₂ s₁ s₂ α₁ α₂ : ℝ} (hα : α₁ < α₂)
    (h1 : m₁ + α₁ * s₁ ≤ m₂ + α₁ * s₂) (h2 : m₂ + α₂ * s₂ ≤ m₁ + α₂ * s₁) : s₂ ≤ s₁ := by
  have hdiff : 0 ≤ s₁ - s₂ :=
    nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (α₂ - α₁) * (s₁ - s₂)) (sub_pos.mpr hα)
  linarith

private lemma pareto_monotone_aux {m₁ m₂ s₁ s₂ α₁ α₂ : ℝ} (hα1 : 0 ≤ α₁) (hα : α₁ < α₂)
    (h1 : m₁ + α₁ * s₁ ≤ m₂ + α₁ * s₂) (h2 : m₂ + α₂ * s₂ ≤ m₁ + α₂ * s₁) : m₁ ≤ m₂ := by
  nlinarith [pareto_antitone_aux hα h1 h2]

/-- Pareto trade-off antitonicity of the standard deviation: if `d₁ ∈ S` minimizes
`meanStdRisk α₁ (X d) μ` on `S` and `d₂ ∈ S` minimizes `meanStdRisk α₂ (X d) μ` on `S` with
`α₁ < α₂`, then `√(variance (X d₂) μ) ≤ √(variance (X d₁) μ)`. -/
theorem pareto_stdDev_antitone {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set D} {X : D → Ω → ℝ} {α₁ α₂ : ℝ} (hα : α₁ < α₂)
    {d₁ d₂ : D} (hd₁_mem : d₁ ∈ S) (hd₂_mem : d₂ ∈ S)
    (hd₁ : ∀ d ∈ S, meanStdRisk α₁ (X d₁) μ ≤ meanStdRisk α₁ (X d) μ)
    (hd₂ : ∀ d ∈ S, meanStdRisk α₂ (X d₂) μ ≤ meanStdRisk α₂ (X d) μ) :
    √(variance (X d₂) μ) ≤ √(variance (X d₁) μ) :=
  pareto_antitone_aux hα (hd₁ d₂ hd₂_mem) (hd₂ d₁ hd₁_mem)

/-- Pareto trade-off monotonicity of the expectation: if `d₁ ∈ S` minimizes
`meanStdRisk α₁ (X d) μ` on `S` and `d₂ ∈ S` minimizes `meanStdRisk α₂ (X d) μ` on `S` with
`0 ≤ α₁ < α₂`, then `∫ ω, X d₁ ω ∂μ ≤ ∫ ω, X d₂ ω ∂μ`. -/
theorem pareto_mean_monotone {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set D} {X : D → Ω → ℝ} {α₁ α₂ : ℝ} (hα1 : 0 ≤ α₁) (hα : α₁ < α₂)
    {d₁ d₂ : D} (hd₁_mem : d₁ ∈ S) (hd₂_mem : d₂ ∈ S)
    (hd₁ : ∀ d ∈ S, meanStdRisk α₁ (X d₁) μ ≤ meanStdRisk α₁ (X d) μ)
    (hd₂ : ∀ d ∈ S, meanStdRisk α₂ (X d₂) μ ≤ meanStdRisk α₂ (X d) μ) :
    ∫ ω, X d₁ ω ∂μ ≤ ∫ ω, X d₂ ω ∂μ :=
  pareto_monotone_aux hα1 hα (hd₁ d₂ hd₂_mem) (hd₂ d₁ hd₁_mem)

/-- Finite-ensemble Pareto trade-off antitonicity of the standard deviation. -/
theorem finPareto_stdDev_antitone {ι D : Type*} [Fintype ι] {w : ι → ℝ}
    {S : Set D} {x : D → ι → ℝ} {α₁ α₂ : ℝ} (hα : α₁ < α₂)
    {d₁ d₂ : D} (hd₁_mem : d₁ ∈ S) (hd₂_mem : d₂ ∈ S)
    (hd₁ : ∀ d ∈ S, finMeanStdRisk α₁ w (x d₁) ≤ finMeanStdRisk α₁ w (x d))
    (hd₂ : ∀ d ∈ S, finMeanStdRisk α₂ w (x d₂) ≤ finMeanStdRisk α₂ w (x d)) :
    √(finVariance w (x d₂)) ≤ √(finVariance w (x d₁)) :=
  pareto_antitone_aux hα (hd₁ d₂ hd₂_mem) (hd₂ d₁ hd₁_mem)

/-- Finite-ensemble Pareto trade-off monotonicity of the weighted mean for `0 ≤ α₁ < α₂`. -/
theorem finPareto_mean_monotone {ι D : Type*} [Fintype ι] {w : ι → ℝ}
    {S : Set D} {x : D → ι → ℝ} {α₁ α₂ : ℝ} (hα1 : 0 ≤ α₁) (hα : α₁ < α₂)
    {d₁ d₂ : D} (hd₁_mem : d₁ ∈ S) (hd₂_mem : d₂ ∈ S)
    (hd₁ : ∀ d ∈ S, finMeanStdRisk α₁ w (x d₁) ≤ finMeanStdRisk α₁ w (x d))
    (hd₂ : ∀ d ∈ S, finMeanStdRisk α₂ w (x d₂) ≤ finMeanStdRisk α₂ w (x d)) :
    finMean w (x d₁) ≤ finMean w (x d₂) :=
  pareto_monotone_aux hα1 hα (hd₁ d₂ hd₂_mem) (hd₂ d₁ hd₁_mem)

end ParetoTradeOff

/-! ### Concrete `[Nontrivial]` positive and zero-variance boundary witnesses -/

section Witnesses

/-- On the uniform two-point ensemble `Fin 2`, `![-1, 1]` has unit variance `1`. -/
theorem finVariance_twoPoint_uniform :
    finVariance (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![(-1 : ℝ), 1] = 1 := by
  rw [finVariance_def, finMean_def]; simp [Fin.sum_univ_two]; norm_num

/-- On the uniform two-point ensemble `Fin 2`, `![-1, 1]` has `finMeanStdRisk α = α`. -/
theorem finMeanStdRisk_twoPoint_uniform (α : ℝ) :
    finMeanStdRisk α (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![(-1 : ℝ), 1] = α := by
  rw [finMeanStdRisk_def, finVariance_twoPoint_uniform, finMean_def]; simp [Fin.sum_univ_two]

/-- Active positive-variance derivative witness on `Fin 2`: along `t ↦ ![-1, 1 + t]`, the
uniform two-point `finMeanStdRisk α` has derivative `(1 + α) / 2` at `0` (strictly positive for all
`0 ≤ α`). -/
theorem hasDerivAt_finMeanStdRisk_twoPoint_uniform (α : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ finMeanStdRisk α (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![-1, 1 + t])
      ((1 + α) / 2) 0 := by
  have hw1 : ∑ _ : Fin 2, (1 / 2 : ℝ) = 1 := by simp
  have hx : ∀ i : Fin 2,
      HasDerivAt (fun t : ℝ ↦ (![-1, 1 + t] : Fin 2 → ℝ) i) ((![0, 1] : Fin 2 → ℝ) i) 0 := by
    intro i; fin_cases i
    · simpa using hasDerivAt_const (0 : ℝ) (-1 : ℝ)
    · simpa using (hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)
  have hvar : 0 < finVariance (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![-1, 1 + (0 : ℝ)] := by
    simpa using (show (0 : ℝ) < 1 by norm_num).trans_eq finVariance_twoPoint_uniform.symm
  have hd := hasDerivAt_finMeanStdRisk hw1 α hx hvar
  have hval : finMean (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (fun i ↦ finMeanStdWeight α (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        ![-1, 1 + (0 : ℝ)] i * (![0, 1] : Fin 2 → ℝ) i) = (1 + α) / 2 := by
    have h0 : (![-1, 1 + (0 : ℝ)] : Fin 2 → ℝ) = ![-1, 1] := by ext i; fin_cases i <;> simp
    rw [h0, finMean_def]
    simp only [Fin.sum_univ_two, finMeanStdWeight_def, finVariance_twoPoint_uniform, finMean_def]
    simp; ring
  rwa [hval] at hd

/-- Zero-variance boundary witness: along `t ↦ ![t, -t]` under uniform weights on `Fin 2`,
`√(finVariance w ![t, -t]) = |t|`, which is not differentiable at `0`. -/
theorem not_differentiableAt_sqrt_finVariance_zero :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ ↦ √(finVariance (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![t, -t])) 0 := by
  have heq : (fun t : ℝ ↦ √(finVariance (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![t, -t])) =
      fun t : ℝ ↦ |t| := by
    ext t
    rw [finVariance_def, finMean_def]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsq : (1 / 2 : ℝ) * (t - ((1 / 2 : ℝ) * t + (1 / 2 : ℝ) * -t)) ^ 2 +
        (1 / 2 : ℝ) * (-t - ((1 / 2 : ℝ) * t + (1 / 2 : ℝ) * -t)) ^ 2 = t ^ 2 := by ring
    rw [hsq, Real.sqrt_sq_eq_abs]
  rw [heq]
  exact not_differentiableAt_abs_zero

/-- Consequently, for every `α ≠ 0`, `t ↦ finMeanStdRisk α (fun _ : Fin 2 ↦ 1/2) ![t, -t]` is not
differentiable at `0`. -/
theorem not_differentiableAt_finMeanStdRisk_zero {α : ℝ} (hα : α ≠ 0) :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ ↦ finMeanStdRisk α (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![t, -t]) 0 := by
  intro hdiff
  have heq : (fun t : ℝ ↦ √(finVariance (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![t, -t])) =
      fun t : ℝ ↦ α⁻¹ * finMeanStdRisk α (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![t, -t] := by
    ext t
    rw [finMeanStdRisk_def, finMean_def]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hm : (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * -t = 0 := by ring
    rw [hm, zero_add, inv_mul_cancel_left₀ hα]
  exact not_differentiableAt_sqrt_finVariance_zero (heq ▸ hdiff.const_mul α⁻¹)

/-- In contrast, for every `δ ≠ 0`, the smoothed risk functional
`t ↦ finMeanStdRiskSmooth δ α (fun _ : Fin 2 ↦ 1/2) ![t, -t]` is differentiable at `0` with
derivative `0` even though `finVariance` vanishes at `0`. -/
theorem hasDerivAt_finMeanStdRiskSmooth_zero_variance {δ : ℝ} (hδ : δ ≠ 0) (α : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ finMeanStdRiskSmooth δ α (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![t, -t]) 0 0 := by
  have hw : ∀ _ : Fin 2, (0 : ℝ) ≤ 1 / 2 := fun _ ↦ by norm_num
  have hw1 : ∑ _ : Fin 2, (1 / 2 : ℝ) = 1 := by simp
  have hx : ∀ i : Fin 2,
      HasDerivAt (fun t : ℝ ↦ (![t, -t] : Fin 2 → ℝ) i) ((![1, -1] : Fin 2 → ℝ) i) 0 := by
    intro i; fin_cases i
    · simpa using hasDerivAt_id' (0 : ℝ)
    · simpa using (hasDerivAt_id' (0 : ℝ)).fun_neg
  have hd := hasDerivAt_finMeanStdRiskSmooth hw hw1 hδ α hx
  have hval : finMean (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (fun i ↦ finMeanStdWeightSmooth δ α (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        ![(0 : ℝ), -(0 : ℝ)] i * (![1, -1] : Fin 2 → ℝ) i) = 0 := by
    rw [finMean_def]
    simp [Fin.sum_univ_two, finMeanStdWeightSmooth_def, finMean_def]
  rwa [hval] at hd

end Witnesses

end ProbabilityTheory
