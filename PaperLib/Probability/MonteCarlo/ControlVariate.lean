module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import PaperLib.Statistics.Nonparametric.HigherMoments

import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Affine Estimator Mixing and Control Variate Variance Reduction

This module develops general affine two-estimator mixing and optimal control variate variance
reduction (Ross, *Simulation*, 6th ed., Chapter 9) for real-valued square-integrable random
variables under probability measures (`ProbabilityTheory.variance`,
`ProbabilityTheory.covariance`) and their finite-sample empirical counterparts
(`ProbabilityTheory.sampleVariance`, `ProbabilityTheory.sampleCovariance`):

1. **Affine mixing combinator**: `ProbabilityTheory.affineMix` (`_def`, endpoint and diagonal
   simplifications `_zero_left`, `_one_left`, `_self`, symmetry `_sub_one_comm`, control-variate
   shifts `_eq_add_mul_sub` and `_eq_sub_mul_sub`, target-error decomposition `_sub_target`, and
   translation/scaling equivariance).
2. **Population expectation, unbiasedness, and quadratic variance calculus**: linearity of Bochner
   integration (`ProbabilityTheory.integral_affineMix`), preservation of unbiasedness across all
   affine weights (`ProbabilityTheory.integral_affineMix_eq_of_eq`), $L^p$ integrability closure
   (`ProbabilityTheory.memLp_affineMix`), difference-variance expansion
   (`ProbabilityTheory.variance_sub_eq`), and exact bilinear and quadratic expansions of mixed
   variance (`ProbabilityTheory.variance_affineMix`,
   `ProbabilityTheory.variance_affineMix_quadratic`).
3. **Optimal mixing weights and unconditional global variance minimization**:
   `ProbabilityTheory.optimalMixWeight` and `ProbabilityTheory.optimalScaledMixWeight` (`_def`,
   `ProbabilityTheory.optimalScaledMixWeight_eq_optimalMixWeight_div`), completion of the square
   (`ProbabilityTheory.variance_affineMix_sub_optimalMixWeight`), unconditional global optimality
   (`ProbabilityTheory.variance_affineMix_optimalMixWeight_le`, valid even when
   $\mathrm{Var}_\mu(X - Y) = 0$), endpoint dominance (`_le_left`, `_le_right`, `_lt_left`,
   `_lt_right`), closed-form minimum variance
   (`ProbabilityTheory.variance_affineMix_optimalMixWeight_eq`,
   `ProbabilityTheory.variance_affineMix_optimalMixWeight_eq_sub`), strict uniqueness under
   $0 < \mathrm{Var}_\mu(X - Y)$ (`ProbabilityTheory.variance_affineMix_eq_min_iff`),
   extrapolation characterizations (`ProbabilityTheory.one_lt_optimalMixWeight_iff`,
   `ProbabilityTheory.optimalMixWeight_lt_zero_iff`,
   `ProbabilityTheory.optimalMixWeight_mem_Icc_iff`), and scaled optimality
   (`ProbabilityTheory.variance_affineMix_optimalScaledMixWeight_le`).
4. **Empirical sample-moment counterparts and discrete-uniform bridge**:
   `ProbabilityTheory.optimalSampleMixWeight`, `ProbabilityTheory.optimalScaledSampleMixWeight`,
   `ProbabilityTheory.sampleMean_affineMix`, `ProbabilityTheory.centerVec_affineMix`,
   `ProbabilityTheory.sampleVariance_affineMix`,
   `ProbabilityTheory.sampleVariance_affineMix_quadratic`,
   `ProbabilityTheory.sampleVariance_affineMix_optimalSampleMixWeight_le`,
   `ProbabilityTheory.sampleVariance_affineMix_optimalSampleMixWeight_eq`,
   `ProbabilityTheory.sampleVariance_affineMix_eq_min_iff`,
   `ProbabilityTheory.sampleVariance_affineMix_optimalScaledSampleMixWeight_le`, and discrete
   uniform bridges (`ProbabilityTheory.variance_uniformOn_univ_eq_sampleVariance`,
   `ProbabilityTheory.covariance_uniformOn_univ_eq_sampleCovariance`,
   `ProbabilityTheory.optimalMixWeight_uniformOn_univ_eq_optimalSampleMixWeight`).
5. **Non-degenerate extrapolation and sharpness witnesses**: concrete three-point witnesses on
   `Fin 3` establishing strict variance reduction with extrapolated optimal weight
   $\alpha^* = 3 / 2 > 1$ when $\mathrm{Cov}(X, Y) > \mathrm{Var}(X) > 0$
   (`ProbabilityTheory.exists_extrapolated_optimalSampleMixWeight_strict_reduction`,
   `ProbabilityTheory.exists_extrapolated_optimalMixWeight_strict_reduction`) and non-uniqueness
   when $\mathrm{Var}_\mu(X - Y) = 0$ on a non-constant estimator
   (`ProbabilityTheory.exists_nonunique_affineMix_minimizer_of_variance_sub_eq_zero`).

All declarations in this module hold under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.affineMix`, `ProbabilityTheory.optimalMixWeight`,
  `ProbabilityTheory.optimalScaledMixWeight`, `ProbabilityTheory.optimalSampleMixWeight`,
  `ProbabilityTheory.optimalScaledSampleMixWeight`.
- `ProbabilityTheory.integral_affineMix`, `ProbabilityTheory.integral_affineMix_eq_of_eq`,
  `ProbabilityTheory.memLp_affineMix`, `ProbabilityTheory.variance_sub_eq`,
  `ProbabilityTheory.variance_affineMix`, `ProbabilityTheory.variance_affineMix_quadratic`.
- `ProbabilityTheory.variance_affineMix_optimalMixWeight_le`,
  `ProbabilityTheory.variance_affineMix_optimalMixWeight_le_left`,
  `ProbabilityTheory.variance_affineMix_optimalMixWeight_le_right`,
  `ProbabilityTheory.variance_affineMix_optimalMixWeight_eq`,
  `ProbabilityTheory.variance_affineMix_eq_min_iff`,
  `ProbabilityTheory.optimalScaledMixWeight_eq_optimalMixWeight_div`,
  `ProbabilityTheory.variance_affineMix_optimalScaledMixWeight_le`.
- `ProbabilityTheory.sampleVariance_affineMix`,
  `ProbabilityTheory.sampleVariance_affineMix_optimalSampleMixWeight_le`,
  `ProbabilityTheory.sampleVariance_affineMix_optimalSampleMixWeight_eq`,
  `ProbabilityTheory.sampleVariance_affineMix_eq_min_iff`,
  `ProbabilityTheory.variance_uniformOn_univ_eq_sampleVariance`,
  `ProbabilityTheory.covariance_uniformOn_univ_eq_sampleCovariance`.
- `ProbabilityTheory.exists_extrapolated_optimalSampleMixWeight_strict_reduction`,
  `ProbabilityTheory.exists_extrapolated_optimalMixWeight_strict_reduction`,
  `ProbabilityTheory.exists_nonunique_affineMix_minimizer_of_variance_sub_eq_zero`.

## References

* Nanshan Jia, Ramesh Johari, Nian Si, Zeyu Zheng, *Experimentation for Different Scheduling
  Policies on Queues: Mixed Differences-in-Q Estimators Based on Little's Law*, arXiv:2605.29641
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Affine Two-Estimator Mixing Combinator -/

section AffineMix

/-- Affine two-estimator combination $\alpha x + (1 - \alpha) y$ with weight
$\alpha \in \mathbb{R}$ (unconstrained to $[0, 1]$, allowing control-variate extrapolation). -/
def affineMix (α x y : ℝ) : ℝ :=
  α * x + (1 - α) * y

/-- Definitional unfolding of `ProbabilityTheory.affineMix`. -/
theorem affineMix_def (α x y : ℝ) : affineMix α x y = α * x + (1 - α) * y := by rfl

@[simp, grind =] theorem affineMix_zero_left (x y : ℝ) : affineMix 0 x y = y := by
  simp [affineMix_def]

@[simp, grind =] theorem affineMix_one_left (x y : ℝ) : affineMix 1 x y = x := by
  simp [affineMix_def]

@[simp, grind =] theorem affineMix_self (α x : ℝ) : affineMix α x x = x := by
  rw [affineMix_def]; ring

/-- Weight complementation swaps the two arguments of `ProbabilityTheory.affineMix`. -/
theorem affineMix_sub_one_comm (α x y : ℝ) : affineMix (1 - α) x y = affineMix α y x := by
  simp only [affineMix_def]; ring

/-- Control-variate representation $y + \alpha (x - y)$ anchored at the second argument. -/
theorem affineMix_eq_add_mul_sub (α x y : ℝ) : affineMix α x y = y + α * (x - y) := by
  rw [affineMix_def]; ring

/-- Control-variate representation $x - (1 - \alpha)(x - y)$ anchored at the first argument. -/
theorem affineMix_eq_sub_mul_sub (α x y : ℝ) : affineMix α x y = x - (1 - α) * (x - y) := by
  rw [affineMix_def]; ring

/-- Target-error decomposition $(\alpha x + (1 - \alpha) y) - \theta =
\alpha (x - \theta) + (1 - \alpha)(y - \theta)$ for any reference $\theta \in \mathbb{R}$. -/
theorem affineMix_sub_target (α x y θ : ℝ) :
    affineMix α x y - θ = α * (x - θ) + (1 - α) * (y - θ) := by
  rw [affineMix_def]; ring

/-- Translation equivariance of `ProbabilityTheory.affineMix`. -/
theorem affineMix_add_const (α x y c : ℝ) :
    affineMix α (x + c) (y + c) = affineMix α x y + c := by
  simp only [affineMix_def]; ring

/-- Homogeneous scaling of `ProbabilityTheory.affineMix` in $(x, y)$. -/
theorem affineMix_const_mul (α c x y : ℝ) :
    affineMix α (c * x) (c * y) = c * affineMix α x y := by
  simp only [affineMix_def]; ring

end AffineMix

/-! ### Internal Quadratic Variance Minimization Algebra -/

section PrivateQuadraticAlgebra

private lemma quad_slope_eq_zero_of_forall_nonneg (b vy : ℝ)
    (hnonneg : ∀ α : ℝ, 0 ≤ 2 * α * b + vy) : b = 0 := by
  by_contra hb
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  have hspec := hnonneg (-(vy + 1) / (2 * b))
  have heq : 2 * (-(vy + 1) / (2 * b)) * b + vy = -1 := by field_simp [h2b]; ring
  linarith

private lemma quad_sub_opt_eq_mul_sq {d b vy α : ℝ} (hd : d ≠ 0) :
    (α ^ 2 * d + 2 * α * b + vy) - ((-b / d) ^ 2 * d + 2 * (-b / d) * b + vy) =
      d * (α - (-b / d)) ^ 2 := by
  field_simp [hd]; ring

private lemma quad_opt_val_eq {vx vy c : ℝ} (hd : vx + vy - 2 * c ≠ 0) :
    ((vy - c) / (vx + vy - 2 * c)) ^ 2 * (vx + vy - 2 * c) +
        2 * ((vy - c) / (vx + vy - 2 * c)) * (c - vy) + vy =
      (vx * vy - c ^ 2) / (vx + vy - 2 * c) := by
  set d := vx + vy - 2 * c
  refine mul_right_cancel₀ hd ?_
  have h1 : (vy - c) / d * d = vy - c := div_mul_cancel₀ (vy - c) hd
  calc (((vy - c) / d) ^ 2 * d + 2 * ((vy - c) / d) * (c - vy) + vy) * d
      = ((vy - c) / d * d) ^ 2 + 2 * ((vy - c) / d * d) * (c - vy) + vy * d := by ring
    _ = (vy - c) ^ 2 + 2 * (vy - c) * (c - vy) + vy * (vx + vy - 2 * c) := by rw [h1]
    _ = vx * vy - c ^ 2 := by ring
    _ = (vx * vy - c ^ 2) / d * d := (div_mul_cancel₀ _ hd).symm

private lemma quad_opt_val_eq_sub {vx vy c : ℝ} (hd : vx + vy - 2 * c ≠ 0) :
    ((vy - c) / (vx + vy - 2 * c)) ^ 2 * (vx + vy - 2 * c) +
        2 * ((vy - c) / (vx + vy - 2 * c)) * (c - vy) + vy =
      vy - (vy - c) ^ 2 / (vx + vy - 2 * c) := by
  rw [quad_opt_val_eq hd, eq_sub_iff_add_eq, ← add_div, div_eq_iff hd]; ring

private lemma quad_opt_le {Q : ℝ → ℝ} {vx vy c : ℝ}
    (hQ : ∀ α : ℝ, Q α = α ^ 2 * (vx + vy - 2 * c) + 2 * α * (c - vy) + vy)
    (hQ_nonneg : ∀ α : ℝ, 0 ≤ Q α)
    (hd_nonneg : 0 ≤ vx + vy - 2 * c) (α : ℝ) :
    Q ((vy - c) / (vx + vy - 2 * c)) ≤ Q α := by
  set d := vx + vy - 2 * c
  by_cases hd : d = 0
  · have hb : c - vy = 0 := by
      refine quad_slope_eq_zero_of_forall_nonneg (c - vy) vy fun t ↦ ?_
      have ht := hQ_nonneg t
      rw [hQ t, hd] at ht
      linarith
    simp [hQ, hd, hb]
  · have hd_pos : 0 < d := hd_nonneg.lt_of_ne' hd
    have h_opt : (vy - c) / d = -(c - vy) / d := by ring
    rw [h_opt]
    have hdiff : Q α - Q (-(c - vy) / d) = d * (α - -(c - vy) / d) ^ 2 := by
      rw [hQ α, hQ (-(c - vy) / d)]
      exact quad_sub_opt_eq_mul_sq hd
    have hnn : 0 ≤ d * (α - -(c - vy) / d) ^ 2 := mul_nonneg hd_pos.le (sq_nonneg _)
    linarith

private lemma quad_eq_min_iff {Q : ℝ → ℝ} {vx vy c : ℝ}
    (hQ : ∀ α : ℝ, Q α = α ^ 2 * (vx + vy - 2 * c) + 2 * α * (c - vy) + vy)
    (hd_pos : 0 < vx + vy - 2 * c) (α : ℝ) :
    Q α = Q ((vy - c) / (vx + vy - 2 * c)) ↔ α = (vy - c) / (vx + vy - 2 * c) := by
  set d := vx + vy - 2 * c
  have hd : d ≠ 0 := hd_pos.ne'
  have h_opt : (vy - c) / d = -(c - vy) / d := by ring
  have hdiff : Q α - Q ((vy - c) / d) = d * (α - (vy - c) / d) ^ 2 := by
    rw [h_opt, hQ α, hQ (-(c - vy) / d)]
    exact quad_sub_opt_eq_mul_sq hd
  constructor
  · intro heq
    have hzero : d * (α - (vy - c) / d) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h0 | hsq
    · exact absurd h0 hd
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hα; rw [hα]

private lemma scaled_weight_div_algebra {lam vx vy c : ℝ} (hlam : lam ≠ 0) :
    (vy - lam * c) / (lam ^ 2 * vx + vy - 2 * lam * c) =
      (vy / lam ^ 2 - c / lam) / (vx + vy / lam ^ 2 - 2 * (c / lam)) := by
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have hnum : vy / lam ^ 2 - c / lam = (vy - lam * c) / lam ^ 2 := by field_simp [hlam]
  have hden : vx + vy / lam ^ 2 - 2 * (c / lam) =
      (lam ^ 2 * vx + vy - 2 * lam * c) / lam ^ 2 := by field_simp [hlam]
  rw [hnum, hden, div_div_div_cancel_right₀ hlam2]

end PrivateQuadraticAlgebra

/-! ### 2. Population Expectation, Unbiasedness, and Quadratic Variance Calculus -/

section PopulationCalculus

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

/-- Pointwise affine mixing preserves Bochner integrability. -/
theorem integrable_affineMix (α : ℝ) (hX : Integrable X μ) (hY : Integrable Y μ) :
    Integrable (fun ω ↦ affineMix α (X ω) (Y ω)) μ := by
  have heq : (fun ω ↦ affineMix α (X ω) (Y ω)) =
      (fun ω ↦ α * X ω) + fun ω ↦ (1 - α) * Y ω := by ext ω; rfl
  rw [heq]
  exact (hX.const_mul α).add (hY.const_mul (1 - α))

/-- Linearity of Bochner expectation under `ProbabilityTheory.affineMix`. -/
theorem integral_affineMix (α : ℝ) (hX : Integrable X μ) (hY : Integrable Y μ) :
    ∫ ω, affineMix α (X ω) (Y ω) ∂μ = affineMix α (∫ ω, X ω ∂μ) (∫ ω, Y ω ∂μ) := by
  simp only [affineMix_def]
  rw [integral_add (hX.const_mul α) (hY.const_mul (1 - α)),
    integral_const_mul, integral_const_mul]

/-- Any affine mixture of two integrable estimators with common expectation $\theta$ has
expectation $\theta$, regardless of whether $\alpha \in [0, 1]$. -/
theorem integral_affineMix_eq_of_eq {θ : ℝ} (α : ℝ) (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXθ : ∫ ω, X ω ∂μ = θ) (hYθ : ∫ ω, Y ω ∂μ = θ) :
    ∫ ω, affineMix α (X ω) (Y ω) ∂μ = θ := by
  rw [integral_affineMix α hX hY, hXθ, hYθ, affineMix_self]

/-- Pointwise affine mixing preserves `MemLp` integrability at every exponent
$p \in [0, \infty]$. -/
theorem memLp_affineMix {p : ℝ≥0∞} (α : ℝ) (hX : MemLp X p μ) (hY : MemLp Y p μ) :
    MemLp (fun ω ↦ affineMix α (X ω) (Y ω)) p μ := by
  have heq : (fun ω ↦ affineMix α (X ω) (Y ω)) =
      (fun ω ↦ α * X ω) + fun ω ↦ (1 - α) * Y ω := by ext ω; rfl
  rw [heq]
  exact (hX.const_mul α).add (hY.const_mul (1 - α))

/-- Difference-variance formula $\mathrm{Var}_\mu(X - Y) =
\mathrm{Var}_\mu(X) + \mathrm{Var}_\mu(Y) - 2\,\mathrm{Cov}_\mu(X, Y)$ in standard quadratic-form
order. -/
theorem variance_sub_eq [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[X - Y; μ] = Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ] := by
  rw [variance_sub hX hY]; ring

/-- Bilinear variance expansion for `ProbabilityTheory.affineMix` of two square-integrable random
variables under a probability measure. -/
theorem variance_affineMix [IsProbabilityMeasure μ] (α : ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[fun ω ↦ affineMix α (X ω) (Y ω); μ] =
      α ^ 2 * Var[X; μ] + (1 - α) ^ 2 * Var[Y; μ] + 2 * α * (1 - α) * cov[X, Y; μ] := by
  simp only [affineMix_def]
  rw [variance_fun_add (hX.const_mul α) (hY.const_mul (1 - α)),
    variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- Univariate quadratic expansion in $\alpha$ of the variance of
`ProbabilityTheory.affineMix`. -/
theorem variance_affineMix_quadratic [IsProbabilityMeasure μ] (α : ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[fun ω ↦ affineMix α (X ω) (Y ω); μ] =
      α ^ 2 * (Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ]) +
        2 * α * (cov[X, Y; μ] - Var[Y; μ]) + Var[Y; μ] := by
  rw [variance_affineMix α hX hY]; ring

end PopulationCalculus

/-! ### 3. Optimal Mixing Weights and Unconditional Global Variance Minimization -/

section PopulationOptimality

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Variance-minimizing affine mixing weight
$\alpha^*(X, Y; \mu) = (\mathrm{Var}_\mu(Y) - \mathrm{Cov}_\mu(X, Y)) /
(\mathrm{Var}_\mu(X) + \mathrm{Var}_\mu(Y) - 2\,\mathrm{Cov}_\mu(X, Y))$, evaluating to $0$ when
the denominator vanishes. -/
def optimalMixWeight (X Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (Var[Y; μ] - cov[X, Y; μ]) / (Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ])

/-- Definitional unfolding of `ProbabilityTheory.optimalMixWeight`. -/
theorem optimalMixWeight_def (X Y : Ω → ℝ) (μ : Measure Ω) :
    optimalMixWeight X Y μ =
      (Var[Y; μ] - cov[X, Y; μ]) / (Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ]) := by rfl

@[simp, grind =] theorem optimalMixWeight_zero_measure (X Y : Ω → ℝ) :
    optimalMixWeight X Y (0 : Measure Ω) = 0 := by simp [optimalMixWeight_def]

@[simp, grind =] theorem optimalMixWeight_zero_right (X : Ω → ℝ) (μ : Measure Ω) :
    optimalMixWeight X 0 μ = 0 := by simp [optimalMixWeight_def]

@[simp] theorem optimalMixWeight_const_right {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (c : ℝ) :
    optimalMixWeight X (fun _ ↦ c) μ = 0 := by
  have h0 : (fun _ : Ω ↦ c) = fun ω ↦ (0 : Ω → ℝ) ω + c := by ext ω; simp
  have hVc : Var[fun _ : Ω ↦ c; μ] = 0 := by
    rw [h0, variance_add_const aestronglyMeasurable_zero c, variance_zero]
  simp [optimalMixWeight_def, hVc]

/-- Optimal mixing weight for combining $X$ with a rescaled estimator $Y / \lambda$ expressed
directly in terms of the unscaled moments of $(X, Y)$ and scale $\lambda \in \mathbb{R}$. -/
def optimalScaledMixWeight (lam : ℝ) (X Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (Var[Y; μ] - lam * cov[X, Y; μ]) /
    (lam ^ 2 * Var[X; μ] + Var[Y; μ] - 2 * lam * cov[X, Y; μ])

/-- Definitional unfolding of `ProbabilityTheory.optimalScaledMixWeight`. -/
theorem optimalScaledMixWeight_def (lam : ℝ) (X Y : Ω → ℝ) (μ : Measure Ω) :
    optimalScaledMixWeight lam X Y μ =
      (Var[Y; μ] - lam * cov[X, Y; μ]) /
        (lam ^ 2 * Var[X; μ] + Var[Y; μ] - 2 * lam * cov[X, Y; μ]) := by rfl

@[simp, grind =] theorem optimalScaledMixWeight_one (X Y : Ω → ℝ) (μ : Measure Ω) :
    optimalScaledMixWeight 1 X Y μ = optimalMixWeight X Y μ := by
  simp [optimalScaledMixWeight_def, optimalMixWeight_def]

/-- For every nonzero scale $\lambda \neq 0$, `ProbabilityTheory.optimalScaledMixWeight` coincides
with `ProbabilityTheory.optimalMixWeight` applied to $X$ and $Y / \lambda$. -/
theorem optimalScaledMixWeight_eq_optimalMixWeight_div {lam : ℝ} (hlam : lam ≠ 0)
    (X Y : Ω → ℝ) (μ : Measure Ω) :
    optimalScaledMixWeight lam X Y μ = optimalMixWeight X (fun ω ↦ Y ω / lam) μ := by
  have hVY : Var[fun ω ↦ Y ω / lam; μ] = Var[Y; μ] / lam ^ 2 := by
    have heq : (fun ω ↦ Y ω / lam) = fun ω ↦ lam⁻¹ * Y ω := by ext ω; ring
    rw [heq, variance_const_mul, inv_pow, div_eq_mul_inv, mul_comm]
  rw [optimalScaledMixWeight_def, optimalMixWeight_def, hVY, covariance_fun_div_right]
  exact scaled_weight_div_algebra hlam

variable {μ : Measure Ω} {X Y : Ω → ℝ}

/-- Completion-of-the-square identity for the variance of an affine estimator mixture whenever
$0 < \mathrm{Var}_\mu(X - Y)$. -/
theorem variance_affineMix_sub_optimalMixWeight [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hpos : 0 < Var[X - Y; μ]) (α : ℝ) :
    Var[fun ω ↦ affineMix α (X ω) (Y ω); μ] -
        Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] =
      Var[X - Y; μ] * (α - optimalMixWeight X Y μ) ^ 2 := by
  have hd : Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ] ≠ 0 := by
    rw [← variance_sub_eq hX hY]; exact hpos.ne'
  have h_opt : optimalMixWeight X Y μ =
      -(cov[X, Y; μ] - Var[Y; μ]) / (Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ]) := by
    rw [optimalMixWeight_def]; ring
  rw [variance_affineMix_quadratic α hX hY,
    variance_affineMix_quadratic (optimalMixWeight X Y μ) hX hY,
    variance_sub_eq hX hY, h_opt]
  exact quad_sub_opt_eq_mul_sq hd

/-- **Unconditional global optimality of `ProbabilityTheory.optimalMixWeight`**: for any two
square-integrable random variables $X, Y$ under a probability measure $\mu$ and every weight
$\alpha \in \mathbb{R}$, mixing with `optimalMixWeight X Y μ` achieves variance no larger than
mixing with $\alpha$, without any positivity hypothesis on $\mathrm{Var}_\mu(X - Y)$. -/
theorem variance_affineMix_optimalMixWeight_le [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (α : ℝ) :
    Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] ≤
      Var[fun ω ↦ affineMix α (X ω) (Y ω); μ] := by
  have hd_nonneg : 0 ≤ Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ] := by
    rw [← variance_sub_eq hX hY]; exact variance_nonneg (X - Y) μ
  exact quad_opt_le (fun t ↦ variance_affineMix_quadratic t hX hY)
    (fun t ↦ variance_nonneg _ μ) hd_nonneg α

/-- Optimal affine mixing dominates the pure first estimator ($\alpha = 1$). -/
theorem variance_affineMix_optimalMixWeight_le_left [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] ≤ Var[X; μ] := by
  simpa only [affineMix_one_left] using variance_affineMix_optimalMixWeight_le hX hY 1

/-- Optimal affine mixing dominates the pure second estimator ($\alpha = 0$). -/
theorem variance_affineMix_optimalMixWeight_le_right [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] ≤ Var[Y; μ] := by
  simpa only [affineMix_zero_left] using variance_affineMix_optimalMixWeight_le hX hY 0

/-- Closed-form minimum variance $(\mathrm{Var}_\mu(X)\,\mathrm{Var}_\mu(Y) -
\mathrm{Cov}_\mu(X, Y)^2) / (\mathrm{Var}_\mu(X) + \mathrm{Var}_\mu(Y) -
2\,\mathrm{Cov}_\mu(X, Y))$ achieved at `ProbabilityTheory.optimalMixWeight` when
$0 < \mathrm{Var}_\mu(X - Y)$. -/
theorem variance_affineMix_optimalMixWeight_eq [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hpos : 0 < Var[X - Y; μ]) :
    Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] =
      (Var[X; μ] * Var[Y; μ] - cov[X, Y; μ] ^ 2) /
        (Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ]) := by
  have hd : Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ] ≠ 0 := by
    rw [← variance_sub_eq hX hY]; exact hpos.ne'
  rw [variance_affineMix_quadratic (optimalMixWeight X Y μ) hX hY, optimalMixWeight_def]
  exact quad_opt_val_eq hd

/-- Control-variate variance-reduction decomposition
$\mathrm{Var}_\mu(Y) - (\mathrm{Var}_\mu(Y) - \mathrm{Cov}_\mu(X, Y))^2 / \mathrm{Var}_\mu(X - Y)$
for the minimum variance when $0 < \mathrm{Var}_\mu(X - Y)$. -/
theorem variance_affineMix_optimalMixWeight_eq_sub [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hpos : 0 < Var[X - Y; μ]) :
    Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] =
      Var[Y; μ] - (Var[Y; μ] - cov[X, Y; μ]) ^ 2 / Var[X - Y; μ] := by
  have hd : Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ] ≠ 0 := by
    rw [← variance_sub_eq hX hY]; exact hpos.ne'
  rw [variance_affineMix_quadratic (optimalMixWeight X Y μ) hX hY, optimalMixWeight_def,
    variance_sub_eq hX hY]
  exact quad_opt_val_eq_sub hd

/-- Strict uniqueness of the variance-minimizing weight: when $0 < \mathrm{Var}_\mu(X - Y)$, an
affine weight $\alpha$ achieves the minimum variance if and only if
$\alpha = \mathrm{optimalMixWeight}(X, Y, \mu)$. -/
theorem variance_affineMix_eq_min_iff [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hpos : 0 < Var[X - Y; μ]) (α : ℝ) :
    Var[fun ω ↦ affineMix α (X ω) (Y ω); μ] =
        Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] ↔
      α = optimalMixWeight X Y μ := by
  have hd_pos : 0 < Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ] := by rwa [← variance_sub_eq hX hY]
  exact quad_eq_min_iff (fun t ↦ variance_affineMix_quadratic t hX hY) hd_pos α

/-- Strict variance reduction below $\mathrm{Var}_\mu(X)$ whenever
$\mathrm{Cov}_\mu(X, Y) \neq \mathrm{Var}_\mu(X)$. -/
theorem variance_affineMix_optimalMixWeight_lt_left [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hne : cov[X, Y; μ] ≠ Var[X; μ]) :
    Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] < Var[X; μ] := by
  have hpos : 0 < Var[X - Y; μ] := by
    refine (variance_nonneg (X - Y) μ).lt_of_ne' fun h0 ↦ hne ?_
    have hb : cov[X, Y; μ] - Var[X; μ] = 0 := by
      refine quad_slope_eq_zero_of_forall_nonneg (cov[X, Y; μ] - Var[X; μ]) Var[X; μ] fun t ↦ ?_
      have ht := variance_nonneg (fun ω ↦ affineMix (1 - t) (X ω) (Y ω)) μ
      rw [variance_affineMix_quadratic (1 - t) hX hY, ← variance_sub_eq hX hY, h0] at ht
      have hvy : Var[Y; μ] = 2 * cov[X, Y; μ] - Var[X; μ] := by
        have hsub := variance_sub_eq hX hY; linarith
      rw [hvy] at ht
      have hid : (1 - t) ^ 2 * 0 +
          2 * (1 - t) * (cov[X, Y; μ] - (2 * cov[X, Y; μ] - Var[X; μ])) +
          (2 * cov[X, Y; μ] - Var[X; μ]) =
          2 * t * (cov[X, Y; μ] - Var[X; μ]) + Var[X; μ] := by ring
      linarith
    linarith
  refine (variance_affineMix_optimalMixWeight_le_left hX hY).lt_of_ne fun heq ↦ hne ?_
  have h1 : Var[fun ω ↦ affineMix 1 (X ω) (Y ω); μ] =
      Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] := by
    simpa only [affineMix_one_left] using heq.symm
  have hopt1 : (1 : ℝ) = optimalMixWeight X Y μ :=
    (variance_affineMix_eq_min_iff hX hY hpos 1).mp h1
  have hd : Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ] ≠ 0 := by
    rw [← variance_sub_eq hX hY]; exact hpos.ne'
  rw [optimalMixWeight_def, eq_div_iff hd] at hopt1
  linarith

/-- Strict variance reduction below $\mathrm{Var}_\mu(Y)$ whenever
$\mathrm{Cov}_\mu(X, Y) \neq \mathrm{Var}_\mu(Y)$. -/
theorem variance_affineMix_optimalMixWeight_lt_right [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hne : cov[X, Y; μ] ≠ Var[Y; μ]) :
    Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] < Var[Y; μ] := by
  have hpos : 0 < Var[X - Y; μ] := by
    refine (variance_nonneg (X - Y) μ).lt_of_ne' fun h0 ↦ hne ?_
    have hb : cov[X, Y; μ] - Var[Y; μ] = 0 := by
      refine quad_slope_eq_zero_of_forall_nonneg (cov[X, Y; μ] - Var[Y; μ]) Var[Y; μ] fun t ↦ ?_
      have ht := variance_nonneg (fun ω ↦ affineMix t (X ω) (Y ω)) μ
      rw [variance_affineMix_quadratic t hX hY] at ht
      have hsub := variance_sub_eq hX hY
      rw [h0] at hsub
      nlinarith
    linarith
  refine (variance_affineMix_optimalMixWeight_le_right hX hY).lt_of_ne fun heq ↦ hne ?_
  have h0 : Var[fun ω ↦ affineMix 0 (X ω) (Y ω); μ] =
      Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] := by
    simpa only [affineMix_zero_left] using heq.symm
  have hopt0 : (0 : ℝ) = optimalMixWeight X Y μ :=
    (variance_affineMix_eq_min_iff hX hY hpos 0).mp h0
  have hd : Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ] ≠ 0 := by
    rw [← variance_sub_eq hX hY]; exact hpos.ne'
  rw [optimalMixWeight_def, eq_div_iff hd] at hopt0
  linarith

/-- Upper extrapolation characterization: when $0 < \mathrm{Var}_\mu(X - Y)$, the optimal mixing
weight exceeds $1$ if and only if $\mathrm{Var}_\mu(X) < \mathrm{Cov}_\mu(X, Y)$. -/
theorem one_lt_optimalMixWeight_iff [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hpos : 0 < Var[X - Y; μ]) :
    1 < optimalMixWeight X Y μ ↔ Var[X; μ] < cov[X, Y; μ] := by
  have hd_pos : 0 < Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ] := by rwa [← variance_sub_eq hX hY]
  rw [optimalMixWeight_def, one_lt_div hd_pos]
  constructor <;> intro h <;> linarith

/-- Lower extrapolation characterization: when $0 < \mathrm{Var}_\mu(X - Y)$, the optimal mixing
weight is negative if and only if $\mathrm{Var}_\mu(Y) < \mathrm{Cov}_\mu(X, Y)$. -/
theorem optimalMixWeight_lt_zero_iff [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hpos : 0 < Var[X - Y; μ]) :
    optimalMixWeight X Y μ < 0 ↔ Var[Y; μ] < cov[X, Y; μ] := by
  have hd_pos : 0 < Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ] := by rwa [← variance_sub_eq hX hY]
  rw [optimalMixWeight_def, div_lt_iff₀ hd_pos, zero_mul]
  constructor <;> intro h <;> linarith

/-- Convex-regime characterization: when $0 < \mathrm{Var}_\mu(X - Y)$, the optimal mixing weight
lies in $[0, 1]$ if and only if $\mathrm{Cov}_\mu(X, Y) \le \mathrm{Var}_\mu(X)$ and
$\mathrm{Cov}_\mu(X, Y) \le \mathrm{Var}_\mu(Y)$. -/
theorem optimalMixWeight_mem_Icc_iff [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hpos : 0 < Var[X - Y; μ]) :
    optimalMixWeight X Y μ ∈ Set.Icc 0 1 ↔
      cov[X, Y; μ] ≤ Var[X; μ] ∧ cov[X, Y; μ] ≤ Var[Y; μ] := by
  rw [Set.mem_Icc, ← not_lt, ← not_lt (a := 1),
    optimalMixWeight_lt_zero_iff hX hY hpos, one_lt_optimalMixWeight_iff hX hY hpos,
    not_lt, not_lt, and_comm]

/-- Global variance optimality of `ProbabilityTheory.optimalScaledMixWeight` when mixing $X$ with
a rescaled estimator $Y / \lambda$ ($\lambda \neq 0$). -/
theorem variance_affineMix_optimalScaledMixWeight_le [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : lam ≠ 0) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (α : ℝ) :
    Var[fun ω ↦ affineMix (optimalScaledMixWeight lam X Y μ) (X ω) (Y ω / lam); μ] ≤
      Var[fun ω ↦ affineMix α (X ω) (Y ω / lam); μ] := by
  have hYlam : MemLp (fun ω ↦ Y ω / lam) 2 μ := by
    have heq : (fun ω ↦ Y ω / lam) = fun ω ↦ lam⁻¹ * Y ω := by ext ω; ring
    rw [heq]
    exact hY.const_mul lam⁻¹
  rw [optimalScaledMixWeight_eq_optimalMixWeight_div hlam X Y μ]
  exact variance_affineMix_optimalMixWeight_le hX hYlam α

end PopulationOptimality

/-! ### 4. Empirical Sample-Moment Counterpart and Discrete-Uniform Bridge -/

section SampleCounterpart

variable {κ : Type*} [Fintype κ]

/-- Empirical `sampleMean` commutes with pointwise `ProbabilityTheory.affineMix` across any finite
index type (including empty index types). -/
theorem sampleMean_affineMix (α : ℝ) (x y : κ → ℝ) :
    sampleMean (fun k ↦ affineMix α (x k) (y k)) = affineMix α (sampleMean x) (sampleMean y) := by
  simp only [sampleMean_apply, affineMix_def, sum_add_distrib, ← mul_sum, mul_div_assoc, add_div]

/-- Empirical centering `centerVec` commutes pointwise with `ProbabilityTheory.affineMix`. -/
theorem centerVec_affineMix (α : ℝ) (x y : κ → ℝ) (k : κ) :
    centerVec (fun j ↦ affineMix α (x j) (y j)) k =
      affineMix α (centerVec x k) (centerVec y k) := by
  rw [centerVec_apply, sampleMean_affineMix, centerVec_apply, centerVec_apply]
  simp only [affineMix_def]; ring

private lemma sampleVariance_pi_sub_eq (x y : κ → ℝ) :
    sampleVariance (x - y) =
      sampleVariance x + sampleVariance y - 2 * sampleCovariance x y := by
  have hmean : sampleMean (x - y) = sampleMean x - sampleMean y := by
    simp only [sampleMean_apply, Pi.sub_apply, sum_sub_distrib, sub_div]
  have hcenter : ∀ k : κ, centerVec (x - y) k = centerVec x k - centerVec y k := by
    intro k; rw [centerVec_apply, Pi.sub_apply, hmean, centerVec_apply, centerVec_apply]; ring
  simp only [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec,
    sampleCovariance_eq_sum_centerVec, hcenter]
  have hsum : ∑ k : κ, (centerVec x k - centerVec y k) ^ 2 =
      (∑ k : κ, centerVec x k ^ 2) + (∑ k : κ, centerVec y k ^ 2) -
        2 * ∑ k : κ, centerVec x k * centerVec y k := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hsum, sub_div, add_div, mul_div_assoc]

/-- Bilinear expansion of `ProbabilityTheory.sampleVariance` under pointwise
`ProbabilityTheory.affineMix`. -/
theorem sampleVariance_affineMix (α : ℝ) (x y : κ → ℝ) :
    sampleVariance (fun k ↦ affineMix α (x k) (y k)) =
      α ^ 2 * sampleVariance x + (1 - α) ^ 2 * sampleVariance y +
        2 * α * (1 - α) * sampleCovariance x y := by
  simp only [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec,
    sampleCovariance_eq_sum_centerVec, centerVec_affineMix]
  have hsum : ∑ k : κ, affineMix α (centerVec x k) (centerVec y k) ^ 2 =
      α ^ 2 * (∑ k : κ, centerVec x k ^ 2) + (1 - α) ^ 2 * (∑ k : κ, centerVec y k ^ 2) +
        2 * α * (1 - α) * ∑ k : κ, centerVec x k * centerVec y k := by
    simp only [mul_sum, ← sum_add_distrib, affineMix_def]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hsum, add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc]

/-- Univariate quadratic expansion in $\alpha$ of empirical `sampleVariance` for
`ProbabilityTheory.affineMix`. -/
theorem sampleVariance_affineMix_quadratic (α : ℝ) (x y : κ → ℝ) :
    sampleVariance (fun k ↦ affineMix α (x k) (y k)) =
      α ^ 2 * (sampleVariance x + sampleVariance y - 2 * sampleCovariance x y) +
        2 * α * (sampleCovariance x y - sampleVariance y) + sampleVariance y := by
  rw [sampleVariance_affineMix α x y]; ring

/-- Empirical plug-in variance-minimizing affine mixing weight over a finite sample. -/
def optimalSampleMixWeight (x y : κ → ℝ) : ℝ :=
  (sampleVariance y - sampleCovariance x y) /
    (sampleVariance x + sampleVariance y - 2 * sampleCovariance x y)

/-- Definitional unfolding of `ProbabilityTheory.optimalSampleMixWeight`. -/
theorem optimalSampleMixWeight_def (x y : κ → ℝ) :
    optimalSampleMixWeight x y =
      (sampleVariance y - sampleCovariance x y) /
        (sampleVariance x + sampleVariance y - 2 * sampleCovariance x y) := by rfl

@[simp, grind =] theorem optimalSampleMixWeight_of_isEmpty [IsEmpty κ] (x y : κ → ℝ) :
    optimalSampleMixWeight x y = 0 := by simp [optimalSampleMixWeight_def]

@[simp, grind =] theorem optimalSampleMixWeight_self (x : κ → ℝ) :
    optimalSampleMixWeight x x = 0 := by simp [optimalSampleMixWeight_def]

@[simp] theorem optimalSampleMixWeight_const_right (x : κ → ℝ) (c : ℝ) :
    optimalSampleMixWeight x (fun _ ↦ c) = 0 := by
  simp [optimalSampleMixWeight_def, sampleVariance_const]

/-- Scaled empirical plug-in mixing weight for combining $x$ with $y / \lambda$. -/
def optimalScaledSampleMixWeight (lam : ℝ) (x y : κ → ℝ) : ℝ :=
  (sampleVariance y - lam * sampleCovariance x y) /
    (lam ^ 2 * sampleVariance x + sampleVariance y - 2 * lam * sampleCovariance x y)

/-- Definitional unfolding of `ProbabilityTheory.optimalScaledSampleMixWeight`. -/
theorem optimalScaledSampleMixWeight_def (lam : ℝ) (x y : κ → ℝ) :
    optimalScaledSampleMixWeight lam x y =
      (sampleVariance y - lam * sampleCovariance x y) /
        (lam ^ 2 * sampleVariance x + sampleVariance y - 2 * lam * sampleCovariance x y) := by rfl

@[simp, grind =] theorem optimalScaledSampleMixWeight_one (x y : κ → ℝ) :
    optimalScaledSampleMixWeight 1 x y = optimalSampleMixWeight x y := by
  simp [optimalScaledSampleMixWeight_def, optimalSampleMixWeight_def]

/-- For every nonzero scale $\lambda \neq 0$, `ProbabilityTheory.optimalScaledSampleMixWeight`
coincides with `ProbabilityTheory.optimalSampleMixWeight` applied to $x$ and $y / \lambda$. -/
theorem optimalScaledSampleMixWeight_eq_optimalSampleMixWeight_div {lam : ℝ} (hlam : lam ≠ 0)
    (x y : κ → ℝ) :
    optimalScaledSampleMixWeight lam x y = optimalSampleMixWeight x (fun k ↦ y k / lam) := by
  have hVy : sampleVariance (fun k ↦ y k / lam) = sampleVariance y / lam ^ 2 := by
    have heq : (fun k ↦ y k / lam) = fun k ↦ lam⁻¹ * y k := by ext k; ring
    rw [heq, sampleVariance_const_mul, inv_pow, div_eq_mul_inv, mul_comm]
  have hcov : sampleCovariance x (fun k ↦ y k / lam) = sampleCovariance x y / lam := by
    have heq : (fun k ↦ y k / lam) = fun k ↦ lam⁻¹ * y k := by ext k; ring
    rw [heq, sampleCovariance_const_mul_right, div_eq_mul_inv, mul_comm]
  rw [optimalScaledSampleMixWeight_def, optimalSampleMixWeight_def, hVy, hcov]
  exact scaled_weight_div_algebra hlam

/-- **Unconditional global optimality of `ProbabilityTheory.optimalSampleMixWeight`**: across any
finite sample (without nonemptiness or non-collinearity hypotheses), empirical mixing with
`optimalSampleMixWeight x y` minimizes `sampleVariance` over all $\alpha \in \mathbb{R}$. -/
theorem sampleVariance_affineMix_optimalSampleMixWeight_le (x y : κ → ℝ) (α : ℝ) :
    sampleVariance (fun k ↦ affineMix (optimalSampleMixWeight x y) (x k) (y k)) ≤
      sampleVariance (fun k ↦ affineMix α (x k) (y k)) := by
  have hd_nonneg : 0 ≤ sampleVariance x + sampleVariance y - 2 * sampleCovariance x y := by
    rw [← sampleVariance_pi_sub_eq x y]; exact sampleVariance_nonneg (x - y)
  exact quad_opt_le (fun t ↦ sampleVariance_affineMix_quadratic t x y)
    (fun t ↦ sampleVariance_nonneg _) hd_nonneg α

/-- Empirical optimal mixing dominates the first sample vector ($\alpha = 1$). -/
theorem sampleVariance_affineMix_optimalSampleMixWeight_le_left (x y : κ → ℝ) :
    sampleVariance (fun k ↦ affineMix (optimalSampleMixWeight x y) (x k) (y k)) ≤
      sampleVariance x := by
  simpa only [affineMix_one_left] using sampleVariance_affineMix_optimalSampleMixWeight_le x y 1

/-- Empirical optimal mixing dominates the second sample vector ($\alpha = 0$). -/
theorem sampleVariance_affineMix_optimalSampleMixWeight_le_right (x y : κ → ℝ) :
    sampleVariance (fun k ↦ affineMix (optimalSampleMixWeight x y) (x k) (y k)) ≤
      sampleVariance y := by
  simpa only [affineMix_zero_left] using sampleVariance_affineMix_optimalSampleMixWeight_le x y 0

/-- Closed-form minimum empirical `sampleVariance` when $0 < \mathrm{Var}_n(x - y)$. -/
theorem sampleVariance_affineMix_optimalSampleMixWeight_eq {x y : κ → ℝ}
    (hpos : 0 < sampleVariance (x - y)) :
    sampleVariance (fun k ↦ affineMix (optimalSampleMixWeight x y) (x k) (y k)) =
      (sampleVariance x * sampleVariance y - sampleCovariance x y ^ 2) /
        (sampleVariance x + sampleVariance y - 2 * sampleCovariance x y) := by
  have hd : sampleVariance x + sampleVariance y - 2 * sampleCovariance x y ≠ 0 := by
    rw [← sampleVariance_pi_sub_eq x y]; exact hpos.ne'
  rw [sampleVariance_affineMix_quadratic (optimalSampleMixWeight x y) x y,
    optimalSampleMixWeight_def]
  exact quad_opt_val_eq hd

/-- Strict uniqueness of the empirical variance-minimizing weight when
$0 < \mathrm{Var}_n(x - y)$. -/
theorem sampleVariance_affineMix_eq_min_iff {x y : κ → ℝ}
    (hpos : 0 < sampleVariance (x - y)) (α : ℝ) :
    sampleVariance (fun k ↦ affineMix α (x k) (y k)) =
        sampleVariance (fun k ↦ affineMix (optimalSampleMixWeight x y) (x k) (y k)) ↔
      α = optimalSampleMixWeight x y := by
  have hd_pos : 0 < sampleVariance x + sampleVariance y - 2 * sampleCovariance x y := by
    rwa [← sampleVariance_pi_sub_eq x y]
  exact quad_eq_min_iff (fun t ↦ sampleVariance_affineMix_quadratic t x y) hd_pos α

/-- Global empirical optimality of `ProbabilityTheory.optimalScaledSampleMixWeight` for mixing $x$
with $y / \lambda$ ($\lambda \neq 0$). -/
theorem sampleVariance_affineMix_optimalScaledSampleMixWeight_le {lam : ℝ} (hlam : lam ≠ 0)
    (x y : κ → ℝ) (α : ℝ) :
    sampleVariance (fun k ↦
        affineMix (optimalScaledSampleMixWeight lam x y) (x k) (y k / lam)) ≤
      sampleVariance (fun k ↦ affineMix α (x k) (y k / lam)) := by
  rw [optimalScaledSampleMixWeight_eq_optimalSampleMixWeight_div hlam x y]
  exact sampleVariance_affineMix_optimalSampleMixWeight_le x (fun k ↦ y k / lam) α

section UniformOnBridge

variable [MeasurableSpace κ] [MeasurableSingletonClass κ]

private lemma integral_uniformOn_univ_eq_sampleMean (x : κ → ℝ) :
    ∫ k, x k ∂uniformOn (Set.univ : Set κ) = sampleMean x := by
  rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, sampleMean_apply,
    div_eq_inv_mul]

/-- Population variance under `uniformOn Set.univ` equals `ProbabilityTheory.sampleVariance`. -/
theorem variance_uniformOn_univ_eq_sampleVariance (x : κ → ℝ) :
    Var[x; uniformOn (Set.univ : Set κ)] = sampleVariance x := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hempty : (Set.univ : Set κ) = ∅ := Set.univ_eq_empty_iff.mpr hκ
    simp [hempty]
  · have hae : AEMeasurable x (uniformOn (Set.univ : Set κ)) :=
      Set.aemeasurable_uniformOn (Set.univ : Set κ) x
    rw [variance_eq_integral hae, integral_uniformOn_univ_eq_sampleMean x,
      TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, sampleVariance_def,
      sampleCentralMoment_def, div_eq_inv_mul]

/-- Population covariance under `uniformOn Set.univ` equals
`ProbabilityTheory.sampleCovariance`. -/
theorem covariance_uniformOn_univ_eq_sampleCovariance (x y : κ → ℝ) :
    cov[x, y; uniformOn (Set.univ : Set κ)] = sampleCovariance x y := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hempty : (Set.univ : Set κ) = ∅ := Set.univ_eq_empty_iff.mpr hκ
    simp [hempty]
  · rw [covariance, integral_uniformOn_univ_eq_sampleMean x,
      integral_uniformOn_univ_eq_sampleMean y, TauCeti.Probability.integral_uniformOn_univ,
      smul_eq_mul, sampleCovariance_def, div_eq_inv_mul]

/-- Population `optimalMixWeight` under `uniformOn Set.univ` equals
`ProbabilityTheory.optimalSampleMixWeight`. -/
theorem optimalMixWeight_uniformOn_univ_eq_optimalSampleMixWeight (x y : κ → ℝ) :
    optimalMixWeight x y (uniformOn (Set.univ : Set κ)) = optimalSampleMixWeight x y := by
  rw [optimalMixWeight_def, optimalSampleMixWeight_def,
    variance_uniformOn_univ_eq_sampleVariance, variance_uniformOn_univ_eq_sampleVariance,
    covariance_uniformOn_univ_eq_sampleCovariance]

end UniformOnBridge

end SampleCounterpart

/-! ### 5. Non-Degenerate Extrapolation and Sharpness Witnesses -/

section BenchmarkWitnesses

private def cvBenchX : Fin 3 → ℝ := ![-1, 0, 1]

private def cvBenchY : Fin 3 → ℝ := ![-3, 1, 2]

private lemma sampleMean_cvBenchX : sampleMean cvBenchX = 0 := by
  rw [sampleMean_apply, Fin.sum_univ_three]; norm_num [cvBenchX]

private lemma sampleMean_cvBenchY : sampleMean cvBenchY = 0 := by
  rw [sampleMean_apply, Fin.sum_univ_three]; norm_num [cvBenchY]

private lemma sampleVariance_cvBenchX : sampleVariance cvBenchX = 2 / 3 := by
  rw [sampleVariance_def, sampleCentralMoment_def, sampleMean_cvBenchX, Fin.sum_univ_three]
  norm_num [cvBenchX]

private lemma sampleVariance_cvBenchY : sampleVariance cvBenchY = 14 / 3 := by
  rw [sampleVariance_def, sampleCentralMoment_def, sampleMean_cvBenchY, Fin.sum_univ_three]
  norm_num [cvBenchY]

private lemma sampleCovariance_cvBenchXY : sampleCovariance cvBenchX cvBenchY = 5 / 3 := by
  rw [sampleCovariance_def, sampleMean_cvBenchX, sampleMean_cvBenchY, Fin.sum_univ_three]
  norm_num [cvBenchX, cvBenchY]

private lemma optimalSampleMixWeight_cvBench :
    optimalSampleMixWeight cvBenchX cvBenchY = 3 / 2 := by
  rw [optimalSampleMixWeight_def, sampleVariance_cvBenchX, sampleVariance_cvBenchY,
    sampleCovariance_cvBenchXY]; norm_num

private lemma sampleVariance_affineMix_cvBench :
    sampleVariance (fun k ↦ affineMix (optimalSampleMixWeight cvBenchX cvBenchY)
      (cvBenchX k) (cvBenchY k)) = 1 / 6 := by
  rw [sampleVariance_affineMix, optimalSampleMixWeight_cvBench, sampleVariance_cvBenchX,
    sampleVariance_cvBenchY, sampleCovariance_cvBenchXY]; norm_num

/-- Non-degenerate three-point empirical witness where $\mathrm{Cov}_n(x, y) > \mathrm{Var}_n(x)
> 0$, forcing the optimal weight $\alpha^* = 3 / 2 > 1$ outside $[0, 1]$ and achieving strict
non-zero variance reduction below both individual estimators. -/
theorem exists_extrapolated_optimalSampleMixWeight_strict_reduction :
    ∃ x y : Fin 3 → ℝ,
      sampleMean x = 0 ∧ sampleMean y = 0 ∧
      0 < sampleVariance x ∧ sampleVariance x < sampleCovariance x y ∧
      1 < optimalSampleMixWeight x y ∧
      0 < sampleVariance (fun k ↦ affineMix (optimalSampleMixWeight x y) (x k) (y k)) ∧
      sampleVariance (fun k ↦ affineMix (optimalSampleMixWeight x y) (x k) (y k)) <
        sampleVariance x ∧
      sampleVariance (fun k ↦ affineMix (optimalSampleMixWeight x y) (x k) (y k)) <
        sampleVariance y := by
  refine ⟨cvBenchX, cvBenchY, sampleMean_cvBenchX, sampleMean_cvBenchY, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sampleVariance_cvBenchX]; norm_num
  · rw [sampleVariance_cvBenchX, sampleCovariance_cvBenchXY]; norm_num
  · rw [optimalSampleMixWeight_cvBench]; norm_num
  · rw [sampleVariance_affineMix_cvBench]; norm_num
  · rw [sampleVariance_affineMix_cvBench, sampleVariance_cvBenchX]; norm_num
  · rw [sampleVariance_affineMix_cvBench, sampleVariance_cvBenchY]; norm_num

/-- Non-degenerate probability-space witness on `Fin 3` under `uniformOn Set.univ` where two
mean-zero square-integrable estimators satisfy $\mathrm{Cov}_\mu(X, Y) > \mathrm{Var}_\mu(X) > 0$,
yielding extrapolated optimal weight $\alpha^* > 1$ and strict variance reduction below both $X$
and $Y$. -/
theorem exists_extrapolated_optimalMixWeight_strict_reduction :
    ∃ X Y : Fin 3 → ℝ,
      let μ := uniformOn (Set.univ : Set (Fin 3))
      ∫ ω, X ω ∂μ = 0 ∧ ∫ ω, Y ω ∂μ = 0 ∧
      0 < Var[X; μ] ∧ Var[X; μ] < cov[X, Y; μ] ∧
      1 < optimalMixWeight X Y μ ∧
      0 < Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] ∧
      Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] < Var[X; μ] ∧
      Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] < Var[Y; μ] := by
  refine ⟨cvBenchX, cvBenchY, ?_⟩
  dsimp only
  rw [TauCeti.Probability.integral_uniformOn_univ, TauCeti.Probability.integral_uniformOn_univ,
    smul_eq_mul, smul_eq_mul, ← div_eq_inv_mul, ← div_eq_inv_mul,
    ← sampleMean_apply, ← sampleMean_apply, sampleMean_cvBenchX, sampleMean_cvBenchY,
    variance_uniformOn_univ_eq_sampleVariance, variance_uniformOn_univ_eq_sampleVariance,
    variance_uniformOn_univ_eq_sampleVariance, covariance_uniformOn_univ_eq_sampleCovariance,
    optimalMixWeight_uniformOn_univ_eq_optimalSampleMixWeight,
    sampleVariance_cvBenchX, sampleVariance_cvBenchY, sampleCovariance_cvBenchXY,
    sampleVariance_affineMix_cvBench, optimalSampleMixWeight_cvBench]
  norm_num

/-- Sharpness witness for uniqueness in `ProbabilityTheory.variance_affineMix_eq_min_iff`: when
$X = Y$ is a non-constant square-integrable estimator ($\mathrm{Var}_\mu(X) > 0$) so that
$\mathrm{Var}_\mu(X - Y) = 0$, every weight $\alpha \neq \mathrm{optimalMixWeight}(X, Y, \mu)$
achieves the exact minimum variance. -/
theorem exists_nonunique_affineMix_minimizer_of_variance_sub_eq_zero :
    ∃ X Y : Fin 3 → ℝ,
      let μ := uniformOn (Set.univ : Set (Fin 3))
      MemLp X 2 μ ∧ MemLp Y 2 μ ∧
      0 < Var[X; μ] ∧ Var[X - Y; μ] = 0 ∧
      ∃ α : ℝ, α ≠ optimalMixWeight X Y μ ∧
        Var[fun ω ↦ affineMix α (X ω) (Y ω); μ] =
          Var[fun ω ↦ affineMix (optimalMixWeight X Y μ) (X ω) (Y ω); μ] := by
  let μ : Measure (Fin 3) := uniformOn (Set.univ : Set (Fin 3))
  have hmem : MemLp cvBenchX 2 μ := MemLp.of_discrete
  refine ⟨cvBenchX, cvBenchX, hmem, hmem, ?_, ?_, 1, ?_, ?_⟩
  · rw [variance_uniformOn_univ_eq_sampleVariance, sampleVariance_cvBenchX]
    norm_num
  · simp [sub_self]
  · rw [optimalMixWeight_uniformOn_univ_eq_optimalSampleMixWeight, optimalSampleMixWeight_self]
    norm_num
  · simp only [affineMix_self]

end BenchmarkWitnesses

end ProbabilityTheory
