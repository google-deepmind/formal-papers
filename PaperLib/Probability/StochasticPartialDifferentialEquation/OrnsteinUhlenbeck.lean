module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.CovarianceBilin
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.Semigroups.ExponentialShift
public import TauCeti.Analysis.Semigroups.Identity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Infinite-Dimensional Ornstein–Uhlenbeck Covariances, Lyapunov Equations, and Invariant Gaussians

This module formalizes covariance operator flows, Hilbert–Schmidt trace regularization, exponential
stationarity, infinite-dimensional algebraic Lyapunov uniqueness, and invariant Gaussian probability
measures for linear Ornstein–Uhlenbeck evolutions on real Hilbert spaces:

1. **Finite-horizon and stationary covariance forms and operators**: continuous bilinear forms and
   bounded operators $\langle Q_t x, y \rangle_H =
   \int_0^t \langle R T_{\mathbb{R}}(s) x, T_{\mathbb{R}}(s) y \rangle_H\,\mathrm{d}s$ and
   $\langle Q_\infty x, y \rangle_H =
   \int_0^\infty \langle R T_{\mathbb{R}}(s) x, T_{\mathbb{R}}(s) y \rangle_H\,\mathrm{d}s$ under
   exponential stability $\Vert T_{\mathbb{R}}(s) \Vert \le M e^{-\gamma s}$ ($\gamma > 0$), with
   explicit Bochner integrability guards on $(0, \infty)$.
2. **Scalar specialization and non-decay obstruction**: closed-form scalar variance
   $\frac{\sigma^2}{2\gamma}(1 - e^{-2\gamma t})$ and Mehler stationary variance
   $\frac{\sigma^2}{2\gamma}$ on $\mathbb{R}$, contrasted with linear variance growth
   $Q_t = t\,\mathrm{id}_{\mathbb{R}}$ and Lyapunov insolubility for $T = \mathrm{id}_{\mathbb{R}}$.
3. **Positivity, cocycle law, Loewner monotonicity, and Hilbert–Schmidt trace identity**: symmetry,
   positivity, $Q_{s+t} = Q_s + S(s) Q_t S(s)^*$ ($S(s) = T(s)^*$), Loewner monotonicity, and the
   separability-free Parseval–Tonelli identity
   $\sum_{i \in I} \langle Q_t e_i, e_i \rangle_H =
   \int_0^t \mathcal{E}_{\mathrm{HS}}(S(s) G)\,\mathrm{d}s$ in $[0, \infty]$.
4. **Exponential stationarity, algebraic Lyapunov uniqueness, and invariant Gaussian measures**:
   operator-norm bounds, geometric convergence $Q_t \to Q_\infty$, fixed-point invariance
   $S(t) Q_\infty S(t)^* + Q_t = Q_\infty$, existence and uniqueness on $\mathrm{dom}(D)$ for
   $\langle P D x, y \rangle_H + \langle P x, D y \rangle_H = -\langle R x, y \rangle_H$, centered
   Gaussian invariance $(S(t)_\# \nu) * \mu_t = \nu$, and shifted-mean non-invariance.

## Main declarations

* `ProbabilityTheory.ouCovarianceBilin`, `ProbabilityTheory.ouCovarianceOp`,
  `ProbabilityTheory.stationaryOUCovarianceBilin`, `ProbabilityTheory.stationaryOUCovarianceOp`:
  finite-horizon and stationary Ornstein–Uhlenbeck covariance bilinear forms and bounded operators.
* `ProbabilityTheory.ouCovarianceOp_add`, `ProbabilityTheory.ouCovarianceOp_mono`,
  `ProbabilityTheory.tsum_ofReal_inner_ouCovarianceOp_eq_lintegral_hilbertSchmidtEnergy`,
  `ProbabilityTheory.summable_inner_ouCovarianceOp_iff`: cocycle law, Loewner monotonicity, and
  Hilbert–Schmidt trace regularization identity.
* `ProbabilityTheory.norm_stationaryOUCovarianceOp_le`,
  `ProbabilityTheory.norm_stationaryOUCovarianceOp_sub_ouCovarianceOp_le`,
  `ProbabilityTheory.tendsto_ouCovarianceOp_atTop`,
  `ProbabilityTheory.adjoint_comp_stationaryOUCovarianceOp_comp_add_ouCovarianceOp`: stationary
  operator-norm bound, geometric convergence rate, and fixed-point invariance.
* `ProbabilityTheory.stationaryOUCovarianceOp_lyapunov_eq`,
  `ProbabilityTheory.lyapunov_eq_iff_eq_stationaryOUCovarianceOp`: existence and uniqueness for the
  infinite-dimensional algebraic Lyapunov equation on `T.generator.domain`.
* `ProbabilityTheory.map_adjoint_conv_eq_self_of_stationaryOUCovarianceOp`,
  `ProbabilityTheory.map_adjoint_map_add_conv_ne_of_ne`: centered Gaussian invariance under the
  Ornstein–Uhlenbeck transition step and shifted-mean non-invariance.

## References

* Björn Birnir, Luis Bonilla, Manuel Carretero, Filippo Terragni, *The statistical theory of the
  angiogenesis equations*, arXiv:2210.15584 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter InnerProductSpace Complex TauCeti.Semigroups
open scoped NNReal ENNReal Topology RealInnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

/-! ### Finite-Horizon and Stationary Ornstein–Uhlenbeck Covariance Operators -/

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma continuous_inner_realOperator (T : StronglyContinuousSemigroup H)
    (R : H →L[ℝ] H) (x y : H) :
    Continuous (fun s : ℝ ↦ ⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ) :=
  (R.continuous.comp (T.continuous_realOperator_apply x)).inner (T.continuous_realOperator_apply y)

private lemma intervalIntegrable_inner_realOperator (T : StronglyContinuousSemigroup H)
    (R : H →L[ℝ] H) (x y : H) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ ⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ) volume a b :=
  (continuous_inner_realOperator T R x y).intervalIntegrable a b

omit [CompleteSpace H] in
private lemma norm_inner_realOperator_le_of_norm_le {T : StronglyContinuousSemigroup H}
    (R : H →L[ℝ] H) {s B : ℝ} (hB0 : 0 ≤ B) (hTs : ‖T.realOperator s‖ ≤ B) (x y : H) :
    ‖⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ‖ ≤ (B ^ 2 * ‖R‖) * ‖x‖ * ‖y‖ := by
  have hTsx := ((T.realOperator s).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hTs (norm_nonneg x))
  have hTsy := ((T.realOperator s).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right hTs (norm_nonneg y))
  have hRTsx := (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hTsx (norm_nonneg R))
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul hRTsx hTsy (norm_nonneg _) (by positivity)).trans_eq (by ring))

private noncomputable def mkContinuousBilin (f : H → H → ℝ)
    (haddL : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hsmulL : ∀ (c : ℝ) x y, f (c • x) y = c * f x y)
    (haddR : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ + f x y₂)
    (hsmulR : ∀ (c : ℝ) x y, f x (c • y) = c * f x y)
    (hbound : ∃ C : ℝ, ∀ x y, ‖f x y‖ ≤ C * ‖x‖ * ‖y‖) : H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuousOfExistsBound₂
    (LinearMap.mk₂ ℝ f haddL (fun c x y ↦ by rw [hsmulL, smul_eq_mul])
      haddR (fun c x y ↦ by rw [hsmulR, smul_eq_mul])) hbound

/-- Finite-horizon Ornstein–Uhlenbeck covariance bilinear form $q_t(x, y)$. -/
noncomputable def ouCovarianceBilin (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H)
    (t : ℝ≥0) : H →L[ℝ] H →L[ℝ] ℝ :=
  mkContinuousBilin
    (fun x y ↦ ∫ s in (0 : ℝ)..(t : ℝ), ⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ)
    (fun x₁ x₂ y ↦ by
      simp_rw [map_add, inner_add_left]
      exact intervalIntegral.integral_add (intervalIntegrable_inner_realOperator T R x₁ y 0 t)
        (intervalIntegrable_inner_realOperator T R x₂ y 0 t))
    (fun c x y ↦ by simp_rw [map_smul, real_inner_smul_left, intervalIntegral.integral_const_mul])
    (fun x y₁ y₂ ↦ by
      simp_rw [map_add, inner_add_right]
      exact intervalIntegral.integral_add (intervalIntegrable_inner_realOperator T R x y₁ 0 t)
        (intervalIntegrable_inner_realOperator T R x y₂ 0 t))
    (fun c x y ↦ by simp_rw [map_smul, real_inner_smul_right, intervalIntegral.integral_const_mul])
    (by
      obtain ⟨ω, M, hM⟩ := T.existsGrowthBound
      let K : ℝ := M * Real.exp (max ω 0 * (t : ℝ))
      have hK0 : 0 ≤ K := mul_nonneg (zero_le_one.trans hM.one_le) (Real.exp_nonneg _)
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.val_nonneg
      refine ⟨(t : ℝ) * K ^ 2 * ‖R‖, fun x y ↦ ?_⟩
      have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) (t : ℝ),
          ‖⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ‖ ≤ K ^ 2 * ‖R‖ * ‖x‖ * ‖y‖ := by
        intro s hs; rw [Set.uIoc_of_le ht0] at hs
        exact norm_inner_realOperator_le_of_norm_le R hK0
          (hM.norm_le_mul_exp_max_zero_mul_of_le hs.1.le hs.2) x y
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq
        (by rw [sub_zero, abs_of_nonneg ht0]; ring))

/-- Pointwise formula for `ProbabilityTheory.ouCovarianceBilin`. -/
@[simp, grind =]
lemma ouCovarianceBilin_apply (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) (t : ℝ≥0)
    (x y : H) : ouCovarianceBilin T R t x y =
      ∫ s in (0 : ℝ)..(t : ℝ), ⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ := by rfl

/-- At horizon $t = 0$, `ProbabilityTheory.ouCovarianceBilin` vanishes identically. -/
@[simp]
lemma ouCovarianceBilin_zero (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) :
    ouCovarianceBilin T R 0 = 0 := by ext x y; simp

/-- Finite-horizon Ornstein–Uhlenbeck covariance operator $Q_t \in \mathcal{L}(H)$ representing
`ProbabilityTheory.ouCovarianceBilin` via $\langle Q_t x, y \rangle_H = q_t(x, y)$. -/
noncomputable def ouCovarianceOp (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H)
    (t : ℝ≥0) : H →L[ℝ] H :=
  continuousLinearMapOfBilin (ouCovarianceBilin T R t)

/-- Definitional formula for `ProbabilityTheory.ouCovarianceOp` via Riesz representation of
`ProbabilityTheory.ouCovarianceBilin`. -/
lemma ouCovarianceOp_def (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) (t : ℝ≥0) :
    ouCovarianceOp T R t = continuousLinearMapOfBilin (ouCovarianceBilin T R t) := by rfl

/-- Inner-product representation of `ProbabilityTheory.ouCovarianceOp`. -/
@[simp, grind =]
lemma inner_ouCovarianceOp_left (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) (t : ℝ≥0)
    (x y : H) : ⟪ouCovarianceOp T R t x, y⟫_ℝ =
      ∫ s in (0 : ℝ)..(t : ℝ), ⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ := by
  rw [ouCovarianceOp_def, continuousLinearMapOfBilin_apply, ouCovarianceBilin_apply]

/-- At horizon $t = 0$, `ProbabilityTheory.ouCovarianceOp` vanishes. -/
@[simp]
lemma ouCovarianceOp_zero (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) :
    ouCovarianceOp T R 0 = 0 := by
  rw [ouCovarianceOp_def, ouCovarianceBilin_zero, continuousLinearMapOfBilin_zero]

private lemma integrableOn_and_norm_setIntegral_Ioi_le_of_hasGrowthBound
    (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) {γ M : ℝ}
    (hT : T.HasGrowthBound (-γ) M) (hγ : 0 < γ) (x y : H) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ ↦ ⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ)
      (Set.Ioi (t : ℝ)) volume ∧
    ‖∫ s in Set.Ioi (t : ℝ), ⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ‖ ≤
      (M ^ 2 * ‖R‖ / (2 * γ) * Real.exp (-2 * γ * (t : ℝ))) * ‖x‖ * ‖y‖ := by
  have hM0 : 0 ≤ M := zero_le_one.trans hT.one_le
  have h2γ : -2 * γ < 0 := by linarith
  have hexp_int : IntegrableOn
      (fun s : ℝ ↦ (M ^ 2 * ‖R‖ * ‖x‖ * ‖y‖) * Real.exp ((-2 * γ) * s))
      (Set.Ioi (t : ℝ)) volume := (integrableOn_exp_mul_Ioi h2γ (t : ℝ)).const_mul _
  have hpoint : ∀ s ∈ Set.Ioi (t : ℝ),
      ‖⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ‖ ≤
        (M ^ 2 * ‖R‖ * ‖x‖ * ‖y‖) * Real.exp ((-2 * γ) * s) := fun s hs ↦ by
    have hs0 : 0 ≤ s := (t.val_nonneg.trans_lt hs).le
    have hB0 : 0 ≤ M * Real.exp (-γ * s) := mul_nonneg hM0 (Real.exp_nonneg _)
    refine (norm_inner_realOperator_le_of_norm_le R hB0 (hT.bound s hs0) x y).trans_eq ?_
    have hexp : Real.exp (-γ * s) ^ 2 = Real.exp ((-2 * γ) * s) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linear_combination (M ^ 2 * ‖R‖ * ‖x‖ * ‖y‖) * hexp
  have hint : IntegrableOn (fun s : ℝ ↦ ⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ)
      (Set.Ioi (t : ℝ)) volume :=
    hexp_int.mono' (continuous_inner_realOperator T R x y).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi hpoint)
  refine ⟨hint, (norm_integral_le_integral_norm _).trans <|
    (setIntegral_mono_on hint.norm hexp_int measurableSet_Ioi hpoint).trans_eq ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi h2γ (t : ℝ)]
  have : 2 * γ ≠ 0 := by positivity
  field_simp

/-- Under an exponentially stable growth bound $\Vert T_{\mathbb{R}}(s) \Vert \le M e^{-\gamma s}$
($\gamma > 0$), every integrand
$s \mapsto \langle R T_{\mathbb{R}}(s) x, T_{\mathbb{R}}(s) y \rangle_H$ is Bochner integrable on
$(0, \infty)$. -/
theorem integrableOn_inner_realOperator_Ioi_of_hasGrowthBound
    (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) {γ M : ℝ}
    (hT : T.HasGrowthBound (-γ) M) (hγ : 0 < γ) (x y : H) :
    IntegrableOn (fun s : ℝ ↦ ⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ)
      (Set.Ioi (0 : ℝ)) volume :=
  (integrableOn_and_norm_setIntegral_Ioi_le_of_hasGrowthBound T R hT hγ x y 0).1

/-- Stationary Ornstein–Uhlenbeck covariance bilinear form $q_\infty(x, y)$, equal to the
improper integral on $(0, \infty)$ under exponential stability of $T$ and $0$ otherwise. -/
noncomputable def stationaryOUCovarianceBilin (T : StronglyContinuousSemigroup H)
    (R : H →L[ℝ] H) : H →L[ℝ] H →L[ℝ] ℝ := by
  classical
  exact if h : ∃ γ > 0, ∃ M, T.HasGrowthBound (-γ) M then
    mkContinuousBilin
      (fun x y ↦ ∫ s in Set.Ioi (0 : ℝ), ⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ)
      (fun x₁ x₂ y ↦ by
        obtain ⟨γ, hγ, M, hT⟩ := h; simp_rw [map_add, inner_add_left]
        exact integral_add (integrableOn_inner_realOperator_Ioi_of_hasGrowthBound T R hT hγ x₁ y)
          (integrableOn_inner_realOperator_Ioi_of_hasGrowthBound T R hT hγ x₂ y))
      (fun c x y ↦ by simp_rw [map_smul, real_inner_smul_left, integral_const_mul])
      (fun x y₁ y₂ ↦ by
        obtain ⟨γ, hγ, M, hT⟩ := h; simp_rw [map_add, inner_add_right]
        exact integral_add (integrableOn_inner_realOperator_Ioi_of_hasGrowthBound T R hT hγ x y₁)
          (integrableOn_inner_realOperator_Ioi_of_hasGrowthBound T R hT hγ x y₂))
      (fun c x y ↦ by simp_rw [map_smul, real_inner_smul_right, integral_const_mul])
      (by
        obtain ⟨γ, hγ, M, hT⟩ := h
        refine ⟨M ^ 2 * ‖R‖ / (2 * γ), fun x y ↦ ?_⟩
        simpa using
          (integrableOn_and_norm_setIntegral_Ioi_le_of_hasGrowthBound T R hT hγ x y 0).2)
  else 0

/-- When $T$ admits no exponentially stable growth bound,
`ProbabilityTheory.stationaryOUCovarianceBilin` evaluates to $0$. -/
@[simp]
lemma stationaryOUCovarianceBilin_of_not_exists_hasGrowthBound
    (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H)
    (h : ¬ ∃ γ > 0, ∃ M, T.HasGrowthBound (-γ) M) :
    stationaryOUCovarianceBilin T R = 0 := by classical simp [stationaryOUCovarianceBilin, h]

/-- Under an exponentially stable growth bound $T.\mathrm{HasGrowthBound}\,(-\gamma)\,M$ with
$\gamma > 0$, `ProbabilityTheory.stationaryOUCovarianceBilin` evaluates to the improper Bochner
integral on $(0, \infty)$. -/
lemma stationaryOUCovarianceBilin_apply_of_hasGrowthBound
    (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) {γ M : ℝ}
    (hT : T.HasGrowthBound (-γ) M) (hγ : 0 < γ) (x y : H) :
    stationaryOUCovarianceBilin T R x y =
      ∫ s in Set.Ioi (0 : ℝ), ⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ := by
  classical
  have hex : ∃ γ > 0, ∃ M, T.HasGrowthBound (-γ) M := ⟨γ, hγ, M, hT⟩
  simp only [stationaryOUCovarianceBilin, hex, ↓reduceDIte]; rfl

/-- Stationary Ornstein–Uhlenbeck covariance operator $Q_\infty \in \mathcal{L}(H)$ representing
`ProbabilityTheory.stationaryOUCovarianceBilin`. -/
noncomputable def stationaryOUCovarianceOp (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) :
    H →L[ℝ] H := continuousLinearMapOfBilin (stationaryOUCovarianceBilin T R)

/-- Definitional formula for `ProbabilityTheory.stationaryOUCovarianceOp` via Riesz representation
of `ProbabilityTheory.stationaryOUCovarianceBilin`. -/
lemma stationaryOUCovarianceOp_def (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) :
    stationaryOUCovarianceOp T R =
      continuousLinearMapOfBilin (stationaryOUCovarianceBilin T R) := by rfl

/-- When $T$ admits no exponentially stable growth bound,
`ProbabilityTheory.stationaryOUCovarianceOp` evaluates to $0$. -/
@[simp]
lemma stationaryOUCovarianceOp_of_not_exists_hasGrowthBound
    (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H)
    (h : ¬ ∃ γ > 0, ∃ M, T.HasGrowthBound (-γ) M) :
    stationaryOUCovarianceOp T R = 0 := by
  rw [stationaryOUCovarianceOp_def, stationaryOUCovarianceBilin_of_not_exists_hasGrowthBound T R h,
    continuousLinearMapOfBilin_zero]

/-- Under an exponentially stable growth bound $T.\mathrm{HasGrowthBound}\,(-\gamma)\,M$ with
$\gamma > 0$, the inner product with `ProbabilityTheory.stationaryOUCovarianceOp` equals the
Bochner integral on $(0, \infty)$. -/
lemma inner_stationaryOUCovarianceOp_left_of_hasGrowthBound
    (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) {γ M : ℝ}
    (hT : T.HasGrowthBound (-γ) M) (hγ : 0 < γ) (x y : H) :
    ⟪stationaryOUCovarianceOp T R x, y⟫_ℝ =
      ∫ s in Set.Ioi (0 : ℝ), ⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ := by
  rw [stationaryOUCovarianceOp_def, continuousLinearMapOfBilin_apply,
    stationaryOUCovarianceBilin_apply_of_hasGrowthBound T R hT hγ]

end Definitions

/-! ### Scalar Specialization and Non-Decay Obstruction -/

section ScalarAndObstruction

private lemma inner_expShift_id_real_apply (γ σ x y s : ℝ) (hs : 0 ≤ s) :
    ⟪((σ ^ 2) • ContinuousLinearMap.id ℝ ℝ)
        (((StronglyContinuousSemigroup.id ℝ).expShift γ).realOperator s x),
      ((StronglyContinuousSemigroup.id ℝ).expShift γ).realOperator s y⟫_ℝ =
      (σ ^ 2 * x * y) * Real.exp ((-2 * γ) * s) := by
  rw [(StronglyContinuousSemigroup.id ℝ).expShift_realOperator_apply_of_nonneg γ s hs,
    (StronglyContinuousSemigroup.id ℝ).expShift_realOperator_apply_of_nonneg γ s hs]
  simp only [(StronglyContinuousSemigroup.id ℝ).realOperator_def,
    StronglyContinuousSemigroup.id_apply, ContinuousLinearMap.id_apply, smul_apply,
    RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have hexp : Real.exp (-(γ * s)) * Real.exp (-(γ * s)) = Real.exp ((-2 * γ) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (σ ^ 2 * x * y) * hexp

/-- On $H = \mathbb{R}$, for the exponentially decaying semigroup
$T(s) = e^{-\gamma s}\,\mathrm{id}_{\mathbb{R}}$ ($\gamma > 0$) and noise covariance
$R = \sigma^2\,\mathrm{id}_{\mathbb{R}}$, the finite-horizon Ornstein–Uhlenbeck covariance operator
equals $\frac{\sigma^2}{2\gamma}(1 - e^{-2\gamma t})\,\mathrm{id}_{\mathbb{R}}$. -/
theorem ouCovarianceOp_expShift_id_real {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) (t : ℝ≥0) :
    ouCovarianceOp ((StronglyContinuousSemigroup.id ℝ).expShift γ)
      ((σ ^ 2) • ContinuousLinearMap.id ℝ ℝ) t =
      (σ ^ 2 / (2 * γ) * (1 - Real.exp (-2 * γ * (t : ℝ)))) • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext; intro x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_ouCovarianceOp_left]
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.val_nonneg
  rw [intervalIntegral.integral_congr (g := fun s ↦ (σ ^ 2 * x * y) * Real.exp ((-2 * γ) * s))
    (fun s hs ↦ inner_expShift_id_real_apply γ σ x y s ((Set.uIcc_of_le ht0 ▸ hs).1)),
    intervalIntegral.integral_const_mul]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Real.exp ((-2 * γ) * u) / (-2 * γ))
      (Real.exp ((-2 * γ) * s)) s := fun s ↦ by
    refine ((((hasDerivAt_id' s).const_mul (-2 * γ)).exp).div_const (-2 * γ)).congr_deriv ?_
    have : -2 * γ ≠ 0 := by linarith
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp only [smul_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
    smul_eq_mul, mul_zero, Real.exp_zero]
  have : 2 * γ ≠ 0 := by positivity
  field_simp; ring

/-- On $H = \mathbb{R}$, for the exponentially decaying semigroup
$T(s) = e^{-\gamma s}\,\mathrm{id}_{\mathbb{R}}$ ($\gamma > 0$) and noise covariance
$R = \sigma^2\,\mathrm{id}_{\mathbb{R}}$, the stationary Ornstein–Uhlenbeck covariance operator
equals the Mehler variance operator $\frac{\sigma^2}{2\gamma}\,\mathrm{id}_{\mathbb{R}}$. -/
theorem stationaryOUCovarianceOp_expShift_id_real {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) :
    stationaryOUCovarianceOp ((StronglyContinuousSemigroup.id ℝ).expShift γ)
      ((σ ^ 2) • ContinuousLinearMap.id ℝ ℝ) =
      (σ ^ 2 / (2 * γ)) • ContinuousLinearMap.id ℝ ℝ := by
  have hT : ((StronglyContinuousSemigroup.id ℝ).expShift γ).HasGrowthBound (-γ) 1 := by
    simpa using (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℝ)).expShift (lambda := γ)
  apply ContinuousLinearMap.ext; intro x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_stationaryOUCovarianceOp_left_of_hasGrowthBound _ _ hT hγ]
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun s hs ↦ inner_expShift_id_real_apply γ σ x y s hs.le), integral_const_mul,
    integral_exp_mul_Ioi (by linarith : -2 * γ < 0) 0]
  simp only [smul_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
    smul_eq_mul, mul_zero, Real.exp_zero]
  have : 2 * γ ≠ 0 := by positivity
  field_simp

/-- Conservative linear-growth obstruction: for $T = \mathrm{id}_{\mathbb{R}}$ and unit noise
covariance $R = \mathrm{id}_{\mathbb{R}}$, the finite-horizon covariance operator grows linearly as
$Q_t = t\,\mathrm{id}_{\mathbb{R}}$. -/
theorem ouCovarianceOp_id_real (t : ℝ≥0) :
    ouCovarianceOp (StronglyContinuousSemigroup.id ℝ) (ContinuousLinearMap.id ℝ ℝ) t =
      (t : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext; intro x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_ouCovarianceOp_left]
  have hconst : ∀ s : ℝ,
      ⟪(ContinuousLinearMap.id ℝ ℝ) ((StronglyContinuousSemigroup.id ℝ).realOperator s x),
        (StronglyContinuousSemigroup.id ℝ).realOperator s y⟫_ℝ = ⟪x, y⟫_ℝ :=
    fun s ↦ by simp [(StronglyContinuousSemigroup.id ℝ).realOperator_def]
  simp_rw [hconst]
  rw [intervalIntegral.integral_const, sub_zero, smul_apply, ContinuousLinearMap.id_apply,
    real_inner_smul_left]
  rfl

/-- Conservative Lyapunov obstruction: for the identity semigroup $T = \mathrm{id}_{\mathbb{R}}$
(whose generator vanishes on all of $\mathbb{R}$) and $R = \mathrm{id}_{\mathbb{R}}$, no bounded
linear operator $P \in \mathcal{L}(\mathbb{R})$ solves the algebraic Lyapunov equation on
$\mathrm{dom}(D)$. -/
theorem not_exists_lyapunov_id_real :
    ¬ ∃ P : ℝ →L[ℝ] ℝ,
      ∀ x y : (StronglyContinuousSemigroup.id ℝ).generator.domain,
        ⟪P ((StronglyContinuousSemigroup.id ℝ).generator x), (y : ℝ)⟫_ℝ +
          ⟪P (x : ℝ), (StronglyContinuousSemigroup.id ℝ).generator y⟫_ℝ =
          -⟪(x : ℝ), (y : ℝ)⟫_ℝ := by
  rintro ⟨P, hP⟩
  have hmem : (1 : ℝ) ∈ (StronglyContinuousSemigroup.id ℝ).generator.domain := by
    rw [StronglyContinuousSemigroup.generator_domain, StronglyContinuousSemigroup.id_domain_eq_top]
    trivial
  have hgen0 : (StronglyContinuousSemigroup.id ℝ).generator ⟨1, hmem⟩ = 0 := by
    have h0 := StronglyContinuousSemigroup.id_generator_eq_zero (X := ℝ)
    exact ((LinearPMap.ext_iff.mp h0).2 (x := 1) (hf := hmem) (hg := trivial)).trans rfl
  have h1 := hP ⟨1, hmem⟩ ⟨1, hmem⟩
  rw [hgen0] at h1; simp at h1

end ScalarAndObstruction

/-! ### Positivity, Cocycle Identity, Loewner Monotonicity, and Hilbert–Schmidt Trace Formula -/

section FiniteHorizonProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If $R \in \mathcal{L}(H)$ is symmetric, then the finite-horizon Ornstein–Uhlenbeck covariance
operator $Q_t$ is symmetric. -/
theorem isSymmetric_ouCovarianceOp (T : StronglyContinuousSemigroup H) {R : H →L[ℝ] H}
    (hR : (R : H →ₗ[ℝ] H).IsSymmetric) (t : ℝ≥0) :
    (ouCovarianceOp T R t : H →ₗ[ℝ] H).IsSymmetric := by
  intro x y
  change ⟪ouCovarianceOp T R t x, y⟫_ℝ = ⟪x, ouCovarianceOp T R t y⟫_ℝ
  rw [real_inner_comm (ouCovarianceOp T R t y) x, inner_ouCovarianceOp_left,
    inner_ouCovarianceOp_left]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [hR.apply_clm, real_inner_comm]

/-- If $\langle R x, x \rangle_H \ge 0$ for all $x \in H$, then $\langle Q_t x, x \rangle_H \ge 0$
for all $x \in H$ and $t \ge 0$. -/
theorem inner_ouCovarianceOp_self_nonneg (T : StronglyContinuousSemigroup H) {R : H →L[ℝ] H}
    (hR : ∀ x : H, 0 ≤ ⟪R x, x⟫_ℝ) (t : ℝ≥0) (x : H) :
    0 ≤ ⟪ouCovarianceOp T R t x, x⟫_ℝ := by
  rw [inner_ouCovarianceOp_left]
  exact intervalIntegral.integral_nonneg t.val_nonneg fun s _ ↦ hR (T.realOperator s x)

/-- If $R \in \mathcal{L}(H)$ is positive (symmetric and nonnegative), then $Q_t$ is positive. -/
theorem isPositive_ouCovarianceOp (T : StronglyContinuousSemigroup H) {R : H →L[ℝ] H}
    (hR : R.IsPositive) (t : ℝ≥0) :
    (ouCovarianceOp T R t).IsPositive :=
  (ContinuousLinearMap.isPositive_iff _).mpr ⟨isSymmetric_ouCovarianceOp T hR.isSymmetric t,
    inner_ouCovarianceOp_self_nonneg T hR.inner_nonneg_left t⟩

/-- Semigroup cocycle identity $Q_{s+t} = Q_s + S(s) Q_t S(s)^*$ for $S(s) = T(s)^*$ and all
$s, t \ge 0$. -/
theorem ouCovarianceOp_add (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) (s t : ℝ≥0) :
    ouCovarianceOp T R (s + t) =
      ouCovarianceOp T R s + (T s).adjoint ∘L ouCovarianceOp T R t ∘L T s := by
  apply ContinuousLinearMap.ext; intro x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [add_apply, inner_add_left, inner_ouCovarianceOp_left, inner_ouCovarianceOp_left,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, inner_ouCovarianceOp_left, NNReal.coe_add,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inner_realOperator T R x y 0 s)
      (intervalIntegrable_inner_realOperator T R x y s (s + t))]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right
    (fun u : ℝ ↦ ⟪R (T.realOperator u x), T.realOperator u y⟫_ℝ) (s : ℝ)
    (a := (0 : ℝ)) (b := (t : ℝ))
  rw [zero_add, add_comm (t : ℝ) (s : ℝ)] at hshift; rw [← hshift]
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.val_nonneg
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le ht0] at hu
  rw [T.realOperator_add_apply u (s : ℝ) hu.1 s.val_nonneg,
    T.realOperator_add_apply u (s : ℝ) hu.1 s.val_nonneg,
    T.realOperator_coe]

/-- Loewner quadratic-form monotonicity: if $\langle R z, z \rangle_H \ge 0$ for all $z \in H$,
then $\langle Q_s x, x \rangle_H \le \langle Q_t x, x \rangle_H$ whenever $s \le t$. -/
theorem inner_ouCovarianceOp_self_mono (T : StronglyContinuousSemigroup H) {R : H →L[ℝ] H}
    (hR : ∀ z : H, 0 ≤ ⟪R z, z⟫_ℝ) {s t : ℝ≥0} (hst : s ≤ t) (x : H) :
    ⟪ouCovarianceOp T R s x, x⟫_ℝ ≤ ⟪ouCovarianceOp T R t x, x⟫_ℝ := by
  rw [← add_tsub_cancel_of_le hst, ouCovarianceOp_add, add_apply, inner_add_left,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]
  linarith [inner_ouCovarianceOp_self_nonneg T hR (t - s) (T s x)]

/-- Loewner operator-order monotonicity: if $R \in \mathcal{L}(H)$ is positive, then
$s \le t \implies Q_s \le Q_t$ in the Loewner partial order on $H \to_L[\mathbb{R}] H$. -/
theorem ouCovarianceOp_mono (T : StronglyContinuousSemigroup H) {R : H →L[ℝ] H}
    (hR : R.IsPositive) {s t : ℝ≥0} (hst : s ≤ t) :
    ouCovarianceOp T R s ≤ ouCovarianceOp T R t := by
  rw [ContinuousLinearMap.le_def]
  have hadd := ouCovarianceOp_add T R s (t - s)
  rw [add_tsub_cancel_of_le hst] at hadd; rw [hadd, add_sub_cancel_left]
  exact (isPositive_ouCovarianceOp T hR (t - s)).adjoint_conj (T s)

private lemma lintegral_tsum_of_lowerSemicontinuous {α ι : Type*}
    [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) {f : ι → α → ℝ≥0∞} (hf : ∀ i, LowerSemicontinuous (f i)) :
    ∫⁻ x, ∑' i, f i x ∂μ = ∑' i, ∫⁻ x, f i x ∂μ := by
  classical
  let g : Finset ι → α → ℝ≥0∞ := fun s x ↦ ∑ i ∈ s, f i x
  have hg_lsc : ∀ s : Finset ι, LowerSemicontinuous (g s) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa [g] using lowerSemicontinuous_const
    | insert a s ha ih =>
      have hinsert : g (insert a s) = fun x ↦ f a x + g s x := by
        ext x; simp [g, Finset.sum_insert ha]
      exact hinsert ▸ (hf a).add ih
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0∞
  choose U hU_count hU_eq using fun r : D ↦
    TopologicalSpace.isOpen_iUnion_countable (fun s : Finset ι ↦ {x | (r : ℝ≥0∞) < g s x})
      (fun s ↦ (hg_lsc s).isOpen_preimage r)
  let I₀ : Set ι := ⋃ (r : D) (s ∈ U r), (s : Set ι)
  have : Countable D := hD_count.to_subtype
  have hI₀_count : I₀.Countable :=
    countable_iUnion fun r : D ↦ (hU_count r).biUnion fun s _ ↦ s.finite_toSet.countable
  have : Countable I₀ := hI₀_count.to_subtype
  have hle_tsum : ∀ h : ι → ℝ≥0∞, ∑' i : I₀, h i ≤ ∑' i : ι, h i := fun h ↦ by
    rw [tsum_eq_iSup_sum]
    exact iSup_le fun u ↦
      (Finset.sum_map u (Function.Embedding.subtype _) h).symm.trans_le (sum_le_tsum _)
  have hpoint : ∀ x : α, ∑' i : I₀, f i x = ∑' i : ι, f i x := fun x ↦ by
    refine le_antisymm (hle_tsum (fun i ↦ f i x)) (le_of_forall_lt fun c hc ↦ ?_)
    obtain ⟨d, hd_Ioo, hd_D⟩ := hD_dense.inter_open_nonempty _ isOpen_Ioo (exists_between hc)
    rw [tsum_eq_iSup_sum] at hd_Ioo; obtain ⟨s, hs⟩ := lt_iSup_iff.mp hd_Ioo.2
    have hx_mem : x ∈ ⋃ s' : Finset ι, {y | (⟨d, hd_D⟩ : D).val < g s' y} :=
      Set.mem_iUnion.mpr ⟨s, hs⟩
    rw [← hU_eq ⟨d, hd_D⟩] at hx_mem; obtain ⟨s', hs'U, hxs'⟩ := Set.mem_iUnion₂.mp hx_mem
    have hs'_sub : ∀ j ∈ s', j ∈ I₀ :=
      fun j hj ↦ Set.mem_iUnion.mpr ⟨⟨d, hd_D⟩, Set.mem_biUnion hs'U hj⟩
    exact hd_Ioo.1.trans <| hxs'.trans_le <|
      (Finset.sum_subtype_of_mem (fun i ↦ f i x) hs'_sub).symm.trans_le (sum_le_tsum _)
  have hI₀_eq : ∫⁻ x, ∑' i : I₀, f i x ∂μ = ∑' i : I₀, ∫⁻ x, f i x ∂μ :=
    lintegral_tsum fun j : I₀ ↦ (hf j).measurable.aemeasurable
  simp_rw [← hpoint]; rw [hI₀_eq]
  refine le_antisymm (hle_tsum (fun i ↦ ∫⁻ x, f i x ∂μ)) ?_
  rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
  rw [← lintegral_finsetSum s (fun i _ ↦ (hf i).measurable)]
  exact (lintegral_mono fun x ↦ sum_le_tsum s).trans_eq (by simp_rw [← hpoint]; exact hI₀_eq)

/-- Hilbert–Schmidt trace regularization identity: if
$\langle R x, x \rangle_H = \Vert G^* x \Vert_{U_0}^2$ for $G \in \mathcal{L}(U_0, H)$, then
$\sum_{i \in \iota} \langle Q_t b_i, b_i \rangle_H =
\int_0^t \mathcal{E}_{\mathrm{HS}}(S(s) G)\,\mathrm{d}s$ in $[0, \infty]$. -/
theorem tsum_ofReal_inner_ouCovarianceOp_eq_lintegral_hilbertSchmidtEnergy
    {U₀ ι κ : Type*} [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [CompleteSpace U₀]
    (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) (G : U₀ →L[ℝ] H)
    (hRG : ∀ x : H, ⟪R x, x⟫_ℝ = ‖G.adjoint x‖ ^ 2)
    (b : HilbertBasis ι ℝ H) (g : HilbertBasis κ ℝ U₀) (t : ℝ≥0) :
    ∑' i, ENNReal.ofReal ⟪ouCovarianceOp T R t (b i), b i⟫_ℝ =
      ∫⁻ s in Set.Ioc (0 : ℝ) (t : ℝ), ((T s.toNNReal).adjoint ∘L G).hilbertSchmidtEnergy g := by
  have hpoint (s : ℝ) : ((T s.toNNReal).adjoint ∘L G).hilbertSchmidtEnergy g =
      ∑' i, ENNReal.ofReal (‖G.adjoint (T.realOperator s (b i))‖ ^ 2) := by
    have hadj : ((T s.toNNReal).adjoint ∘L G).adjoint = G.adjoint ∘L T s.toNNReal := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    rw [← ContinuousLinearMap.hilbertSchmidtEnergy_adjoint _ g b, hadj,
      ContinuousLinearMap.hilbertSchmidtEnergy_def]
    refine tsum_congr fun i ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ← T.realOperator_def,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcont (i : ι) : Continuous (fun s : ℝ ↦ ‖G.adjoint (T.realOperator s (b i))‖ ^ 2) :=
    ((G.adjoint.continuous.comp (T.continuous_realOperator_apply (b i))).norm).pow 2
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.val_nonneg
  have hint_eq (i : ι) : ENNReal.ofReal ⟪ouCovarianceOp T R t (b i), b i⟫_ℝ =
      ∫⁻ s in Set.Ioc (0 : ℝ) (t : ℝ),
        ENNReal.ofReal (‖G.adjoint (T.realOperator s (b i))‖ ^ 2) := by
    rw [inner_ouCovarianceOp_left]; simp_rw [hRG]; rw [intervalIntegral.integral_of_le ht0]
    exact ofReal_integral_eq_lintegral_ofReal (hcont i).integrableOn_Ioc
      (ae_of_all _ fun _ ↦ sq_nonneg _)
  simp_rw [hint_eq, hpoint]
  exact (lintegral_tsum_of_lowerSemicontinuous (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))
    fun i ↦ (ENNReal.continuous_ofReal.comp (hcont i)).lowerSemicontinuous).symm

/-- Trace-class summability equivalence: under
$\langle R x, x \rangle_H = \Vert G^* x \Vert_{U_0}^2$, $(\langle Q_t b_i, b_i \rangle_H)_i$ is
summable if and only if $\int_0^t \mathcal{E}_{\mathrm{HS}}(S(s) G)\,\mathrm{d}s < \infty$. -/
theorem summable_inner_ouCovarianceOp_iff
    {U₀ ι κ : Type*} [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [CompleteSpace U₀]
    (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) (G : U₀ →L[ℝ] H)
    (hRG : ∀ x : H, ⟪R x, x⟫_ℝ = ‖G.adjoint x‖ ^ 2)
    (b : HilbertBasis ι ℝ H) (g : HilbertBasis κ ℝ U₀) (t : ℝ≥0) :
    Summable (fun i ↦ ⟪ouCovarianceOp T R t (b i), b i⟫_ℝ) ↔
      (∫⁻ s in Set.Ioc (0 : ℝ) (t : ℝ),
        ((T s.toNNReal).adjoint ∘L G).hilbertSchmidtEnergy g) ≠ ∞ := by
  let f : ι → ℝ := fun i ↦ ⟪ouCovarianceOp T R t (b i), b i⟫_ℝ
  have hnn : ∀ i : ι, 0 ≤ f i :=
    fun i ↦ inner_ouCovarianceOp_self_nonneg T (fun x ↦ by rw [hRG]; positivity) t (b i)
  rw [← tsum_ofReal_inner_ouCovarianceOp_eq_lintegral_hilbertSchmidtEnergy T R G hRG b g t]
  change Summable f ↔ (∑' i, ENNReal.ofReal (f i)) ≠ ∞
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg hnn h]; exact ENNReal.ofReal_ne_top
  · have h' : (∑' i, (Real.toNNReal (f i) : ℝ≥0∞)) ≠ ∞ := by simpa [ENNReal.ofReal] using h
    have hcoe : (fun i ↦ (Real.toNNReal (f i) : ℝ)) = f :=
      funext fun i ↦ Real.coe_toNNReal (f i) (hnn i)
    exact hcoe ▸ NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h')

end FiniteHorizonProperties

/-! ### Stationary Bounds, Operator-Norm Convergence, and Algebraic Lyapunov Uniqueness -/

section StationaryAndLyapunov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Symmetry of `ProbabilityTheory.stationaryOUCovarianceOp` whenever $R$ is symmetric. -/
theorem isSymmetric_stationaryOUCovarianceOp (T : StronglyContinuousSemigroup H) {R : H →L[ℝ] H}
    (hR : (R : H →ₗ[ℝ] H).IsSymmetric) :
    (stationaryOUCovarianceOp T R : H →ₗ[ℝ] H).IsSymmetric := by
  by_cases h : ∃ γ > 0, ∃ M, T.HasGrowthBound (-γ) M
  · obtain ⟨γ, hγ, M, hT⟩ := h; intro x y
    change ⟪stationaryOUCovarianceOp T R x, y⟫_ℝ = ⟪x, stationaryOUCovarianceOp T R y⟫_ℝ
    rw [real_inner_comm (stationaryOUCovarianceOp T R y) x,
      inner_stationaryOUCovarianceOp_left_of_hasGrowthBound T R hT hγ,
      inner_stationaryOUCovarianceOp_left_of_hasGrowthBound T R hT hγ]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [hR.apply_clm, real_inner_comm]
  · rw [stationaryOUCovarianceOp_of_not_exists_hasGrowthBound T R h]
    exact LinearMap.IsSymmetric.zero

/-- Nonnegativity $\langle Q_\infty x, x \rangle_H \ge 0$ whenever $\langle R x, x \rangle_H \ge 0$
for all $x \in H$. -/
theorem inner_stationaryOUCovarianceOp_self_nonneg (T : StronglyContinuousSemigroup H)
    {R : H →L[ℝ] H} (hR : ∀ x : H, 0 ≤ ⟪R x, x⟫_ℝ) (x : H) :
    0 ≤ ⟪stationaryOUCovarianceOp T R x, x⟫_ℝ := by
  by_cases h : ∃ γ > 0, ∃ M, T.HasGrowthBound (-γ) M
  · obtain ⟨γ, hγ, M, hT⟩ := h
    rw [inner_stationaryOUCovarianceOp_left_of_hasGrowthBound T R hT hγ]
    exact setIntegral_nonneg measurableSet_Ioi fun s _ ↦ hR (T.realOperator s x)
  · simp [stationaryOUCovarianceOp_of_not_exists_hasGrowthBound T R h]

/-- If $R \in \mathcal{L}(H)$ is positive, then `ProbabilityTheory.stationaryOUCovarianceOp` is
positive. -/
theorem isPositive_stationaryOUCovarianceOp (T : StronglyContinuousSemigroup H) {R : H →L[ℝ] H}
    (hR : R.IsPositive) :
    (stationaryOUCovarianceOp T R).IsPositive :=
  (ContinuousLinearMap.isPositive_iff _).mpr ⟨isSymmetric_stationaryOUCovarianceOp T hR.isSymmetric,
    inner_stationaryOUCovarianceOp_self_nonneg T hR.inner_nonneg_left⟩

/-- Operator-norm bound $\Vert Q_\infty \Vert \le \frac{M^2 \Vert R \Vert}{2\gamma}$ under the
exponentially stable growth bound $T.\mathrm{HasGrowthBound}\,(-\gamma)\,M$ ($\gamma > 0$). -/
theorem norm_stationaryOUCovarianceOp_le (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H)
    {γ M : ℝ} (hT : T.HasGrowthBound (-γ) M) (hγ : 0 < γ) :
    ‖stationaryOUCovarianceOp T R‖ ≤ M ^ 2 * ‖R‖ / (2 * γ) := by
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity) fun x y hx hy ↦ ?_
  rw [RCLike.re_to_real, inner_stationaryOUCovarianceOp_left_of_hasGrowthBound T R hT hγ]
  have hle := (integrableOn_and_norm_setIntegral_Ioi_le_of_hasGrowthBound T R hT hγ x y 0).2
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, hx, hy] using hle)

/-- Geometric operator-norm convergence rate
$\Vert Q_\infty - Q_t \Vert \le \frac{M^2 \Vert R \Vert}{2\gamma} e^{-2\gamma t}$ for all $t \ge 0$
under $T.\mathrm{HasGrowthBound}\,(-\gamma)\,M$ ($\gamma > 0$). -/
theorem norm_stationaryOUCovarianceOp_sub_ouCovarianceOp_le
    (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) {γ M : ℝ}
    (hT : T.HasGrowthBound (-γ) M) (hγ : 0 < γ) (t : ℝ≥0) :
    ‖stationaryOUCovarianceOp T R - ouCovarianceOp T R t‖ ≤
      M ^ 2 * ‖R‖ / (2 * γ) * Real.exp (-2 * γ * (t : ℝ)) := by
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity) fun x y hx hy ↦ ?_
  have hint0 := integrableOn_inner_realOperator_Ioi_of_hasGrowthBound T R hT hγ x y
  have hint_t := (integrableOn_and_norm_setIntegral_Ioi_le_of_hasGrowthBound T R hT hγ x y t).1
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.val_nonneg
  have hunion := setIntegral_union (μ := volume)
    (f := fun s : ℝ ↦ ⟪R (T.realOperator s x), T.realOperator s y⟫_ℝ)
    (s := Set.Ioc (0 : ℝ) (t : ℝ)) (t := Set.Ioi (t : ℝ))
    Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (hint0.mono_set Set.Ioc_subset_Ioi_self) hint_t
  rw [Set.Ioc_union_Ioi_eq_Ioi ht0] at hunion
  rw [RCLike.re_to_real, sub_apply, inner_sub_left,
    inner_stationaryOUCovarianceOp_left_of_hasGrowthBound T R hT hγ,
    inner_ouCovarianceOp_left, hunion, intervalIntegral.integral_of_le ht0, add_sub_cancel_left]
  have hle := (integrableOn_and_norm_setIntegral_Ioi_le_of_hasGrowthBound T R hT hγ x y t).2
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, hx, hy] using hle)

/-- Operator-norm convergence $\lim_{t \to \infty} Q_t = Q_\infty$ under exponential stability
$T.\mathrm{HasGrowthBound}\,(-\gamma)\,M$ ($\gamma > 0$). -/
theorem tendsto_ouCovarianceOp_atTop (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H)
    {γ M : ℝ} (hT : T.HasGrowthBound (-γ) M) (hγ : 0 < γ) :
    Tendsto (ouCovarianceOp T R) atTop (𝓝 (stationaryOUCovarianceOp T R)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-2 * γ * (t : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| (tendsto_const_mul_atBot_of_neg (by linarith)).mpr
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hzero : Tendsto
      (fun t : ℝ≥0 ↦ M ^ 2 * ‖R‖ / (2 * γ) * Real.exp (-2 * γ * (t : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using hexp.const_mul (M ^ 2 * ‖R‖ / (2 * γ))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hzero
  rw [norm_sub_rev]
  exact norm_stationaryOUCovarianceOp_sub_ouCovarianceOp_le T R hT hγ t

/-- Stationary covariance fixed-point identity $S(t) Q_\infty S(t)^* + Q_t = Q_\infty$ for
$S(t) = T(t)^*$ and every $t \ge 0$ under $T.\mathrm{HasGrowthBound}\,(-\gamma)\,M$
($\gamma > 0$). -/
theorem adjoint_comp_stationaryOUCovarianceOp_comp_add_ouCovarianceOp
    (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H) {γ M : ℝ}
    (hT : T.HasGrowthBound (-γ) M) (hγ : 0 < γ) (t : ℝ≥0) :
    (T t).adjoint ∘L stationaryOUCovarianceOp T R ∘L T t + ouCovarianceOp T R t =
      stationaryOUCovarianceOp T R := by
  have htend := tendsto_ouCovarianceOp_atTop T R hT hγ
  have hcomp : Continuous (fun Q : H →L[ℝ] H ↦ (T t).adjoint ∘L Q ∘L T t) :=
    ((ContinuousLinearMap.compL ℝ H H H (T t).adjoint).comp
      ((ContinuousLinearMap.compL ℝ H H H).flip (T t))).continuous
  have hlhs : Tendsto
      (fun r : ℝ≥0 ↦ (T t).adjoint ∘L ouCovarianceOp T R r ∘L T t + ouCovarianceOp T R t) atTop
      (𝓝 ((T t).adjoint ∘L stationaryOUCovarianceOp T R ∘L T t + ouCovarianceOp T R t)) :=
    ((hcomp.tendsto _).comp htend).add tendsto_const_nhds
  have hshift_top : Tendsto (fun r : ℝ≥0 ↦ t + r) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun r hr ↦ le_add_of_le_right hr⟩
  have hrhs : Tendsto (fun r : ℝ≥0 ↦ ouCovarianceOp T R (t + r)) atTop
      (𝓝 (stationaryOUCovarianceOp T R)) := htend.comp hshift_top
  have heq : (fun r : ℝ≥0 ↦ (T t).adjoint ∘L ouCovarianceOp T R r ∘L T t + ouCovarianceOp T R t) =
      fun r : ℝ≥0 ↦ ouCovarianceOp T R (t + r) := by ext r x; rw [ouCovarianceOp_add, add_comm]
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Existence for the weak algebraic Lyapunov equation on $\mathrm{dom}(D)$ under exponential
stability $T.\mathrm{HasGrowthBound}\,(-\gamma)\,M$ ($\gamma > 0$). -/
theorem stationaryOUCovarianceOp_lyapunov_eq (T : StronglyContinuousSemigroup H) (R : H →L[ℝ] H)
    {γ M : ℝ} (hT : T.HasGrowthBound (-γ) M) (hγ : 0 < γ) (x y : T.generator.domain) :
    ⟪stationaryOUCovarianceOp T R (T.generator x), (y : H)⟫_ℝ +
      ⟪stationaryOUCovarianceOp T R (x : H), T.generator y⟫_ℝ = -⟪R (x : H), (y : H)⟫_ℝ := by
  let Q := stationaryOUCovarianceOp T R
  let xv : H := x
  let yv : H := y
  have hqx : Tendsto (fun h : ℝ ↦ (1 / h) • (T.realOperator h xv - xv))
      (𝓝[>] 0) (𝓝 (T.generator x)) := by
    simpa [xv] using T.generator_tendsto ⟨xv, T.generator_domain ▸ x.property⟩
  have hqy : Tendsto (fun h : ℝ ↦ (1 / h) • (T.realOperator h yv - yv))
      (𝓝[>] 0) (𝓝 (T.generator y)) := by
    simpa [yv] using T.generator_tendsto ⟨yv, T.generator_domain ▸ y.property⟩
  have hty : Tendsto (fun h : ℝ ↦ T.realOperator h yv) (𝓝[>] 0) (𝓝 yv) := by
    simpa [T.realOperator_zero_apply] using
      ((T.continuous_realOperator_apply yv).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
  have hlhs_lim : Tendsto
      (fun h : ℝ ↦ ⟪Q ((1 / h) • (T.realOperator h xv - xv)), T.realOperator h yv⟫_ℝ +
        ⟪Q xv, (1 / h) • (T.realOperator h yv - yv)⟫_ℝ)
      (𝓝[>] 0) (𝓝 (⟪Q (T.generator x), yv⟫_ℝ + ⟪Q xv, T.generator y⟫_ℝ)) :=
    ((Q.continuous.tendsto _).comp hqx |>.inner hty).add (tendsto_const_nhds.inner hqy)
  let f : ℝ → ℝ := fun s ↦ ⟪R (T.realOperator s xv), T.realOperator s yv⟫_ℝ
  have hf_cont : Continuous f := continuous_inner_realOperator T R xv yv
  have hftc := intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 0)
    (hf_cont.stronglyMeasurableAtFilter volume _) hf_cont.continuousAt
  have hrhs_lim : Tendsto (fun h : ℝ ↦ -((1 / h) * ∫ s in (0 : ℝ)..h, f s))
      (𝓝[>] 0) (𝓝 (-⟪R xv, yv⟫_ℝ)) := by
    have hsl : Tendsto (fun h : ℝ ↦ (1 / h) * ∫ s in (0 : ℝ)..h, f s) (𝓝[>] 0) (𝓝 (f 0)) := by
      simpa [slope_def_field, one_div, div_eq_inv_mul] using hftc.tendsto_slope_zero_right
    simpa [f] using hsl.neg
  have heq_ev : (fun h : ℝ ↦
        ⟪Q ((1 / h) • (T.realOperator h xv - xv)), T.realOperator h yv⟫_ℝ +
          ⟪Q xv, (1 / h) • (T.realOperator h yv - yv)⟫_ℝ) =ᶠ[𝓝[>] (0 : ℝ)]
      fun h : ℝ ↦ -((1 / h) * ∫ s in (0 : ℝ)..h, f s) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hstat := congrArg (fun L : H →L[ℝ] H ↦ ⟪L xv, yv⟫_ℝ)
      (adjoint_comp_stationaryOUCovarianceOp_comp_add_ouCovarianceOp T R hT hγ h.toNNReal)
    simp only [add_apply, inner_add_left, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, inner_ouCovarianceOp_left,
      Real.coe_toNNReal h hh.le, ← T.realOperator_def] at hstat
    have hsub_eq : ⟪Q (T.realOperator h xv), T.realOperator h yv⟫_ℝ - ⟪Q xv, yv⟫_ℝ =
        -(∫ s in (0 : ℝ)..h, f s) := by dsimp [Q, f] at hstat ⊢; linarith
    rw [map_smul, map_sub, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right]
    linear_combination (1 / h) * hsub_eq
  exact tendsto_nhds_unique (hlhs_lim.congr' heq_ev) hrhs_lim

/-- Uniqueness of bounded solutions to the weak algebraic Lyapunov equation on $\mathrm{dom}(D)$
under exponential stability $T.\mathrm{HasGrowthBound}\,(-\gamma)\,M$ ($\gamma > 0$). -/
theorem eq_stationaryOUCovarianceOp_of_lyapunov_eq (T : StronglyContinuousSemigroup H)
    (R P : H →L[ℝ] H) {γ M : ℝ} (hT : T.HasGrowthBound (-γ) M) (hγ : 0 < γ)
    (hP : ∀ x y : T.generator.domain,
      ⟪P (T.generator x), (y : H)⟫_ℝ + ⟪P (x : H), T.generator y⟫_ℝ = -⟪R (x : H), (y : H)⟫_ℝ) :
    P = stationaryOUCovarianceOp T R := by
  have hon_dom : ∀ x y : T.generator.domain,
      ⟪P (x : H), (y : H)⟫_ℝ = ⟪stationaryOUCovarianceOp T R (x : H), (y : H)⟫_ℝ := by
    intro x y
    let xv : H := x
    let yv : H := y
    have hxv : xv ∈ T.domain := T.generator_domain ▸ x.property
    have hyv : yv ∈ T.domain := T.generator_domain ▸ y.property
    have hftc_step : ∀ t : ℝ≥0,
        ⟪P (T.realOperator (t : ℝ) xv), T.realOperator (t : ℝ) yv⟫_ℝ - ⟪P xv, yv⟫_ℝ =
          -⟪ouCovarianceOp T R t xv, yv⟫_ℝ := fun t ↦ by
      let ψ : ℝ → ℝ := fun s ↦ ⟪P (T.realOperator s xv), T.realOperator s yv⟫_ℝ
      have hψ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (t : ℝ),
          HasDerivWithinAt ψ (-⟪R (T.realOperator s xv), T.realOperator s yv⟫_ℝ)
            (Set.Ioi s) s := fun s hs ↦ by
        have hx_mem : T.realOperator s xv ∈ T.domain := T.realOperator_mem_domain hxv
        have hy_mem : T.realOperator s yv ∈ T.domain := T.realOperator_mem_domain hyv
        have hx_g : T.realOperator s xv ∈ T.generator.domain := T.generator_domain.symm ▸ hx_mem
        have hy_g : T.realOperator s yv ∈ T.generator.domain := T.generator_domain.symm ▸ hy_mem
        have hdx := P.hasFDerivAt.comp_hasDerivWithinAt s
          (T.realOperator_hasDerivWithinAt hs.1.le hx_mem)
        have hd := (hdx.inner ℝ (T.realOperator_hasDerivWithinAt hs.1.le hy_mem)).mono
          Set.Ioi_subset_Ici_self
        rw [add_comm] at hd
        simpa [ψ, hP ⟨T.realOperator s xv, hx_g⟩ ⟨T.realOperator s yv, hy_g⟩] using hd
      have hint : IntervalIntegrable
          (fun s ↦ -⟪R (T.realOperator s xv), T.realOperator s yv⟫_ℝ) volume 0 (t : ℝ) :=
        ((continuous_inner_realOperator T R xv yv).neg).intervalIntegrable 0 (t : ℝ)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.val_nonneg
        (continuous_inner_realOperator T P xv yv).continuousOn hψ_deriv hint
      rw [intervalIntegral.integral_neg] at hftc; rw [inner_ouCovarianceOp_left]
      simpa [ψ] using hftc.symm
    have hψ_zero : Tendsto
        (fun t : ℝ≥0 ↦ ⟪P (T.realOperator (t : ℝ) xv), T.realOperator (t : ℝ) yv⟫_ℝ)
        atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hM0 : 0 ≤ M := zero_le_one.trans hT.one_le
      have hexp0 : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-2 * γ * (t : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp <| (tendsto_const_mul_atBot_of_neg (by linarith)).mpr
          (NNReal.tendsto_coe_atTop.mpr tendsto_id)
      have hexp : Tendsto
          (fun t : ℝ≥0 ↦ (‖P‖ * M ^ 2 * ‖xv‖ * ‖yv‖) * Real.exp (-2 * γ * (t : ℝ)))
          atTop (𝓝 0) := by
        simpa [mul_zero] using hexp0.const_mul (‖P‖ * M ^ 2 * ‖xv‖ * ‖yv‖)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hexp
      rw [sub_zero]
      have hB0 : 0 ≤ M * Real.exp (-γ * (t : ℝ)) := mul_nonneg hM0 (Real.exp_nonneg _)
      refine (norm_inner_realOperator_le_of_norm_le P hB0 (hT.bound
        (t : ℝ) t.val_nonneg) xv yv).trans_eq ?_
      have he : Real.exp (-γ * (t : ℝ)) ^ 2 = Real.exp (-2 * γ * (t : ℝ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      linear_combination (‖P‖ * M ^ 2 * ‖xv‖ * ‖yv‖) * he
    have hQt_lim : Tendsto (fun t : ℝ≥0 ↦ -⟪ouCovarianceOp T R t xv, yv⟫_ℝ)
        atTop (𝓝 (-⟪stationaryOUCovarianceOp T R xv, yv⟫_ℝ)) :=
      ((((ContinuousLinearMap.apply ℝ H xv).continuous.inner continuous_const).neg).tendsto _).comp
        (tendsto_ouCovarianceOp_atTop T R hT hγ)
    have hlhs_lim := hψ_zero.sub (tendsto_const_nhds (x := ⟪P xv, yv⟫_ℝ))
    rw [funext hftc_step] at hlhs_lim
    have hlim_eq := tendsto_nhds_unique hlhs_lim hQt_lim
    dsimp [xv, yv] at hlim_eq; linarith
  refine T.continuousLinearMap_ext_of_eqOn_domain fun x hx ↦ ?_
  have hfun_eq : (toDual ℝ H (P x) : H →L[ℝ] ℝ) =
      (toDual ℝ H (stationaryOUCovarianceOp T R x) : H →L[ℝ] ℝ) :=
    ContinuousLinearMap.ext_on (s := (T.domain : Set H))
      (by rw [Submodule.span_eq]; exact T.dense_domain) fun y hy ↦
        hon_dom ⟨x, T.generator_domain.symm ▸ hx⟩ ⟨y, T.generator_domain.symm ▸ hy⟩
  exact (toDual ℝ H).injective (ContinuousLinearMap.ext fun y ↦
    congrArg (fun f : H →L[ℝ] ℝ ↦ f y) hfun_eq)

/-- Characterization of the weak algebraic Lyapunov equation on $\mathrm{dom}(D)$ under
exponential stability $T.\mathrm{HasGrowthBound}\,(-\gamma)\,M$ ($\gamma > 0$). -/
theorem lyapunov_eq_iff_eq_stationaryOUCovarianceOp (T : StronglyContinuousSemigroup H)
    (R P : H →L[ℝ] H) {γ M : ℝ} (hT : T.HasGrowthBound (-γ) M) (hγ : 0 < γ) :
    (∀ x y : T.generator.domain,
      ⟪P (T.generator x), (y : H)⟫_ℝ + ⟪P (x : H), T.generator y⟫_ℝ = -⟪R (x : H), (y : H)⟫_ℝ) ↔
      P = stationaryOUCovarianceOp T R :=
  ⟨eq_stationaryOUCovarianceOp_of_lyapunov_eq T R P hT hγ,
    fun h x y ↦ h ▸ stationaryOUCovarianceOp_lyapunov_eq T R hT hγ x y⟩

end StationaryAndLyapunov

/-! ### Invariant Gaussian Measures under the Ornstein–Uhlenbeck Transition Step -/

section GaussianInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- For Gaussian Borel probability measures $\nu$ and $\mu_t$ on a second-countable real Hilbert
space $H$, the Ornstein–Uhlenbeck Markov transition pushforward-convolution
$(S(t)_\# \nu) * \mu_t$ ($S(t) = T(t)^*$) is again a Gaussian Borel probability measure. -/
theorem isGaussian_conv_map_adjoint_ou (T : StronglyContinuousSemigroup H) (t : ℝ≥0)
    (ν μ_t : Measure H) [IsGaussian ν] [IsGaussian μ_t] :
    IsGaussian ((ν.map (T t).adjoint) ∗ μ_t) :=
  inferInstance

/-- Invariance of centered Gaussian probability measures under the Ornstein–Uhlenbeck transition
step: under $T.\mathrm{HasGrowthBound}\,(-\gamma)\,M$ ($\gamma > 0$), if $\nu$ and $\mu_t$ are
centered Gaussian Borel probability measures on $H$ with covariance bilinear forms represented by
$Q_\infty$ and $Q_t$, then $(S(t)_\# \nu) * \mu_t = \nu$ (where $S(t) = T(t)^*$). -/
theorem map_adjoint_conv_eq_self_of_stationaryOUCovarianceOp (T : StronglyContinuousSemigroup H)
    (R : H →L[ℝ] H) {γ M : ℝ} (hT : T.HasGrowthBound (-γ) M) (hγ : 0 < γ) (t : ℝ≥0)
    (ν μ_t : Measure H) [IsGaussian ν] [IsGaussian μ_t]
    (hν_mean : ν[id] = 0) (hμ_mean : μ_t[id] = 0)
    (hν_cov : ∀ x y : H, covarianceBilin ν x y = ⟪stationaryOUCovarianceOp T R x, y⟫_ℝ)
    (hμ_cov : ∀ x y : H, covarianceBilin μ_t x y = ⟪ouCovarianceOp T R t x, y⟫_ℝ) :
    (ν.map (T t).adjoint) ∗ μ_t = ν := by
  let S := (T t).adjoint
  apply Measure.ext_of_charFun; ext x
  rw [charFun_conv, IsGaussian.charFun_eq', IsGaussian.charFun_eq', IsGaussian.charFun_eq']
  have h0 : ∫ z, z ∂ν = 0 := hν_mean
  have hmap_mean : (ν.map S)[id] = 0 := by
    simpa only [id_eq, h0, map_zero] using S.integral_id_map (IsGaussian.integrable_id (μ := ν))
  rw [hmap_mean, hν_mean, hμ_mean, covarianceBilin_map IsGaussian.memLp_two_id S]
  simp only [inner_zero_right, ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add]
  congr 1
  rw [hν_cov, hμ_cov, hν_cov]
  have hadj : ⟪stationaryOUCovarianceOp T R (S.adjoint x), S.adjoint x⟫_ℝ =
      ⟪(S ∘L stationaryOUCovarianceOp T R ∘L S.adjoint) x, x⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [hadj]
  have hstat : S ∘L stationaryOUCovarianceOp T R ∘L S.adjoint + ouCovarianceOp T R t =
      stationaryOUCovarianceOp T R := by
    dsimp [S]; rw [ContinuousLinearMap.adjoint_adjoint]
    exact adjoint_comp_stationaryOUCovarianceOp_comp_add_ouCovarianceOp T R hT hγ t
  have hx : ⟪(S ∘L stationaryOUCovarianceOp T R ∘L S.adjoint) x, x⟫_ℝ +
      ⟪ouCovarianceOp T R t x, x⟫_ℝ = ⟪stationaryOUCovarianceOp T R x, x⟫_ℝ := by
    simpa only [add_apply, inner_add_left] using
      congrArg (fun L : H →L[ℝ] H ↦ ⟪L x, x⟫_ℝ) hstat
  push_cast [← hx]; ring

/-- Shifted-mean non-invariance: for centered Gaussian $\nu, \mu_t$ on $H$ and $S(t) m \ne m$
($S(t) = T(t)^*$), the shifted law $(\tau_m)_\# \nu$ is not preserved by the transition step. -/
theorem map_adjoint_map_add_conv_ne_of_ne (T : StronglyContinuousSemigroup H) (t : ℝ≥0)
    (ν μ_t : Measure H) [IsGaussian ν] [IsGaussian μ_t] (hν_mean : ν[id] = 0)
    (hμ_mean : μ_t[id] = 0) {m : H} (hm : (T t).adjoint m ≠ m) :
    ((ν.map (fun z ↦ m + z)).map (T t).adjoint) ∗ μ_t ≠ ν.map (fun z ↦ m + z) := by
  let S := (T t).adjoint
  intro heq; apply hm; refine ext_inner_left ℝ fun x ↦ ?_
  let L : StrongDual ℝ H := toDual ℝ H x
  have hL : ∀ z : H, L z = ⟪x, z⟫_ℝ := fun _ ↦ rfl
  have hν0 : ∫ z, z ∂ν = 0 := hν_mean
  have hμ0 : ∫ z, z ∂μ_t = 0 := hμ_mean
  have hμL : μ_t[L] = 0 := by rw [IsGaussian.integral_dual, hμ0, map_zero]
  let ν_m := ν.map (fun z ↦ m + z)
  have hshift_dual : ∀ Φ : StrongDual ℝ H, ν_m[Φ] = Φ m := fun Φ ↦ by
    dsimp [ν_m]
    rw [integral_map (by fun_prop) (IsGaussian.integrable_dual ν_m Φ).aestronglyMeasurable]
    simp_rw [map_add]
    have hΦ0 : ν[Φ] = 0 := by rw [IsGaussian.integral_dual, hν0, map_zero]
    rw [integral_add (integrable_const _) (IsGaussian.integrable_dual ν Φ),
      integral_const, probReal_univ, one_smul, hΦ0, add_zero]
  have hmap_L : (ν_m.map S)[L] = L (S m) := by
    rw [integral_map (by fun_prop) (IsGaussian.integrable_dual (ν_m.map S) L).aestronglyMeasurable]
    exact hshift_dual (L.comp S)
  have hconv_L : ((ν_m.map S) ∗ μ_t)[L] = L (S m) := by
    rw [integral_conv (IsGaussian.integrable_dual ((ν_m.map S) ∗ μ_t) L)]
    simp_rw [map_add, integral_add (integrable_const _) (IsGaussian.integrable_dual μ_t L),
      integral_const, probReal_univ, one_smul, hμL, add_zero]
    exact hmap_L
  have heq_L : ((ν_m.map S) ∗ μ_t)[L] = ν_m[L] := congrArg (fun ρ : Measure H ↦ ρ[L]) heq
  rw [hconv_L, hshift_dual L, hL, hL] at heq_L
  exact heq_L

/-- Non-vacuity witness on $\mathbb{R}$: at $\gamma = \sigma = t = 1$, $\nu = \mathcal{N}(0, 1/2)$
and $\mu_1 = \mathcal{N}\bigl(0, \frac{1}{2}(1 - e^{-2})\bigr)$ satisfy all invariance and
shifted non-invariance hypotheses. -/
theorem exists_stationary_gaussian_real_witness :
    let T := (StronglyContinuousSemigroup.id ℝ).expShift 1
    let R := (1 : ℝ) ^ 2 • ContinuousLinearMap.id ℝ ℝ
    ∃ ν μ₁ : Measure ℝ, IsGaussian ν ∧ IsGaussian μ₁ ∧ ν[id] = 0 ∧ μ₁[id] = 0 ∧
      (∀ x y : ℝ, covarianceBilin ν x y = ⟪stationaryOUCovarianceOp T R x, y⟫_ℝ) ∧
      (∀ x y : ℝ, covarianceBilin μ₁ x y = ⟪ouCovarianceOp T R 1 x, y⟫_ℝ) ∧
      (ν.map (T 1).adjoint) ∗ μ₁ = ν ∧
      ((ν.map (fun z : ℝ ↦ 1 + z)).map (T 1).adjoint) ∗ μ₁ ≠ ν.map (fun z : ℝ ↦ 1 + z) := by
  intro T R
  let ν : Measure ℝ := gaussianReal 0 (Real.toNNReal (1 / 2))
  let μ₁ : Measure ℝ := gaussianReal 0 (Real.toNNReal (1 / 2 * (1 - Real.exp (-2))))
  have hT : T.HasGrowthBound (-1) 1 := by
    simpa [T] using (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℝ)).expShift (lambda := 1)
  have hv_one_nonneg : 0 ≤ (1 / 2 : ℝ) * (1 - Real.exp (-2)) :=
    mul_nonneg (by norm_num) (by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-2 : ℝ) ≤ 0)])
  have hν_mean : ν[id] = 0 := by simp [ν]
  have hμ_mean : μ₁[id] = 0 := by simp [μ₁]
  have hν_cov : ∀ x y : ℝ, covarianceBilin ν x y = ⟪stationaryOUCovarianceOp T R x, y⟫_ℝ := by
    intro x y; dsimp only [ν, T, R]
    rw [covarianceBilin_real, variance_id_gaussianReal, Real.coe_toNNReal (1 / 2) (by norm_num),
      stationaryOUCovarianceOp_expShift_id_real one_pos 1]
    simp only [smul_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul]; ring
  have hμ_cov : ∀ x y : ℝ, covarianceBilin μ₁ x y = ⟪ouCovarianceOp T R 1 x, y⟫_ℝ := by
    intro x y; dsimp only [μ₁, T, R]
    rw [covarianceBilin_real, variance_id_gaussianReal, Real.coe_toNNReal _ hv_one_nonneg,
      ouCovarianceOp_expShift_id_real one_pos 1 1]
    simp only [smul_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul, NNReal.coe_one, mul_one]; ring
  have hadj_ne : (T 1).adjoint (1 : ℝ) ≠ 1 := fun heq ↦ by
    have hinner := congrArg (fun z : ℝ ↦ ⟪z, (1 : ℝ)⟫_ℝ) heq
    rw [ContinuousLinearMap.adjoint_inner_left] at hinner; dsimp [T] at hinner
    rw [(StronglyContinuousSemigroup.id ℝ).expShift_apply_apply,
      StronglyContinuousSemigroup.id_apply_apply] at hinner
    simp only [NNReal.coe_one, mul_one, smul_eq_mul, conj_trivial] at hinner
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  exact ⟨ν, μ₁, inferInstance, inferInstance, hν_mean, hμ_mean, hν_cov, hμ_cov,
    map_adjoint_conv_eq_self_of_stationaryOUCovarianceOp T R hT one_pos 1 ν μ₁
      hν_mean hμ_mean hν_cov hμ_cov,
    map_adjoint_map_add_conv_ne_of_ne T 1 ν μ₁ hν_mean hμ_mean hadj_ne⟩

end GaussianInvariance

end ProbabilityTheory
