module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Gaussian Spin Glasses, Guerra's Replica-Symmetric Interpolation, and Parisi Cascades

This module formalizes Guerra's replica-symmetric covariance interpolation for finite-state
quenched free energies, Gaussian integration by parts for the log-sum-exp functional, the
Sherrington–Kirkpatrick replica-symmetric trial pressure and completion-of-the-square remainder
identity, and the Parisi fractional log-moment cascade operator:

1. **Differentiable paths and coordinate partial derivatives of `Finset.logSumExp` and
   `Finset.softmax`**: chain rules along differentiable parameter families, exact coordinate
   partial derivatives along `Function.update`, and uniform Jacobian bounds by `1`.
2. **Guerra's interpolated Gaussian field and Gaussian log-sum-exp integration by parts**:
   `ProbabilityTheory.guerraInterpolatedField`, linear covariance interpolation for independent
   square-integrable fields on $[0, 1]$, differentiation under the standard Gaussian integral for
   $t \mapsto \int \mathrm{LSE}_S(u + \sqrt{t}\, a z)\,\mathrm{d}\gamma(z)$ on $(0, \infty)$ via
   Stein's identity (`TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal`), and
   nonnegativity of the resulting quenched-variance derivative.
3. **Sherrington–Kirkpatrick replica-symmetric trial pressure and Guerra's remainder identity**:
   `ProbabilityTheory.skReplicaSymmetricPressure`, evaluations at infinite temperature
   ($\beta = 0, h = 0$) and zero overlap ($q = 0$), `ProbabilityTheory.guerraRemainder`, the exact
   completion-of-the-square identity for Sherrington–Kirkpatrick versus Cavity/Guerra reference
   covariances, and two-replica probability measure upper bounds.
4. **Parisi fractional log-moment operator and replica fluctuation witnesses**:
   `ProbabilityTheory.parisiLogMoment`, constant evaluation, shift equivariance, almost-everywhere
   monotonicity, Jensen lower bound, exponent monotonicity in $0 < m_1 \le m_2$, functional
   convexity on $[0, 1]$, and `ProbabilityTheory.HasZeroParisiFluctuation` with `[Nontrivial]`
   positive and negative witnesses on `Bool` under `ProbabilityTheory.uniformOn`.

## Main declarations

- `ProbabilityTheory.hasDerivAt_logSumExp_comp`, `ProbabilityTheory.hasDerivAt_softmax_comp`,
  `ProbabilityTheory.hasDerivAt_logSumExp_update`, `ProbabilityTheory.hasDerivAt_softmax_update`,
  `ProbabilityTheory.softmax_mem_Icc`, `ProbabilityTheory.abs_softmax_mul_kronecker_sub_le_one`:
  chain rules, coordinate partial derivatives, and uniform Jacobian bounds for `Finset.logSumExp`
  and `Finset.softmax`.
- `ProbabilityTheory.guerraInterpolatedField`, `ProbabilityTheory.guerraInterpolatedField_def`,
  `ProbabilityTheory.guerraInterpolatedField_apply`,
  `ProbabilityTheory.guerraInterpolatedField_zero`,
  `ProbabilityTheory.guerraInterpolatedField_one`,
  `ProbabilityTheory.covariance_guerraInterpolatedField`: Guerra's $\sqrt{t} U + \sqrt{1 - t} V$
  interpolated field and its convex covariance combination.
- `ProbabilityTheory.hasDerivAt_integral_logSumExp_gaussianReal`,
  `ProbabilityTheory.softmax_variance_nonneg`,
  `ProbabilityTheory.deriv_integral_logSumExp_gaussianReal_nonneg`: Gaussian integration-by-parts
  derivative formula and nonnegativity for expected log-sum-exp along $\sqrt{t}$.
- `ProbabilityTheory.skReplicaSymmetricPressure`,
  `ProbabilityTheory.skReplicaSymmetricPressure_def`,
  `ProbabilityTheory.integrable_log_cosh_gaussianReal`,
  `ProbabilityTheory.skReplicaSymmetricPressure_zero_temp`,
  `ProbabilityTheory.skReplicaSymmetricPressure_zero_overlap`: Sherrington–Kirkpatrick
  replica-symmetric trial pressure and infinite-temperature / annealed specializations.
- `ProbabilityTheory.guerraRemainder`, `ProbabilityTheory.guerraRemainder_def`,
  `ProbabilityTheory.guerraRemainder_apply`, `ProbabilityTheory.guerraRemainder_sk_eq`,
  `ProbabilityTheory.guerraRemainder_sk_le`,
  `ProbabilityTheory.div_integral_guerraRemainder_sk_eq`,
  `ProbabilityTheory.div_integral_guerraRemainder_sk_le`: Guerra covariance remainder, exact
  completion-of-the-square identity, and two-replica expectation upper bound.
- `ProbabilityTheory.parisiLogMoment`, `ProbabilityTheory.parisiLogMoment_def`,
  `ProbabilityTheory.parisiLogMoment_const`, `ProbabilityTheory.parisiLogMoment_add_const`,
  `ProbabilityTheory.parisiLogMoment_add_const_of_bdd`, `ProbabilityTheory.parisiLogMoment_mono_ae`,
  `ProbabilityTheory.parisiLogMoment_mono_ae_of_bdd`,
  `ProbabilityTheory.integral_le_parisiLogMoment`,
  `ProbabilityTheory.integral_le_parisiLogMoment_of_bdd`,
  `ProbabilityTheory.parisiLogMoment_mono_exponent`,
  `ProbabilityTheory.parisiLogMoment_mono_exponent_of_bdd`,
  `ProbabilityTheory.parisiLogMoment_combo_le`,
  `ProbabilityTheory.parisiLogMoment_combo_le_of_bdd`: Parisi fractional log-moment operator and
  its shift, monotonicity, Jensen, exponent-monotonicity, and convexity properties.
- `ProbabilityTheory.HasZeroParisiFluctuation`, `ProbabilityTheory.hasZeroParisiFluctuation_def`,
  `ProbabilityTheory.hasZeroParisiFluctuation_iff`,
  `ProbabilityTheory.hasZeroParisiFluctuation_const`,
  `ProbabilityTheory.integral_lt_parisiLogMoment_bool`,
  `ProbabilityTheory.not_hasZeroParisiFluctuation_bool`,
  `ProbabilityTheory.exists_hasZeroParisiFluctuation`,
  `ProbabilityTheory.exists_not_hasZeroParisiFluctuation`: zero-fluctuation predicate and
  nontrivial positive and negative replica-fluctuation witnesses.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### Softmax partial derivatives and uniform Jacobian bounds -/

section SoftmaxCalculus

variable {ι : Type*} {S : Finset ι}

/-- Chain rule for `Finset.logSumExp` along a differentiable family `f : ι → ℝ → ℝ`: on a nonempty
finite set `S`, the derivative of `x ↦ S.logSumExp (fun σ ↦ f σ x)` at `z` is the
`Finset.softmax`-weighted sum of `f' σ`. -/
theorem hasDerivAt_logSumExp_comp {f : ι → ℝ → ℝ} {f' : ι → ℝ} {z : ℝ} (hS : S.Nonempty)
    (hf : ∀ σ ∈ S, HasDerivAt (f σ) (f' σ) z) :
    HasDerivAt (fun x ↦ S.logSumExp (fun σ ↦ f σ x))
      (∑ σ ∈ S, S.softmax (fun ρ ↦ f ρ z) σ * f' σ) z := by
  have hsum : HasDerivAt (fun x ↦ ∑ σ ∈ S, exp (f σ x)) (∑ σ ∈ S, exp (f σ z) * f' σ) z :=
    HasDerivAt.fun_sum fun σ hσ ↦ (hf σ hσ).exp
  have hlog := hsum.log (S.sum_exp_pos hS (fun σ ↦ f σ z)).ne'
  have heq : (∑ σ ∈ S, exp (f σ z) * f' σ) / ∑ σ ∈ S, exp (f σ z) =
      ∑ σ ∈ S, S.softmax (fun ρ ↦ f ρ z) σ * f' σ := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Finset.softmax_apply, mul_div_right_comm]
  simpa only [Finset.logSumExp_def, heq] using hlog

/-- Chain rule for `Finset.softmax` along a differentiable family `f : ι → ℝ → ℝ`: at any member
`σ ∈ S`, the derivative of `x ↦ S.softmax (fun ρ ↦ f ρ x) σ` at `z` equals
`G(σ) * (f'(σ) - ∑ τ ∈ S, G(τ) * f'(τ))` where `G = S.softmax (fun ρ ↦ f ρ z)`. -/
theorem hasDerivAt_softmax_comp {f : ι → ℝ → ℝ} {f' : ι → ℝ} {z : ℝ} {σ : ι} (hσ : σ ∈ S)
    (hf : ∀ ρ ∈ S, HasDerivAt (f ρ) (f' ρ) z) :
    HasDerivAt (fun x ↦ S.softmax (fun ρ ↦ f ρ x) σ)
      (S.softmax (fun ρ ↦ f ρ z) σ *
        (f' σ - ∑ τ ∈ S, S.softmax (fun ρ ↦ f ρ z) τ * f' τ)) z := by
  have hZ : ∑ ρ ∈ S, exp (f ρ z) ≠ 0 := (S.sum_exp_pos ⟨σ, hσ⟩ (fun ρ ↦ f ρ z)).ne'
  have hdiv : HasDerivAt (fun x ↦ exp (f σ x) / ∑ ρ ∈ S, exp (f ρ x))
      ((exp (f σ z) * f' σ * ∑ ρ ∈ S, exp (f ρ z) -
          exp (f σ z) * ∑ ρ ∈ S, exp (f ρ z) * f' ρ) / (∑ ρ ∈ S, exp (f ρ z)) ^ 2) z :=
    HasDerivAt.fun_div (hf σ hσ).exp (HasDerivAt.fun_sum fun ρ hρ ↦ (hf ρ hρ).exp) hZ
  have heq :
      (exp (f σ z) * f' σ * ∑ ρ ∈ S, exp (f ρ z) -
          exp (f σ z) * ∑ ρ ∈ S, exp (f ρ z) * f' ρ) / (∑ ρ ∈ S, exp (f ρ z)) ^ 2 =
      S.softmax (fun ρ ↦ f ρ z) σ *
        (f' σ - ∑ τ ∈ S, S.softmax (fun ρ ↦ f ρ z) τ * f' τ) := by
    have hsum_sm : ∑ τ ∈ S, S.softmax (fun ρ ↦ f ρ z) τ * f' τ =
        (∑ τ ∈ S, exp (f τ z) * f' τ) / ∑ ρ ∈ S, exp (f ρ z) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun τ _ ↦ by rw [Finset.softmax_apply, mul_div_right_comm]
    rw [Finset.softmax_apply, hsum_sm]
    field_simp [hZ]
  simpa only [Finset.softmax_apply, heq] using hdiv

private lemma hasDerivAt_update_apply [DecidableEq ι] (u : ι → ℝ) (τ σ : ι) (x : ℝ) :
    HasDerivAt (fun y ↦ Function.update u τ y σ) (if σ = τ then 1 else 0) x := by
  by_cases hστ : σ = τ
  · subst hστ
    simp only [Function.update_self, ↓reduceIte]
    exact hasDerivAt_id' x
  · simp only [Function.update_of_ne hστ, ite_eq_right_iff.mpr fun h ↦ (hστ h).elim]
    exact hasDerivAt_const x (u σ)

/-- Coordinate partial derivative of `Finset.logSumExp` with respect to `u τ` for `τ ∈ S`:
$\partial_{u_\tau} \mathrm{LSE}_S(u) = G_{S, u}(\tau)$. -/
theorem hasDerivAt_logSumExp_update [DecidableEq ι] (u : ι → ℝ) {τ : ι} (hτ : τ ∈ S) :
    HasDerivAt (fun x ↦ S.logSumExp (Function.update u τ x)) (S.softmax u τ) (u τ) := by
  have hcomp := hasDerivAt_logSumExp_comp ⟨τ, hτ⟩ fun σ _ ↦ hasDerivAt_update_apply u τ σ (u τ)
  have hval : (fun ρ ↦ Function.update u τ (u τ) ρ) = u := by rw [Function.update_eq_self]
  simpa only [hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hτ, ↓reduceIte] using hcomp

/-- Coordinate partial derivative of the Boltzmann–Gibbs weight `S.softmax u σ` with respect to
`u τ` for `σ, τ ∈ S`:
$\partial_{u_\tau} G_{S, u}(\sigma) = G_{S, u}(\sigma)(\delta_{\sigma, \tau} - G_{S, u}(\tau))$. -/
theorem hasDerivAt_softmax_update [DecidableEq ι] (u : ι → ℝ) {σ τ : ι}
    (hσ : σ ∈ S) (hτ : τ ∈ S) :
    HasDerivAt (fun x ↦ S.softmax (Function.update u τ x) σ)
      (S.softmax u σ * ((if σ = τ then 1 else 0) - S.softmax u τ)) (u τ) := by
  have hcomp := hasDerivAt_softmax_comp hσ fun ρ _ ↦ hasDerivAt_update_apply u τ ρ (u τ)
  have hval : (fun ρ ↦ Function.update u τ (u τ) ρ) = u := by rw [Function.update_eq_self]
  simpa only [hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hτ, ↓reduceIte] using hcomp

/-- For every `τ ∈ S`, the log-sum-exp partial derivative `S.softmax u τ` lies in `[0, 1]`. -/
theorem softmax_mem_Icc (u : ι → ℝ) {τ : ι} (hτ : τ ∈ S) :
    S.softmax u τ ∈ Set.Icc 0 1 :=
  ⟨S.softmax_nonneg u τ, S.softmax_le_one u hτ⟩

/-- Uniform bound on the softmax Jacobian entries: for all `σ, τ ∈ S`,
$|G_{S, u}(\sigma)(\delta_{\sigma, \tau} - G_{S, u}(\tau))| \le 1$. -/
theorem abs_softmax_mul_kronecker_sub_le_one [DecidableEq ι] (u : ι → ℝ) {σ τ : ι}
    (hσ : σ ∈ S) (hτ : τ ∈ S) :
    |S.softmax u σ * ((if σ = τ then (1 : ℝ) else 0) - S.softmax u τ)| ≤ 1 := by
  have hσ0 : 0 ≤ S.softmax u σ := S.softmax_nonneg u σ
  have hσ1 : S.softmax u σ ≤ 1 := S.softmax_le_one u hσ
  have hτ0 : 0 ≤ S.softmax u τ := S.softmax_nonneg u τ
  have hτ1 : S.softmax u τ ≤ 1 := S.softmax_le_one u hτ
  rw [abs_mul, abs_of_nonneg hσ0]
  refine (mul_le_of_le_one_left (abs_nonneg _) hσ1).trans ?_
  by_cases hστ : σ = τ
  · simp only [hστ, ↓reduceIte, abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hite : (if σ = τ then (1 : ℝ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ (hστ h).elim
    rw [hite, zero_sub, abs_neg, abs_of_nonneg hτ0]
    exact hτ1

end SoftmaxCalculus

/-! ### Guerra's interpolated Gaussian field and covariance identity -/

section GuerraField

/-- Guerra's interpolated random field $H_t(\omega, \sigma) = \sqrt{t}\, U(\omega, \sigma) +
\sqrt{1 - t}\, V(\omega, \sigma)$ coupling two random Hamiltonians `U` and `V` on a configuration
type `S`. -/
noncomputable def guerraInterpolatedField {Ω S : Type*} (t : ℝ) (U V : Ω → S → ℝ)
    (ω : Ω) (σ : S) : ℝ :=
  √t * U ω σ + √(1 - t) * V ω σ

/-- Function-level unfolding of `guerraInterpolatedField`. -/
lemma guerraInterpolatedField_def {Ω S : Type*} (t : ℝ) (U V : Ω → S → ℝ) :
    guerraInterpolatedField t U V = fun ω σ ↦ √t * U ω σ + √(1 - t) * V ω σ :=
  rfl

/-- Pointwise evaluation formula for `guerraInterpolatedField`. -/
@[grind =]
lemma guerraInterpolatedField_apply {Ω S : Type*} (t : ℝ) (U V : Ω → S → ℝ) (ω : Ω) (σ : S) :
    guerraInterpolatedField t U V ω σ = √t * U ω σ + √(1 - t) * V ω σ :=
  rfl

/-- At $t = 0$, Guerra's interpolated field reduces to the reference field `V`. -/
@[simp, grind =]
theorem guerraInterpolatedField_zero {Ω S : Type*} (U V : Ω → S → ℝ) (ω : Ω) (σ : S) :
    guerraInterpolatedField 0 U V ω σ = V ω σ := by
  simp [guerraInterpolatedField_apply]

/-- At $t = 1$, Guerra's interpolated field recovers the target field `U`. -/
@[simp, grind =]
theorem guerraInterpolatedField_one {Ω S : Type*} (U V : Ω → S → ℝ) (ω : Ω) (σ : S) :
    guerraInterpolatedField 1 U V ω σ = U ω σ := by
  simp [guerraInterpolatedField_apply]

/-- Linear covariance interpolation along Guerra's path: for $t \in [0, 1]$ and square-integrable
fields `U, V` with independent cross-coordinates, the covariance of $H_t(\sigma)$ and $H_t(\tau)$
equals $t\,\mathrm{Cov}(U(\sigma), U(\tau)) + (1 - t)\,\mathrm{Cov}(V(\sigma), V(\tau))$. -/
theorem covariance_guerraInterpolatedField {Ω S : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    {U V : Ω → S → ℝ} {σ τ : S}
    (hUσ : MemLp (fun ω ↦ U ω σ) 2 μ) (hUτ : MemLp (fun ω ↦ U ω τ) 2 μ)
    (hVσ : MemLp (fun ω ↦ V ω σ) 2 μ) (hVτ : MemLp (fun ω ↦ V ω τ) 2 μ)
    (hUV : (fun ω ↦ U ω σ) ⟂ᵢ[μ] (fun ω ↦ V ω τ))
    (hVU : (fun ω ↦ V ω σ) ⟂ᵢ[μ] (fun ω ↦ U ω τ)) :
    cov[fun ω ↦ guerraInterpolatedField t U V ω σ,
        fun ω ↦ guerraInterpolatedField t U V ω τ; μ] =
      t * cov[fun ω ↦ U ω σ, fun ω ↦ U ω τ; μ] +
        (1 - t) * cov[fun ω ↦ V ω σ, fun ω ↦ V ω τ; μ] := by
  have h1 : MemLp (√t • fun ω ↦ U ω σ) 2 μ := hUσ.const_smul √t
  have h2 : MemLp (√(1 - t) • fun ω ↦ V ω σ) 2 μ := hVσ.const_smul √(1 - t)
  have h3 : MemLp (√t • fun ω ↦ U ω τ) 2 μ := hUτ.const_smul √t
  have h4 : MemLp (√(1 - t) • fun ω ↦ V ω τ) 2 μ := hVτ.const_smul √(1 - t)
  have heq_σ : (fun ω ↦ guerraInterpolatedField t U V ω σ) =
      (√t • fun ω ↦ U ω σ) + (√(1 - t) • fun ω ↦ V ω σ) := rfl
  have heq_τ : (fun ω ↦ guerraInterpolatedField t U V ω τ) =
      (√t • fun ω ↦ U ω τ) + (√(1 - t) • fun ω ↦ V ω τ) := rfl
  rw [heq_σ, heq_τ, covariance_add_left h1 h2 (h3.add h4),
    covariance_add_right h1 h3 h4, covariance_add_right h2 h3 h4]
  simp only [covariance_smul_left, covariance_smul_right,
    hUV.covariance_eq_zero hUσ hVτ, hVU.covariance_eq_zero hVσ hUτ,
    mul_zero, add_zero, zero_add]
  rw [← mul_assoc, Real.mul_self_sqrt ht.1, ← mul_assoc, Real.mul_self_sqrt (sub_nonneg.mpr ht.2)]

end GuerraField

/-! ### Gaussian integration by parts for finite log-sum-exp -/

section GaussianLogSumExp

variable {ι : Type*} {S : Finset ι}

private lemma continuous_logSumExp_tilt (u a : ι → ℝ) (s : ℝ) :
    Continuous (fun z : ℝ ↦ S.logSumExp (fun σ ↦ u σ + s * a σ * z)) := by
  by_cases hS : S.Nonempty
  · simp_rw [Finset.logSumExp_def]
    exact Continuous.log (by fun_prop) fun _ ↦ (S.sum_exp_pos hS _).ne'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp only [Finset.logSumExp_empty]
    exact continuous_const

private lemma continuous_softmax_tilt (u a : ι → ℝ) (s : ℝ) (σ : ι) :
    Continuous (fun z : ℝ ↦ S.softmax (fun ρ ↦ u ρ + s * a ρ * z) σ) := by
  by_cases hS : S.Nonempty
  · simp_rw [Finset.softmax_apply]
    exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ (S.sum_exp_pos hS _).ne'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp only [Finset.softmax_empty, Pi.zero_apply]
    exact continuous_const

private lemma integrable_logSumExp_gaussianReal (hS : S.Nonempty) (u a : ι → ℝ) (s : ℝ) :
    Integrable (fun z : ℝ ↦ S.logSumExp (fun σ ↦ u σ + s * a σ * z)) (gaussianReal 0 1) := by
  set M := ∑ σ ∈ S, |u σ|
  set A := ∑ σ ∈ S, |s * a σ|
  have hdom : Integrable (fun z : ℝ ↦ (M + Real.log S.card) + A * |z|) (gaussianReal 0 1) :=
    (integrable_const _).add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul A)
  refine hdom.mono' (continuous_logSumExp_tilt u a s).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  rcases hS with ⟨σ₀, hσ₀⟩
  have hS' : S.Nonempty := ⟨σ₀, hσ₀⟩
  have hle_M : -M ≤ u σ₀ := by
    have h1 : |u σ₀| ≤ M := Finset.single_le_sum (fun σ _ ↦ abs_nonneg (u σ)) hσ₀
    linarith [neg_abs_le (u σ₀)]
  have hle_A : -A * |z| ≤ s * a σ₀ * z := by
    have h1 : |s * a σ₀| ≤ A := Finset.single_le_sum (fun σ _ ↦ abs_nonneg (s * a σ)) hσ₀
    have h2 : |s * a σ₀ * z| ≤ A * |z| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg z)
    linarith [neg_abs_le (s * a σ₀ * z)]
  have hlog_nn : 0 ≤ Real.log S.card := Real.log_nonneg (Nat.one_le_cast.mpr hS'.card_pos)
  refine ⟨by linarith [S.le_logSumExp (fun σ ↦ u σ + s * a σ * z) hσ₀], ?_⟩
  have hupp := S.logSumExp_le_sup'_add_log_card hS' (fun σ ↦ u σ + s * a σ * z)
  have hsup : S.sup' hS' (fun σ ↦ u σ + s * a σ * z) ≤ M + A * |z| := by
    refine S.sup'_le hS' _ fun σ hσ ↦ ?_
    have hu : u σ ≤ M :=
      (le_abs_self _).trans (Finset.single_le_sum (fun ρ _ ↦ abs_nonneg (u ρ)) hσ)
    have ha : s * a σ * z ≤ A * |z| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun ρ _ ↦ abs_nonneg (s * a ρ)) hσ) (abs_nonneg z)
    linarith
  linarith

private lemma integrable_softmax_centered_term (u a : ι → ℝ) (s : ℝ) {σ : ι} (hσ : σ ∈ S) :
    Integrable (fun z : ℝ ↦ S.softmax (fun ρ ↦ u ρ + s * a ρ * z) σ *
        (a σ - ∑ τ ∈ S, S.softmax (fun ρ ↦ u ρ + s * a ρ * z) τ * a τ))
      (gaussianReal 0 1) := by
  have hcont : Continuous (fun z : ℝ ↦ S.softmax (fun ρ ↦ u ρ + s * a ρ * z) σ *
      (a σ - ∑ τ ∈ S, S.softmax (fun ρ ↦ u ρ + s * a ρ * z) τ * a τ)) := by
    have h_each : ∀ τ ∈ S, Continuous
        (fun z : ℝ ↦ S.softmax (fun ρ ↦ u ρ + s * a ρ * z) τ * a τ) :=
      fun τ _ ↦ (continuous_softmax_tilt u a s τ).mul continuous_const
    have hsum_c : Continuous
        (fun z : ℝ ↦ ∑ τ ∈ S, S.softmax (fun ρ ↦ u ρ + s * a ρ * z) τ * a τ) := by fun_prop
    exact (continuous_softmax_tilt u a s σ).mul (continuous_const.sub hsum_c)
  refine (integrable_const (|a σ| + ∑ τ ∈ S, |a τ|)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.softmax_nonneg _ σ)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (S.softmax_le_one _ hσ)).trans
    ((abs_sub _ _).trans (add_le_add le_rfl ?_))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ hτ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (S.softmax_nonneg _ τ)]
  exact mul_le_of_le_one_left (abs_nonneg _) (S.softmax_le_one _ hτ)

/-- **Gaussian integration by parts for finite log-sum-exp**: for a nonempty finite set `S`,
base energy-tilt `u : ι → ℝ`, sensitivity vector `a : ι → ℝ`, and `0 < t`, the map
$r \mapsto \int \mathrm{LSE}_S(u + \sqrt{r}\, a z)\,\mathrm{d}\gamma(z)$ has derivative at `t`
equal to half the expected discrete Boltzmann–Gibbs variance of `a`. -/
theorem hasDerivAt_integral_logSumExp_gaussianReal (hS : S.Nonempty) (u a : ι → ℝ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun r ↦ ∫ z, S.logSumExp (fun σ ↦ u σ + √r * a σ * z) ∂gaussianReal 0 1)
      (2⁻¹ * ∫ z, (∑ σ ∈ S, a σ ^ 2 * S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ -
          (∑ σ ∈ S, a σ * S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ) ^ 2) ∂gaussianReal 0 1) t := by
  let F : ℝ → ℝ → ℝ := fun r z ↦ S.logSumExp (fun σ ↦ u σ + √r * a σ * z)
  let F' : ℝ → ℝ → ℝ := fun r z ↦
    ∑ σ ∈ S, S.softmax (fun ρ ↦ u ρ + √r * a ρ * z) σ * (a σ * z / (2 * √r))
  have hs_nhd : Set.Ioi (t / 2) ∈ 𝓝 t := Ioi_mem_nhds (half_lt_self ht)
  have hA_bound : Integrable (fun z : ℝ ↦ (∑ σ ∈ S, |a σ|) / (2 * √(t / 2)) * |z|)
      (gaussianReal 0 1) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _
  have hF_meas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) (gaussianReal 0 1) :=
    Eventually.of_forall fun r ↦ (continuous_logSumExp_tilt u a √r).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t) (gaussianReal 0 1) := by
    have hcont : Continuous (F' t) := by
      dsimp only [F']
      have h_each : ∀ σ ∈ S, Continuous
          (fun z : ℝ ↦ S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ * (a σ * z / (2 * √t))) :=
        fun σ _ ↦ (continuous_softmax_tilt u a √t σ).mul (by fun_prop)
      fun_prop
    exact hcont.aestronglyMeasurable
  have h_diff : ∀ᵐ z ∂gaussianReal 0 1, ∀ r ∈ Set.Ioi (t / 2), HasDerivAt (F · z) (F' r z) r := by
    refine ae_of_all _ fun z r hr ↦ hasDerivAt_logSumExp_comp hS fun σ _ ↦ ?_
    have hr_pos : 0 < r := lt_trans (half_pos ht) hr
    have hsq := (Real.hasDerivAt_sqrt hr_pos.ne').mul_const (a σ * z)
    simpa only [mul_assoc, one_div, inv_mul_eq_div] using hsq.const_add (u σ)
  have h_bound : ∀ᵐ z ∂gaussianReal 0 1, ∀ r ∈ Set.Ioi (t / 2),
      ‖F' r z‖ ≤ (∑ σ ∈ S, |a σ|) / (2 * √(t / 2)) * |z| := by
    refine ae_of_all _ fun z r hr ↦ ?_
    have hsqrt_le : √(t / 2) ≤ √r := Real.sqrt_le_sqrt (le_of_lt hr)
    have hsqrt_pos : 0 < √(t / 2) := Real.sqrt_pos.mpr (half_pos ht)
    calc
      ‖F' r z‖ ≤ ∑ σ ∈ S, ‖S.softmax (fun ρ ↦ u ρ + √r * a ρ * z) σ * (a σ * z / (2 * √r))‖ :=
        norm_sum_le S _
      _ ≤ ∑ σ ∈ S, |a σ| / (2 * √(t / 2)) * |z| := by
        refine Finset.sum_le_sum fun σ hσ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.softmax_nonneg _ σ)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (S.softmax_le_one _ hσ)).trans ?_
        rw [abs_div, abs_mul, abs_of_pos (mul_pos two_pos (lt_of_lt_of_le hsqrt_pos hsqrt_le)),
          mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos two_pos hsqrt_pos)
            (mul_le_mul_of_nonneg_left hsqrt_le two_pos.le)) (abs_nonneg z)
      _ = (∑ σ ∈ S, |a σ|) / (2 * √(t / 2)) * |z| := by rw [← Finset.sum_mul, Finset.sum_div]
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhd hF_meas
    (integrable_logSumExp_gaussianReal hS u a √t) hF'_meas h_bound hA_bound h_diff).2
  have hstein (σ : ι) (hσ : σ ∈ S) :
      ∫ z, z * S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ ∂gaussianReal 0 1 =
        √t * ∫ z, S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ *
          (a σ - ∑ τ ∈ S, S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) τ * a τ) ∂gaussianReal 0 1 := by
    let g : ℝ → ℝ := fun z ↦ S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ
    let g' : ℝ → ℝ := fun z ↦ S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ *
        (√t * a σ - ∑ τ ∈ S, S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) τ * (√t * a τ))
    have hgd (z : ℝ) : HasDerivAt g (g' z) z := by
      refine hasDerivAt_softmax_comp (f := fun ρ x ↦ u ρ + √t * a ρ * x)
        (f' := fun ρ ↦ √t * a ρ) hσ fun ρ _ ↦ ?_
      have hlin : HasDerivAt (fun x : ℝ ↦ (√t * a ρ) * x) (√t * a ρ) z := by
        simpa only [mul_one] using (hasDerivAt_id' z).const_mul (√t * a ρ)
      simpa only [mul_assoc] using hlin.const_add (u ρ)
    have hderiv_eq : deriv g = g' := funext fun z ↦ (hgd z).deriv
    have hzg_int : Integrable (fun z ↦ z * g z) (gaussianReal 0 1) := by
      refine (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
        ((continuous_id.mul (continuous_softmax_tilt u a √t σ)).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.softmax_nonneg _ σ)]
      exact mul_le_of_le_one_right (abs_nonneg z) (S.softmax_le_one _ hσ)
    have hg'_eq : g' = fun z ↦ √t * (S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ *
        (a σ - ∑ τ ∈ S, S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) τ * a τ)) := by
      ext z
      dsimp only [g']
      have hfac : ∑ τ ∈ S, S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) τ * (√t * a τ) =
          √t * ∑ τ ∈ S, S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) τ * a τ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ by ring
      rw [hfac]; ring
    have hg'_int : Integrable (deriv g) (gaussianReal 0 1) := by
      rw [hderiv_eq, hg'_eq]
      exact (integrable_softmax_centered_term u a √t hσ).const_mul √t
    rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal g
      (fun z ↦ (hgd z).differentiableAt) hzg_int hg'_int, hderiv_eq, hg'_eq, integral_const_mul]
  have hval_eq : ∫ z, F' t z ∂gaussianReal 0 1 =
      2⁻¹ * ∫ z, (∑ σ ∈ S, a σ ^ 2 * S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ -
          (∑ σ ∈ S, a σ * S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ) ^ 2) ∂gaussianReal 0 1 := by
    have hsqrt_ne : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hterm_int (σ : ι) (hσ : σ ∈ S) :
        Integrable (fun z : ℝ ↦ S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ * (a σ * z / (2 * √t)))
          (gaussianReal 0 1) := by
      refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
        (|a σ| / (2 * √t))).mono'
        ((continuous_softmax_tilt u a √t σ).mul (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.softmax_nonneg _ σ), abs_div, abs_mul,
        abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr ht)), mul_div_right_comm]
      exact mul_le_of_le_one_left (by positivity) (S.softmax_le_one _ hσ)
    have hvar_int (σ : ι) (hσ : σ ∈ S) :
        Integrable (fun z : ℝ ↦ a σ * (S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ *
          (a σ - ∑ τ ∈ S, S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) τ * a τ)))
          (gaussianReal 0 1) :=
      (integrable_softmax_centered_term u a √t hσ).const_mul (a σ)
    have hstep1 : ∫ z, F' t z ∂gaussianReal 0 1 =
        ∑ σ ∈ S, (a σ / (2 * √t)) *
          ∫ z, z * S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ ∂gaussianReal 0 1 := by
      rw [integral_finsetSum S hterm_int]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    have hstep2 : ∑ σ ∈ S, (a σ / (2 * √t)) *
          (∫ z, z * S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ ∂gaussianReal 0 1) =
        2⁻¹ * ∑ σ ∈ S, ∫ z, a σ * (S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ *
          (a σ - ∑ τ ∈ S, S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) τ * a τ))
          ∂gaussianReal 0 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [hstein σ hσ, integral_const_mul (a σ), ← mul_assoc, ← mul_assoc]
      congr 1; field_simp [hsqrt_ne]
    rw [hstep1, hstep2, ← integral_finsetSum S hvar_int]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    set m := ∑ τ ∈ S, S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) τ * a τ
    have hm_eq : m = ∑ σ ∈ S, a σ * S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ :=
      Finset.sum_congr rfl fun σ _ ↦ mul_comm _ _
    calc
      ∑ σ ∈ S, a σ * (S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ * (a σ - m))
        = ∑ σ ∈ S, (a σ ^ 2 * S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ -
            (a σ * S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ) * m) :=
          Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = ∑ σ ∈ S, a σ ^ 2 * S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ -
            (∑ σ ∈ S, a σ * S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ) * m := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = ∑ σ ∈ S, a σ ^ 2 * S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ -
            (∑ σ ∈ S, a σ * S.softmax (fun ρ ↦ u ρ + √t * a ρ * z) σ) ^ 2 := by
          rw [hm_eq, sq]
  rwa [hval_eq] at hmain

/-- Pointwise nonnegativity of the discrete softmax variance of any observable `a : ι → ℝ` on a
nonempty finite set `S`. -/
theorem softmax_variance_nonneg (hS : S.Nonempty) (v a : ι → ℝ) :
    0 ≤ ∑ σ ∈ S, a σ ^ 2 * S.softmax v σ - (∑ σ ∈ S, a σ * S.softmax v σ) ^ 2 := by
  set m := ∑ τ ∈ S, a τ * S.softmax v τ
  have hid : ∑ σ ∈ S, S.softmax v σ * (a σ - m) ^ 2 =
      ∑ σ ∈ S, a σ ^ 2 * S.softmax v σ - m ^ 2 := by
    calc
      ∑ σ ∈ S, S.softmax v σ * (a σ - m) ^ 2
        = ∑ σ ∈ S, (a σ ^ 2 * S.softmax v σ - 2 * m * (a σ * S.softmax v σ) +
            m ^ 2 * S.softmax v σ) := Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = (∑ σ ∈ S, a σ ^ 2 * S.softmax v σ) - 2 * m * (∑ σ ∈ S, a σ * S.softmax v σ) +
            m ^ 2 * ∑ σ ∈ S, S.softmax v σ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ σ ∈ S, a σ ^ 2 * S.softmax v σ - m ^ 2 := by
          rw [S.sum_softmax hS v]
          dsimp only [m]
          ring
  rw [← hid]
  exact Finset.sum_nonneg fun σ _ ↦ mul_nonneg (S.softmax_nonneg v σ) (sq_nonneg _)

/-- Nonnegativity of the Gaussian log-sum-exp interpolation derivative on `(0, ∞)`. -/
theorem deriv_integral_logSumExp_gaussianReal_nonneg (hS : S.Nonempty) (u a : ι → ℝ) {t : ℝ}
    (ht : 0 < t) :
    0 ≤ deriv (fun r ↦ ∫ z, S.logSumExp (fun σ ↦ u σ + √r * a σ * z) ∂gaussianReal 0 1) t := by
  rw [(hasDerivAt_integral_logSumExp_gaussianReal hS u a ht).deriv]
  exact mul_nonneg (by norm_num)
    (integral_nonneg fun z ↦ softmax_variance_nonneg hS (fun ρ ↦ u ρ + √t * a ρ * z) a)

end GaussianLogSumExp

/-! ### Sherrington–Kirkpatrick replica-symmetric pressure and Guerra's remainder identity -/

section SherringtonKirkpatrick

/-- Integrability of $\log\cosh(\beta\sqrt{q}\,z + h)$ under the standard Gaussian law
`gaussianReal 0 1` for all real parameters `β, h, q`. -/
theorem integrable_log_cosh_gaussianReal (β h q : ℝ) :
    Integrable (fun z : ℝ ↦ Real.log (Real.cosh (β * √q * z + h))) (gaussianReal 0 1) := by
  have hcont : Continuous (fun z : ℝ ↦ Real.log (Real.cosh (β * √q * z + h))) :=
    Continuous.log (Real.continuous_cosh.comp (by fun_prop)) fun _ ↦ (Real.cosh_pos _).ne'
  have hdom : Integrable (fun z : ℝ ↦ |β * √q| * |z| + |h|) (gaussianReal 0 1) :=
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |β * √q|).add
      (integrable_const |h|)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh _))]
  have hcosh_le : Real.cosh (β * √q * z + h) ≤ Real.exp |β * √q * z + h| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self (β * √q * z + h)),
      Real.exp_le_exp.mpr (neg_le_abs (β * √q * z + h))]
  calc
    Real.log (Real.cosh (β * √q * z + h))
      ≤ Real.log (Real.exp |β * √q * z + h|) := Real.log_le_log (Real.cosh_pos _) hcosh_le
    _ = |β * √q * z + h| := Real.log_exp _
    _ ≤ |β * √q * z| + |h| := abs_add_le _ _
    _ = |β * √q| * |z| + |h| := by rw [abs_mul]

/-- The Sherrington–Kirkpatrick replica-symmetric trial pressure
$\mathcal{P}_{\mathrm{RS}}(\beta, h, q) = \log 2 +
\int \log\cosh(\beta\sqrt{q}\,z + h)\,\mathrm{d}\gamma(z) + \frac{\beta^2}{4}(1 - q)^2$. -/
noncomputable def skReplicaSymmetricPressure (β h q : ℝ) : ℝ :=
  Real.log 2 + (∫ z, Real.log (Real.cosh (β * √q * z + h)) ∂gaussianReal 0 1) +
    β ^ 2 / 4 * (1 - q) ^ 2

/-- Definitional expansion of `skReplicaSymmetricPressure`. -/
lemma skReplicaSymmetricPressure_def (β h q : ℝ) :
    skReplicaSymmetricPressure β h q =
      Real.log 2 + (∫ z, Real.log (Real.cosh (β * √q * z + h)) ∂gaussianReal 0 1) +
        β ^ 2 / 4 * (1 - q) ^ 2 :=
  rfl

/-- At infinite temperature ($\beta = 0$) and zero external field ($h = 0$), the replica-symmetric
trial pressure equals $\log 2$ for every parameter `q`. -/
@[simp, grind =]
theorem skReplicaSymmetricPressure_zero_temp (q : ℝ) :
    skReplicaSymmetricPressure 0 0 q = Real.log 2 := by
  simp [skReplicaSymmetricPressure_def]

/-- At zero replica overlap ($q = 0$), the replica-symmetric trial pressure equals the annealed
Sherrington–Kirkpatrick upper bound $\log(2\cosh h) + \beta^2 / 4$. -/
@[simp, grind =]
theorem skReplicaSymmetricPressure_zero_overlap (β h : ℝ) :
    skReplicaSymmetricPressure β h 0 = Real.log (2 * Real.cosh h) + β ^ 2 / 4 := by
  rw [skReplicaSymmetricPressure_def]
  simp only [Real.sqrt_zero, mul_zero, zero_mul, zero_add, sub_zero, one_pow, mul_one,
    integral_const, probReal_univ, one_smul]
  rw [Real.log_mul two_ne_zero (Real.cosh_pos h).ne']

/-- The two-replica Guerra covariance remainder kernel
$\frac{1}{2}((C_1(\sigma, \sigma) - C_0(\sigma, \sigma)) -
(C_1(\sigma, \tau) - C_0(\sigma, \tau)))$ comparing an interacting covariance kernel `C₁` against
a reference covariance kernel `C₀`. -/
noncomputable def guerraRemainder {S : Type*} (C₁ C₀ : S → S → ℝ) (σ τ : S) : ℝ :=
  2⁻¹ * ((C₁ σ σ - C₀ σ σ) - (C₁ σ τ - C₀ σ τ))

/-- Function-level unfolding of `guerraRemainder`. -/
lemma guerraRemainder_def {S : Type*} (C₁ C₀ : S → S → ℝ) :
    guerraRemainder C₁ C₀ = fun σ τ ↦ 2⁻¹ * ((C₁ σ σ - C₀ σ σ) - (C₁ σ τ - C₀ σ τ)) :=
  rfl

/-- Pointwise evaluation formula for `guerraRemainder`. -/
@[simp, grind =]
lemma guerraRemainder_apply {S : Type*} (C₁ C₀ : S → S → ℝ) (σ τ : S) :
    guerraRemainder C₁ C₀ σ τ = 2⁻¹ * ((C₁ σ σ - C₀ σ σ) - (C₁ σ τ - C₀ σ τ)) :=
  rfl

/-- **Guerra's completion-of-the-square identity**: for a quadratic Sherrington–Kirkpatrick
covariance kernel $C_1(\sigma, \tau) = \frac{\beta^2 N}{2} R(\sigma, \tau)^2$ with unit
self-overlap $R(\sigma, \sigma) = 1$ and linear reference kernel
$C_0(\sigma, \tau) = \beta^2 N q R(\sigma, \tau)$, the Guerra remainder equals
$\frac{\beta^2 N}{4}(1 - q)^2 - \frac{\beta^2 N}{4}(R(\sigma, \tau) - q)^2$. -/
theorem guerraRemainder_sk_eq {S : Type*} {R : S → S → ℝ} (β N q : ℝ) {σ τ : S}
    (hdiag : R σ σ = 1) :
    guerraRemainder (fun x y ↦ β ^ 2 * N / 2 * R x y ^ 2)
        (fun x y ↦ β ^ 2 * N * q * R x y) σ τ =
      β ^ 2 * N / 4 * (1 - q) ^ 2 - β ^ 2 * N / 4 * (R σ τ - q) ^ 2 := by
  rw [guerraRemainder_apply, hdiag]
  ring

/-- Pointwise upper bound on the Sherrington–Kirkpatrick Guerra remainder when $0 \le N$:
the squared overlap fluctuation around `q` is nonpositive, leaving at most
$\frac{\beta^2 N}{4}(1 - q)^2$. -/
theorem guerraRemainder_sk_le {S : Type*} {R : S → S → ℝ} (β : ℝ) {N : ℝ} (hN : 0 ≤ N) (q : ℝ)
    {σ τ : S} (hdiag : R σ σ = 1) :
    guerraRemainder (fun x y ↦ β ^ 2 * N / 2 * R x y ^ 2)
        (fun x y ↦ β ^ 2 * N * q * R x y) σ τ ≤
      β ^ 2 * N / 4 * (1 - q) ^ 2 := by
  rw [guerraRemainder_sk_eq β N q hdiag]
  have hnn : 0 ≤ β ^ 2 * N / 4 * (R σ τ - q) ^ 2 := by positivity
  linarith

/-- Normalized two-replica expectation identity for Guerra's Sherrington–Kirkpatrick remainder
under any probability measure `μ₂` on `S × S` when $N \ne 0$ and $(R(\sigma, \tau) - q)^2$ is
`μ₂`-integrable. -/
theorem div_integral_guerraRemainder_sk_eq {S : Type*} [MeasurableSpace S]
    (μ₂ : Measure (S × S)) [IsProbabilityMeasure μ₂] {R : S → S → ℝ} (β : ℝ) {N : ℝ}
    (hN : N ≠ 0) (q : ℝ) (hdiag : ∀ σ : S, R σ σ = 1)
    (hint : Integrable (fun p : S × S ↦ (R p.1 p.2 - q) ^ 2) μ₂) :
    N⁻¹ * (∫ p, guerraRemainder (fun x y ↦ β ^ 2 * N / 2 * R x y ^ 2)
        (fun x y ↦ β ^ 2 * N * q * R x y) p.1 p.2 ∂μ₂) =
      β ^ 2 / 4 * (1 - q) ^ 2 - β ^ 2 / 4 * ∫ p, (R p.1 p.2 - q) ^ 2 ∂μ₂ := by
  have hpt (p : S × S) :
      guerraRemainder (fun x y ↦ β ^ 2 * N / 2 * R x y ^ 2)
          (fun x y ↦ β ^ 2 * N * q * R x y) p.1 p.2 =
        β ^ 2 * N / 4 * (1 - q) ^ 2 - (β ^ 2 * N / 4) * (R p.1 p.2 - q) ^ 2 :=
    guerraRemainder_sk_eq β N q (hdiag p.1)
  simp_rw [hpt]
  rw [integral_sub (integrable_const _) (hint.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  field_simp [hN]

/-- Normalized two-replica Guerra upper bound: for any probability measure `μ₂` on `S × S` and
volume $0 < N$, the normalized expected Guerra remainder is at most $\frac{\beta^2}{4}(1 - q)^2$. -/
theorem div_integral_guerraRemainder_sk_le {S : Type*} [MeasurableSpace S]
    (μ₂ : Measure (S × S)) [IsProbabilityMeasure μ₂] {R : S → S → ℝ} (β : ℝ) {N : ℝ}
    (hN : 0 < N) (q : ℝ) (hdiag : ∀ σ : S, R σ σ = 1)
    (hint : Integrable (fun p : S × S ↦ (R p.1 p.2 - q) ^ 2) μ₂) :
    N⁻¹ * (∫ p, guerraRemainder (fun x y ↦ β ^ 2 * N / 2 * R x y ^ 2)
        (fun x y ↦ β ^ 2 * N * q * R x y) p.1 p.2 ∂μ₂) ≤
      β ^ 2 / 4 * (1 - q) ^ 2 := by
  rw [div_integral_guerraRemainder_sk_eq μ₂ β hN.ne' q hdiag hint]
  have hnn : 0 ≤ β ^ 2 / 4 * ∫ p, (R p.1 p.2 - q) ^ 2 ∂μ₂ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

end SherringtonKirkpatrick

/-! ### Parisi fractional log-moment operator and replica fluctuations -/

section ParisiOperator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Parisi fractional log-moment operator
$\Lambda_{\mu, m}(X) = m^{-1} \log \int_\Omega \exp(m X(\omega))\,\mathrm{d}\mu(\omega)$
for real exponent `m` and observable `X : Ω → ℝ`. -/
noncomputable def parisiLogMoment (μ : Measure Ω) (m : ℝ) (X : Ω → ℝ) : ℝ :=
  m⁻¹ * Real.log (∫ ω, Real.exp (m * X ω) ∂μ)

/-- Definitional expansion of `parisiLogMoment`. -/
lemma parisiLogMoment_def (μ : Measure Ω) (m : ℝ) (X : Ω → ℝ) :
    parisiLogMoment μ m X = m⁻¹ * Real.log (∫ ω, Real.exp (m * X ω) ∂μ) :=
  rfl

private lemma integrable_exp_mul_of_bdd [IsFiniteMeasure μ] (m : ℝ) {X : Ω → ℝ}
    (hXm : AEMeasurable X μ) {B : ℝ} (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) :
    Integrable (fun ω ↦ Real.exp (m * X ω)) μ :=
  integrable_exp_mul_of_mem_Icc (a := -B) (b := B) hXm (hB.mono fun _ ↦ abs_le.mp)

/-- Constant evaluation of the Parisi log-moment operator: for a probability measure `μ` and any
nonzero exponent `m ≠ 0`, `parisiLogMoment μ m (fun _ ↦ c) = c`. -/
@[simp]
theorem parisiLogMoment_const [IsProbabilityMeasure μ] {m : ℝ} (hm : m ≠ 0) (c : ℝ) :
    parisiLogMoment μ m (fun _ ↦ c) = c := by
  rw [parisiLogMoment_def, integral_const, probReal_univ, one_smul, Real.log_exp,
    inv_mul_cancel_left₀ hm]

/-- Shift equivariance of `parisiLogMoment`: for any probability measure `μ`, `m ≠ 0`, and
observable `X` with integrable exponential moment `exp (m * X)`, adding a constant `c` shifts
`parisiLogMoment` by `c`. -/
theorem parisiLogMoment_add_const [IsProbabilityMeasure μ] {m : ℝ} (hm : m ≠ 0)
    {X : Ω → ℝ} (hint : Integrable (fun ω ↦ Real.exp (m * X ω)) μ) (c : ℝ) :
    parisiLogMoment μ m (fun ω ↦ X ω + c) = parisiLogMoment μ m X + c := by
  have hsplit : (fun ω ↦ Real.exp (m * (X ω + c))) =
      fun ω ↦ Real.exp (m * X ω) * Real.exp (m * c) := by ext ω; rw [mul_add, Real.exp_add]
  have hpos : 0 < ∫ ω, Real.exp (m * X ω) ∂μ := mgf_pos hint
  rw [parisiLogMoment_def, parisiLogMoment_def, hsplit, integral_mul_const,
    Real.log_mul hpos.ne' (Real.exp_ne_zero _), Real.log_exp, mul_add,
    inv_mul_cancel_left₀ hm]

/-- Shift equivariance of `parisiLogMoment` for a.e.-bounded measurable random variables. -/
theorem parisiLogMoment_add_const_of_bdd [IsProbabilityMeasure μ] {m : ℝ} (hm : m ≠ 0)
    {X : Ω → ℝ} (hXm : AEMeasurable X μ) {B : ℝ} (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) (c : ℝ) :
    parisiLogMoment μ m (fun ω ↦ X ω + c) = parisiLogMoment μ m X + c :=
  parisiLogMoment_add_const hm (integrable_exp_mul_of_bdd m hXm hB) c

/-- Order preservation of `parisiLogMoment`: for `0 < m` and `X ≤ᵐ[μ] Y` with integrable
exponential moments, `parisiLogMoment μ m X ≤ parisiLogMoment μ m Y`. -/
theorem parisiLogMoment_mono_ae [IsProbabilityMeasure μ] {m : ℝ} (hm : 0 < m)
    {X Y : Ω → ℝ} (hXY : X ≤ᵐ[μ] Y)
    (hX : Integrable (fun ω ↦ Real.exp (m * X ω)) μ)
    (hY : Integrable (fun ω ↦ Real.exp (m * Y ω)) μ) :
    parisiLogMoment μ m X ≤ parisiLogMoment μ m Y := by
  rw [parisiLogMoment_def, parisiLogMoment_def]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (mgf_pos hX) ?_)
    (inv_nonneg.mpr hm.le)
  exact integral_mono_ae hX hY (hXY.mono fun _ hω ↦ Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hω hm.le))

/-- Order preservation of `parisiLogMoment` for a.e.-bounded measurable random variables. -/
theorem parisiLogMoment_mono_ae_of_bdd [IsProbabilityMeasure μ] {m : ℝ} (hm : 0 < m)
    {X Y : Ω → ℝ} (hXY : X ≤ᵐ[μ] Y) (hXm : AEMeasurable X μ) (hYm : AEMeasurable Y μ)
    {B : ℝ} (hBX : ∀ᵐ ω ∂μ, |X ω| ≤ B) (hBY : ∀ᵐ ω ∂μ, |Y ω| ≤ B) :
    parisiLogMoment μ m X ≤ parisiLogMoment μ m Y :=
  parisiLogMoment_mono_ae hm hXY
    (integrable_exp_mul_of_bdd m hXm hBX) (integrable_exp_mul_of_bdd m hYm hBY)

/-- Jensen lower bound for `parisiLogMoment`: for `0 < m` and integrable `X` and `exp (m * X)` on a
probability space, the expectation `∫ ω, X ω ∂μ` does not exceed `parisiLogMoment μ m X`. -/
theorem integral_le_parisiLogMoment [IsProbabilityMeasure μ] {m : ℝ} (hm : 0 < m)
    {X : Ω → ℝ} (hX : Integrable X μ) (hexp : Integrable (fun ω ↦ Real.exp (m * X ω)) μ) :
    ∫ ω, X ω ∂μ ≤ parisiLogMoment μ m X := by
  have hjensen : Real.exp (∫ ω, m * X ω ∂μ) ≤ ∫ ω, Real.exp (m * X ω) ∂μ :=
    convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) (hX.const_mul m) hexp
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp, integral_const_mul] at hlog
  rw [parisiLogMoment_def, ← inv_mul_cancel_left₀ hm.ne' (∫ ω, X ω ∂μ)]
  exact mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hm.le)

/-- Jensen lower bound for `parisiLogMoment` on a.e.-bounded measurable random variables. -/
theorem integral_le_parisiLogMoment_of_bdd [IsProbabilityMeasure μ] {m : ℝ} (hm : 0 < m)
    {X : Ω → ℝ} (hXm : AEMeasurable X μ) {B : ℝ} (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) :
    ∫ ω, X ω ∂μ ≤ parisiLogMoment μ m X :=
  integral_le_parisiLogMoment hm
    (Integrable.of_mem_Icc (-B) B hXm (hB.mono fun _ ↦ abs_le.mp))
    (integrable_exp_mul_of_bdd m hXm hB)

/-- Exponent monotonicity of `parisiLogMoment`: for $0 < m_1 \le m_2$ on a probability space,
`parisiLogMoment μ m₁ X ≤ parisiLogMoment μ m₂ X`. -/
theorem parisiLogMoment_mono_exponent [IsProbabilityMeasure μ] {m₁ m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm : m₁ ≤ m₂) {X : Ω → ℝ}
    (h₁ : Integrable (fun ω ↦ Real.exp (m₁ * X ω)) μ)
    (h₂ : Integrable (fun ω ↦ Real.exp (m₂ * X ω)) μ) :
    parisiLogMoment μ m₁ X ≤ parisiLogMoment μ m₂ X := by
  have hm₂ : 0 < m₂ := lt_of_lt_of_le hm₁ hm
  set p : ℝ := m₂ / m₁
  have hp : 1 ≤ p := (one_le_div hm₁).mpr hm
  have hcomp_eq : ((fun u : ℝ ↦ u ^ p) ∘ fun ω ↦ Real.exp (m₁ * X ω)) =
      fun ω ↦ Real.exp (m₂ * X ω) := funext fun ω ↦ by
    simp only [Function.comp_apply, ← Real.exp_mul]; congr 1; dsimp only [p]; field_simp [hm₁.ne']
  have hjensen : (∫ ω, Real.exp (m₁ * X ω) ∂μ) ^ p ≤ ∫ ω, Real.exp (m₂ * X ω) ∂μ := by
    have h := (convexOn_rpow hp).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hp))
      isClosed_Ici (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) h₁ (hcomp_eq.symm ▸ h₂)
    change (∫ ω, Real.exp (m₁ * X ω) ∂μ) ^ p ≤
      ∫ ω, ((fun u : ℝ ↦ u ^ p) ∘ fun ω' ↦ Real.exp (m₁ * X ω')) ω ∂μ at h
    rwa [hcomp_eq] at h
  have hpos₁ : 0 < ∫ ω, Real.exp (m₁ * X ω) ∂μ := mgf_pos h₁
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpos₁ p) hjensen
  rw [Real.log_rpow hpos₁] at hlog
  rw [parisiLogMoment_def, parisiLogMoment_def]
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hm₂.le)
  have halg : m₂⁻¹ * (p * Real.log (∫ ω, Real.exp (m₁ * X ω) ∂μ)) =
      m₁⁻¹ * Real.log (∫ ω, Real.exp (m₁ * X ω) ∂μ) := by
    dsimp only [p]; field_simp [hm₁.ne', hm₂.ne']
  rwa [halg] at hmul

/-- Exponent monotonicity of `parisiLogMoment` for a.e.-bounded measurable random variables. -/
theorem parisiLogMoment_mono_exponent_of_bdd [IsProbabilityMeasure μ] {m₁ m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm : m₁ ≤ m₂) {X : Ω → ℝ}
    (hXm : AEMeasurable X μ) {B : ℝ} (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) :
    parisiLogMoment μ m₁ X ≤ parisiLogMoment μ m₂ X :=
  parisiLogMoment_mono_exponent hm₁ hm
    (integrable_exp_mul_of_bdd m₁ hXm hB) (integrable_exp_mul_of_bdd m₂ hXm hB)

/-- Functional convexity of `parisiLogMoment`: for `0 < m`, `θ ∈ Set.Icc 0 1`, and observables
`X, Y` with integrable exponential moments on a probability space,
$\Lambda_{\mu, m}((1 - \theta) X + \theta Y) \le
(1 - \theta)\Lambda_{\mu, m}(X) + \theta\Lambda_{\mu, m}(Y)$. -/
theorem parisiLogMoment_combo_le [IsProbabilityMeasure μ] {m θ : ℝ} (hm : 0 < m)
    (hθ : θ ∈ Set.Icc 0 1) {X Y : Ω → ℝ}
    (hX : Integrable (fun ω ↦ Real.exp (m * X ω)) μ)
    (hY : Integrable (fun ω ↦ Real.exp (m * Y ω)) μ) :
    parisiLogMoment μ m (fun ω ↦ (1 - θ) * X ω + θ * Y ω) ≤
      (1 - θ) * parisiLogMoment μ m X + θ * parisiLogMoment μ m Y := by
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have hsum_θ : (1 - θ) + θ = 1 := sub_add_cancel 1 θ
  have hXm : AEMeasurable X μ := aemeasurable_of_aemeasurable_exp_mul hm.ne' hX.1.aemeasurable
  have hYm : AEMeasurable Y μ := aemeasurable_of_aemeasurable_exp_mul hm.ne' hY.1.aemeasurable
  have hXY_meas : AEStronglyMeasurable
      (fun ω ↦ Real.exp (m * ((1 - θ) * X ω + θ * Y ω))) μ :=
    (Real.measurable_exp.comp_aemeasurable
      (((hXm.const_mul (1 - θ)).add (hYm.const_mul θ)).const_mul m)).aestronglyMeasurable
  have hXY : Integrable (fun ω ↦ Real.exp (m * ((1 - θ) * X ω + θ * Y ω))) μ := by
    refine ((hX.const_mul (1 - θ)).add (hY.const_mul θ)).mono' hXY_meas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show m * ((1 - θ) * X ω + θ * Y ω) = (m * X ω) * (1 - θ) + (m * Y ω) * θ by ring,
      Real.exp_add, Real.exp_mul (m * X ω) (1 - θ), Real.exp_mul (m * Y ω) θ]
    exact Real.geom_mean_le_arith_mean2_weighted hθ1 hθ0
      (Real.exp_nonneg _) (Real.exp_nonneg _) hsum_θ
  have hnorm {Z : Ω → ℝ} (hZ : Integrable (fun ω ↦ Real.exp (m * Z ω)) μ) :
      Integrable (fun ω ↦ Real.exp (m * (Z ω - parisiLogMoment μ m Z))) μ ∧
        ∫ ω, Real.exp (m * (Z ω - parisiLogMoment μ m Z)) ∂μ = 1 := by
    have hsplit : (fun ω ↦ Real.exp (m * (Z ω - parisiLogMoment μ m Z))) =
        fun ω ↦ Real.exp (m * Z ω) * Real.exp (-(m * parisiLogMoment μ m Z)) := by
      ext ω; rw [mul_sub, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
    have hpos : 0 < ∫ ω, Real.exp (m * Z ω) ∂μ := mgf_pos hZ
    rw [hsplit]
    refine ⟨hZ.mul_const _, ?_⟩
    rw [integral_mul_const, parisiLogMoment_def, mul_inv_cancel_left₀ hm.ne',
      Real.exp_neg, Real.exp_log hpos, mul_inv_cancel₀ hpos.ne']
  obtain ⟨hint₁, hexp₁⟩ := hnorm hX
  obtain ⟨hint₂, hexp₂⟩ := hnorm hY
  set C := (1 - θ) * parisiLogMoment μ m X + θ * parisiLogMoment μ m Y
  have hpt (ω : Ω) :
      Real.exp (m * (((1 - θ) * X ω + θ * Y ω) - C)) ≤
        (1 - θ) * Real.exp (m * (X ω - parisiLogMoment μ m X)) +
          θ * Real.exp (m * (Y ω - parisiLogMoment μ m Y)) := by
    have halg : m * (((1 - θ) * X ω + θ * Y ω) - C) =
        (m * (X ω - parisiLogMoment μ m X)) * (1 - θ) +
          (m * (Y ω - parisiLogMoment μ m Y)) * θ := by dsimp only [C]; ring
    rw [halg, Real.exp_add, Real.exp_mul _ (1 - θ), Real.exp_mul _ θ]
    exact Real.geom_mean_le_arith_mean2_weighted hθ1 hθ0
      (Real.exp_nonneg _) (Real.exp_nonneg _) hsum_θ
  have hXY_shift_eq : (fun ω ↦ Real.exp (m * (((1 - θ) * X ω + θ * Y ω) - C))) =
      fun ω ↦ Real.exp (m * ((1 - θ) * X ω + θ * Y ω)) * Real.exp (-(m * C)) := by
    ext ω; rw [mul_sub, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
  have hint_le : ∫ ω, Real.exp (m * (((1 - θ) * X ω + θ * Y ω) - C)) ∂μ ≤ 1 := by
    calc
      ∫ ω, Real.exp (m * (((1 - θ) * X ω + θ * Y ω) - C)) ∂μ
        ≤ ∫ ω, ((1 - θ) * Real.exp (m * (X ω - parisiLogMoment μ m X)) +
            θ * Real.exp (m * (Y ω - parisiLogMoment μ m Y))) ∂μ :=
          integral_mono (hXY_shift_eq ▸ hXY.mul_const _)
            ((hint₁.const_mul _).add (hint₂.const_mul _)) hpt
      _ = (1 - θ) * (∫ ω, Real.exp (m * (X ω - parisiLogMoment μ m X)) ∂μ) +
            θ * (∫ ω, Real.exp (m * (Y ω - parisiLogMoment μ m Y)) ∂μ) := by
          rw [integral_add (hint₁.const_mul _) (hint₂.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = 1 := by rw [hexp₁, hexp₂, mul_one, mul_one, hsum_θ]
  have hpos_XY : 0 < ∫ ω, Real.exp (m * ((1 - θ) * X ω + θ * Y ω)) ∂μ := mgf_pos hXY
  rw [hXY_shift_eq, integral_mul_const] at hint_le
  have hlog := Real.log_le_log (mul_pos hpos_XY (Real.exp_pos _)) hint_le
  rw [Real.log_mul hpos_XY.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_one] at hlog
  have hmul := mul_le_mul_of_nonneg_left
    (show Real.log (∫ ω, Real.exp (m * ((1 - θ) * X ω + θ * Y ω)) ∂μ) ≤ m * C by linarith)
    (inv_nonneg.mpr hm.le)
  rwa [← parisiLogMoment_def, inv_mul_cancel_left₀ hm.ne'] at hmul

/-- Functional convexity of `parisiLogMoment` for a.e.-bounded measurable random variables. -/
theorem parisiLogMoment_combo_le_of_bdd [IsProbabilityMeasure μ] {m θ : ℝ} (hm : 0 < m)
    (hθ : θ ∈ Set.Icc 0 1) {X Y : Ω → ℝ} (hXm : AEMeasurable X μ) (hYm : AEMeasurable Y μ)
    {B : ℝ} (hBX : ∀ᵐ ω ∂μ, |X ω| ≤ B) (hBY : ∀ᵐ ω ∂μ, |Y ω| ≤ B) :
    parisiLogMoment μ m (fun ω ↦ (1 - θ) * X ω + θ * Y ω) ≤
      (1 - θ) * parisiLogMoment μ m X + θ * parisiLogMoment μ m Y :=
  parisiLogMoment_combo_le hm hθ
    (integrable_exp_mul_of_bdd m hXm hBX) (integrable_exp_mul_of_bdd m hYm hBY)

/-! ### Zero-fluctuation predicate and nontrivial replica witnesses -/

/-- `HasZeroParisiFluctuation μ m X` states that the Parisi fractional log-moment of `X` at
exponent `m` coincides with its linear expectation `∫ ω, X ω ∂μ` (no replica-symmetry-breaking
variance contribution at scale `m`). -/
def HasZeroParisiFluctuation (μ : Measure Ω) (m : ℝ) (X : Ω → ℝ) : Prop :=
  parisiLogMoment μ m X = ∫ ω, X ω ∂μ

/-- Definitional equality for `HasZeroParisiFluctuation`. -/
lemma hasZeroParisiFluctuation_def (μ : Measure Ω) (m : ℝ) (X : Ω → ℝ) :
    HasZeroParisiFluctuation μ m X = (parisiLogMoment μ m X = ∫ ω, X ω ∂μ) :=
  rfl

/-- Characterization of `HasZeroParisiFluctuation` as equality between `parisiLogMoment` and the
linear expectation. -/
@[simp, grind =]
lemma hasZeroParisiFluctuation_iff {m : ℝ} {X : Ω → ℝ} :
    HasZeroParisiFluctuation μ m X ↔ parisiLogMoment μ m X = ∫ ω, X ω ∂μ :=
  Iff.rfl

/-- Every constant random variable has zero Parisi fluctuation on any probability space for all
`m ≠ 0`. -/
theorem hasZeroParisiFluctuation_const [IsProbabilityMeasure μ] {m : ℝ} (hm : m ≠ 0) (c : ℝ) :
    HasZeroParisiFluctuation μ m (fun _ ↦ c) := by
  rw [hasZeroParisiFluctuation_iff, parisiLogMoment_const hm, integral_const, probReal_univ,
    one_smul]

/-- Strict Jensen / replica-fluctuation inequality on the nontrivial two-spin space `Bool` under
the uniform probability measure: for symmetric Rademacher spin `b ↦ if b then 1 else -1` and any
`0 < m`, the linear expectation vanishes whereas `parisiLogMoment` equals
`m⁻¹ * Real.log (Real.cosh m) > 0`. -/
theorem integral_lt_parisiLogMoment_bool {m : ℝ} (hm : 0 < m) :
    (∫ b : Bool, (if b then (1 : ℝ) else -1) ∂uniformOn (Set.univ : Set Bool)) <
      parisiLogMoment (uniformOn (Set.univ : Set Bool)) m (fun b ↦ if b then 1 else -1) := by
  have hlin : (∫ b : Bool, (if b then (1 : ℝ) else -1) ∂uniformOn (Set.univ : Set Bool)) = 0 := by
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_bool, Fintype.sum_bool,
      smul_eq_mul]
    norm_num
  have hpar : parisiLogMoment (uniformOn (Set.univ : Set Bool)) m
      (fun b ↦ if b then (1 : ℝ) else -1) = m⁻¹ * Real.log (Real.cosh m) := by
    rw [parisiLogMoment_def, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_bool,
      Fintype.sum_bool, smul_eq_mul]
    simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_neg, Nat.cast_ofNat]
    congr 2; rw [Real.cosh_eq]; ring
  rw [hlin, hpar]
  exact mul_pos (inv_pos.mpr hm) (Real.log_pos (Real.one_lt_cosh.mpr hm.ne'))

/-- Negative witness for `HasZeroParisiFluctuation` on the nontrivial carrier `Bool`: the Rademacher
spin `b ↦ if b then 1 else -1` has strictly positive Parisi fluctuation for every `0 < m`. -/
theorem not_hasZeroParisiFluctuation_bool {m : ℝ} (hm : 0 < m) :
    ¬ HasZeroParisiFluctuation (uniformOn (Set.univ : Set Bool)) m
        (fun b ↦ if b then 1 else -1) := by
  rw [hasZeroParisiFluctuation_iff]
  exact (integral_lt_parisiLogMoment_bool hm).ne'

/-- Positive witness for `HasZeroParisiFluctuation` on the `[Nontrivial]` probability space `Bool`
equipped with `uniformOn Set.univ`. -/
theorem exists_hasZeroParisiFluctuation :
    ∃ X : Bool → ℝ, HasZeroParisiFluctuation (uniformOn (Set.univ : Set Bool)) 1 X :=
  ⟨fun _ ↦ 1, hasZeroParisiFluctuation_const one_ne_zero 1⟩

/-- Negative witness for `HasZeroParisiFluctuation` on the `[Nontrivial]` probability space `Bool`
equipped with `uniformOn Set.univ`. -/
theorem exists_not_hasZeroParisiFluctuation :
    ∃ X : Bool → ℝ, ¬ HasZeroParisiFluctuation (uniformOn (Set.univ : Set Bool)) 1 X :=
  ⟨fun b ↦ if b then 1 else -1, not_hasZeroParisiFluctuation_bool one_pos⟩

end ParisiOperator

end ProbabilityTheory
