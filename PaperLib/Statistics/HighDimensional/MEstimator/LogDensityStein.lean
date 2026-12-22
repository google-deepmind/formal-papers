module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.StrongLaw
public import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
public import TauCeti.MeasureTheory.Measure.PiWithDensity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Log-Density Measures, First-Order Stein Identities, and Score Concentration

This module develops unidimensional and product probability measures with smooth log-densities
$x \mapsto \exp(-\varphi(x))$ (`ProbabilityTheory.logDensityMeasure` and
`ProbabilityTheory.prodLogDensityMeasure`), proves rapid boundary vanishing of both
$\exp(-\varphi(x))$ and $|\varphi'(x)| \exp(-\varphi(x))$ as $|x| \to \infty$ under a uniform bound
$|\varphi''(x)| \le B$, derives the Fisher-information identity
$\int (\varphi')^2\,d\mu = \int \varphi''\,d\mu$ and unidimensional first-order and second-order
score integration-by-parts formulas (both for $C^1$ functions and for bounded Lipschitz functions
via shrinking-bump mollification), proves high-dimensional score norm concentration
$\mathbb{P}(\sum_{i=1}^n \varphi'(z_i)^2 \le n(B + 1)) \to 1$ via the strong law of large numbers
on `Measure.infinitePi`, and instantiates all hypotheses on the standard Gaussian potential
$\varphi(x) = x^2 / 2 + \log(2\pi) / 2$.

## Main declarations

- `ProbabilityTheory.logDensityMeasure`, `ProbabilityTheory.prodLogDensityMeasure`: unidimensional
  and product measures with coordinatewise density $\exp(-\varphi(x))$.
- `ProbabilityTheory.isProbabilityMeasure_logDensityMeasure_iff`,
  `ProbabilityTheory.integral_logDensityMeasure`,
  `ProbabilityTheory.integrable_logDensityMeasure_iff`: probability-measure, Bochner-integral, and
  integrability characterizations for `logDensityMeasure`.
- `ProbabilityTheory.tendsto_exp_neg_atTop_nhds_zero`,
  `ProbabilityTheory.tendsto_exp_neg_atBot_nhds_zero`,
  `ProbabilityTheory.tendsto_abs_deriv_mul_exp_neg_atTop_nhds_zero`,
  `ProbabilityTheory.tendsto_abs_deriv_mul_exp_neg_atBot_nhds_zero`: boundary decay at $\pm\infty$
  when $\varphi$ is $C^2$ with $|\varphi''| \le B$.
- `ProbabilityTheory.integrable_deriv_sq_logDensityMeasure`,
  `ProbabilityTheory.integral_deriv_sq_eq_integral_deriv_deriv_logDensityMeasure`,
  `ProbabilityTheory.integrable_deriv_logDensityMeasure`,
  `ProbabilityTheory.integral_deriv_logDensityMeasure_eq_zero`: square-integrability and zero mean
  of the score $\varphi'$ together with the Fisher-information identity
  $\int (\varphi')^2\,d\mu = \int \varphi''\,d\mu$.
- `ProbabilityTheory.integral_deriv_mul_eq_integral_deriv_logDensityMeasure_of_contDiff`,
  `ProbabilityTheory.integral_deriv_mul_eq_integral_deriv_logDensityMeasure_of_lipschitzWith`,
  `ProbabilityTheory.integral_deriv_sq_mul_eq_logDensityMeasure_of_contDiff`: first-order and
  second-order score integration-by-parts identities on `logDensityMeasure φ`.
- `ProbabilityTheory.tendsto_measureReal_sum_deriv_sq_le`: high-dimensional concentration of
  $\sum_{i=1}^n \varphi'(z_i)^2 \le n(B + 1)$ under `prodLogDensityMeasure n φ`.
- `ProbabilityTheory.stdGaussianRealPotential`,
  `ProbabilityTheory.logDensityMeasure_stdGaussianRealPotential`: standard Gaussian witness
  identifying `logDensityMeasure stdGaussianRealPotential = gaussianReal 0 1` with $B = 1$.

## References

* Pierre C. Bellec, Takuya Koriyama, *Error estimation and adaptive tuning for unregularized
  robust M-estimator*, arXiv:2312.13257 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ENNReal NNReal Topology ContDiff Convolution Real

namespace ProbabilityTheory

/-! ### 1. Log-density probability measures -/

/-- Unidimensional measure on `ℝ` with density $x \mapsto \exp(-\varphi(x))$ with respect to
Lebesgue measure. -/
noncomputable def logDensityMeasure (φ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))

theorem logDensityMeasure_def (φ : ℝ → ℝ) :
    logDensityMeasure φ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) :=
  rfl

@[simp]
theorem logDensityMeasure_apply (φ : ℝ → ℝ) (s : Set ℝ) :
    logDensityMeasure φ s = ∫⁻ x in s, ENNReal.ofReal (Real.exp (-φ x)) :=
  withDensity_apply' _ s

/-- `logDensityMeasure φ` is absolutely continuous with respect to Lebesgue measure on `ℝ`. -/
theorem logDensityMeasure_absolutelyContinuous (φ : ℝ → ℝ) :
    logDensityMeasure φ ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- For measurable `φ`, `logDensityMeasure φ` is a probability measure if and only if
$x \mapsto \exp(-\varphi(x))$ is Lebesgue-integrable with integral $1$. -/
theorem isProbabilityMeasure_logDensityMeasure_iff {φ : ℝ → ℝ} (hφ : Measurable φ) :
    IsProbabilityMeasure (logDensityMeasure φ) ↔
      Integrable (fun x ↦ Real.exp (-φ x)) ∧ ∫ x, Real.exp (-φ x) = 1 := by
  have hm : Measurable (fun x ↦ Real.exp (-φ x)) := by fun_prop
  have hnn : 0 ≤ᵐ[volume] fun x ↦ Real.exp (-φ x) :=
    Eventually.of_forall fun x ↦ Real.exp_nonneg _
  rw [isProbabilityMeasure_iff, logDensityMeasure_apply, Measure.restrict_univ]
  constructor
  · intro h1
    have hint : Integrable (fun x ↦ Real.exp (-φ x)) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      simp [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.exp_nonneg _), h1]
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable, h1, ENNReal.toReal_one]
  · rintro ⟨hint, hint1⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hint1, ENNReal.ofReal_one]

/-- If `logDensityMeasure φ` is a finite measure and `φ` is measurable, then $\exp(-\varphi)$ is
Lebesgue-integrable. -/
theorem integrable_exp_neg_of_isFiniteMeasure_logDensityMeasure {φ : ℝ → ℝ} (hφ : Measurable φ)
    [IsFiniteMeasure (logDensityMeasure φ)] :
    Integrable (fun x ↦ Real.exp (-φ x)) := by
  have hm : Measurable (fun x ↦ Real.exp (-φ x)) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have htop : logDensityMeasure φ univ < (∞ : ℝ≥0∞) := measure_lt_top _ _
  rw [logDensityMeasure_apply, Measure.restrict_univ] at htop
  simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.exp_nonneg _)] using htop

/-- If `logDensityMeasure φ` is a probability measure and `φ` is measurable, then
$\int \exp(-\varphi(x))\,dx = 1$. -/
theorem integral_exp_neg_of_isProbabilityMeasure_logDensityMeasure {φ : ℝ → ℝ} (hφ : Measurable φ)
    [hP : IsProbabilityMeasure (logDensityMeasure φ)] :
    ∫ x, Real.exp (-φ x) = 1 :=
  ((isProbabilityMeasure_logDensityMeasure_iff hφ).1 hP).2

/-- Integration against `logDensityMeasure φ` rewrites as Lebesgue integration with weight
$\exp(-\varphi(x))$. -/
theorem integral_logDensityMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} (hφ : Measurable φ) (g : ℝ → E) :
    ∫ x, g x ∂(logDensityMeasure φ) = ∫ x, Real.exp (-φ x) • g x := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) := by fun_prop
  rw [logDensityMeasure_def, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- Scalar integration against `logDensityMeasure φ`. -/
theorem integral_logDensityMeasure_real {φ : ℝ → ℝ} (hφ : Measurable φ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(logDensityMeasure φ) = ∫ x, g x * Real.exp (-φ x) := by
  rw [integral_logDensityMeasure hφ]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Integrability with respect to `logDensityMeasure φ` is equivalent to Lebesgue integrability of
$x \mapsto \exp(-\varphi(x)) \cdot g(x)$. -/
theorem integrable_logDensityMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} (hφ : Measurable φ) {g : ℝ → E} :
    Integrable g (logDensityMeasure φ) ↔ Integrable (fun x ↦ Real.exp (-φ x) • g x) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) := by fun_prop
  rw [logDensityMeasure_def, integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- Scalar integrability with respect to `logDensityMeasure φ`. -/
theorem integrable_logDensityMeasure_real_iff {φ : ℝ → ℝ} (hφ : Measurable φ) {g : ℝ → ℝ} :
    Integrable g (logDensityMeasure φ) ↔ Integrable (fun x ↦ g x * Real.exp (-φ x)) := by
  rw [integrable_logDensityMeasure_iff hφ]
  exact integrable_congr (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Product measure on `Fin n → ℝ` whose coordinates are independent with common marginal
`logDensityMeasure φ`. -/
noncomputable def prodLogDensityMeasure (n : ℕ) (φ : ℝ → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ logDensityMeasure φ)

theorem prodLogDensityMeasure_def (n : ℕ) (φ : ℝ → ℝ) :
    prodLogDensityMeasure n φ = Measure.pi (fun _ : Fin n ↦ logDensityMeasure φ) :=
  rfl

/-- `prodLogDensityMeasure n φ` is a probability measure whenever `logDensityMeasure φ` is. -/
instance instIsProbabilityMeasureProdLogDensityMeasure (n : ℕ) (φ : ℝ → ℝ)
    [IsProbabilityMeasure (logDensityMeasure φ)] :
    IsProbabilityMeasure (prodLogDensityMeasure n φ) := by
  rw [prodLogDensityMeasure_def]
  infer_instance

/-- If `logDensityMeasure φ` is $\sigma$-finite (in particular if it is a probability measure),
then `prodLogDensityMeasure n φ` is absolutely continuous with respect to Lebesgue measure on
`Fin n → ℝ`. -/
theorem prodLogDensityMeasure_absolutelyContinuous (n : ℕ) {φ : ℝ → ℝ}
    [SigmaFinite (logDensityMeasure φ)] :
    prodLogDensityMeasure n φ ≪ volume := by
  rw [prodLogDensityMeasure_def]
  exact Measure.AbsolutelyContinuous.pi fun _ ↦ logDensityMeasure_absolutelyContinuous φ

/-! ### 2. Decay at infinity, Fisher-information identity, and 1D integration by parts -/

/-- Mean-value bound on `deriv φ` when `|deriv (deriv φ)| ≤ B`. -/
private lemma abs_deriv_sub_deriv_le {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B) (x u : ℝ) :
    |deriv φ u - deriv φ x| ≤ B * |u - x| := by
  have hd2 : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hB_upper : ∀ z, deriv (deriv φ) z ≤ B := fun z ↦ (abs_le.1 (hB z)).2
  have hB_lower : ∀ z, -B ≤ deriv (deriv φ) z := fun z ↦ (abs_le.1 (hB z)).1
  rcases le_total x u with hxu | hux
  · have hup := image_sub_le_mul_sub_of_deriv_le hd2 hB_upper hxu
    have hlo := mul_sub_le_image_sub_of_le_deriv hd2 hB_lower hxu
    rw [abs_of_nonneg (sub_nonneg.2 hxu), abs_le]
    exact ⟨by linarith, hup⟩
  · have hup := image_sub_le_mul_sub_of_deriv_le hd2 hB_upper hux
    have hlo := mul_sub_le_image_sub_of_le_deriv hd2 hB_lower hux
    rw [abs_sub_comm u x, abs_of_nonneg (sub_nonneg.2 hux), abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Quadratic upper Taylor bound for a $C^2$ function with $|f''| \le B$:
$f(u) \le f(x) + f'(x)(u - x) + \frac{B}{2}(u - x)^2$. -/
private lemma le_add_deriv_mul_add_half_mul_sq {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B) (x u : ℝ) :
    φ u ≤ φ x + deriv φ x * (u - x) + B / 2 * (u - x) ^ 2 := by
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  let h : ℝ → ℝ := fun t ↦ φ t - φ x - deriv φ x * (t - x) - B / 2 * (t - x) ^ 2
  have hh_deriv : ∀ t, HasDerivAt h (deriv φ t - deriv φ x - B * (t - x)) t := fun t ↦ by
    have h1 := (hd1 t).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ deriv φ x * (s - x)) (deriv φ x * 1) t :=
      ((hasDerivAt_id t).sub_const x).const_mul (deriv φ x)
    have h3 : HasDerivAt (fun s ↦ B / 2 * (s - x) ^ 2) (B / 2 * (2 * (t - x) * 1)) t := by
      have hp : HasDerivAt (fun s ↦ (s - x) ^ 2) (2 * (t - x) ^ (2 - 1) * 1) t :=
        ((hasDerivAt_id t).sub_const x).pow 2
      simpa using hp.const_mul (B / 2)
    convert ((h1.sub_const (φ x)).sub h2).sub h3 using 1
    ring
  have hh_diff : Differentiable ℝ h := fun t ↦ (hh_deriv t).differentiableAt
  have hx0 : h x = 0 := by simp [h]
  rcases le_total x u with hxu | hux
  · have hle : ∀ t, x ≤ t → deriv h t ≤ 0 := fun t hxt ↦ by
      rw [(hh_deriv t).deriv]
      have habs := abs_deriv_sub_deriv_le hφ hB x t
      rw [abs_of_nonneg (sub_nonneg.2 hxt)] at habs
      linarith [(abs_le.1 habs).2]
    have hm := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Ici x)
      hh_diff.continuous.continuousOn hh_diff.differentiableOn
      (fun t ht ↦ hle t (interior_subset ht)) x self_mem_Ici u hxu hxu
    simp only [h, hx0] at hm
    linarith
  · have hge : ∀ t, t ≤ x → 0 ≤ deriv h t := fun t htx ↦ by
      rw [(hh_deriv t).deriv]
      have habs := abs_deriv_sub_deriv_le hφ hB x t
      rw [abs_sub_comm t x, abs_of_nonneg (sub_nonneg.2 htx)] at habs
      linarith [(abs_le.1 habs).1]
    have hm := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Iic x)
      hh_diff.continuous.continuousOn hh_diff.differentiableOn
      (fun t ht ↦ hge t (interior_subset ht)) u hux x self_mem_Iic hux
    simp only [h, hx0] at hm
    linarith

/-- Pointwise bound on $\exp(-\varphi(x))$ by tail integrals of $\exp(-\varphi)$ over unit
intervals $[x - 1, x]$ or $[x, x + 1]$. -/
private lemma exp_neg_le_mul_max_setIntegral {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    (hint : Integrable (fun x ↦ Real.exp (-φ x))) (x : ℝ) :
    Real.exp (-φ x) ≤ Real.exp (B / 2) *
      max (∫ u in Ioc (x - 1) x, Real.exp (-φ u)) (∫ u in Ioc x (x + 1), Real.exp (-φ u)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rcases le_or_gt 0 (deriv φ x) with hpos | hneg
  · have hsub : ∀ u ∈ Ioc (x - 1) x, Real.exp (-φ x - B / 2) ≤ Real.exp (-φ u) := by
      intro u hu
      apply Real.exp_le_exp.2
      have h1 := le_add_deriv_mul_add_half_mul_sq hφ hB x u
      have hu1 : u - x ≤ 0 := sub_nonpos.2 hu.2
      have hu2 : (u - x) ^ 2 ≤ 1 := by
        have : |u - x| ≤ 1 := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.2)]
          linarith [hu.1]
        nlinarith [abs_nonneg (u - x), sq_abs (u - x)]
      have hmul1 : deriv φ x * (u - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos hu1
      have hmul2 : B / 2 * (u - x) ^ 2 ≤ B / 2 := by nlinarith
      linarith
    have hint1 : Real.exp (-φ x - B / 2) ≤ ∫ u in Ioc (x - 1) x, Real.exp (-φ u) := by
      have hmeas : volume.real (Ioc (x - 1) x) = 1 := by
        simp [Real.volume_real_Ioc, sub_sub_cancel]
      calc Real.exp (-φ x - B / 2)
        _ = ∫ _ in Ioc (x - 1) x, Real.exp (-φ x - B / 2) := by simp [hmeas]
        _ ≤ ∫ u in Ioc (x - 1) x, Real.exp (-φ u) :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
            measurableSet_Ioc hsub
    have hexp : Real.exp (-φ x) = Real.exp (B / 2) * Real.exp (-φ x - B / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]
    exact mul_le_mul_of_nonneg_left (hint1.trans (le_max_left _ _)) (Real.exp_nonneg _)
  · have hsub : ∀ u ∈ Ioc x (x + 1), Real.exp (-φ x - B / 2) ≤ Real.exp (-φ u) := by
      intro u hu
      apply Real.exp_le_exp.2
      have h1 := le_add_deriv_mul_add_half_mul_sq hφ hB x u
      have hu1 : 0 ≤ u - x := sub_nonneg.2 hu.1.le
      have hu2 : (u - x) ^ 2 ≤ 1 := by
        have : |u - x| ≤ 1 := by
          rw [abs_of_nonneg hu1]
          linarith [hu.2]
        nlinarith [abs_nonneg (u - x), sq_abs (u - x)]
      have hmul1 : deriv φ x * (u - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hu1
      have hmul2 : B / 2 * (u - x) ^ 2 ≤ B / 2 := by nlinarith
      linarith
    have hint2 : Real.exp (-φ x - B / 2) ≤ ∫ u in Ioc x (x + 1), Real.exp (-φ u) := by
      have hmeas : volume.real (Ioc x (x + 1)) = 1 := by simp [Real.volume_real_Ioc]
      calc Real.exp (-φ x - B / 2)
        _ = ∫ _ in Ioc x (x + 1), Real.exp (-φ x - B / 2) := by simp [hmeas]
        _ ≤ ∫ u in Ioc x (x + 1), Real.exp (-φ u) :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
            measurableSet_Ioc hsub
    have hexp : Real.exp (-φ x) = Real.exp (B / 2) * Real.exp (-φ x - B / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]
    exact mul_le_mul_of_nonneg_left (hint2.trans (le_max_right _ _)) (Real.exp_nonneg _)

/-- For $C^2$ `φ` with bounded second derivative and finite `logDensityMeasure φ`, the density
$\exp(-\varphi(x))$ vanishes as $x \to +\infty$. -/
theorem tendsto_exp_neg_atTop_nhds_zero {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsFiniteMeasure (logDensityMeasure φ)] :
    Tendsto (fun x ↦ Real.exp (-φ x)) atTop (𝓝 0) := by
  have hint := integrable_exp_neg_of_isFiniteMeasure_logDensityMeasure hφ.continuous.measurable
  have h1 : Tendsto (fun x ↦ ∫ u in Ioi (x - 1), Real.exp (-φ u)) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (tendsto_id.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun x ↦ ∫ u in Ioi x, Real.exp (-φ u)) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hmax : Tendsto (fun x ↦ Real.exp (B / 2) *
      max (∫ u in Ioi (x - 1), Real.exp (-φ u)) (∫ u in Ioi x, Real.exp (-φ u))) atTop (𝓝 0) := by
    simpa using (h1.max h2).const_mul (Real.exp (B / 2))
  refine squeeze_zero (fun _ ↦ Real.exp_nonneg _) (fun x ↦ ?_) hmax
  refine (exp_neg_le_mul_max_setIntegral hφ hB hint x).trans ?_
  refine mul_le_mul_of_nonneg_left (max_le_max ?_ ?_) (Real.exp_nonneg _)
  · exact setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) Ioc_subset_Ioi_self.eventuallySubset
  · exact setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) Ioc_subset_Ioi_self.eventuallySubset

/-- For $C^2$ `φ` with bounded second derivative and finite `logDensityMeasure φ`, the density
$\exp(-\varphi(x))$ vanishes as $x \to -\infty$. -/
theorem tendsto_exp_neg_atBot_nhds_zero {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsFiniteMeasure (logDensityMeasure φ)] :
    Tendsto (fun x ↦ Real.exp (-φ x)) atBot (𝓝 0) := by
  have hint := integrable_exp_neg_of_isFiniteMeasure_logDensityMeasure hφ.continuous.measurable
  have h1 : Tendsto (fun x ↦ ∫ u in Iic x, Real.exp (-φ u)) atBot (𝓝 0) :=
    tendsto_integral_Iic_zero tendsto_id
  have h2 : Tendsto (fun x ↦ ∫ u in Iic (x + 1), Real.exp (-φ u)) atBot (𝓝 0) :=
    tendsto_integral_Iic_zero (tendsto_id.atBot_add tendsto_const_nhds)
  have hmax : Tendsto (fun x ↦ Real.exp (B / 2) *
      max (∫ u in Iic x, Real.exp (-φ u)) (∫ u in Iic (x + 1), Real.exp (-φ u))) atBot (𝓝 0) := by
    simpa using (h1.max h2).const_mul (Real.exp (B / 2))
  refine squeeze_zero (fun _ ↦ Real.exp_nonneg _) (fun x ↦ ?_) hmax
  refine (exp_neg_le_mul_max_setIntegral hφ hB hint x).trans ?_
  refine mul_le_mul_of_nonneg_left (max_le_max ?_ ?_) (Real.exp_nonneg _)
  · exact setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) Ioc_subset_Iic_self.eventuallySubset
  · exact setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) Ioc_subset_Iic_self.eventuallySubset

/-- Pointwise bound on $|\varphi'(x)| \exp(-\varphi(x))$ by unit-interval integrals of
$\exp(-\varphi)$. -/
private lemma abs_deriv_mul_exp_neg_le_setIntegral {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    (hint : Integrable (fun x ↦ Real.exp (-φ x))) (x : ℝ) :
    |deriv φ x| * Real.exp (-φ x) ≤ 8 * (|B| + 1) *
      max (∫ u in Ioc (x - 1) x, Real.exp (-φ u)) (∫ u in Ioc x (x + 1), Real.exp (-φ u)) := by
  set B₁ : ℝ := |B| + 1
  have hB₁_pos : 0 < B₁ := by positivity
  have hBB₁ : B ≤ B₁ := (le_abs_self B).trans (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set s : ℝ := |deriv φ x|
  by_cases hs0 : s = 0
  · rw [hs0, zero_mul]
    have hnn1 : 0 ≤ ∫ u in Ioc (x - 1) x, Real.exp (-φ u) :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.exp_nonneg _
    exact mul_nonneg (by positivity) (hnn1.trans (le_max_left _ _))
  have hs_pos : 0 < s := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hs0)
  set t : ℝ := min 1 (s / (2 * B₁))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hs_pos (by positivity))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_div : t ≤ s / (2 * B₁) := min_le_right _ _
  have hBt : B * t ≤ s / 2 := by
    have h1 : B₁ * t ≤ s / 2 := by
      have := mul_le_mul_of_nonneg_left ht_le_div hB₁_pos.le
      have hring : B₁ * (s / (2 * B₁)) = s / 2 := by field_simp
      linarith
    have h2 : B * t ≤ B₁ * t := mul_le_mul_of_nonneg_right hBB₁ ht_pos.le
    linarith
  have hs_elem : s * Real.exp (-φ x) ≤
      8 * B₁ * ((t / 2) * ((1 + s * t / 4) * Real.exp (-φ x))) := by
    rcases le_total 1 (s / (2 * B₁)) with h1 | h1
    · have ht1 : t = 1 := min_eq_left h1
      rw [ht1]
      have hB1_ge : 1 ≤ B₁ := by dsimp [B₁]; linarith [abs_nonneg B]
      have : s ≤ 8 * B₁ * ((1 / 2) * (1 + s * 1 / 4)) := by nlinarith
      calc s * Real.exp (-φ x)
        _ ≤ 8 * B₁ * ((1 / 2) * (1 + s * 1 / 4)) * Real.exp (-φ x) :=
          mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)
        _ = 8 * B₁ * ((1 / 2) * ((1 + s * 1 / 4) * Real.exp (-φ x))) := by ring
    · have ht2 : t = s / (2 * B₁) := min_eq_right h1
      have h8t : 8 * B₁ * (t / 2) = 2 * s := by rw [ht2]; field_simp; ring
      have hst : 0 ≤ s * t / 4 := by positivity
      calc s * Real.exp (-φ x)
        _ ≤ (2 * s * (1 + s * t / 4)) * Real.exp (-φ x) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          nlinarith
        _ = 8 * B₁ * ((t / 2) * ((1 + s * t / 4) * Real.exp (-φ x))) := by
          rw [← h8t]; ring
  suffices hmain : (t / 2) * ((1 + s * t / 4) * Real.exp (-φ x)) ≤
      max (∫ u in Ioc (x - 1) x, Real.exp (-φ u)) (∫ u in Ioc x (x + 1), Real.exp (-φ u)) by
    exact hs_elem.trans (mul_le_mul_of_nonneg_left hmain (by positivity))
  rcases le_or_gt 0 (deriv φ x) with hpos | hneg
  · have hs_eq : s = deriv φ x := abs_of_nonneg hpos
    have hsub : ∀ u ∈ Ioc (x - t) (x - t / 2),
        (1 + s * t / 4) * Real.exp (-φ x) ≤ Real.exp (-φ u) := by
      intro u hu
      have hux_ge : t / 2 ≤ x - u := by linarith [hu.2]
      have hux_le : x - u ≤ t := by linarith [hu.1]
      have htaylor := le_add_deriv_mul_add_half_mul_sq hφ hB x u
      have hsq : (u - x) ^ 2 ≤ t * (x - u) := by
        have : (u - x) ^ 2 = (x - u) * (x - u) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hux_le (by linarith)
      have hBsq : B / 2 * (u - x) ^ 2 ≤ (B * t / 2) * (x - u) := by
        calc B / 2 * (u - x) ^ 2 ≤ B / 2 * (t * (x - u)) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (B * t / 2) * (x - u) := by ring
      have hexp_arg : s * t / 4 + (-φ x) ≤ -φ u := by
        rw [← hs_eq] at htaylor
        nlinarith
      calc (1 + s * t / 4) * Real.exp (-φ x)
        _ ≤ Real.exp (s * t / 4) * Real.exp (-φ x) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          linarith [Real.add_one_le_exp (s * t / 4)]
        _ = Real.exp (s * t / 4 + (-φ x)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-φ u) := Real.exp_le_exp.2 hexp_arg
    have hmeas : volume.real (Ioc (x - t) (x - t / 2)) = t / 2 := by
      rw [Real.volume_real_Ioc, max_eq_left (by linarith)]
      ring
    have hint_sub : (t / 2) * ((1 + s * t / 4) * Real.exp (-φ x)) ≤
        ∫ u in Ioc (x - t) (x - t / 2), Real.exp (-φ u) := by
      calc (t / 2) * ((1 + s * t / 4) * Real.exp (-φ x))
        _ = ∫ _ in Ioc (x - t) (x - t / 2), (1 + s * t / 4) * Real.exp (-φ x) := by
          simp [hmeas]
        _ ≤ ∫ u in Ioc (x - t) (x - t / 2), Real.exp (-φ u) :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
            measurableSet_Ioc hsub
    have hIoc_sub : Ioc (x - t) (x - t / 2) ⊆ Ioc (x - 1) x :=
      Ioc_subset_Ioc (by linarith) (by linarith)
    exact (hint_sub.trans (setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) hIoc_sub.eventuallySubset)).trans
      (le_max_left _ _)
  · have hs_eq : s = -deriv φ x := abs_of_neg hneg
    have hsub : ∀ u ∈ Ioc (x + t / 2) (x + t),
        (1 + s * t / 4) * Real.exp (-φ x) ≤ Real.exp (-φ u) := by
      intro u hu
      have hux_ge : t / 2 ≤ u - x := by linarith [hu.1]
      have hux_le : u - x ≤ t := by linarith [hu.2]
      have htaylor := le_add_deriv_mul_add_half_mul_sq hφ hB x u
      have hsq : (u - x) ^ 2 ≤ t * (u - x) := by
        have : (u - x) ^ 2 = (u - x) * (u - x) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hux_le (by linarith)
      have hBsq : B / 2 * (u - x) ^ 2 ≤ (B * t / 2) * (u - x) := by
        calc B / 2 * (u - x) ^ 2 ≤ B / 2 * (t * (u - x)) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (B * t / 2) * (u - x) := by ring
      have hexp_arg : s * t / 4 + (-φ x) ≤ -φ u := by
        have hderiv_eq : deriv φ x = -s := by linarith
        rw [hderiv_eq] at htaylor
        nlinarith
      calc (1 + s * t / 4) * Real.exp (-φ x)
        _ ≤ Real.exp (s * t / 4) * Real.exp (-φ x) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          linarith [Real.add_one_le_exp (s * t / 4)]
        _ = Real.exp (s * t / 4 + (-φ x)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-φ u) := Real.exp_le_exp.2 hexp_arg
    have hmeas : volume.real (Ioc (x + t / 2) (x + t)) = t / 2 := by
      rw [Real.volume_real_Ioc, max_eq_left (by linarith)]
      ring
    have hint_sub : (t / 2) * ((1 + s * t / 4) * Real.exp (-φ x)) ≤
        ∫ u in Ioc (x + t / 2) (x + t), Real.exp (-φ u) := by
      calc (t / 2) * ((1 + s * t / 4) * Real.exp (-φ x))
        _ = ∫ _ in Ioc (x + t / 2) (x + t), (1 + s * t / 4) * Real.exp (-φ x) := by
          simp [hmeas]
        _ ≤ ∫ u in Ioc (x + t / 2) (x + t), Real.exp (-φ u) :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
            measurableSet_Ioc hsub
    have hIoc_sub : Ioc (x + t / 2) (x + t) ⊆ Ioc x (x + 1) :=
      Ioc_subset_Ioc (by linarith) (by linarith)
    exact (hint_sub.trans (setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) hIoc_sub.eventuallySubset)).trans
      (le_max_right _ _)

/-- For $C^2$ `φ` with bounded second derivative and finite `logDensityMeasure φ`, the product
$|\varphi'(x)| \exp(-\varphi(x))$ vanishes as $x \to +\infty$. -/
theorem tendsto_abs_deriv_mul_exp_neg_atTop_nhds_zero {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsFiniteMeasure (logDensityMeasure φ)] :
    Tendsto (fun x ↦ |deriv φ x| * Real.exp (-φ x)) atTop (𝓝 0) := by
  have hint := integrable_exp_neg_of_isFiniteMeasure_logDensityMeasure hφ.continuous.measurable
  have h1 : Tendsto (fun x ↦ ∫ u in Ioi (x - 1), Real.exp (-φ u)) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (tendsto_id.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun x ↦ ∫ u in Ioi x, Real.exp (-φ u)) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hmax : Tendsto (fun x ↦ 8 * (|B| + 1) *
      max (∫ u in Ioi (x - 1), Real.exp (-φ u)) (∫ u in Ioi x, Real.exp (-φ u))) atTop (𝓝 0) := by
    simpa using (h1.max h2).const_mul (8 * (|B| + 1))
  refine squeeze_zero (fun _ ↦ by positivity) (fun x ↦ ?_) hmax
  refine (abs_deriv_mul_exp_neg_le_setIntegral hφ hB hint x).trans ?_
  refine mul_le_mul_of_nonneg_left (max_le_max ?_ ?_) (by positivity)
  · exact setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) Ioc_subset_Ioi_self.eventuallySubset
  · exact setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) Ioc_subset_Ioi_self.eventuallySubset

/-- For $C^2$ `φ` with bounded second derivative and finite `logDensityMeasure φ`, the product
$|\varphi'(x)| \exp(-\varphi(x))$ vanishes as $x \to -\infty$. -/
theorem tendsto_abs_deriv_mul_exp_neg_atBot_nhds_zero {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsFiniteMeasure (logDensityMeasure φ)] :
    Tendsto (fun x ↦ |deriv φ x| * Real.exp (-φ x)) atBot (𝓝 0) := by
  have hint := integrable_exp_neg_of_isFiniteMeasure_logDensityMeasure hφ.continuous.measurable
  have h1 : Tendsto (fun x ↦ ∫ u in Iic x, Real.exp (-φ u)) atBot (𝓝 0) :=
    tendsto_integral_Iic_zero tendsto_id
  have h2 : Tendsto (fun x ↦ ∫ u in Iic (x + 1), Real.exp (-φ u)) atBot (𝓝 0) :=
    tendsto_integral_Iic_zero (tendsto_id.atBot_add tendsto_const_nhds)
  have hmax : Tendsto (fun x ↦ 8 * (|B| + 1) *
      max (∫ u in Iic x, Real.exp (-φ u)) (∫ u in Iic (x + 1), Real.exp (-φ u))) atBot (𝓝 0) := by
    simpa using (h1.max h2).const_mul (8 * (|B| + 1))
  refine squeeze_zero (fun _ ↦ by positivity) (fun x ↦ ?_) hmax
  refine (abs_deriv_mul_exp_neg_le_setIntegral hφ hB hint x).trans ?_
  refine mul_le_mul_of_nonneg_left (max_le_max ?_ ?_) (by positivity)
  · exact setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) Ioc_subset_Iic_self.eventuallySubset
  · exact setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) Ioc_subset_Iic_self.eventuallySubset

/-- HasDerivAt for $x \mapsto \exp(-\varphi(x))$. -/
private lemma hasDerivAt_exp_neg {φ : ℝ → ℝ} (hd : Differentiable ℝ φ) (x : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (-φ u)) (-deriv φ x * Real.exp (-φ x)) x := by
  simpa [mul_comm] using ((hd x).hasDerivAt.neg).exp

/-- Square-integrability of the score $\varphi'$ under `logDensityMeasure φ` when $\varphi$ is
$C^2$ with bounded second derivative. -/
theorem integrable_deriv_sq_logDensityMeasure {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsFiniteMeasure (logDensityMeasure φ)] :
    Integrable (fun x ↦ deriv φ x ^ 2) (logDensityMeasure φ) := by
  rw [integrable_logDensityMeasure_real_iff hφ.continuous.measurable]
  have hint_exp := integrable_exp_neg_of_isFiniteMeasure_logDensityMeasure hφ.continuous.measurable
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hc_d2 : Continuous (deriv (deriv φ)) :=
    (hφ.deriv' : ContDiff ℝ (1 : ℕ) (deriv φ)).continuous_deriv le_rfl
  have hint_d2 : Integrable (fun x ↦ deriv (deriv φ) x * Real.exp (-φ x)) := by
    refine (hint_exp.const_mul (|B|)).mono'
      (hc_d2.mul (Real.continuous_exp.comp hφ.continuous.neg)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((hB x).trans (le_abs_self B)) (Real.exp_nonneg _)
  let F : ℝ → ℝ := fun x ↦ deriv φ x * Real.exp (-φ x)
  have hF_deriv : ∀ x, HasDerivAt F
      ((deriv (deriv φ) x - deriv φ x ^ 2) * Real.exp (-φ x)) x := fun x ↦ by
    convert (hd2 x).hasDerivAt.mul (hasDerivAt_exp_neg hd1 x) using 1
    ring
  have hF_top : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm (fun x ↦ by simp [F])
      (tendsto_abs_deriv_mul_exp_neg_atTop_nhds_zero hφ hB)
  have hF_bot : Tendsto F atBot (𝓝 0) :=
    squeeze_zero_norm (fun x ↦ by simp [F])
      (tendsto_abs_deriv_mul_exp_neg_atBot_nhds_zero hφ hB)
  have hcont_integrand : Continuous (fun x ↦ deriv φ x ^ 2 * Real.exp (-φ x)) := by
    have hc1 : Continuous (deriv φ) := hd2.continuous
    fun_prop
  have hloc : ∀ R : ℕ, IntegrableOn (fun x ↦ deriv φ x ^ 2 * Real.exp (-φ x))
      (Ioc (-(R : ℝ)) (R : ℝ)) := fun _ ↦ hcont_integrand.integrableOn_Ioc
  have hftc : ∀ R : ℕ, ∫ x in (-(R : ℝ))..(R : ℝ), deriv φ x ^ 2 * Real.exp (-φ x) =
      (∫ x in (-(R : ℝ))..(R : ℝ), deriv (deriv φ) x * Real.exp (-φ x)) -
        (F (R : ℝ) - F (-(R : ℝ))) := fun R ↦ by
    have hdiff_int : IntervalIntegrable
        (fun x ↦ (deriv (deriv φ) x - deriv φ x ^ 2) * Real.exp (-φ x))
        volume (-(R : ℝ)) (R : ℝ) := by
      refine Continuous.intervalIntegrable ?_ _ _
      have hc1 : Continuous (deriv φ) := hd2.continuous
      fun_prop
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x) hdiff_int
    have hsub_eq : (fun x ↦ (deriv (deriv φ) x - deriv φ x ^ 2) * Real.exp (-φ x)) =
        (fun x ↦ deriv (deriv φ) x * Real.exp (-φ x) - deriv φ x ^ 2 * Real.exp (-φ x)) := by
      ext x; ring
    rw [hsub_eq, intervalIntegral.integral_sub
      hint_d2.intervalIntegrable (hcont_integrand.intervalIntegrable _ _)] at h1
    linarith
  have htend_R : Tendsto (fun R : ℕ ↦ (R : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htend_negR : Tendsto (fun R : ℕ ↦ -(R : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp htend_R
  have hlim : Tendsto (fun R : ℕ ↦ ∫ x in (-(R : ℝ))..(R : ℝ),
      ‖deriv φ x ^ 2 * Real.exp (-φ x)‖) atTop
      (𝓝 (∫ x, deriv (deriv φ) x * Real.exp (-φ x))) := by
    have heq : ∀ R : ℕ, (∫ x in (-(R : ℝ))..(R : ℝ), ‖deriv φ x ^ 2 * Real.exp (-φ x)‖) =
        (∫ x in (-(R : ℝ))..(R : ℝ), deriv (deriv φ) x * Real.exp (-φ x)) -
          (F (R : ℝ) - F (-(R : ℝ))) := fun R ↦ by
      rw [← hftc R]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    simp_rw [heq]
    have ht1 := intervalIntegral_tendsto_integral hint_d2 htend_negR htend_R
    have ht2 : Tendsto (fun R : ℕ ↦ F (R : ℝ) - F (-(R : ℝ))) atTop (𝓝 (0 - 0)) :=
      (hF_top.comp htend_R).sub (hF_bot.comp htend_negR)
    simpa using ht1.sub ht2
  exact integrable_of_intervalIntegral_norm_tendsto
    (∫ x, deriv (deriv φ) x * Real.exp (-φ x)) hloc htend_negR htend_R hlim

/-- **Fisher-information identity**: under `logDensityMeasure φ` with $C^2$ potential $\varphi$
and bounded $\varphi''$, $\int (\varphi')^2\,d\mu = \int \varphi''\,d\mu$. -/
theorem integral_deriv_sq_eq_integral_deriv_deriv_logDensityMeasure {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsFiniteMeasure (logDensityMeasure φ)] :
    ∫ x, deriv φ x ^ 2 ∂(logDensityMeasure φ) =
      ∫ x, deriv (deriv φ) x ∂(logDensityMeasure φ) := by
  have hm := hφ.continuous.measurable
  have hint_sq := (integrable_logDensityMeasure_real_iff hm).1
    (integrable_deriv_sq_logDensityMeasure hφ hB)
  have hint_exp := integrable_exp_neg_of_isFiniteMeasure_logDensityMeasure hm
  have hc_d2 : Continuous (deriv (deriv φ)) :=
    (hφ.deriv' : ContDiff ℝ (1 : ℕ) (deriv φ)).continuous_deriv le_rfl
  have hint_d2 : Integrable (fun x ↦ deriv (deriv φ) x * Real.exp (-φ x)) := by
    refine (hint_exp.const_mul (|B|)).mono'
      (hc_d2.mul (Real.continuous_exp.comp hφ.continuous.neg)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((hB x).trans (le_abs_self B)) (Real.exp_nonneg _)
  rw [integral_logDensityMeasure_real hm, integral_logDensityMeasure_real hm]
  let F : ℝ → ℝ := fun x ↦ deriv φ x * Real.exp (-φ x)
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hF_deriv : ∀ x, HasDerivAt F
      (deriv (deriv φ) x * Real.exp (-φ x) - deriv φ x ^ 2 * Real.exp (-φ x)) x := fun x ↦ by
    convert (hd2 x).hasDerivAt.mul (hasDerivAt_exp_neg hd1 x) using 1
    ring
  have hF_top : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm (fun x ↦ by simp [F])
      (tendsto_abs_deriv_mul_exp_neg_atTop_nhds_zero hφ hB)
  have hF_bot : Tendsto F atBot (𝓝 0) :=
    squeeze_zero_norm (fun x ↦ by simp [F])
      (tendsto_abs_deriv_mul_exp_neg_atBot_nhds_zero hφ hB)
  have hzero := integral_of_hasDerivAt_of_tendsto hF_deriv (hint_d2.sub hint_sq) hF_bot hF_top
  rw [integral_sub hint_d2 hint_sq, sub_zero] at hzero
  linarith

/-- Under `IsProbabilityMeasure (logDensityMeasure φ)` and $|\varphi''(x)| \le B$, the Fisher
information satisfies $\int (\varphi')^2\,d\mu \le B$. -/
theorem integral_deriv_sq_le_of_abs_deriv_deriv_le {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)] :
    ∫ x, deriv φ x ^ 2 ∂(logDensityMeasure φ) ≤ B := by
  rw [integral_deriv_sq_eq_integral_deriv_deriv_logDensityMeasure hφ hB]
  have hc_d2 : Continuous (deriv (deriv φ)) :=
    (hφ.deriv' : ContDiff ℝ (1 : ℕ) (deriv φ)).continuous_deriv le_rfl
  have hint : Integrable (deriv (deriv φ)) (logDensityMeasure φ) :=
    Integrable.of_bound hc_d2.aestronglyMeasurable B
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hB x)
  calc ∫ x, deriv (deriv φ) x ∂(logDensityMeasure φ)
    _ ≤ ∫ _, B ∂(logDensityMeasure φ) :=
      integral_mono hint (integrable_const B) fun x ↦ (abs_le.1 (hB x)).2
    _ = B := by simp

/-- Integrability of the score $\varphi'$ under a finite `logDensityMeasure φ`. -/
theorem integrable_deriv_logDensityMeasure {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsFiniteMeasure (logDensityMeasure φ)] :
    Integrable (deriv φ) (logDensityMeasure φ) := by
  have hint_sq := integrable_deriv_sq_logDensityMeasure hφ hB
  have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (logDensityMeasure φ) := integrable_const 1
  refine (hint_sq.add hconst).mono' hφ.differentiable_deriv_two.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have hnn : 0 ≤ (|deriv φ x| - 1) ^ 2 := sq_nonneg _
  have hsq : |deriv φ x| ^ 2 = deriv φ x ^ 2 := sq_abs _
  nlinarith

/-- Zero-mean property of the score: $\int \varphi'(x)\,d\mu(x) = 0$. -/
theorem integral_deriv_logDensityMeasure_eq_zero {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsFiniteMeasure (logDensityMeasure φ)] :
    ∫ x, deriv φ x ∂(logDensityMeasure φ) = 0 := by
  have hm := hφ.continuous.measurable
  have hint := (integrable_logDensityMeasure_real_iff hm).1
    (integrable_deriv_logDensityMeasure hφ hB)
  rw [integral_logDensityMeasure_real hm]
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hderiv : ∀ x, HasDerivAt (fun u ↦ -Real.exp (-φ u))
      (deriv φ x * Real.exp (-φ x)) x := fun x ↦ by
    convert (hasDerivAt_exp_neg hd1 x).neg using 1
    ring
  have htop : Tendsto (fun u ↦ -Real.exp (-φ u)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero hφ hB).neg
  have hbot : Tendsto (fun u ↦ -Real.exp (-φ u)) atBot (𝓝 0) := by
    simpa using (tendsto_exp_neg_atBot_nhds_zero hφ hB).neg
  simpa using integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop

/-- **Unidimensional first-order Stein integration by parts** for $C^1$ functions with bounded
values and bounded derivative:
$\int \varphi'(x) g(x)\,d\mu(x) = \int g'(x)\,d\mu(x)$. -/
theorem integral_deriv_mul_eq_integral_deriv_logDensityMeasure_of_contDiff
    {φ g : ℝ → ℝ} {B M L : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsFiniteMeasure (logDensityMeasure φ)]
    (hg : ContDiff ℝ 1 g) (hgM : ∀ x, |g x| ≤ M) (hgL : ∀ x, |deriv g x| ≤ L) :
    ∫ x, deriv φ x * g x ∂(logDensityMeasure φ) =
      ∫ x, deriv g x ∂(logDensityMeasure φ) := by
  have hm := hφ.continuous.measurable
  have hint_exp := integrable_exp_neg_of_isFiniteMeasure_logDensityMeasure hm
  have hint_φ' := (integrable_logDensityMeasure_real_iff hm).1
    (integrable_deriv_logDensityMeasure hφ hB)
  have hint_lhs : Integrable (fun x ↦ deriv φ x * g x * Real.exp (-φ x)) := by
    refine (hint_φ'.norm.const_mul (|M|)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · have hc1 : Continuous (deriv φ) := hφ.differentiable_deriv_two.continuous
      have hc2 : Continuous g := hg.continuous
      fun_prop
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.exp_nonneg _)]
      have hM' : |g x| ≤ |M| := (hgM x).trans (le_abs_self M)
      calc |deriv φ x| * |g x| * Real.exp (-φ x)
        _ ≤ |deriv φ x| * |M| * Real.exp (-φ x) := by gcongr
        _ = |M| * (|deriv φ x| * Real.exp (-φ x)) := by ring
  have hint_rhs : Integrable (fun x ↦ deriv g x * Real.exp (-φ x)) := by
    refine (hint_exp.const_mul (|L|)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · have hc1 : Continuous (deriv g) := hg.continuous_deriv le_rfl
      fun_prop
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_right ((hgL x).trans (le_abs_self L)) (Real.exp_nonneg _)
  rw [integral_logDensityMeasure_real hm, integral_logDensityMeasure_real hm]
  let F : ℝ → ℝ := fun x ↦ g x * Real.exp (-φ x)
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hdg : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hF_deriv : ∀ x, HasDerivAt F
      (deriv g x * Real.exp (-φ x) - deriv φ x * g x * Real.exp (-φ x)) x := fun x ↦ by
    convert (hdg x).hasDerivAt.mul (hasDerivAt_exp_neg hdφ x) using 1
    ring
  have hF_bound : ∀ x, ‖F x‖ ≤ |M| * Real.exp (-φ x) := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((hgM x).trans (le_abs_self M)) (Real.exp_nonneg _)
  have hF_top : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm hF_bound <| by
      simpa using (tendsto_exp_neg_atTop_nhds_zero hφ hB).const_mul |M|
  have hF_bot : Tendsto F atBot (𝓝 0) :=
    squeeze_zero_norm hF_bound <| by
      simpa using (tendsto_exp_neg_atBot_nhds_zero hφ hB).const_mul |M|
  have hzero := integral_of_hasDerivAt_of_tendsto hF_deriv (hint_rhs.sub hint_lhs) hF_bot hF_top
  rw [integral_sub hint_rhs hint_lhs, sub_zero] at hzero
  linarith

/-- **Unidimensional first-order Stein integration by parts** for bounded Lipschitz functions:
$\int \varphi'(x) g(x)\,d\mu(x) = \int g'(x)\,d\mu(x)$. -/
theorem integral_deriv_mul_eq_integral_deriv_logDensityMeasure_of_lipschitzWith
    {φ g : ℝ → ℝ} {B M : ℝ} {L : ℝ≥0}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsFiniteMeasure (logDensityMeasure φ)]
    (hgM : ∀ x, |g x| ≤ M) (hgL : LipschitzWith L g) :
    ∫ x, deriv φ x * g x ∂(logDensityMeasure φ) =
      ∫ x, deriv g x ∂(logDensityMeasure φ) := by
  have hm := hφ.continuous.measurable
  have hint_exp := integrable_exp_neg_of_isFiniteMeasure_logDensityMeasure hm
  have hint_φ' := (integrable_logDensityMeasure_real_iff hm).1
    (integrable_deriv_logDensityMeasure hφ hB)
  let ρ : ℕ → ContDiffBump (0 : ℝ) := ContDiffBump.shrinking one_pos
  have hρ_out : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hρ_ratio : ∀ᶠ k in atTop, (ρ k).rOut ≤ 2 * (ρ k).rIn :=
    Eventually.of_forall fun k ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos k).le
  let g_seq : ℕ → ℝ → ℝ := fun k ↦ (ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] g
  have hg_smooth : ∀ k, ContDiff ℝ 1 (g_seq k) := fun k ↦
    (((ρ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ k).contDiff_normed hgL.continuous.locallyIntegrable : ContDiff ℝ ∞ (g_seq k)).of_le
      (by simp))
  have hg_seq_M : ∀ k x, |g_seq k x| ≤ M := fun k x ↦ by
    have hmem := (ρ k).normed_convolution_mem_Icc (μ := volume) hgL.continuous.locallyIntegrable
      (Eventually.of_forall fun y ↦ abs_le.1 (hgM y)) x
    exact abs_le.2 hmem
  have hg_seq_L : ∀ k x, |deriv (g_seq k) x| ≤ L := fun k x ↦ by
    rw [← Real.norm_eq_abs, ← fderiv_apply_one_eq_deriv]
    simpa using hgL.norm_fderiv_normed_convolution_apply_le (μ := volume) (ρ k) x 1
  have h_id : ∀ k, ∫ x, deriv φ x * g_seq k x ∂(logDensityMeasure φ) =
      ∫ x, deriv (g_seq k) x ∂(logDensityMeasure φ) := fun k ↦
    integral_deriv_mul_eq_integral_deriv_logDensityMeasure_of_contDiff
      hφ hB (hg_smooth k) (hg_seq_M k) (hg_seq_L k)
  have hw_lhs : Integrable (fun x ↦ deriv φ x * Real.exp (-φ x)) volume := hint_φ'
  have hlhs_tendsto : Tendsto
      (fun k ↦ ∫ x, deriv φ x * g_seq k x ∂(logDensityMeasure φ)) atTop
      (𝓝 (∫ x, deriv φ x * g x ∂(logDensityMeasure φ))) := by
    have hconv := ContDiffBump.tendsto_integral_normed_convolution_smul
      hgL.uniformContinuous hρ_out hw_lhs
    simp_rw [integral_logDensityMeasure_real hm, smul_eq_mul] at hconv ⊢
    convert hconv using 2 with k
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); ring
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); ring
  have hrhs_tendsto : Tendsto
      (fun k ↦ ∫ x, deriv (g_seq k) x ∂(logDensityMeasure φ)) atTop
      (𝓝 (∫ x, deriv g x ∂(logDensityMeasure φ))) := by
    have hconv := hgL.tendsto_integral_fderiv_normed_convolution_apply_smul
      hρ_out hρ_ratio (1 : ℝ) hint_exp
    simp_rw [integral_logDensityMeasure_real hm]
    have h1 : ∀ k, (∫ x, deriv (g_seq k) x * Real.exp (-φ x)) =
        ∫ x, fderiv ℝ (g_seq k) x 1 • Real.exp (-φ x) := fun k ↦ by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [fderiv_apply_one_eq_deriv, smul_eq_mul]
    have h2 : (∫ x, lineDeriv ℝ g x 1 • Real.exp (-φ x)) =
        ∫ x, deriv g x * Real.exp (-φ x) := by
      refine integral_congr_ae ?_
      filter_upwards [LipschitzWith.ae_differentiableAt (μ := volume) hgL] with x hx
      rw [hx.lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv, smul_eq_mul]
    simp_rw [h1]
    rwa [h2] at hconv
  exact tendsto_nhds_unique (hlhs_tendsto.congr h_id) hrhs_tendsto

/-- **Unidimensional second-order score integration by parts**:
$\int (\varphi'(x))^2 g(x)\,d\mu(x) = \int (\varphi''(x) g(x) + \varphi'(x) g'(x))\,d\mu(x)$
for $C^1$ bounded $g$ with bounded derivative. -/
theorem integral_deriv_sq_mul_eq_logDensityMeasure_of_contDiff
    {φ g : ℝ → ℝ} {B M L : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsFiniteMeasure (logDensityMeasure φ)]
    (hg : ContDiff ℝ 1 g) (hgM : ∀ x, |g x| ≤ M) (hgL : ∀ x, |deriv g x| ≤ L) :
    ∫ x, deriv φ x ^ 2 * g x ∂(logDensityMeasure φ) =
      ∫ x, (deriv (deriv φ) x * g x + deriv φ x * deriv g x) ∂(logDensityMeasure φ) := by
  have hm := hφ.continuous.measurable
  have hint_exp := integrable_exp_neg_of_isFiniteMeasure_logDensityMeasure hm
  have hint_sq := (integrable_logDensityMeasure_real_iff hm).1
    (integrable_deriv_sq_logDensityMeasure hφ hB)
  have hint_φ' := (integrable_logDensityMeasure_real_iff hm).1
    (integrable_deriv_logDensityMeasure hφ hB)
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hc_d2 : Continuous (deriv (deriv φ)) :=
    (hφ.deriv' : ContDiff ℝ (1 : ℕ) (deriv φ)).continuous_deriv le_rfl
  have hdg : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hint_lhs : Integrable (fun x ↦ deriv φ x ^ 2 * g x * Real.exp (-φ x)) := by
    refine (hint_sq.norm.const_mul (|M|)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · have hc1 : Continuous (deriv φ) := hd2.continuous
      have hc2 : Continuous g := hg.continuous
      fun_prop
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.exp_nonneg _)]
      have hM' : |g x| ≤ |M| := (hgM x).trans (le_abs_self M)
      calc deriv φ x ^ 2 * |g x| * Real.exp (-φ x)
        _ ≤ deriv φ x ^ 2 * |M| * Real.exp (-φ x) := by gcongr
        _ = |M| * (deriv φ x ^ 2 * Real.exp (-φ x)) := by ring
  have hint_rhs1 : Integrable (fun x ↦ deriv (deriv φ) x * g x * Real.exp (-φ x)) := by
    refine (hint_exp.const_mul (|B| * |M|)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · have hc2 : Continuous g := hg.continuous
      fun_prop
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      have h1 : |deriv (deriv φ) x| * |g x| ≤ |B| * |M| :=
        mul_le_mul ((hB x).trans (le_abs_self B)) ((hgM x).trans (le_abs_self M))
          (abs_nonneg _) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  have hint_rhs2 : Integrable (fun x ↦ deriv φ x * deriv g x * Real.exp (-φ x)) := by
    refine (hint_φ'.norm.const_mul (|L|)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · have hc1 : Continuous (deriv φ) := hd2.continuous
      have hc2 : Continuous (deriv g) := hg.continuous_deriv le_rfl
      fun_prop
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.exp_nonneg _)]
      have hL' : |deriv g x| ≤ |L| := (hgL x).trans (le_abs_self L)
      calc |deriv φ x| * |deriv g x| * Real.exp (-φ x)
        _ ≤ |deriv φ x| * |L| * Real.exp (-φ x) := by gcongr
        _ = |L| * (|deriv φ x| * Real.exp (-φ x)) := by ring
  rw [integral_logDensityMeasure_real hm, integral_logDensityMeasure_real hm]
  let F : ℝ → ℝ := fun x ↦ deriv φ x * g x * Real.exp (-φ x)
  have hF_deriv : ∀ x, HasDerivAt F
      ((deriv (deriv φ) x * g x + deriv φ x * deriv g x) * Real.exp (-φ x) -
        deriv φ x ^ 2 * g x * Real.exp (-φ x)) x := fun x ↦ by
    have h1 := ((hd2 x).hasDerivAt.fun_mul (hdg x).hasDerivAt).fun_mul (hasDerivAt_exp_neg hd1 x)
    convert h1 using 1
    ring
  have hF_bound : ∀ x, ‖F x‖ ≤ |M| * (|deriv φ x| * Real.exp (-φ x)) := fun x ↦ by
    rw [Real.norm_eq_abs]
    dsimp [F]
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hM' : |g x| ≤ |M| := (hgM x).trans (le_abs_self M)
    calc |deriv φ x| * |g x| * Real.exp (-φ x)
      _ ≤ |deriv φ x| * |M| * Real.exp (-φ x) := by gcongr
      _ = |M| * (|deriv φ x| * Real.exp (-φ x)) := by ring
  have hF_top : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm hF_bound <| by
      simpa using (tendsto_abs_deriv_mul_exp_neg_atTop_nhds_zero hφ hB).const_mul |M|
  have hF_bot : Tendsto F atBot (𝓝 0) :=
    squeeze_zero_norm hF_bound <| by
      simpa using (tendsto_abs_deriv_mul_exp_neg_atBot_nhds_zero hφ hB).const_mul |M|
  have hint_rhs : Integrable
      (fun x ↦ (deriv (deriv φ) x * g x + deriv φ x * deriv g x) * Real.exp (-φ x)) := by
    have heq : (fun x ↦ (deriv (deriv φ) x * g x + deriv φ x * deriv g x) * Real.exp (-φ x)) =
        (fun x ↦ deriv (deriv φ) x * g x * Real.exp (-φ x) +
          deriv φ x * deriv g x * Real.exp (-φ x)) := by ext x; ring
    rw [heq]
    exact hint_rhs1.add hint_rhs2
  have hzero := integral_of_hasDerivAt_of_tendsto hF_deriv (hint_rhs.sub hint_lhs) hF_bot hF_top
  rw [integral_sub hint_rhs hint_lhs, sub_zero] at hzero
  linarith

/-! ### 3. High-dimensional score norm concentration (`lem:phi_concentrates`) -/

/-- Pushing forward `Measure.infinitePi (fun _ : ℕ ↦ ν)` by the prefix restriction
`u ↦ (fun i : Fin n ↦ u i)` yields `Measure.pi (fun _ : Fin n ↦ ν)`. -/
private lemma infinitePi_map_fin_val {ν : Measure ℝ} [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν)).map (fun (u : ℕ → ℝ) (i : Fin n) ↦ u i) =
      Measure.pi (fun _ : Fin n ↦ ν) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas_res : Measurable (fun (u : ℕ → ℝ) (i : Fin n) ↦ u i) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i : ℕ)
  rw [Measure.map_apply hmeas_res (MeasurableSet.univ_pi hs)]
  let I : Finset ℕ := Finset.range n
  let t : ℕ → Set ℝ := fun k ↦ if hk : k < n then s ⟨k, hk⟩ else univ
  have hpre : (fun (u : ℕ → ℝ) (i : Fin n) ↦ u i) ⁻¹' Set.pi univ s = Set.pi (I : Set ℕ) t := by
    ext u
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range, I, t]
    constructor
    · intro h k hk
      rw [dite_eq_left hk]
      exact h ⟨k, hk⟩
    · intro h ⟨k, hk⟩
      have hk' := h k hk
      rwa [dite_eq_left hk] at hk'
  have ht_meas : ∀ k ∈ I, MeasurableSet (t k) := fun k _ ↦ by
    dsimp [t]
    split_ifs with hkn
    · exact hs ⟨k, hkn⟩
    · exact MeasurableSet.univ
  rw [hpre, Measure.infinitePi_pi _ ht_meas, ← Fin.prod_univ_eq_prod_range (fun k ↦ ν (t k)) n]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [t, i.isLt, dite_true]

/-- **High-dimensional score concentration**: if $z_1, \dots, z_n$
are i.i.d. with density $\exp(-\varphi(z))$ where $\varphi$ is $C^2$ and $|\varphi''(x)| \le B$,
then $\lim_{n \to \infty} \mathbb{P}(\sum_{i=1}^n \varphi'(z_i)^2 \le n(B + 1)) = 1$. -/
theorem tendsto_measureReal_sum_deriv_sq_le {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)] :
    Tendsto (fun n : ℕ ↦ (prodLogDensityMeasure n φ).real
      {z : Fin n → ℝ | (∑ i : Fin n, deriv φ (z i) ^ 2) ≤ (n : ℝ) * (B + 1)})
      atTop (𝓝 1) := by
  set ν := logDensityMeasure φ
  set P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i u ↦ deriv φ (u i) ^ 2
  have hm_sq : Measurable (fun x : ℝ ↦ deriv φ x ^ 2) :=
    (hφ.differentiable_deriv_two.continuous.pow 2).measurable
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ hm_sq.comp (measurable_pi_apply i)
  have hindep_all : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ x ↦ deriv φ x ^ 2) (fun _ ↦ hm_sq)
  have hindep_pair : Pairwise (Function.onFun (fun f g ↦ f ⟂ᵢ[P] g) X) :=
    fun _ _ hij ↦ hindep_all.indepFun hij
  have hmp_eval : ∀ i : ℕ, MeasurePreserving (Function.eval i) P ν :=
    fun i ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P := fun i ↦ by
    refine ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable, ?_⟩
    change (P.map ((fun x ↦ deriv φ x ^ 2) ∘ Function.eval i)) =
      P.map ((fun x ↦ deriv φ x ^ 2) ∘ Function.eval 0)
    rw [← Measure.map_map hm_sq (measurable_pi_apply i),
      ← Measure.map_map hm_sq (measurable_pi_apply 0),
      (hmp_eval i).map_eq, (hmp_eval 0).map_eq]
  have hint_X0 : Integrable (X 0) P :=
    (hmp_eval 0).integrable_comp_of_integrable (integrable_deriv_sq_logDensityMeasure hφ hB)
  have hmean_X0 : ∫ u, X 0 u ∂P = ∫ x, deriv φ x ^ 2 ∂ν := by
    rw [← (hmp_eval 0).map_eq]
    exact (integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
      hm_sq.aestronglyMeasurable).symm
  have hmean_le : ∫ u, X 0 u ∂P ≤ B :=
    hmean_X0.trans_le (integral_deriv_sq_le_of_abs_deriv_deriv_le hφ hB)
  have hslln := strong_law_ae X hint_X0 hindep_pair hident
  have havg_meas : ∀ m : ℕ,
      AEStronglyMeasurable (fun u ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, X i u) P := fun m ↦ by
    have hm_sum : Measurable (fun u ↦ ∑ i ∈ Finset.range m, X i u) :=
      Finset.measurable_sum (Finset.range m) fun i _ ↦ hX_meas i
    exact (hm_sum.const_smul (m : ℝ)⁻¹).aestronglyMeasurable
  have htend_meas : TendstoInMeasure P
      (fun (m : ℕ) u ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, X i u) atTop
      (fun _ ↦ ∫ v, X 0 v ∂P) :=
    tendstoInMeasure_of_tendsto_ae havg_meas hslln
  have hprob_zero : Tendsto (fun m : ℕ ↦ P.real
      {u | 1 ≤ dist ((m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, X i u) (∫ v, X 0 v ∂P)})
      atTop (𝓝 0) :=
    (tendstoInMeasure_iff_measureReal_dist.1 htend_meas) 1 one_pos
  have h_eq_P : ∀ m : ℕ, (prodLogDensityMeasure m φ).real
      {z : Fin m → ℝ | (∑ i : Fin m, deriv φ (z i) ^ 2) ≤ (m : ℝ) * (B + 1)} =
      P.real {u : ℕ → ℝ | (∑ i ∈ Finset.range m, X i u) ≤ (m : ℝ) * (B + 1)} := fun m ↦ by
    let S : Set (Fin m → ℝ) := {z | (∑ i : Fin m, deriv φ (z i) ^ 2) ≤ (m : ℝ) * (B + 1)}
    have hS_meas : MeasurableSet S :=
      measurableSet_le (Finset.measurable_sum _ fun i _ ↦ hm_sq.comp (measurable_pi_apply i))
        measurable_const
    have hmeas_res : Measurable (fun (u : ℕ → ℝ) (i : Fin m) ↦ u i) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i : ℕ)
    rw [prodLogDensityMeasure_def, ← infinitePi_map_fin_val (ν := ν) m,
      Measure.real, Measure.real, Measure.map_apply hmeas_res hS_meas]
    congr 2
    ext u
    simp only [mem_preimage, Set.mem_ofPred_eq, S, X]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ deriv φ (u k) ^ 2) m]
  simp_rw [h_eq_P]
  have h_compl_le : ∀ᶠ m : ℕ in atTop,
      1 - P.real {u | 1 ≤ dist ((m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, X i u) (∫ v, X 0 v ∂P)} ≤
        P.real {u : ℕ → ℝ | (∑ i ∈ Finset.range m, X i u) ≤ (m : ℝ) * (B + 1)} := by
    filter_upwards [Ici_mem_atTop 1] with m (hm : 1 ≤ m)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
    set E_good : Set (ℕ → ℝ) := {u | (∑ i ∈ Finset.range m, X i u) ≤ (m : ℝ) * (B + 1)}
    set E_bad : Set (ℕ → ℝ) :=
      {u | 1 ≤ dist ((m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, X i u) (∫ v, X 0 v ∂P)}
    have hE_good_meas : MeasurableSet E_good :=
      measurableSet_le (Finset.measurable_sum _ fun i _ ↦ hX_meas i) measurable_const
    have hsub : E_goodᶜ ⊆ E_bad := fun u hu ↦ by
      simp only [mem_compl_iff, Set.mem_ofPred_eq, not_le, E_good] at hu
      simp only [Set.mem_ofPred_eq, Real.dist_eq, smul_eq_mul, E_bad]
      have hdiv : B + 1 < (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, X i u := by
        rw [← div_eq_inv_mul, lt_div_iff₀ hm_pos]
        linarith
      exact le_trans (by linarith) (le_abs_self _)
    have hcompl_prob : P.real E_goodᶜ = 1 - P.real E_good := by
      rw [measureReal_compl hE_good_meas, probReal_univ]
    have hmono : P.real E_goodᶜ ≤ P.real E_bad := measureReal_mono hsub
    linarith
  have h_upper : ∀ m : ℕ,
      P.real {u : ℕ → ℝ | (∑ i ∈ Finset.range m, X i u) ≤ (m : ℝ) * (B + 1)} ≤ 1 := fun m ↦ by
    calc P.real {u : ℕ → ℝ | (∑ i ∈ Finset.range m, X i u) ≤ (m : ℝ) * (B + 1)}
      _ ≤ P.real univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
  have htend_low : Tendsto
      (fun m : ℕ ↦ 1 - P.real
        {u | 1 ≤ dist ((m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, X i u) (∫ v, X 0 v ∂P)})
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hprob_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds
    h_compl_le (Eventually.of_forall h_upper)

/-! ### 4. Non-vacuity & sharpness witness: standard Gaussian log-potential -/

/-- Standard Gaussian log-density potential $\varphi(x) = x^2 / 2 + \frac{1}{2}\log(2\pi)$. -/
noncomputable def stdGaussianRealPotential (x : ℝ) : ℝ :=
  x ^ 2 / 2 + Real.log (2 * π) / 2

theorem stdGaussianRealPotential_def (x : ℝ) :
    stdGaussianRealPotential x = x ^ 2 / 2 + Real.log (2 * π) / 2 :=
  rfl

/-- `stdGaussianRealPotential` is $C^\infty$, hence $C^2$. -/
theorem contDiff_stdGaussianRealPotential {k : ℕ∞} : ContDiff ℝ k stdGaussianRealPotential := by
  unfold stdGaussianRealPotential
  fun_prop

@[simp]
theorem deriv_stdGaussianRealPotential (x : ℝ) : deriv stdGaussianRealPotential x = x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 + Real.log (2 * π) / 2) x x := by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x ^ (2 - 1) * 1) x := (hasDerivAt_id x).pow 2
    convert (hp.div_const 2).add_const (Real.log (2 * π) / 2) using 1
    ring
  exact h1.deriv

@[simp]
theorem deriv_deriv_stdGaussianRealPotential (x : ℝ) :
    deriv (deriv stdGaussianRealPotential) x = 1 := by
  have heq : deriv stdGaussianRealPotential = fun u : ℝ ↦ u :=
    funext deriv_stdGaussianRealPotential
  rw [heq, deriv_id'']

/-- The unidimensional log-density measure for `stdGaussianRealPotential` coincides with the
standard normal distribution `gaussianReal 0 1`. -/
theorem logDensityMeasure_stdGaussianRealPotential :
    logDensityMeasure stdGaussianRealPotential = gaussianReal 0 1 := by
  rw [logDensityMeasure_def, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [gaussianPDF, gaussianPDFReal, stdGaussianRealPotential]
  congr 1
  have h2pi_pos : 0 < 2 * π := by positivity
  have hsqrt_pos : 0 < √(2 * π) := Real.sqrt_pos.2 h2pi_pos
  have hlog : Real.exp (-(Real.log (2 * π) / 2)) = (√(2 * π))⁻¹ := by
    have hl : Real.log (√(2 * π)) = Real.log (2 * π) / 2 := Real.log_sqrt h2pi_pos.le
    rw [← hl, Real.exp_neg, Real.exp_log hsqrt_pos]
  calc Real.exp (-(x ^ 2 / 2 + Real.log (2 * π) / 2))
    _ = Real.exp (-(Real.log (2 * π) / 2)) * Real.exp (-x ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ = (√(2 * π * (1 : ℝ≥0)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) := by
      simp [hlog]

instance instIsProbabilityMeasureLogDensityStdGaussian :
    IsProbabilityMeasure (logDensityMeasure stdGaussianRealPotential) := by
  rw [logDensityMeasure_stdGaussianRealPotential]
  infer_instance

/-- Sharpness of the Fisher-information upper bound `integral_deriv_sq_le_of_abs_deriv_deriv_le`
at $B = 1$ for `stdGaussianRealPotential`: $\int x^2\,d\mathcal{N}(0, 1)(x) = 1$. -/
theorem integral_deriv_sq_stdGaussianRealPotential :
    ∫ x, deriv stdGaussianRealPotential x ^ 2 ∂(logDensityMeasure stdGaussianRealPotential) =
      1 := by
  rw [integral_deriv_sq_eq_integral_deriv_deriv_logDensityMeasure (B := 1)
    (contDiff_stdGaussianRealPotential (k := 2))
    (fun x ↦ by simp [deriv_deriv_stdGaussianRealPotential])]
  simp [deriv_deriv_stdGaussianRealPotential]

/-- Concrete instantiation of `tendsto_measureReal_sum_deriv_sq_le` on the standard Gaussian
product law: $\mathbb{P}(\sum_{i=1}^n z_i^2 \le 2n) \to 1$ as $n \to \infty$. -/
theorem tendsto_measureReal_sum_sq_stdGaussianRealPotential :
    Tendsto (fun n : ℕ ↦ (prodLogDensityMeasure n stdGaussianRealPotential).real
      {z : Fin n → ℝ | (∑ i : Fin n, z i ^ 2) ≤ (n : ℝ) * 2}) atTop (𝓝 1) := by
  have h := tendsto_measureReal_sum_deriv_sq_le (φ := stdGaussianRealPotential) (B := 1)
    (contDiff_stdGaussianRealPotential (k := 2))
    (fun x ↦ by simp [deriv_deriv_stdGaussianRealPotential])
  simpa [deriv_stdGaussianRealPotential, show (1 : ℝ) + 1 = 2 by norm_num] using h

end ProbabilityTheory
