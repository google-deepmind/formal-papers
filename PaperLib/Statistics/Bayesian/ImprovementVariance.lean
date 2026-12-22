module

public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Moments.Variance

import TauCeti.Probability.Distributions.Gaussian.Support
import TauCeti.Probability.Distributions.Mixture.Basic
import TauCeti.Probability.Moments.Mixture
import TauCeti.Probability.Moments.Variance

/-!
# Gaussian Improvement Variance and Location-Mixture Decomposition

This module formalizes the closed-form variance of Gaussian improvement
$(y_{\mathrm{target}} - Z)^+$ for a univariate Gaussian law $Z \sim \mathcal{N}(m, v)$ and its
one-step-ahead Gaussian location-mixture decomposition via the law of total variance, building
directly on `PaperLib.Statistics.Bayesian.ExpectedImprovement` and
`TauCeti.Probability.Distributions.Gaussian.Cdf`:

1. **Unit and General Improvement Variance (`ProbabilityTheory.unitImprovementSecondMoment`,
   `ProbabilityTheory.unitImprovementVariance`, `ProbabilityTheory.improvementVariance`)**:
   closed-form second moment $\psi_{\mathrm{II}}(w) = w\,\psi_{\mathrm{EI}}(w) + \Phi(w)$, unit
   improvement variance $\psi_{\mathrm{VI}}(w) = \psi_{\mathrm{II}}(w) - \psi_{\mathrm{EI}}(w)^2$,
   and scaled improvement variance
   $\mathrm{VI}(y_{\mathrm{target}}, m, s) = \mathrm{EI}(y_{\mathrm{target}}, m, s)\cdot
   (y_{\mathrm{target}} - m - \mathrm{EI}(y_{\mathrm{target}}, m, s)) +
   s^2\,\Phi(Z(y_{\mathrm{target}}, m, s))$ for $s > 0$ (and $0$ for $s \le 0$).
2. **Gaussian Moment and Variance Identities**: integral representation of the unit second moment
   over $(-\infty, w]$, $L^2$-integrability and exact first moment, second moment, and variance of
   $z \mapsto \max(y_{\mathrm{target}} - z, 0)$ under `gaussianReal m v` and under any random
   variable with law `gaussianReal m v`, together with nonnegativity, strict positivity for $s > 0$,
   the variance-contraction upper bound $\mathrm{VI}(y_{\mathrm{target}}, m, s) \le s^2$, and
   quadratic affine scaling for $a > 0$.
3. **Gaussian Location Mixtures and Variance Reduction**: the Gaussian location kernel
   `ProbabilityTheory.gaussianLocationKernel`, exact location-mixture identity
   `gaussianLocationKernel v ∘ₘ gaussianReal m₀ v₀ = gaussianReal m₀ (v₀ + v)`, the resulting
   one-step-ahead improvement-variance decomposition via `Kernel.variance_comp`, and
   strict variance reduction whenever the conditional mean has positive variance $v_0 > 0$.

## Main declarations

* `ProbabilityTheory.unitImprovementSecondMoment`, `ProbabilityTheory.unitImprovementVariance`,
  `ProbabilityTheory.improvementVariance`: closed-form unit second moment, unit variance, and
  scaled Gaussian improvement variance.
* `ProbabilityTheory.unitImprovementSecondMoment_eq_setIntegral_Iic`,
  `ProbabilityTheory.unitImprovementVariance_eq_variance_gaussianReal`,
  `ProbabilityTheory.memLp_improvement_gaussianReal`,
  `ProbabilityTheory.integral_improvement_gaussianReal`,
  `ProbabilityTheory.integral_sq_improvement_gaussianReal`,
  `ProbabilityTheory.variance_improvement_gaussianReal`,
  `ProbabilityTheory.variance_improvement_of_hasLaw`: exact Gaussian moment and variance identities
  for $\max(y_{\mathrm{target}} - Z, 0)$.
* `ProbabilityTheory.improvementVariance_nonneg`, `ProbabilityTheory.improvementVariance_pos`,
  `ProbabilityTheory.improvementVariance_le_sq`, `ProbabilityTheory.improvementVariance_affine`:
  positivity, contraction bound, and affine scaling.
* `ProbabilityTheory.gaussianLocationKernel`, `ProbabilityTheory.gaussianLocationKernel_comp`,
  `ProbabilityTheory.variance_improvement_gaussian_mixture`,
  `ProbabilityTheory.integral_improvementVariance_lt_of_pos`: Gaussian location-mixture
  composition, one-step-ahead improvement-variance decomposition, and strict variance reduction.

## References

* Julien Pelamatti, Rodolphe Le Riche, Céline Helbert, Christophette Blanchet-Scalliet,
  *Coupling and selecting constraints in Bayesian optimization under uncertainties*,
  arXiv:2204.00527 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set TauCeti.Probability
open scoped Topology NNReal

section StandardGaussianSecondMomentHelpers

private lemma integrable_pow_mul_gaussianPDFReal_zero_one (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k * gaussianPDFReal 0 1 z) := by
  have hnorm : Integrable (fun z : ℝ ↦ ‖z‖ ^ k) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) k (ENNReal.natCast_ne_top k)).integrable_norm_pow'
  have hpow : Integrable (fun z : ℝ ↦ z ^ k) (gaussianReal 0 1) :=
    hnorm.mono' (continuous_pow k).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [norm_pow])
  have hsmul := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero (g := fun z ↦ z ^ k)).mp hpow
  exact hsmul.congr (ae_of_all _ fun z ↦ by simp [smul_eq_mul, mul_comm])

private lemma integral_Iic_gaussianPDFReal_zero_one_eq_cdf (w : ℝ) :
    ∫ z in Iic w, gaussianPDFReal 0 1 z = cdf (gaussianReal 0 1) w := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun z _ ↦
      gaussianPDFReal_nonneg 0 1 z)]

private lemma integral_Iic_sq_sub_one_mul_gaussianPDFReal_zero_one (w : ℝ) :
    ∫ z in Iic w, (z ^ 2 - 1) * gaussianPDFReal 0 1 z = -w * gaussianPDFReal 0 1 w := by
  have hderiv : ∀ z ∈ Iic w,
      HasDerivAt (fun t : ℝ ↦ -t * gaussianPDFReal 0 1 t)
        ((z ^ 2 - 1) * gaussianPDFReal 0 1 z) z := by
    intro z _
    have hpdf : HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
      simpa using hasDerivAt_gaussianPDFReal 0 1 z
    have hmul := (hasDerivAt_id z).neg.mul hpdf
    have hfun : (fun t : ℝ ↦ -t * gaussianPDFReal 0 1 t) =
        (-id * gaussianPDFReal 0 1) := by
      ext t
      simp [Pi.neg_apply]
    have hval : (z ^ 2 - 1) * gaussianPDFReal 0 1 z =
        -1 * gaussianPDFReal 0 1 z + (-id) z * (-z * gaussianPDFReal 0 1 z) := by
      simp only [Pi.neg_apply, id_eq]
      ring
    rw [hfun, hval]
    exact hmul
  have hint : Integrable (fun z : ℝ ↦ (z ^ 2 - 1) * gaussianPDFReal 0 1 z) := by
    have hfun : (fun z : ℝ ↦ (z ^ 2 - 1) * gaussianPDFReal 0 1 z) =
        fun z ↦ z ^ 2 * gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 z := by
      ext z
      ring
    rw [hfun]
    exact (integrable_pow_mul_gaussianPDFReal_zero_one 2).sub (integrable_gaussianPDFReal 0 1)
  have hbot : Tendsto (fun z : ℝ ↦ -z * gaussianPDFReal 0 1 z) atBot (𝓝 0) := by
    have h := ((tendsto_mul_gaussianPDFReal_cocompact 0 1).mono_left atBot_le_cocompact).neg
    simpa [neg_mul] using h
  rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint.integrableOn hbot, sub_zero]

private lemma integral_Iic_sq_mul_gaussianPDFReal_zero_one (w : ℝ) :
    ∫ z in Iic w, z ^ 2 * gaussianPDFReal 0 1 z =
      cdf (gaussianReal 0 1) w - w * gaussianPDFReal 0 1 w := by
  have h1 : IntegrableOn (fun z : ℝ ↦ (z ^ 2 - 1) * gaussianPDFReal 0 1 z) (Iic w) := by
    have hfun : (fun z : ℝ ↦ (z ^ 2 - 1) * gaussianPDFReal 0 1 z) =
        fun z ↦ z ^ 2 * gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 z := by
      ext z
      ring
    rw [hfun]
    exact ((integrable_pow_mul_gaussianPDFReal_zero_one 2).sub
      (integrable_gaussianPDFReal 0 1)).integrableOn
  have h2 : IntegrableOn (gaussianPDFReal 0 1) (Iic w) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hfun : (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z) =
      fun z ↦ (z ^ 2 - 1) * gaussianPDFReal 0 1 z + gaussianPDFReal 0 1 z := by
    ext z
    ring
  rw [hfun, integral_add h1 h2, integral_Iic_sq_sub_one_mul_gaussianPDFReal_zero_one,
    integral_Iic_gaussianPDFReal_zero_one_eq_cdf]
  ring

private lemma integral_Iic_neg_mul_gaussianPDFReal_zero_one (w : ℝ) :
    ∫ z in Iic w, -z * gaussianPDFReal 0 1 z = gaussianPDFReal 0 1 w := by
  have h := unitExpectedImprovement_eq_setIntegral_Iic w
  rw [unitExpectedImprovement_def] at h
  have h1 : IntegrableOn (fun z : ℝ ↦ w * gaussianPDFReal 0 1 z) (Iic w) :=
    ((integrable_gaussianPDFReal 0 1).const_mul w).integrableOn
  have h2 : IntegrableOn (fun z : ℝ ↦ -z * gaussianPDFReal 0 1 z) (Iic w) := by
    simpa [neg_mul] using (integrable_pow_mul_gaussianPDFReal_zero_one 1).neg.integrableOn
  have hfun : (fun z : ℝ ↦ (w - z) * gaussianPDFReal 0 1 z) =
      fun z ↦ w * gaussianPDFReal 0 1 z + -z * gaussianPDFReal 0 1 z := by
    ext z
    ring
  rw [hfun, integral_add h1 h2, integral_const_mul,
    integral_Iic_gaussianPDFReal_zero_one_eq_cdf] at h
  linarith

private lemma measurable_improvement (yTarget : ℝ) :
    Measurable (fun z : ℝ ↦ max (yTarget - z) 0) :=
  ((continuous_const.sub continuous_id).max continuous_const).measurable

private lemma abs_max_sub_zero_sub_le (yTarget x x' : ℝ) :
    |max (yTarget - x) 0 - max (yTarget - x') 0| ≤ |x - x'| := by
  have h1 : |max (yTarget - x) 0 - max (yTarget - x') 0| ≤ |(yTarget - x) - (yTarget - x')| := by
    rcases le_total (yTarget - x) 0 with hx | hx <;>
      rcases le_total (yTarget - x') 0 with hx' | hx'
    · rw [max_eq_right hx, max_eq_right hx', sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_right hx, max_eq_left hx', zero_sub, abs_neg, abs_of_nonneg hx',
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hx', sub_zero, abs_of_nonneg hx,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_left hx']
  have h2 : |(yTarget - x) - (yTarget - x')| = |x - x'| := by
    rw [show (yTarget - x) - (yTarget - x') = -(x - x') by ring, abs_neg]
  rwa [h2] at h1

private lemma abs_max_sub_zero_le (yTarget z : ℝ) :
    |max (yTarget - z) 0| ≤ |yTarget| + |z| := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [le_abs_self yTarget, neg_le_abs z]) (by positivity)

end StandardGaussianSecondMomentHelpers

section ImprovementVarianceDefinitions

/-- Unit second moment of Gaussian improvement:
$\psi_{\mathrm{II}}(w) = w\,\psi_{\mathrm{EI}}(w) + \Phi(w)$, equal to
$\mathbb{E}[\max(w - Z, 0)^2]$ for $Z \sim \mathcal{N}(0, 1)$. -/
noncomputable def unitImprovementSecondMoment (w : ℝ) : ℝ :=
  w * unitExpectedImprovement w + cdf (gaussianReal 0 1) w

/-- Unfolding equation for `ProbabilityTheory.unitImprovementSecondMoment`. -/
lemma unitImprovementSecondMoment_def (w : ℝ) :
    unitImprovementSecondMoment w =
      w * unitExpectedImprovement w + cdf (gaussianReal 0 1) w := rfl

/-- Unit variance of Gaussian improvement:
$\psi_{\mathrm{VI}}(w) = \psi_{\mathrm{II}}(w) - \psi_{\mathrm{EI}}(w)^2$, equal to
$\mathrm{Var}(\max(w - Z, 0))$ for $Z \sim \mathcal{N}(0, 1)$. -/
noncomputable def unitImprovementVariance (w : ℝ) : ℝ :=
  unitImprovementSecondMoment w - (unitExpectedImprovement w) ^ 2

/-- Unfolding equation for `ProbabilityTheory.unitImprovementVariance`. -/
lemma unitImprovementVariance_def (w : ℝ) :
    unitImprovementVariance w =
      unitImprovementSecondMoment w - (unitExpectedImprovement w) ^ 2 := rfl

/-- Closed-form variance of Gaussian improvement $\max(y_{\mathrm{target}} - Z, 0)$ for
$Z \sim \mathcal{N}(m, s^2)$:
$\mathrm{VI}(y_{\mathrm{target}}, m, s) =
\mathrm{EI}(y_{\mathrm{target}}, m, s)\cdot(y_{\mathrm{target}} - m -
\mathrm{EI}(y_{\mathrm{target}}, m, s)) + s^2\,\Phi(Z(y_{\mathrm{target}}, m, s))$
for $s > 0$, and $0$ for $s \le 0$. -/
noncomputable def improvementVariance (yTarget m s : ℝ) : ℝ :=
  if 0 < s then
    expectedImprovement yTarget m s * (yTarget - m - expectedImprovement yTarget m s) +
      s ^ 2 * cdf (gaussianReal 0 1) (standardizedImprovement yTarget m s)
  else
    0

/-- Unfolding equation for `ProbabilityTheory.improvementVariance`. -/
lemma improvementVariance_def (yTarget m s : ℝ) :
    improvementVariance yTarget m s =
      if 0 < s then
        expectedImprovement yTarget m s * (yTarget - m - expectedImprovement yTarget m s) +
          s ^ 2 * cdf (gaussianReal 0 1) (standardizedImprovement yTarget m s)
      else
        0 := rfl

/-- Closed-form formula for `ProbabilityTheory.improvementVariance` when $s > 0$. -/
theorem improvementVariance_of_pos {s : ℝ} (hs : 0 < s) (yTarget m : ℝ) :
    improvementVariance yTarget m s =
      expectedImprovement yTarget m s * (yTarget - m - expectedImprovement yTarget m s) +
        s ^ 2 * cdf (gaussianReal 0 1) (standardizedImprovement yTarget m s) := by
  simp [improvementVariance_def, hs]

/-- Formula for `ProbabilityTheory.improvementVariance` when $s \le 0$. -/
theorem improvementVariance_of_nonpos {s : ℝ} (hs : s ≤ 0) (yTarget m : ℝ) :
    improvementVariance yTarget m s = 0 := by
  simp [improvementVariance_def, not_lt.mpr hs]

/-- At zero predictive standard deviation, `ProbabilityTheory.improvementVariance` vanishes. -/
@[simp, grind =]
theorem improvementVariance_zero (yTarget m : ℝ) :
    improvementVariance yTarget m 0 = 0 :=
  improvementVariance_of_nonpos le_rfl yTarget m

/-- Scaling representation of `ProbabilityTheory.improvementVariance` for $s > 0$:
$\mathrm{VI}(y_{\mathrm{target}}, m, s) =
s^2\,\psi_{\mathrm{VI}}(Z(y_{\mathrm{target}}, m, s))$. -/
theorem improvementVariance_eq_sq_mul_unitImprovementVariance {s : ℝ} (hs : 0 < s)
    (yTarget m : ℝ) :
    improvementVariance yTarget m s =
      s ^ 2 * unitImprovementVariance (standardizedImprovement yTarget m s) := by
  rw [improvementVariance_of_pos hs, unitImprovementVariance_def,
    unitImprovementSecondMoment_def, expectedImprovement_eq_mul_unitExpectedImprovement hs,
    standardizedImprovement_def]
  field_simp
  ring

end ImprovementVarianceDefinitions

section ClosedFormGaussianImprovementVariance

/-- Lower half-line integral representation of the unit second moment of Gaussian improvement:
$\psi_{\mathrm{II}}(w) = \int_{(-\infty, w]} (w - z)^2 \phi(z)\,\mathrm{d}z$. -/
theorem unitImprovementSecondMoment_eq_setIntegral_Iic (w : ℝ) :
    unitImprovementSecondMoment w = ∫ z in Iic w, (w - z) ^ 2 * gaussianPDFReal 0 1 z := by
  have h1 : IntegrableOn (fun z : ℝ ↦ w ^ 2 * gaussianPDFReal 0 1 z) (Iic w) :=
    ((integrable_gaussianPDFReal 0 1).const_mul (w ^ 2)).integrableOn
  have h2 : IntegrableOn (fun z : ℝ ↦ (2 * w) * (-z * gaussianPDFReal 0 1 z)) (Iic w) := by
    have hneg : Integrable (fun z : ℝ ↦ -z * gaussianPDFReal 0 1 z) := by
      simpa [neg_mul] using (integrable_pow_mul_gaussianPDFReal_zero_one 1).neg
    exact (hneg.const_mul (2 * w)).integrableOn
  have h3 : IntegrableOn (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z) (Iic w) :=
    (integrable_pow_mul_gaussianPDFReal_zero_one 2).integrableOn
  have hfun : (fun z : ℝ ↦ (w - z) ^ 2 * gaussianPDFReal 0 1 z) =
      fun z ↦ (w ^ 2 * gaussianPDFReal 0 1 z + (2 * w) * (-z * gaussianPDFReal 0 1 z)) +
        z ^ 2 * gaussianPDFReal 0 1 z := by
    ext z
    ring
  have h12 : IntegrableOn (fun z : ℝ ↦
      w ^ 2 * gaussianPDFReal 0 1 z + (2 * w) * (-z * gaussianPDFReal 0 1 z)) (Iic w) :=
    h1.add h2
  rw [hfun, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul,
    integral_Iic_gaussianPDFReal_zero_one_eq_cdf,
    integral_Iic_neg_mul_gaussianPDFReal_zero_one,
    integral_Iic_sq_mul_gaussianPDFReal_zero_one,
    unitImprovementSecondMoment_def, unitExpectedImprovement_def]
  ring

/-- The improvement function $z \mapsto \max(y_{\mathrm{target}} - z, 0)$ belongs to
$L^2(\mathcal{N}(m, v))$ for every $y_{\mathrm{target}}, m \in \mathbb{R}$ and
$v \in \mathbb{R}_{\ge 0}$. -/
theorem memLp_improvement_gaussianReal (yTarget m : ℝ) (v : ℝ≥0) :
    MemLp (fun z : ℝ ↦ max (yTarget - z) 0) 2 (gaussianReal m v) := by
  have hdom : MemLp (fun z : ℝ ↦ |yTarget| + |z|) 2 (gaussianReal m v) :=
    (memLp_const |yTarget|).add (memLp_id_gaussianReal' (μ := m) (v := v) 2
      ENNReal.ofNat_ne_top).norm
  refine hdom.mono (measurable_improvement yTarget).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |yTarget| + |z|)]
  exact abs_max_sub_zero_le yTarget z

/-- Exact expectation of $\max(y_{\mathrm{target}} - z, 0)$ under $\mathcal{N}(m, v)$:
$\int \max(y_{\mathrm{target}} - z, 0)\,\mathrm{d}\mathcal{N}(m, v)(z) =
\mathrm{EI}(y_{\mathrm{target}}, m, \sqrt{v})$. -/
theorem integral_improvement_gaussianReal (yTarget m : ℝ) (v : ℝ≥0) :
    ∫ z, max (yTarget - z) 0 ∂gaussianReal m v =
      expectedImprovement yTarget m (Real.sqrt (v : ℝ)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var]
  have hs : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ m + Real.sqrt (v : ℝ) * z) =
      gaussianReal m v := by
    have hcomp : (fun z : ℝ ↦ m + Real.sqrt (v : ℝ) * z) =
        (fun x : ℝ ↦ m + x) ∘ (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [← hmap, integral_map (by fun_prop) (measurable_improvement yTarget).aestronglyMeasurable,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    expectedImprovement_eq_integral_of_pos yTarget m hs]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- Exact second moment of $\max(y_{\mathrm{target}} - z, 0)$ under $\mathcal{N}(m, v)$:
$\int \max(y_{\mathrm{target}} - z, 0)^2\,\mathrm{d}\mathcal{N}(m, v)(z) =
v\,\psi_{\mathrm{II}}(Z(y_{\mathrm{target}}, m, \sqrt{v}))$ for $v \ne 0$, and
$\max(y_{\mathrm{target}} - m, 0)^2$ for $v = 0$. -/
theorem integral_sq_improvement_gaussianReal (yTarget m : ℝ) (v : ℝ≥0) :
    ∫ z, (max (yTarget - z) 0) ^ 2 ∂gaussianReal m v =
      if v = 0 then (max (yTarget - m) 0) ^ 2
      else (v : ℝ) * unitImprovementSecondMoment
        (standardizedImprovement yTarget m (Real.sqrt (v : ℝ))) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var]
  simp only [hv, ↓reduceIte]
  set s : ℝ := Real.sqrt (v : ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hs2 : s ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
  set w : ℝ := standardizedImprovement yTarget m s
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ m + s * z) = gaussianReal m v := by
    have hcomp : (fun z : ℝ ↦ m + s * z) = (fun x : ℝ ↦ m + x) ∘ (fun z : ℝ ↦ s * z) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    simp [hs2]
  have hmeas_sq : AEStronglyMeasurable (fun z : ℝ ↦ (max (yTarget - z) 0) ^ 2)
      (gaussianReal m v) :=
    ((measurable_improvement yTarget).pow_const 2).aestronglyMeasurable
  rw [← hmap, integral_map (by fun_prop) (hmap.symm ▸ hmeas_sq),
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hint_sq : Integrable (fun z : ℝ ↦ (max (yTarget - (m + s * z)) 0) ^ 2 *
      gaussianPDFReal 0 1 z) := by
    have hmem : MemLp (fun z : ℝ ↦ max (yTarget - (m + s * z)) 0) 2 (gaussianReal 0 1) := by
      have h := memLp_improvement_gaussianReal yTarget m v
      rw [← hmap] at h
      exact h.comp_of_map (by fun_prop)
    have hsq := (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
    have hsmul := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mp hsq
    exact hsmul.congr (ae_of_all _ fun z ↦ by simp [smul_eq_mul, mul_comm])
  have hcomm : (∫ z : ℝ, gaussianPDFReal 0 1 z • (max (yTarget - (m + s * z)) 0) ^ 2) =
      ∫ z : ℝ, (max (yTarget - (m + s * z)) 0) ^ 2 * gaussianPDFReal 0 1 z := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
  rw [hcomm, ← intervalIntegral.integral_Iic_add_Ioi (b := w)
    hint_sq.integrableOn hint_sq.integrableOn]
  have hIoi : ∫ z in Ioi w, (max (yTarget - (m + s * z)) 0) ^ 2 * gaussianPDFReal 0 1 z = 0 := by
    have hzero : EqOn (fun z ↦ (max (yTarget - (m + s * z)) 0) ^ 2 * gaussianPDFReal 0 1 z)
        (fun _ ↦ 0) (Ioi w) := by
      intro z hz
      have hzw : (yTarget - m) / s < z := by
        simpa [w, standardizedImprovement_def] using mem_Ioi.mp hz
      have hsw : yTarget - m < z * s := (div_lt_iff₀ hs).mp hzw
      have hneg : yTarget - (m + s * z) ≤ 0 := by linarith
      simp [max_eq_right hneg]
    rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
  have hIic : ∫ z in Iic w, (max (yTarget - (m + s * z)) 0) ^ 2 * gaussianPDFReal 0 1 z =
      (v : ℝ) * unitImprovementSecondMoment w := by
    have heq : EqOn (fun z ↦ (max (yTarget - (m + s * z)) 0) ^ 2 * gaussianPDFReal 0 1 z)
        (fun z ↦ (v : ℝ) * ((w - z) ^ 2 * gaussianPDFReal 0 1 z)) (Iic w) := by
      intro z hz
      have hzw : z ≤ (yTarget - m) / s := by
        simpa [w, standardizedImprovement_def] using mem_Iic.mp hz
      have hsw : z * s ≤ yTarget - m := (le_div_iff₀ hs).mp hzw
      have hnonneg : 0 ≤ yTarget - (m + s * z) := by linarith
      dsimp only
      rw [max_eq_left hnonneg]
      have hw_eq : s * (w - z) = yTarget - (m + s * z) := by
        have hws : s * w = yTarget - m := by
          rw [show w = (yTarget - m) / s from rfl]
          exact mul_div_cancel₀ _ hs.ne'
        linarith
      rw [← hw_eq, mul_pow, hs2]
      ring
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_const_mul,
      ← unitImprovementSecondMoment_eq_setIntegral_Iic]
  rw [hIic, hIoi, add_zero]

/-- Exact variance of $\max(y_{\mathrm{target}} - z, 0)$ under $\mathcal{N}(m, v)$:
$\mathrm{Var}_{\mathcal{N}(m, v)}(\max(y_{\mathrm{target}} - \cdot, 0)) =
\mathrm{VI}(y_{\mathrm{target}}, m, \sqrt{v})$. -/
theorem variance_improvement_gaussianReal (yTarget m : ℝ) (v : ℝ≥0) :
    Var[fun z : ℝ ↦ max (yTarget - z) 0; gaussianReal m v] =
      improvementVariance yTarget m (Real.sqrt (v : ℝ)) := by
  have hmem := memLp_improvement_gaussianReal yTarget m v
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  rw [integral_sq_improvement_gaussianReal, integral_improvement_gaussianReal]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · simp only [hv, ↓reduceIte]
    have hs : 0 < Real.sqrt (v : ℝ) :=
      Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
    have hs2 : Real.sqrt (v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
    rw [improvementVariance_eq_sq_mul_unitImprovementVariance hs, hs2,
      unitImprovementVariance_def, expectedImprovement_eq_mul_unitExpectedImprovement hs,
      mul_pow, hs2]
    ring

/-- The unit improvement variance $\psi_{\mathrm{VI}}(w)$ equals the variance of
$\max(w - Z, 0)$ under the standard normal law $\mathcal{N}(0, 1)$. -/
theorem unitImprovementVariance_eq_variance_gaussianReal (w : ℝ) :
    unitImprovementVariance w = Var[fun z : ℝ ↦ max (w - z) 0; gaussianReal 0 1] := by
  rw [variance_improvement_gaussianReal]
  simp only [NNReal.coe_one, Real.sqrt_one]
  rw [improvementVariance_eq_sq_mul_unitImprovementVariance one_pos, one_pow, one_mul,
    standardizedImprovement_def, sub_zero, div_one]

/-- Variance of Gaussian improvement for any random variable $Z$ with law $\mathcal{N}(m, v)$:
$\mathrm{Var}_P(\max(y_{\mathrm{target}} - Z, 0)) =
\mathrm{VI}(y_{\mathrm{target}}, m, \sqrt{v})$. -/
theorem variance_improvement_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal m v) P) (yTarget : ℝ) :
    Var[fun ω ↦ max (yTarget - Z ω) 0; P] =
      improvementVariance yTarget m (Real.sqrt (v : ℝ)) := by
  have hcomp : (fun ω ↦ max (yTarget - Z ω) 0) = (fun z : ℝ ↦ max (yTarget - z) 0) ∘ Z := rfl
  rw [hcomp, ← variance_map (measurable_improvement yTarget).aemeasurable hZ.aemeasurable,
    hZ.map_eq, variance_improvement_gaussianReal]

/-- Nonnegativity of `ProbabilityTheory.improvementVariance` for all
$y_{\mathrm{target}}, m, s \in \mathbb{R}$. -/
theorem improvementVariance_nonneg (yTarget m s : ℝ) :
    0 ≤ improvementVariance yTarget m s := by
  by_cases hs : 0 < s
  · let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
    have hv : Real.sqrt (v : ℝ) = s := Real.sqrt_sq hs.le
    rw [← hv, ← variance_improvement_gaussianReal]
    exact variance_nonneg _ _
  · rw [improvementVariance_of_nonpos (not_lt.mp hs)]

/-- Strict positivity of `ProbabilityTheory.improvementVariance` whenever $s > 0$. -/
theorem improvementVariance_pos (yTarget m : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < improvementVariance yTarget m s := by
  refine lt_of_le_of_ne (improvementVariance_nonneg yTarget m s) ?_
  intro hzero
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hv_ne : v ≠ 0 := by
    intro h
    have : s ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hv_sqrt : Real.sqrt (v : ℝ) = s := Real.sqrt_sq hs.le
  have hvar : Var[fun z : ℝ ↦ max (yTarget - z) 0; gaussianReal m v] = 0 := by
    rw [variance_improvement_gaussianReal, hv_sqrt, hzero.symm]
  have hae := ae_eq_integral_of_variance_eq_zero (memLp_improvement_gaussianReal yTarget m v) hvar
  set c : ℝ := ∫ z, max (yTarget - z) 0 ∂gaussianReal m v
  have hcont : Continuous (fun z : ℝ ↦ max (yTarget - z) 0) :=
    (continuous_const.sub continuous_id).max continuous_const
  have hclosed : IsClosed {z : ℝ | max (yTarget - z) 0 = c} :=
    isClosed_eq hcont continuous_const
  have hsupp_sub : (gaussianReal m v).support ⊆ {z : ℝ | max (yTarget - z) 0 = c} :=
    Measure.support_subset_of_isClosed hclosed hae
  have hsupp : (gaussianReal m v).support = univ := by
    rw [support_gaussianReal, ite_eq_right hv_ne]
  have hall : ∀ z : ℝ, max (yTarget - z) 0 = c := fun z ↦ hsupp_sub (by rw [hsupp]; trivial)
  have h1 : max (yTarget - yTarget) 0 = c := hall yTarget
  have h2 : max (yTarget - (yTarget - 1)) 0 = c := hall (yTarget - 1)
  norm_num at h1 h2
  linarith

/-- Variance contraction bound: $\mathrm{VI}(y_{\mathrm{target}}, m, s) \le s^2$ for all
$y_{\mathrm{target}}, m, s \in \mathbb{R}$, since $z \mapsto \max(y_{\mathrm{target}} - z, 0)$ is
$1$-Lipschitz. -/
theorem improvementVariance_le_sq (yTarget m s : ℝ) :
    improvementVariance yTarget m s ≤ s ^ 2 := by
  by_cases hs : 0 < s
  · let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
    have hv_sqrt : Real.sqrt (v : ℝ) = s := Real.sqrt_sq hs.le
    set μ := gaussianReal m v
    have hmem_f : MemLp (fun z : ℝ ↦ max (yTarget - z) 0) 2 μ :=
      memLp_improvement_gaussianReal yTarget m v
    have hmem_id : MemLp (id : ℝ → ℝ) 2 μ :=
      memLp_id_gaussianReal' (μ := m) (v := v) 2 ENNReal.ofNat_ne_top
    have hf_prod := TauCeti.integral_norm_sub_sq_prod (μ := μ) hmem_f
    have hid_prod := TauCeti.integral_norm_sub_sq_prod (μ := μ) hmem_id
    have hle_prod :
        ∫ p, ‖max (yTarget - p.1) 0 - max (yTarget - p.2) 0‖ ^ 2 ∂μ.prod μ ≤
          ∫ p, ‖p.1 - p.2‖ ^ 2 ∂μ.prod μ := by
      refine integral_mono hmem_f.integrable_norm_sub_sq_prod hmem_id.integrable_norm_sub_sq_prod
        fun p ↦ ?_
      simp only [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_sub_zero_sub_le yTarget p.1 p.2) 2
    have hvar_f : Var[fun z : ℝ ↦ max (yTarget - z) 0; μ] =
        (∫ x, ‖max (yTarget - x) 0‖ ^ 2 ∂μ) - ‖∫ x, max (yTarget - x) 0 ∂μ‖ ^ 2 := by
      rw [variance_eq_sub hmem_f]
      simp [Real.norm_eq_abs, sq_abs]
    have hvar_id : Var[id; μ] = (∫ x, ‖id x‖ ^ 2 ∂μ) - ‖∫ x, id x ∂μ‖ ^ 2 := by
      rw [variance_eq_sub hmem_id]
      simp [Real.norm_eq_abs, sq_abs]
    have huniv : μ.real univ = 1 := by simp [measureReal_def]
    rw [huniv, one_mul, ← hvar_f] at hf_prod
    rw [huniv, one_mul, ← hvar_id] at hid_prod
    simp only [id_eq] at hid_prod
    have hvar_le : Var[fun z : ℝ ↦ max (yTarget - z) 0; μ] ≤ Var[id; μ] := by linarith
    rwa [variance_improvement_gaussianReal, hv_sqrt, variance_id_gaussianReal] at hvar_le
  · rw [improvementVariance_of_nonpos (not_lt.mp hs)]
    exact sq_nonneg s

/-- Quadratic affine location-scale covariance of `ProbabilityTheory.improvementVariance` for
$a > 0$ and $b \in \mathbb{R}$:
$\mathrm{VI}(a y_{\mathrm{target}} + b, a m + b, a s) =
a^2\,\mathrm{VI}(y_{\mathrm{target}}, m, s)$. -/
theorem improvementVariance_affine (yTarget m s : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    improvementVariance (a * yTarget + b) (a * m + b) (a * s) =
      a ^ 2 * improvementVariance yTarget m s := by
  by_cases hs : 0 < s
  · have has : 0 < a * s := mul_pos ha hs
    rw [improvementVariance_eq_sq_mul_unitImprovementVariance has,
      improvementVariance_eq_sq_mul_unitImprovementVariance hs,
      standardizedImprovement_affine yTarget m s ha b, mul_pow, mul_assoc]
  · have hs_le : s ≤ 0 := not_lt.mp hs
    have has_le : a * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hs_le
    rw [improvementVariance_of_nonpos has_le, improvementVariance_of_nonpos hs_le, mul_zero]

end ClosedFormGaussianImprovementVariance

section LawOfTotalVarianceAndGaussianMixture

/-- The Gaussian location Markov kernel $y \mapsto \mathcal{N}(y, v)$ on $\mathbb{R}$ with fixed
variance parameter $v \in \mathbb{R}_{\ge 0}$. -/
noncomputable def gaussianLocationKernel (v : ℝ≥0) : Kernel ℝ ℝ :=
  ⟨fun y ↦ gaussianReal y v, measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)⟩

/-- Pointwise evaluation of `ProbabilityTheory.gaussianLocationKernel`. -/
@[simp, grind =]
theorem gaussianLocationKernel_apply (v : ℝ≥0) (y : ℝ) :
    gaussianLocationKernel v y = gaussianReal y v := rfl

/-- `ProbabilityTheory.gaussianLocationKernel v` is a Markov kernel on $\mathbb{R}$. -/
instance instIsMarkovKernel_gaussianLocationKernel (v : ℝ≥0) :
    IsMarkovKernel (gaussianLocationKernel v) :=
  ⟨fun y ↦ by rw [gaussianLocationKernel_apply]; infer_instance⟩

/-- Composition of the Gaussian location kernel $y \mapsto \mathcal{N}(y, v)$ with a Gaussian
prior $\mathcal{N}(m_0, v_0)$ yields the marginal Gaussian law $\mathcal{N}(m_0, v_0 + v)$. -/
theorem gaussianLocationKernel_comp (m₀ : ℝ) (v₀ v : ℝ≥0) :
    gaussianLocationKernel v ∘ₘ gaussianReal m₀ v₀ = gaussianReal m₀ (v₀ + v) := by
  refine Measure.ext_of_charFun ?_
  funext t
  change charFun ((gaussianReal m₀ v₀).bind (gaussianLocationKernel v)) t =
    charFun (gaussianReal m₀ (v₀ + v)) t
  have hprob : IsProbabilityMeasure ((gaussianReal m₀ v₀).bind (gaussianLocationKernel v)) :=
    inferInstanceAs (IsProbabilityMeasure (gaussianLocationKernel v ∘ₘ gaussianReal m₀ v₀))
  rw [Measure.charFun_bind (gaussianReal m₀ v₀) (gaussianLocationKernel v).measurable.aemeasurable,
    charFun_gaussianReal]
  simp only [gaussianLocationKernel_apply, charFun_gaussianReal]
  have hfactor :
      (fun y : ℝ ↦ Complex.exp (↑t * ↑y * Complex.I - ↑(v : ℝ) * ↑t ^ 2 / 2)) =
        fun y : ℝ ↦ Complex.exp (-(↑(v : ℝ) * ↑t ^ 2 / 2)) *
          Complex.exp (↑t * ↑y * Complex.I) := by
    ext y
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hfactor, integral_const_mul]
  have hcf : (∫ y : ℝ, Complex.exp (↑t * ↑y * Complex.I) ∂gaussianReal m₀ v₀) =
      charFun (gaussianReal m₀ v₀) t := by
    rw [charFun_apply_real]
  rw [hcf, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **One-step-ahead Gaussian improvement-variance decomposition**: under a Gaussian location
mixture $Y \sim \mathcal{N}(m_0, v_0)$ and $Z \mid Y = y \sim \mathcal{N}(y, v)$ (so marginally
$Z \sim \mathcal{N}(m_0, v_0 + v)$),
$\mathrm{VI}(y_{\mathrm{target}}, m_0, \sqrt{v_0 + v}) =
\int \mathrm{VI}(y_{\mathrm{target}}, y, \sqrt{v})\,\mathrm{d}\mathcal{N}(m_0, v_0)(y) +
\mathrm{Var}_{\mathcal{N}(m_0, v_0)}(y \mapsto \mathrm{EI}(y_{\mathrm{target}}, y, \sqrt{v}))$. -/
theorem variance_improvement_gaussian_mixture (yTarget m₀ : ℝ) (v₀ v : ℝ≥0) :
    improvementVariance yTarget m₀ (Real.sqrt ((v₀ + v : ℝ≥0) : ℝ)) =
      (∫ y, improvementVariance yTarget y (Real.sqrt (v : ℝ)) ∂gaussianReal m₀ v₀) +
        Var[fun y ↦ expectedImprovement yTarget y (Real.sqrt (v : ℝ)); gaussianReal m₀ v₀] := by
  have hcomp := gaussianLocationKernel_comp m₀ v₀ v
  have hmem : MemLp (fun z : ℝ ↦ max (yTarget - z) 0) 2
      (gaussianLocationKernel v ∘ₘ gaussianReal m₀ v₀) := by
    rw [hcomp]
    exact memLp_improvement_gaussianReal yTarget m₀ (v₀ + v)
  have hltv := Kernel.variance_comp (gaussianLocationKernel v) hmem
  rw [hcomp, variance_improvement_gaussianReal] at hltv
  simpa only [gaussianLocationKernel_apply, variance_improvement_gaussianReal,
    integral_improvement_gaussianReal] using hltv

/-- Strict variance reduction for Gaussian improvement under nondegenerate mean uncertainty:
whenever $v_0 > 0$, the expected conditional improvement variance is strictly smaller than the
marginal improvement variance. -/
theorem integral_improvementVariance_lt_of_pos (yTarget m₀ : ℝ) {v₀ : ℝ≥0} (hv₀ : 0 < v₀)
    (v : ℝ≥0) :
    (∫ y, improvementVariance yTarget y (Real.sqrt (v : ℝ)) ∂gaussianReal m₀ v₀) <
      improvementVariance yTarget m₀ (Real.sqrt ((v₀ + v : ℝ≥0) : ℝ)) := by
  rw [variance_improvement_gaussian_mixture yTarget m₀ v₀ v]
  suffices hpos :
      0 < Var[fun y ↦ expectedImprovement yTarget y (Real.sqrt (v : ℝ)); gaussianReal m₀ v₀] by
    linarith
  refine lt_of_le_of_ne (variance_nonneg _ _) ?_
  intro hzero
  have hmem : MemLp (fun y ↦ expectedImprovement yTarget y (Real.sqrt (v : ℝ))) 2
      (gaussianReal m₀ v₀) := by
    have hcomp := gaussianLocationKernel_comp m₀ v₀ v
    have hmem_z : MemLp (fun z : ℝ ↦ max (yTarget - z) 0) 2
        ((gaussianReal m₀ v₀).bind (gaussianLocationKernel v)) := by
      rw [show (gaussianReal m₀ v₀).bind (gaussianLocationKernel v) =
          gaussianLocationKernel v ∘ₘ gaussianReal m₀ v₀ from rfl, hcomp]
      exact memLp_improvement_gaussianReal yTarget m₀ (v₀ + v)
    have h := Kernel.memLp_integral (gaussianLocationKernel v) one_le_two hmem_z
    simpa only [gaussianLocationKernel_apply, integral_improvement_gaussianReal] using h
  have hae := ae_eq_integral_of_variance_eq_zero hmem hzero.symm
  set c : ℝ := ∫ y, expectedImprovement yTarget y (Real.sqrt (v : ℝ)) ∂gaussianReal m₀ v₀
  have hcont : Continuous (fun y : ℝ ↦ expectedImprovement yTarget y (Real.sqrt (v : ℝ))) := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp only [NNReal.coe_zero, Real.sqrt_zero, expectedImprovement_zero]
      exact (continuous_const.sub continuous_id).max continuous_const
    · have hs : 0 < Real.sqrt (v : ℝ) :=
        Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
      exact continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_expectedImprovement_mean yTarget y hs).continuousAt
  have hclosed : IsClosed {y : ℝ | expectedImprovement yTarget y (Real.sqrt (v : ℝ)) = c} :=
    isClosed_eq hcont continuous_const
  have hsupp_sub : (gaussianReal m₀ v₀).support ⊆
      {y : ℝ | expectedImprovement yTarget y (Real.sqrt (v : ℝ)) = c} :=
    Measure.support_subset_of_isClosed hclosed hae
  have hsupp : (gaussianReal m₀ v₀).support = univ := by
    rw [support_gaussianReal, ite_eq_right hv₀.ne']
  have hall : ∀ y : ℝ, expectedImprovement yTarget y (Real.sqrt (v : ℝ)) = c :=
    fun y ↦ hsupp_sub (by rw [hsupp]; trivial)
  rcases eq_or_ne v 0 with rfl | hv
  · have h1 := hall yTarget
    have h2 := hall (yTarget - 1)
    simp only [NNReal.coe_zero, Real.sqrt_zero, expectedImprovement_zero] at h1 h2
    norm_num at h1 h2
    linarith
  · have hs : 0 < Real.sqrt (v : ℝ) :=
      Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
    have hanti : StrictAnti (fun y : ℝ ↦ expectedImprovement yTarget y (Real.sqrt (v : ℝ))) :=
      strictAnti_of_deriv_neg fun y ↦ by
        rw [deriv_expectedImprovement_mean yTarget y hs]
        linarith [cdf_gaussianReal_pos 0 one_ne_zero
          (standardizedImprovement yTarget y (Real.sqrt (v : ℝ)))]
    have hlt := hanti (show (0 : ℝ) < 1 by norm_num)
    dsimp only at hlt
    rw [hall 0, hall 1] at hlt
    exact lt_irrefl c hlt

end LawOfTotalVarianceAndGaussianMixture

end ProbabilityTheory
