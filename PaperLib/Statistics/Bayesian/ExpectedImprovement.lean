module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Standardized Improvement, Expected Improvement, and Safe Acquisition Calculus

This module formalizes Gaussian Bayesian optimization acquisition functions directly on top of the
canonical standard normal cumulative distribution function
`ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)` and standard normal density
`ProbabilityTheory.gaussianPDFReal 0 1`:

1. **Standardized and Probability of Improvement (`ProbabilityTheory.standardizedImprovement`,
   `ProbabilityTheory.gaussianProbImprovement`)**: order equivalences, maximizer equivalence
   `IsMaxOn`, and affine location-scale invariance for $a > 0$.
2. **Unit and Expected Improvement (`ProbabilityTheory.unitExpectedImprovement`,
   `ProbabilityTheory.expectedImprovement`)**: Gaussian expectation representation on $\mathbb{R}$
   for $s \ge 0$, univariate Gaussian density integral on $(-\infty, y_{\mathrm{target}}]$ for
   $s > 0$, Lebesgue integrability of $\Phi$ on lower half-lines $(-\infty, z]$,
   integration-by-parts identity $\psi_{\mathrm{EI}}(z) = \int_{(-\infty, z]} \Phi(t)\,\mathrm{d}t$,
   exact partial
   derivatives (`HasDerivAt` and `deriv`) with respect to $y_{\mathrm{target}}$, $m$, and $s > 0$,
   global monotonicity in $y_{\mathrm{target}}$ and $m$, strict monotonicity in $s$ on
   $[0, \infty)$, and affine positive homogeneity for $a \ge 0$.
3. **Probit Pass Probability and Safe Expected Improvement (`ProbabilityTheory.probitPassProb`,
   `ProbabilityTheory.safeExpectedImprovement`)**: open-interval $(0, 1)$ bounds, evaluation $1/2$
   at $\mu_c = 0$, strict monotonicity in $\mu_c$, and unconstrained upper bounds.

## Main declarations

* `ProbabilityTheory.standardizedImprovement`: standardized improvement
  $Z(y_{\mathrm{target}}, m, s) = (y_{\mathrm{target}} - m) / s$.
* `ProbabilityTheory.gaussianProbImprovement`: Gaussian probability of improvement
  $\mathrm{PI}(y_{\mathrm{target}}, m, s) = \Phi(Z(y_{\mathrm{target}}, m, s))$.
* `ProbabilityTheory.unitExpectedImprovement`, `ProbabilityTheory.expectedImprovement`: unit
  expected improvement profile $\psi_{\mathrm{EI}}(z) = z\Phi(z) + \phi(z)$ and closed-form
  expected improvement $\mathrm{EI}(y_{\mathrm{target}}, m, s)$.
* `ProbabilityTheory.probitPassProb`, `ProbabilityTheory.safeExpectedImprovement`: probit pass
  probability $p_{\mathrm{pass}}(\mu_c, \Sigma_c)$ and safe expected improvement
  $\mathrm{SEI}(y_{\mathrm{target}}, m, s, \mu_c, \Sigma_c)$.
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set TauCeti.Probability
open scoped Topology NNReal

section StandardGaussianHelpers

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

private lemma tendsto_gaussianPDFReal_zero_one_atBot :
    Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) :=
  (tendsto_gaussianPDFReal_cocompact 0 1).mono_left atBot_le_cocompact

private lemma integral_Iic_neg_mul_gaussianPDFReal_zero_one (w : ℝ) :
    ∫ z in Iic w, -z * gaussianPDFReal 0 1 z = gaussianPDFReal 0 1 w := by
  have hderiv : ∀ z ∈ Iic w,
      HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
    intro z _
    simpa using hasDerivAt_gaussianPDFReal 0 1 z
  have hint : Integrable (fun z : ℝ ↦ -z * gaussianPDFReal 0 1 z) := by
    simpa [neg_mul] using (integrable_pow_mul_gaussianPDFReal_zero_one 1).neg
  rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint.integrableOn
    tendsto_gaussianPDFReal_zero_one_atBot, sub_zero]

private lemma integral_Iic_gaussianPDFReal_zero_one_eq_cdf (w : ℝ) :
    ∫ z in Iic w, gaussianPDFReal 0 1 z = cdf (gaussianReal 0 1) w := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun z _ ↦
      gaussianPDFReal_nonneg 0 1 z)]

private lemma cdf_gaussianReal_zero_one_le_exp {x : ℝ} (hx : x ≤ 0) :
    cdf (gaussianReal 0 1) x ≤ Real.exp (-x ^ 2 / 2) := by
  have hsg : HasSubgaussianMGF (fun t : ℝ ↦ -t) 1 (gaussianReal 0 1) := by
    have hX : HasSubgaussianMGF (fun t : ℝ ↦ t) 1 (gaussianReal 0 1) :=
      ⟨integrable_exp_mul_gaussianReal, fun t ↦ by simp [mgf_fun_id_gaussianReal]⟩
    exact hX.neg
  have hle := hsg.measure_ge_le (ε := -x) (neg_nonneg.mpr hx)
  have hset : {t : ℝ | -x ≤ -t} = Iic x := by
    ext t
    simp [neg_le_neg_iff]
  rw [hset, ← cdf_eq_real] at hle
  simpa using hle

end StandardGaussianHelpers

section StandardizedAndProbImprovement

/-- Standardized improvement $Z(y_{\mathrm{target}}, m, s) = (y_{\mathrm{target}} - m) / s$
(taking value $0$ when $s = 0$). -/
noncomputable def standardizedImprovement (yTarget m s : ℝ) : ℝ :=
  (yTarget - m) / s

/-- Unfolding equation for `ProbabilityTheory.standardizedImprovement`. -/
lemma standardizedImprovement_def (yTarget m s : ℝ) :
    standardizedImprovement yTarget m s = (yTarget - m) / s := rfl

/-- Standardized improvement vanishes when the target equals the predictive mean. -/
@[simp, grind =]
theorem standardizedImprovement_self (m s : ℝ) :
    standardizedImprovement m m s = 0 := by
  simp [standardizedImprovement_def]

/-- Standardized improvement vanishes when the predictive standard deviation is zero. -/
@[simp, grind =]
theorem standardizedImprovement_zero_stdDev (yTarget m : ℝ) :
    standardizedImprovement yTarget m 0 = 0 := by
  simp [standardizedImprovement_def]

/-- Gaussian probability of improvement
$\mathrm{PI}(y_{\mathrm{target}}, m, s) = \Phi(Z(y_{\mathrm{target}}, m, s))$, where
$\Phi = \mathrm{cdf}(\mathcal{N}(0, 1))$. -/
noncomputable def gaussianProbImprovement (yTarget m s : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (standardizedImprovement yTarget m s)

/-- Unfolding equation for `ProbabilityTheory.gaussianProbImprovement`. -/
lemma gaussianProbImprovement_def (yTarget m s : ℝ) :
    gaussianProbImprovement yTarget m s =
      cdf (gaussianReal 0 1) (standardizedImprovement yTarget m s) := rfl

/-- Gaussian probability of improvement equals $1 / 2$ when the target equals the mean. -/
@[simp, grind =]
theorem gaussianProbImprovement_self (m s : ℝ) :
    gaussianProbImprovement m m s = 1 / 2 := by
  simp [gaussianProbImprovement_def]

/-- Gaussian probability of improvement equals $1 / 2$ when the predictive standard deviation is
zero. -/
@[simp, grind =]
theorem gaussianProbImprovement_zero_stdDev (yTarget m : ℝ) :
    gaussianProbImprovement yTarget m 0 = 1 / 2 := by
  simp [gaussianProbImprovement_def]

/-- Strict positivity $0 < \mathrm{PI}(y_{\mathrm{target}}, m, s)$ everywhere. -/
theorem gaussianProbImprovement_pos (yTarget m s : ℝ) :
    0 < gaussianProbImprovement yTarget m s := by
  rw [gaussianProbImprovement_def]
  exact cdf_gaussianReal_pos 0 one_ne_zero _

/-- Strict upper bound $\mathrm{PI}(y_{\mathrm{target}}, m, s) < 1$ everywhere. -/
theorem gaussianProbImprovement_lt_one (yTarget m s : ℝ) :
    gaussianProbImprovement yTarget m s < 1 := by
  rw [gaussianProbImprovement_def]
  exact cdf_gaussianReal_lt_one 0 one_ne_zero _

/-- Order equivalence for `ProbabilityTheory.gaussianProbImprovement`:
$\mathrm{PI}(y_1, m_1, s_1) \le \mathrm{PI}(y_2, m_2, s_2) \iff
Z(y_1, m_1, s_1) \le Z(y_2, m_2, s_2)$. -/
theorem gaussianProbImprovement_le_iff (y₁ m₁ s₁ y₂ m₂ s₂ : ℝ) :
    gaussianProbImprovement y₁ m₁ s₁ ≤ gaussianProbImprovement y₂ m₂ s₂ ↔
      standardizedImprovement y₁ m₁ s₁ ≤ standardizedImprovement y₂ m₂ s₂ := by
  rw [gaussianProbImprovement_def, gaussianProbImprovement_def]
  exact (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le

/-- Strict order equivalence for `ProbabilityTheory.gaussianProbImprovement`:
$\mathrm{PI}(y_1, m_1, s_1) < \mathrm{PI}(y_2, m_2, s_2) \iff
Z(y_1, m_1, s_1) < Z(y_2, m_2, s_2)$. -/
theorem gaussianProbImprovement_lt_iff (y₁ m₁ s₁ y₂ m₂ s₂ : ℝ) :
    gaussianProbImprovement y₁ m₁ s₁ < gaussianProbImprovement y₂ m₂ s₂ ↔
      standardizedImprovement y₁ m₁ s₁ < standardizedImprovement y₂ m₂ s₂ := by
  rw [gaussianProbImprovement_def, gaussianProbImprovement_def]
  exact (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt

/-- Maximizer equivalence on an arbitrary domain $A \subseteq X$: $x^\star$ maximizes
`ProbabilityTheory.gaussianProbImprovement` over $A$ if and only if $x^\star$ maximizes
`ProbabilityTheory.standardizedImprovement` over $A$. -/
theorem isMaxOn_gaussianProbImprovement_iff {X : Type*} (y₀ μ σ : X → ℝ) (A : Set X) (xStar : X) :
    IsMaxOn (fun x ↦ gaussianProbImprovement (y₀ x) (μ x) (σ x)) A xStar ↔
      IsMaxOn (fun x ↦ standardizedImprovement (y₀ x) (μ x) (σ x)) A xStar := by
  simp only [IsMaxOn, IsMaxFilter, eventually_principal]
  exact forall₂_congr fun x _ ↦
    gaussianProbImprovement_le_iff (y₀ x) (μ x) (σ x) (y₀ xStar) (μ xStar) (σ xStar)

/-- Exact affine location-scale invariance of `ProbabilityTheory.standardizedImprovement` for
$a > 0$: $Z(a y_{\mathrm{target}} + b, a m + b, a s) = Z(y_{\mathrm{target}}, m, s)$. -/
theorem standardizedImprovement_affine (yTarget m s : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    standardizedImprovement (a * yTarget + b) (a * m + b) (a * s) =
      standardizedImprovement yTarget m s := by
  rw [standardizedImprovement_def, standardizedImprovement_def]
  have hsub : a * yTarget + b - (a * m + b) = a * (yTarget - m) := by ring
  rw [hsub, mul_div_mul_left _ _ ha.ne']

/-- Exact affine location-scale invariance of `ProbabilityTheory.gaussianProbImprovement` for
$a > 0$: $\mathrm{PI}(a y_{\mathrm{target}} + b, a m + b, a s) =
\mathrm{PI}(y_{\mathrm{target}}, m, s)$. -/
theorem gaussianProbImprovement_affine (yTarget m s : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    gaussianProbImprovement (a * yTarget + b) (a * m + b) (a * s) =
      gaussianProbImprovement yTarget m s := by
  rw [gaussianProbImprovement_def, gaussianProbImprovement_def,
    standardizedImprovement_affine yTarget m s ha b]

end StandardizedAndProbImprovement

section UnitAndExpectedImprovement

/-- Unit expected improvement profile $\psi_{\mathrm{EI}}(z) = z \Phi(z) + \phi(z)$ for
$z \in \mathbb{R}$, where $\Phi = \mathrm{cdf}(\mathcal{N}(0, 1))$ and
$\phi = \mathrm{gaussianPDFReal}(0, 1)$. -/
noncomputable def unitExpectedImprovement (z : ℝ) : ℝ :=
  z * cdf (gaussianReal 0 1) z + gaussianPDFReal 0 1 z

/-- Unfolding equation for `ProbabilityTheory.unitExpectedImprovement`. -/
lemma unitExpectedImprovement_def (z : ℝ) :
    unitExpectedImprovement z = z * cdf (gaussianReal 0 1) z + gaussianPDFReal 0 1 z := rfl

/-- Evaluation of `ProbabilityTheory.unitExpectedImprovement` at zero:
$\psi_{\mathrm{EI}}(0) = (2\pi)^{-1/2}$. -/
@[simp, grind =]
lemma unitExpectedImprovement_zero :
    unitExpectedImprovement 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  simp [unitExpectedImprovement_def]

/-- Integral representation of the unit expected improvement profile:
$\psi_{\mathrm{EI}}(w) = \int_{(-\infty, w]} (w - z) \phi(z)\,\mathrm{d}z$. -/
theorem unitExpectedImprovement_eq_setIntegral_Iic (w : ℝ) :
    unitExpectedImprovement w = ∫ z in Iic w, (w - z) * gaussianPDFReal 0 1 z := by
  have h1 : IntegrableOn (fun z ↦ w * gaussianPDFReal 0 1 z) (Iic w) :=
    ((integrable_gaussianPDFReal 0 1).const_mul w).integrableOn
  have h2 : IntegrableOn (fun z ↦ -z * gaussianPDFReal 0 1 z) (Iic w) := by
    simpa [neg_mul] using (integrable_pow_mul_gaussianPDFReal_zero_one 1).neg.integrableOn
  have hfun : (fun z ↦ (w - z) * gaussianPDFReal 0 1 z) =
      fun z ↦ w * gaussianPDFReal 0 1 z + -z * gaussianPDFReal 0 1 z := by
    ext z
    ring
  rw [hfun, integral_add h1 h2, integral_const_mul, integral_Iic_gaussianPDFReal_zero_one_eq_cdf,
    integral_Iic_neg_mul_gaussianPDFReal_zero_one, unitExpectedImprovement_def]

/-- Strict positivity of the unit expected improvement profile for every $w \in \mathbb{R}$. -/
theorem unitExpectedImprovement_pos (w : ℝ) : 0 < unitExpectedImprovement w := by
  rw [unitExpectedImprovement_eq_setIntegral_Iic]
  have hint : Integrable (fun z ↦ (w - z) * gaussianPDFReal 0 1 z) := by
    have hfun : (fun z ↦ (w - z) * gaussianPDFReal 0 1 z) =
        fun z ↦ w * gaussianPDFReal 0 1 z - z * gaussianPDFReal 0 1 z := by
      ext z
      ring
    rw [hfun]
    exact ((integrable_gaussianPDFReal 0 1).const_mul w).sub
      (by simpa using integrable_pow_mul_gaussianPDFReal_zero_one 1)
  have hsub := intervalIntegral.integral_Iic_sub_Iic (a := w - 1) (b := w)
    hint.integrableOn hint.integrableOn
  have hleft : 0 ≤ ∫ z in Iic (w - 1), (w - z) * gaussianPDFReal 0 1 z :=
    setIntegral_nonneg measurableSet_Iic fun z hz ↦
      mul_nonneg (by linarith [mem_Iic.mp hz]) (gaussianPDFReal_nonneg 0 1 z)
  have hcont : Continuous fun z : ℝ ↦ (w - z) * gaussianPDFReal 0 1 z := by
    rw [funext gaussianPDFReal_zero_one]
    fun_prop
  have hmid : 0 < ∫ z in (w - 1)..w, (w - z) * gaussianPDFReal 0 1 z :=
    intervalIntegral.integral_pos (by linarith) hcont.continuousOn
      (fun z hz ↦ mul_nonneg (by linarith [hz.2]) (gaussianPDFReal_nonneg 0 1 z))
      ⟨w - 1, left_mem_Icc.mpr (by linarith), by
        simpa using gaussianPDFReal_pos 0 1 (w - 1) one_ne_zero⟩
  linarith

/-- Derivative of the unit expected improvement profile:
$\psi_{\mathrm{EI}}'(w) = \Phi(w)$. -/
theorem hasDerivAt_unitExpectedImprovement (w : ℝ) :
    HasDerivAt unitExpectedImprovement (cdf (gaussianReal 0 1) w) w := by
  have hmul : HasDerivAt (fun u : ℝ ↦ u * cdf (gaussianReal 0 1) u)
      (1 * cdf (gaussianReal 0 1) w + w * gaussianPDFReal 0 1 w) w :=
    (hasDerivAt_id w).mul (hasDerivAt_cdf_gaussianReal 0 one_ne_zero w)
  have hpdf : HasDerivAt (gaussianPDFReal 0 1) (-w * gaussianPDFReal 0 1 w) w := by
    simpa using hasDerivAt_gaussianPDFReal 0 1 w
  have hsum := hmul.add hpdf
  have hval : 1 * cdf (gaussianReal 0 1) w + w * gaussianPDFReal 0 1 w +
      -w * gaussianPDFReal 0 1 w = cdf (gaussianReal 0 1) w := by ring
  rw [hval] at hsum
  exact hsum

/-- Symmetry relation $\psi_{\mathrm{EI}}(w) - w = \psi_{\mathrm{EI}}(-w)$ for the unit expected
improvement profile. -/
theorem unitExpectedImprovement_sub_self (w : ℝ) :
    unitExpectedImprovement w - w = unitExpectedImprovement (-w) := by
  rw [unitExpectedImprovement_def, unitExpectedImprovement_def, cdf_gaussianReal_zero_one_neg,
    gaussianPDFReal_zero_neg]
  ring

/-- Strict lower bound $\max(w, 0) < \psi_{\mathrm{EI}}(w)$ for every $w \in \mathbb{R}$. -/
theorem max_zero_lt_unitExpectedImprovement (w : ℝ) :
    max w 0 < unitExpectedImprovement w := by
  rcases le_or_gt w 0 with hw | hw
  · rw [max_eq_right hw]
    exact unitExpectedImprovement_pos w
  · rw [max_eq_left hw.le]
    linarith [unitExpectedImprovement_sub_self w, unitExpectedImprovement_pos (-w)]

/-- Closed-form Expected Improvement acquisition function
$\mathrm{EI}(y_{\mathrm{target}}, m, s) =
(y_{\mathrm{target}} - m)\Phi(Z(y_{\mathrm{target}}, m, s)) + s\phi(Z(y_{\mathrm{target}}, m, s))$
for $s > 0$, and $\max(y_{\mathrm{target}} - m, 0)$ for $s \le 0$. -/
noncomputable def expectedImprovement (yTarget m s : ℝ) : ℝ :=
  if 0 < s then
    (yTarget - m) * cdf (gaussianReal 0 1) (standardizedImprovement yTarget m s) +
      s * gaussianPDFReal 0 1 (standardizedImprovement yTarget m s)
  else
    max (yTarget - m) 0

/-- Unfolding equation for `ProbabilityTheory.expectedImprovement`. -/
lemma expectedImprovement_def (yTarget m s : ℝ) :
    expectedImprovement yTarget m s =
      if 0 < s then
        (yTarget - m) * cdf (gaussianReal 0 1) (standardizedImprovement yTarget m s) +
          s * gaussianPDFReal 0 1 (standardizedImprovement yTarget m s)
      else
        max (yTarget - m) 0 := rfl

/-- Formula for `ProbabilityTheory.expectedImprovement` when $s > 0$. -/
theorem expectedImprovement_of_pos {s : ℝ} (hs : 0 < s) (yTarget m : ℝ) :
    expectedImprovement yTarget m s =
      (yTarget - m) * cdf (gaussianReal 0 1) (standardizedImprovement yTarget m s) +
        s * gaussianPDFReal 0 1 (standardizedImprovement yTarget m s) := by
  simp [expectedImprovement_def, hs]

/-- Formula for `ProbabilityTheory.expectedImprovement` when $s \le 0$. -/
theorem expectedImprovement_of_nonpos {s : ℝ} (hs : s ≤ 0) (yTarget m : ℝ) :
    expectedImprovement yTarget m s = max (yTarget - m) 0 := by
  simp [expectedImprovement_def, not_lt.mpr hs]

/-- At zero predictive standard deviation, `ProbabilityTheory.expectedImprovement` reduces to
$\max(y_{\mathrm{target}} - m, 0)$. -/
@[simp, grind =]
theorem expectedImprovement_zero (yTarget m : ℝ) :
    expectedImprovement yTarget m 0 = max (yTarget - m) 0 :=
  expectedImprovement_of_nonpos le_rfl yTarget m

/-- Representation of `ProbabilityTheory.expectedImprovement` for $s > 0$ via the unit profile:
$\mathrm{EI}(y_{\mathrm{target}}, m, s) = s \, \psi_{\mathrm{EI}}(Z(y_{\mathrm{target}}, m, s))$. -/
theorem expectedImprovement_eq_mul_unitExpectedImprovement {s : ℝ} (hs : 0 < s) (yTarget m : ℝ) :
    expectedImprovement yTarget m s =
      s * unitExpectedImprovement (standardizedImprovement yTarget m s) := by
  rw [expectedImprovement_of_pos hs, unitExpectedImprovement_def, standardizedImprovement_def]
  field_simp

/-- Unconditional Lebesgue integrability of the Gaussian improvement integrand
$z \mapsto \max(y_{\mathrm{target}} - (m + s z), 0) \phi(z)$ for all
$y_{\mathrm{target}}, m, s \in \mathbb{R}$. -/
theorem integrable_improvement_mul_gaussianPDFReal (yTarget m s : ℝ) :
    Integrable (fun z : ℝ ↦ max (yTarget - (m + s * z)) 0 * gaussianPDFReal 0 1 z) := by
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ ↦ max (yTarget - (m + s * z)) 0 * gaussianPDFReal 0 1 z) volume := by
    have hpdf_meas : Measurable (gaussianPDFReal 0 1) := measurable_gaussianPDFReal 0 1
    exact ((continuous_const.sub (continuous_const.add
      (continuous_const.mul continuous_id))).max continuous_const).measurable.mul
        hpdf_meas |>.aestronglyMeasurable
  have hdom : Integrable (fun z : ℝ ↦
      (|yTarget - m| + |s|) * gaussianPDFReal 0 1 z +
        |s| * (z ^ 2 * gaussianPDFReal 0 1 z)) :=
    ((integrable_gaussianPDFReal 0 1).const_mul _).add
      ((integrable_pow_mul_gaussianPDFReal_zero_one 2).const_mul _)
  refine hdom.mono' hmeas (Eventually.of_forall fun z ↦ ?_)
  have hz : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  have hmax : |max (yTarget - (m + s * z)) 0| ≤ |yTarget - m| + |s| * (1 + z ^ 2) := by
    have h0 : 0 ≤ max (yTarget - (m + s * z)) 0 := le_max_right _ _
    rw [abs_of_nonneg h0]
    rcases le_total (yTarget - (m + s * z)) 0 with hle | hge
    · rw [max_eq_right hle]
      positivity
    · rw [max_eq_left hge]
      have htri : yTarget - (m + s * z) ≤ |yTarget - m| + |s| * |z| := by
        have h1 : yTarget - m ≤ |yTarget - m| := le_abs_self _
        have h2 : -(s * z) ≤ |s * z| := neg_le_abs _
        rw [abs_mul] at h2
        linarith
      nlinarith [abs_nonneg s]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianPDFReal_pos 0 1 z one_ne_zero)]
  calc
    |max (yTarget - (m + s * z)) 0| * gaussianPDFReal 0 1 z ≤
        (|yTarget - m| + |s| * (1 + z ^ 2)) * gaussianPDFReal 0 1 z :=
      mul_le_mul_of_nonneg_right hmax (gaussianPDFReal_nonneg 0 1 z)
    _ = (|yTarget - m| + |s|) * gaussianPDFReal 0 1 z +
          |s| * (z ^ 2 * gaussianPDFReal 0 1 z) := by ring

/-- Exact Gaussian integral identity for `ProbabilityTheory.expectedImprovement` when $s > 0$:
$\mathrm{EI}(y_{\mathrm{target}}, m, s) =
\int_{\mathbb{R}} \max(y_{\mathrm{target}} - (m + s z), 0) \phi(z)\,\mathrm{d}z$. -/
theorem expectedImprovement_eq_integral_of_pos (yTarget m : ℝ) {s : ℝ} (hs : 0 < s) :
    expectedImprovement yTarget m s =
      ∫ z : ℝ, max (yTarget - (m + s * z)) 0 * gaussianPDFReal 0 1 z := by
  set w := standardizedImprovement yTarget m s
  have hw_def : w = (yTarget - m) / s := rfl
  have hint := integrable_improvement_mul_gaussianPDFReal yTarget m s
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := w)
    hint.integrableOn hint.integrableOn
  have hIoi : ∫ z in Ioi w, max (yTarget - (m + s * z)) 0 * gaussianPDFReal 0 1 z = 0 := by
    have hzero : EqOn (fun z ↦ max (yTarget - (m + s * z)) 0 * gaussianPDFReal 0 1 z)
        (fun _ ↦ 0) (Ioi w) := by
      intro z hz
      have hzw : (yTarget - m) / s < z := by simpa [hw_def] using mem_Ioi.mp hz
      have hsw : yTarget - m < z * s := (div_lt_iff₀ hs).mp hzw
      have hneg : yTarget - (m + s * z) ≤ 0 := by linarith
      simp [max_eq_right hneg]
    rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
  have hIic : ∫ z in Iic w, max (yTarget - (m + s * z)) 0 * gaussianPDFReal 0 1 z =
      s * unitExpectedImprovement w := by
    have heq : EqOn (fun z ↦ max (yTarget - (m + s * z)) 0 * gaussianPDFReal 0 1 z)
        (fun z ↦ s * ((w - z) * gaussianPDFReal 0 1 z)) (Iic w) := by
      intro z hz
      have hzw : z ≤ (yTarget - m) / s := by simpa [hw_def] using mem_Iic.mp hz
      have hsw : z * s ≤ yTarget - m := (le_div_iff₀ hs).mp hzw
      have hnonneg : 0 ≤ yTarget - (m + s * z) := by linarith
      dsimp only
      rw [max_eq_left hnonneg]
      have hw_eq : s * (w - z) = yTarget - (m + s * z) := by
        have hws : s * w = yTarget - m := by rw [hw_def]; exact mul_div_cancel₀ _ hs.ne'
        linarith
      calc
        (yTarget - (m + s * z)) * gaussianPDFReal 0 1 z =
            (s * (w - z)) * gaussianPDFReal 0 1 z := by rw [hw_eq]
        _ = s * ((w - z) * gaussianPDFReal 0 1 z) := by ring
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_const_mul,
      ← unitExpectedImprovement_eq_setIntegral_Iic]
  rw [expectedImprovement_eq_mul_unitExpectedImprovement hs, ← hsplit, hIic, hIoi, add_zero]

/-- Exact Gaussian expectation representation of `ProbabilityTheory.expectedImprovement` for all
$s \ge 0$ (including deterministic reduction at $s = 0$). -/
theorem expectedImprovement_eq_integral_of_nonneg (yTarget m : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    expectedImprovement yTarget m s =
      ∫ z : ℝ, max (yTarget - (m + s * z)) 0 * gaussianPDFReal 0 1 z := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  · exact expectedImprovement_eq_integral_of_pos yTarget m hpos

/-- Nonnegativity of `ProbabilityTheory.expectedImprovement` for all
$y_{\mathrm{target}}, m, s \in \mathbb{R}$. -/
theorem expectedImprovement_nonneg (yTarget m s : ℝ) :
    0 ≤ expectedImprovement yTarget m s := by
  by_cases hs : 0 < s
  · rw [expectedImprovement_eq_mul_unitExpectedImprovement hs]
    exact mul_nonneg hs.le (unitExpectedImprovement_pos _).le
  · rw [expectedImprovement_of_nonpos (not_lt.mp hs)]
    exact le_max_right _ _

/-- Strict positivity of `ProbabilityTheory.expectedImprovement` whenever $s > 0$. -/
theorem expectedImprovement_pos (yTarget m : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < expectedImprovement yTarget m s := by
  rw [expectedImprovement_eq_mul_unitExpectedImprovement hs]
  exact mul_pos hs (unitExpectedImprovement_pos _)

/-- Univariate Gaussian density-integral representation of `ProbabilityTheory.expectedImprovement`
on $(-\infty, y_{\mathrm{target}}]$ when $s > 0$:
$\mathrm{EI}(y_{\mathrm{target}}, m, s) =
\int_{(-\infty, y_{\mathrm{target}}]} (y_{\mathrm{target}} - t)\,\phi_{s^2}(t - m)\,\mathrm{d}t$. -/
theorem expectedImprovement_eq_setIntegral_gaussianPDFReal (yTarget m : ℝ) {s : ℝ} (hs : 0 < s) :
    expectedImprovement yTarget m s =
      ∫ t in Iic yTarget, (yTarget - t) * gaussianPDFReal m (Real.toNNReal (s ^ 2)) t := by
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hpdf : ∀ z : ℝ,
      s * gaussianPDFReal m (Real.toNNReal (s ^ 2)) (m + s * z) = gaussianPDFReal 0 1 z := by
    intro z
    rw [gaussianPDFReal_eq_gaussianPDFReal_zero_one, Real.coe_toNNReal _ hs2,
      Real.sqrt_sq hs.le, add_sub_cancel_left, mul_div_cancel_left₀ z hs.ne',
      mul_div_cancel₀ _ hs.ne']
  let g : ℝ → ℝ :=
    (Iic yTarget).indicator fun t ↦ (yTarget - t) * gaussianPDFReal m (Real.toNNReal (s ^ 2)) t
  have hg :
      (∫ t in Iic yTarget, (yTarget - t) * gaussianPDFReal m (Real.toNNReal (s ^ 2)) t) =
        ∫ t : ℝ, g t :=
    (integral_indicator measurableSet_Iic).symm
  have hshift : ∫ t : ℝ, g t = ∫ u : ℝ, g (m + u) := (integral_add_left_eq_self g m).symm
  have hscale := Measure.integral_comp_mul_left (fun u ↦ g (m + u)) s
  rw [abs_inv, abs_of_pos hs, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hs.ne',
    ← integral_const_mul] at hscale
  rw [expectedImprovement_eq_integral_of_pos yTarget m hs, hg, hshift, ← hscale]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [g]
  by_cases hz : m + s * z ≤ yTarget
  · have hnonneg : 0 ≤ yTarget - (m + s * z) := sub_nonneg.mpr hz
    rw [indicator_of_mem (mem_Iic.mpr hz), max_eq_left hnonneg]
    calc
      (yTarget - (m + s * z)) * gaussianPDFReal 0 1 z =
          (yTarget - (m + s * z)) *
            (s * gaussianPDFReal m (Real.toNNReal (s ^ 2)) (m + s * z)) := by
        rw [hpdf z]
      _ = s * ((yTarget - (m + s * z)) *
            gaussianPDFReal m (Real.toNNReal (s ^ 2)) (m + s * z)) := by ring
  · have hneg : yTarget - (m + s * z) ≤ 0 := by linarith
    rw [indicator_of_notMem (by simpa [mem_Iic] using hz), max_eq_right hneg, zero_mul, mul_zero]

/-- Lebesgue integrability of the standard Gaussian CDF $\Phi = \mathrm{cdf}(\mathcal{N}(0, 1))$ on
every lower half-line $(-\infty, z]$. -/
theorem integrableOn_cdf_gaussianReal_zero_one_Iic (z : ℝ) :
    IntegrableOn (cdf (gaussianReal 0 1)) (Iic z) := by
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hneg : IntegrableOn (cdf (gaussianReal 0 1)) (Iic 0) := by
    have hdom : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 2) * t ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity)
    refine hdom.integrableOn.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (cdf_gaussianReal_pos 0 one_ne_zero t),
      show -(1 / 2 : ℝ) * t ^ 2 = -t ^ 2 / 2 by ring]
    exact cdf_gaussianReal_zero_one_le_exp (mem_Iic.mp ht)
  rcases le_total z 0 with hz | hz
  · exact hneg.mono_set (Iic_subset_Iic.mpr hz)
  · have hcompact : IntegrableOn (cdf (gaussianReal 0 1)) (Ioc 0 z) :=
      hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← Iic_union_Ioc_eq_Iic hz]
    exact hneg.union hcompact

/-- Integration-by-parts representation of `ProbabilityTheory.unitExpectedImprovement`:
$\psi_{\mathrm{EI}}(z) = \int_{(-\infty, z]} \Phi(t)\,\mathrm{d}t$. -/
theorem unitExpectedImprovement_eq_setIntegral_cdf (z : ℝ) :
    unitExpectedImprovement z = ∫ t in Iic z, cdf (gaussianReal 0 1) t := by
  have hbot : Tendsto unitExpectedImprovement atBot (𝓝 0) := by
    have hmul_bot : Tendsto (fun u : ℝ ↦ u * cdf (gaussianReal 0 1) u) atBot (𝓝 0) := by
      have hmul : Tendsto (fun u : ℝ ↦ u * gaussianPDFReal 0 1 u) atBot (𝓝 0) :=
        (tendsto_mul_gaussianPDFReal_cocompact 0 1).mono_left atBot_le_cocompact
      have hdom : Tendsto (fun u : ℝ ↦ Real.sqrt (2 * Real.pi) * ‖u * gaussianPDFReal 0 1 u‖)
          atBot (𝓝 0) := by
        simpa using hmul.norm.const_mul (Real.sqrt (2 * Real.pi))
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_le_atBot (0 : ℝ)] with u hu
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (cdf_gaussianReal_pos 0 one_ne_zero u),
        abs_of_pos (gaussianPDFReal_pos 0 1 u one_ne_zero), gaussianPDFReal_zero_one]
      have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      calc
        |u| * cdf (gaussianReal 0 1) u ≤ |u| * Real.exp (-u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (cdf_gaussianReal_zero_one_le_exp hu) (abs_nonneg u)
        _ = Real.sqrt (2 * Real.pi) *
            (|u| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)))) := by
          rw [show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring]
          field_simp [hsqrt.ne']
    have hsum := hmul_bot.add tendsto_gaussianPDFReal_zero_one_atBot
    rw [add_zero] at hsum
    exact hsum.congr fun u ↦ (unitExpectedImprovement_def u).symm
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (a := z)
    (fun u _ ↦ hasDerivAt_unitExpectedImprovement u)
    (integrableOn_cdf_gaussianReal_zero_one_Iic z) hbot
  linarith

/-- Integrated-CDF representation of `ProbabilityTheory.expectedImprovement` for $s > 0$:
$\mathrm{EI}(y_{\mathrm{target}}, m, s) =
s \int_{(-\infty, Z(y_{\mathrm{target}}, m, s)]} \Phi(t)\,\mathrm{d}t$. -/
theorem expectedImprovement_eq_mul_setIntegral_cdf (yTarget m : ℝ) {s : ℝ} (hs : 0 < s) :
    expectedImprovement yTarget m s =
      s * ∫ t in Iic (standardizedImprovement yTarget m s), cdf (gaussianReal 0 1) t := by
  rw [expectedImprovement_eq_mul_unitExpectedImprovement hs,
    unitExpectedImprovement_eq_setIntegral_cdf]

end UnitAndExpectedImprovement

section ExpectedImprovementDerivativesAndMonotonicity

/-- Exact partial derivative (`HasDerivAt`) of `ProbabilityTheory.expectedImprovement` with respect
to $y_{\mathrm{target}}$ for $s > 0$:
$\partial_{y_{\mathrm{target}}} \mathrm{EI}(y_{\mathrm{target}}, m, s) =
\Phi(Z(y_{\mathrm{target}}, m, s))$. -/
theorem hasDerivAt_expectedImprovement_yTarget (yTarget m : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y' ↦ expectedImprovement y' m s)
      (cdf (gaussianReal 0 1) (standardizedImprovement yTarget m s)) yTarget := by
  have hfun : (fun y' ↦ expectedImprovement y' m s) =
      fun y' ↦ s * unitExpectedImprovement ((y' - m) / s) :=
    funext fun y' ↦ expectedImprovement_eq_mul_unitExpectedImprovement hs y' m
  rw [hfun, standardizedImprovement_def]
  have hlin : HasDerivAt (fun y' : ℝ ↦ (y' - m) / s) (1 / s) yTarget :=
    ((hasDerivAt_id yTarget).sub_const m).div_const s
  have hcomp : HasDerivAt (unitExpectedImprovement ∘ fun y' : ℝ ↦ (y' - m) / s)
      (cdf (gaussianReal 0 1) ((yTarget - m) / s) * (1 / s)) yTarget :=
    HasDerivAt.comp yTarget (hasDerivAt_unitExpectedImprovement ((yTarget - m) / s)) hlin
  have hmul := hcomp.const_mul s
  have hval : s * (cdf (gaussianReal 0 1) ((yTarget - m) / s) * (1 / s)) =
      cdf (gaussianReal 0 1) ((yTarget - m) / s) := by field_simp
  rwa [hval] at hmul

/-- Exact `deriv` of `ProbabilityTheory.expectedImprovement` with respect to $y_{\mathrm{target}}$
for $s > 0$. -/
theorem deriv_expectedImprovement_yTarget (yTarget m : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (fun y' ↦ expectedImprovement y' m s) yTarget =
      cdf (gaussianReal 0 1) (standardizedImprovement yTarget m s) :=
  (hasDerivAt_expectedImprovement_yTarget yTarget m hs).deriv

/-- Exact partial derivative (`HasDerivAt`) of `ProbabilityTheory.expectedImprovement` with respect
to the predictive mean $m$ for $s > 0$:
$\partial_m \mathrm{EI}(y_{\mathrm{target}}, m, s) = -\Phi(Z(y_{\mathrm{target}}, m, s))$. -/
theorem hasDerivAt_expectedImprovement_mean (yTarget m : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun m' ↦ expectedImprovement yTarget m' s)
      (-cdf (gaussianReal 0 1) (standardizedImprovement yTarget m s)) m := by
  have hfun : (fun m' ↦ expectedImprovement yTarget m' s) =
      fun m' ↦ s * unitExpectedImprovement ((yTarget - m') / s) :=
    funext fun m' ↦ expectedImprovement_eq_mul_unitExpectedImprovement hs yTarget m'
  rw [hfun, standardizedImprovement_def]
  have hlin : HasDerivAt (fun m' : ℝ ↦ (yTarget - m') / s) ((0 - 1) / s) m :=
    ((hasDerivAt_const m yTarget).sub (hasDerivAt_id m)).div_const s
  have hcomp : HasDerivAt (unitExpectedImprovement ∘ fun m' : ℝ ↦ (yTarget - m') / s)
      (cdf (gaussianReal 0 1) ((yTarget - m) / s) * ((0 - 1) / s)) m :=
    HasDerivAt.comp m (hasDerivAt_unitExpectedImprovement ((yTarget - m) / s)) hlin
  have hmul := hcomp.const_mul s
  have hval : s * (cdf (gaussianReal 0 1) ((yTarget - m) / s) * ((0 - 1) / s)) =
      -cdf (gaussianReal 0 1) ((yTarget - m) / s) := by
    field_simp
    ring
  rwa [hval] at hmul

/-- Exact `deriv` of `ProbabilityTheory.expectedImprovement` with respect to the predictive mean
$m$ for $s > 0$. -/
theorem deriv_expectedImprovement_mean (yTarget m : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (fun m' ↦ expectedImprovement yTarget m' s) m =
      -cdf (gaussianReal 0 1) (standardizedImprovement yTarget m s) :=
  (hasDerivAt_expectedImprovement_mean yTarget m hs).deriv

/-- Exact partial derivative (`HasDerivAt`) of `ProbabilityTheory.expectedImprovement` with respect
to the predictive standard deviation $s > 0$:
$\partial_s \mathrm{EI}(y_{\mathrm{target}}, m, s) = \phi(Z(y_{\mathrm{target}}, m, s)) > 0$. -/
theorem hasDerivAt_expectedImprovement_stdDev (yTarget m : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (expectedImprovement yTarget m)
      (gaussianPDFReal 0 1 (standardizedImprovement yTarget m s)) s := by
  rw [standardizedImprovement_def]
  set d := yTarget - m
  have hdiv : HasDerivAt (fun s' : ℝ ↦ d / s') (-(d / s ^ 2)) s := by
    simpa [div_eq_mul_inv, neg_mul, mul_neg, sq] using (hasDerivAt_inv hs.ne').const_mul d
  have hcdf : HasDerivAt (cdf (gaussianReal 0 1) ∘ fun s' : ℝ ↦ d / s')
      (gaussianPDFReal 0 1 (d / s) * -(d / s ^ 2)) s :=
    HasDerivAt.comp s (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (d / s)) hdiv
  have hpdf_pt : HasDerivAt (gaussianPDFReal 0 1) (-(d / s) * gaussianPDFReal 0 1 (d / s))
      (d / s) := by
    simpa using hasDerivAt_gaussianPDFReal 0 1 (d / s)
  have hpdf : HasDerivAt (gaussianPDFReal 0 1 ∘ fun s' : ℝ ↦ d / s')
      ((-(d / s) * gaussianPDFReal 0 1 (d / s)) * -(d / s ^ 2)) s :=
    HasDerivAt.comp s hpdf_pt hdiv
  have hcomb : HasDerivAt
      (fun s' : ℝ ↦ d * cdf (gaussianReal 0 1) (d / s') + s' * gaussianPDFReal 0 1 (d / s'))
      (d * (gaussianPDFReal 0 1 (d / s) * -(d / s ^ 2)) +
        (1 * gaussianPDFReal 0 1 (d / s) +
          s * ((-(d / s) * gaussianPDFReal 0 1 (d / s)) * -(d / s ^ 2)))) s :=
    (hcdf.const_mul d).add ((hasDerivAt_id s).mul hpdf)
  have hval : d * (gaussianPDFReal 0 1 (d / s) * -(d / s ^ 2)) +
      (1 * gaussianPDFReal 0 1 (d / s) +
        s * ((-(d / s) * gaussianPDFReal 0 1 (d / s)) * -(d / s ^ 2))) =
      gaussianPDFReal 0 1 (d / s) := by
    generalize gaussianPDFReal 0 1 (d / s) = p
    field_simp
    ring
  rw [hval] at hcomb
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with s' hs'
  exact expectedImprovement_of_pos hs' yTarget m

/-- Exact `deriv` of `ProbabilityTheory.expectedImprovement` with respect to the predictive standard
deviation $s > 0$. -/
theorem deriv_expectedImprovement_stdDev (yTarget m : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (expectedImprovement yTarget m) s =
      gaussianPDFReal 0 1 (standardizedImprovement yTarget m s) :=
  (hasDerivAt_expectedImprovement_stdDev yTarget m hs).deriv

/-- Monotonicity of `ProbabilityTheory.expectedImprovement` in the target threshold
$y_{\mathrm{target}}$. -/
theorem expectedImprovement_mono_yTarget (m s : ℝ) :
    Monotone (fun yTarget ↦ expectedImprovement yTarget m s) := by
  by_cases hs : 0 < s
  · refine (strictMono_of_deriv_pos fun yTarget ↦ ?_).monotone
    rw [deriv_expectedImprovement_yTarget yTarget m hs]
    exact cdf_gaussianReal_pos 0 one_ne_zero _
  · intro y₁ y₂ hy
    simp only [expectedImprovement_of_nonpos (not_lt.mp hs)]
    exact max_le_max_right 0 (by linarith)

/-- Antitonicity of `ProbabilityTheory.expectedImprovement` in the predictive mean $m$. -/
theorem expectedImprovement_anti_mean (yTarget s : ℝ) :
    Antitone (fun m ↦ expectedImprovement yTarget m s) := by
  by_cases hs : 0 < s
  · refine (strictAnti_of_deriv_neg fun m ↦ ?_).antitone
    rw [deriv_expectedImprovement_mean yTarget m hs]
    linarith [cdf_gaussianReal_pos 0 one_ne_zero (standardizedImprovement yTarget m s)]
  · intro m₁ m₂ hm
    simp only [expectedImprovement_of_nonpos (not_lt.mp hs)]
    exact max_le_max_right 0 (by linarith)

/-- Strict monotonicity of `ProbabilityTheory.expectedImprovement` with respect to the predictive
standard deviation $s$ on $[0, \infty)$. -/
theorem strictMonoOn_expectedImprovement_stdDev (yTarget m : ℝ) :
    StrictMonoOn (expectedImprovement yTarget m) (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hs₁_nn : 0 ≤ s₁ := mem_Ici.mp hs₁
  have hs₂_pos : 0 < s₂ := hs₁_nn.trans_lt hlt
  rcases eq_or_lt_of_le hs₁_nn with rfl | hs₁_pos
  · rw [expectedImprovement_zero, expectedImprovement_eq_mul_unitExpectedImprovement hs₂_pos,
      standardizedImprovement_def]
    have hmax : max (yTarget - m) 0 = s₂ * max ((yTarget - m) / s₂) 0 := by
      rcases le_total (yTarget - m) 0 with hle | hge
      · have hdiv : (yTarget - m) / s₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hs₂_pos.le
        rw [max_eq_right hle, max_eq_right hdiv, mul_zero]
      · have hdiv : 0 ≤ (yTarget - m) / s₂ := div_nonneg hge hs₂_pos.le
        rw [max_eq_left hge, max_eq_left hdiv, mul_div_cancel₀ _ hs₂_pos.ne']
    rw [hmax]
    exact mul_lt_mul_of_pos_left (max_zero_lt_unitExpectedImprovement _) hs₂_pos
  · have hStrictPos : StrictMonoOn (expectedImprovement yTarget m) (Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
      · intro s hs
        exact (hasDerivAt_expectedImprovement_stdDev yTarget m hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ioi] at hs
        rw [deriv_expectedImprovement_stdDev yTarget m hs]
        exact gaussianPDFReal_pos 0 1 _ one_ne_zero
    exact hStrictPos hs₁_pos hs₂_pos hlt

/-- Monotonicity of `ProbabilityTheory.expectedImprovement` with respect to $s$ on $[0, \infty)$. -/
theorem monotoneOn_expectedImprovement_stdDev (yTarget m : ℝ) :
    MonotoneOn (expectedImprovement yTarget m) (Ici 0) :=
  (strictMonoOn_expectedImprovement_stdDev yTarget m).monotoneOn

/-- Exact affine positive homogeneity of `ProbabilityTheory.expectedImprovement` for $a \ge 0$ and
$b \in \mathbb{R}$:
$\mathrm{EI}(a y_{\mathrm{target}} + b, a m + b, a s) =
a\,\mathrm{EI}(y_{\mathrm{target}}, m, s)$. -/
theorem expectedImprovement_affine (yTarget m s : ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    expectedImprovement (a * yTarget + b) (a * m + b) (a * s) =
      a * expectedImprovement yTarget m s := by
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp [expectedImprovement_zero]
  · by_cases hs : 0 < s
    · have has : 0 < a * s := mul_pos hapos hs
      rw [expectedImprovement_eq_mul_unitExpectedImprovement has,
        expectedImprovement_eq_mul_unitExpectedImprovement hs,
        standardizedImprovement_affine yTarget m s hapos b, mul_assoc]
    · have hs_le : s ≤ 0 := not_lt.mp hs
      have has_le : a * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hapos.le hs_le
      rw [expectedImprovement_of_nonpos has_le, expectedImprovement_of_nonpos hs_le]
      have hsub : a * yTarget + b - (a * m + b) = a * (yTarget - m) := by ring
      rw [hsub]
      rcases le_total (yTarget - m) 0 with hle | hge
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hapos.le hle),
          max_eq_right hle, mul_zero]
      · rw [max_eq_left (mul_nonneg hapos.le hge), max_eq_left hge]

end ExpectedImprovementDerivativesAndMonotonicity

section ProbitSafeExpectedImprovement

/-- Probit pass probability
$p_{\mathrm{pass}}(\mu_c, \Sigma_c) = \Phi(\mu_c / \sqrt{1 + \max(\Sigma_c, 0)})$ for
$\mu_c, \Sigma_c \in \mathbb{R}$, where $\Phi = \mathrm{cdf}(\mathcal{N}(0, 1))$. -/
noncomputable def probitPassProb (μc vc : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (μc / Real.sqrt (1 + max vc 0))

/-- Unfolding equation for `ProbabilityTheory.probitPassProb`. -/
lemma probitPassProb_def (μc vc : ℝ) :
    probitPassProb μc vc = cdf (gaussianReal 0 1) (μc / Real.sqrt (1 + max vc 0)) := rfl

/-- When $\Sigma_c \ge 0$, `ProbabilityTheory.probitPassProb` equals
$\Phi(\mu_c / \sqrt{1 + \Sigma_c})$. -/
theorem probitPassProb_of_nonneg (μc : ℝ) {vc : ℝ} (hvc : 0 ≤ vc) :
    probitPassProb μc vc = cdf (gaussianReal 0 1) (μc / Real.sqrt (1 + vc)) := by
  simp [probitPassProb_def, max_eq_left hvc]

/-- Probit pass probability equals $1 / 2$ when the latent mean is zero. -/
@[simp, grind =]
theorem probitPassProb_zero_left (vc : ℝ) :
    probitPassProb 0 vc = 1 / 2 := by
  simp [probitPassProb_def]

/-- Strict positivity $0 < p_{\mathrm{pass}}(\mu_c, \Sigma_c)$ for all
$\mu_c, \Sigma_c \in \mathbb{R}$. -/
theorem probitPassProb_pos (μc vc : ℝ) : 0 < probitPassProb μc vc := by
  rw [probitPassProb_def]
  exact cdf_gaussianReal_pos 0 one_ne_zero _

/-- Strict upper bound $p_{\mathrm{pass}}(\mu_c, \Sigma_c) < 1$ for all
$\mu_c, \Sigma_c \in \mathbb{R}$. -/
theorem probitPassProb_lt_one (μc vc : ℝ) : probitPassProb μc vc < 1 := by
  rw [probitPassProb_def]
  exact cdf_gaussianReal_lt_one 0 one_ne_zero _

/-- For all $\mu_c, \Sigma_c \in \mathbb{R}$, the probit pass probability lies strictly in
$(0, 1)$. -/
theorem probitPassProb_mem_Ioo (μc vc : ℝ) :
    probitPassProb μc vc ∈ Ioo 0 1 :=
  ⟨probitPassProb_pos μc vc, probitPassProb_lt_one μc vc⟩

/-- Strict monotonicity of `ProbabilityTheory.probitPassProb` in the latent mean $\mu_c$. -/
theorem strictMono_probitPassProb_left (vc : ℝ) :
    StrictMono (fun μc ↦ probitPassProb μc vc) := by
  intro μ₁ μ₂ hμ
  dsimp only
  rw [probitPassProb_def, probitPassProb_def]
  have hsqrt : 0 < Real.sqrt (1 + max vc 0) :=
    Real.sqrt_pos.mpr (by linarith [le_max_right vc 0])
  exact strictMono_cdf_gaussianReal 0 one_ne_zero (div_lt_div_of_pos_right hμ hsqrt)

/-- Monotonicity of `ProbabilityTheory.probitPassProb` in the latent mean $\mu_c$. -/
theorem probitPassProb_mono_left (vc : ℝ) :
    Monotone (fun μc ↦ probitPassProb μc vc) :=
  (strictMono_probitPassProb_left vc).monotone

/-- Safe Expected Improvement acquisition function
$\mathrm{SEI}(y_{\mathrm{target}}, m, s, \mu_c, \Sigma_c) =
p_{\mathrm{pass}}(\mu_c, \Sigma_c) \cdot \mathrm{EI}(y_{\mathrm{target}}, m, s)$ for
$y_{\mathrm{target}}, m, s, \mu_c, \Sigma_c \in \mathbb{R}$. -/
noncomputable def safeExpectedImprovement (yTarget m s μc vc : ℝ) : ℝ :=
  probitPassProb μc vc * expectedImprovement yTarget m s

/-- Unfolding equation for `ProbabilityTheory.safeExpectedImprovement`. -/
lemma safeExpectedImprovement_def (yTarget m s μc vc : ℝ) :
    safeExpectedImprovement yTarget m s μc vc =
      probitPassProb μc vc * expectedImprovement yTarget m s := rfl

/-- At zero predictive standard deviation, `ProbabilityTheory.safeExpectedImprovement` reduces to
$p_{\mathrm{pass}}(\mu_c, \Sigma_c) \max(y_{\mathrm{target}} - m, 0)$. -/
@[simp, grind =]
lemma safeExpectedImprovement_zero_stdDev (yTarget m μc vc : ℝ) :
    safeExpectedImprovement yTarget m 0 μc vc = probitPassProb μc vc * max (yTarget - m) 0 := by
  simp [safeExpectedImprovement_def]

/-- At zero latent constraint mean, `ProbabilityTheory.safeExpectedImprovement` equals half the
unconstrained expected improvement. -/
@[simp, grind =]
lemma safeExpectedImprovement_zero_latentMean (yTarget m s vc : ℝ) :
    safeExpectedImprovement yTarget m s 0 vc = (1 / 2) * expectedImprovement yTarget m s := by
  simp [safeExpectedImprovement_def]

/-- Nonnegativity of `ProbabilityTheory.safeExpectedImprovement`. -/
theorem safeExpectedImprovement_nonneg (yTarget m s μc vc : ℝ) :
    0 ≤ safeExpectedImprovement yTarget m s μc vc := by
  rw [safeExpectedImprovement_def]
  exact mul_nonneg (probitPassProb_pos μc vc).le (expectedImprovement_nonneg yTarget m s)

/-- Strict positivity of `ProbabilityTheory.safeExpectedImprovement` whenever $s > 0$. -/
theorem safeExpectedImprovement_pos (yTarget m : ℝ) {s : ℝ} (hs : 0 < s) (μc vc : ℝ) :
    0 < safeExpectedImprovement yTarget m s μc vc := by
  rw [safeExpectedImprovement_def]
  exact mul_pos (probitPassProb_pos μc vc) (expectedImprovement_pos yTarget m hs)

/-- `ProbabilityTheory.safeExpectedImprovement` is bounded above by unconstrained
`ProbabilityTheory.expectedImprovement` (strictly when $s > 0$). -/
theorem safeExpectedImprovement_le_expectedImprovement (yTarget m s μc vc : ℝ) :
    safeExpectedImprovement yTarget m s μc vc ≤ expectedImprovement yTarget m s := by
  rw [safeExpectedImprovement_def]
  exact mul_le_of_le_one_left (expectedImprovement_nonneg yTarget m s)
    (probitPassProb_lt_one μc vc).le

/-- Non-vacuity witness on `ℝ` exhibiting a point strictly maximizing both
`ProbabilityTheory.gaussianProbImprovement` and `ProbabilityTheory.standardizedImprovement` on
`[-1, 1]`, together with strict separation between `ProbabilityTheory.safeExpectedImprovement` and
`ProbabilityTheory.expectedImprovement`. -/
theorem exists_nontrivial_acquisition_maximizer_witness :
    IsMaxOn (fun x : ℝ ↦ gaussianProbImprovement 0 (-x) 1) (Icc (-1) 1) 1 ∧
      ¬ IsMaxOn (fun x : ℝ ↦ gaussianProbImprovement 0 (-x) 1) (Icc (-1) 1) (-1) ∧
      0 < safeExpectedImprovement 0 0 1 0 1 ∧
      safeExpectedImprovement 0 0 1 0 1 < expectedImprovement 0 0 1 := by
  rw [isMaxOn_gaussianProbImprovement_iff (fun _ ↦ 0) (fun x ↦ -x) (fun _ ↦ 1),
    isMaxOn_gaussianProbImprovement_iff (fun _ ↦ 0) (fun x ↦ -x) (fun _ ↦ 1)]
  refine ⟨fun x hx ↦ ?_, fun hbad ↦ ?_, safeExpectedImprovement_pos 0 0 one_pos 0 1, ?_⟩
  · simp only [standardizedImprovement_def, sub_neg_eq_add, zero_add, div_one]
    exact hx.2
  · have hle : standardizedImprovement 0 (-(1 : ℝ)) 1 ≤
        standardizedImprovement 0 (-(-1 : ℝ)) 1 := hbad ⟨by norm_num, le_rfl⟩
    simp only [standardizedImprovement_def] at hle
    norm_num at hle
  · rw [safeExpectedImprovement_zero_latentMean]
    linarith [expectedImprovement_pos 0 0 one_pos]

end ProbitSafeExpectedImprovement

end ProbabilityTheory
