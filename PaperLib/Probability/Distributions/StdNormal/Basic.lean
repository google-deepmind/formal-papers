module

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Probability.Distributions.Gaussian.Smooth

import Mathlib.Analysis.Convex.Deriv

/-!
# Standard Normal Density, Cumulative Distribution Function, and Quantile Bridges

This module defines the canonical named standard normal probability density function
`ProbabilityTheory.stdNormalPDF` ($\phi$) and cumulative distribution function
`ProbabilityTheory.stdNormalCDF` ($\Phi$) directly on top of Mathlib's `gaussianPDFReal 0 1`,
`gaussianReal 0 1`, and `ProbabilityTheory.cdf`, together with `TauCeti`'s Gaussian CDF,
smoothness, and error-function APIs and `ProbabilityTheory.stdNormalQuantile`.

## Main declarations

- `ProbabilityTheory.stdNormalPDF`, `ProbabilityTheory.stdNormalPDF_def`,
  `ProbabilityTheory.stdNormalPDF_eq`, `ProbabilityTheory.stdNormalPDF_pos`,
  `ProbabilityTheory.stdNormalPDF_nonneg`, `ProbabilityTheory.stdNormalPDF_ne_zero`,
  `ProbabilityTheory.stdNormalPDF_neg`, `ProbabilityTheory.stdNormalPDF_zero`,
  `ProbabilityTheory.stdNormalPDF_le_stdNormalPDF_zero`,
  `ProbabilityTheory.stdNormalPDF_le_inv_sqrt_two_pi`,
  `ProbabilityTheory.stdNormalPDF_lt_stdNormalPDF_zero`,
  `ProbabilityTheory.gaussianPDFReal_eq_stdNormalPDF`,
  `ProbabilityTheory.integrable_stdNormalPDF`,
  `ProbabilityTheory.integral_stdNormalPDF_eq_one`,
  `ProbabilityTheory.contDiff_stdNormalPDF`, `ProbabilityTheory.hasDerivAt_stdNormalPDF`,
  `ProbabilityTheory.hasStrictDerivAt_stdNormalPDF`, `ProbabilityTheory.deriv_stdNormalPDF`,
  `ProbabilityTheory.differentiable_stdNormalPDF`, `ProbabilityTheory.continuous_stdNormalPDF`,
  `ProbabilityTheory.measurable_stdNormalPDF`,
  `ProbabilityTheory.strictAntiOn_stdNormalPDF_Ici`,
  `ProbabilityTheory.antitoneOn_stdNormalPDF_Ici`,
  `ProbabilityTheory.strictMonoOn_stdNormalPDF_Iic`,
  `ProbabilityTheory.monotoneOn_stdNormalPDF_Iic`,
  `ProbabilityTheory.log_stdNormalPDF`, `ProbabilityTheory.strictConcaveOn_log_stdNormalPDF`,
  `ProbabilityTheory.concaveOn_log_stdNormalPDF`,
  `ProbabilityTheory.tendsto_stdNormalPDF_cocompact`,
  `ProbabilityTheory.tendsto_mul_stdNormalPDF_cocompact`: standard normal density $\phi$,
  symmetry, unimodality, normalization, smoothness, derivatives, strict log-concavity, and
  cocompact decay.
- `ProbabilityTheory.stdNormalCDF`, `ProbabilityTheory.stdNormalCDF_def`,
  `ProbabilityTheory.stdNormalCDF_eq_erf`, `ProbabilityTheory.stdNormalCDF_eq_integral_Iic`,
  `ProbabilityTheory.stdNormalCDF_eq_measureReal_Iic`,
  `ProbabilityTheory.intervalIntegral_stdNormalPDF`, `ProbabilityTheory.isCdf_stdNormalCDF`,
  `ProbabilityTheory.stdNormalCDF_zero`, `ProbabilityTheory.stdNormalCDF_neg`,
  `ProbabilityTheory.stdNormalCDF_add_stdNormalCDF_neg`,
  `ProbabilityTheory.stdNormalCDF_pos`, `ProbabilityTheory.stdNormalCDF_nonneg`,
  `ProbabilityTheory.stdNormalCDF_ne_zero`, `ProbabilityTheory.stdNormalCDF_lt_one`,
  `ProbabilityTheory.stdNormalCDF_le_one`, `ProbabilityTheory.stdNormalCDF_mem_Ioo`,
  `ProbabilityTheory.hasStrictDerivAt_stdNormalCDF`, `ProbabilityTheory.hasDerivAt_stdNormalCDF`,
  `ProbabilityTheory.deriv_stdNormalCDF`, `ProbabilityTheory.contDiff_stdNormalCDF`,
  `ProbabilityTheory.differentiable_stdNormalCDF`, `ProbabilityTheory.continuous_stdNormalCDF`,
  `ProbabilityTheory.measurable_stdNormalCDF`, `ProbabilityTheory.strictMono_stdNormalCDF`,
  `ProbabilityTheory.monotone_stdNormalCDF`, `ProbabilityTheory.stdNormalCDF_injective`,
  `ProbabilityTheory.tendsto_stdNormalCDF_atBot`, `ProbabilityTheory.tendsto_stdNormalCDF_atTop`,
  `ProbabilityTheory.range_stdNormalCDF`, `ProbabilityTheory.image_stdNormalCDF`: standard normal
  CDF $\Phi$, integral and error-function formulas, symmetry, strict monotonicity, limits, and
  image $(0, 1)$.
- `ProbabilityTheory.cdf_gaussianReal_eq_stdNormalCDF`,
  `ProbabilityTheory.measureReal_gaussianReal_eq_stdNormalCDF_sub`,
  `ProbabilityTheory.measureReal_Ioi_gaussianReal_eq_stdNormalCDF`,
  `ProbabilityTheory.measureReal_le_of_hasLaw_gaussianReal_eq_stdNormalCDF`: affine
  standardization for general non-degenerate real Gaussian laws $\mathcal{N}(\mu, v)$.
- `ProbabilityTheory.stdNormalCDF_stdNormalQuantile`,
  `ProbabilityTheory.stdNormalQuantile_stdNormalCDF`,
  `ProbabilityTheory.stdNormalCDF_stdNormalUpperQuantile`,
  `ProbabilityTheory.stdNormalQuantile_le_iff`, `ProbabilityTheory.stdNormalQuantile_lt_iff`,
  `ProbabilityTheory.le_stdNormalQuantile_iff`, `ProbabilityTheory.lt_stdNormalQuantile_iff`,
  `ProbabilityTheory.stdNormalQuantile_one_sub_stdNormalCDF`,
  `ProbabilityTheory.continuousAt_stdNormalQuantile`,
  `ProbabilityTheory.continuousOn_stdNormalQuantile`,
  `ProbabilityTheory.hasStrictDerivAt_stdNormalQuantile`,
  `ProbabilityTheory.hasDerivAt_stdNormalQuantile_inv_stdNormalPDF`,
  `ProbabilityTheory.deriv_stdNormalQuantile`,
  `ProbabilityTheory.hasDerivAt_stdNormalPDF_stdNormalQuantile`: inverse, order, continuity, and
  calculus bridges to `ProbabilityTheory.stdNormalQuantile` and
  `ProbabilityTheory.stdNormalUpperQuantile`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace ProbabilityTheory

/-! ### Standard normal probability density function -/

/-- The standard normal probability density function
$\phi(x) = (2\pi)^{-1/2} e^{-x^2/2}$, defined as `gaussianPDFReal 0 1 x`. -/
def stdNormalPDF (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

/-- Defining identity linking `ProbabilityTheory.stdNormalPDF` to `gaussianPDFReal 0 1`. -/
theorem stdNormalPDF_def (x : ℝ) :
    stdNormalPDF x = gaussianPDFReal 0 1 x := by
  rfl

/-- Explicit exponential formula for the standard normal density:
$\phi(x) = (2\pi)^{-1/2} e^{-x^2 / 2}$. -/
theorem stdNormalPDF_eq (x : ℝ) :
    stdNormalPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [stdNormalPDF_def, TauCeti.Probability.gaussianPDFReal_zero_one,
    show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]

/-- The standard normal density is strictly positive everywhere on $\mathbb{R}$. -/
theorem stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x := by
  rw [stdNormalPDF_def]
  exact gaussianPDFReal_pos 0 1 x one_ne_zero

/-- The standard normal density is nonnegative everywhere on $\mathbb{R}$. -/
theorem stdNormalPDF_nonneg (x : ℝ) : 0 ≤ stdNormalPDF x :=
  (stdNormalPDF_pos x).le

/-- The standard normal density never vanishes on $\mathbb{R}$. -/
theorem stdNormalPDF_ne_zero (x : ℝ) : stdNormalPDF x ≠ 0 :=
  (stdNormalPDF_pos x).ne'

/-- Evenness of the standard normal density: $\phi(-x) = \phi(x)$. -/
@[simp, grind =]
theorem stdNormalPDF_neg (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x := by
  rw [stdNormalPDF_def, stdNormalPDF_def, TauCeti.Probability.gaussianPDFReal_zero_neg]

/-- Evaluation of the standard normal density at the origin: $\phi(0) = (2\pi)^{-1/2}$. -/
@[simp, grind =]
theorem stdNormalPDF_zero : stdNormalPDF 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [stdNormalPDF_eq]
  simp

/-- Global mode bound for the standard normal density: $\phi(x) \le \phi(0)$ for all
$x \in \mathbb{R}$. -/
theorem stdNormalPDF_le_stdNormalPDF_zero (x : ℝ) :
    stdNormalPDF x ≤ stdNormalPDF 0 := by
  rw [stdNormalPDF_eq, stdNormalPDF_zero]
  have hsqrt : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  simpa using mul_le_mul_of_nonneg_left hexp hsqrt

/-- Explicit global upper bound $\phi(x) \le (2\pi)^{-1/2}$ for all $x \in \mathbb{R}$. -/
theorem stdNormalPDF_le_inv_sqrt_two_pi (x : ℝ) :
    stdNormalPDF x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  simpa [stdNormalPDF_zero] using stdNormalPDF_le_stdNormalPDF_zero x

/-- Strict unimodality at the origin: $\phi(x) < \phi(0)$ for every $x \neq 0$. -/
theorem stdNormalPDF_lt_stdNormalPDF_zero {x : ℝ} (hx : x ≠ 0) :
    stdNormalPDF x < stdNormalPDF 0 := by
  rw [stdNormalPDF_eq, stdNormalPDF_zero]
  have hsqrt : 0 < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hexp : Real.exp (-x ^ 2 / 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_ne_zero hx])
  simpa using mul_lt_mul_of_pos_left hexp hsqrt

/-- Affine standardization for the real Gaussian density:
$f_{\mu, v}(x) = \phi((x - \mu) / \sqrt{v}) / \sqrt{v}$. -/
theorem gaussianPDFReal_eq_stdNormalPDF (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x = stdNormalPDF ((x - μ) / √(v : ℝ)) / √(v : ℝ) := by
  rw [stdNormalPDF_def]
  exact TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one μ v x

/-- The standard normal density is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_stdNormalPDF : Integrable stdNormalPDF := by
  have hfun : stdNormalPDF = gaussianPDFReal 0 1 := funext stdNormalPDF_def
  rw [hfun]
  exact integrable_gaussianPDFReal 0 (1 : ℝ≥0)

/-- Normalization of the standard normal density: $\int_{-\infty}^\infty \phi(x)\,\mathrm{d}x = 1$.
-/
theorem integral_stdNormalPDF_eq_one : ∫ x : ℝ, stdNormalPDF x = 1 := by
  have hfun : stdNormalPDF = gaussianPDFReal 0 1 := funext stdNormalPDF_def
  rw [hfun]
  exact integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- Smoothness of arbitrary order for `ProbabilityTheory.stdNormalPDF`. -/
theorem contDiff_stdNormalPDF {n : WithTop ℕ∞} : ContDiff ℝ n stdNormalPDF := by
  have hfun : stdNormalPDF = gaussianPDFReal 0 1 := funext stdNormalPDF_def
  rw [hfun]
  exact TauCeti.Probability.contDiff_gaussianPDFReal 0 1

/-- First derivative of the standard normal density: $\phi'(x) = -x\,\phi(x)$. -/
theorem hasDerivAt_stdNormalPDF (x : ℝ) :
    HasDerivAt stdNormalPDF (-x * stdNormalPDF x) x := by
  have hfun : stdNormalPDF = gaussianPDFReal 0 1 := funext stdNormalPDF_def
  rw [hfun]
  simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x

/-- Strict derivative of the standard normal density: $\phi'(x) = -x\,\phi(x)$. -/
theorem hasStrictDerivAt_stdNormalPDF (x : ℝ) :
    HasStrictDerivAt stdNormalPDF (-x * stdNormalPDF x) x :=
  (contDiff_stdNormalPDF (n := (2 : ℕ))).contDiffAt.hasStrictDerivAt
    (hasDerivAt_stdNormalPDF x) (by norm_num)

/-- Derivative identity `deriv stdNormalPDF x = -x * stdNormalPDF x`. -/
theorem deriv_stdNormalPDF (x : ℝ) :
    deriv stdNormalPDF x = -x * stdNormalPDF x :=
  (hasDerivAt_stdNormalPDF x).deriv

/-- Global differentiability of `ProbabilityTheory.stdNormalPDF`. -/
theorem differentiable_stdNormalPDF : Differentiable ℝ stdNormalPDF :=
  fun x ↦ (hasDerivAt_stdNormalPDF x).differentiableAt

/-- Continuity of `ProbabilityTheory.stdNormalPDF`. -/
theorem continuous_stdNormalPDF : Continuous stdNormalPDF :=
  differentiable_stdNormalPDF.continuous

/-- Borel measurability of `ProbabilityTheory.stdNormalPDF`. -/
theorem measurable_stdNormalPDF : Measurable stdNormalPDF :=
  continuous_stdNormalPDF.measurable

/-- `ProbabilityTheory.stdNormalPDF` is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_stdNormalPDF_Ici : StrictAntiOn stdNormalPDF (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [stdNormalPDF_eq, stdNormalPDF_eq]
  have hsqrt : 0 < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hsq : x ^ 2 < y ^ 2 := by
    nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hsqrt

/-- `ProbabilityTheory.stdNormalPDF` is antitone on $[0, \infty)$. -/
theorem antitoneOn_stdNormalPDF_Ici : AntitoneOn stdNormalPDF (Set.Ici 0) :=
  strictAntiOn_stdNormalPDF_Ici.antitoneOn

/-- `ProbabilityTheory.stdNormalPDF` is strictly increasing on $(-\infty, 0]$. -/
theorem strictMonoOn_stdNormalPDF_Iic : StrictMonoOn stdNormalPDF (Set.Iic 0) := by
  intro x hx y hy hxy
  rw [← stdNormalPDF_neg x, ← stdNormalPDF_neg y]
  exact strictAntiOn_stdNormalPDF_Ici (by simpa using Set.mem_Iic.mp hy)
    (by simpa using Set.mem_Iic.mp hx) (neg_lt_neg hxy)

/-- `ProbabilityTheory.stdNormalPDF` is monotone on $(-\infty, 0]$. -/
theorem monotoneOn_stdNormalPDF_Iic : MonotoneOn stdNormalPDF (Set.Iic 0) :=
  strictMonoOn_stdNormalPDF_Iic.monotoneOn

/-- Closed-form logarithm of the standard normal density:
$\log \phi(x) = -\log\sqrt{2\pi} - x^2 / 2$. -/
theorem log_stdNormalPDF (x : ℝ) :
    Real.log (stdNormalPDF x) = -Real.log (Real.sqrt (2 * Real.pi)) - x ^ 2 / 2 := by
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [stdNormalPDF_eq, Real.log_mul (inv_ne_zero hsqrt) (Real.exp_pos _).ne',
    Real.log_inv, Real.log_exp]
  ring

/-- Strict log-concavity of the standard normal density on $\mathbb{R}$. -/
theorem strictConcaveOn_log_stdNormalPDF :
    StrictConcaveOn ℝ Set.univ (fun x ↦ Real.log (stdNormalPDF x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  simp only [log_stdNormalPDF, smul_eq_mul]
  have hdiff : 0 < a * b * (x - y) ^ 2 := by
    have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    positivity
  have hid :
      (-Real.log (Real.sqrt (2 * Real.pi)) - (a * x + b * y) ^ 2 / 2) -
        (a * (-Real.log (Real.sqrt (2 * Real.pi)) - x ^ 2 / 2) +
          b * (-Real.log (Real.sqrt (2 * Real.pi)) - y ^ 2 / 2)) =
      a * b * (x - y) ^ 2 / 2 := by
    have ha' : a = 1 - b := by linarith
    subst ha'
    ring
  linarith

/-- Log-concavity of the standard normal density on $\mathbb{R}$. -/
theorem concaveOn_log_stdNormalPDF :
    ConcaveOn ℝ Set.univ (fun x ↦ Real.log (stdNormalPDF x)) :=
  strictConcaveOn_log_stdNormalPDF.concaveOn

/-- The standard normal density vanishes at infinity along `cocompact ℝ`. -/
theorem tendsto_stdNormalPDF_cocompact :
    Tendsto stdNormalPDF (cocompact ℝ) (𝓝 0) := by
  have hfun : stdNormalPDF = gaussianPDFReal 0 1 := funext stdNormalPDF_def
  rw [hfun]
  exact TauCeti.Probability.tendsto_gaussianPDFReal_cocompact 0 1

/-- Cocompact decay of the first moment integrand: $x\,\phi(x) \to 0$ as $|x| \to \infty$. -/
theorem tendsto_mul_stdNormalPDF_cocompact :
    Tendsto (fun x ↦ x * stdNormalPDF x) (cocompact ℝ) (𝓝 0) := by
  simpa [stdNormalPDF_def] using TauCeti.Probability.tendsto_mul_gaussianPDFReal_cocompact 0 1

/-! ### Standard normal cumulative distribution function -/

/-- The standard normal cumulative distribution function
$\Phi(x) = \mathbb{P}(Z \le x) = \int_{-\infty}^x \phi(t)\,\mathrm{d}t$, defined as
`ProbabilityTheory.cdf (gaussianReal 0 1) x`. -/
def stdNormalCDF (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- Defining identity linking `ProbabilityTheory.stdNormalCDF` to `cdf (gaussianReal 0 1)`. -/
theorem stdNormalCDF_def (x : ℝ) :
    stdNormalCDF x = cdf (gaussianReal 0 1) x := by
  rfl

/-- Error-function representation of the standard normal CDF:
$\Phi(x) = (1 + \mathrm{erf}(x / \sqrt{2})) / 2$. -/
theorem stdNormalCDF_eq_erf (x : ℝ) :
    stdNormalCDF x = (1 + TauCeti.Real.erf (x / √2)) / 2 := by
  rw [stdNormalCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_zero_one x

/-- Improper-integral representation of the standard normal CDF:
$\Phi(x) = \int_{-\infty}^x \phi(t)\,\mathrm{d}t$. -/
theorem stdNormalCDF_eq_integral_Iic (x : ℝ) :
    stdNormalCDF x = ∫ t in Set.Iic x, stdNormalPDF t := by
  have hfun : stdNormalPDF = gaussianPDFReal 0 1 := funext stdNormalPDF_def
  rw [stdNormalCDF_eq_erf, hfun, TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero x]
  simp

/-- Measure representation of the standard normal CDF:
$\Phi(x) = \mathcal{N}(0, 1)((-\infty, x])$. -/
theorem stdNormalCDF_eq_measureReal_Iic (x : ℝ) :
    stdNormalCDF x = (gaussianReal 0 1).real (Set.Iic x) := by
  rw [stdNormalCDF_def, cdf_eq_real]

/-- Fundamental theorem of calculus for the standard normal density on intervals:
$\int_a^b \phi(t)\,\mathrm{d}t = \Phi(b) - \Phi(a)$. -/
theorem intervalIntegral_stdNormalPDF (a b : ℝ) :
    ∫ t in a..b, stdNormalPDF t = stdNormalCDF b - stdNormalCDF a := by
  have hfun : stdNormalPDF = gaussianPDFReal 0 1 := funext stdNormalPDF_def
  rw [hfun, TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) a b,
    stdNormalCDF_eq_erf, stdNormalCDF_eq_erf]
  simp
  ring

/-- `ProbabilityTheory.stdNormalCDF` satisfies the `ProbabilityTheory.IsCdf` predicate. -/
theorem isCdf_stdNormalCDF : IsCdf stdNormalCDF := by
  have hfun : stdNormalCDF = cdf (gaussianReal 0 1) := funext stdNormalCDF_def
  rw [hfun]
  exact isCdf_cdf (gaussianReal 0 1)

/-- Median evaluation of the standard normal CDF: $\Phi(0) = 1 / 2$. -/
@[simp, grind =]
theorem stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  rw [stdNormalCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- Reflection symmetry of the standard normal CDF: $\Phi(-x) = 1 - \Phi(x)$. -/
theorem stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  rw [stdNormalCDF_def, stdNormalCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

/-- Complementary symmetry sum: $\Phi(x) + \Phi(-x) = 1$. -/
theorem stdNormalCDF_add_stdNormalCDF_neg (x : ℝ) :
    stdNormalCDF x + stdNormalCDF (-x) = 1 := by
  rw [stdNormalCDF_neg]
  ring

/-- The standard normal CDF is strictly positive everywhere on $\mathbb{R}$. -/
theorem stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x := by
  rw [stdNormalCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- The standard normal CDF is nonnegative everywhere on $\mathbb{R}$. -/
theorem stdNormalCDF_nonneg (x : ℝ) : 0 ≤ stdNormalCDF x :=
  (stdNormalCDF_pos x).le

/-- The standard normal CDF never vanishes on $\mathbb{R}$. -/
theorem stdNormalCDF_ne_zero (x : ℝ) : stdNormalCDF x ≠ 0 :=
  (stdNormalCDF_pos x).ne'

/-- The standard normal CDF is strictly less than $1$ everywhere on $\mathbb{R}$. -/
theorem stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 := by
  rw [stdNormalCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- The standard normal CDF is at most $1$ everywhere on $\mathbb{R}$. -/
theorem stdNormalCDF_le_one (x : ℝ) : stdNormalCDF x ≤ 1 :=
  (stdNormalCDF_lt_one x).le

/-- Every value of `ProbabilityTheory.stdNormalCDF` lies in the open unit interval $(0, 1)$. -/
theorem stdNormalCDF_mem_Ioo (x : ℝ) : stdNormalCDF x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨stdNormalCDF_pos x, stdNormalCDF_lt_one x⟩

/-- First derivative of the standard normal CDF: $\Phi'(x) = \phi(x)$. -/
theorem hasDerivAt_stdNormalCDF (x : ℝ) :
    HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
  have hfun : stdNormalCDF = cdf (gaussianReal 0 1) := funext stdNormalCDF_def
  rw [hfun, stdNormalPDF_def]
  exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

/-- Smoothness of arbitrary order for `ProbabilityTheory.stdNormalCDF`. -/
theorem contDiff_stdNormalCDF {n : ℕ∞} : ContDiff ℝ n stdNormalCDF := by
  have hfun : stdNormalCDF = cdf (gaussianReal 0 1) := funext stdNormalCDF_def
  rw [hfun]
  exact TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero

/-- Strict derivative of the standard normal CDF: $\Phi'(x) = \phi(x)$. -/
theorem hasStrictDerivAt_stdNormalCDF (x : ℝ) :
    HasStrictDerivAt stdNormalCDF (stdNormalPDF x) x :=
  (contDiff_stdNormalCDF (n := 2)).contDiffAt.hasStrictDerivAt
    (hasDerivAt_stdNormalCDF x) (by norm_num)

/-- Derivative identity `deriv stdNormalCDF x = stdNormalPDF x`. -/
theorem deriv_stdNormalCDF (x : ℝ) :
    deriv stdNormalCDF x = stdNormalPDF x :=
  (hasDerivAt_stdNormalCDF x).deriv

/-- Global differentiability of `ProbabilityTheory.stdNormalCDF`. -/
theorem differentiable_stdNormalCDF : Differentiable ℝ stdNormalCDF :=
  fun x ↦ (hasDerivAt_stdNormalCDF x).differentiableAt

/-- Continuity of `ProbabilityTheory.stdNormalCDF`. -/
theorem continuous_stdNormalCDF : Continuous stdNormalCDF :=
  differentiable_stdNormalCDF.continuous

/-- Borel measurability of `ProbabilityTheory.stdNormalCDF`. -/
theorem measurable_stdNormalCDF : Measurable stdNormalCDF :=
  continuous_stdNormalCDF.measurable

/-- `ProbabilityTheory.stdNormalCDF` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF := by
  have hfun : stdNormalCDF = cdf (gaussianReal 0 1) := funext stdNormalCDF_def
  rw [hfun]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- `ProbabilityTheory.stdNormalCDF` is monotone on $\mathbb{R}$. -/
theorem monotone_stdNormalCDF : Monotone stdNormalCDF :=
  strictMono_stdNormalCDF.monotone

/-- `ProbabilityTheory.stdNormalCDF` is injective on $\mathbb{R}$. -/
theorem stdNormalCDF_injective : Function.Injective stdNormalCDF :=
  strictMono_stdNormalCDF.injective

/-- Lower limit of the standard normal CDF: $\lim_{x \to -\infty} \Phi(x) = 0$. -/
theorem tendsto_stdNormalCDF_atBot : Tendsto stdNormalCDF atBot (𝓝 0) := by
  have hfun : stdNormalCDF = cdf (gaussianReal 0 1) := funext stdNormalCDF_def
  rw [hfun]
  exact tendsto_cdf_atBot (gaussianReal 0 1)

/-- Upper limit of the standard normal CDF: $\lim_{x \to +\infty} \Phi(x) = 1$. -/
theorem tendsto_stdNormalCDF_atTop : Tendsto stdNormalCDF atTop (𝓝 1) := by
  have hfun : stdNormalCDF = cdf (gaussianReal 0 1) := funext stdNormalCDF_def
  rw [hfun]
  exact tendsto_cdf_atTop (gaussianReal 0 1)

/-- The range of `ProbabilityTheory.stdNormalCDF` is the open unit interval $(0, 1)$. -/
theorem range_stdNormalCDF : Set.range stdNormalCDF = Set.Ioo (0 : ℝ) 1 := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact stdNormalCDF_mem_Ioo x
  · rintro ⟨hp0, hp1⟩
    refine ⟨stdNormalQuantile p, ?_⟩
    rw [stdNormalCDF_def]
    exact cdf_gaussianReal_stdNormalQuantile hp0 hp1

/-- The image of $\mathbb{R}$ under `ProbabilityTheory.stdNormalCDF` is $(0, 1)$. -/
theorem image_stdNormalCDF : stdNormalCDF '' Set.univ = Set.Ioo (0 : ℝ) 1 := by
  rw [Set.image_univ, range_stdNormalCDF]

/-! ### Affine standardization for general Gaussian distributions -/

/-- Affine standardization of a non-degenerate real Gaussian CDF:
$F_{\mu, v}(x) = \Phi((x - \mu) / \sqrt{v})$ for $v \neq 0$. -/
theorem cdf_gaussianReal_eq_stdNormalCDF (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal μ v) x = stdNormalCDF ((x - μ) / √(v : ℝ)) := by
  rw [stdNormalCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv x

/-- Interval probability under a non-degenerate real Gaussian measure via
`ProbabilityTheory.stdNormalCDF`. -/
theorem measureReal_gaussianReal_eq_stdNormalCDF_sub (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {l r : ℝ} {s : Set ℝ} (hlr : l ≤ r) (hs₁ : Set.Ioo l r ⊆ s) (hs₂ : s ⊆ Set.Icc l r) :
    (gaussianReal μ v).real s =
      stdNormalCDF ((r - μ) / √(v : ℝ)) - stdNormalCDF ((l - μ) / √(v : ℝ)) := by
  rw [stdNormalCDF_def, stdNormalCDF_def]
  exact TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one μ hv hlr hs₁ hs₂

/-- Upper-tail probability under a non-degenerate real Gaussian measure via
`ProbabilityTheory.stdNormalCDF`. -/
theorem measureReal_Ioi_gaussianReal_eq_stdNormalCDF (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal μ v).real (Set.Ioi x) = stdNormalCDF ((μ - x) / √(v : ℝ)) := by
  rw [stdNormalCDF_def]
  exact TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ hv x

/-- Cumulative probability of a real Gaussian random variable expressed via
`ProbabilityTheory.stdNormalCDF`. -/
theorem measureReal_le_of_hasLaw_gaussianReal_eq_stdNormalCDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (gaussianReal μ v) P) (x : ℝ) :
    P.real {ω | X ω ≤ x} = stdNormalCDF ((x - μ) / √(v : ℝ)) := by
  rw [TauCeti.Probability.measureReal_le_of_hasLaw_gaussianReal μ hv hX x, stdNormalCDF_eq_erf]
  have hsqrt : √(2 * (v : ℝ)) = √(v : ℝ) * √2 := by
    rw [mul_comm, Real.sqrt_mul (by positivity)]
  rw [hsqrt, div_mul_eq_div_div]

/-! ### Bridges to `stdNormalQuantile` and `stdNormalUpperQuantile` -/

/-- Right-inversion of `ProbabilityTheory.stdNormalCDF` by
`ProbabilityTheory.stdNormalQuantile` on $(0, 1)$. -/
theorem stdNormalCDF_stdNormalQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    stdNormalCDF (stdNormalQuantile p) = p := by
  rw [stdNormalCDF_def]
  exact cdf_gaussianReal_stdNormalQuantile hp0 hp1

/-- Left-inversion of `ProbabilityTheory.stdNormalCDF` by
`ProbabilityTheory.stdNormalQuantile` on $\mathbb{R}$. -/
theorem stdNormalQuantile_stdNormalCDF (x : ℝ) :
    stdNormalQuantile (stdNormalCDF x) = x := by
  rw [stdNormalCDF_def]
  exact stdNormalQuantile_cdf_gaussianReal x

/-- Evaluation of `ProbabilityTheory.stdNormalCDF` at `ProbabilityTheory.stdNormalUpperQuantile`:
$\Phi(z_p) = 1 - p$ for $p \in (0, 1)$. -/
theorem stdNormalCDF_stdNormalUpperQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    stdNormalCDF (stdNormalUpperQuantile p) = 1 - p := by
  rw [stdNormalCDF_def]
  exact cdf_gaussianReal_stdNormalUpperQuantile hp0 hp1

/-- Order Galois equivalence $\Phi^{-1}(p) \le x \iff p \le \Phi(x)$ for $p \in (0, 1)$. -/
theorem stdNormalQuantile_le_iff {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    stdNormalQuantile p ≤ x ↔ p ≤ stdNormalCDF x := by
  constructor
  · intro h
    have hcdf := monotone_stdNormalCDF h
    rwa [stdNormalCDF_stdNormalQuantile hp0 hp1] at hcdf
  · intro h
    by_contra hlt
    push Not at hlt
    have hcdf := strictMono_stdNormalCDF hlt
    rw [stdNormalCDF_stdNormalQuantile hp0 hp1] at hcdf
    linarith

/-- Strict order Galois equivalence $\Phi^{-1}(p) < x \iff p < \Phi(x)$ for $p \in (0, 1)$. -/
theorem stdNormalQuantile_lt_iff {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    stdNormalQuantile p < x ↔ p < stdNormalCDF x := by
  constructor
  · intro h
    have hcdf := strictMono_stdNormalCDF h
    rwa [stdNormalCDF_stdNormalQuantile hp0 hp1] at hcdf
  · intro h
    by_contra hle
    push Not at hle
    have hcdf := monotone_stdNormalCDF hle
    rw [stdNormalCDF_stdNormalQuantile hp0 hp1] at hcdf
    linarith

/-- Order Galois equivalence $x \le \Phi^{-1}(p) \iff \Phi(x) \le p$ for $p \in (0, 1)$. -/
theorem le_stdNormalQuantile_iff {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    x ≤ stdNormalQuantile p ↔ stdNormalCDF x ≤ p := by
  rw [← not_lt, ← not_lt, stdNormalQuantile_lt_iff hp0 hp1]

/-- Strict order Galois equivalence $x < \Phi^{-1}(p) \iff \Phi(x) < p$ for $p \in (0, 1)$. -/
theorem lt_stdNormalQuantile_iff {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    x < stdNormalQuantile p ↔ stdNormalCDF x < p := by
  rw [← not_le, ← not_le, stdNormalQuantile_le_iff hp0 hp1]

/-- Reflection identity $\Phi^{-1}(1 - \Phi(x)) = -x$ for all $x \in \mathbb{R}$. -/
theorem stdNormalQuantile_one_sub_stdNormalCDF (x : ℝ) :
    stdNormalQuantile (1 - stdNormalCDF x) = -x := by
  rw [← stdNormalCDF_neg, stdNormalQuantile_stdNormalCDF]

/-- Continuity of `ProbabilityTheory.stdNormalQuantile` at every $p \in (0, 1)$. -/
theorem continuousAt_stdNormalQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousAt stdNormalQuantile p := by
  have hev : stdNormalQuantile =ᶠ[𝓝 p] fun q ↦ √2 * Real.erfInv (2 * q - 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hp0, hp1⟩] with q hq
    exact stdNormalQuantile_eq_erfInv hq
  have hcont : ContinuousAt (fun q : ℝ ↦ √2 * Real.erfInv (2 * q - 1)) p := by
    have hlin : ContinuousAt (fun q : ℝ ↦ 2 * q - 1) p :=
      ((continuous_const.mul continuous_id).sub continuous_const).continuousAt
    have herf : ContinuousAt Real.erfInv (2 * p - 1) :=
      Real.continuousAt_erfInv ⟨by linarith, by linarith⟩
    exact continuousAt_const.mul (ContinuousAt.comp (f := fun q : ℝ ↦ 2 * q - 1) herf hlin)
  exact hcont.congr hev.symm

/-- Continuity of `ProbabilityTheory.stdNormalQuantile` on the open unit interval $(0, 1)$. -/
theorem continuousOn_stdNormalQuantile :
    ContinuousOn stdNormalQuantile (Set.Ioo (0 : ℝ) 1) :=
  fun _ hp ↦ (continuousAt_stdNormalQuantile hp.1 hp.2).continuousWithinAt

/-- Strict derivative of the standard normal quantile function on $(0, 1)$:
$(\Phi^{-1})'(p) = 1 / \phi(\Phi^{-1}(p))$. -/
theorem hasStrictDerivAt_stdNormalQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasStrictDerivAt stdNormalQuantile (stdNormalPDF (stdNormalQuantile p))⁻¹ p := by
  have hev : stdNormalQuantile =ᶠ[𝓝 p] fun q ↦ √2 * Real.erfInv (2 * q - 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hp0, hp1⟩] with q hq
    exact stdNormalQuantile_eq_erfInv hq
  have hlin : HasStrictDerivAt (fun q : ℝ ↦ 2 * q - 1) 2 p := by
    have hmul : HasStrictDerivAt (fun q : ℝ ↦ (2 : ℝ) * q) 2 p := by
      simpa using (hasStrictDerivAt_id p).const_mul (2 : ℝ)
    exact hmul.sub_const (1 : ℝ)
  have herf : HasStrictDerivAt Real.erfInv
      (√Real.pi / 2 * Real.exp (Real.erfInv (2 * p - 1) ^ 2)) (2 * p - 1) :=
    Real.hasStrictDerivAt_erfInv ⟨by linarith, by linarith⟩
  have hcomp : HasStrictDerivAt (fun q : ℝ ↦ √2 * Real.erfInv (2 * q - 1))
      (√2 * (√Real.pi / 2 * Real.exp (Real.erfInv (2 * p - 1) ^ 2) * 2)) p :=
    (herf.comp p hlin).const_mul (√2)
  have hval : √2 * (√Real.pi / 2 * Real.exp (Real.erfInv (2 * p - 1) ^ 2) * 2) =
      (stdNormalPDF (stdNormalQuantile p))⁻¹ := by
    rw [stdNormalPDF_eq, stdNormalQuantile_eq_erfInv ⟨hp0, hp1⟩]
    have hsq : -((√2 * Real.erfInv (2 * p - 1)) ^ 2) / 2 = -(Real.erfInv (2 * p - 1) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hsq, mul_inv, inv_inv, Real.exp_neg, inv_inv, Real.sqrt_mul (by positivity)]
    ring
  rw [hval] at hcomp
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- Derivative of `ProbabilityTheory.stdNormalQuantile` on $(0, 1)$ expressed via
`ProbabilityTheory.stdNormalPDF`. -/
theorem hasDerivAt_stdNormalQuantile_inv_stdNormalPDF {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt stdNormalQuantile (stdNormalPDF (stdNormalQuantile p))⁻¹ p :=
  (hasStrictDerivAt_stdNormalQuantile hp0 hp1).hasDerivAt

/-- Derivative identity `deriv stdNormalQuantile p = (stdNormalPDF (stdNormalQuantile p))⁻¹` for
$p \in (0, 1)$. -/
theorem deriv_stdNormalQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv stdNormalQuantile p = (stdNormalPDF (stdNormalQuantile p))⁻¹ :=
  (hasDerivAt_stdNormalQuantile_inv_stdNormalPDF hp0 hp1).deriv

/-- Derivative of the Gaussian isoperimetric profile $p \mapsto \phi(\Phi^{-1}(p))$ on $(0, 1)$:
$\frac{\mathrm{d}}{\mathrm{d}p} \phi(\Phi^{-1}(p)) = -\Phi^{-1}(p)$. -/
theorem hasDerivAt_stdNormalPDF_stdNormalQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun q ↦ stdNormalPDF (stdNormalQuantile q)) (-stdNormalQuantile p) p := by
  have hcomp := (hasDerivAt_stdNormalPDF (stdNormalQuantile p)).comp p
    (hasDerivAt_stdNormalQuantile_inv_stdNormalPDF hp0 hp1)
  have hne : stdNormalPDF (stdNormalQuantile p) ≠ 0 := stdNormalPDF_ne_zero _
  have hsimp : -stdNormalQuantile p * stdNormalPDF (stdNormalQuantile p) *
      (stdNormalPDF (stdNormalQuantile p))⁻¹ = -stdNormalQuantile p := by
    field_simp [hne]
  rw [hsimp] at hcomp
  exact hcomp

end ProbabilityTheory

end
