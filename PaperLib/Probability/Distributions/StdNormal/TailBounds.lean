module

public import PaperLib.Probability.Distributions.StdNormal.Basic
public import PaperLib.Probability.GaussianTail.GordonBirnbaum
public import PaperLib.Probability.GaussianTail.LogConcavity
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.GaussianTail.SzarekWerner

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Standard Normal Survival Function, Sharp Tail Bounds, Log-Concavity, and Hazard Rate

This module defines the standard normal survival (upper tail) function
`ProbabilityTheory.stdNormalTail` ($\bar\Phi(x) = 1 - \Phi(x)$) and hazard rate / inverse Mills
ratio `ProbabilityTheory.stdNormalHazard` ($h(x) = \phi(x) / (1 - \Phi(x))$), bridges them to
`ProbabilityTheory.gaussianQ` and `ProbabilityTheory.millsRatio`, and establishes:

- Chernoff exponential tail bounds $\bar\Phi(x) \le \frac{1}{2} e^{-x^2/2} < e^{-x^2/2}$ for
  $x \ge 0$;
- Gordon--Mills two-sided rational bounds
  $\frac{x}{x^2 + 1}\,\phi(x) < \bar\Phi(x) < \frac{\phi(x)}{x}$ for $x > 0$;
- Komatsu's sharper two-sided radical bounds
  $\frac{2\,\phi(x)}{\sqrt{x^2 + 4} + x} < \bar\Phi(x) < \frac{2\,\phi(x)}{\sqrt{x^2 + 2} + x}$
  for $x \ge 0$, together with negative-axis failure witnesses at $x = -2$;
- strict log-concavity of both $\bar\Phi$ and $\Phi$ on $\mathbb{R}$;
- strict monotonicity, derivative bounds $0 < h'(x) < 1$, asymptotic bounds
  $x < h(x) < x + x^{-1}$ ($x > 0$), and Sampford's strict convexity $h''(x) > 0$ of the standard
  normal hazard rate $h(x) = \phi(x) / \bar\Phi(x)$ on $\mathbb{R}$.

## Main declarations

- `ProbabilityTheory.stdNormalTail`, `ProbabilityTheory.stdNormalTail_def`,
  `ProbabilityTheory.stdNormalTail_eq_gaussianQ`,
  `ProbabilityTheory.stdNormalTail_eq_stdNormalCDF_neg`,
  `ProbabilityTheory.stdNormalTail_eq_integral_Ioi`,
  `ProbabilityTheory.stdNormalTail_eq_measureReal_Ioi`,
  `ProbabilityTheory.stdNormalTail_eq_erfc_div_two`,
  `ProbabilityTheory.stdNormalTail_eq_millsRatio_mul_stdNormalPDF`,
  `ProbabilityTheory.millsRatio_eq_stdNormalTail_div_stdNormalPDF`,
  `ProbabilityTheory.stdNormalTail_zero`, `ProbabilityTheory.stdNormalTail_neg`,
  `ProbabilityTheory.stdNormalTail_add_stdNormalTail_neg`,
  `ProbabilityTheory.stdNormalCDF_add_stdNormalTail`, `ProbabilityTheory.stdNormalTail_pos`,
  `ProbabilityTheory.stdNormalTail_nonneg`, `ProbabilityTheory.stdNormalTail_ne_zero`,
  `ProbabilityTheory.stdNormalTail_lt_one`, `ProbabilityTheory.stdNormalTail_le_one`,
  `ProbabilityTheory.stdNormalTail_mem_Ioo`,
  `ProbabilityTheory.hasStrictDerivAt_stdNormalTail`,
  `ProbabilityTheory.hasDerivAt_stdNormalTail`, `ProbabilityTheory.deriv_stdNormalTail`,
  `ProbabilityTheory.contDiff_stdNormalTail`, `ProbabilityTheory.differentiable_stdNormalTail`,
  `ProbabilityTheory.continuous_stdNormalTail`, `ProbabilityTheory.strictAnti_stdNormalTail`,
  `ProbabilityTheory.antitone_stdNormalTail`, `ProbabilityTheory.tendsto_stdNormalTail_atTop`,
  `ProbabilityTheory.tendsto_stdNormalTail_atBot`,
  `ProbabilityTheory.stdNormalTail_stdNormalQuantile`,
  `ProbabilityTheory.stdNormalTail_stdNormalUpperQuantile`,
  `ProbabilityTheory.stdNormalQuantile_stdNormalTail`: standard normal survival function
  $\bar\Phi$ and bridges to `gaussianQ`, `millsRatio`, and `stdNormalQuantile`.
- `ProbabilityTheory.stdNormalTail_lt_half_mul_exp_neg_sq_div_two`,
  `ProbabilityTheory.stdNormalTail_le_half_mul_exp_neg_sq_div_two`,
  `ProbabilityTheory.stdNormalTail_lt_exp_neg_sq_div_two`,
  `ProbabilityTheory.stdNormalTail_le_exp_neg_sq_div_two`,
  `ProbabilityTheory.div_add_one_mul_stdNormalPDF_lt_stdNormalTail`,
  `ProbabilityTheory.div_add_one_mul_stdNormalPDF_le_stdNormalTail`,
  `ProbabilityTheory.stdNormalTail_lt_stdNormalPDF_div`,
  `ProbabilityTheory.stdNormalTail_le_stdNormalPDF_div`,
  `ProbabilityTheory.gordon_mills_two_sided_stdNormalTail`,
  `ProbabilityTheory.gordon_mills_two_sided_millsRatio`,
  `ProbabilityTheory.komatsu_lower_lt_millsRatio`,
  `ProbabilityTheory.millsRatio_lt_komatsu_upper`,
  `ProbabilityTheory.komatsu_two_sided_millsRatio`,
  `ProbabilityTheory.komatsu_lower_lt_stdNormalTail`,
  `ProbabilityTheory.komatsu_lower_le_stdNormalTail`,
  `ProbabilityTheory.stdNormalTail_lt_komatsu_upper`,
  `ProbabilityTheory.stdNormalTail_le_komatsu_upper`,
  `ProbabilityTheory.komatsu_two_sided_stdNormalTail`,
  `ProbabilityTheory.komatsu_two_sided_stdNormalTail_strict`,
  `ProbabilityTheory.not_millsRatio_le_komatsu_upper_neg_two`,
  `ProbabilityTheory.not_stdNormalTail_le_komatsu_upper_neg_two`: Chernoff, Gordon--Mills, and
  Komatsu sharp two-sided tail inequalities with negative-axis failure witnesses.
- `ProbabilityTheory.strictConcaveOn_log_stdNormalTail`,
  `ProbabilityTheory.concaveOn_log_stdNormalTail`,
  `ProbabilityTheory.strictConcaveOn_log_stdNormalCDF`,
  `ProbabilityTheory.concaveOn_log_stdNormalCDF`: strict log-concavity of $\bar\Phi$ and $\Phi$.
- `ProbabilityTheory.stdNormalHazard`, `ProbabilityTheory.stdNormalHazard_def`,
  `ProbabilityTheory.stdNormalHazard_eq_inv_millsRatio`,
  `ProbabilityTheory.stdNormalHazard_pos`, `ProbabilityTheory.stdNormalHazard_nonneg`,
  `ProbabilityTheory.stdNormalHazard_ne_zero`, `ProbabilityTheory.stdNormalHazard_zero`,
  `ProbabilityTheory.lt_stdNormalHazard`, `ProbabilityTheory.stdNormalHazard_lt_add_inv`,
  `ProbabilityTheory.hasDerivAt_stdNormalHazard`, `ProbabilityTheory.deriv_stdNormalHazard`,
  `ProbabilityTheory.differentiable_stdNormalHazard`,
  `ProbabilityTheory.continuous_stdNormalHazard`, `ProbabilityTheory.contDiff_stdNormalHazard`,
  `ProbabilityTheory.deriv_stdNormalHazard_pos`,
  `ProbabilityTheory.deriv_stdNormalHazard_lt_one`,
  `ProbabilityTheory.strictMono_stdNormalHazard`, `ProbabilityTheory.monotone_stdNormalHazard`,
  `ProbabilityTheory.strictAnti_stdNormalHazard_sub_self`,
  `ProbabilityTheory.hasDerivAt_deriv_stdNormalHazard`,
  `ProbabilityTheory.deriv2_stdNormalHazard_pos`,
  `ProbabilityTheory.strictMono_deriv_stdNormalHazard`,
  `ProbabilityTheory.strictConvexOn_stdNormalHazard`,
  `ProbabilityTheory.convexOn_stdNormalHazard`,
  `ProbabilityTheory.tendsto_stdNormalHazard_atBot`,
  `ProbabilityTheory.tendsto_stdNormalHazard_sub_self_atTop`: standard normal hazard rate (inverse
  Mills ratio), its derivative bounds, strict monotonicity, strict convexity, and asymptotics.

## References

* Botao Hao, Rahul Jain, Tor Lattimore, Benjamin Van Roy, Zheng Wen, *Leveraging Demonstrations
  to Improve Online Learning: Quality Matters*, arXiv:2302.03319 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace ProbabilityTheory

/-! ### Standard normal survival (upper tail) function -/

/-- The standard normal survival (upper tail) function $\bar\Phi(x) = 1 - \Phi(x)$. -/
def stdNormalTail (x : ℝ) : ℝ :=
  1 - stdNormalCDF x

/-- Defining identity for `ProbabilityTheory.stdNormalTail`. -/
theorem stdNormalTail_def (x : ℝ) :
    stdNormalTail x = 1 - stdNormalCDF x := by
  rfl

/-- Exact equality between `ProbabilityTheory.stdNormalTail` and `ProbabilityTheory.gaussianQ`. -/
theorem stdNormalTail_eq_gaussianQ (x : ℝ) :
    stdNormalTail x = gaussianQ x := by
  rw [stdNormalTail_def, stdNormalCDF_def, gaussianQ_eq_one_sub_cdf]

/-- Reflection representation $\bar\Phi(x) = \Phi(-x)$. -/
theorem stdNormalTail_eq_stdNormalCDF_neg (x : ℝ) :
    stdNormalTail x = stdNormalCDF (-x) := by
  rw [stdNormalTail_def, stdNormalCDF_neg]

/-- Improper-integral representation $\bar\Phi(x) = \int_x^\infty \phi(t)\,\mathrm{d}t$. -/
theorem stdNormalTail_eq_integral_Ioi (x : ℝ) :
    stdNormalTail x = ∫ t in Set.Ioi x, stdNormalPDF t := by
  have hfun : stdNormalPDF = gaussianPDFReal 0 1 := funext stdNormalPDF_def
  rw [stdNormalTail_eq_gaussianQ, gaussianQ_eq_integral_gaussianPDFReal, hfun]

/-- Measure representation $\bar\Phi(x) = \mathcal{N}(0, 1)((x, \infty))$. -/
theorem stdNormalTail_eq_measureReal_Ioi (x : ℝ) :
    stdNormalTail x = (gaussianReal 0 1).real (Set.Ioi x) := by
  rw [stdNormalTail_eq_gaussianQ, gaussianQ_eq_measureReal_Ioi]

/-- Complementary error-function representation
$\bar\Phi(x) = \frac{1}{2}\mathrm{erfc}(x / \sqrt{2})$. -/
theorem stdNormalTail_eq_erfc_div_two (x : ℝ) :
    stdNormalTail x = TauCeti.Real.erfc (x / Real.sqrt 2) / 2 := by
  rw [stdNormalTail_eq_gaussianQ, gaussianQ_eq_erfc_div_two]

/-- Factorization $\bar\Phi(x) = R(x)\,\phi(x)$ via Mills' ratio. -/
theorem stdNormalTail_eq_millsRatio_mul_stdNormalPDF (x : ℝ) :
    stdNormalTail x = millsRatio x * stdNormalPDF x := by
  rw [stdNormalTail_eq_gaussianQ, stdNormalPDF_def, gaussianQ_eq_millsRatio_mul_gaussianPDFReal]

/-- Ratio formula $R(x) = \bar\Phi(x) / \phi(x)$ for `ProbabilityTheory.millsRatio`. -/
theorem millsRatio_eq_stdNormalTail_div_stdNormalPDF (x : ℝ) :
    millsRatio x = stdNormalTail x / stdNormalPDF x := by
  rw [millsRatio_def, stdNormalTail_eq_gaussianQ, stdNormalPDF_def]

/-- Median evaluation $\bar\Phi(0) = 1 / 2$. -/
@[simp, grind =]
theorem stdNormalTail_zero : stdNormalTail 0 = 1 / 2 := by
  rw [stdNormalTail_eq_gaussianQ, gaussianQ_zero]

/-- Reflection identity $\bar\Phi(-x) = \Phi(x)$. -/
theorem stdNormalTail_neg (x : ℝ) : stdNormalTail (-x) = stdNormalCDF x := by
  rw [stdNormalTail_eq_stdNormalCDF_neg, neg_neg]

/-- Complementary reflection sum $\bar\Phi(x) + \bar\Phi(-x) = 1$. -/
theorem stdNormalTail_add_stdNormalTail_neg (x : ℝ) :
    stdNormalTail x + stdNormalTail (-x) = 1 := by
  rw [stdNormalTail_def, stdNormalTail_neg]
  ring

/-- Complementarity identity $\Phi(x) + \bar\Phi(x) = 1$. -/
theorem stdNormalCDF_add_stdNormalTail (x : ℝ) :
    stdNormalCDF x + stdNormalTail x = 1 := by
  rw [stdNormalTail_def]
  ring

/-- The standard normal survival function is strictly positive everywhere on $\mathbb{R}$. -/
theorem stdNormalTail_pos (x : ℝ) : 0 < stdNormalTail x := by
  rw [stdNormalTail_eq_gaussianQ]
  exact gaussianQ_pos x

/-- The standard normal survival function is nonnegative everywhere on $\mathbb{R}$. -/
theorem stdNormalTail_nonneg (x : ℝ) : 0 ≤ stdNormalTail x :=
  (stdNormalTail_pos x).le

/-- The standard normal survival function never vanishes on $\mathbb{R}$. -/
theorem stdNormalTail_ne_zero (x : ℝ) : stdNormalTail x ≠ 0 :=
  (stdNormalTail_pos x).ne'

/-- The standard normal survival function is strictly less than $1$ everywhere on $\mathbb{R}$. -/
theorem stdNormalTail_lt_one (x : ℝ) : stdNormalTail x < 1 := by
  rw [stdNormalTail_eq_gaussianQ]
  exact gaussianQ_lt_one x

/-- The standard normal survival function is at most $1$ everywhere on $\mathbb{R}$. -/
theorem stdNormalTail_le_one (x : ℝ) : stdNormalTail x ≤ 1 :=
  (stdNormalTail_lt_one x).le

/-- Every value of `ProbabilityTheory.stdNormalTail` lies in $(0, 1)$. -/
theorem stdNormalTail_mem_Ioo (x : ℝ) : stdNormalTail x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨stdNormalTail_pos x, stdNormalTail_lt_one x⟩

/-- Strict derivative of the standard normal survival function: $\bar\Phi'(x) = -\phi(x)$. -/
theorem hasStrictDerivAt_stdNormalTail (x : ℝ) :
    HasStrictDerivAt stdNormalTail (-stdNormalPDF x) x := by
  have hfun : stdNormalTail = gaussianQ := funext stdNormalTail_eq_gaussianQ
  rw [hfun, stdNormalPDF_def]
  exact hasStrictDerivAt_gaussianQ x

/-- First derivative of the standard normal survival function: $\bar\Phi'(x) = -\phi(x)$. -/
theorem hasDerivAt_stdNormalTail (x : ℝ) :
    HasDerivAt stdNormalTail (-stdNormalPDF x) x :=
  (hasStrictDerivAt_stdNormalTail x).hasDerivAt

/-- Derivative identity `deriv stdNormalTail x = -stdNormalPDF x`. -/
theorem deriv_stdNormalTail (x : ℝ) :
    deriv stdNormalTail x = -stdNormalPDF x :=
  (hasDerivAt_stdNormalTail x).deriv

/-- Smoothness of arbitrary order for `ProbabilityTheory.stdNormalTail`. -/
theorem contDiff_stdNormalTail {n : ℕ∞} : ContDiff ℝ n stdNormalTail := by
  have hfun : stdNormalTail = gaussianQ := funext stdNormalTail_eq_gaussianQ
  rw [hfun]
  exact contDiff_gaussianQ

/-- Global differentiability of `ProbabilityTheory.stdNormalTail`. -/
theorem differentiable_stdNormalTail : Differentiable ℝ stdNormalTail :=
  fun x ↦ (hasDerivAt_stdNormalTail x).differentiableAt

/-- Continuity of `ProbabilityTheory.stdNormalTail`. -/
theorem continuous_stdNormalTail : Continuous stdNormalTail :=
  differentiable_stdNormalTail.continuous

/-- `ProbabilityTheory.stdNormalTail` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_stdNormalTail : StrictAnti stdNormalTail := by
  have hfun : stdNormalTail = gaussianQ := funext stdNormalTail_eq_gaussianQ
  rw [hfun]
  exact strictAnti_gaussianQ

/-- `ProbabilityTheory.stdNormalTail` is antitone on $\mathbb{R}$. -/
theorem antitone_stdNormalTail : Antitone stdNormalTail :=
  strictAnti_stdNormalTail.antitone

/-- Upper limit $\lim_{x \to +\infty} \bar\Phi(x) = 0$. -/
theorem tendsto_stdNormalTail_atTop : Tendsto stdNormalTail atTop (𝓝 0) := by
  have hfun : stdNormalTail = gaussianQ := funext stdNormalTail_eq_gaussianQ
  rw [hfun]
  exact tendsto_gaussianQ_atTop

/-- Lower limit $\lim_{x \to -\infty} \bar\Phi(x) = 1$. -/
theorem tendsto_stdNormalTail_atBot : Tendsto stdNormalTail atBot (𝓝 1) := by
  have hfun : stdNormalTail = gaussianQ := funext stdNormalTail_eq_gaussianQ
  rw [hfun]
  exact tendsto_gaussianQ_atBot

/-- Evaluation of $\bar\Phi$ at a lower quantile: $\bar\Phi(\Phi^{-1}(p)) = 1 - p$ for
$p \in (0, 1)$. -/
theorem stdNormalTail_stdNormalQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    stdNormalTail (stdNormalQuantile p) = 1 - p := by
  rw [stdNormalTail_def, stdNormalCDF_stdNormalQuantile hp0 hp1]

/-- Evaluation of $\bar\Phi$ at an upper quantile: $\bar\Phi(z_p) = p$ for $p \in (0, 1)$. -/
theorem stdNormalTail_stdNormalUpperQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    stdNormalTail (stdNormalUpperQuantile p) = p := by
  rw [stdNormalTail_def, stdNormalCDF_stdNormalUpperQuantile hp0 hp1]
  ring

/-- Left-inversion of $\bar\Phi$ by `ProbabilityTheory.stdNormalQuantile`:
$\Phi^{-1}(\bar\Phi(x)) = -x$ for all $x \in \mathbb{R}$. -/
theorem stdNormalQuantile_stdNormalTail (x : ℝ) :
    stdNormalQuantile (stdNormalTail x) = -x := by
  rw [stdNormalTail_eq_stdNormalCDF_neg, stdNormalQuantile_stdNormalCDF]

/-! ### Chernoff, Gordon--Mills, and Komatsu sharp tail bounds -/

/-- Strict refined Chernoff bound $\bar\Phi(x) < \frac{1}{2} e^{-x^2 / 2}$ for $x > 0$. -/
theorem stdNormalTail_lt_half_mul_exp_neg_sq_div_two {x : ℝ} (hx : 0 < x) :
    stdNormalTail x < (1 / 2) * Real.exp (-x ^ 2 / 2) := by
  rw [stdNormalTail_eq_gaussianQ]
  exact gaussianQ_lt_half_mul_exp_neg_sq_div_two hx

/-- Refined Chernoff bound $\bar\Phi(x) \le \frac{1}{2} e^{-x^2 / 2}$ for $x \ge 0$. -/
theorem stdNormalTail_le_half_mul_exp_neg_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    stdNormalTail x ≤ (1 / 2) * Real.exp (-x ^ 2 / 2) := by
  rw [stdNormalTail_eq_gaussianQ]
  exact gaussianQ_le_half_mul_exp_neg_sq_div_two hx

/-- Strict Chernoff bound $\bar\Phi(x) < e^{-x^2 / 2}$ for $x \ge 0$. -/
theorem stdNormalTail_lt_exp_neg_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    stdNormalTail x < Real.exp (-x ^ 2 / 2) := by
  have hle := stdNormalTail_le_half_mul_exp_neg_sq_div_two hx
  have hexp : 0 < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
  linarith

/-- Classical Chernoff bound $\bar\Phi(x) \le e^{-x^2 / 2}$ for $x \ge 0$. -/
theorem stdNormalTail_le_exp_neg_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    stdNormalTail x ≤ Real.exp (-x ^ 2 / 2) :=
  (stdNormalTail_lt_exp_neg_sq_div_two hx).le

/-- Strict Gordon lower bound $\frac{x}{x^2 + 1}\,\phi(x) < \bar\Phi(x)$ for all $x \in \mathbb{R}$.
-/
theorem div_add_one_mul_stdNormalPDF_lt_stdNormalTail (x : ℝ) :
    x / (x ^ 2 + 1) * stdNormalPDF x < stdNormalTail x := by
  rw [stdNormalPDF_def, stdNormalTail_eq_gaussianQ]
  exact div_add_one_mul_gaussianPDFReal_lt_gaussianQ x

/-- Non-strict Gordon lower bound $\frac{x}{x^2 + 1}\,\phi(x) \le \bar\Phi(x)$ for all
$x \in \mathbb{R}$. -/
theorem div_add_one_mul_stdNormalPDF_le_stdNormalTail (x : ℝ) :
    x / (x ^ 2 + 1) * stdNormalPDF x ≤ stdNormalTail x :=
  (div_add_one_mul_stdNormalPDF_lt_stdNormalTail x).le

/-- Strict Mills upper bound $\bar\Phi(x) < \phi(x) / x$ for $x > 0$. -/
theorem stdNormalTail_lt_stdNormalPDF_div {x : ℝ} (hx : 0 < x) :
    stdNormalTail x < stdNormalPDF x / x := by
  rw [lt_div_iff₀ hx, mul_comm, stdNormalTail_eq_gaussianQ, stdNormalPDF_def]
  exact mul_gaussianQ_lt_gaussianPDFReal x

/-- Non-strict Mills upper bound $\bar\Phi(x) \le \phi(x) / x$ for $x > 0$. -/
theorem stdNormalTail_le_stdNormalPDF_div {x : ℝ} (hx : 0 < x) :
    stdNormalTail x ≤ stdNormalPDF x / x :=
  (stdNormalTail_lt_stdNormalPDF_div hx).le

/-- Two-sided Gordon--Mills tail inequality
$\frac{x}{x^2 + 1}\,\phi(x) < \bar\Phi(x) < \frac{\phi(x)}{x}$ for $x > 0$. -/
theorem gordon_mills_two_sided_stdNormalTail {x : ℝ} (hx : 0 < x) :
    x / (x ^ 2 + 1) * stdNormalPDF x < stdNormalTail x ∧
      stdNormalTail x < stdNormalPDF x / x :=
  ⟨div_add_one_mul_stdNormalPDF_lt_stdNormalTail x, stdNormalTail_lt_stdNormalPDF_div hx⟩

/-- Two-sided Gordon--Mills inequality on Mills' ratio:
$\frac{x}{x^2 + 1} < R(x) < x^{-1}$ for $x > 0$. -/
theorem gordon_mills_two_sided_millsRatio {x : ℝ} (hx : 0 < x) :
    x / (x ^ 2 + 1) < millsRatio x ∧ millsRatio x < x⁻¹ :=
  ⟨div_add_one_lt_millsRatio x, millsRatio_lt_inv hx⟩

/-- Strict Komatsu--Birnbaum lower bound on Mills' ratio:
$\frac{2}{\sqrt{x^2 + 4} + x} < R(x)$ for all $x \in \mathbb{R}$. -/
theorem komatsu_lower_lt_millsRatio (x : ℝ) :
    2 / (Real.sqrt (x ^ 2 + 4) + x) < millsRatio x :=
  two_div_sqrt_add_lt_millsRatio x

/-- Strict Komatsu upper bound on Mills' ratio:
$R(x) < \frac{2}{\sqrt{x^2 + 2} + x}$ for all $x \ge 0$. -/
theorem millsRatio_lt_komatsu_upper {x : ℝ} (hx : 0 ≤ x) :
    millsRatio x < 2 / (Real.sqrt (x ^ 2 + 2) + x) := by
  have hmit := millsRatio_le_mitrinovic hx
  have h2_lt : (2 : ℝ) < 8 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hsqrt_lt : Real.sqrt (x ^ 2 + 2) < Real.sqrt (x ^ 2 + 8 / Real.pi) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hden_pos : 0 < Real.sqrt (x ^ 2 + 2) + x := by
    have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + 2) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hcomp : 2 / (x + Real.sqrt (x ^ 2 + 8 / Real.pi)) < 2 / (Real.sqrt (x ^ 2 + 2) + x) :=
    div_lt_div_of_pos_left (by positivity : (0 : ℝ) < 2) hden_pos (by linarith)
  exact lt_of_le_of_lt hmit hcomp

/-- Komatsu's two-sided inequality on Mills' ratio for $x \ge 0$:
$\frac{2}{\sqrt{x^2 + 4} + x} < R(x) < \frac{2}{\sqrt{x^2 + 2} + x}$. -/
theorem komatsu_two_sided_millsRatio {x : ℝ} (hx : 0 ≤ x) :
    2 / (Real.sqrt (x ^ 2 + 4) + x) < millsRatio x ∧
      millsRatio x < 2 / (Real.sqrt (x ^ 2 + 2) + x) :=
  ⟨komatsu_lower_lt_millsRatio x, millsRatio_lt_komatsu_upper hx⟩

/-- Strict Komatsu--Birnbaum lower bound on the standard normal tail:
$\frac{2\,\phi(x)}{\sqrt{x^2 + 4} + x} < \bar\Phi(x)$ for all $x \in \mathbb{R}$. -/
theorem komatsu_lower_lt_stdNormalTail (x : ℝ) :
    2 * stdNormalPDF x / (Real.sqrt (x ^ 2 + 4) + x) < stdNormalTail x := by
  rw [stdNormalPDF_def, stdNormalTail_eq_gaussianQ]
  exact two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ x

/-- Non-strict Komatsu--Birnbaum lower bound on the standard normal tail for all $x \in \mathbb{R}$.
-/
theorem komatsu_lower_le_stdNormalTail (x : ℝ) :
    2 * stdNormalPDF x / (Real.sqrt (x ^ 2 + 4) + x) ≤ stdNormalTail x :=
  (komatsu_lower_lt_stdNormalTail x).le

/-- Strict Komatsu upper bound on the standard normal tail:
$\bar\Phi(x) < \frac{2\,\phi(x)}{\sqrt{x^2 + 2} + x}$ for all $x \ge 0$. -/
theorem stdNormalTail_lt_komatsu_upper {x : ℝ} (hx : 0 ≤ x) :
    stdNormalTail x < 2 * stdNormalPDF x / (Real.sqrt (x ^ 2 + 2) + x) := by
  rw [stdNormalTail_eq_millsRatio_mul_stdNormalPDF]
  have hmul := mul_lt_mul_of_pos_right (millsRatio_lt_komatsu_upper hx) (stdNormalPDF_pos x)
  simpa [div_mul_eq_mul_div] using hmul

/-- Non-strict Komatsu upper bound on the standard normal tail for all $x \ge 0$. -/
theorem stdNormalTail_le_komatsu_upper {x : ℝ} (hx : 0 ≤ x) :
    stdNormalTail x ≤ 2 * stdNormalPDF x / (Real.sqrt (x ^ 2 + 2) + x) :=
  (stdNormalTail_lt_komatsu_upper hx).le

/-- Komatsu's two-sided Gaussian tail inequality for $x \ge 0$:
$\frac{2\,\phi(x)}{\sqrt{x^2 + 4} + x} \le \bar\Phi(x) \le \frac{2\,\phi(x)}{\sqrt{x^2 + 2} + x}$.
-/
theorem komatsu_two_sided_stdNormalTail {x : ℝ} (hx : 0 ≤ x) :
    2 * stdNormalPDF x / (Real.sqrt (x ^ 2 + 4) + x) ≤ stdNormalTail x ∧
      stdNormalTail x ≤ 2 * stdNormalPDF x / (Real.sqrt (x ^ 2 + 2) + x) :=
  ⟨komatsu_lower_le_stdNormalTail x, stdNormalTail_le_komatsu_upper hx⟩

/-- Strict form of Komatsu's two-sided Gaussian tail inequality for $x \ge 0$. -/
theorem komatsu_two_sided_stdNormalTail_strict {x : ℝ} (hx : 0 ≤ x) :
    2 * stdNormalPDF x / (Real.sqrt (x ^ 2 + 4) + x) < stdNormalTail x ∧
      stdNormalTail x < 2 * stdNormalPDF x / (Real.sqrt (x ^ 2 + 2) + x) :=
  ⟨komatsu_lower_lt_stdNormalTail x, stdNormalTail_lt_komatsu_upper hx⟩

private lemma komatsu_upper_neg_two_lt_millsRatio :
    2 / (Real.sqrt ((-2 : ℝ) ^ 2 + 2) + (-2)) < millsRatio (-2) := by
  have hsqrt6_gt : (2 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt6_lt : Real.sqrt 6 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hrad_eq : Real.sqrt ((-2 : ℝ) ^ 2 + 2) + (-2) = Real.sqrt 6 - 2 := by
    norm_num
    ring
  have hlhs_eq : 2 / (Real.sqrt 6 - 2) = Real.sqrt 6 + 2 := by
    have hne : Real.sqrt 6 - 2 ≠ 0 := by linarith
    rw [div_eq_iff hne]
    have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hlhs_lt : 2 / (Real.sqrt ((-2 : ℝ) ^ 2 + 2) + (-2)) < 5 := by
    rw [hrad_eq, hlhs_eq]
    linarith
  have hpi : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_three]
  have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hexp2 : (25 / 4 : ℝ) < Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h2]
    nlinarith
  have hQ : (1 / 2 : ℝ) < gaussianQ (-2) := half_lt_gaussianQ_of_neg (by norm_num)
  have hphi : stdNormalPDF (-2) = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp 2)⁻¹ := by
    rw [stdNormalPDF_eq, show -((-2 : ℝ) ^ 2) / 2 = -(2 : ℝ) by norm_num, Real.exp_neg]
  have hmills : millsRatio (-2) = gaussianQ (-2) * (Real.sqrt (2 * Real.pi) * Real.exp 2) := by
    rw [millsRatio_def, ← stdNormalPDF_def, hphi, div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
  have hrhs_gt : (25 / 4 : ℝ) < millsRatio (-2) := by
    rw [hmills]
    have hprod : (25 / 2 : ℝ) < Real.sqrt (2 * Real.pi) * Real.exp 2 := by nlinarith
    nlinarith
  linarith

/-- Sharpness witness for Komatsu's upper bound on Mills' ratio: the nonnegativity hypothesis
$x \ge 0$ cannot be dropped, as the bound fails at $x = -2$. -/
theorem not_millsRatio_le_komatsu_upper_neg_two :
    ¬ millsRatio (-2) ≤ 2 / (Real.sqrt ((-2 : ℝ) ^ 2 + 2) + (-2)) :=
  not_le.mpr komatsu_upper_neg_two_lt_millsRatio

/-- Sharpness witness for Komatsu's upper bound on the standard normal tail: the bound fails at
$x = -2$. -/
theorem not_stdNormalTail_le_komatsu_upper_neg_two :
    ¬ stdNormalTail (-2) ≤ 2 * stdNormalPDF (-2) / (Real.sqrt ((-2 : ℝ) ^ 2 + 2) + (-2)) := by
  rw [stdNormalTail_eq_millsRatio_mul_stdNormalPDF]
  have hmul := mul_lt_mul_of_pos_right komatsu_upper_neg_two_lt_millsRatio (stdNormalPDF_pos (-2))
  exact not_le.mpr (by simpa [div_mul_eq_mul_div] using hmul)

/-! ### Log-concavity of `stdNormalTail` and `stdNormalCDF` -/

/-- Strict log-concavity of the standard normal survival function $\bar\Phi$ on $\mathbb{R}$. -/
theorem strictConcaveOn_log_stdNormalTail :
    StrictConcaveOn ℝ Set.univ (fun x ↦ Real.log (stdNormalTail x)) := by
  have hfun : (fun x ↦ Real.log (stdNormalTail x)) = logGaussianQ := by
    funext x
    rw [logGaussianQ_def, stdNormalTail_eq_gaussianQ]
  rw [hfun]
  exact strictConcaveOn_logGaussianQ

/-- Log-concavity of the standard normal survival function $\bar\Phi$ on $\mathbb{R}$. -/
theorem concaveOn_log_stdNormalTail :
    ConcaveOn ℝ Set.univ (fun x ↦ Real.log (stdNormalTail x)) :=
  strictConcaveOn_log_stdNormalTail.concaveOn

/-- Strict log-concavity of the standard normal cumulative distribution function $\Phi$ on
$\mathbb{R}$. -/
theorem strictConcaveOn_log_stdNormalCDF :
    StrictConcaveOn ℝ Set.univ (fun x ↦ Real.log (stdNormalCDF x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hneg_ne : -x ≠ -y := fun h ↦ hxy (neg_injective h)
  have hconc := strictConcaveOn_log_stdNormalTail.2 (Set.mem_univ (-x)) (Set.mem_univ (-y))
    hneg_ne ha hb hab
  have hcomb : a • (-x) + b • (-y) = -(a • x + b • y) := by
    simp [smul_eq_mul]
    ring
  rw [hcomb] at hconc
  dsimp only at hconc ⊢
  rw [stdNormalTail_neg, stdNormalTail_neg, stdNormalTail_neg] at hconc
  exact hconc

/-- Log-concavity of the standard normal cumulative distribution function $\Phi$ on $\mathbb{R}$. -/
theorem concaveOn_log_stdNormalCDF :
    ConcaveOn ℝ Set.univ (fun x ↦ Real.log (stdNormalCDF x)) :=
  strictConcaveOn_log_stdNormalCDF.concaveOn

/-! ### Standard normal hazard rate (inverse Mills ratio) -/

/-- The standard normal hazard rate (inverse Mills ratio)
$h(x) = \phi(x) / \bar\Phi(x) = \phi(x) / (1 - \Phi(x))$. -/
def stdNormalHazard (x : ℝ) : ℝ :=
  stdNormalPDF x / stdNormalTail x

/-- Defining ratio formula for `ProbabilityTheory.stdNormalHazard`. -/
theorem stdNormalHazard_def (x : ℝ) :
    stdNormalHazard x = stdNormalPDF x / stdNormalTail x := by
  rfl

/-- Inverse-Mills-ratio identity $h(x) = R(x)^{-1}$. -/
theorem stdNormalHazard_eq_inv_millsRatio (x : ℝ) :
    stdNormalHazard x = (millsRatio x)⁻¹ := by
  rw [stdNormalHazard_def, millsRatio_eq_stdNormalTail_div_stdNormalPDF, inv_div]

/-- The standard normal hazard rate is strictly positive everywhere on $\mathbb{R}$. -/
theorem stdNormalHazard_pos (x : ℝ) : 0 < stdNormalHazard x :=
  div_pos (stdNormalPDF_pos x) (stdNormalTail_pos x)

/-- The standard normal hazard rate is nonnegative everywhere on $\mathbb{R}$. -/
theorem stdNormalHazard_nonneg (x : ℝ) : 0 ≤ stdNormalHazard x :=
  (stdNormalHazard_pos x).le

/-- The standard normal hazard rate never vanishes on $\mathbb{R}$. -/
theorem stdNormalHazard_ne_zero (x : ℝ) : stdNormalHazard x ≠ 0 :=
  (stdNormalHazard_pos x).ne'

/-- Evaluation of the standard normal hazard rate at the origin: $h(0) = \sqrt{2 / \pi}$. -/
@[simp, grind =]
theorem stdNormalHazard_zero : stdNormalHazard 0 = Real.sqrt (2 / Real.pi) := by
  rw [stdNormalHazard_def, stdNormalPDF_def, stdNormalTail_eq_gaussianQ,
    gaussianPDFReal_zero_div_gaussianQ_zero]

/-- Strict linear lower bound $x < h(x)$ for every $x \in \mathbb{R}$. -/
theorem lt_stdNormalHazard (x : ℝ) : x < stdNormalHazard x := by
  rw [stdNormalHazard_def, lt_div_iff₀ (stdNormalTail_pos x), stdNormalTail_eq_gaussianQ,
    stdNormalPDF_def]
  exact mul_gaussianQ_lt_gaussianPDFReal x

/-- Asymptotic upper bound $h(x) < x + x^{-1}$ for every $x > 0$. -/
theorem stdNormalHazard_lt_add_inv {x : ℝ} (hx : 0 < x) :
    stdNormalHazard x < x + x⁻¹ := by
  have hg := div_add_one_lt_millsRatio x
  have hpos : 0 < x / (x ^ 2 + 1) := div_pos hx (by positivity)
  rw [stdNormalHazard_eq_inv_millsRatio]
  have hinv := inv_strictAnti₀ hpos hg
  have hrew : (x / (x ^ 2 + 1))⁻¹ = x + x⁻¹ := by
    field_simp [hx.ne']
  rwa [hrew] at hinv

private lemma stdNormalHazard_eq_neg_logGaussianQDeriv (x : ℝ) :
    stdNormalHazard x = -logGaussianQDeriv x := by
  rw [stdNormalHazard_def, logGaussianQDeriv_def, stdNormalPDF_def, stdNormalTail_eq_gaussianQ]
  ring

/-- First derivative of the standard normal hazard rate: $h'(x) = h(x)(h(x) - x)$. -/
theorem hasDerivAt_stdNormalHazard (x : ℝ) :
    HasDerivAt stdNormalHazard (stdNormalHazard x * (stdNormalHazard x - x)) x := by
  have hfun : stdNormalHazard = -logGaussianQDeriv :=
    funext stdNormalHazard_eq_neg_logGaussianQDeriv
  have hderiv := (hasDerivAt_logGaussianQDeriv x).neg
  have hval : -logGaussianQSecondDeriv x = stdNormalHazard x * (stdNormalHazard x - x) := by
    rw [logGaussianQSecondDeriv_def, stdNormalHazard_def, stdNormalPDF_def,
      stdNormalTail_eq_gaussianQ]
    have hq : gaussianQ x ≠ 0 := gaussianQ_ne_zero x
    field_simp [hq]
    ring
  rw [← hval, hfun]
  exact hderiv

/-- Derivative identity `deriv stdNormalHazard x = stdNormalHazard x * (stdNormalHazard x - x)`. -/
theorem deriv_stdNormalHazard (x : ℝ) :
    deriv stdNormalHazard x = stdNormalHazard x * (stdNormalHazard x - x) :=
  (hasDerivAt_stdNormalHazard x).deriv

/-- Global differentiability of `ProbabilityTheory.stdNormalHazard`. -/
theorem differentiable_stdNormalHazard : Differentiable ℝ stdNormalHazard :=
  fun x ↦ (hasDerivAt_stdNormalHazard x).differentiableAt

/-- Continuity of `ProbabilityTheory.stdNormalHazard`. -/
theorem continuous_stdNormalHazard : Continuous stdNormalHazard :=
  differentiable_stdNormalHazard.continuous

/-- Smoothness of arbitrary order for `ProbabilityTheory.stdNormalHazard`. -/
theorem contDiff_stdNormalHazard {n : ℕ∞} : ContDiff ℝ n stdNormalHazard := by
  have hfun : stdNormalHazard = fun x ↦ stdNormalPDF x / stdNormalTail x :=
    funext stdNormalHazard_def
  rw [hfun]
  exact (contDiff_stdNormalPDF.of_le le_top).div contDiff_stdNormalTail stdNormalTail_ne_zero

/-- Strict positivity of the hazard derivative: $0 < h'(x)$ for all $x \in \mathbb{R}$. -/
theorem deriv_stdNormalHazard_pos (x : ℝ) : 0 < deriv stdNormalHazard x := by
  rw [deriv_stdNormalHazard]
  exact mul_pos (stdNormalHazard_pos x) (sub_pos.mpr (lt_stdNormalHazard x))

/-- Sampford's upper bound on the hazard derivative: $h'(x) < 1$ for all $x \in \mathbb{R}$. -/
theorem deriv_stdNormalHazard_lt_one (x : ℝ) : deriv stdNormalHazard x < 1 := by
  have hs := neg_one_lt_logGaussianQSecondDeriv x
  have hval : -logGaussianQSecondDeriv x = deriv stdNormalHazard x := by
    rw [logGaussianQSecondDeriv_def, deriv_stdNormalHazard, stdNormalHazard_def, stdNormalPDF_def,
      stdNormalTail_eq_gaussianQ]
    have hq : gaussianQ x ≠ 0 := gaussianQ_ne_zero x
    field_simp [hq]
    ring
  linarith

/-- Strict monotonicity of the standard normal hazard rate on $\mathbb{R}$. -/
theorem strictMono_stdNormalHazard : StrictMono stdNormalHazard :=
  strictMono_of_deriv_pos deriv_stdNormalHazard_pos

/-- Monotonicity of the standard normal hazard rate on $\mathbb{R}$. -/
theorem monotone_stdNormalHazard : Monotone stdNormalHazard :=
  strictMono_stdNormalHazard.monotone

/-- Strict decrease of the excess $x \mapsto h(x) - x$ on $\mathbb{R}$. -/
theorem strictAnti_stdNormalHazard_sub_self :
    StrictAnti (fun x ↦ stdNormalHazard x - x) := by
  refine strictAnti_of_deriv_neg fun x ↦ ?_
  have hd : HasDerivAt (fun y ↦ stdNormalHazard y - y)
      (stdNormalHazard x * (stdNormalHazard x - x) - 1) x :=
    (hasDerivAt_stdNormalHazard x).sub (hasDerivAt_id x)
  rw [hd.deriv, ← deriv_stdNormalHazard]
  linarith [deriv_stdNormalHazard_lt_one x]

/-- Second derivative of the standard normal hazard rate:
$h''(x) = h(x)(2 h(x)^2 - 3 x h(x) + x^2 - 1)$. -/
theorem hasDerivAt_deriv_stdNormalHazard (x : ℝ) :
    HasDerivAt (deriv stdNormalHazard)
      (stdNormalHazard x * (2 * stdNormalHazard x ^ 2 - 3 * x * stdNormalHazard x + x ^ 2 - 1))
      x := by
  have hfun : deriv stdNormalHazard = stdNormalHazard * fun y ↦ stdNormalHazard y - y :=
    funext deriv_stdNormalHazard
  have h1 := hasDerivAt_stdNormalHazard x
  have h2 : HasDerivAt (fun y ↦ stdNormalHazard y - y)
      (stdNormalHazard x * (stdNormalHazard x - x) - 1) x :=
    h1.sub (hasDerivAt_id x)
  have hmul := h1.mul h2
  have hval : stdNormalHazard x * (stdNormalHazard x - x) * (stdNormalHazard x - x) +
      stdNormalHazard x * (stdNormalHazard x * (stdNormalHazard x - x) - 1) =
      stdNormalHazard x *
        (2 * stdNormalHazard x ^ 2 - 3 * x * stdNormalHazard x + x ^ 2 - 1) := by
    ring
  rw [hfun, ← hval]
  exact hmul

/-- Sampford's strict positivity of the second derivative of the standard normal hazard rate:
$h''(x) > 0$ for every $x \in \mathbb{R}$. -/
theorem deriv2_stdNormalHazard_pos (x : ℝ) :
    0 < stdNormalHazard x *
      (2 * stdNormalHazard x ^ 2 - 3 * x * stdNormalHazard x + x ^ 2 - 1) := by
  have hh_pos : 0 < stdNormalHazard x := stdNormalHazard_pos x
  refine mul_pos hh_pos ?_
  by_cases hx : x ≤ -1
  · have hsq : 1 ≤ x ^ 2 := by nlinarith
    have hneg : 0 < -3 * x * stdNormalHazard x := by nlinarith
    nlinarith
  · push Not at hx
    have hden_pos : 0 < 3 * x + Real.sqrt (x ^ 2 + 8) := by
      by_cases hx0 : 0 ≤ x
      · have hsqrt : 0 < Real.sqrt (x ^ 2 + 8) := Real.sqrt_pos.mpr (by positivity)
        linarith
      · push Not at hx0
        have hlt : -3 * x < Real.sqrt (x ^ 2 + 8) := by
          rw [Real.lt_sqrt (by linarith)]
          nlinarith
        linarith
    have hsz := millsRatio_lt_szarekWerner hx
    have hmr_pos : 0 < millsRatio x := millsRatio_pos x
    have hprod : (3 * x + Real.sqrt (x ^ 2 + 8)) * millsRatio x < 4 := by
      have h1 := mul_lt_mul_of_pos_left hsz hden_pos
      have h2 : (3 * x + Real.sqrt (x ^ 2 + 8)) * (4 / (3 * x + Real.sqrt (x ^ 2 + 8))) = 4 := by
        field_simp [hden_pos.ne']
      linarith
    have hbound : 3 * x + Real.sqrt (x ^ 2 + 8) < 4 * stdNormalHazard x := by
      rw [stdNormalHazard_eq_inv_millsRatio]
      have h1 := mul_lt_mul_of_pos_right hprod (inv_pos.mpr hmr_pos)
      have h2 : (3 * x + Real.sqrt (x ^ 2 + 8)) * millsRatio x * (millsRatio x)⁻¹ =
          3 * x + Real.sqrt (x ^ 2 + 8) := by
        field_simp [hmr_pos.ne']
      linarith
    have hsqrt_lt : Real.sqrt (x ^ 2 + 8) < 4 * stdNormalHazard x - 3 * x := by linarith
    have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + 8) := Real.sqrt_pos.mpr (by positivity)
    have hsq_lt : x ^ 2 + 8 < (4 * stdNormalHazard x - 3 * x) ^ 2 := by
      have h1 : Real.sqrt (x ^ 2 + 8) ^ 2 < (4 * stdNormalHazard x - 3 * x) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (by positivity)] at h1
    nlinarith

/-- Strict monotonicity of the derivative of the standard normal hazard rate on $\mathbb{R}$. -/
theorem strictMono_deriv_stdNormalHazard : StrictMono (deriv stdNormalHazard) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_deriv_stdNormalHazard x).deriv]
  exact deriv2_stdNormalHazard_pos x

/-- Sampford's strict convexity of the standard normal hazard rate on $\mathbb{R}$. -/
theorem strictConvexOn_stdNormalHazard : StrictConvexOn ℝ Set.univ stdNormalHazard :=
  StrictMonoOn.strictConvexOn_of_deriv convex_univ continuous_stdNormalHazard.continuousOn
    (strictMono_deriv_stdNormalHazard.strictMonoOn _)

/-- Convexity of the standard normal hazard rate on $\mathbb{R}$. -/
theorem convexOn_stdNormalHazard : ConvexOn ℝ Set.univ stdNormalHazard :=
  strictConvexOn_stdNormalHazard.convexOn

/-- Lower limit of the standard normal hazard rate: $\lim_{x \to -\infty} h(x) = 0$. -/
theorem tendsto_stdNormalHazard_atBot : Tendsto stdNormalHazard atBot (𝓝 0) := by
  have hfun : stdNormalHazard = stdNormalPDF / stdNormalTail :=
    funext stdNormalHazard_def
  rw [hfun]
  have hpdf : Tendsto stdNormalPDF atBot (𝓝 0) :=
    tendsto_stdNormalPDF_cocompact.mono_left atBot_le_cocompact
  simpa using hpdf.div tendsto_stdNormalTail_atBot one_ne_zero

/-- Asymptotic behavior at $+\infty$: $\lim_{x \to +\infty} (h(x) - x) = 0$. -/
theorem tendsto_stdNormalHazard_sub_self_atTop :
    Tendsto (fun x ↦ stdNormalHazard x - x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · exact Eventually.of_forall fun x ↦ (sub_pos.mpr (lt_stdNormalHazard x)).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    linarith [stdNormalHazard_lt_add_inv hx]

end ProbabilityTheory

end
