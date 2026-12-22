module

public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The Gaussian-Smoothed ReLU Function

This module develops the analytic theory of the Gaussian-smoothed ReLU expectation
$g(b) = \mathbb{E}_{Z \sim \mathcal{N}(0, 1)}[\max(Z + b, 0)]$ (`ProbabilityTheory.smoothedRelu`)
and its strictly increasing inverse `ProbabilityTheory.smoothedReluInv` on $(0, \infty)$.

## Main declarations

- `ProbabilityTheory.smoothedRelu`, `ProbabilityTheory.smoothedRelu_def`: definition of
  $g(b) = \int_{\mathbb{R}} \max(z + b, 0)\,d\mathcal{N}(0, 1)(z)$.
- `ProbabilityTheory.integrable_max_add_zero_gaussianReal`,
  `ProbabilityTheory.smoothedRelu_eq_gaussianPDFReal_add_mul_cdf`,
  `ProbabilityTheory.smoothedRelu_neg_eq_gaussianPDFReal_sub_mul_gaussianQ`,
  `ProbabilityTheory.smoothedRelu_sub_self_eq`: integrability and the closed-form identity
  $g(b) = \phi(b) + b\,\Phi(b)$, reflection identity $g(b) - b = g(-b)$, and tail formula
  $g(-b) = \phi(b) - b\,Q(b)$.
- `ProbabilityTheory.smoothedRelu_pos`, `ProbabilityTheory.smoothedRelu_zero`,
  `ProbabilityTheory.smoothedRelu_zero_sq`, `ProbabilityTheory.hasDerivAt_smoothedRelu`,
  `ProbabilityTheory.deriv_smoothedRelu`, `ProbabilityTheory.contDiff_smoothedRelu`,
  `ProbabilityTheory.strictMono_smoothedRelu`, `ProbabilityTheory.strictConvexOn_smoothedRelu`,
  `ProbabilityTheory.tendsto_smoothedRelu_atBot`, `ProbabilityTheory.tendsto_smoothedRelu_atTop`:
  strict positivity, value at $0$, derivative $g'(b) = \Phi(b)$, smoothness, strict monotonicity,
  strict convexity, and asymptotic limits.
- `ProbabilityTheory.smoothedReluInv`, `ProbabilityTheory.smoothedRelu_smoothedReluInv`,
  `ProbabilityTheory.smoothedReluInv_smoothedRelu`, `ProbabilityTheory.smoothedReluInv_lt_iff`,
  `ProbabilityTheory.smoothedReluInv_le_iff`, `ProbabilityTheory.strictMonoOn_smoothedReluInv`:
  guarded inverse of `ProbabilityTheory.smoothedRelu` on $(0, \infty)$ with order equivalences.
- `ProbabilityTheory.strictMono_smoothedRelu_div_cdf`,
  `ProbabilityTheory.div_pi_div_one_sub_le_smoothedRelu_div_cdf`,
  `ProbabilityTheory.tendsto_intervalIntegral_smoothedRelu_div_cdf_atBot`: strict increase of
  $b \mapsto g(b) / \Phi(b)$ from Sampford's inequality, lower bound
  $g(b) / \Phi(b) \ge \frac{2 / \pi}{1 - b}$ on $(-\infty, 0]$, and divergence of
  $\int_0^b \frac{g(u)}{\Phi(u)}\,du \to -\infty$ as $b \to -\infty$.

## References

* Kwangjun Ahn, Sébastien Bubeck, Sinho Chewi, Yin Tat Lee, Felipe Suarez, et al., *Learning
  threshold neurons via the "edge of stability"*, arXiv:2212.07469 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology NNReal

namespace ProbabilityTheory

/-! ### Definition, integrability, and closed form -/

/-- The Gaussian-smoothed ReLU function
$g(b) = \mathbb{E}_{Z \sim \mathcal{N}(0, 1)}[\max(Z + b, 0)]$. -/
def smoothedRelu (b : ℝ) : ℝ :=
  ∫ z, max (z + b) 0 ∂gaussianReal 0 1

/-- Defining expectation formula for `ProbabilityTheory.smoothedRelu`. -/
theorem smoothedRelu_def (b : ℝ) :
    smoothedRelu b = ∫ z, max (z + b) 0 ∂gaussianReal 0 1 := by
  rfl

/-- Integrability of `z ↦ max (z + b) 0` against the standard Gaussian measure
`gaussianReal 0 1`. -/
theorem integrable_max_add_zero_gaussianReal (b : ℝ) :
    Integrable (fun z ↦ max (z + b) 0) (gaussianReal 0 1) := by
  have hmeas : Measurable (fun z : ℝ ↦ max (z + b) 0) :=
    (continuous_id.add continuous_const).max continuous_const |>.measurable
  have hdom : Integrable (fun z : ℝ ↦ |z| + |b|) (gaussianReal 0 1) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).add (integrable_const |b|)
  refine Integrable.mono hdom hmeas.aestronglyMeasurable ?_
  filter_upwards with z
  simp only [Real.norm_eq_abs, abs_of_nonneg (le_max_right (z + b) 0)]
  rw [abs_of_nonneg (by positivity)]
  exact max_le ((le_abs_self (z + b)).trans (abs_add_le z b)) (by positivity)

private lemma gaussianPDFReal_zero_one_eq_smul (u : ℝ) :
    gaussianPDFReal 0 1 u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring]

private lemma tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hsq : Tendsto (fun z : ℝ ↦ z ^ 2 / 2) atTop atTop :=
    tendsto_atTop_mono (fun z ↦ by dsimp; nlinarith [sq_nonneg (z - 1)])
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 / 2 : ℝ))))
  have h0 : Tendsto (fun z : ℝ ↦ -z ^ 2 / 2) atTop atBot := by
    simpa [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp hsq
  have hexp : Tendsto (fun z : ℝ ↦ Real.exp (-z ^ 2 / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h0
  simpa only [funext gaussianPDFReal_zero_one_eq_smul, mul_zero] using
    hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹

/-- Closed form of the Gaussian-smoothed ReLU:
$g(b) = \phi(b) + b\,\Phi(b)$ for every $b \in \mathbb{R}$. -/
theorem smoothedRelu_eq_gaussianPDFReal_add_mul_cdf (b : ℝ) :
    smoothedRelu b = gaussianPDFReal 0 1 b + b * cdf (gaussianReal 0 1) b := by
  rw [smoothedRelu_def, integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero]
  have hind : (fun z : ℝ ↦ gaussianPDFReal 0 1 z • max (z + b) 0) =
      Set.indicator (Set.Ioi (-b)) (fun z ↦ gaussianPDFReal 0 1 z * (z + b)) := by
    ext z
    rw [smul_eq_mul, Set.indicator_apply]
    split_ifs with hz
    · rw [Set.mem_Ioi] at hz
      rw [max_eq_left (by linarith)]
    · rw [Set.mem_Ioi, not_lt] at hz
      rw [max_eq_right (by linarith), mul_zero]
  rw [hind, integral_indicator measurableSet_Ioi]
  have hint1 : IntegrableOn (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) (Set.Ioi (-b)) := by
    have habs : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z • |z|) volume :=
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).mp (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    have hcont : Continuous (gaussianPDFReal 0 1) :=
      (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := (0 : ℕ))).continuous
    have hmeas : Measurable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) :=
      (continuous_id.mul hcont).measurable
    refine (Integrable.mono habs hmeas.aestronglyMeasurable ?_).integrableOn
    filter_upwards with z
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z), abs_abs]
    rw [mul_comm]
  have hint2 : IntegrableOn (fun z : ℝ ↦ b * gaussianPDFReal 0 1 z) (Set.Ioi (-b)) :=
    ((integrable_gaussianPDFReal 0 1).const_mul b).integrableOn
  have hsplit : (fun z : ℝ ↦ gaussianPDFReal 0 1 z * (z + b)) =
      (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z + b * gaussianPDFReal 0 1 z) := by
    ext z; ring
  rw [hsplit, integral_add hint1 hint2]
  have hderiv : ∀ z ∈ Set.Ici (-b),
      HasDerivAt (fun u ↦ -gaussianPDFReal 0 1 u) (z * gaussianPDFReal 0 1 z) z := by
    intro z _
    refine (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).neg.congr_deriv ?_
    simp only [sub_zero, NNReal.coe_one, div_one]
    ring
  have htend : Tendsto (fun u ↦ -gaussianPDFReal 0 1 u) atTop (𝓝 0) := by
    simpa only [neg_zero] using tendsto_gaussianPDFReal_zero_one_atTop.neg
  have hfirst : (∫ z in Set.Ioi (-b), z * gaussianPDFReal 0 1 z) = gaussianPDFReal 0 1 b := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint1 htend, zero_sub, neg_neg,
      TauCeti.Probability.gaussianPDFReal_zero_neg]
  have hsecond : (∫ z in Set.Ioi (-b), b * gaussianPDFReal 0 1 z) =
      b * cdf (gaussianReal 0 1) b := by
    rw [integral_const_mul, TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero]
    simp only [zero_sub, neg_neg, NNReal.coe_one, Real.sqrt_one, div_one]
  rw [hfirst, hsecond]

/-- Tail representation at negated argument: $g(-b) = \phi(b) - b\,Q(b)$. -/
theorem smoothedRelu_neg_eq_gaussianPDFReal_sub_mul_gaussianQ (b : ℝ) :
    smoothedRelu (-b) = gaussianPDFReal 0 1 b - b * gaussianQ b := by
  rw [smoothedRelu_eq_gaussianPDFReal_add_mul_cdf, TauCeti.Probability.gaussianPDFReal_zero_neg,
    ← gaussianQ_eq_cdf_neg]
  ring

/-- Reflection identity for `ProbabilityTheory.smoothedRelu`: $g(b) - b = g(-b)$. -/
theorem smoothedRelu_sub_self_eq (b : ℝ) : smoothedRelu b - b = smoothedRelu (-b) := by
  rw [smoothedRelu_eq_gaussianPDFReal_add_mul_cdf,
    smoothedRelu_neg_eq_gaussianPDFReal_sub_mul_gaussianQ, gaussianQ_eq_one_sub_cdf]
  ring

/-! ### Positivity, evaluations, calculus, convexity, and limits -/

/-- The Gaussian-smoothed ReLU is strictly positive on $\mathbb{R}$. -/
theorem smoothedRelu_pos (b : ℝ) : 0 < smoothedRelu b := by
  rcases le_or_gt 0 b with hb | hb
  · rw [smoothedRelu_eq_gaussianPDFReal_add_mul_cdf]
    have hφ : 0 < gaussianPDFReal 0 1 b := gaussianPDFReal_pos 0 1 b one_ne_zero
    have hΦ : 0 ≤ b * cdf (gaussianReal 0 1) b :=
      mul_nonneg hb (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b).le
    linarith
  · rw [← neg_neg b, smoothedRelu_neg_eq_gaussianPDFReal_sub_mul_gaussianQ]
    exact sub_pos.mpr (mul_gaussianQ_lt_gaussianPDFReal (-b))

/-- The Gaussian-smoothed ReLU is nonnegative on $\mathbb{R}$. -/
theorem smoothedRelu_nonneg (b : ℝ) : 0 ≤ smoothedRelu b :=
  (smoothedRelu_pos b).le

/-- The Gaussian-smoothed ReLU is nowhere zero on $\mathbb{R}$. -/
theorem smoothedRelu_ne_zero (b : ℝ) : smoothedRelu b ≠ 0 :=
  (smoothedRelu_pos b).ne'

/-- Value of `ProbabilityTheory.smoothedRelu` at the origin: $g(0) = (2\pi)^{-1/2}$. -/
@[simp, grind =]
theorem smoothedRelu_zero : smoothedRelu 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [smoothedRelu_eq_gaussianPDFReal_add_mul_cdf, zero_mul, add_zero,
    gaussianPDFReal_zero_one_zero]

/-- Squared value of `ProbabilityTheory.smoothedRelu` at the origin: $g(0)^2 = (2\pi)^{-1}$. -/
theorem smoothedRelu_zero_sq : smoothedRelu 0 ^ 2 = (2 * Real.pi)⁻¹ := by
  rw [smoothedRelu_zero, inv_pow, Real.sq_sqrt (by positivity)]

/-- `ProbabilityTheory.smoothedRelu` has derivative equal to the standard Gaussian CDF
`cdf (gaussianReal 0 1) b` at every $b \in \mathbb{R}$. -/
theorem hasDerivAt_smoothedRelu (b : ℝ) :
    HasDerivAt smoothedRelu (cdf (gaussianReal 0 1) b) b := by
  rw [funext smoothedRelu_eq_gaussianPDFReal_add_mul_cdf]
  have hφ := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 b
  have hΦ := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero b
  have hmul := (hasDerivAt_id b).mul hΦ
  refine (hφ.add hmul).congr_deriv ?_
  simp only [id_eq, sub_zero, NNReal.coe_one, div_one, one_mul]
  ring

/-- Pointwise `deriv` formula for `ProbabilityTheory.smoothedRelu`: $g'(b) = \Phi(b)$. -/
@[simp]
theorem deriv_smoothedRelu (b : ℝ) : deriv smoothedRelu b = cdf (gaussianReal 0 1) b :=
  (hasDerivAt_smoothedRelu b).deriv

/-- `ProbabilityTheory.smoothedRelu` is differentiable on $\mathbb{R}$. -/
theorem differentiable_smoothedRelu : Differentiable ℝ smoothedRelu :=
  fun b ↦ (hasDerivAt_smoothedRelu b).differentiableAt

/-- `ProbabilityTheory.smoothedRelu` is smooth ($C^n$ for every $n \in \mathbb{N}_\infty$) on
$\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_smoothedRelu {n : ℕ∞} : ContDiff ℝ n smoothedRelu := by
  rw [funext smoothedRelu_eq_gaussianPDFReal_add_mul_cdf]
  exact (TauCeti.Probability.contDiff_gaussianPDFReal 0 1).add
    (contDiff_id.mul (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero))

/-- `ProbabilityTheory.smoothedRelu` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_smoothedRelu : Continuous smoothedRelu :=
  differentiable_smoothedRelu.continuous

/-- `ProbabilityTheory.smoothedRelu` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_smoothedRelu : StrictMono smoothedRelu :=
  strictMono_of_hasDerivAt_pos hasDerivAt_smoothedRelu fun b ↦
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b

/-- `ProbabilityTheory.smoothedRelu` is monotone on $\mathbb{R}$. -/
theorem monotone_smoothedRelu : Monotone smoothedRelu :=
  strictMono_smoothedRelu.monotone

/-- `ProbabilityTheory.smoothedRelu` is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_smoothedRelu : StrictConvexOn ℝ Set.univ smoothedRelu := by
  refine StrictMono.strictConvexOn_univ_of_deriv continuous_smoothedRelu ?_
  rw [funext deriv_smoothedRelu]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- For $b \le 0$, $g(b) \le \phi(b)$. -/
theorem smoothedRelu_le_gaussianPDFReal_of_nonpos {b : ℝ} (hb : b ≤ 0) :
    smoothedRelu b ≤ gaussianPDFReal 0 1 b := by
  rw [smoothedRelu_eq_gaussianPDFReal_add_mul_cdf]
  have hle : b * cdf (gaussianReal 0 1) b ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hb (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b).le
  linarith

/-- Asymptotic limit $\lim_{b \to -\infty} g(b) = 0$. -/
theorem tendsto_smoothedRelu_atBot : Tendsto smoothedRelu atBot (𝓝 0) := by
  have hφ_bot : Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
    have hcomp := tendsto_gaussianPDFReal_zero_one_atTop.comp tendsto_neg_atBot_atTop
    exact hcomp.congr fun b ↦ TauCeti.Probability.gaussianPDFReal_zero_neg 1 b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hφ_bot ?_ ?_
  · exact Eventually.of_forall smoothedRelu_nonneg
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with b hb
    exact smoothedRelu_le_gaussianPDFReal_of_nonpos hb

/-- Asymptotic limit $\lim_{b \to +\infty} g(b) = +\infty$. -/
theorem tendsto_smoothedRelu_atTop : Tendsto smoothedRelu atTop atTop := by
  have hhalf : Tendsto (fun b : ℝ ↦ b * (1 / 2 : ℝ)) atTop atTop :=
    tendsto_id.atTop_mul_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hhalf
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  have hcdf : (1 / 2 : ℝ) ≤ cdf (gaussianReal 0 1) b := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hb
  have hφ : 0 < gaussianPDFReal 0 1 b := gaussianPDFReal_pos 0 1 b one_ne_zero
  rw [smoothedRelu_eq_gaussianPDFReal_add_mul_cdf]
  nlinarith

/-! ### Guarded inverse on $(0, \infty)$ -/

/-- For every $y > 0$, there exists a unique $b \in \mathbb{R}$ such that
`ProbabilityTheory.smoothedRelu b = y`. -/
theorem existsUnique_smoothedRelu_eq {y : ℝ} (hy : 0 < y) :
    ∃! b : ℝ, smoothedRelu b = y := by
  have h1 : ∀ᶠ b in atBot, smoothedRelu b < y :=
    tendsto_smoothedRelu_atBot (Iio_mem_nhds hy)
  have h2 : ∀ᶠ b in atTop, y < smoothedRelu b :=
    tendsto_smoothedRelu_atTop (Ioi_mem_atTop y)
  obtain ⟨b₁, hb₁⟩ := h1.exists
  obtain ⟨b₂, hb₂⟩ := h2.exists
  have hle : b₁ ≤ b₂ := by
    by_contra hlt
    rw [not_le] at hlt
    linarith [strictMono_smoothedRelu hlt]
  have himg := intermediate_value_Icc hle continuous_smoothedRelu.continuousOn
  obtain ⟨b, _, hb⟩ := himg ⟨hb₁.le, hb₂.le⟩
  exact ⟨b, hb, fun b' hb' ↦ strictMono_smoothedRelu.injective (hb'.trans hb.symm)⟩

/-- Guarded inverse $g^{-1}$ of `ProbabilityTheory.smoothedRelu` on $(0, \infty)$, equal to $0$ for
$y \le 0$. -/
def smoothedReluInv (y : ℝ) : ℝ :=
  if hy : 0 < y then Classical.choose (existsUnique_smoothedRelu_eq hy).exists else 0

/-- Defining formula for `ProbabilityTheory.smoothedReluInv`. -/
theorem smoothedReluInv_def (y : ℝ) :
    smoothedReluInv y =
      if hy : 0 < y then Classical.choose (existsUnique_smoothedRelu_eq hy).exists else 0 := by
  rfl

/-- Guarded default value of `ProbabilityTheory.smoothedReluInv` for $y \le 0$. -/
theorem smoothedReluInv_of_nonpos {y : ℝ} (hy : y ≤ 0) : smoothedReluInv y = 0 := by
  rw [smoothedReluInv_def]
  split_ifs with h
  · exact absurd h (not_lt.mpr hy)
  · rfl

/-- Right-inverse identity $g(g^{-1}(y)) = y$ for every $y > 0$. -/
theorem smoothedRelu_smoothedReluInv {y : ℝ} (hy : 0 < y) :
    smoothedRelu (smoothedReluInv y) = y := by
  rw [smoothedReluInv_def]
  split_ifs
  exact Classical.choose_spec (existsUnique_smoothedRelu_eq hy).exists

/-- Left-inverse identity $g^{-1}(g(b)) = b$ for every $b \in \mathbb{R}$. -/
@[simp]
theorem smoothedReluInv_smoothedRelu (b : ℝ) : smoothedReluInv (smoothedRelu b) = b :=
  strictMono_smoothedRelu.injective (smoothedRelu_smoothedReluInv (smoothedRelu_pos b))

/-- Order equivalence $g^{-1}(y) < b \iff y < g(b)$ for $y > 0$. -/
theorem smoothedReluInv_lt_iff {y : ℝ} (hy : 0 < y) (b : ℝ) :
    smoothedReluInv y < b ↔ y < smoothedRelu b := by
  rw [← strictMono_smoothedRelu.lt_iff_lt, smoothedRelu_smoothedReluInv hy]

/-- Order equivalence $g^{-1}(y) \le b \iff y \le g(b)$ for $y > 0$. -/
theorem smoothedReluInv_le_iff {y : ℝ} (hy : 0 < y) (b : ℝ) :
    smoothedReluInv y ≤ b ↔ y ≤ smoothedRelu b := by
  rw [← strictMono_smoothedRelu.le_iff_le, smoothedRelu_smoothedReluInv hy]

/-- Order equivalence $b < g^{-1}(y) \iff g(b) < y$ for $y > 0$. -/
theorem lt_smoothedReluInv_iff {y : ℝ} (hy : 0 < y) (b : ℝ) :
    b < smoothedReluInv y ↔ smoothedRelu b < y := by
  rw [← strictMono_smoothedRelu.lt_iff_lt, smoothedRelu_smoothedReluInv hy]

/-- Order equivalence $b \le g^{-1}(y) \iff g(b) \le y$ for $y > 0$. -/
theorem le_smoothedReluInv_iff {y : ℝ} (hy : 0 < y) (b : ℝ) :
    b ≤ smoothedReluInv y ↔ smoothedRelu b ≤ y := by
  rw [← strictMono_smoothedRelu.le_iff_le, smoothedRelu_smoothedReluInv hy]

/-- `ProbabilityTheory.smoothedReluInv` is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_smoothedReluInv : StrictMonoOn smoothedReluInv (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [smoothedReluInv_lt_iff hy₁, smoothedRelu_smoothedReluInv hy₂]
  exact hlt

/-- Exact value of `ProbabilityTheory.smoothedReluInv` at $(2\pi)^{-1/2}$. -/
theorem smoothedReluInv_inv_sqrt_two_pi :
    smoothedReluInv (Real.sqrt (2 * Real.pi))⁻¹ = 0 := by
  rw [← smoothedRelu_zero, smoothedReluInv_smoothedRelu]

/-- For $0 < y < (2\pi)^{-1/2}$, `ProbabilityTheory.smoothedReluInv y < 0`. -/
theorem smoothedReluInv_neg_of_lt_inv_sqrt_two_pi {y : ℝ} (hy0 : 0 < y)
    (hy : y < (Real.sqrt (2 * Real.pi))⁻¹) : smoothedReluInv y < 0 := by
  rw [smoothedReluInv_lt_iff hy0, smoothedRelu_zero]
  exact hy

/-! ### Ratio $g / g'$ and integral divergence at $-\infty$ -/

/-- Derivative formula for $b \mapsto g(b) / \Phi(b)$ on $\mathbb{R}$. -/
theorem hasDerivAt_smoothedRelu_div_cdf (b : ℝ) :
    HasDerivAt (fun u ↦ smoothedRelu u / cdf (gaussianReal 0 1) u)
      ((cdf (gaussianReal 0 1) b ^ 2 - smoothedRelu b * gaussianPDFReal 0 1 b) /
        cdf (gaussianReal 0 1) b ^ 2) b := by
  have hcdf_ne : cdf (gaussianReal 0 1) b ≠ 0 :=
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b).ne'
  refine ((hasDerivAt_smoothedRelu b).fun_div
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero b) hcdf_ne).congr_deriv ?_
  ring

/-- Continuity of $b \mapsto g(b) / \Phi(b)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_smoothedRelu_div_cdf :
    Continuous (fun b ↦ smoothedRelu b / cdf (gaussianReal 0 1) b) :=
  continuous_smoothedRelu.div
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := (0 : ℕ))).continuous fun b ↦
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b).ne'

/-- Strict monotonicity of $b \mapsto g(b) / \Phi(b)$ on $\mathbb{R}$, deduced from Sampford's
strict quadratic inequality (`ProbabilityTheory.sampford_strict_inequality`). -/
theorem strictMono_smoothedRelu_div_cdf :
    StrictMono (fun b ↦ smoothedRelu b / cdf (gaussianReal 0 1) b) := by
  refine strictMono_of_hasDerivAt_pos hasDerivAt_smoothedRelu_div_cdf fun b ↦ ?_
  have hcdf_pos : 0 < cdf (gaussianReal 0 1) b :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b
  refine div_pos ?_ (sq_pos_of_pos hcdf_pos)
  have hs := sampford_strict_inequality (-b)
  have hq : gaussianQ (-b) = cdf (gaussianReal 0 1) b := by
    rw [gaussianQ_eq_cdf_neg, neg_neg]
  have hφ : gaussianPDFReal 0 1 (-b) = gaussianPDFReal 0 1 b :=
    TauCeti.Probability.gaussianPDFReal_zero_neg 1 b
  rw [hq, hφ] at hs
  rw [smoothedRelu_eq_gaussianPDFReal_add_mul_cdf]
  linarith

/-- Lower bound $g(b) / \Phi(b) \ge \frac{2 / \pi}{1 - b}$ for all $b \le 0$. -/
theorem div_pi_div_one_sub_le_smoothedRelu_div_cdf {b : ℝ} (hb : b ≤ 0) :
    (2 / Real.pi) / (1 - b) ≤ smoothedRelu b / cdf (gaussianReal 0 1) b := by
  set x : ℝ := -b
  have hx_eq : x = -b := rfl
  have hbx : b = -x := by rw [hx_eq, neg_neg]
  have hx : 0 ≤ x := neg_nonneg.mpr hb
  have hcdf_pos : 0 < cdf (gaussianReal 0 1) b :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b
  have hq_eq : gaussianQ x = cdf (gaussianReal 0 1) b := by
    rw [gaussianQ_eq_cdf_neg, ← hbx]
  have hφ_eq : gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 b :=
    TauCeti.Probability.gaussianPDFReal_zero_neg 1 b
  have hquot : smoothedRelu b / cdf (gaussianReal 0 1) b = (millsRatio x)⁻¹ - x := by
    rw [hbx, smoothedRelu_neg_eq_gaussianPDFReal_sub_mul_gaussianQ, hq_eq, ← hbx,
      sub_div, mul_div_cancel_right₀ x hcdf_pos.ne', millsRatio_def, hq_eq, hφ_eq, inv_div]
  have hmit := millsRatio_le_mitrinovic hx
  set s : ℝ := Real.sqrt (x ^ 2 + 8 / Real.pi)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < x + s := by linarith
  have hrm_pos : 0 < millsRatio x := millsRatio_pos x
  have hinv_ge : (x + s) / 2 ≤ (millsRatio x)⁻¹ := by
    have hmul : (x + s) / 2 * millsRatio x ≤ 1 := by
      calc
        (x + s) / 2 * millsRatio x ≤ (x + s) / 2 * (2 / (x + s)) :=
          mul_le_mul_of_nonneg_left hmit (by positivity)
        _ = 1 := by field_simp [hden.ne']
    rwa [← one_div, le_div_iff₀ hrm_pos]
  have hsub_ge : (s - x) / 2 ≤ smoothedRelu b / cdf (gaussianReal 0 1) b := by
    rw [hquot]
    linarith
  have hs_sq : s ^ 2 = x ^ 2 + 8 / Real.pi := Real.sq_sqrt (by positivity)
  have hrat : (s - x) / 2 = (4 / Real.pi) / (x + s) := by
    rw [div_eq_div_iff two_ne_zero hden.ne']
    linear_combination hs_sq
  have hs_le : s ≤ x + 2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ x + 2)]
    refine Real.sqrt_le_sqrt ?_
    have hc : 8 / Real.pi < 4 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    nlinarith
  have hden_le : x + s ≤ 2 * (1 - b) := by linarith [hx_eq]
  have hpi : 0 < 4 / Real.pi := by positivity
  calc
    (2 / Real.pi) / (1 - b) = (4 / Real.pi) / (2 * (1 - b)) := by
      have hne : 1 - b ≠ 0 := by linarith
      field_simp [Real.pi_pos.ne', hne]
      ring
    _ ≤ (4 / Real.pi) / (x + s) := div_le_div_of_nonneg_left hpi.le hden hden_le
    _ = (s - x) / 2 := hrat.symm
    _ ≤ smoothedRelu b / cdf (gaussianReal 0 1) b := hsub_ge

/-- Divergence of the antiderivative $\kappa(b) = \int_0^b \frac{g(u)}{\Phi(u)}\,du$ to $-\infty$
as $b \to -\infty$. -/
theorem tendsto_intervalIntegral_smoothedRelu_div_cdf_atBot :
    Tendsto (fun b : ℝ ↦ ∫ u in (0 : ℝ)..b, smoothedRelu u / cdf (gaussianReal 0 1) u)
      atBot atBot := by
  have hlog : Tendsto (fun b : ℝ ↦ -(2 / Real.pi) * Real.log (1 - b)) atBot atBot := by
    have h1b : Tendsto (fun b : ℝ ↦ 1 - b) atBot atTop := by
      simpa [sub_eq_add_neg] using
        (tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_neg_atBot_atTop
    have hlog_top : Tendsto (fun b : ℝ ↦ Real.log (1 - b)) atBot atTop :=
      Real.tendsto_log_atTop.comp h1b
    have hneg_pos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    simpa [Function.comp_def, neg_mul] using
      tendsto_neg_atTop_atBot.comp (hlog_top.const_mul_atTop hneg_pos)
  refine tendsto_atBot_mono' atBot ?_ hlog
  filter_upwards [eventually_le_atBot (0 : ℝ)] with b hb
  have hcont_f : Continuous (fun u ↦ smoothedRelu u / cdf (gaussianReal 0 1) u) :=
    continuous_smoothedRelu_div_cdf
  have hcont_g : ContinuousOn (fun u ↦ (2 / Real.pi) / (1 - u)) (Set.uIcc b 0) := by
    refine ContinuousOn.div continuousOn_const (continuous_const.sub continuous_id).continuousOn ?_
    intro u hu
    rw [Set.uIcc_of_le hb, Set.mem_Icc] at hu
    linarith [hu.2]
  have hmono : (∫ u in b..0, (2 / Real.pi) / (1 - u)) ≤
      ∫ u in b..0, smoothedRelu u / cdf (gaussianReal 0 1) u :=
    intervalIntegral.integral_mono_on hb hcont_g.intervalIntegrable
      (hcont_f.intervalIntegrable b 0) fun u hu ↦
        div_pi_div_one_sub_le_smoothedRelu_div_cdf hu.2
  have hderiv : ∀ u ∈ Set.uIcc b 0,
      HasDerivAt (fun v ↦ -(2 / Real.pi) * Real.log (1 - v)) ((2 / Real.pi) / (1 - u)) u := by
    intro u hu
    rw [Set.uIcc_of_le hb, Set.mem_Icc] at hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have hl := ((hasDerivAt_id u).const_sub 1).log h1u
    refine (hl.const_mul (-(2 / Real.pi))).congr_deriv ?_
    simp only [id_eq]
    ring
  have heval : (∫ u in b..0, (2 / Real.pi) / (1 - u)) =
      -( -(2 / Real.pi) * Real.log (1 - b)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g.intervalIntegrable]
    simp [Real.log_one]
  rw [intervalIntegral.integral_symm b 0]
  linarith


end ProbabilityTheory

end
