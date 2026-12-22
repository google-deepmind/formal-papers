module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Location-Scale Gaussian Functions and the Ko–Gautam Gaussian-Smoothed Minimum

This module develops the location-scale Gaussian cumulative distribution and density functions
`ProbabilityTheory.gaussianLocScaleCDF` and `ProbabilityTheory.gaussianLocScalePDF`, together with
the Ko–Gautam Gaussian-smoothed minimum `ProbabilityTheory.gaussianSmoothedMin` representing
$\mathbb{E}[\min(X, n)]$ for $X \sim \mathcal{N}(x, u)$, including bridges to
`ProbabilityTheory.gaussianReal`, partial derivatives, the Gaussian heat equation
$\partial_u G = \frac{1}{2}\,\partial_x^2 G$, upper Gaussian Mills ratio and Lipschitz bounds,
small-variance uniform convergence, joint continuity on $\mathbb{R}^3$, and infinite-server limits.

## Main declarations

- `ProbabilityTheory.gaussianLocScaleCDF`, `ProbabilityTheory.gaussianLocScalePDF`: location-scale
  Gaussian cumulative distribution and probability density functions, with bridges
  `ProbabilityTheory.gaussianLocScaleCDF_eq_cdf_gaussianReal`,
  `ProbabilityTheory.gaussianLocScaleCDF_eq_measureReal_Iic`, and
  `ProbabilityTheory.gaussianLocScalePDF_eq_gaussianPDFReal`.
- `ProbabilityTheory.mul_one_sub_cdf_gaussianReal_zero_one_le`,
  `ProbabilityTheory.lipschitzOnWith_gaussianLocScaleCDF_mul_var`: upper Gaussian Mills ratio and
  uniform variance-damping Lipschitz regularity on $[0, \infty)$.
- `ProbabilityTheory.gaussianSmoothedMin`, `ProbabilityTheory.integral_min_gaussianReal`,
  `ProbabilityTheory.HasLaw.integral_min_eq_gaussianSmoothedMin`: Gaussian-smoothed minimum and
  normal truncated-minimum expectation identities.
- `ProbabilityTheory.hasDerivAt_gaussianSmoothedMin_mean`,
  `ProbabilityTheory.hasDerivAt_gaussianSmoothedMin_var`,
  `ProbabilityTheory.deriv_gaussianSmoothedMin_var_eq_half_deriv_deriv_mean`,
  `ProbabilityTheory.lipschitzWith_one_gaussianSmoothedMin_mean`,
  `ProbabilityTheory.min_sub_gaussianSmoothedMin_le`,
  `ProbabilityTheory.tendstoUniformly_gaussianSmoothedMin_nhdsWithin_zero`,
  `ProbabilityTheory.continuous_gaussianSmoothedMin`,
  `ProbabilityTheory.tendstoUniformlyOn_gaussianSmoothedMin_threshold_atTop`.

## References

* Mutaz Melhem, Christiana Chamon, Shahriar Ferdous, Laszlo B. Kish, *AC Loop Current Attacks
  Against The KLJN Secure Key Exchange Scheme*, arXiv:2005.11002 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section GaussianLocationScale
private lemma integrable_mul_gaussianPDFReal_zero_one :
    Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) :=
  ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).mp
    ((memLp_id_gaussianReal 1).integrable le_rfl)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma integral_Ioi_mul_gaussianPDFReal_zero_one (b : ℝ) :
    (∫ z in Ioi b, z * gaussianPDFReal 0 1 z) = gaussianPDFReal 0 1 b := by
  have hd : ∀ z ∈ Ici b, HasDerivAt (fun t ↦ -gaussianPDFReal 0 1 t)
      (z * gaussianPDFReal 0 1 z) z := fun z _ ↦ by
    convert (hasDerivAt_gaussianPDFReal 0 1 z).neg using 1; simp
  have hpdf : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) :=
    (tendsto_gaussianPDFReal_cocompact 0 1).mono_left atTop_le_cocompact
  have hlim : Tendsto (fun t ↦ -gaussianPDFReal 0 1 t) atTop (𝓝 0) := by
    simpa using hpdf.neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd
    integrable_mul_gaussianPDFReal_zero_one.integrableOn hlim

private lemma integral_Iic_mul_gaussianPDFReal_zero_one (b : ℝ) :
    (∫ z in Iic b, z * gaussianPDFReal 0 1 z) = -gaussianPDFReal 0 1 b := by
  have hall : (∫ z : ℝ, z * gaussianPDFReal 0 1 z) = 0 := by
    have hmean : (∫ z : ℝ, z ∂gaussianReal 0 1) = 0 := integral_id_gaussianReal
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hmean
    exact (integral_congr_ae (ae_of_all _ fun z ↦ mul_comm z _)).trans hmean
  have hsum :=
    integral_add_compl measurableSet_Iic integrable_mul_gaussianPDFReal_zero_one (s := Iic b)
  rw [compl_Iic, integral_Ioi_mul_gaussianPDFReal_zero_one, hall] at hsum; linarith

private lemma hasDerivAt_const_div {c : ℝ} (hc : c ≠ 0) (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ y / s) (-(y / c ^ 2)) c := by
  convert (hasDerivAt_inv hc).const_mul y using 1
  · ext s; exact div_eq_mul_inv y s
  · field_simp [hc]

/-- Location-scale Gaussian cumulative distribution function $\Phi(a, b, c)$ at $a \in \mathbb{R}$
for mean $b \in \mathbb{R}$ and standard deviation $c \in \mathbb{R}$: equals
`cdf (gaussianReal 0 1) ((a - b) / c)` when $c > 0$, and $\mathbf{1}_{b \le a}$ when $c \le 0$. -/
noncomputable def gaussianLocScaleCDF (a b c : ℝ) : ℝ :=
  if 0 < c then cdf (gaussianReal 0 1) ((a - b) / c) else if b ≤ a then 1 else 0

/-- Definitional equation for `ProbabilityTheory.gaussianLocScaleCDF`. -/
lemma gaussianLocScaleCDF_def (a b c : ℝ) :
    gaussianLocScaleCDF a b c =
      if 0 < c then cdf (gaussianReal 0 1) ((a - b) / c) else if b ≤ a then 1 else 0 := rfl

/-- Evaluation of `ProbabilityTheory.gaussianLocScaleCDF` at zero standard deviation. -/
@[simp, grind =] lemma gaussianLocScaleCDF_zero_stdDev (a b : ℝ) :
    gaussianLocScaleCDF a b 0 = if b ≤ a then 1 else 0 := by simp [gaussianLocScaleCDF_def]

/-- Evaluation of `ProbabilityTheory.gaussianLocScaleCDF` for positive standard deviation $c > 0$.
-/
@[grind =] lemma gaussianLocScaleCDF_of_pos {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    gaussianLocScaleCDF a b c = cdf (gaussianReal 0 1) ((a - b) / c) := ite_eq_left hc

/-- Evaluation of `ProbabilityTheory.gaussianLocScaleCDF` for nonpositive standard deviation
$c \le 0$. -/
@[grind =] lemma gaussianLocScaleCDF_of_nonpos {c : ℝ} (hc : c ≤ 0) (a b : ℝ) :
    gaussianLocScaleCDF a b c = if b ≤ a then 1 else 0 := ite_eq_right (not_lt.mpr hc)

/-- Midpoint identity $\Phi(a, a, c) = 1 / 2$ for positive standard deviation $c > 0$. -/
lemma gaussianLocScaleCDF_self_of_pos {c : ℝ} (hc : 0 < c) (a : ℝ) :
    gaussianLocScaleCDF a a c = 1 / 2 := by
  rw [gaussianLocScaleCDF_of_pos hc, sub_self, zero_div, cdf_gaussianReal_self 0 one_ne_zero]

/-- Location-scale Gaussian probability density function $\phi(a, b, c)$ at $a \in \mathbb{R}$ for
mean $b \in \mathbb{R}$ and standard deviation $c \in \mathbb{R}$: equals
$(1 / c)\,\phi_{\mathrm{std}}((a - b) / c)$ when $c > 0$, and $0$ when $c \le 0$. -/
noncomputable def gaussianLocScalePDF (a b c : ℝ) : ℝ :=
  if 0 < c then (1 / c) * gaussianPDFReal 0 1 ((a - b) / c) else 0

/-- Definitional equation for `ProbabilityTheory.gaussianLocScalePDF`. -/
lemma gaussianLocScalePDF_def (a b c : ℝ) :
    gaussianLocScalePDF a b c =
      if 0 < c then (1 / c) * gaussianPDFReal 0 1 ((a - b) / c) else 0 := rfl

/-- Evaluation of `ProbabilityTheory.gaussianLocScalePDF` at zero standard deviation. -/
@[simp, grind =] lemma gaussianLocScalePDF_zero_stdDev (a b : ℝ) :
    gaussianLocScalePDF a b 0 = 0 := by simp [gaussianLocScalePDF_def]

/-- Evaluation of `ProbabilityTheory.gaussianLocScalePDF` for positive standard deviation $c > 0$.
-/
@[grind =] lemma gaussianLocScalePDF_of_pos {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    gaussianLocScalePDF a b c = (1 / c) * gaussianPDFReal 0 1 ((a - b) / c) := ite_eq_left hc

/-- Vanishing of `ProbabilityTheory.gaussianLocScalePDF` for nonpositive standard deviation
$c \le 0$. -/
@[grind =] lemma gaussianLocScalePDF_of_nonpos {c : ℝ} (hc : c ≤ 0) (a b : ℝ) :
    gaussianLocScalePDF a b c = 0 := ite_eq_right (not_lt.mpr hc)

/-- Explicit exponential formula for `ProbabilityTheory.gaussianLocScalePDF` when $c > 0$. -/
lemma gaussianLocScalePDF_eq_exp_of_pos {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    gaussianLocScalePDF a b c =
      (c * √(2 * Real.pi))⁻¹ * Real.exp (-(a - b) ^ 2 / (2 * c ^ 2)) := by
  rw [gaussianLocScalePDF_of_pos hc, gaussianPDFReal_zero_one,
    show -(((a - b) / c) ^ 2 / 2) = -(a - b) ^ 2 / (2 * c ^ 2) by field_simp [hc.ne']]
  field_simp [hc.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']

/-- For $c \ge 0$, `gaussianLocScalePDF a b c` agrees with `gaussianPDFReal` of mean $b$ and
variance $c^2$. -/
theorem gaussianLocScalePDF_eq_gaussianPDFReal {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    gaussianLocScalePDF a b c = gaussianPDFReal b (Real.toNNReal (c ^ 2)) a := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rw [gaussianLocScalePDF_eq_exp_of_pos hc_pos, gaussianPDFReal_def,
      Real.coe_toNNReal (c ^ 2) (sq_nonneg c),
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hc_pos.le, mul_comm √(2 * π)]

/-- Variance-parameterized density bridge for `ProbabilityTheory.gaussianLocScalePDF`. -/
@[simp, grind =] lemma gaussianLocScalePDF_sqrt_eq_gaussianPDFReal (a b u : ℝ) :
    gaussianLocScalePDF a b √u = gaussianPDFReal b u.toNNReal a := by
  by_cases hu : 0 ≤ u
  · rw [gaussianLocScalePDF_eq_gaussianPDFReal (Real.sqrt_nonneg u), Real.sq_sqrt hu]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hu), Real.toNNReal_of_nonpos (le_of_not_ge hu)]
    simp

/-- For $c \ge 0$, `gaussianLocScaleCDF a b c` agrees with `cdf` of `gaussianReal` at mean $b$ and
variance $c^2$. -/
theorem gaussianLocScaleCDF_eq_cdf_gaussianReal {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    gaussianLocScaleCDF a b c = cdf (gaussianReal b (Real.toNNReal (c ^ 2))) a := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [sq_eq_zero_iff.mpr rfl, Real.toNNReal_zero, gaussianLocScaleCDF_zero_stdDev,
      cdf_gaussianReal_zero]
  · have hv : Real.toNNReal (c ^ 2) ≠ 0 := by
      rw [← NNReal.coe_ne_zero, Real.coe_toNNReal (c ^ 2) (sq_nonneg c)]
      exact (sq_pos_of_pos hc_pos).ne'
    rw [gaussianLocScaleCDF_of_pos hc_pos, cdf_gaussianReal_eq_cdf_zero_one b hv a,
      Real.coe_toNNReal (c ^ 2) (sq_nonneg c), Real.sqrt_sq hc_pos.le]

/-- Variance-parameterized cumulative distribution bridge for `gaussianLocScaleCDF`. -/
theorem gaussianLocScaleCDF_sqrt_eq_cdf_gaussianReal (a b u : ℝ) :
    gaussianLocScaleCDF a b √u = cdf (gaussianReal b u.toNNReal) a := by
  by_cases hu : 0 ≤ u
  · rw [gaussianLocScaleCDF_eq_cdf_gaussianReal (Real.sqrt_nonneg u), Real.sq_sqrt hu]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hu), Real.toNNReal_of_nonpos (le_of_not_ge hu),
      gaussianLocScaleCDF_zero_stdDev, cdf_gaussianReal_zero]

/-- Real measure bridge for `gaussianLocScaleCDF` on $(-\infty, a]$ for $c \ge 0$. -/
theorem gaussianLocScaleCDF_eq_measureReal_Iic {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    gaussianLocScaleCDF a b c = (gaussianReal b (Real.toNNReal (c ^ 2))).real (Set.Iic a) := by
  rw [gaussianLocScaleCDF_eq_cdf_gaussianReal hc, cdf_eq_real]

/-- Extended-nonnegative measure bridge for `ProbabilityTheory.gaussianLocScaleCDF` ($c \ge 0$). -/
theorem gaussianReal_Iic_eq_ofReal_gaussianLocScaleCDF {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    gaussianReal b (Real.toNNReal (c ^ 2)) (Set.Iic a) =
      ENNReal.ofReal (gaussianLocScaleCDF a b c) := by
  rw [gaussianLocScaleCDF_eq_cdf_gaussianReal hc, ofReal_cdf]

/-- Nonnegativity $0 \le \Phi(a, b, c)$ for all $a, b, c \in \mathbb{R}$. -/
lemma gaussianLocScaleCDF_nonneg (a b c : ℝ) : 0 ≤ gaussianLocScaleCDF a b c := by
  rw [gaussianLocScaleCDF_def]
  split_ifs <;> [exact cdf_nonneg (gaussianReal 0 1) _; norm_num; norm_num]

/-- Upper bound $\Phi(a, b, c) \le 1$ for all $a, b, c \in \mathbb{R}$. -/
lemma gaussianLocScaleCDF_le_one (a b c : ℝ) : gaussianLocScaleCDF a b c ≤ 1 := by
  rw [gaussianLocScaleCDF_def]
  split_ifs <;> [exact cdf_le_one (gaussianReal 0 1) _; norm_num; norm_num]

/-- Strict positivity $0 < \Phi(a, b, c)$ for $c > 0$. -/
theorem gaussianLocScaleCDF_pos {c : ℝ} (hc : 0 < c) (a b : ℝ) : 0 < gaussianLocScaleCDF a b c := by
  rw [gaussianLocScaleCDF_of_pos hc]; exact cdf_gaussianReal_pos 0 one_ne_zero _

/-- Strict upper bound $\Phi(a, b, c) < 1$ for $c > 0$. -/
theorem gaussianLocScaleCDF_lt_one {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    gaussianLocScaleCDF a b c < 1 := by
  rw [gaussianLocScaleCDF_of_pos hc]; exact cdf_gaussianReal_lt_one 0 one_ne_zero _

/-- Nonnegativity $0 \le \phi(a, b, c)$ for all $a, b, c \in \mathbb{R}$. -/
lemma gaussianLocScalePDF_nonneg (a b c : ℝ) : 0 ≤ gaussianLocScalePDF a b c := by
  rw [gaussianLocScalePDF_def]
  split_ifs with hc <;> [exact mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 _); rfl]

/-- Strict positivity $0 < \phi(a, b, c)$ for $c > 0$. -/
theorem gaussianLocScalePDF_pos {c : ℝ} (hc : 0 < c) (a b : ℝ) : 0 < gaussianLocScalePDF a b c := by
  rw [gaussianLocScalePDF_of_pos hc]
  exact mul_pos (by positivity) (gaussianPDFReal_pos 0 1 _ one_ne_zero)

/-- Peak density bound $\phi(a, b, c) \le (c \sqrt{2\pi})^{-1}$ for $c > 0$. -/
lemma gaussianLocScalePDF_le_inv_sqrt {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    gaussianLocScalePDF a b c ≤ (c * √(2 * Real.pi))⁻¹ := by
  rw [gaussianLocScalePDF_eq_exp_of_pos hc]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

/-- Exchange symmetry $\phi(a, b, c) = \phi(b, a, c)$ for all $a, b, c \in \mathbb{R}$. -/
lemma gaussianLocScalePDF_symm (a b c : ℝ) :
    gaussianLocScalePDF a b c = gaussianLocScalePDF b a c := by
  by_cases hc : 0 < c
  · rw [gaussianLocScalePDF_eq_exp_of_pos hc, gaussianLocScalePDF_eq_exp_of_pos hc,
      show -(a - b) ^ 2 = -(b - a) ^ 2 by ring]
  · rw [gaussianLocScalePDF_of_nonpos (not_lt.mp hc), gaussianLocScalePDF_of_nonpos (not_lt.mp hc)]

/-- Reflection symmetry $\Phi(a, b, c) + \Phi(b, a, c) = 1$ for $c > 0$. -/
lemma gaussianLocScaleCDF_add_symm_of_pos {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    gaussianLocScaleCDF a b c + gaussianLocScaleCDF b a c = 1 := by
  rw [gaussianLocScaleCDF_of_pos hc, gaussianLocScaleCDF_of_pos hc,
    show (b - a) / c = -((a - b) / c) by ring, cdf_gaussianReal_zero_one_neg]; ring

/-- Strict monotonicity of $a \mapsto \Phi(a, b, c)$ on $\mathbb{R}$ when $c > 0$. -/
lemma strictMono_gaussianLocScaleCDF_left {c : ℝ} (hc : 0 < c) (b : ℝ) :
    StrictMono (fun a ↦ gaussianLocScaleCDF a b c) := fun a₁ a₂ ha ↦ by
  simp only [gaussianLocScaleCDF_of_pos hc]
  exact strictMono_cdf_gaussianReal 0 one_ne_zero
    (div_lt_div_of_pos_right (sub_lt_sub_right ha b) hc)

/-- Monotonicity of $a \mapsto \Phi(a, b, c)$ on $\mathbb{R}$ for every $b, c \in \mathbb{R}$. -/
lemma monotone_gaussianLocScaleCDF_left (b c : ℝ) :
    Monotone (fun a ↦ gaussianLocScaleCDF a b c) := by
  by_cases hc : 0 < c
  · exact (strictMono_gaussianLocScaleCDF_left hc b).monotone
  · intro a₁ a₂ ha; simp only [gaussianLocScaleCDF_of_nonpos (not_lt.mp hc)]
    split_ifs with h₁ h₂ <;> [rfl; exact absurd (h₁.trans ha) h₂; norm_num; rfl]

/-- Strict antitonicity of $b \mapsto \Phi(a, b, c)$ on $\mathbb{R}$ when $c > 0$. -/
lemma strictAnti_gaussianLocScaleCDF_mean {c : ℝ} (hc : 0 < c) (a : ℝ) :
    StrictAnti (fun b ↦ gaussianLocScaleCDF a b c) := fun b₁ b₂ hb ↦ by
  simp only [gaussianLocScaleCDF_of_pos hc]
  exact strictMono_cdf_gaussianReal 0 one_ne_zero
    (div_lt_div_of_pos_right (sub_lt_sub_left hb a) hc)

/-- Antitonicity of $b \mapsto \Phi(a, b, c)$ on $\mathbb{R}$ for every $a, c \in \mathbb{R}$. -/
lemma antitone_gaussianLocScaleCDF_mean (a c : ℝ) :
    Antitone (fun b ↦ gaussianLocScaleCDF a b c) := by
  by_cases hc : 0 < c
  · exact (strictAnti_gaussianLocScaleCDF_mean hc a).antitone
  · intro b₁ b₂ hb; simp only [gaussianLocScaleCDF_of_nonpos (not_lt.mp hc)]
    split_ifs with h₁ h₂ <;> [rfl; exact absurd (hb.trans h₁) h₂; norm_num; rfl]

/-- As $a \to +\infty$, $\Phi(a, b, c) \to 1$ for every $b, c \in \mathbb{R}$. -/
theorem tendsto_gaussianLocScaleCDF_atTop (b c : ℝ) :
    Tendsto (fun a ↦ gaussianLocScaleCDF a b c) atTop (𝓝 1) := by
  by_cases hc : 0 < c
  · exact ((tendsto_cdf_atTop (gaussianReal 0 1)).comp
      ((tendsto_id.atTop_add tendsto_const_nhds).atTop_mul_const (inv_pos.mpr hc))).congr
      fun a ↦ (gaussianLocScaleCDF_of_pos hc a b).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop b] with a ha
    rw [gaussianLocScaleCDF_of_nonpos (not_lt.mp hc), ite_eq_left ha]

/-- As $a \to -\infty$, $\Phi(a, b, c) \to 0$ for every $b, c \in \mathbb{R}$. -/
theorem tendsto_gaussianLocScaleCDF_atBot (b c : ℝ) :
    Tendsto (fun a ↦ gaussianLocScaleCDF a b c) atBot (𝓝 0) := by
  by_cases hc : 0 < c
  · exact ((tendsto_cdf_atBot (gaussianReal 0 1)).comp
      ((tendsto_id.atBot_add tendsto_const_nhds).atBot_mul_const (inv_pos.mpr hc))).congr
      fun a ↦ (gaussianLocScaleCDF_of_pos hc a b).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot b] with a ha
    rw [gaussianLocScaleCDF_of_nonpos (not_lt.mp hc), ite_eq_right (not_le.mpr ha)]

/-- As $a \to +\infty$, $\phi(a, b, c) \to 0$ for every $b, c \in \mathbb{R}$. -/
theorem tendsto_gaussianLocScalePDF_atTop (b c : ℝ) :
    Tendsto (fun a ↦ gaussianLocScalePDF a b c) atTop (𝓝 0) := by
  by_cases hc : 0 < c
  · have hpdf : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) :=
      (tendsto_gaussianPDFReal_cocompact 0 1).mono_left atTop_le_cocompact
    simpa using ((hpdf.comp
      ((tendsto_id.atTop_add tendsto_const_nhds).atTop_mul_const (inv_pos.mpr hc))).const_mul
      (1 / c)).congr fun a ↦ (gaussianLocScalePDF_of_pos hc a b).symm
  · exact tendsto_const_nhds.congr fun a ↦ (gaussianLocScalePDF_of_nonpos (not_lt.mp hc) a b).symm

/-- As $a \to -\infty$, $\phi(a, b, c) \to 0$ for every $b, c \in \mathbb{R}$. -/
theorem tendsto_gaussianLocScalePDF_atBot (b c : ℝ) :
    Tendsto (fun a ↦ gaussianLocScalePDF a b c) atBot (𝓝 0) := by
  refine ((tendsto_gaussianLocScalePDF_atTop (-b) c).comp tendsto_neg_atBot_atTop).congr fun a ↦ ?_
  by_cases hc : 0 < c
  · simp only [Function.comp_apply, gaussianLocScalePDF_eq_exp_of_pos hc]; congr 3; ring
  · simp [Function.comp_apply, gaussianLocScalePDF_of_nonpos (not_lt.mp hc)]

/-- Partial derivative $\partial_a \Phi(a, b, c) = \phi(a, b, c)$ for $c > 0$. -/
theorem hasDerivAt_gaussianLocScaleCDF_left {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    HasDerivAt (fun y ↦ gaussianLocScaleCDF y b c) (gaussianLocScalePDF a b c) a := by
  have hcomp := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero ((a - b) / c)).comp a
    (((hasDerivAt_id' a).sub_const b).div_const c)
  rw [Function.comp_def] at hcomp; rw [gaussianLocScalePDF_of_pos hc, mul_comm (1 / c)]
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ gaussianLocScaleCDF_of_pos hc y b)

/-- Partial derivative $\partial_b \Phi(a, x, c) = -\phi(a, x, c)$ at $x$ for $c > 0$. -/
theorem hasDerivAt_gaussianLocScaleCDF_mean {c : ℝ} (hc : 0 < c) (a x : ℝ) :
    HasDerivAt (fun y ↦ gaussianLocScaleCDF a y c) (-gaussianLocScalePDF a x c) x := by
  rw [gaussianLocScalePDF_symm]
  exact ((hasDerivAt_gaussianLocScaleCDF_left hc x a).const_sub 1).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by linarith [gaussianLocScaleCDF_add_symm_of_pos hc a y])

/-- Partial derivative $\partial_c \Phi(a, b, c) = -((a - b) / c)\,\phi(a, b, c)$ for $c > 0$. -/
theorem hasDerivAt_gaussianLocScaleCDF_stdDev {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    HasDerivAt (fun s ↦ gaussianLocScaleCDF a b s) (-((a - b) / c) * gaussianLocScalePDF a b c)
      c := by
  have hcomp := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero ((a - b) / c)).comp c
    (hasDerivAt_const_div hc.ne' (a - b))
  rw [Function.comp_def] at hcomp
  refine (hcomp.congr_deriv (by rw [gaussianLocScalePDF_of_pos hc]; field_simp [hc.ne']))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hc] with s hs using gaussianLocScaleCDF_of_pos hs a b

/-- Partial derivative $\partial_a \phi(a, b, c) = -((a - b) / c^2)\,\phi(a, b, c)$ for $c > 0$. -/
theorem hasDerivAt_gaussianLocScalePDF_left {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    HasDerivAt (fun y ↦ gaussianLocScalePDF y b c)
      (-((a - b) / c ^ 2) * gaussianLocScalePDF a b c) a := by
  have hcomp := ((hasDerivAt_gaussianPDFReal 0 1 ((a - b) / c)).comp a
    (((hasDerivAt_id' a).sub_const b).div_const c)).const_mul (1 / c)
  refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ gaussianLocScalePDF_of_pos hc y b)
  rw [gaussianLocScalePDF_of_pos hc]; simp [NNReal.coe_one]; field_simp [hc.ne']

/-- Partial derivative $\partial_x \phi(a, x, c) = ((a - x) / c^2)\,\phi(a, x, c)$ for $c > 0$. -/
theorem hasDerivAt_gaussianLocScalePDF_mean {c : ℝ} (hc : 0 < c) (a x : ℝ) :
    HasDerivAt (fun y ↦ gaussianLocScalePDF a y c)
      (((a - x) / c ^ 2) * gaussianLocScalePDF a x c) x := by
  rw [funext fun y ↦ gaussianLocScalePDF_symm a y c, gaussianLocScalePDF_symm a x c]
  exact (hasDerivAt_gaussianLocScalePDF_left hc x a).congr_deriv (by ring)

/-- Partial derivative $\partial_c \phi(a, b, c) = ((a - b)^2 / c^3 - 1 / c)\,\phi(a, b, c)$
($c > 0$). -/
theorem hasDerivAt_gaussianLocScalePDF_stdDev {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    HasDerivAt (fun s ↦ gaussianLocScalePDF a b s)
      (((a - b) ^ 2 / c ^ 3 - 1 / c) * gaussianLocScalePDF a b c) c := by
  have hφ := (hasDerivAt_gaussianPDFReal 0 1 ((a - b) / c)).comp c
    (hasDerivAt_const_div hc.ne' (a - b))
  rw [Function.comp_def] at hφ
  refine (((hasDerivAt_const_div hc.ne' 1).mul hφ).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [gaussianLocScalePDF_of_pos hc]; simp [NNReal.coe_one]; field_simp [hc.ne']; ring
  · filter_upwards [Ioi_mem_nhds hc] with s hs using gaussianLocScalePDF_of_pos hs a b

/-- Derivative $\partial_u \Phi(a, b, \sqrt{u}) = -((a - b) / (2 u))\,\phi(a, b, \sqrt{u})$
($u > 0$). -/
lemma hasDerivAt_gaussianLocScaleCDF_sqrt_var {u : ℝ} (hu : 0 < u) (a b : ℝ) :
    HasDerivAt (fun v ↦ gaussianLocScaleCDF a b √v)
      (-((a - b) / (2 * u)) * gaussianLocScalePDF a b √u) u := by
  have hc : 0 < √u := Real.sqrt_pos.mpr hu
  have hcomp := (hasDerivAt_gaussianLocScaleCDF_stdDev hc a b).comp u (Real.hasDerivAt_sqrt hu.ne')
  rw [Function.comp_def] at hcomp
  exact hcomp.congr_deriv (by field_simp [hc.ne', hu.ne']; rw [Real.sq_sqrt hu.le]; ring)

/-- Derivative $\partial_u [\Phi(a, b, \sqrt{u})\,u] = \Phi(a, b, \sqrt{u}) -
((a - b) / 2)\,\phi(a, b, \sqrt{u})$ ($u > 0$). -/
lemma hasDerivAt_gaussianLocScaleCDF_mul_var {u : ℝ} (hu : 0 < u) (a b : ℝ) :
    HasDerivAt (fun v ↦ gaussianLocScaleCDF a b √v * v)
      (gaussianLocScaleCDF a b √u - ((a - b) / 2) * gaussianLocScalePDF a b √u) u :=
  ((hasDerivAt_gaussianLocScaleCDF_sqrt_var hu a b).mul (hasDerivAt_id' u)).congr_deriv <| by
    field_simp [hu.ne']; ring

/-- Sharp global bound $|z\,\phi_{\mathrm{std}}(z)| \le 1 / \sqrt{2\pi e}$. -/
theorem abs_mul_gaussianPDFReal_zero_one_le (z : ℝ) :
    |z * gaussianPDFReal 0 1 z| ≤ 1 / √(2 * Real.pi * Real.exp 1) := by
  rw [abs_mul, abs_of_pos (gaussianPDFReal_pos 0 1 z one_ne_zero), gaussianPDFReal_zero_one]
  have hexp_bound : |z| * Real.exp (-(z ^ 2 / 2)) ≤ Real.exp (-1 / 2) := by
    have hexp_z : |z| ≤ Real.exp ((z ^ 2 - 1) / 2) :=
      (by nlinarith [sq_nonneg (|z| - 1), sq_abs z] : |z| ≤ (z ^ 2 - 1) / 2 + 1).trans
        (Real.add_one_le_exp ((z ^ 2 - 1) / 2))
    exact (mul_le_mul_of_nonneg_right hexp_z (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  have hsqrt_e : √(Real.exp 1) = Real.exp (1 / 2) := by
    rw [show Real.exp 1 = Real.exp (1 / 2) ^ 2 by rw [← exp_natCast_mul]; congr 1; ring,
      Real.sqrt_sq (Real.exp_pos _).le]
  calc |z| * ((√(2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)))
      ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-1 / 2) := by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    _ = 1 / √(2 * Real.pi * Real.exp 1) := by
        rw [Real.sqrt_mul (by positivity) (Real.exp 1), one_div, mul_inv, hsqrt_e,
          show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]

/-- Uniform first-moment kernel bound $|(a - b)\,\phi(a, b, c)| \le 1 / \sqrt{2\pi e}$. -/
lemma abs_sub_mul_gaussianLocScalePDF_le (a b c : ℝ) :
    |(a - b) * gaussianLocScalePDF a b c| ≤ 1 / √(2 * Real.pi * Real.exp 1) := by
  by_cases hc : 0 < c
  · rw [show (a - b) * gaussianLocScalePDF a b c =
        ((a - b) / c) * gaussianPDFReal 0 1 ((a - b) / c) by
      rw [gaussianLocScalePDF_of_pos hc]; field_simp [hc.ne']]
    exact abs_mul_gaussianPDFReal_zero_one_le ((a - b) / c)
  · rw [gaussianLocScalePDF_of_nonpos (not_lt.mp hc), mul_zero, abs_zero]; positivity

/-- Upper Gaussian Mills ratio inequality: $w\,(1 - \Phi_{\mathrm{std}}(w)) \le
\phi_{\mathrm{std}}(w)$ for $w \ge 0$. -/
theorem mul_one_sub_cdf_gaussianReal_zero_one_le {w : ℝ} (hw : 0 ≤ w) :
    w * (1 - cdf (gaussianReal 0 1) w) ≤ gaussianPDFReal 0 1 w := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · simp
  · have htail : 1 - cdf (gaussianReal 0 1) w = ∫ t in Ioi w, gaussianPDFReal 0 1 t := by
      simpa [cdf_gaussianReal_zero_one_neg] using
        (integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero w).symm
    rw [htail, ← integral_const_mul, ← integral_Ioi_mul_gaussianPDFReal_zero_one]
    exact setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).const_mul w).integrableOn
      integrable_mul_gaussianPDFReal_zero_one.integrableOn measurableSet_Ioi
      fun t ht ↦ mul_le_mul_of_nonneg_right (le_of_lt ht) (gaussianPDFReal_nonneg 0 1 t)

private lemma mul_inv_sqrt_mul_two_pi {u : ℝ} (hu : 0 < u) :
    u * (√u * √(2 * Real.pi))⁻¹ = √(u / (2 * Real.pi)) := by
  have hc : 0 < √u := Real.sqrt_pos.mpr hu
  calc u * (√u * √(2 * Real.pi))⁻¹
      = (√u * √u) * (√u * √(2 * Real.pi))⁻¹ := by rw [Real.mul_self_sqrt hu.le]
    _ = √(u / (2 * Real.pi)) := by
        rw [Real.sqrt_div hu.le]
        field_simp [hc.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']

/-- Joint continuity of $(x, u) \mapsto \Phi(a, x, \sqrt{u})\,u$ on
$\mathbb{R} \times [0, \infty)$. -/
lemma continuousOn_gaussianLocScaleCDF_mul (a : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussianLocScaleCDF a p.1 √p.2 * p.2)
      (Set.univ ×ˢ Set.Ici 0) := by
  intro ⟨x₀, u₀⟩ hp
  rcases eq_or_lt_of_le (mem_Ici.mp hp.2) with rfl | hu₀_pos
  · rw [ContinuousWithinAt, Real.sqrt_zero, mul_zero]
    have hc : Continuous (fun p : ℝ × ℝ ↦ |p.2|) := continuous_abs.comp continuous_snd
    have htend : Tendsto (fun p : ℝ × ℝ ↦ |p.2|) (𝓝[univ ×ˢ Ici 0] (x₀, 0)) (𝓝 0) := by
      simpa using (hc.continuousWithinAt (s := univ ×ˢ Ici (0 : ℝ)) (x := (x₀, 0))).tendsto
    refine squeeze_zero_norm' ?_ htend
    filter_upwards [self_mem_nhdsWithin] with p _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianLocScaleCDF_nonneg a p.1 √p.2)]
    exact mul_le_of_le_one_left (abs_nonneg p.2) (gaussianLocScaleCDF_le_one a p.1 √p.2)
  · have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ cdf (gaussianReal 0 1) ((a - p.1) / √p.2) * p.2)
        {p : ℝ × ℝ | 0 < p.2} :=
      ((contDiff_cdf_gaussianReal 0 one_ne_zero (n := 0)).continuous.comp_continuousOn
        ((continuous_const.sub continuous_fst).continuousOn.div
          (Real.continuous_sqrt.comp continuous_snd).continuousOn
          fun _ hp_pos ↦ (Real.sqrt_pos.mpr hp_pos).ne')).mul continuous_snd.continuousOn
    refine ((hcont.congr ?_).continuousAt (hopen.mem_nhds hu₀_pos)).continuousWithinAt
    exact fun p hp_pos ↦ congrArg (· * p.2) (gaussianLocScaleCDF_of_pos (Real.sqrt_pos.mpr hp_pos)
      a p.1)

/-- Uniform Lipschitz bound on $[0, \infty)$ for $u \mapsto \Phi(a, b, \sqrt{u})\,u$. -/
theorem lipschitzOnWith_gaussianLocScaleCDF_mul_var (a b : ℝ) :
    LipschitzOnWith ⟨1 + 1 / (2 * √(2 * Real.pi * Real.exp 1)), by positivity⟩
      (fun u ↦ gaussianLocScaleCDF a b √u * u) (Set.Ici 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_
  wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
  · rw [dist_comm, dist_comm u₁ u₂]; exact this u₂ hu₂ u₁ hu₁ (le_of_not_ge hle)
  simp only [Real.dist_eq]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun u ↦ gaussianLocScaleCDF a b √u * u) (Icc u₁ u₂) :=
      (continuousOn_gaussianLocScaleCDF_mul a).comp (continuousOn_const.prodMk continuousOn_id)
        fun u hu ↦ ⟨trivial, (mem_Ici.mp hu₁).trans hu.1⟩
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun u ↦ gaussianLocScaleCDF a b √u * u)
      (fun u ↦ gaussianLocScaleCDF a b √u - ((a - b) / 2) * gaussianLocScalePDF a b √u)
      hlt hcont (fun u hu ↦ hasDerivAt_gaussianLocScaleCDF_mul_var
        (lt_of_le_of_lt (mem_Ici.mp hu₁) hu.1) a b)
    have hdiff_eq : gaussianLocScaleCDF a b √u₂ * u₂ - gaussianLocScaleCDF a b √u₁ * u₁ =
        (gaussianLocScaleCDF a b √ξ - ((a - b) / 2) * gaussianLocScalePDF a b √ξ) * (u₂ - u₁) :=
      ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope).symm
    have h1 : |gaussianLocScaleCDF a b √ξ| ≤ 1 := by
      rw [abs_of_nonneg (gaussianLocScaleCDF_nonneg a b √ξ)]
      exact gaussianLocScaleCDF_le_one a b √ξ
    have h2 : |((a - b) / 2) * gaussianLocScalePDF a b √ξ| ≤
        1 / (2 * √(2 * Real.pi * Real.exp 1)) := by
      rw [show ((a - b) / 2) * gaussianLocScalePDF a b √ξ =
          (1 / 2) * ((a - b) * gaussianLocScalePDF a b √ξ) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul_of_nonneg_left (abs_sub_mul_gaussianLocScalePDF_le a b √ξ)
        (by norm_num)).trans_eq (by ring)
    rw [abs_sub_comm (gaussianLocScaleCDF a b √u₁ * u₁), abs_sub_comm u₁ u₂,
      abs_of_pos (sub_pos.mpr hlt), hdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add h1 h2)) (sub_pos.mpr hlt).le

/-- Lipschitz continuity of $x \mapsto \Phi(a, x, \sqrt{u})\,u$ on $\mathbb{R}$ for $u \ge 0$. -/
lemma lipschitzWith_gaussianLocScaleCDF_mul_mean (a : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    LipschitzWith ⟨√(u / (2 * Real.pi)), by positivity⟩
      (fun x ↦ gaussianLocScaleCDF a x √u * u) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [mul_zero, dist_self]
    exact mul_nonneg (by change 0 ≤ √(0 / (2 * Real.pi)); positivity) dist_nonneg
  · have hc : 0 < √u := Real.sqrt_pos.mpr hu_pos
    have hdiff : ∀ x : ℝ, HasDerivAt (fun y ↦ gaussianLocScaleCDF a y √u * u)
        (-gaussianLocScalePDF a x √u * u) x :=
      fun x ↦ (hasDerivAt_gaussianLocScaleCDF_mean hc a x).mul_const u
    refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hdiff x).differentiableAt) fun x ↦
      NNReal.mk_le_mk.mpr ?_
    rw [Real.norm_eq_abs, (hdiff x).deriv, abs_mul, abs_neg,
      abs_of_nonneg (gaussianLocScalePDF_nonneg a x √u), abs_of_pos hu_pos]
    calc gaussianLocScalePDF a x √u * u
        ≤ (√u * √(2 * Real.pi))⁻¹ * u :=
          mul_le_mul_of_nonneg_right (gaussianLocScalePDF_le_inv_sqrt hc a x) hu_pos.le
      _ = √(u / (2 * Real.pi)) := by rw [mul_comm, mul_inv_sqrt_mul_two_pi hu_pos]

end GaussianLocationScale

section GaussianSmoothedMinimum

/-- Ko–Gautam Gaussian-smoothed minimum $G(n, x, u)$ representing $\mathbb{E}[\min(X, n)]$ for
$X \sim \mathcal{N}(x, u)$: equals
$n + (x - n)\,\Phi(n, x, \sqrt{u}) - u\,\phi(n, x, \sqrt{u})$ when $u > 0$, and $\min(x, n)$ when
$u \le 0$. -/
noncomputable def gaussianSmoothedMin (n x u : ℝ) : ℝ :=
  if 0 < u then n + (x - n) * gaussianLocScaleCDF n x √u - u * gaussianLocScalePDF n x √u
  else min x n

/-- Definitional equation for `ProbabilityTheory.gaussianSmoothedMin`. -/
lemma gaussianSmoothedMin_def (n x u : ℝ) :
    gaussianSmoothedMin n x u =
      if 0 < u then n + (x - n) * gaussianLocScaleCDF n x √u - u * gaussianLocScalePDF n x √u
      else min x n := rfl

/-- Evaluation of `ProbabilityTheory.gaussianSmoothedMin` at zero variance. -/
@[simp, grind =] lemma gaussianSmoothedMin_zero_var (n x : ℝ) :
    gaussianSmoothedMin n x 0 = min x n := by simp [gaussianSmoothedMin_def]

/-- Evaluation of `ProbabilityTheory.gaussianSmoothedMin` for positive variance $u > 0$. -/
@[grind =] lemma gaussianSmoothedMin_of_pos {u : ℝ} (hu : 0 < u) (n x : ℝ) :
    gaussianSmoothedMin n x u =
      n + (x - n) * gaussianLocScaleCDF n x √u - u * gaussianLocScalePDF n x √u := ite_eq_left hu

/-- Evaluation of `ProbabilityTheory.gaussianSmoothedMin` for nonpositive variance $u \le 0$. -/
@[grind =] lemma gaussianSmoothedMin_of_nonpos {u : ℝ} (hu : u ≤ 0) (n x : ℝ) :
    gaussianSmoothedMin n x u = min x n := ite_eq_right (not_lt.mpr hu)

/-- Algebraic unified formula for `gaussianSmoothedMin` whenever $u \ge 0$. -/
theorem gaussianSmoothedMin_eq_of_nonneg {u : ℝ} (hu : 0 ≤ u) (n x : ℝ) :
    gaussianSmoothedMin n x u =
      n + (x - n) * gaussianLocScaleCDF n x √u - u * gaussianLocScalePDF n x √u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [gaussianSmoothedMin_zero_var, Real.sqrt_zero, zero_mul, sub_zero,
      gaussianLocScaleCDF_zero_stdDev]
    by_cases hxn : x ≤ n
    · rw [ite_eq_left hxn, mul_one, min_eq_left hxn]; ring
    · rw [ite_eq_right hxn, mul_zero, add_zero, min_eq_right (le_of_not_ge hxn)]
  · exact gaussianSmoothedMin_of_pos hu_pos n x

/-- Exact critical-threshold evaluation $G(n, n, u) = n - \sqrt{u / (2\pi)}$ for $u \ge 0$. -/
lemma gaussianSmoothedMin_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℝ) :
    gaussianSmoothedMin n n u = n - √(u / (2 * Real.pi)) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · rw [gaussianSmoothedMin_of_pos hu_pos, sub_self, zero_mul, add_zero,
      gaussianLocScalePDF_eq_exp_of_pos (Real.sqrt_pos.mpr hu_pos)]
    simp only [sub_self, sq, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [mul_inv_sqrt_mul_two_pi hu_pos]

/-- Integrability of $y \mapsto \min(y, n)$ under `gaussianReal x v`. -/
theorem integrable_min_gaussianReal (n x : ℝ) (v : NNReal) :
    Integrable (fun y : ℝ ↦ min y n) (gaussianReal x v) := by
  have hid : Integrable (fun y : ℝ ↦ y) (gaussianReal x v) :=
    (memLp_id_gaussianReal (μ := x) (v := v) 1).integrable le_rfl
  refine Integrable.mono' (hid.norm.add (integrable_const n).norm)
    (continuous_id'.min continuous_const).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rcases min_cases y n with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
  · exact le_add_of_nonneg_right (abs_nonneg n)
  · exact le_add_of_nonneg_left (abs_nonneg y)

/-- Normal truncated-minimum expectation identity
$\int_{\mathbb{R}} \min(y, n)\,d\mathcal{N}(x, v)(y) = G(n, x, v)$. -/
theorem integral_min_gaussianReal (n x : ℝ) (v : NNReal) :
    (∫ y : ℝ, min y n ∂gaussianReal x v) = gaussianSmoothedMin n x v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hc : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv_pos
    set σ : ℝ := √(v : ℝ)
    set β : ℝ := (n - x) / σ
    have hmap : gaussianReal x v = (gaussianReal 0 1).map (fun z : ℝ ↦ x + σ * z) := by
      have hcomp : (fun z : ℝ ↦ x + σ * z) = (x + ·) ∘ (σ * ·) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        gaussianReal_map_const_mul, gaussianReal_map_const_add]
      congr 1; · ring
      · ext; simp [σ, Real.sq_sqrt hv_pos.le]
    rw [hmap, integral_map (by fun_prop) (continuous_id'.min continuous_const).aestronglyMeasurable,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
    have hrewrite : (fun z : ℝ ↦ gaussianPDFReal 0 1 z * min (x + σ * z) n) =
        fun z : ℝ ↦ n * gaussianPDFReal 0 1 z +
          (Iic β).indicator (fun w ↦ ((x - n) + σ * w) * gaussianPDFReal 0 1 w) z := by
      ext z
      by_cases hz : z ≤ β
      · have hmem : z ∈ Iic β := hz
        rw [min_eq_left (by linarith [(le_div_iff₀ hc).mp hz]), indicator_of_mem hmem]; ring
      · have hnmem : z ∉ Iic β := hz
        rw [min_eq_right (by linarith [(div_lt_iff₀ hc).mp (lt_of_not_ge hz)]),
          indicator_of_notMem hnmem]; ring
    have hint_inner : Integrable (fun w : ℝ ↦ ((x - n) + σ * w) * gaussianPDFReal 0 1 w) :=
      (((integrable_gaussianPDFReal 0 1).const_mul (x - n)).add
        (integrable_mul_gaussianPDFReal_zero_one.const_mul σ)).congr
        (ae_of_all _ fun w ↦ by dsimp only [Pi.add_apply]; ring)
    rw [hrewrite, integral_add ((integrable_gaussianPDFReal 0 1).const_mul n)
        (hint_inner.indicator measurableSet_Iic), integral_const_mul,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one,
      integral_indicator measurableSet_Iic,
      show (fun w : ℝ ↦ ((x - n) + σ * w) * gaussianPDFReal 0 1 w) =
        fun w ↦ (x - n) * gaussianPDFReal 0 1 w + σ * (w * gaussianPDFReal 0 1 w) by ext w; ring,
      integral_add ((integrable_gaussianPDFReal 0 1).const_mul (x - n)).integrableOn
        (integrable_mul_gaussianPDFReal_zero_one.const_mul σ).integrableOn,
      integral_const_mul, integral_const_mul, integral_Iic_gaussianPDFReal 0 one_ne_zero,
      ← cdf_gaussianReal_eq 0 one_ne_zero, integral_Iic_mul_gaussianPDFReal_zero_one,
      gaussianSmoothedMin_of_pos hv_pos, gaussianLocScaleCDF_of_pos hc,
      gaussianLocScalePDF_of_pos hc]
    have hσ2 : (v : ℝ) * (1 / σ * gaussianPDFReal 0 1 β) = σ * gaussianPDFReal 0 1 β := by
      have hv_eq : (v : ℝ) = σ * σ := (Real.mul_self_sqrt hv_pos.le).symm
      rw [hv_eq]; field_simp [hc.ne']
    dsimp only [β] at hσ2 ⊢; linarith

/-- Real-variance corollary of `ProbabilityTheory.integral_min_gaussianReal` for $u \ge 0$. -/
theorem integral_min_gaussianReal_toNNReal {u : ℝ} (hu : 0 ≤ u) (n x : ℝ) :
    (∫ y : ℝ, min y n ∂gaussianReal x u.toNNReal) = gaussianSmoothedMin n x u := by
  rw [integral_min_gaussianReal, Real.coe_toNNReal u hu]

/-- Integrability of $\omega \mapsto \min(X(\omega), n)$ when $X \sim \mathcal{N}(x, v)$. -/
theorem HasLaw.integrable_min_of_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {x : ℝ} {v : NNReal}
    (hX : HasLaw X (gaussianReal x v) P) (n : ℝ) : Integrable (fun ω ↦ min (X ω) n) P :=
  hX.integrable_comp (integrable_min_gaussianReal n x v)

/-- Random-variable expectation form $\mathbb{E}[\min(X, n)] = G(n, x, v)$ for
$X \sim \mathcal{N}(x, v)$. -/
theorem HasLaw.integral_min_eq_gaussianSmoothedMin {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {x : ℝ} {v : NNReal}
    (hX : HasLaw X (gaussianReal x v) P) (n : ℝ) :
    (∫ ω, min (X ω) n ∂P) = gaussianSmoothedMin n x v := by
  rw [← integral_map hX.aemeasurable
    (continuous_id'.min continuous_const).aestronglyMeasurable, hX.map_eq,
    integral_min_gaussianReal]

/-- Derivative $\partial_x G(n, x, u) = \Phi(n, x, \sqrt{u})$ with respect to mean $x$ ($u > 0$). -/
theorem hasDerivAt_gaussianSmoothedMin_mean {u : ℝ} (hu : 0 < u) (n x : ℝ) :
    HasDerivAt (fun y ↦ gaussianSmoothedMin n y u) (gaussianLocScaleCDF n x √u) x := by
  have hc : 0 < √u := Real.sqrt_pos.mpr hu
  have h1 := (((hasDerivAt_id' x).sub_const n).mul
    (hasDerivAt_gaussianLocScaleCDF_mean hc n x)).const_add n
  have h2 := (hasDerivAt_gaussianLocScalePDF_mean hc n x).const_mul u
  refine ((h1.sub h2).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ gaussianSmoothedMin_of_pos hu n y)
  rw [Real.sq_sqrt hu.le]; field_simp [hu.ne']; ring

/-- Derivative $\partial_n G(n, x, u) = 1 - \Phi(n, x, \sqrt{u})$ with respect to $n$ ($u > 0$). -/
theorem hasDerivAt_gaussianSmoothedMin_threshold {u : ℝ} (hu : 0 < u) (n x : ℝ) :
    HasDerivAt (fun m ↦ gaussianSmoothedMin m x u) (1 - gaussianLocScaleCDF n x √u) n := by
  have hc : 0 < √u := Real.sqrt_pos.mpr hu
  have hsub : HasDerivAt (fun m : ℝ ↦ x - m) (-1) n := by
    convert (hasDerivAt_const n x).sub (hasDerivAt_id' n) using 1; ring
  have h1 := (hasDerivAt_id' n).add (hsub.mul (hasDerivAt_gaussianLocScaleCDF_left hc n x))
  have h2 := (hasDerivAt_gaussianLocScalePDF_left hc n x).const_mul u
  refine ((h1.sub h2).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun m ↦ gaussianSmoothedMin_of_pos hu m x)
  rw [Real.sq_sqrt hu.le]; field_simp [hu.ne']; ring

/-- Heat-equation variance derivative $\partial_u G(n, x, u) = -\frac{1}{2}\,\phi(n, x, \sqrt{u})$
($u > 0$). -/
theorem hasDerivAt_gaussianSmoothedMin_var {u : ℝ} (hu : 0 < u) (n x : ℝ) :
    HasDerivAt (fun v ↦ gaussianSmoothedMin n x v)
      (-(1 / 2) * gaussianLocScalePDF n x √u) u := by
  have hc : 0 < √u := Real.sqrt_pos.mpr hu
  have hφ_var : HasDerivAt (fun v : ℝ ↦ gaussianLocScalePDF n x √v)
      ((((n - x) ^ 2 / (√u) ^ 3 - 1 / √u) * gaussianLocScalePDF n x √u) * (1 / (2 * √u))) u := by
    simpa [Function.comp_def] using
      (hasDerivAt_gaussianLocScalePDF_stdDev hc n x).comp u (Real.hasDerivAt_sqrt hu.ne')
  have h1 := ((hasDerivAt_gaussianLocScaleCDF_sqrt_var hu n x).const_mul (x - n)).const_add n
  refine ((h1.sub ((hasDerivAt_id' u).mul hφ_var)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp [hc.ne', hu.ne']
    rw [show (√u) ^ 4 = u ^ 2 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hu.le],
      Real.sq_sqrt hu.le]; ring
  · filter_upwards [Ioi_mem_nhds hu] with v hv using gaussianSmoothedMin_of_pos hv n x

/-- Second-order partial derivative $\partial_x^2 G(n, x, u) = -\phi(n, x, \sqrt{u})$ ($u > 0$). -/
theorem hasDerivAt_deriv_gaussianSmoothedMin_mean {u : ℝ} (hu : 0 < u) (n x : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ gaussianSmoothedMin n z u) y)
      (-gaussianLocScalePDF n x √u) x := by
  rw [show (fun y ↦ deriv (fun z ↦ gaussianSmoothedMin n z u) y) =
      fun y ↦ gaussianLocScaleCDF n y √u from
    funext fun y ↦ (hasDerivAt_gaussianSmoothedMin_mean hu n y).deriv]
  exact hasDerivAt_gaussianLocScaleCDF_mean (Real.sqrt_pos.mpr hu) n x

/-- Forward Gaussian-convolution heat equation $\partial_u G = \frac{1}{2}\,\partial_x^2 G$
($u > 0$). -/
theorem deriv_gaussianSmoothedMin_var_eq_half_deriv_deriv_mean {u : ℝ} (hu : 0 < u) (n x : ℝ) :
    deriv (fun v ↦ gaussianSmoothedMin n x v) u =
      (1 / 2) * deriv (fun y ↦ deriv (fun z ↦ gaussianSmoothedMin n z u) y) x := by
  rw [(hasDerivAt_gaussianSmoothedMin_var hu n x).deriv,
    (hasDerivAt_deriv_gaussianSmoothedMin_mean hu n x).deriv]; ring

/-- For $u > 0$, $x \mapsto G(n, x, u)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_gaussianSmoothedMin_mean {u : ℝ} (hu : 0 < u) (n : ℝ) :
    StrictMono (fun x ↦ gaussianSmoothedMin n x u) :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_gaussianSmoothedMin_mean hu n x).deriv]
    exact gaussianLocScaleCDF_pos (Real.sqrt_pos.mpr hu) n x

/-- Monotonicity of $x \mapsto G(n, x, u)$ on $\mathbb{R}$ for every $n, u \in \mathbb{R}$. -/
lemma monotone_gaussianSmoothedMin_mean (n u : ℝ) :
    Monotone (fun x ↦ gaussianSmoothedMin n x u) := by
  by_cases hu : 0 < u
  · exact (strictMono_gaussianSmoothedMin_mean hu n).monotone
  · intro x₁ x₂ hx; simp only [gaussianSmoothedMin_of_nonpos (not_lt.mp hu)]
    exact min_le_min_right n hx

/-- Global $1$-Lipschitz continuity of $x \mapsto G(n, x, u)$ for every $n, u \in \mathbb{R}$. -/
theorem lipschitzWith_one_gaussianSmoothedMin_mean (n u : ℝ) :
    LipschitzWith 1 (fun x ↦ gaussianSmoothedMin n x u) := by
  by_cases hu : 0 < u
  · refine lipschitzWith_of_nnNorm_deriv_le
      (fun x ↦ (hasDerivAt_gaussianSmoothedMin_mean hu n x).differentiableAt) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      (hasDerivAt_gaussianSmoothedMin_mean hu n x).deriv,
      abs_of_nonneg (gaussianLocScaleCDF_nonneg n x √u), NNReal.coe_one]
    exact gaussianLocScaleCDF_le_one n x √u
  · rw [show (fun x ↦ gaussianSmoothedMin n x u) = fun x ↦ min x n from
      funext fun x ↦ gaussianSmoothedMin_of_nonpos (not_lt.mp hu) n x]
    simpa using LipschitzWith.id.min (LipschitzWith.const n)

/-- Global $1$-Lipschitz increment bound $|G(n, x, u) - G(n, y, u)| \le |x - y|$. -/
lemma abs_gaussianSmoothedMin_sub_le_mean (n x y u : ℝ) :
    |gaussianSmoothedMin n x u - gaussianSmoothedMin n y u| ≤ |x - y| := by
  simpa [Real.dist_eq] using (lipschitzWith_one_gaussianSmoothedMin_mean n u).dist_le_mul x y

/-- Lipschitz continuity of $u \mapsto G(n, x, u)$ on $[\varepsilon, \infty)$ for
$\varepsilon > 0$. -/
lemma lipschitzOnWith_gaussianSmoothedMin_var (n x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    LipschitzOnWith ⟨1 / (2 * √(2 * Real.pi * ε)), by positivity⟩
      (fun u ↦ gaussianSmoothedMin n x u) (Set.Ici ε) := by
  refine (convex_Ici ε).lipschitzOnWith_of_nnNorm_deriv_le
    (fun u hu ↦ (hasDerivAt_gaussianSmoothedMin_var (hε.trans_le hu) n x).differentiableAt)
    fun u hu ↦ NNReal.mk_le_mk.mpr ?_
  have hu_pos : 0 < u := hε.trans_le hu
  rw [Real.norm_eq_abs, (hasDerivAt_gaussianSmoothedMin_var hu_pos n x).deriv, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (gaussianLocScalePDF_nonneg n x √u)]
  have hpdf_le : gaussianLocScalePDF n x √u ≤ (√(2 * Real.pi * ε))⁻¹ :=
    (gaussianLocScalePDF_le_inv_sqrt (Real.sqrt_pos.mpr hu_pos) n x).trans <| by
      rw [← mul_comm √(2 * Real.pi), ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) u]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu (by positivity)))
  exact (mul_le_mul_of_nonneg_left hpdf_le (by norm_num)).trans_eq (by ring)

private lemma mul_one_div_sqrt_mul_pdf {u : ℝ} (hu : 0 < u) (z : ℝ) :
    u * (1 / √u * gaussianPDFReal 0 1 z) = √u * gaussianPDFReal 0 1 z := by
  have hc : 0 < √u := Real.sqrt_pos.mpr hu
  have hcoef : u * (1 / √u) = √u := by
    calc u * (1 / √u) = (√u * √u) * (1 / √u) := by rw [Real.mul_self_sqrt hu.le]
      _ = √u := by field_simp [hc.ne']
  rw [← mul_assoc, hcoef]

private lemma min_sub_gaussianSmoothedMin_eq_of_pos {u : ℝ} (hu : 0 < u) (n x : ℝ) :
    min x n - gaussianSmoothedMin n x u =
      √u * (gaussianPDFReal 0 1 (|x - n| / √u) -
        (|x - n| / √u) * (1 - cdf (gaussianReal 0 1) (|x - n| / √u))) := by
  have hc : 0 < √u := Real.sqrt_pos.mpr hu
  rw [gaussianSmoothedMin_of_pos hu, gaussianLocScaleCDF_of_pos hc,
    gaussianLocScalePDF_of_pos hc, mul_one_div_sqrt_mul_pdf hu]
  rcases le_or_gt x n with hxn | hnx
  · rw [min_eq_left hxn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxn)]
    field_simp [hc.ne']; ring
  · rw [min_eq_right hnx.le, abs_of_pos (sub_pos.mpr hnx),
      show (n - x) / √u = -((x - n) / √u) by ring, gaussianPDFReal_zero_neg 1,
      cdf_gaussianReal_zero_one_neg]
    field_simp [hc.ne']; ring

/-- Pointwise upper bound $G(n, x, u) \le \min(x, n)$ (concave Jensen inequality). -/
theorem gaussianSmoothedMin_le_min (n x u : ℝ) : gaussianSmoothedMin n x u ≤ min x n := by
  by_cases hu : 0 < u
  · have hsub := min_sub_gaussianSmoothedMin_eq_of_pos hu n x
    have hnn := mul_nonneg (Real.sqrt_nonneg u) (sub_nonneg.mpr
      (mul_one_sub_cdf_gaussianReal_zero_one_le
        (div_nonneg (abs_nonneg (x - n)) (Real.sqrt_nonneg u))))
    linarith
  · rw [gaussianSmoothedMin_of_nonpos (not_lt.mp hu)]

/-- Upper bound $G(n, x, u) \le x$ for all $n, x, u \in \mathbb{R}$. -/
lemma gaussianSmoothedMin_le_left (n x u : ℝ) : gaussianSmoothedMin n x u ≤ x :=
  (gaussianSmoothedMin_le_min n x u).trans (min_le_left x n)

/-- Upper bound $G(n, x, u) \le n$ for all $n, x, u \in \mathbb{R}$. -/
lemma gaussianSmoothedMin_le_right (n x u : ℝ) : gaussianSmoothedMin n x u ≤ n :=
  (gaussianSmoothedMin_le_min n x u).trans (min_le_right x n)

/-- Nonnegativity of the concave Jensen deficit $0 \le \min(x, n) - G(n, x, u)$. -/
lemma min_sub_gaussianSmoothedMin_nonneg (n x u : ℝ) : 0 ≤ min x n - gaussianSmoothedMin n x u :=
  sub_nonneg.mpr (gaussianSmoothedMin_le_min n x u)

/-- Local density bound $\min(x, n) - G(n, x, u) \le u\,\phi(n, x, \sqrt{u})$ for $u \ge 0$. -/
lemma min_sub_gaussianSmoothedMin_le_mul_pdf {u : ℝ} (hu : 0 ≤ u) (n x : ℝ) :
    min x n - gaussianSmoothedMin n x u ≤ u * gaussianLocScalePDF n x √u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · have hc : 0 < √u := Real.sqrt_pos.mpr hu_pos
    rw [min_sub_gaussianSmoothedMin_eq_of_pos hu_pos, gaussianLocScalePDF_of_pos hc,
      mul_one_div_sqrt_mul_pdf hu_pos]
    have hw_nn : 0 ≤ (|x - n| / √u) * (1 - cdf (gaussianReal 0 1) (|x - n| / √u)) :=
      mul_nonneg (div_nonneg (abs_nonneg _) hc.le)
        (sub_nonneg.mpr (cdf_le_one (gaussianReal 0 1) _))
    have heven : gaussianPDFReal 0 1 (|x - n| / √u) = gaussianPDFReal 0 1 ((n - x) / √u) := by
      rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, div_pow, div_pow, sq_abs]
      congr 3; ring
    rw [← heven]; exact mul_le_mul_of_nonneg_left (sub_le_self _ hw_nn) hc.le

/-- Quantitative small-variance bound $\min(x, n) - G(n, x, u) \le \sqrt{u / (2\pi)}$ for
$u \ge 0$. -/
theorem min_sub_gaussianSmoothedMin_le {u : ℝ} (hu : 0 ≤ u) (n x : ℝ) :
    min x n - gaussianSmoothedMin n x u ≤ √(u / (2 * Real.pi)) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · exact (min_sub_gaussianSmoothedMin_le_mul_pdf hu n x).trans
      ((mul_le_mul_of_nonneg_left (gaussianLocScalePDF_le_inv_sqrt (Real.sqrt_pos.mpr hu_pos) n x)
        hu_pos.le).trans_eq (mul_inv_sqrt_mul_two_pi hu_pos))

private lemma abs_gaussianSmoothedMin_sub_min_le_max (n x u : ℝ) :
    |gaussianSmoothedMin n x u - min x n| ≤ √(max u 0 / (2 * Real.pi)) := by
  rw [abs_sub_comm, abs_of_nonneg (min_sub_gaussianSmoothedMin_nonneg n x u)]
  by_cases hu : 0 ≤ u
  · rw [max_eq_left hu]; exact min_sub_gaussianSmoothedMin_le hu n x
  · rw [gaussianSmoothedMin_of_nonpos (le_of_not_ge hu), sub_self]; positivity

/-- Uniform convergence $G(n, \cdot, u) \to \min(\cdot, n)$ on $\mathbb{R}$ as $u \to 0^+$. -/
theorem tendstoUniformly_gaussianSmoothedMin_nhdsWithin_zero (n : ℝ) :
    TendstoUniformly (fun u x ↦ gaussianSmoothedMin n x u) (fun x ↦ min x n) (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have hcont : Continuous (fun u : ℝ ↦ √(u / (2 * Real.pi))) := by fun_prop
  have hlim : Tendsto (fun u : ℝ ↦ √(u / (2 * Real.pi))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hε)] with u hu_pos hu_lt x
  rw [Real.dist_eq, abs_of_nonneg (min_sub_gaussianSmoothedMin_nonneg n x u)]
  exact (min_sub_gaussianSmoothedMin_le (le_of_lt hu_pos) n x).trans_lt hu_lt

/-- Joint continuity of $(n, x, u) \mapsto G(n, x, u)$ on all of $\mathbb{R}^3$. -/
theorem continuous_gaussianSmoothedMin :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ gaussianSmoothedMin p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]; intro ⟨n₀, x₀, u₀⟩
  rcases lt_trichotomy u₀ 0 with hu_neg | rfl | hu_pos
  · have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 < 0} :=
      isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
    have hc : Continuous (fun p : ℝ × ℝ × ℝ ↦ min p.2.1 p.1) := by fun_prop
    refine (hc.continuousAt (x := (n₀, x₀, u₀))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hu_neg] with p hp
      using gaussianSmoothedMin_of_nonpos (le_of_lt hp) p.1 p.2.1
  · rw [ContinuousAt, gaussianSmoothedMin_zero_var, Metric.tendsto_nhds]; intro ε hε
    let g : ℝ × ℝ × ℝ → ℝ := fun p ↦
      √(max p.2.2 0 / (2 * Real.pi)) + |min p.2.1 p.1 - min x₀ n₀|
    have hg : Continuous g := by fun_prop
    have hlim : Tendsto g (𝓝 (n₀, x₀, 0)) (𝓝 0) := by
      simpa [g] using (hg.continuousAt (x := (n₀, x₀, 0))).tendsto
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with p hp
    rw [Real.dist_eq]
    exact ((abs_sub_le _ (min p.2.1 p.1) _).trans
      (add_le_add (abs_gaussianSmoothedMin_sub_min_le_max p.1 p.2.1 p.2.2) le_rfl)).trans_lt hp
  · have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.2} :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
    have hsqrt : Continuous (fun p : ℝ × ℝ × ℝ ↦ √p.2.2) :=
      Real.continuous_sqrt.comp (continuous_snd.comp continuous_snd)
    have hratio : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ (p.1 - p.2.1) / √p.2.2)
        {p : ℝ × ℝ × ℝ | 0 < p.2.2} :=
      (continuous_fst.sub (continuous_fst.comp continuous_snd)).continuousOn.div
        hsqrt.continuousOn fun _ hp ↦ (Real.sqrt_pos.mpr hp).ne'
    have hform : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦
        p.1 + (p.2.1 - p.1) * cdf (gaussianReal 0 1) ((p.1 - p.2.1) / √p.2.2) -
          √p.2.2 * gaussianPDFReal 0 1 ((p.1 - p.2.1) / √p.2.2))
        {p : ℝ × ℝ × ℝ | 0 < p.2.2} :=
      (continuous_fst.continuousOn.add
        (((continuous_fst.comp continuous_snd).sub continuous_fst).continuousOn.mul
          ((contDiff_cdf_gaussianReal 0 one_ne_zero (n := 0)).continuous.comp_continuousOn
            hratio))).sub
        (hsqrt.continuousOn.mul
          ((contDiff_gaussianPDFReal 0 1 (n := 0)).continuous.comp_continuousOn hratio))
    refine ((hform.congr fun p hp ↦ ?_).continuousAt (hopen.mem_nhds hu_pos))
    have hc : 0 < √p.2.2 := Real.sqrt_pos.mpr hp
    rw [gaussianSmoothedMin_of_pos hp, gaussianLocScaleCDF_of_pos hc,
      gaussianLocScalePDF_of_pos hc, mul_one_div_sqrt_mul_pdf hp]

/-- Strict antitonicity of $u \mapsto G(n, x, u)$ on $[0, \infty)$ for all $n, x \in \mathbb{R}$. -/
lemma strictAntiOn_gaussianSmoothedMin_var (n x : ℝ) :
    StrictAntiOn (fun u ↦ gaussianSmoothedMin n x u) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun u ↦ gaussianSmoothedMin n x u) (Ici 0) :=
    (continuous_gaussianSmoothedMin.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id'))).continuousOn
  refine strictAntiOn_of_deriv_neg (convex_Ici (0 : ℝ)) hcont ?_
  rw [interior_Ici]; intro u hu; rw [(hasDerivAt_gaussianSmoothedMin_var hu n x).deriv]
  exact mul_neg_of_neg_of_pos (by norm_num) (gaussianLocScalePDF_pos (Real.sqrt_pos.mpr hu) n x)

private lemma tendstoUniformlyOn_atTop_of_compact_div {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {F : ℝ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} (C : ℝ → ℝ)
    (hbound : ∀ R > 0, ∀ n > R, ∀ p ∈ K, |p.1| ≤ R → |p.2| ≤ R →
      |f p - F n p| ≤ C R / (n - R)) :
    TendstoUniformlyOn F f atTop K := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hsub : Tendsto (fun n : ℝ ↦ n - R) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
  have hdec : Tendsto (fun n : ℝ ↦ C R / (n - R)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsub).const_mul (C R)
  filter_upwards [eventually_gt_atTop R, hdec.eventually (gt_mem_nhds hε)] with n hnR hnε p hp
  have hpR : ‖p‖ ≤ R := (by simpa using Metric.mem_closedBall.mp (hR₀ hp) : ‖p‖ ≤ R₀).trans
    (le_max_left R₀ 1)
  rw [Real.dist_eq]
  exact (hbound R hR_pos n hnR p hp ((le_max_left ‖p.1‖ ‖p.2‖).trans hpR)
    ((le_max_right ‖p.1‖ ‖p.2‖).trans hpR)).trans_lt hnε

/-- Compact-uniform infinite-server limit: on every compact $K \subseteq \mathbb{R}^2$,
$(x, u) \mapsto G(n, x, u)$ converges uniformly to $(x, u) \mapsto x$ as $n \to +\infty$. -/
theorem tendstoUniformlyOn_gaussianSmoothedMin_threshold_atTop {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ gaussianSmoothedMin n p.1 p.2) Prod.fst atTop K := by
  refine tendstoUniformlyOn_atTop_of_compact_div hK
    (fun R ↦ R * (1 / √(2 * Real.pi * Real.exp 1))) fun R hR_pos n hnR p _ hxR huR ↦ ?_
  have hxp_lt : p.1 < n := ((le_abs_self p.1).trans hxR).trans_lt hnR
  have hnx_ge : n - R ≤ n - p.1 := sub_le_sub_left ((le_abs_self p.1).trans hxR) n
  have hnx_pos : 0 < n - p.1 := (sub_pos.mpr hnR).trans_le hnx_ge
  by_cases hu : 0 < p.2
  · rw [abs_of_nonneg (sub_nonneg.mpr (gaussianSmoothedMin_le_left n p.1 p.2))]
    have hstep : p.1 - gaussianSmoothedMin n p.1 p.2 ≤ p.2 * gaussianLocScalePDF n p.1 √p.2 := by
      simpa [min_eq_left hxp_lt.le] using min_sub_gaussianSmoothedMin_le_mul_pdf hu.le n p.1
    refine hstep.trans ?_
    rw [show p.2 * gaussianLocScalePDF n p.1 √p.2 =
        p.2 * ((n - p.1) * gaussianLocScalePDF n p.1 √p.2) / (n - p.1) by field_simp [hnx_pos.ne']]
    exact div_le_div₀ (by positivity)
      (mul_le_mul ((le_abs_self p.2).trans huR)
        ((le_abs_self _).trans (abs_sub_mul_gaussianLocScalePDF_le n p.1 √p.2))
        (mul_nonneg hnx_pos.le (gaussianLocScalePDF_nonneg _ _ _)) hR_pos.le)
      (sub_pos.mpr hnR) hnx_ge
  · rw [gaussianSmoothedMin_of_nonpos (not_lt.mp hu), min_eq_left hxp_lt.le, sub_self, abs_zero]
    exact div_nonneg (by positivity) (sub_pos.mpr hnR).le

/-- Compact-uniform infinite-server variance-damping limit: on every compact
$K \subseteq \mathbb{R}^2$, $(x, u) \mapsto \Phi(n, x, \sqrt{u})\,u$ converges uniformly to
$(x, u) \mapsto u$ as $n \to +\infty$. -/
theorem tendstoUniformlyOn_gaussianLocScaleCDF_mul_threshold_atTop {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ gaussianLocScaleCDF n p.1 √p.2 * p.2)
      Prod.snd atTop K := by
  refine tendstoUniformlyOn_atTop_of_compact_div hK (fun R ↦ R * √(R / (2 * Real.pi)))
    fun R hR_pos n hnR p _ hxR huR ↦ ?_
  have hxp_lt : p.1 < n := ((le_abs_self p.1).trans hxR).trans_lt hnR
  have hnx_ge : n - R ≤ n - p.1 := sub_le_sub_left ((le_abs_self p.1).trans hxR) n
  have hnx_pos : 0 < n - p.1 := (sub_pos.mpr hnR).trans_le hnx_ge
  by_cases hu : 0 < p.2
  · have hu_le : p.2 ≤ R := (le_abs_self p.2).trans huR
    have hc : 0 < √p.2 := Real.sqrt_pos.mpr hu
    have hdiff_eq : p.2 - gaussianLocScaleCDF n p.1 √p.2 * p.2 =
        p.2 * (1 - gaussianLocScaleCDF n p.1 √p.2) := by ring
    rw [abs_of_nonneg (hdiff_eq ▸ mul_nonneg hu.le
      (sub_nonneg.mpr (gaussianLocScaleCDF_le_one n p.1 √p.2))), hdiff_eq,
      gaussianLocScaleCDF_of_pos hc]
    set z : ℝ := (n - p.1) / √p.2
    have htail_le : (n - p.1) * (1 - cdf (gaussianReal 0 1) z) ≤ √(R / (2 * Real.pi)) := by
      calc (n - p.1) * (1 - cdf (gaussianReal 0 1) z)
          = √p.2 * (z * (1 - cdf (gaussianReal 0 1) z)) := by dsimp [z]; field_simp [hc.ne']
        _ ≤ √p.2 * gaussianPDFReal 0 1 z := mul_le_mul_of_nonneg_left
            (mul_one_sub_cdf_gaussianReal_zero_one_le (div_nonneg hnx_pos.le hc.le)) hc.le
        _ = p.2 * gaussianLocScalePDF n p.1 √p.2 := by
            rw [gaussianLocScalePDF_of_pos hc, mul_one_div_sqrt_mul_pdf hu]
        _ ≤ √(p.2 / (2 * Real.pi)) :=
            (mul_le_mul_of_nonneg_left (gaussianLocScalePDF_le_inv_sqrt hc n p.1) hu.le).trans_eq
              (mul_inv_sqrt_mul_two_pi hu)
        _ ≤ √(R / (2 * Real.pi)) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hu_le (by positivity))
    rw [show p.2 * (1 - cdf (gaussianReal 0 1) z) =
        p.2 * ((n - p.1) * (1 - cdf (gaussianReal 0 1) z)) / (n - p.1) by field_simp [hnx_pos.ne']]
    exact div_le_div₀ (by positivity)
      (mul_le_mul hu_le htail_le
        (mul_nonneg hnx_pos.le (sub_nonneg.mpr (cdf_le_one (gaussianReal 0 1) z))) hR_pos.le)
      (sub_pos.mpr hnR) hnx_ge
  · rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hu), gaussianLocScaleCDF_zero_stdDev,
      ite_eq_left hxp_lt.le, one_mul, sub_self, abs_zero]
    exact div_nonneg (by positivity) (sub_pos.mpr hnR).le

/-- Pointwise infinite-server limit $\lim_{n \to +\infty} G(n, x, u) = x$. -/
theorem tendsto_gaussianSmoothedMin_threshold_atTop (x u : ℝ) :
    Tendsto (fun n ↦ gaussianSmoothedMin n x u) atTop (𝓝 x) :=
  (tendstoUniformlyOn_gaussianSmoothedMin_threshold_atTop isCompact_singleton).tendsto_at
    (mem_singleton (x, u))

/-- Pointwise infinite-server variance-damping limit
$\lim_{n \to +\infty} \Phi(n, x, \sqrt{u})\,u = u$. -/
theorem tendsto_gaussianLocScaleCDF_mul_threshold_atTop (x u : ℝ) :
    Tendsto (fun n ↦ gaussianLocScaleCDF n x √u * u) atTop (𝓝 u) := by
  simpa using (tendsto_gaussianLocScaleCDF_atTop x √u).mul_const u

end GaussianSmoothedMinimum

end ProbabilityTheory
