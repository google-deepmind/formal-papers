module

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Tradeoff
public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Gaussian Tradeoff Functions, Dual Privacy Equivalence, and the Gaussian Mechanism

This module develops the Gaussian branch of hypothesis-testing differential privacy:

1. **Gaussian tradeoff functions and dual privacy profile**: defines
   `PaperLib.InformationTheory.gaussianTradeoff` ($G_\mu(\alpha)$),
   `PaperLib.InformationTheory.gdpDelta` ($\delta_\mu(\varepsilon)$), and
   `PaperLib.InformationTheory.IsGDP` ($\mu$-Gaussian differential privacy), establishing
   monotonicity in both the level $\alpha$ and the privacy parameter $\mu$, symmetry, the involution
   $G_\mu(G_\mu(\alpha)) = \alpha$ on $[0, 1]$,
   `PaperLib.InformationTheory.isTradeoffFunction_gaussianTradeoff`, and bounds $0 \le
   \delta_\mu(\varepsilon) \le 1$.
2. **Exact univariate and multivariate Gaussian tradeoff formulas**: proves that for any common
   variance $v > 0$, $T(\mathcal{N}(m_0, v), \mathcal{N}(m_1, v))(\alpha) =
   G_{|m_1 - m_0| / \sqrt{v}}(\alpha)$ on $[0, 1]$ with explicit Neyman–Pearson threshold
   indicators, and extends the formula to multivariate normal distributions
   (`ProbabilityTheory.multivariateGaussian`) with positive-definite covariance $S$ using the
   Mahalanobis norm $\sqrt{\langle m_1 - m_0, S^{-1}(m_1 - m_0) \rangle}$ and isotropic
   specialization $\|m_1 - m_0\| / \sigma$.
3. **Dual equivalence with $(\varepsilon, \delta)$-differential privacy**: characterizes
   `InformationTheory.IsApproxIndistinguishable` by supporting lines of
   `PaperLib.InformationTheory.tradeoff`, and proves the exact dual equivalence between $\mu$-GDP
   and $(\varepsilon, \delta_\mu(\varepsilon))$-DP for all $\varepsilon \ge 0$.
4. **Gaussian mechanism privacy guarantees and sharpness witnesses**: proves $\Delta/\sigma$-GDP and
   $(\varepsilon, \delta_{\Delta/\sigma}(\varepsilon))$-DP for scalar and Euclidean
   $\ell_2$-sensitivity Gaussian mechanisms, together with positive and negative sharpness
   witnesses on `Fin 2 → Bool`.

## Main declarations

- `PaperLib.InformationTheory.gaussianTradeoff`, `PaperLib.InformationTheory.gdpDelta`,
  `PaperLib.InformationTheory.IsRelationGDP`, `PaperLib.InformationTheory.IsGDP`: standard
  Gaussian tradeoff function $G_\mu$, dual privacy profile $\delta_\mu(\varepsilon)$, and
  relation-general / fixed-length $\mu$-Gaussian differential privacy.
- `PaperLib.InformationTheory.isTradeoffFunction_gaussianTradeoff`,
  `PaperLib.InformationTheory.gaussianTradeoff_symm_iff`,
  `PaperLib.InformationTheory.gaussianTradeoff_comp_self`: regularity, symmetry, and involution of
  $G_\mu$.
- `PaperLib.InformationTheory.tradeoff_gaussianReal_same_var`,
  `PaperLib.InformationTheory.tradeoff_multivariateGaussian_same_cov`,
  `PaperLib.InformationTheory.tradeoff_multivariateGaussian_smul_one`: exact Gaussian tradeoff
  evaluations.
- `PaperLib.InformationTheory.isApproxIndistinguishable_iff_tradeoff_ge`,
  `PaperLib.InformationTheory.isApproxIndistinguishable_iff_approxDPTradeoff_le`,
  `PaperLib.InformationTheory.isDifferentiallyPrivate_iff_approxDPTradeoff`,
  `PaperLib.InformationTheory.ge_gaussianTradeoff_iff_isApproxIndistinguishable`,
  `PaperLib.InformationTheory.isGDP_iff_isDifferentiallyPrivate`: convex-dual and $(\varepsilon,
  \delta)$-tradeoff equivalences.
- `PaperLib.InformationTheory.isRelationGDP_gaussianScalar`,
  `PaperLib.InformationTheory.isGDP_gaussianScalar`,
  `PaperLib.InformationTheory.isGDP_gaussianMechanism`,
  `PaperLib.InformationTheory.isDifferentiallyPrivate_gaussianMechanism`: privacy guarantees for the
  scalar and multivariate Gaussian mechanisms.
- `PaperLib.InformationTheory.isGDP_bool_gaussianScalar`,
  `PaperLib.InformationTheory.not_isGDP_bool_gaussianScalar_half`,
  `PaperLib.InformationTheory.isGDP_bool_gaussianMechanism`,
  `PaperLib.InformationTheory.not_isGDP_bool_gaussianMechanism_half`: non-vacuity and sharpness
  witnesses.

## References

* E Chen, Yang Cao, Yifei Ge, *Renyi Differential Privacy in the Shuffle Model: Enhanced
  Amplification Bounds*, arXiv:2401.04306 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Gaussian tradeoff functions and dual privacy profile -/

section GaussianTradeoffAndDualProfile

/-- The standard Gaussian tradeoff function $G_\mu(\alpha)$, defined by $1$ for $\alpha \le 0$,
$0$ for $\alpha \ge 1$, and $\Phi(\Phi^{-1}(1 - \alpha) - \mu)$ for $\alpha \in (0, 1)$. -/
noncomputable def gaussianTradeoff (μ α : ℝ) : ℝ :=
  if α ≤ 0 then 1 else if 1 ≤ α then 0 else cdf (gaussianReal 0 1) (stdNormalQuantile (1 - α) - μ)

/-- Definitional unfolding of `PaperLib.InformationTheory.gaussianTradeoff`. -/
lemma gaussianTradeoff_def (μ : ℝ) :
    gaussianTradeoff μ = fun α ↦
      if α ≤ 0 then 1 else if 1 ≤ α then 0 else
        cdf (gaussianReal 0 1) (stdNormalQuantile (1 - α) - μ) := (rfl)

/-- Pointwise unfolding of `PaperLib.InformationTheory.gaussianTradeoff`. -/
lemma gaussianTradeoff_apply (μ α : ℝ) :
    gaussianTradeoff μ α =
      if α ≤ 0 then 1 else if 1 ≤ α then 0 else
        cdf (gaussianReal 0 1) (stdNormalQuantile (1 - α) - μ) := (rfl)

/-- For $\alpha \le 0$, `gaussianTradeoff μ α = 1`. -/
@[simp, grind =] lemma gaussianTradeoff_of_nonpos (μ : ℝ) {α : ℝ} (hα : α ≤ 0) :
    gaussianTradeoff μ α = 1 := by
  rw [gaussianTradeoff_apply, ite_eq_left hα]

/-- Evaluation at $\alpha = 0$: `gaussianTradeoff μ 0 = 1`. -/
lemma gaussianTradeoff_zero (μ : ℝ) : gaussianTradeoff μ 0 = 1 :=
  gaussianTradeoff_of_nonpos μ le_rfl

/-- For $\alpha \ge 1$, `gaussianTradeoff μ α = 0`. -/
@[simp, grind =] lemma gaussianTradeoff_of_one_le (μ : ℝ) {α : ℝ} (hα : 1 ≤ α) :
    gaussianTradeoff μ α = 0 := by
  rw [gaussianTradeoff_apply, ite_eq_right (not_le.mpr (zero_lt_one.trans_le hα)), ite_eq_left hα]

/-- Evaluation at $\alpha = 1$: `gaussianTradeoff μ 1 = 0`. -/
lemma gaussianTradeoff_one (μ : ℝ) : gaussianTradeoff μ 1 = 0 :=
  gaussianTradeoff_of_one_le μ le_rfl

/-- For $\alpha \in (0, 1)$, `gaussianTradeoff μ α = Φ (Φ⁻¹ (1 - α) - μ)`. -/
lemma gaussianTradeoff_eq_cdf_of_mem_Ioo (μ : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    gaussianTradeoff μ α = cdf (gaussianReal 0 1) (stdNormalQuantile (1 - α) - μ) := by
  rw [gaussianTradeoff_apply, ite_eq_right (not_le.mpr hα.1), ite_eq_right (not_le.mpr hα.2)]

/-- At parameter $\mu = 0$, `gaussianTradeoff 0 α = 1 - α` for all $\alpha \in [0, 1]$. -/
@[simp, grind =] lemma gaussianTradeoff_zero_left {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    gaussianTradeoff 0 α = 1 - α := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simp
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · simp
    · rw [gaussianTradeoff_eq_cdf_of_mem_Ioo 0 ⟨hα0, hα1⟩, sub_zero]
      exact cdf_gaussianReal_stdNormalQuantile (sub_pos.mpr hα1) (sub_lt_self 1 hα0)

/-- Nonnegativity of `PaperLib.InformationTheory.gaussianTradeoff` on all of $\mathbb{R}$. -/
lemma gaussianTradeoff_nonneg (μ α : ℝ) : 0 ≤ gaussianTradeoff μ α := by
  rw [gaussianTradeoff_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le

/-- Upper bound `gaussianTradeoff μ α ≤ 1` on all of $\mathbb{R}$. -/
lemma gaussianTradeoff_le_one (μ α : ℝ) : gaussianTradeoff μ α ≤ 1 := by
  rw [gaussianTradeoff_apply]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le

/-- Every value of `PaperLib.InformationTheory.gaussianTradeoff` lies in $[0, 1]$. -/
lemma gaussianTradeoff_mem_Icc (μ α : ℝ) : gaussianTradeoff μ α ∈ Icc (0 : ℝ) 1 :=
  ⟨gaussianTradeoff_nonneg μ α, gaussianTradeoff_le_one μ α⟩

/-- For $\alpha \in (0, 1)$, `gaussianTradeoff μ α` lies strictly in $(0, 1)$. -/
lemma gaussianTradeoff_mem_Ioo (μ : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    gaussianTradeoff μ α ∈ Ioo (0 : ℝ) 1 := by
  rw [gaussianTradeoff_eq_cdf_of_mem_Ioo μ hα]
  exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩

/-- For any $\mu \in \mathbb{R}$ and $\alpha < 1$, `gaussianTradeoff μ α > 0`. -/
lemma gaussianTradeoff_pos_of_lt_one (μ : ℝ) {α : ℝ} (hα : α < 1) :
    0 < gaussianTradeoff μ α := by
  rcases le_or_gt α 0 with hα0 | hα0
  · rw [gaussianTradeoff_of_nonpos μ hα0]; exact zero_lt_one
  · exact (gaussianTradeoff_mem_Ioo μ ⟨hα0, hα⟩).1

/-- For any $\mu \in \mathbb{R}$ and $\alpha > 0$, `gaussianTradeoff μ α < 1`. -/
lemma gaussianTradeoff_lt_one_of_pos (μ : ℝ) {α : ℝ} (hα : 0 < α) :
    gaussianTradeoff μ α < 1 := by
  rcases le_or_gt 1 α with hα1 | hα1
  · rw [gaussianTradeoff_of_one_le μ hα1]; exact zero_lt_one
  · exact (gaussianTradeoff_mem_Ioo μ ⟨hα, hα1⟩).2

/-- Monotonicity (antitonicity) of `gaussianTradeoff` in the privacy parameter $\mu$: if
$\mu_1 \le \mu_2$, then $G_{\mu_2}(\alpha) \le G_{\mu_1}(\alpha)$ for all
$\alpha \in \mathbb{R}$. -/
lemma gaussianTradeoff_antitone_param (α : ℝ) : Antitone (fun μ ↦ gaussianTradeoff μ α) := by
  intro μ₁ μ₂ hμ
  dsimp only
  rcases le_or_gt α 0 with hα0 | hα0
  · rw [gaussianTradeoff_of_nonpos μ₁ hα0, gaussianTradeoff_of_nonpos μ₂ hα0]
  · rcases le_or_gt 1 α with hα1 | hα1
    · rw [gaussianTradeoff_of_one_le μ₁ hα1, gaussianTradeoff_of_one_le μ₂ hα1]
    · rw [gaussianTradeoff_eq_cdf_of_mem_Ioo μ₁ ⟨hα0, hα1⟩,
        gaussianTradeoff_eq_cdf_of_mem_Ioo μ₂ ⟨hα0, hα1⟩]
      exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
        (sub_le_sub_left hμ _)

/-- Strict antitonicity of `gaussianTradeoff` in the privacy parameter $\mu$ at every interior
level $\alpha \in (0, 1)$. -/
lemma gaussianTradeoff_strictAnti_param {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    StrictAnti (fun μ ↦ gaussianTradeoff μ α) := by
  intro μ₁ μ₂ hμ
  dsimp only
  rw [gaussianTradeoff_eq_cdf_of_mem_Ioo μ₁ hα, gaussianTradeoff_eq_cdf_of_mem_Ioo μ₂ hα]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (sub_lt_sub_left hμ _)

/-- For $\mu \ge 0$ and $\alpha \in [0, 1]$, `gaussianTradeoff μ α ≤ 1 - α`. -/
lemma gaussianTradeoff_le_one_sub {μ : ℝ} (hμ : 0 ≤ μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    gaussianTradeoff μ α ≤ 1 - α :=
  (gaussianTradeoff_antitone_param α hμ).trans_eq (gaussianTradeoff_zero_left hα)

/-- Antitonicity of `gaussianTradeoff μ` on all of $\mathbb{R}$. -/
lemma gaussianTradeoff_antitone (μ : ℝ) : Antitone (gaussianTradeoff μ) := by
  intro x y hxy
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [gaussianTradeoff_of_nonpos μ (hxy.trans hy0), gaussianTradeoff_of_nonpos μ hy0]
  · rcases le_or_gt x 0 with hx0 | hx0
    · rw [gaussianTradeoff_of_nonpos μ hx0]
      exact gaussianTradeoff_le_one μ y
    · rcases le_or_gt 1 x with hx1 | hx1
      · rw [gaussianTradeoff_of_one_le μ hx1, gaussianTradeoff_of_one_le μ (hx1.trans hxy)]
      · rcases le_or_gt 1 y with hy1 | hy1
        · rw [gaussianTradeoff_of_one_le μ hy1]
          exact gaussianTradeoff_nonneg μ x
        · rw [gaussianTradeoff_eq_cdf_of_mem_Ioo μ ⟨hx0, hx1⟩,
            gaussianTradeoff_eq_cdf_of_mem_Ioo μ ⟨hy0, hy1⟩]
          refine (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone ?_
          refine sub_le_sub_right ?_ μ
          exact strictMonoOn_stdNormalQuantile.monotoneOn
            ⟨sub_pos.mpr hy1, sub_lt_self 1 hy0⟩ ⟨sub_pos.mpr hx1, sub_lt_self 1 hx0⟩
            (sub_le_sub_left hxy 1)

/-- Strict antitonicity of `gaussianTradeoff μ` on $[0, 1]$. -/
lemma gaussianTradeoff_strictAntiOn (μ : ℝ) :
    StrictAntiOn (gaussianTradeoff μ) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [gaussianTradeoff_zero]
    exact gaussianTradeoff_lt_one_of_pos μ hxy
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · rw [gaussianTradeoff_one]
      exact gaussianTradeoff_pos_of_lt_one μ hxy
    · have hx1 : x < 1 := hxy.trans hy1
      have hy0 : 0 < y := hx0.trans hxy
      rw [gaussianTradeoff_eq_cdf_of_mem_Ioo μ ⟨hx0, hx1⟩,
        gaussianTradeoff_eq_cdf_of_mem_Ioo μ ⟨hy0, hy1⟩]
      refine TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero ?_
      refine sub_lt_sub_right ?_ μ
      exact strictMonoOn_stdNormalQuantile ⟨sub_pos.mpr hy1, sub_lt_self 1 hy0⟩
        ⟨sub_pos.mpr hx1, sub_lt_self 1 hx0⟩ (sub_lt_sub_left hxy 1)

/-- Involution identity: `gaussianTradeoff μ (gaussianTradeoff μ α) = α` for every
$\mu \in \mathbb{R}$ and $\alpha \in [0, 1]$. -/
@[simp, grind =] lemma gaussianTradeoff_comp_self (μ : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    gaussianTradeoff μ (gaussianTradeoff μ α) = α := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simp
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · simp
    · have hg : gaussianTradeoff μ α ∈ Ioo (0 : ℝ) 1 :=
        gaussianTradeoff_mem_Ioo μ ⟨hα0, hα1⟩
      have harg :
          stdNormalQuantile (1 - gaussianTradeoff μ α) = μ - stdNormalQuantile (1 - α) := by
        rw [gaussianTradeoff_eq_cdf_of_mem_Ioo μ ⟨hα0, hα1⟩]
        have h1sub :
            (1 : ℝ) - cdf (gaussianReal 0 1) (stdNormalQuantile (1 - α) - μ) =
              cdf (gaussianReal 0 1) (μ - stdNormalQuantile (1 - α)) := by
          rw [show μ - stdNormalQuantile (1 - α) = -(stdNormalQuantile (1 - α) - μ) by ring,
            TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
        rw [h1sub, stdNormalQuantile_cdf_gaussianReal]
      rw [gaussianTradeoff_eq_cdf_of_mem_Ioo μ hg, harg, sub_sub_cancel_left,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
        cdf_gaussianReal_stdNormalQuantile (sub_pos.mpr hα1) (sub_lt_self 1 hα0)]
      ring

/-- Symmetry of `PaperLib.InformationTheory.gaussianTradeoff`: for all $\mu \in \mathbb{R}$ and
$x, y \in [0, 1]$, $y \ge G_\mu(x) \iff x \ge G_\mu(y)$. -/
theorem gaussianTradeoff_symm_iff (μ : ℝ) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussianTradeoff μ x ≤ y ↔ gaussianTradeoff μ y ≤ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [gaussianTradeoff_comp_self μ hx] using gaussianTradeoff_antitone μ h
  · simpa only [gaussianTradeoff_comp_self μ hy] using gaussianTradeoff_antitone μ h

/-- The dual privacy profile $\delta_\mu(\varepsilon)$ corresponding to $\mu$-GDP:
$\Phi(-\varepsilon/\mu + \mu/2) - e^\varepsilon \Phi(-\varepsilon/\mu - \mu/2)$ for $\mu > 0$,
and $0$ for $\mu \le 0$. -/
noncomputable def gdpDelta (μ ε : ℝ) : ℝ :=
  if 0 < μ then
    cdf (gaussianReal 0 1) (-ε / μ + μ / 2) -
      Real.exp ε * cdf (gaussianReal 0 1) (-ε / μ - μ / 2)
  else 0

/-- Definitional unfolding of `PaperLib.InformationTheory.gdpDelta`. -/
lemma gdpDelta_def (μ ε : ℝ) :
    gdpDelta μ ε =
      if 0 < μ then
        cdf (gaussianReal 0 1) (-ε / μ + μ / 2) -
          Real.exp ε * cdf (gaussianReal 0 1) (-ε / μ - μ / 2)
      else 0 := (rfl)

/-- Pointwise evaluation of `PaperLib.InformationTheory.gdpDelta` when $\mu > 0$. -/
lemma gdpDelta_of_pos {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) :
    gdpDelta μ ε =
      cdf (gaussianReal 0 1) (-ε / μ + μ / 2) -
        Real.exp ε * cdf (gaussianReal 0 1) (-ε / μ - μ / 2) := by
  rw [gdpDelta_def, ite_eq_left hμ]

/-- Pointwise evaluation of `PaperLib.InformationTheory.gdpDelta` when $\mu \le 0$. -/
@[simp, grind =] lemma gdpDelta_of_nonpos {μ : ℝ} (hμ : μ ≤ 0) (ε : ℝ) :
    gdpDelta μ ε = 0 := by
  rw [gdpDelta_def, ite_eq_right (not_lt.mpr hμ)]

/-- At parameter $\mu = 0$, `gdpDelta 0 ε = 0`. -/
lemma gdpDelta_zero_left (ε : ℝ) : gdpDelta 0 ε = 0 :=
  gdpDelta_of_nonpos le_rfl ε

/-- Evaluation of `gdpDelta μ 0` for $\mu > 0$: $\delta_\mu(0) = 2\Phi(\mu/2) - 1$. -/
lemma gdpDelta_zero_of_pos {μ : ℝ} (hμ : 0 < μ) :
    gdpDelta μ 0 = 2 * cdf (gaussianReal 0 1) (μ / 2) - 1 := by
  rw [gdpDelta_of_pos hμ, neg_zero, zero_div, zero_add, zero_sub, Real.exp_zero, one_mul,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- For $\mu > 0$, $\delta_\mu(0) > 0$. -/
lemma gdpDelta_zero_pos {μ : ℝ} (hμ : 0 < μ) : 0 < gdpDelta μ 0 := by
  rw [gdpDelta_zero_of_pos hμ]
  have hhalf : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) (μ / 2) := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (half_pos hμ)
  linarith

private lemma gaussianPDFReal_shift_ge_exp_mul {μ : ℝ} (hμ : 0 < μ) (ε x : ℝ)
    (hx : x ≤ -ε / μ - μ / 2) :
    Real.exp ε * gaussianPDFReal 0 1 x ≤ gaussianPDFReal (-μ) 1 x := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  simp only [NNReal.coe_one, mul_one, sub_zero, sub_neg_eq_add]
  rw [← mul_assoc, mul_comm (Real.exp ε), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_add, Real.exp_le_exp]
  have hmul : μ * x ≤ -ε - μ ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_left hx hμ.le
    have hr : μ * (-ε / μ - μ / 2) = -ε - μ ^ 2 / 2 := by field_simp [hμ.ne']
    linarith [h, hr]
  linarith

private lemma gaussianPDFReal_shift_le_exp_mul {μ : ℝ} (hμ : 0 < μ) (ε x : ℝ)
    (hx : -ε / μ - μ / 2 ≤ x) :
    gaussianPDFReal (-μ) 1 x ≤ Real.exp ε * gaussianPDFReal 0 1 x := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  simp only [NNReal.coe_one, mul_one, sub_zero, sub_neg_eq_add]
  rw [← mul_assoc, mul_comm (Real.exp ε), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_add, Real.exp_le_exp]
  have hmul : -ε - μ ^ 2 / 2 ≤ μ * x := by
    have h := mul_le_mul_of_nonneg_left hx hμ.le
    have hr : μ * (-ε / μ - μ / 2) = -ε - μ ^ 2 / 2 := by field_simp [hμ.ne']
    linarith [h, hr]
  linarith

private lemma gdpDelta_eq_integral_diff {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) :
    gdpDelta μ ε = ∫ x in Iic (-ε / μ - μ / 2),
      (gaussianPDFReal (-μ) 1 x - Real.exp ε * gaussianPDFReal 0 1 x) := by
  set a := -ε / μ - μ / 2
  have ha_shift : -ε / μ + μ / 2 = a - (-μ) := by dsimp [a]; ring
  have hIic1 : ∫ x in Iic a, gaussianPDFReal (-μ) 1 x =
      cdf (gaussianReal 0 1) (-ε / μ + μ / 2) := by
    rw [TauCeti.Probability.integral_Iic_gaussianPDFReal (-μ) one_ne_zero a,
      ← TauCeti.Probability.cdf_gaussianReal_eq (-μ) one_ne_zero a,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (-μ) one_ne_zero a]
    simp [ha_shift]
  have hIic2 : ∫ x in Iic a, gaussianPDFReal 0 1 x =
      cdf (gaussianReal 0 1) (-ε / μ - μ / 2) := by
    rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero a,
      ← TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero a]
  rw [gdpDelta_of_pos hμ, integral_sub (integrable_gaussianPDFReal (-μ) 1).integrableOn
    ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _),
    integral_const_mul, hIic1, hIic2]

/-- Global nonnegativity of `PaperLib.InformationTheory.gdpDelta` for all
$\mu, \varepsilon \in \mathbb{R}$. -/
lemma gdpDelta_nonneg (μ ε : ℝ) : 0 ≤ gdpDelta μ ε := by
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [gdpDelta_of_nonpos hμ]
  · rw [gdpDelta_eq_integral_diff hμ ε]
    refine setIntegral_nonneg measurableSet_Iic fun x hx ↦ ?_
    exact sub_nonneg.mpr (gaussianPDFReal_shift_ge_exp_mul hμ ε x hx)

/-- Global upper bound `gdpDelta μ ε ≤ 1` for all $\mu, \varepsilon \in \mathbb{R}$. -/
lemma gdpDelta_le_one (μ ε : ℝ) : gdpDelta μ ε ≤ 1 := by
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [gdpDelta_of_nonpos hμ]; exact zero_le_one
  · rw [gdpDelta_of_pos hμ]
    have h1 := (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (-ε / μ + μ / 2)).le
    have h2 : 0 ≤ Real.exp ε * cdf (gaussianReal 0 1) (-ε / μ - μ / 2) :=
      mul_nonneg (Real.exp_pos ε).le
        (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le
    linarith

/-- Every value of `PaperLib.InformationTheory.gdpDelta` lies in $[0, 1]$. -/
lemma gdpDelta_mem_Icc (μ ε : ℝ) : gdpDelta μ ε ∈ Icc (0 : ℝ) 1 :=
  ⟨gdpDelta_nonneg μ ε, gdpDelta_le_one μ ε⟩

end GaussianTradeoffAndDualProfile

/-! ### Exact univariate and multivariate Gaussian tradeoff formulas -/

section GaussianTradeoffFormulas

/-- Pushing forward both probability measures along a measurable equivalence preserves
`tradeoff`. -/
lemma tradeoff_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsFiniteMeasure Q] (e : X ≃ᵐ Y) (α : ℝ) :
    tradeoff (P.map e) (Q.map e) α = tradeoff P Q α := by
  refine le_antisymm ?_ (tradeoff_le_tradeoff_map P Q e.measurable α)
  have h := tradeoff_le_tradeoff_map (P.map e) (Q.map e) e.symm.measurable α
  rwa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] at h

/-- Taking the product with a common auxiliary probability measure preserves `tradeoff`. -/
theorem tradeoff_prod_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) (ν : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsProbabilityMeasure ν] (α : ℝ) :
    tradeoff (P.prod ν) (Q.prod ν) α = tradeoff P Q α := by
  refine le_antisymm ?_ ?_
  · have h := tradeoff_le_tradeoff_map (P.prod ν) (Q.prod ν) measurable_fst α
    rwa [Measure.map_fst_prod, Measure.map_fst_prod, measure_univ, one_smul, one_smul] at h
  · let κ : X → Measure (X × Y) := fun x ↦ (Measure.dirac x).prod ν
    have hκ : Measurable κ := by
      rw [Measure.measurable_measure]
      intro s hs
      have h_eq : (fun x : X ↦ ((Measure.dirac x).prod ν) s) =
          fun x : X ↦ ν (Prod.mk x ⁻¹' s) := by
        ext x
        rw [Measure.prod_apply hs, lintegral_dirac' x (measurable_measure_prodMk_left hs)]
      rw [h_eq]
      exact measurable_measure_prodMk_left hs
    have hProb : ∀ x : X, IsProbabilityMeasure (κ x) := fun x ↦ inferInstance
    have hbind : ∀ μ : Measure X, [IsFiniteMeasure μ] → μ.bind κ = μ.prod ν := by
      intro μ _
      ext s hs
      rw [Measure.bind_apply hs hκ.aemeasurable, Measure.prod_apply hs]
      refine lintegral_congr fun x ↦ ?_
      dsimp only [κ]
      rw [Measure.prod_apply hs, lintegral_dirac' x (measurable_measure_prodMk_left hs)]
    have h := tradeoff_le_tradeoff_bind P Q hκ hProb α
    rwa [hbind P, hbind Q] at h

private lemma gaussianPDFReal_eq_mul_exp {m₀ m₁ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal m₁ v x =
      Real.exp ((m₁ - m₀) * (x - (m₀ + m₁) / 2) / (v : ℝ)) * gaussianPDFReal m₀ v x := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  rw [mul_comm (Real.exp _), mul_assoc ((√(2 * π * (v : ℝ)))⁻¹), ← Real.exp_add]
  congr 2
  field_simp [hv'.ne']
  ring

private lemma gaussian_np_pointwise_nonneg {m₀ m₁ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hm : m₀ < m₁) (c : ℝ) {ψ : ℝ → ℝ} (hψ : IsRandomizedTest ψ) (x : ℝ) :
    0 ≤ (((Set.Ioi c).indicator (1 : ℝ → ℝ) x - ψ x) *
      (gaussianPDFReal m₁ v x -
        Real.exp ((m₁ - m₀) * (c - (m₀ + m₁) / 2) / (v : ℝ)) * gaussianPDFReal m₀ v x)) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hp0 : 0 < gaussianPDFReal m₀ v x := gaussianPDFReal_pos m₀ v x hv
  set k := Real.exp ((m₁ - m₀) * (c - (m₀ + m₁) / 2) / (v : ℝ))
  have hdiff : gaussianPDFReal m₁ v x - k * gaussianPDFReal m₀ v x =
      (Real.exp ((m₁ - m₀) * (x - (m₀ + m₁) / 2) / (v : ℝ)) - k) * gaussianPDFReal m₀ v x := by
    rw [gaussianPDFReal_eq_mul_exp hv x]; ring
  rw [hdiff, ← mul_assoc]
  refine mul_nonneg ?_ hp0.le
  by_cases hcx : c < x
  · rw [Set.indicator_of_mem hcx, Pi.one_apply]
    have h1 : 0 ≤ 1 - ψ x := sub_nonneg.mpr (hψ.le_one x)
    have h2 : k ≤ Real.exp ((m₁ - m₀) * (x - (m₀ + m₁) / 2) / (v : ℝ)) := by
      dsimp only [k]
      rw [Real.exp_le_exp]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hcx.le _) (sub_pos.mpr hm).le) hv'.le
    exact mul_nonneg h1 (sub_nonneg.mpr h2)
  · rw [Set.indicator_of_notMem hcx, zero_sub]
    have h1 : -ψ x ≤ 0 := neg_nonpos.mpr (hψ.nonneg x)
    have h2 : Real.exp ((m₁ - m₀) * (x - (m₀ + m₁) / 2) / (v : ℝ)) ≤ k := by
      dsimp only [k]
      rw [Real.exp_le_exp]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (not_lt.mp hcx) _) (sub_pos.mpr hm).le) hv'.le
    exact mul_nonneg_of_nonpos_of_nonpos h1 (sub_nonpos.mpr h2)

/-- Exact Neyman–Pearson upper-threshold optimality for univariate Gaussians with $m_0 < m_1$ and
common variance $v > 0$: for $\alpha \in (0, 1)$, the indicator of
$(m_0 + \sqrt{v}\Phi^{-1}(1 - \alpha), \infty)$ is most powerful at level $\alpha$ and achieves
exact size $\alpha$. -/
lemma isMostPowerfulTest_gaussianReal_of_lt {m₀ m₁ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hm : m₀ < m₁)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let t := m₀ + √(v : ℝ) * stdNormalQuantile (1 - α)
    let φ := (Set.Ioi t).indicator (1 : ℝ → ℝ)
    IsMostPowerfulTest (gaussianReal m₀ v) (gaussianReal m₁ v) α φ ∧
      testPower φ (gaussianReal m₀ v) = α ∧
      1 - testPower φ (gaussianReal m₁ v) = gaussianTradeoff ((m₁ - m₀) / √(v : ℝ)) α := by
  intro t φ
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv'
  have hφ : IsRandomizedTest φ := isRandomizedTest_indicator_one measurableSet_Ioi
  have hpow0 : testPower φ (gaussianReal m₀ v) = α := by
    rw [testPower_indicator_one measurableSet_Ioi,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m₀ hv t]
    have harg : (m₀ - t) / √(v : ℝ) = -stdNormalQuantile (1 - α) := by
      dsimp only [t]; field_simp [hsqrt.ne']; ring
    rw [harg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      cdf_gaussianReal_stdNormalQuantile (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)]
    ring
  have hpow1 : 1 - testPower φ (gaussianReal m₁ v) =
      gaussianTradeoff ((m₁ - m₀) / √(v : ℝ)) α := by
    rw [testPower_indicator_one measurableSet_Ioi,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m₁ hv t,
      ← TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      gaussianTradeoff_eq_cdf_of_mem_Ioo _ hα]
    congr 1
    dsimp only [t]
    field_simp [hsqrt.ne']
    ring
  refine ⟨isMostPowerfulTest_iff.mpr ⟨hφ, hpow0.le, fun ψ hψ hψ0 ↦ ?_⟩, hpow0, hpow1⟩
  set k := Real.exp ((m₁ - m₀) * (t - (m₀ + m₁) / 2) / (v : ℝ))
  have hk : 0 ≤ k := (Real.exp_pos _).le
  have hgap : (testPower φ (gaussianReal m₁ v) - testPower ψ (gaussianReal m₁ v)) -
      k * (testPower φ (gaussianReal m₀ v) - testPower ψ (gaussianReal m₀ v)) =
      ∫ x, (φ x - ψ x) * (gaussianPDFReal m₁ v x - k * gaussianPDFReal m₀ v x) := by
    have hmul : ∀ m : ℝ, ∀ f : ℝ → ℝ, IsRandomizedTest f →
        testPower f (gaussianReal m v) = ∫ x, f x * gaussianPDFReal m v x := by
      intro m f hf
      rw [testPower_def, integral_gaussianReal_eq_integral_smul hv]
      congr 1 with x
      rw [smul_eq_mul, mul_comm]
    have hint_f : ∀ m : ℝ, ∀ f : ℝ → ℝ, IsRandomizedTest f →
        Integrable (fun x ↦ f x * gaussianPDFReal m v x) := fun m f hf ↦ by
      refine (integrable_gaussianPDFReal m v).bdd_mul (c := 1) hf.measurable.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hf.nonneg x], hf.le_one x⟩
    have h1 := integral_sub (hint_f m₁ φ hφ) (hint_f m₁ ψ hψ)
    have h0 := integral_sub (hint_f m₀ φ hφ) (hint_f m₀ ψ hψ)
    have h0k : ∫ x, k * (φ x * gaussianPDFReal m₀ v x - ψ x * gaussianPDFReal m₀ v x) =
        k * ∫ x, (φ x * gaussianPDFReal m₀ v x - ψ x * gaussianPDFReal m₀ v x) :=
      integral_const_mul k _
    have hsub := integral_sub ((hint_f m₁ φ hφ).sub (hint_f m₁ ψ hψ))
      (((hint_f m₀ φ hφ).sub (hint_f m₀ ψ hψ)).const_mul k)
    dsimp only [Pi.sub_apply] at h1 h0 hsub
    rw [hmul m₁ φ hφ, hmul m₁ ψ hψ, hmul m₀ φ hφ, hmul m₀ ψ hψ, ← h1, ← h0, ← h0k, ← hsub]
    congr 1 with x
    ring
  have hnonneg : 0 ≤ ∫ x, (φ x - ψ x) *
      (gaussianPDFReal m₁ v x - k * gaussianPDFReal m₀ v x) :=
    integral_nonneg (gaussian_np_pointwise_nonneg hv hm t hψ)
  linarith [hgap, mul_nonneg hk (sub_nonneg.mpr (hψ0.trans_eq hpow0.symm))]

/-- **Exact univariate equal-variance Gaussian tradeoff formula**: for any means
$m_0, m_1 \in \mathbb{R}$, nonzero variance $v \neq 0$, and $\alpha \in [0, 1]$,
$$T\bigl(\mathcal{N}(m_0, v), \mathcal{N}(m_1, v)\bigr)(\alpha)
  = G_{|m_1 - m_0| / \sqrt{v}}(\alpha).$$ -/
theorem tradeoff_gaussianReal_same_var (m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeoff (gaussianReal m₀ v) (gaussianReal m₁ v) α =
      gaussianTradeoff (|m₁ - m₀| / √(v : ℝ)) α := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [gaussianTradeoff_zero, tradeoff_zero_eq_one_iff]
    exact (gaussianReal_absolutelyContinuous m₁ hv).trans
      (gaussianReal_absolutelyContinuous' m₀ hv)
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · rw [gaussianTradeoff_one, tradeoff_one]
    · have hIoo : α ∈ Ioo (0 : ℝ) 1 := ⟨hα0, hα1⟩
      rcases lt_trichotomy m₀ m₁ with hm | rfl | hm
      · obtain ⟨hmp, _, hval⟩ := isMostPowerfulTest_gaussianReal_of_lt hv hm hIoo
        rw [tradeoff_eq_one_sub_testPower_of_isMostPowerfulTest hmp, hval,
          abs_of_pos (sub_pos.mpr hm)]
      · rw [tradeoff_self _ hα, sub_self, abs_zero, zero_div, gaussianTradeoff_zero_left hα]
      · let eNeg : ℝ ≃ᵐ ℝ := (Homeomorph.neg ℝ).toMeasurableEquiv
        have hmap : ∀ m : ℝ, (gaussianReal m v).map eNeg = gaussianReal (-m) v := fun m ↦
          gaussianReal_map_neg (μ := m) (v := v)
        rw [← tradeoff_map_measurableEquiv (gaussianReal m₀ v) (gaussianReal m₁ v) eNeg α,
          hmap m₀, hmap m₁]
        obtain ⟨hmp, _, hval⟩ := isMostPowerfulTest_gaussianReal_of_lt hv (neg_lt_neg hm) hIoo
        rw [tradeoff_eq_one_sub_testPower_of_isMostPowerfulTest hmp, hval]
        have habs : -m₁ - -m₀ = |m₁ - m₀| := by
          rw [abs_of_neg (sub_neg.mpr hm)]; ring
        rw [habs]

/-- **Exact standard univariate Gaussian tradeoff formula**: for every $\mu \in \mathbb{R}$ and
$\alpha \in [0, 1]$, $T(\mathcal{N}(0, 1), \mathcal{N}(\mu, 1))(\alpha) = G_{|\mu|}(\alpha)$. -/
theorem tradeoff_gaussianReal_zero_one (μ : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeoff (gaussianReal 0 1) (gaussianReal μ 1) α = gaussianTradeoff |μ| α := by
  simpa using tradeoff_gaussianReal_same_var 0 μ one_ne_zero hα

/-- Characterization of `PaperLib.InformationTheory.IsTradeoffFunction` transport under agreement on
$[0, 1]$. -/
private lemma isTradeoffFunction_congr {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1))
    (hf : IsTradeoffFunction f) : IsTradeoffFunction g := by
  refine isTradeoffFunction_iff.mpr ⟨hf.convexOn.congr hfg, ?_, hf.continuousOn.congr hfg.symm, ?_⟩
  · intro x hx y hy hxy
    rw [← hfg hx, ← hfg hy]
    exact hf.antitoneOn hx hy hxy
  · intro α hα
    rw [← hfg hα]
    exact ⟨hf.nonneg hα, hf.le_one_sub hα⟩

/-- For every $\mu \ge 0$, `gaussianTradeoff μ` satisfies
`PaperLib.InformationTheory.IsTradeoffFunction`. -/
theorem isTradeoffFunction_gaussianTradeoff {μ : ℝ} (hμ : 0 ≤ μ) :
    IsTradeoffFunction (gaussianTradeoff μ) := by
  refine isTradeoffFunction_congr (f := tradeoff (gaussianReal 0 1) (gaussianReal μ 1))
    (fun α hα ↦ ?_) (isTradeoffFunction_tradeoff (gaussianReal 0 1) (gaussianReal μ 1))
  rw [tradeoff_gaussianReal_zero_one μ hα, abs_of_nonneg hμ]

private lemma stdGaussian_map_inner_prod_orthogonal {ι : Type*} [Fintype ι]
    (w : EuclideanSpace ℝ ι) (hw : ‖w‖ = 1) :
    let K := Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ ι))
    let ν : Measure Kᗮ := (stdGaussian (EuclideanSpace ℝ ι)).map Kᗮ.orthogonalProjectionOnto
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ (⟪w, x⟫, Kᗮ.orthogonalProjectionOnto x)) =
      (gaussianReal 0 1).prod ν := by
  classical
  intro K ν
  let fam : Bool → Submodule ℝ (EuclideanSpace ℝ ι) := fun b ↦ if b then K else Kᗮ
  have hfam : Pairwise fun b₁ b₂ ↦ fam b₁ ⟂ fam b₂ := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ hne
    · exact absurd rfl hne
    · simp only [fam, ↓reduceIte]
      exact K.isOrtho_orthogonal_left
    · simp only [fam, ↓reduceIte]
      exact K.isOrtho_orthogonal_right
    · exact absurd rfl hne
  have hind_fam := TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian fam hfam
  have hind_proj : IndepFun (fun x : EuclideanSpace ℝ ι ↦ (fam true).orthogonalProjectionOnto x)
      (fun x : EuclideanSpace ℝ ι ↦ (fam false).orthogonalProjectionOnto x)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    hind_fam.indepFun (show true ≠ false by decide)
  have hind_K : IndepFun (fun x : EuclideanSpace ℝ ι ↦ K.orthogonalProjectionOnto x)
      (fun x : EuclideanSpace ℝ ι ↦ Kᗮ.orthogonalProjectionOnto x)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    simpa [fam] using hind_proj
  have hinner_eq : (fun x : EuclideanSpace ℝ ι ↦ ⟪w, x⟫) =
      (fun u : K ↦ ⟪w, (u : EuclideanSpace ℝ ι)⟫) ∘
        (fun x : EuclideanSpace ℝ ι ↦ K.orthogonalProjectionOnto x) := by
    ext x
    have hwK : w ∈ K := Submodule.subset_span (Set.mem_singleton w)
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨w, hwK⟩ x).symm
  have hind : IndepFun (fun x : EuclideanSpace ℝ ι ↦ ⟪w, x⟫)
      (fun x : EuclideanSpace ℝ ι ↦ Kᗮ.orthogonalProjectionOnto x)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [hinner_eq]
    exact hind_K.comp (by fun_prop) measurable_id
  have hmap_inner : (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ ⟪w, x⟫) =
      gaussianReal 0 1 := by
    change (stdGaussian (EuclideanSpace ℝ ι)).map (innerSL ℝ w) = gaussianReal 0 1
    have hL := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ ι)) (innerSL ℝ w)
    have hm : (stdGaussian (EuclideanSpace ℝ ι))[innerSL ℝ w] = 0 :=
      integral_strongDual_stdGaussian (innerSL ℝ w)
    have hv : Var[innerSL ℝ w; stdGaussian (EuclideanSpace ℝ ι)] = 1 := by
      rw [variance_dual_stdGaussian, innerSL_apply_norm, hw, one_pow]
    rw [hL, hm, hv, Real.toNNReal_one]
  rw [hind.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), hmap_inner]

private lemma tradeoff_multivariateGaussian_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u₀ u₁ : EuclideanSpace ℝ ι) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeoff (multivariateGaussian u₀ (1 : Matrix ι ι ℝ))
      (multivariateGaussian u₁ (1 : Matrix ι ι ℝ)) α =
      gaussianTradeoff ‖u₁ - u₀‖ α := by
  by_cases hu : u₁ = u₀
  · subst hu
    rw [tradeoff_self _ hα, sub_self, norm_zero, gaussianTradeoff_zero_left hα]
  · set μ := ‖u₁ - u₀‖
    have hμ : 0 < μ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
    set w : EuclideanSpace ℝ ι := μ⁻¹ • (u₁ - u₀)
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), inv_mul_cancel₀ hμ.ne']
    have hu_eq : u₁ - u₀ = μ • w := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
    let eShift : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι :=
      (Homeomorph.subRight u₀).toMeasurableEquiv
    have hshift₀ : (multivariateGaussian u₀ (1 : Matrix ι ι ℝ)).map eShift =
        stdGaussian (EuclideanSpace ℝ ι) := by
      have hfun : (eShift : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
          fun x ↦ (1 : Matrix ι ι ℝ).toEuclideanLin x + (-u₀) := by
        ext x i; simp [eShift, sub_eq_add_neg]
      rw [hfun,
        TauCeti.Probability.map_affine_multivariateGaussian u₀ Matrix.PosSemidef.one 1 (-u₀)]
      simp [multivariateGaussian_zero_one]
    have hshift₁ : (multivariateGaussian u₁ (1 : Matrix ι ι ℝ)).map eShift =
        (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ x + μ • w) := by
      have hfun : (eShift : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
          fun x ↦ (1 : Matrix ι ι ℝ).toEuclideanLin x + (-u₀) := by
        ext x i; simp [eShift, sub_eq_add_neg]
      have hfun2 : (fun x : EuclideanSpace ℝ ι ↦ x + μ • w) =
          fun x ↦ (1 : Matrix ι ι ℝ).toEuclideanLin x + μ • w := by
        ext x i; simp
      rw [hfun,
        TauCeti.Probability.map_affine_multivariateGaussian u₁ Matrix.PosSemidef.one 1 (-u₀),
        ← multivariateGaussian_zero_one, hfun2,
        TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one 1 (μ • w)]
      simp [← hu_eq, sub_eq_add_neg, add_comm]
    let K := Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ ι))
    let ψ : EuclideanSpace ℝ ι → ℝ × Kᗮ := fun x ↦ (⟪w, x⟫, Kᗮ.orthogonalProjectionOnto x)
    let ψInv : ℝ × Kᗮ → EuclideanSpace ℝ ι := fun p ↦ p.1 • w + (p.2 : EuclideanSpace ℝ ι)
    have hψ_cont : Continuous ψ :=
      (continuous_inner.comp (continuous_const.prodMk continuous_id)).prodMk
        Kᗮ.orthogonalProjectionOnto.continuous
    have hψInv_cont : Continuous ψInv :=
      ((continuous_fst.smul continuous_const).add (continuous_subtypeVal.comp continuous_snd))
    have hleft : Function.LeftInverse ψInv ψ := fun x ↦ by
      have hww : ⟪w, w⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hw, one_pow]
      have hmem : x - ⟪w, x⟫ • w ∈ Kᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u huK
        rw [Submodule.mem_span_singleton] at huK
        rcases huK with ⟨c, rfl⟩
        simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right, hww, mul_one,
          mul_comm c ⟪w, x⟫, sub_self]
      have hproj : Kᗮ.orthogonalProjectionOnto x = ⟨x - ⟪w, x⟫ • w, hmem⟩ := by
        have h1 : x = ⟪w, x⟫ • w + (x - ⟪w, x⟫ • w) := by abel
        nth_rewrite 1 [h1]
        rw [map_add, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
          (K.smul_mem ⟪w, x⟫ (Submodule.subset_span (Set.mem_singleton w))), zero_add,
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩]
      change ⟪w, x⟫ • w + (Kᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ ι) = x
      rw [hproj]
      simp
    have hright : Function.RightInverse ψInv ψ := fun ⟨t, z⟩ ↦ by
      have hzw : ⟪w, (z : EuclideanSpace ℝ ι)⟫ = 0 :=
        z.property w (Submodule.subset_span (Set.mem_singleton w))
      have h1 : ⟪w, t • w + (z : EuclideanSpace ℝ ι)⟫ = t := by
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one,
          hzw, add_zero]
      have h2 : Kᗮ.orthogonalProjectionOnto (t • w + (z : EuclideanSpace ℝ ι)) = z := by
        rw [map_add, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
          (K.smul_mem t (Submodule.subset_span (Set.mem_singleton w))), zero_add,
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z]
      exact Prod.ext h1 h2
    let hSplitHomeo : EuclideanSpace ℝ ι ≃ₜ ℝ × Kᗮ :=
      { toFun := ψ
        invFun := ψInv
        left_inv := hleft
        right_inv := hright
        continuous_toFun := hψ_cont
        continuous_invFun := hψInv_cont }
    let eSplit : EuclideanSpace ℝ ι ≃ᵐ ℝ × Kᗮ := hSplitHomeo.toMeasurableEquiv
    let ν : Measure Kᗮ := (stdGaussian (EuclideanSpace ℝ ι)).map Kᗮ.orthogonalProjectionOnto
    have _ : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have hstd : (stdGaussian (EuclideanSpace ℝ ι)).map eSplit = (gaussianReal 0 1).prod ν := by
      change (stdGaussian (EuclideanSpace ℝ ι)).map ψ = (gaussianReal 0 1).prod ν
      exact stdGaussian_map_inner_prod_orthogonal w hw
    have hshift_split :
        ((stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ x + μ • w)).map eSplit =
          (gaussianReal μ 1).prod ν := by
      have hcomp : (eSplit : EuclideanSpace ℝ ι → ℝ × Kᗮ) ∘ (fun x ↦ x + μ • w) =
          (fun p : ℝ × Kᗮ ↦ (p.1 + μ, p.2)) ∘ (eSplit : EuclideanSpace ℝ ι → ℝ × Kᗮ) := by
        refine funext fun x ↦ Prod.ext ?_ ?_
        · change ⟪w, x + μ • w⟫ = ⟪w, x⟫ + μ
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
        · change Kᗮ.orthogonalProjectionOnto (x + μ • w) = Kᗮ.orthogonalProjectionOnto x
          rw [map_add, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
            (K.smul_mem μ (Submodule.subset_span (Set.mem_singleton w))), add_zero]
      have hprod_map : (fun p : ℝ × Kᗮ ↦ (p.1 + μ, p.2)) = Prod.map (· + μ) id := rfl
      rw [Measure.map_map (by fun_prop) (by fun_prop), hcomp,
        ← Measure.map_map (by fun_prop) (by fun_prop), hstd, hprod_map,
        ← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
        gaussianReal_map_add_const μ, zero_add, Measure.map_id]
    rw [← tradeoff_map_measurableEquiv (multivariateGaussian u₀ (1 : Matrix ι ι ℝ))
        (multivariateGaussian u₁ (1 : Matrix ι ι ℝ)) eShift α, hshift₀, hshift₁,
      ← tradeoff_map_measurableEquiv _ _ eSplit α, hstd, hshift_split,
      tradeoff_prod_right (gaussianReal 0 1) (gaussianReal μ 1) ν α,
      tradeoff_gaussianReal_zero_one μ hα, abs_of_pos hμ]

/-- **Exact multivariate equal-covariance Gaussian tradeoff formula**: for any finite index type
`ι`, mean vectors `m₀, m₁ : EuclideanSpace ℝ ι`, positive-definite covariance matrix
`S : Matrix ι ι ℝ` (`S.PosDef`), and significance level `α ∈ [0, 1]`,
$$T\bigl(\mathcal{N}(m_0, S), \mathcal{N}(m_1, S)\bigr)(\alpha)
  = G_{\sqrt{\langle m_1 - m_0, S^{-1}(m_1 - m_0) \rangle}}(\alpha).$$ -/
theorem tradeoff_multivariateGaussian_same_cov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ m₁ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeoff (multivariateGaussian m₀ S) (multivariateGaussian m₁ S) α =
      gaussianTradeoff (√⟪m₁ - m₀, S⁻¹.toEuclideanLin (m₁ - m₀)⟫) α := by
  obtain ⟨C, hC⟩ := hS.exists_generalLinearGroup_mul_transpose_eq
  let L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    (C : Matrix ι ι ℝ).toEuclideanCLE C.det_ne_zero
  let eL : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι := L.toHomeomorph.toMeasurableEquiv
  have hmap : ∀ m : EuclideanSpace ℝ ι,
      (multivariateGaussian (L.symm m) (1 : Matrix ι ι ℝ)).map eL =
        multivariateGaussian m S := fun m ↦ by
    have hfun : (eL : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
        fun x ↦ (C : Matrix ι ι ℝ).toEuclideanLin x + 0 := by
      ext x i
      simp [eL, L, Matrix.toEuclideanCLE_apply]
    have hLm : (C : Matrix ι ι ℝ).toEuclideanLin (L.symm m) + 0 = m := by
      rw [add_zero, ← Matrix.toEuclideanCLE_apply (C : Matrix ι ι ℝ) C.det_ne_zero]
      exact L.apply_symm_apply m
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian
      (L.symm m) Matrix.PosSemidef.one (C : Matrix ι ι ℝ) 0, Matrix.mul_one, hC, hLm]
  rw [← hmap m₀, ← hmap m₁, tradeoff_map_measurableEquiv _ _ eL α,
    tradeoff_multivariateGaussian_one (L.symm m₀) (L.symm m₁) hα]
  congr 2
  have hnorm : ‖L.symm m₁ - L.symm m₀‖ ^ 2 = ⟪m₁ - m₀, S⁻¹.toEuclideanLin (m₁ - m₀)⟫ := by
    rw [← map_sub, ← real_inner_self_eq_norm_sq]
    have hsymm : L.symm (m₁ - m₀) = (C : Matrix ι ι ℝ)⁻¹.toEuclideanLin (m₁ - m₀) :=
      Matrix.toEuclideanCLE_symm_apply (C : Matrix ι ι ℝ) C.det_ne_zero (m₁ - m₀)
    have hconj : ((C : Matrix ι ι ℝ)⁻¹).conjTranspose * 1 * (C : Matrix ι ι ℝ)⁻¹ = S⁻¹ := by
      rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_nonsing_inv, ← Matrix.mul_inv_rev, hC]
    rw [hsymm, ← hconj, ← Matrix.inner_toEuclideanLin_toEuclideanLin (C : Matrix ι ι ℝ)⁻¹ 1]
    simp
  rw [← Real.sqrt_sq (norm_nonneg _), hnorm]

/-- **Isotropic multivariate Gaussian tradeoff formula**: for any finite index type `ι`, mean
vectors `m₀, m₁ : EuclideanSpace ℝ ι`, positive scale `σ > 0`, and significance level
`α ∈ [0, 1]`,
$$T\bigl(\mathcal{N}(m_0, \sigma^2 I), \mathcal{N}(m_1, \sigma^2 I)\bigr)(\alpha)
  = G_{\|m_1 - m_0\| / \sigma}(\alpha).$$ -/
theorem tradeoff_multivariateGaussian_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ m₁ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeoff (multivariateGaussian m₀ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian m₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) α =
      gaussianTradeoff (‖m₁ - m₀‖ / σ) α := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hpos : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hσ2
  have hinv : ((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ2.ne', Matrix.mul_one, one_smul]
  rw [tradeoff_multivariateGaussian_same_cov m₀ m₁ hpos hα, hinv]
  congr 1
  have hlin : ((σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin (m₁ - m₀) =
      (σ ^ 2)⁻¹ • (m₁ - m₀) := by
    ext i
    simp [Matrix.toEuclideanLin]
  rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq, Real.sqrt_mul (inv_nonneg.mpr hσ2.le),
    Real.sqrt_inv, Real.sqrt_sq hσ.le, Real.sqrt_sq (norm_nonneg _), inv_mul_eq_div]

end GaussianTradeoffFormulas

/-! ### Dual equivalence with $(\varepsilon, \delta)$-differential privacy -/

section DualPrivacyEquivalence

private lemma testPower_le_exp_mul_add_of_isApproxIndistinguishable {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε δ : ℝ}
    (h : IsApproxIndistinguishable ε δ P Q) {φ : Y → ℝ} (hφ : IsRandomizedTest φ) :
    testPower φ Q ≤ Real.exp ε * testPower φ P + δ := by
  have hiQ : Integrable φ Q := hφ.integrable Q
  have hiP : Integrable φ P := hφ.integrable P
  have hnnQ : 0 ≤ᵐ[Q] φ := ae_of_all Q hφ.nonneg
  have hnnP : 0 ≤ᵐ[P] φ := ae_of_all P hφ.nonneg
  have hbdQ : φ ≤ᵐ[Q] fun _ ↦ (1 : ℝ) := ae_of_all Q hφ.le_one
  have hbdP : φ ≤ᵐ[P] fun _ ↦ (1 : ℝ) := ae_of_all P hφ.le_one
  rw [testPower_def, testPower_def,
    hiQ.integral_eq_integral_Ioc_meas_le hnnQ hbdQ,
    hiP.integral_eq_integral_Ioc_meas_le hnnP hbdP]
  have hfQ : Integrable (fun t : ℝ ↦ Q.real {a | t ≤ φ a}) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun t ↦ ?_)
    · exact (Antitone.measurable
        (fun s t hst ↦ measureReal_mono fun a ha ↦ hst.trans ha)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hfP : Integrable (fun t : ℝ ↦ P.real {a | t ≤ φ a}) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun t ↦ ?_)
    · exact (Antitone.measurable
        (fun s t hst ↦ measureReal_mono fun a ha ↦ hst.trans ha)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1,
      Q.real {a | t ≤ φ a} ≤ Real.exp ε * P.real {a | t ≤ φ a} + δ := fun t _ ↦ by
    have hm : MeasurableSet {a : Y | t ≤ φ a} := measurableSet_le measurable_const hφ.measurable
    exact (h.approxIndistinguishableReal hm).2
  have hmono := setIntegral_mono_on hfQ ((hfP.const_mul (Real.exp ε)).add (integrable_const δ))
    measurableSet_Ioc hpt
  dsimp only [Pi.add_apply] at hmono
  have hrhs : ∫ t in Ioc (0 : ℝ) 1, (Real.exp ε * P.real {a | t ≤ φ a} + δ) =
      Real.exp ε * (∫ t in Ioc (0 : ℝ) 1, P.real {a | t ≤ φ a}) + δ := by
    rw [integral_add (hfP.const_mul (Real.exp ε)) (integrable_const δ), integral_const_mul,
      setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, smul_eq_mul, one_mul]
  linarith [hmono, hrhs]

/-- **Supporting-line characterization of $(\varepsilon, \delta)$-indistinguishability**: for any
probability measures $P, Q$ and real parameters $\varepsilon, \delta \in \mathbb{R}$,
$P \approx_{\varepsilon, \delta} Q$ holds if and only if
$T(P, Q)(\alpha) \ge 1 - \delta - e^\varepsilon \alpha$ and
$T(Q, P)(\alpha) \ge 1 - \delta - e^\varepsilon \alpha$ for all $\alpha \in [0, 1]$. -/
theorem isApproxIndistinguishable_iff_tradeoff_ge {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε δ : ℝ) :
    IsApproxIndistinguishable ε δ P Q ↔
      ∀ α ∈ Icc (0 : ℝ) 1,
        1 - δ - Real.exp ε * α ≤ tradeoff P Q α ∧
          1 - δ - Real.exp ε * α ≤ tradeoff Q P α := by
  refine ⟨fun h α hα ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · rw [tradeoff_def]
    refine le_csInf ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα.1⟩,
        by simp⟩ ?_
    rintro _ ⟨φ, ⟨hφ, hφP⟩, rfl⟩
    have hpow := testPower_le_exp_mul_add_of_isApproxIndistinguishable h hφ
    have hexp : Real.exp ε * testPower φ P ≤ Real.exp ε * α :=
      mul_le_mul_of_nonneg_left hφP (Real.exp_pos ε).le
    linarith
  · rw [tradeoff_def]
    refine le_csInf ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα.1⟩,
        by simp⟩ ?_
    rintro _ ⟨φ, ⟨hφ, hφQ⟩, rfl⟩
    have hpow := testPower_le_exp_mul_add_of_isApproxIndistinguishable h.symm hφ
    have hexp : Real.exp ε * testPower φ Q ≤ Real.exp ε * α :=
      mul_le_mul_of_nonneg_left hφQ (Real.exp_pos ε).le
    linarith
  · rw [isApproxIndistinguishable_iff_forall]
    intro E hE
    rw [approxIndistinguishableReal_iff]
    let φ : Y → ℝ := E.indicator 1
    have hφ : IsRandomizedTest φ := isRandomizedTest_indicator_one hE
    refine ⟨?_, ?_⟩
    · have hQ : Q.real E ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
      have htr := (h (Q.real E) hQ).2
      have hle := tradeoff_le_one_sub_testPower Q P hφ
        (by rw [testPower_indicator_one hE])
      rw [testPower_indicator_one hE] at hle
      linarith
    · have hP : P.real E ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
      have htr := (h (P.real E) hP).1
      have hle := tradeoff_le_one_sub_testPower P Q hφ
        (by rw [testPower_indicator_one hE])
      rw [testPower_indicator_one hE] at hle
      linarith

/-- **Conjugate-slope supporting-line bound**: whenever $P \approx_{\varepsilon, \delta} Q$, one
also has $T(P, Q)(\alpha) \ge e^{-\varepsilon}(1 - \delta - \alpha)$ for all $\alpha \in [0, 1]$. -/
theorem IsApproxIndistinguishable.tradeoff_ge_conj {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε δ : ℝ}
    (h : IsApproxIndistinguishable ε δ P Q) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    Real.exp (-ε) * (1 - δ - α) ≤ tradeoff P Q α := by
  rw [tradeoff_def]
  refine le_csInf ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα.1⟩,
      by simp⟩ ?_
  rintro _ ⟨φ, ⟨hφ, hφP⟩, rfl⟩
  let ψ : Y → ℝ := fun y ↦ 1 - φ y
  have hψ : IsRandomizedTest ψ := isRandomizedTest_iff.mpr
    ⟨measurable_const.sub hφ.measurable,
      fun y ↦ ⟨sub_nonneg.mpr (hφ.le_one y), by linarith [hφ.nonneg y]⟩⟩
  have hpowP : testPower ψ P = 1 - testPower φ P := by
    rw [testPower_def, testPower_def, integral_sub (integrable_const 1) (hφ.integrable P),
      integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hpowQ : testPower ψ Q = 1 - testPower φ Q := by
    rw [testPower_def, testPower_def, integral_sub (integrable_const 1) (hφ.integrable Q),
      integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hind := testPower_le_exp_mul_add_of_isApproxIndistinguishable h.symm hψ
  rw [hpowP, hpowQ] at hind
  have h1 : 1 - δ - α ≤ Real.exp ε * (1 - testPower φ Q) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-ε)).le
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2

/-- **Wasserman–Zhou / Dong–Roth–Su tradeoff characterization of
$(\varepsilon, \delta)$-indistinguishability**: probability measures $P, Q$ satisfy
$P \approx_{\varepsilon, \delta} Q$ if and only if
`approxDPTradeoff ε δ α ≤ tradeoff P Q α` for all $\alpha \in [0, 1]$. -/
theorem isApproxIndistinguishable_iff_approxDPTradeoff_le {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε δ : ℝ) :
    IsApproxIndistinguishable ε δ P Q ↔
      ∀ α ∈ Icc (0 : ℝ) 1, approxDPTradeoff ε δ α ≤ tradeoff P Q α := by
  refine ⟨fun hPQ α hα ↦ ?_, fun hT ↦ ?_⟩
  · have h1 := ((isApproxIndistinguishable_iff_tradeoff_ge P Q ε δ).mp hPQ α hα).1
    have h2 := IsApproxIndistinguishable.tradeoff_ge_conj hPQ hα
    rw [approxDPTradeoff_apply]
    exact max_le (tradeoff_nonneg P Q α) (max_le h1 h2)
  · rw [isApproxIndistinguishable_iff_forall]
    intro E hE
    rw [approxIndistinguishableReal_iff]
    have hPE : P.real E ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have hPEc : P.real Eᶜ ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have hT_E : tradeoff P Q (P.real E) ≤ 1 - Q.real E := by
      simpa [testPower_indicator_one hE] using
        tradeoff_le_one_sub_testPower P Q (isRandomizedTest_indicator_one hE)
          (by rw [testPower_indicator_one hE])
    have hT_Ec : tradeoff P Q (P.real Eᶜ) ≤ 1 - Q.real Eᶜ := by
      simpa [testPower_indicator_one hE.compl] using
        tradeoff_le_one_sub_testPower P Q (isRandomizedTest_indicator_one hE.compl)
          (by rw [testPower_indicator_one hE.compl])
    have hEc := hT _ hPEc
    rw [approxDPTradeoff_apply] at hEc
    have hleft : Real.exp (-ε) * (1 - δ - P.real Eᶜ) ≤ 1 - Q.real Eᶜ :=
      ((le_max_right _ _).trans (le_max_right 0 _)).trans (hEc.trans hT_Ec)
    rw [probReal_compl_eq_one_sub hE, probReal_compl_eq_one_sub hE,
      Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos ε)] at hleft
    have hE' := hT _ hPE
    rw [approxDPTradeoff_apply] at hE'
    have hright : 1 - δ - Real.exp ε * P.real E ≤ 1 - Q.real E :=
      ((le_max_left _ _).trans (le_max_right 0 _)).trans (hE'.trans hT_E)
    exact ⟨by linarith, by linarith⟩

private lemma one_sub_gaussianTradeoff_sub_le_gdpDelta {μ : ℝ} (hμ : 0 < μ) {ε : ℝ}
    (hε : 0 ≤ ε) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    1 - gaussianTradeoff μ α - Real.exp ε * α ≤ gdpDelta μ ε := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [gaussianTradeoff_zero, sub_self, mul_zero, sub_zero]
    exact gdpDelta_nonneg μ ε
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · rw [gaussianTradeoff_one, sub_zero, mul_one]
      have h1 : 1 - Real.exp ε ≤ 0 := sub_nonpos.mpr (Real.one_le_exp hε)
      exact h1.trans (gdpDelta_nonneg μ ε)
    · set a := -ε / μ - μ / 2
      set s := -stdNormalQuantile (1 - α)
      let g : ℝ → ℝ := fun x ↦ gaussianPDFReal (-μ) 1 x - Real.exp ε * gaussianPDFReal 0 1 x
      have hg_int : Integrable g :=
        (integrable_gaussianPDFReal (-μ) 1).sub ((integrable_gaussianPDFReal 0 1).const_mul _)
      have hIic_s : ∫ x in Iic s, g x = 1 - gaussianTradeoff μ α - Real.exp ε * α := by
        have hI1 : ∫ x in Iic s, gaussianPDFReal (-μ) 1 x = 1 - gaussianTradeoff μ α := by
          rw [TauCeti.Probability.integral_Iic_gaussianPDFReal (-μ) one_ne_zero s,
            ← TauCeti.Probability.cdf_gaussianReal_eq (-μ) one_ne_zero s,
            TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (-μ) one_ne_zero s,
            NNReal.coe_one, Real.sqrt_one, div_one, sub_neg_eq_add,
            show s + μ = -(stdNormalQuantile (1 - α) - μ) by dsimp [s]; ring,
            TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
            gaussianTradeoff_eq_cdf_of_mem_Ioo μ ⟨hα0, hα1⟩]
        have hI2 : ∫ x in Iic s, gaussianPDFReal 0 1 x = α := by
          rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero s,
            ← TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero s,
            TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 one_ne_zero s]
          simp only [NNReal.coe_one, Real.sqrt_one, sub_zero, div_one, s,
            TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
            cdf_gaussianReal_stdNormalQuantile (sub_pos.mpr hα1) (sub_lt_self 1 hα0)]
          ring
        rw [integral_sub (integrable_gaussianPDFReal (-μ) 1).integrableOn
          ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _),
          integral_const_mul, hI1, hI2]
      have hIic_a : ∫ x in Iic a, g x = gdpDelta μ ε :=
        (gdpDelta_eq_integral_diff hμ ε).symm
      rw [← hIic_s, ← hIic_a]
      rcases le_total s a with hsa | has
      · have hunion : Iic s ∪ Ioc s a = Iic a := Iic_union_Ioc_eq_Iic hsa
        have hdisj : Disjoint (Iic s) (Ioc s a) := Iic_disjoint_Ioc le_rfl
        have hsplit : ∫ x in Iic a, g x = (∫ x in Iic s, g x) + ∫ x in Ioc s a, g x := by
          rw [← hunion]
          exact setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn
        have hpos : 0 ≤ ∫ x in Ioc s a, g x :=
          setIntegral_nonneg measurableSet_Ioc fun x hx ↦
            sub_nonneg.mpr (gaussianPDFReal_shift_ge_exp_mul hμ ε x hx.2)
        linarith
      · have hunion : Iic a ∪ Ioc a s = Iic s := Iic_union_Ioc_eq_Iic has
        have hdisj : Disjoint (Iic a) (Ioc a s) := Iic_disjoint_Ioc le_rfl
        have hsplit : ∫ x in Iic s, g x = (∫ x in Iic a, g x) + ∫ x in Ioc a s, g x := by
          rw [← hunion]
          exact setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn
        have hnonpos : ∫ x in Ioc a s, g x ≤ 0 :=
          setIntegral_nonpos measurableSet_Ioc fun x hx ↦
            sub_nonpos.mpr (gaussianPDFReal_shift_le_exp_mul hμ ε x hx.1.le)
        linarith

/-- **Pairwise dual equivalence between $G_\mu$ and $(\varepsilon, \delta_\mu(\varepsilon))$**:
for any probability measures $P, Q$ and any $\mu \ge 0$,
$$(\forall \alpha \in [0, 1],\; T(P, Q)(\alpha) \ge G_\mu(\alpha) \wedge
    T(Q, P)(\alpha) \ge G_\mu(\alpha))
  \iff (\forall \varepsilon \ge 0,\; P \approx_{\varepsilon, \delta_\mu(\varepsilon)} Q).$$ -/
theorem ge_gaussianTradeoff_iff_isApproxIndistinguishable {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {μ : ℝ} (hμ : 0 ≤ μ) :
    (∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff μ α ≤ tradeoff P Q α ∧
        gaussianTradeoff μ α ≤ tradeoff Q P α) ↔
      ∀ ε : ℝ, 0 ≤ ε → IsApproxIndistinguishable ε (gdpDelta μ ε) P Q := by
  rcases eq_or_lt_of_le hμ with rfl | hμpos
  · refine ⟨fun h ε hε ↦ ?_, fun h α hα ↦ ?_⟩
    · rw [gdpDelta_zero_left, isApproxIndistinguishable_iff_tradeoff_ge]
      intro α hα
      have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
      have hmul : α ≤ Real.exp ε * α := le_mul_of_one_le_left hα.1 hexp
      have hline : 1 - 0 - Real.exp ε * α ≤ gaussianTradeoff 0 α := by
        rw [gaussianTradeoff_zero_left hα]; linarith
      exact ⟨hline.trans (h α hα).1, hline.trans (h α hα).2⟩
    · have h0 := h 0 le_rfl
      rw [gdpDelta_zero_left, isApproxIndistinguishable_iff_tradeoff_ge] at h0
      have h' := h0 α hα
      rw [Real.exp_zero, one_mul, sub_zero] at h'
      rwa [gaussianTradeoff_zero_left hα]
  · refine ⟨fun h ε hε ↦ ?_, fun h α hα ↦ ?_⟩
    · rw [isApproxIndistinguishable_iff_tradeoff_ge]
      intro α hα
      have hbound : 1 - gdpDelta μ ε - Real.exp ε * α ≤ gaussianTradeoff μ α := by
        linarith [one_sub_gaussianTradeoff_sub_le_gdpDelta hμpos hε hα]
      exact ⟨hbound.trans (h α hα).1, hbound.trans (h α hα).2⟩
    · have hIoo : ∀ β ∈ Ioo (0 : ℝ) 1,
          gaussianTradeoff μ β ≤ tradeoff P Q β ∧ gaussianTradeoff μ β ≤ tradeoff Q P β := by
        intro β hβ
        set t := stdNormalQuantile (1 - β)
        have hβ_eq : β = cdf (gaussianReal 0 1) (-t) := by
          rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
            cdf_gaussianReal_stdNormalQuantile (sub_pos.mpr hβ.2) (sub_lt_self 1 hβ.1)]
          ring
        have hG_eq : gaussianTradeoff μ β = cdf (gaussianReal 0 1) (t - μ) :=
          gaussianTradeoff_eq_cdf_of_mem_Ioo μ hβ
        set η := μ * t - μ ^ 2 / 2
        rcases le_or_gt 0 η with hη | hη
        · have hε := h η hη
          have ht1 : -η / μ + μ / 2 = -t + μ := by dsimp [η]; field_simp [hμpos.ne']; ring
          have ht2 : -η / μ - μ / 2 = -t := by dsimp [η]; field_simp [hμpos.ne']; ring
          have hdelta : gdpDelta μ η = 1 - gaussianTradeoff μ β - Real.exp η * β := by
            rw [gdpDelta_of_pos hμpos, ht1, ht2, ← hβ_eq,
              show -t + μ = -(t - μ) by ring,
              TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← hG_eq]
          rw [isApproxIndistinguishable_iff_tradeoff_ge] at hε
          have hpair := hε β (Ioo_subset_Icc_self hβ)
          rw [hdelta] at hpair
          exact ⟨by linarith [hpair.1], by linarith [hpair.2]⟩
        · set ε := -η
          have hε0 : 0 ≤ ε := (neg_pos.mpr hη).le
          have hε := h ε hε0
          have ht1 : -ε / μ + μ / 2 = t := by dsimp [ε, η]; field_simp [hμpos.ne']; ring
          have ht2 : -ε / μ - μ / 2 = t - μ := by dsimp [ε, η]; field_simp [hμpos.ne']; ring
          have hdelta : 1 - gdpDelta μ ε - β = Real.exp ε * gaussianTradeoff μ β := by
            rw [gdpDelta_of_pos hμpos, ht1, ht2, ← hG_eq,
              show t = -(-t) by ring,
              TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← hβ_eq]
            ring
          have hc1 := IsApproxIndistinguishable.tradeoff_ge_conj hε (Ioo_subset_Icc_self hβ)
          have hc2 := IsApproxIndistinguishable.tradeoff_ge_conj hε.symm (Ioo_subset_Icc_self hβ)
          rw [hdelta, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
            at hc1 hc2
          exact ⟨hc1, hc2⟩
      rcases eq_or_lt_of_le hα.1 with rfl | hα0
      · have hcontG := (isTradeoffFunction_gaussianTradeoff hμpos.le).continuousOn
        have hcontPQ := (isTradeoffFunction_tradeoff P Q).continuousOn
        have hcontQP := (isTradeoffFunction_tradeoff Q P).continuousOn
        have hcls : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
          rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.mpr zero_le_one
        have hle1 : gaussianTradeoff μ 0 ≤ tradeoff P Q 0 :=
          ContinuousWithinAt.closure_le hcls
            ((hcontG.continuousWithinAt (left_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self)
            ((hcontPQ.continuousWithinAt (left_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self)
            (fun _ hβ ↦ (hIoo _ hβ).1)
        have hle2 : gaussianTradeoff μ 0 ≤ tradeoff Q P 0 :=
          ContinuousWithinAt.closure_le hcls
            ((hcontG.continuousWithinAt (left_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self)
            ((hcontQP.continuousWithinAt (left_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self)
            (fun _ hβ ↦ (hIoo _ hβ).2)
        exact ⟨hle1, hle2⟩
      · rcases eq_or_lt_of_le hα.2 with rfl | hα1
        · simp [tradeoff_one]
        · exact hIoo α ⟨hα0, hα1⟩

/-- Post-processing invariance of relational $f$-differential privacy under measurable maps. -/
theorem IsRelationFDP.map {D Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {R : D → D → Prop} {f : ℝ → ℝ} {M : D → Measure Y} [∀ d, IsFiniteMeasure (M d)]
    (h : IsRelationFDP R f M) {g : Y → Y'} (hg : Measurable g) :
    IsRelationFDP R f (fun d ↦ (M d).map g) :=
  isRelationFDP_iff.mpr fun _ _ hAdj α hα ↦
    ((isRelationFDP_iff.mp h) hAdj α hα).trans (tradeoff_le_tradeoff_map _ _ hg α)

/-- Post-processing invariance of relational $f$-differential privacy under measurable Markov
kernels (`Measure.bind`). -/
theorem IsRelationFDP.bind {D Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {R : D → D → Prop} {f : ℝ → ℝ} {M : D → Measure Y} [∀ d, IsFiniteMeasure (M d)]
    (h : IsRelationFDP R f M) {κ : Y → Measure Y'} (hκ : Measurable κ)
    (hProb : ∀ y, IsProbabilityMeasure (κ y)) :
    IsRelationFDP R f (fun d ↦ (M d).bind κ) :=
  isRelationFDP_iff.mpr fun _ _ hAdj α hα ↦
    ((isRelationFDP_iff.mp h) hAdj α hα).trans (tradeoff_le_tradeoff_bind _ _ hκ hProb α)

/-- Post-processing invariance of relational $f$-differential privacy under
`ProbabilityTheory.Kernel`. -/
theorem IsRelationFDP.comp_kernel {D Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {R : D → D → Prop} {f : ℝ → ℝ} {M : D → Measure Y} [∀ d, IsFiniteMeasure (M d)]
    (h : IsRelationFDP R f M) (κ : Kernel Y Y') [IsMarkovKernel κ] :
    IsRelationFDP R f (fun d ↦ κ ∘ₘ M d) :=
  h.bind κ.measurable IsMarkovKernel.isProbabilityMeasure

/-- A randomized mechanism $M : D \to \mathrm{Measure}\,Y$ is relationally $\mu$-Gaussian
differentially private (`IsRelationGDP R μ M`) if it is relationally $G_\mu$-differentially
private with respect to `R : D → D → Prop`. -/
def IsRelationGDP {D Y : Type*} [MeasurableSpace Y]
    (R : D → D → Prop) (μ : ℝ) (M : D → Measure Y) : Prop :=
  IsRelationFDP R (gaussianTradeoff μ) M

/-- Definitional unfolding of `PaperLib.InformationTheory.IsRelationGDP`. -/
lemma isRelationGDP_def {D Y : Type*} [MeasurableSpace Y]
    (R : D → D → Prop) (μ : ℝ) (M : D → Measure Y) :
    IsRelationGDP R μ M = IsRelationFDP R (gaussianTradeoff μ) M := (rfl)

/-- Equivalence characterization of `PaperLib.InformationTheory.IsRelationGDP`. -/
@[grind =] lemma isRelationGDP_iff {D Y : Type*} [MeasurableSpace Y]
    {R : D → D → Prop} {μ : ℝ} {M : D → Measure Y} :
    IsRelationGDP R μ M ↔
      ∀ ⦃d d' : D⦄, R d d' →
        ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff μ α ≤ tradeoff (M d) (M d') α := by
  rw [isRelationGDP_def, isRelationFDP_iff]

/-- Monotonicity of `PaperLib.InformationTheory.IsRelationGDP` in the privacy parameter $\mu$. -/
lemma IsRelationGDP.mono {D Y : Type*} [MeasurableSpace Y] {R : D → D → Prop} {μ₁ μ₂ : ℝ}
    {M : D → Measure Y} (h : IsRelationGDP R μ₁ M) (hμ : μ₁ ≤ μ₂) :
    IsRelationGDP R μ₂ M :=
  IsRelationFDP.mono h (fun α _ ↦ gaussianTradeoff_antitone_param α hμ)

/-- Post-processing invariance of relational $\mu$-GDP under measurable maps. -/
theorem IsRelationGDP.map {D Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {R : D → D → Prop} {μ : ℝ} {M : D → Measure Y} [∀ d, IsFiniteMeasure (M d)]
    (h : IsRelationGDP R μ M) {g : Y → Y'} (hg : Measurable g) :
    IsRelationGDP R μ (fun d ↦ (M d).map g) :=
  IsRelationFDP.map h hg

/-- Post-processing invariance of relational $\mu$-GDP under measurable Markov kernels
(`Measure.bind`). -/
theorem IsRelationGDP.bind {D Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {R : D → D → Prop} {μ : ℝ} {M : D → Measure Y} [∀ d, IsFiniteMeasure (M d)]
    (h : IsRelationGDP R μ M) {κ : Y → Measure Y'} (hκ : Measurable κ)
    (hProb : ∀ y, IsProbabilityMeasure (κ y)) :
    IsRelationGDP R μ (fun d ↦ (M d).bind κ) :=
  IsRelationFDP.bind h hκ hProb

/-- Post-processing invariance of relational $\mu$-GDP under `ProbabilityTheory.Kernel`. -/
theorem IsRelationGDP.comp_kernel {D Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {R : D → D → Prop} {μ : ℝ} {M : D → Measure Y} [∀ d, IsFiniteMeasure (M d)]
    (h : IsRelationGDP R μ M) (κ : Kernel Y Y') [IsMarkovKernel κ] :
    IsRelationGDP R μ (fun d ↦ κ ∘ₘ M d) :=
  IsRelationFDP.comp_kernel h κ

/-- Relation contravariance for `PaperLib.InformationTheory.IsRelationGDP`. -/
lemma IsRelationGDP.anti_rel {D Y : Type*} [MeasurableSpace Y] {R₁ R₂ : D → D → Prop}
    {μ : ℝ} {M : D → Measure Y} (h : IsRelationGDP R₂ μ M)
    (hR : ∀ d d' : D, R₁ d d' → R₂ d d') :
    IsRelationGDP R₁ μ M :=
  IsRelationFDP.anti_rel h hR

/-- A randomized mechanism $M : (\mathrm{Fin}\,n \to Z) \to \mathrm{Measure}\,Y$ is
$\mu$-Gaussian differentially private (`IsGDP μ M`) if it is $G_\mu$-differentially private. -/
def IsGDP {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (μ : ℝ) (M : (Fin n → Z) → Measure Y) : Prop :=
  IsFDP (gaussianTradeoff μ) M

/-- Definitional unfolding of `PaperLib.InformationTheory.IsGDP`. -/
lemma isGDP_def {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (μ : ℝ) (M : (Fin n → Z) → Measure Y) :
    IsGDP μ M = IsFDP (gaussianTradeoff μ) M := (rfl)

/-- Equivalence characterization of `PaperLib.InformationTheory.IsGDP`. -/
@[grind =] lemma isGDP_iff {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    {μ : ℝ} {M : (Fin n → Z) → Measure Y} :
    IsGDP μ M ↔
      ∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' →
        ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff μ α ≤ tradeoff (M S) (M S') α := by
  rw [isGDP_def, isFDP_iff]

/-- On `Fin n → Z` under `AdjacentDatasets`, `IsGDP μ M` agrees with
`IsRelationGDP AdjacentDatasets μ M`. -/
lemma isGDP_iff_isRelationGDP {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (μ : ℝ) (M : (Fin n → Z) → Measure Y) :
    IsGDP μ M ↔ IsRelationGDP AdjacentDatasets μ M := by
  rw [isGDP_def, isRelationGDP_def, isFDP_iff_isRelationFDP]

/-- Monotonicity of `PaperLib.InformationTheory.IsGDP` in the privacy parameter $\mu$: if $\mu_1 \le
\mu_2$, then $\mu_1$-GDP implies $\mu_2$-GDP. -/
lemma IsGDP.mono {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y] {μ₁ μ₂ : ℝ}
    {M : (Fin n → Z) → Measure Y} (h : IsGDP μ₁ M) (hμ : μ₁ ≤ μ₂) :
    IsGDP μ₂ M :=
  (isGDP_iff_isRelationGDP _ _).mpr (((isGDP_iff_isRelationGDP _ _).mp h).mono hμ)

/-- Post-processing invariance of $\mu$-GDP under measurable maps. -/
theorem IsGDP.map {Z : Type*} {n : ℕ} {Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {μ : ℝ} {M : (Fin n → Z) → Measure Y} [∀ S, IsFiniteMeasure (M S)]
    (h : IsGDP μ M) {g : Y → Y'} (hg : Measurable g) :
    IsGDP μ (fun S ↦ (M S).map g) :=
  (isGDP_iff_isRelationGDP _ _).mpr (((isGDP_iff_isRelationGDP _ _).mp h).map hg)

/-- Post-processing invariance of $\mu$-GDP under measurable Markov kernels (`Measure.bind`). -/
theorem IsGDP.bind {Z : Type*} {n : ℕ} {Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {μ : ℝ} {M : (Fin n → Z) → Measure Y} [∀ S, IsFiniteMeasure (M S)]
    (h : IsGDP μ M) {κ : Y → Measure Y'} (hκ : Measurable κ)
    (hProb : ∀ y, IsProbabilityMeasure (κ y)) :
    IsGDP μ (fun S ↦ (M S).bind κ) :=
  (isGDP_iff_isRelationGDP _ _).mpr (((isGDP_iff_isRelationGDP _ _).mp h).bind hκ hProb)

/-- Post-processing invariance of $\mu$-GDP under `ProbabilityTheory.Kernel`. -/
theorem IsGDP.comp_kernel {Z : Type*} {n : ℕ} {Y Y' : Type*} [MeasurableSpace Y]
    [MeasurableSpace Y'] {μ : ℝ} {M : (Fin n → Z) → Measure Y} [∀ S, IsFiniteMeasure (M S)]
    (h : IsGDP μ M) (κ : Kernel Y Y') [IsMarkovKernel κ] :
    IsGDP μ (fun S ↦ κ ∘ₘ M S) :=
  (isGDP_iff_isRelationGDP _ _).mpr (((isGDP_iff_isRelationGDP _ _).mp h).comp_kernel κ)

/-- Any dataset-independent probability mechanism is $\mu$-GDP for all $\mu \ge 0$. -/
lemma isGDP_const {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y] {μ : ℝ} (hμ : 0 ≤ μ)
    (P : Measure Y) [IsProbabilityMeasure P] :
    IsGDP μ (fun (_ : Fin n → Z) ↦ P) :=
  isFDP_const (fun _ hα ↦ gaussianTradeoff_le_one_sub hμ hα) P

/-- Mixing a family of $\mu$-GDP probability mechanisms ($\mu \ge 0$) preserves $\mu$-GDP. -/
theorem IsGDP.bind_const {S Z Θ : Type*} [MeasurableSpace S] [MeasurableSpace Θ] {n : ℕ}
    {ν : Measure S} [IsProbabilityMeasure ν] {A : S → (Fin n → Z) → Measure Θ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hAm : ∀ x, AEMeasurable (fun s ↦ A s x) ν)
    (hProb : ∀ s x, IsProbabilityMeasure (A s x)) (hGDP : ∀ s, IsGDP μ (A s)) :
    IsGDP μ (fun x ↦ ν.bind fun s ↦ A s x) :=
  IsFDP.bind_const (isTradeoffFunction_gaussianTradeoff hμ) hAm hProb hGDP

/-- Mechanism-level equivalence between $(\varepsilon, \delta)$-DP and
`approxDPTradeoff ε δ`-DP on `Fin n → Z`. -/
theorem isDifferentiallyPrivate_iff_approxDPTradeoff {Z : Type*} {n : ℕ} {Y : Type*}
    [MeasurableSpace Y] {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    {ε δ : ℝ} :
    IsDifferentiallyPrivate M ε δ ↔ IsFDP (approxDPTradeoff ε δ) M := by
  simp only [isDifferentiallyPrivate_iff, isFDP_iff,
    isApproxIndistinguishable_iff_approxDPTradeoff_le]

/-- **Dual equivalence between $\mu$-GDP and $(\varepsilon, \delta_\mu(\varepsilon))$-DP**:
for any probability-measure-valued mechanism $M$ and any $\mu \ge 0$, $M$ is $\mu$-GDP if and only
if $M$ is $(\varepsilon, \delta_\mu(\varepsilon))$-differentially private for all
$\varepsilon \ge 0$. -/
theorem isGDP_iff_isDifferentiallyPrivate {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)] {μ : ℝ} (hμ : 0 ≤ μ) :
    IsGDP μ M ↔ ∀ ε : ℝ, 0 ≤ ε → IsDifferentiallyPrivate M ε (gdpDelta μ ε) := by
  refine ⟨fun h ε hε ↦ (isDifferentiallyPrivate_iff M ε (gdpDelta μ ε)).mpr fun S S' hAdj ↦ ?_,
      fun h ↦ isGDP_iff.mpr fun S S' hAdj α hα ↦ ?_⟩
  · have hpair : ∀ α ∈ Icc (0 : ℝ) 1,
        gaussianTradeoff μ α ≤ tradeoff (M S) (M S') α ∧
          gaussianTradeoff μ α ≤ tradeoff (M S') (M S) α := fun α hα ↦
      ⟨(isGDP_iff.mp h) hAdj α hα, (isGDP_iff.mp h) hAdj.symm α hα⟩
    exact (ge_gaussianTradeoff_iff_isApproxIndistinguishable (M S) (M S') hμ).mp hpair ε hε
  · have hpair : ∀ ε : ℝ, 0 ≤ ε → IsApproxIndistinguishable ε (gdpDelta μ ε) (M S) (M S') :=
      fun ε hε ↦ (isDifferentiallyPrivate_iff M ε (gdpDelta μ ε)).mp (h ε hε) S S' hAdj
    exact ((ge_gaussianTradeoff_iff_isApproxIndistinguishable (M S) (M S') hμ).mpr hpair α hα).1

end DualPrivacyEquivalence

/-! ### Gaussian mechanism privacy guarantees and sharpness witnesses -/

section GaussianMechanismAndWitnesses

/-- **Relation-general scalar Gaussian mechanism**: if $q : D \to \mathbb{R}$ has sensitivity at
most $\Delta$ under `R : D → D → Prop` and $\sigma > 0$, then
$d \mapsto \mathcal{N}(q(d), \sigma^2)$ satisfies `IsRelationGDP R (Δ / σ)`. -/
theorem isRelationGDP_gaussianScalar {D : Type*} {R : D → D → Prop} {q : D → ℝ} {Δ σ : ℝ}
    (hσ : 0 < σ) (hq : ∀ ⦃d d' : D⦄, R d d' → |q d - q d'| ≤ Δ) :
    IsRelationGDP R (Δ / σ) (fun d ↦ gaussianReal (q d) (.mk (σ ^ 2) (sq_nonneg σ))) := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := by
    intro h
    exact (sq_pos_of_pos hσ).ne' (congr_arg NNReal.toReal h)
  have hsqrt : √((NNReal.mk (σ ^ 2) (sq_nonneg σ) : ℝ)) = σ := Real.sqrt_sq hσ.le
  refine isRelationGDP_iff.mpr fun d d' hAdj α hα ↦ ?_
  rw [tradeoff_gaussianReal_same_var (q d) (q d') hv hα, hsqrt]
  refine gaussianTradeoff_antitone_param α ?_
  rw [abs_sub_comm]
  exact div_le_div_of_nonneg_right (hq hAdj) hσ.le

/-- **Scalar Gaussian mechanism**: if $q : (\mathrm{Fin}\,n \to Z) \to \mathbb{R}$ has global
sensitivity at most $\Delta$ and $\sigma > 0$, then
$S \mapsto \mathcal{N}(q(S), \sigma^2)$ is $(\Delta / \sigma)$-GDP. -/
theorem isGDP_gaussianScalar {Z : Type*} {n : ℕ} {q : (Fin n → Z) → ℝ}
    {Δ σ : ℝ} (hσ : 0 < σ)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → |q S - q S'| ≤ Δ) :
    IsGDP (Δ / σ) (fun S ↦ gaussianReal (q S) (.mk (σ ^ 2) (sq_nonneg σ))) :=
  (isGDP_iff_isRelationGDP (Δ / σ) _).mpr
    (isRelationGDP_gaussianScalar hσ (R := AdjacentDatasets) fun _ _ hAdj ↦ hq _ _ hAdj)

/-- **Multivariate Gaussian mechanism**: if
$q : (\mathrm{Fin}\,n \to Z) \to \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ has
$\ell_2$-sensitivity at most $\Delta$ and $\sigma > 0$, then
$S \mapsto \mathcal{N}(q(S), \sigma^2 I)$ is $(\Delta / \sigma)$-GDP. -/
theorem isGDP_gaussianMechanism {Z ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {q : (Fin n → Z) → EuclideanSpace ℝ ι} {Δ σ : ℝ} (hσ : 0 < σ)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → ‖q S - q S'‖ ≤ Δ) :
    IsGDP (Δ / σ) (fun S ↦ multivariateGaussian (q S) ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  refine isGDP_iff.mpr fun S S' hAdj α hα ↦ ?_
  rw [tradeoff_multivariateGaussian_smul_one (q S) (q S') hσ hα]
  refine gaussianTradeoff_antitone_param α ?_
  rw [norm_sub_rev]
  exact div_le_div_of_nonneg_right (hq S S' hAdj) hσ.le

/-- **Multivariate Gaussian mechanism $(\varepsilon, \delta)$-DP corollary**: under
$\ell_2$-sensitivity at most $\Delta \ge 0$ and noise scale $\sigma > 0$, the isotropic Gaussian
mechanism is $(\varepsilon, \delta_{\Delta/\sigma}(\varepsilon))$-differentially private for all
$\varepsilon \ge 0$. -/
theorem isDifferentiallyPrivate_gaussianMechanism {Z ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {q : (Fin n → Z) → EuclideanSpace ℝ ι} {Δ σ : ℝ} (hΔ : 0 ≤ Δ) (hσ : 0 < σ)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → ‖q S - q S'‖ ≤ Δ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsDifferentiallyPrivate (fun S ↦ multivariateGaussian (q S) ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
      ε (gdpDelta (Δ / σ) ε) :=
  (isGDP_iff_isDifferentiallyPrivate (div_nonneg hΔ hσ.le)).mp
    (isGDP_gaussianMechanism hσ hq) ε hε

/-- Positive witness: on `Fin 2 → Bool`, the first-coordinate indicator query perturbed by scalar
Gaussian noise of standard deviation $\sigma > 0$ is $(1 / \sigma)$-GDP. -/
lemma isGDP_bool_gaussianScalar {σ : ℝ} (hσ : 0 < σ) :
    IsGDP (1 / σ)
      (fun (S : Fin 2 → Bool) ↦
        gaussianReal (if S 0 then (1 : ℝ) else 0) (.mk (σ ^ 2) (sq_nonneg σ))) := by
  refine isGDP_gaussianScalar hσ fun S S' _ ↦ ?_
  cases S 0 <;> cases S' 0 <;> norm_num

/-- Negative sharpness witness: on `Fin 2 → Bool`, the $(1 / \sigma)$-GDP scalar Gaussian
mechanism ($\sigma > 0$) fails $(1 / (2 \sigma))$-GDP. -/
lemma not_isGDP_bool_gaussianScalar_half {σ : ℝ} (hσ : 0 < σ) :
    ¬ IsGDP (1 / (2 * σ))
      (fun (S : Fin 2 → Bool) ↦
        gaussianReal (if S 0 then (1 : ℝ) else 0) (.mk (σ ^ 2) (sq_nonneg σ))) := by
  intro hGDP
  let S : Fin 2 → Bool := fun _ ↦ true
  let S' : Fin 2 → Bool := Function.update S 0 false
  have hle := (isGDP_iff.mp hGDP) (adjacentDatasets_update S 0 false) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := by
    intro h; exact (sq_pos_of_pos hσ).ne' (congr_arg NNReal.toReal h)
  have htr : tradeoff (gaussianReal (if S 0 then (1 : ℝ) else 0) (.mk (σ ^ 2) (sq_nonneg σ)))
      (gaussianReal (if S' 0 then (1 : ℝ) else 0) (.mk (σ ^ 2) (sq_nonneg σ))) (1 / 2) =
      gaussianTradeoff (1 / σ) (1 / 2) := by
    rw [tradeoff_gaussianReal_same_var _ _ hv ⟨by norm_num, by norm_num⟩]
    simp [S, S', Real.sqrt_sq hσ.le]
  rw [htr] at hle
  have hlt : 1 / (2 * σ) < 1 / σ := by
    rw [one_div, one_div, inv_lt_inv₀ (by positivity) hσ]; linarith
  exact absurd hle (not_le_of_gt (gaussianTradeoff_strictAnti_param ⟨by norm_num, by norm_num⟩ hlt))

/-- Positive multivariate witness: on `Fin 2 → Bool`, the coordinatewise indicator embedding into
`EuclideanSpace ℝ (Fin 2)` perturbed by isotropic Gaussian noise $\sigma^2 I_2$ ($\sigma > 0$) has
$\ell_2$-sensitivity $1$ and is $(1 / \sigma)$-GDP. -/
lemma isGDP_bool_gaussianMechanism {σ : ℝ} (hσ : 0 < σ) :
    IsGDP (1 / σ)
      (fun (S : Fin 2 → Bool) ↦
        multivariateGaussian (WithLp.toLp 2 fun j : Fin 2 ↦ if S j then (1 : ℝ) else 0)
          ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  refine isGDP_gaussianMechanism hσ fun S S' hAdj ↦ ?_
  rw [adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨i₀, hEq⟩
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 2,
      ‖((WithLp.toLp 2 fun j : Fin 2 ↦ if S j then (1 : ℝ) else 0) -
        (WithLp.toLp 2 fun j : Fin 2 ↦ if S' j then (1 : ℝ) else 0)) i‖ ^ 2 ≤ 1 := by
    rw [Finset.sum_eq_single i₀]
    · cases h0 : S i₀ <;> cases h1 : S' i₀ <;> simp [h0, h1]
    · intro j _ hj
      simp [hEq j hj]
    · simp
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hsum⟩

/-- Negative multivariate sharpness witness: on `Fin 2 → Bool`, the $(1 / \sigma)$-GDP multivariate
Gaussian mechanism ($\sigma > 0$) fails $(1 / (2 \sigma))$-GDP. -/
lemma not_isGDP_bool_gaussianMechanism_half {σ : ℝ} (hσ : 0 < σ) :
    ¬ IsGDP (1 / (2 * σ))
      (fun (S : Fin 2 → Bool) ↦
        multivariateGaussian (WithLp.toLp 2 fun j : Fin 2 ↦ if S j then (1 : ℝ) else 0)
          ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro hGDP
  let S : Fin 2 → Bool := fun _ ↦ true
  let S' : Fin 2 → Bool := Function.update S 0 false
  have hle := (isGDP_iff.mp hGDP) (adjacentDatasets_update S 0 false) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hnorm : ‖(WithLp.toLp 2 fun j : Fin 2 ↦ if S' j then (1 : ℝ) else 0) -
      (WithLp.toLp 2 fun j : Fin 2 ↦ if S j then (1 : ℝ) else 0)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2,
        ‖((WithLp.toLp 2 fun j : Fin 2 ↦ if S' j then (1 : ℝ) else 0) -
          (WithLp.toLp 2 fun j : Fin 2 ↦ if S j then (1 : ℝ) else 0)) i‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_two]
      simp [S, S']
    rw [hsum, Real.sqrt_one]
  rw [tradeoff_multivariateGaussian_smul_one _ _ hσ ⟨by norm_num, by norm_num⟩, hnorm] at hle
  have hlt : 1 / (2 * σ) < 1 / σ := by
    rw [one_div, one_div, inv_lt_inv₀ (by positivity) hσ]; linarith
  exact absurd hle (not_le_of_gt (gaussianTradeoff_strictAnti_param ⟨by norm_num, by norm_num⟩ hlt))

end GaussianMechanismAndWitnesses

end PaperLib.InformationTheory
