module

public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Gaussian Q-Function, Mills' Ratio, and Finite-Blocklength Normal Approximation

This module develops the standard Gaussian tail function $Q(x)$, Mills' ratio tail bounds, the
inverse $Q$-function $Q^{-1}(\varepsilon)$, and the second-order finite-blocklength normal
approximation rate $R(n, C, V, \varepsilon) = C - \sqrt{V / n}\,Q^{-1}(\varepsilon)$ used in
non-asymptotic channel coding and Gaussian MIMO dispersion analysis.

## Main definitions

- `PaperLib.InformationTheory.qFunc` — the standard Gaussian upper tail function
  $Q(x) = 1 - \Phi(x) = \mathbb{P}_{Z \sim \mathcal{N}(0, 1)}(Z > x)$.
- `PaperLib.InformationTheory.qInv` — the inverse $Q$-function
  $Q^{-1}(\varepsilon) = \Phi^{-1}(1 - \varepsilon)$.
- `PaperLib.InformationTheory.normalApproxRate` — the finite-blocklength normal-approximation rate
  $R(n, C, V, \varepsilon) = C - \sqrt{V / n}\,Q^{-1}(\varepsilon)$ at blocklength $n$,
  capacity $C$, dispersion $V$, and error probability $\varepsilon$.
- `PaperLib.InformationTheory.normalApproxRateByExp` — the error-exponent parametrization
  $\vartheta \mapsto R(n, C, V, e^{-n\vartheta})$.

## Main results

- **Basic properties of `qFunc`**: complementary error function bridge
  `PaperLib.InformationTheory.qFunc_eq_erfc`, symmetry `PaperLib.InformationTheory.qFunc_neg`,
  strict antitonicity `PaperLib.InformationTheory.strictAnti_qFunc`, smoothness
  `PaperLib.InformationTheory.contDiff_qFunc`, derivative
  `PaperLib.InformationTheory.hasDerivAt_qFunc`, and limits
  `PaperLib.InformationTheory.tendsto_qFunc_atTop` and
  `PaperLib.InformationTheory.tendsto_qFunc_atBot`.
- **Mills' ratio bounds**: the global strict upper bound
  `PaperLib.InformationTheory.mul_qFunc_lt_gaussianPDFReal` ($x\,Q(x) < \phi(x)$), positive-axis
  upper bound `PaperLib.InformationTheory.qFunc_lt_gaussianPDFReal_div`, and positive-axis lower
  bound `PaperLib.InformationTheory.lower_bound_qFunc` ($\frac{1}{x}\phi(x + 1/x) \le Q(x)$).
- **Inverse $Q$-function calculus, concavity, and asymptotics**: error-function inverse bridge
  `PaperLib.InformationTheory.qInv_eq_erfInv`, two-sided inversion
  `PaperLib.InformationTheory.qFunc_qInv` and `PaperLib.InformationTheory.qInv_qFunc`, derivatives
  `PaperLib.InformationTheory.hasDerivAt_qInv` and
  `PaperLib.InformationTheory.hasDerivAt_qInv_exp_neg`, strict convexity of $Q^{-1}$ on $(0, 1/2)$
  (`PaperLib.InformationTheory.strictConvexOn_qInv`), strict concavity of
  $\vartheta \mapsto Q^{-1}(e^{-n\vartheta})$
  (`PaperLib.InformationTheory.strictConcaveOn_qInv_exp_neg`), and the asymptotic equivalence
  $Q^{-1}(e^{-x}) / \sqrt{2x} \to 1$ as $x \to \infty$
  (`PaperLib.InformationTheory.tendsto_qInv_exp_neg_div_sqrt`).
- **Normal-approximation rate convexity/concavity**: inversion equivalence
  `PaperLib.InformationTheory.qFunc_sub_div_eq_iff`, strict convexity in the error exponent
  `PaperLib.InformationTheory.strictConvexOn_normalApproxRateByExp`, strict concavity in the error
  probability `PaperLib.InformationTheory.strictConcaveOn_normalApproxRate`, and strict convexity of
  the asymptotic rate-exponent curve
  `PaperLib.InformationTheory.strictConvexOn_normalApproxRateAsymp`.

## References

- Y. Polyanskiy, H. V. Poor, and S. Verdú, *Channel coding rate in the finite blocklength
  regime*, IEEE Trans. Inf. Theory **56** (2010), no. 5, 2307–2359.
- J. P. Mills, *Table of the ratio: area to bounding ordinate, for any portion of normal curve*,
  Biometrika **18** (1926), no. 3/4, 395–400.
* Wenchi Cheng, Jingqing Wang, Zhuohui Yao, Wei Zhang, *Fundamental for Delay and Reliability
  Guarantees for Emergency UAV*, arXiv:2604.18595 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff NNReal Topology

namespace PaperLib.InformationTheory

/-! ### The standard Gaussian Q-function -/

/-- The standard Gaussian upper tail function
$Q(x) = 1 - \Phi(x) = \mathbb{P}_{Z \sim \mathcal{N}(0, 1)}(Z > x)$. -/
def qFunc (x : ℝ) : ℝ :=
  1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Definitional unfolding of `PaperLib.InformationTheory.qFunc`. -/
theorem qFunc_def (x : ℝ) :
    qFunc x = 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by rfl

/-- The standard Gaussian tail function at `x` equals the real measure assigned to `(x, ∞)` by
`gaussianReal 0 1`. -/
theorem qFunc_eq_measureReal_Ioi (x : ℝ) :
    qFunc x = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi x) := by
  rw [qFunc_def, Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- Representation of `PaperLib.InformationTheory.qFunc` via the complementary error function:
$Q(x) = \frac{1}{2}\,\mathrm{erfc}(x / \sqrt{2})$. -/
theorem qFunc_eq_erfc (x : ℝ) :
    qFunc x = TauCeti.Real.erfc (x / Real.sqrt 2) / 2 := by
  rw [qFunc_eq_measureReal_Ioi, TauCeti.Probability.measureReal_Ioi_gaussianReal 0 one_ne_zero x]
  simp only [sub_zero, NNReal.coe_one, mul_one]

/-- Symmetry of the standard Gaussian tail function in terms of the standard Gaussian CDF:
$Q(x) = \Phi(-x)$. -/
theorem qFunc_eq_cdf_neg (x : ℝ) :
    qFunc x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-x) := by
  rw [qFunc_def, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

/-- Integral representation of `PaperLib.InformationTheory.qFunc`:
$Q(x) = \int_x^\infty \phi(t)\,\mathrm{d}t$. -/
theorem qFunc_eq_integral_gaussianPDFReal (x : ℝ) :
    qFunc x = ∫ t in Set.Ioi x, ProbabilityTheory.gaussianPDFReal 0 1 t := by
  rw [qFunc_eq_cdf_neg, TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero x]
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one]

/-- At the origin, the standard Gaussian tail function takes the value `1 / 2`. -/
@[simp]
theorem qFunc_zero : qFunc 0 = 1 / 2 := by
  rw [qFunc_def, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

/-- Reflection identity for the standard Gaussian tail function: $Q(-x) = 1 - Q(x)$. -/
@[simp]
theorem qFunc_neg (x : ℝ) : qFunc (-x) = 1 - qFunc x := by
  rw [qFunc_def, qFunc_def, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

/-- Complementary reflection sum for the standard Gaussian tail function: $Q(x) + Q(-x) = 1$. -/
theorem qFunc_add_qFunc_neg (x : ℝ) : qFunc x + qFunc (-x) = 1 := by
  rw [qFunc_neg]
  ring

/-- The standard Gaussian tail function is strictly positive at every real point. -/
theorem qFunc_pos (x : ℝ) : 0 < qFunc x := by
  rw [qFunc_def, sub_pos]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- The standard Gaussian tail function is nonnegative at every real point. -/
theorem qFunc_nonneg (x : ℝ) : 0 ≤ qFunc x :=
  (qFunc_pos x).le

/-- The standard Gaussian tail function is nowhere zero on `ℝ`. -/
theorem qFunc_ne_zero (x : ℝ) : qFunc x ≠ 0 :=
  (qFunc_pos x).ne'

/-- The standard Gaussian tail function is strictly less than `1` at every real point. -/
theorem qFunc_lt_one (x : ℝ) : qFunc x < 1 := by
  rw [qFunc_def, sub_lt_self_iff]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- The standard Gaussian tail function is at most `1` at every real point. -/
theorem qFunc_le_one (x : ℝ) : qFunc x ≤ 1 :=
  (qFunc_lt_one x).le

/-- Every value of `PaperLib.InformationTheory.qFunc` lies in the open unit interval `(0, 1)`. -/
theorem qFunc_mem_Ioo (x : ℝ) : qFunc x ∈ Set.Ioo 0 1 :=
  ⟨qFunc_pos x, qFunc_lt_one x⟩

/-- The standard Gaussian tail function is strictly decreasing on `ℝ`. -/
theorem strictAnti_qFunc : StrictAnti qFunc := fun x y h ↦ by
  rw [qFunc_def, qFunc_def]
  exact sub_lt_sub_left (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero h) 1

/-- The standard Gaussian tail function is antitone on `ℝ`. -/
theorem antitone_qFunc : Antitone qFunc :=
  strictAnti_qFunc.antitone

/-- Order-reversing comparison for `PaperLib.InformationTheory.qFunc`:
$Q(x) \le Q(y) \iff y \le x$. -/
@[simp]
theorem qFunc_le_iff {x y : ℝ} : qFunc x ≤ qFunc y ↔ y ≤ x :=
  strictAnti_qFunc.le_iff_ge

/-- Strict order-reversing comparison for `PaperLib.InformationTheory.qFunc`:
$Q(x) < Q(y) \iff y < x$. -/
@[simp]
theorem qFunc_lt_iff {x y : ℝ} : qFunc x < qFunc y ↔ y < x :=
  strictAnti_qFunc.lt_iff_gt

/-- Injectivity of `PaperLib.InformationTheory.qFunc` in `iff` form. -/
@[simp]
theorem qFunc_eq_iff {x y : ℝ} : qFunc x = qFunc y ↔ x = y :=
  strictAnti_qFunc.injective.eq_iff

/-- `qFunc x < 1 / 2` if and only if `0 < x`. -/
theorem qFunc_lt_half_iff {x : ℝ} : qFunc x < 1 / 2 ↔ 0 < x := by
  simpa using qFunc_lt_iff (x := x) (y := 0)

/-- `1 / 2 < qFunc x` if and only if `x < 0`. -/
theorem half_lt_qFunc_iff {x : ℝ} : 1 / 2 < qFunc x ↔ x < 0 := by
  simpa using qFunc_lt_iff (x := 0) (y := x)

/-- `qFunc x ≤ 1 / 2` if and only if `0 ≤ x`. -/
theorem qFunc_le_half_iff {x : ℝ} : qFunc x ≤ 1 / 2 ↔ 0 ≤ x := by
  simpa using qFunc_le_iff (x := x) (y := 0)

/-- `1 / 2 ≤ qFunc x` if and only if `x ≤ 0`. -/
theorem half_le_qFunc_iff {x : ℝ} : 1 / 2 ≤ qFunc x ↔ x ≤ 0 := by
  simpa using qFunc_le_iff (x := 0) (y := x)

/-- `qFunc x ∈ Set.Ioo 0 (1 / 2)` if and only if `0 < x`. -/
theorem qFunc_mem_Ioo_half_iff {x : ℝ} : qFunc x ∈ Set.Ioo 0 (1 / 2) ↔ 0 < x :=
  ⟨fun h ↦ qFunc_lt_half_iff.mp h.2, fun hx ↦ ⟨qFunc_pos x, qFunc_lt_half_iff.mpr hx⟩⟩

/-- `PaperLib.InformationTheory.qFunc` is smooth ($C^n$ for every $n \in \mathbb{N}_\infty$) on
`ℝ`. -/
@[fun_prop]
theorem contDiff_qFunc {n : ℕ∞} : ContDiff ℝ n qFunc := by
  rw [show qFunc = fun x ↦ 1 - cdf (ProbabilityTheory.gaussianReal 0 1) x from funext qFunc_def]
  exact (contDiff_const (c := (1 : ℝ))).sub
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero)

/-- `PaperLib.InformationTheory.qFunc` has derivative $-\phi(x)$ at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_qFunc (x : ℝ) :
    HasDerivAt qFunc (-ProbabilityTheory.gaussianPDFReal 0 1 x) x := by
  rw [show qFunc = fun y ↦ 1 - cdf (ProbabilityTheory.gaussianReal 0 1) y from funext qFunc_def]
  exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_sub 1

/-- Pointwise `deriv` formula for `PaperLib.InformationTheory.qFunc`. -/
@[simp]
theorem deriv_qFunc :
    deriv qFunc = fun x ↦ -ProbabilityTheory.gaussianPDFReal 0 1 x :=
  funext fun x ↦ (hasDerivAt_qFunc x).deriv

/-- `PaperLib.InformationTheory.qFunc` is differentiable on `ℝ`. -/
theorem differentiable_qFunc : Differentiable ℝ qFunc :=
  fun x ↦ (hasDerivAt_qFunc x).differentiableAt

/-- `PaperLib.InformationTheory.qFunc` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_qFunc : Continuous qFunc :=
  differentiable_qFunc.continuous

/-- The standard Gaussian tail function tends to `0` at `+∞`. -/
theorem tendsto_qFunc_atTop : Filter.Tendsto qFunc Filter.atTop (nhds 0) := by
  have h : Tendsto (fun x ↦ 1 - cdf (ProbabilityTheory.gaussianReal 0 1) x) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1))
  rw [sub_self] at h
  exact h.congr fun x ↦ (qFunc_def x).symm

/-- The standard Gaussian tail function tends to `1` at `-∞`. -/
theorem tendsto_qFunc_atBot : Filter.Tendsto qFunc Filter.atBot (nhds 1) := by
  have h : Tendsto (fun x ↦ 1 - cdf (ProbabilityTheory.gaussianReal 0 1) x) atBot (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1))
  rw [sub_zero] at h
  exact h.congr fun x ↦ (qFunc_def x).symm

/-! ### Mills' ratio and Gaussian tail bounds -/

private lemma intervalIntegral_gaussianPDFReal_zero_one (a b : ℝ) :
    (∫ t in a..b, ProbabilityTheory.gaussianPDFReal 0 1 t) = qFunc a - qFunc b := by
  have hcont : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u ↦ -qFunc u)
      (ProbabilityTheory.gaussianPDFReal 0 1 t) t :=
    fun t ↦ (hasDerivAt_qFunc t).fun_neg.congr_deriv (neg_neg _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable a b)]
  ring

private lemma intervalIntegral_mul_gaussianPDFReal_zero_one (a b : ℝ) :
    (∫ t in a..b, t * ProbabilityTheory.gaussianPDFReal 0 1 t) =
      ProbabilityTheory.gaussianPDFReal 0 1 a - ProbabilityTheory.gaussianPDFReal 0 1 b := by
  have hcont : Continuous (fun t : ℝ ↦ t * ProbabilityTheory.gaussianPDFReal 0 1 t) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u ↦ -ProbabilityTheory.gaussianPDFReal 0 1 u)
      (t * ProbabilityTheory.gaussianPDFReal 0 1 t) t := fun t ↦ by
    refine (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t).fun_neg.congr_deriv ?_
    simp only [sub_zero, NNReal.coe_one, div_one]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable a b)]
  ring

private lemma mul_qFunc_le_gaussianPDFReal (y : ℝ) :
    y * qFunc y ≤ ProbabilityTheory.gaussianPDFReal 0 1 y := by
  have hbound : ∀ b : ℝ, y ≤ b →
      y * (qFunc y - qFunc b) ≤ ProbabilityTheory.gaussianPDFReal 0 1 y := by
    intro b hyb
    have hcont1 : Continuous (fun t : ℝ ↦ y * ProbabilityTheory.gaussianPDFReal 0 1 t) := by
      rw [gaussianPDFReal_def]
      fun_prop
    have hcont2 : Continuous (fun t : ℝ ↦ t * ProbabilityTheory.gaussianPDFReal 0 1 t) := by
      rw [gaussianPDFReal_def]
      fun_prop
    have hmono : (∫ t in y..b, y * ProbabilityTheory.gaussianPDFReal 0 1 t) ≤
        ∫ t in y..b, t * ProbabilityTheory.gaussianPDFReal 0 1 t :=
      intervalIntegral.integral_mono_on hyb (hcont1.intervalIntegrable y b)
        (hcont2.intervalIntegrable y b) fun t ht ↦
          mul_le_mul_of_nonneg_right ht.1 (gaussianPDFReal_nonneg 0 1 t)
    rw [intervalIntegral.integral_const_mul, intervalIntegral_gaussianPDFReal_zero_one,
      intervalIntegral_mul_gaussianPDFReal_zero_one] at hmono
    linarith [gaussianPDFReal_pos 0 1 b one_ne_zero]
  have hlim : Tendsto (fun b : ℝ ↦ y * (qFunc y - qFunc b)) atTop (𝓝 (y * qFunc y)) := by
    have h : Tendsto (fun b : ℝ ↦ y * (qFunc y - qFunc b)) atTop (𝓝 (y * (qFunc y - 0))) :=
      (tendsto_const_nhds.sub tendsto_qFunc_atTop).const_mul y
    rwa [sub_zero] at h
  exact le_of_tendsto hlim (eventually_atTop.mpr ⟨y, hbound⟩)

/-- Global strict Mills' ratio upper bound: $x\,Q(x) < \phi(x)$ for every $x \in \mathbb{R}$. -/
theorem mul_qFunc_lt_gaussianPDFReal (x : ℝ) :
    x * qFunc x < ProbabilityTheory.gaussianPDFReal 0 1 x := by
  let f : ℝ → ℝ := fun y ↦ ProbabilityTheory.gaussianPDFReal 0 1 y - y * qFunc y
  have hf_deriv : ∀ y : ℝ, HasDerivAt f (-qFunc y) y := fun y ↦ by
    have h1 := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 y
    have h2 := (hasDerivAt_id' y).fun_mul (hasDerivAt_qFunc y)
    convert h1.sub h2 using 1
    simp only [sub_zero, NNReal.coe_one, div_one]
    ring
  have hf_anti : StrictAnti f :=
    strictAnti_of_hasDerivAt_neg hf_deriv fun y ↦ neg_lt_zero.mpr (qFunc_pos y)
  have hnonneg : 0 ≤ f (x + 1) := sub_nonneg.mpr (mul_qFunc_le_gaussianPDFReal (x + 1))
  have hlt : f (x + 1) < f x := hf_anti (lt_add_one x)
  exact sub_pos.mp (hnonneg.trans_lt hlt)

/-- Positive-axis Mills' ratio upper bound: $Q(x) < \phi(x) / x$ for every $x > 0$. -/
theorem qFunc_lt_gaussianPDFReal_div {x : ℝ} (hx : 0 < x) :
    qFunc x < ProbabilityTheory.gaussianPDFReal 0 1 x / x :=
  (lt_div_iff₀' hx).mpr (mul_qFunc_lt_gaussianPDFReal x)

/-- Positive-axis Gaussian tail lower bound:
$\frac{1}{x}\,\phi(x + 1 / x) \le Q(x)$ for every $x > 0$. -/
theorem lower_bound_qFunc {x : ℝ} (hx : 0 < x) :
    (1 / x) * ProbabilityTheory.gaussianPDFReal 0 1 (x + 1 / x) ≤ qFunc x := by
  rw [qFunc_eq_measureReal_Ioi]
  exact TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal 1 hx.le

/-! ### The inverse Gaussian Q-function -/

/-- The inverse standard Gaussian tail function $Q^{-1}(\varepsilon) = \Phi^{-1}(1 - \varepsilon)$.
On `(0, 1)` it is the exact inverse of `PaperLib.InformationTheory.qFunc`. -/
def qInv (ε : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε)

/-- Definitional unfolding of `PaperLib.InformationTheory.qInv`. -/
theorem qInv_def (ε : ℝ) :
    qInv ε = (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) := by rfl

/-- On `(0, 1)`, `PaperLib.InformationTheory.qInv` is expressed via the inverse error function as
$Q^{-1}(\varepsilon) = \sqrt{2}\,\mathrm{erfInv}(1 - 2\varepsilon)$. -/
theorem qInv_eq_erfInv {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    qInv ε = Real.sqrt 2 * Real.erfInv (1 - 2 * ε) := by
  have hu : 1 - ε ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  rw [qInv_def, TauCeti.Probability.quantile_gaussianReal_zero_one hu]
  congr 2
  ring

/-- Right-inverse identity on `(0, 1)`: $Q(Q^{-1}(\varepsilon)) = \varepsilon$. -/
@[simp]
theorem qFunc_qInv {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : qFunc (qInv ε) = ε := by
  have hy : 1 - 2 * ε ∈ Set.Ioo (-1) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [qFunc_eq_erfc, qInv_eq_erfInv hε, mul_div_cancel_left₀ _ hs2, TauCeti.Real.erfc_def,
    Real.erf_erfInv hy]
  ring

/-- Global left-inverse identity: $Q^{-1}(Q(x)) = x$ for every $x \in \mathbb{R}$. -/
@[simp]
theorem qInv_qFunc (x : ℝ) : qInv (qFunc x) = x := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [qInv_eq_erfInv (qFunc_mem_Ioo x), qFunc_eq_erfc, TauCeti.Real.erfc_def]
  rw [show 1 - 2 * ((1 - TauCeti.Real.erf (x / Real.sqrt 2)) / 2) =
    TauCeti.Real.erf (x / Real.sqrt 2) by ring, Real.erfInv_erf, mul_div_cancel₀ _ hs2]

/-- At `1 / 2`, the inverse standard Gaussian tail function vanishes: $Q^{-1}(1/2) = 0$. -/
theorem qInv_half : qInv (1 / 2) = 0 := by
  simpa using qInv_qFunc 0

/-- Simp-normal form at `2⁻¹`: `qInv 2⁻¹ = 0`. -/
@[simp]
theorem qInv_inv_two : qInv 2⁻¹ = 0 := by
  simpa using qInv_half

/-- Reflection antisymmetry on `(0, 1)`: $Q^{-1}(1 - \varepsilon) = -Q^{-1}(\varepsilon)$. -/
@[simp]
theorem qInv_one_sub {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : qInv (1 - ε) = -qInv ε := by
  have hε' : 1 - ε ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  rw [qInv_eq_erfInv hε', qInv_eq_erfInv hε,
    show 1 - 2 * (1 - ε) = -(1 - 2 * ε) by ring, Real.erfInv_neg, mul_neg]

/-- On `(0, 1/2)`, the inverse standard Gaussian tail function is strictly positive. -/
theorem qInv_pos_of_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2)) : 0 < qInv ε := by
  have hε' : ε ∈ Set.Ioo 0 1 := ⟨hε.1, hε.2.trans (by norm_num)⟩
  have hy : 1 - 2 * ε ∈ Set.Ioo 0 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  rw [qInv_eq_erfInv hε']
  exact mul_pos (Real.sqrt_pos.mpr two_pos) (Real.erfInv_pos_iff.mpr hy)

/-- On `(1/2, 1)`, the inverse standard Gaussian tail function is strictly negative. -/
theorem qInv_neg_of_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo (1 / 2) 1) : qInv ε < 0 := by
  have hε' : 1 - ε ∈ Set.Ioo 0 (1 / 2) := ⟨sub_pos.mpr hε.2, by linarith [hε.1]⟩
  have h := qInv_pos_of_mem_Ioo hε'
  rw [qInv_one_sub ⟨by linarith [hε.1], hε.2⟩] at h
  linarith

/-- On `(0, 1)`, `PaperLib.InformationTheory.qInv` is strictly decreasing. -/
theorem strictAntiOn_qInv : StrictAntiOn qInv (Set.Ioo 0 1) := by
  intro ε₁ h₁ ε₂ h₂ hlt
  have hy₁ : 1 - 2 * ε₁ ∈ Set.Ioo (-1) 1 := ⟨by linarith [h₁.2], by linarith [h₁.1]⟩
  have hy₂ : 1 - 2 * ε₂ ∈ Set.Ioo (-1) 1 := ⟨by linarith [h₂.2], by linarith [h₂.1]⟩
  rw [qInv_eq_erfInv h₁, qInv_eq_erfInv h₂]
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_erfInv hy₂ hy₁ (by linarith))
    (Real.sqrt_pos.mpr two_pos)

/-- On `(0, 1)`, `PaperLib.InformationTheory.qInv` is antitone. -/
theorem antitoneOn_qInv : AntitoneOn qInv (Set.Ioo 0 1) :=
  strictAntiOn_qInv.antitoneOn

/-- Galois comparison for `PaperLib.InformationTheory.qInv` on `(0, 1)`:
$Q^{-1}(\varepsilon) \le x \iff Q(x) \le \varepsilon$. -/
theorem qInv_le_iff_of_mem_Ioo {ε x : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    qInv ε ≤ x ↔ qFunc x ≤ ε := by
  conv_rhs => rw [← qFunc_qInv hε]
  exact qFunc_le_iff.symm

/-- Dual Galois comparison for `PaperLib.InformationTheory.qInv` on `(0, 1)`:
$x \le Q^{-1}(\varepsilon) \iff \varepsilon \le Q(x)$. -/
theorem le_qInv_iff_of_mem_Ioo {ε x : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    x ≤ qInv ε ↔ ε ≤ qFunc x := by
  conv_rhs => rw [← qFunc_qInv hε]
  exact qFunc_le_iff.symm

/-- Strict Galois comparison for `PaperLib.InformationTheory.qInv` on `(0, 1)`:
$Q^{-1}(\varepsilon) < x \iff Q(x) < \varepsilon$. -/
theorem qInv_lt_iff_of_mem_Ioo {ε x : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    qInv ε < x ↔ qFunc x < ε := by
  conv_rhs => rw [← qFunc_qInv hε]
  exact qFunc_lt_iff.symm

/-- Dual strict Galois comparison for `PaperLib.InformationTheory.qInv` on `(0, 1)`:
$x < Q^{-1}(\varepsilon) \iff \varepsilon < Q(x)$. -/
theorem lt_qInv_iff_of_mem_Ioo {ε x : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    x < qInv ε ↔ ε < qFunc x := by
  conv_rhs => rw [← qFunc_qInv hε]
  exact qFunc_lt_iff.symm

/-- Equality characterization for `PaperLib.InformationTheory.qInv` on `(0, 1)`:
$Q^{-1}(\varepsilon) = x \iff Q(x) = \varepsilon$. -/
theorem qInv_eq_iff_of_mem_Ioo {ε x : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    qInv ε = x ↔ qFunc x = ε :=
  ⟨fun h ↦ h ▸ qFunc_qInv hε, fun h ↦ h ▸ qInv_qFunc x⟩

/-- Order-reversing comparison between two values of `PaperLib.InformationTheory.qInv` on
`(0, 1)`. -/
theorem qInv_le_qInv_iff {ε₁ ε₂ : ℝ} (h₁ : ε₁ ∈ Set.Ioo 0 1) (h₂ : ε₂ ∈ Set.Ioo 0 1) :
    qInv ε₁ ≤ qInv ε₂ ↔ ε₂ ≤ ε₁ :=
  strictAntiOn_qInv.le_iff_ge h₁ h₂

/-- Strict order-reversing comparison between two values of `PaperLib.InformationTheory.qInv` on
`(0, 1)`. -/
theorem qInv_lt_qInv_iff {ε₁ ε₂ : ℝ} (h₁ : ε₁ ∈ Set.Ioo 0 1) (h₂ : ε₂ ∈ Set.Ioo 0 1) :
    qInv ε₁ < qInv ε₂ ↔ ε₂ < ε₁ :=
  strictAntiOn_qInv.lt_iff_gt h₁ h₂

/-- Continuity of `PaperLib.InformationTheory.qInv` on `(0, 1)`. -/
theorem continuousOn_qInv : ContinuousOn qInv (Set.Ioo 0 1) := by
  have h1 : ContinuousOn (fun ε : ℝ ↦ Real.sqrt 2 * Real.erfInv (1 - 2 * ε)) (Set.Ioo 0 1) :=
    continuousOn_const.mul (Real.continuousOn_erfInv.comp
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      fun ε hε ↦ ⟨by linarith [hε.2], by linarith [hε.1]⟩)
  exact h1.congr fun ε hε ↦ qInv_eq_erfInv hε

/-- Continuity of `PaperLib.InformationTheory.qInv` at every point of `(0, 1)`. -/
theorem continuousAt_qInv {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : ContinuousAt qInv ε :=
  continuousOn_qInv.continuousAt (Ioo_mem_nhds hε.1 hε.2)

/-- Right-hand limit at `0`: $Q^{-1}(\varepsilon) \to +\infty$ as $\varepsilon \to 0^+$. -/
theorem tendsto_qInv_nhdsGT_zero : Filter.Tendsto qInv (𝓝[>] 0) Filter.atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT (qFunc_pos b)] with ε hε
  exact ((lt_qInv_iff_of_mem_Ioo ⟨hε.1, hε.2.trans (qFunc_lt_one b)⟩).2 hε.2).le

/-- Left-hand limit at `1`: $Q^{-1}(\varepsilon) \to -\infty$ as $\varepsilon \to 1^-$. -/
theorem tendsto_qInv_nhdsLT_one : Filter.Tendsto qInv (𝓝[<] 1) Filter.atBot := by
  refine tendsto_atBot.2 fun b ↦ ?_
  filter_upwards [Ioo_mem_nhdsLT (qFunc_lt_one b)] with ε hε
  exact ((qInv_lt_iff_of_mem_Ioo ⟨(qFunc_pos b).trans hε.1, hε.2⟩).2 hε.1).le

/-- On `(0, 1)`, `PaperLib.InformationTheory.qInv` has derivative
$-(\phi(Q^{-1}(\varepsilon)))^{-1}$. -/
theorem hasDerivAt_qInv {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    HasDerivAt qInv (-(ProbabilityTheory.gaussianPDFReal 0 1 (qInv ε))⁻¹) ε := by
  have hφ_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1 (qInv ε) :=
    gaussianPDFReal_pos 0 1 (qInv ε) one_ne_zero
  have hderiv : HasDerivAt qFunc (-ProbabilityTheory.gaussianPDFReal 0 1 (qInv ε)) (qInv ε) :=
    hasDerivAt_qFunc (qInv ε)
  have hinv := hderiv.of_local_left_inverse (continuousAt_qInv hε) (neg_ne_zero.mpr hφ_pos.ne')
    (Filter.eventually_of_mem (Ioo_mem_nhds hε.1 hε.2) fun z hz ↦ qFunc_qInv hz)
  simpa only [inv_neg] using hinv

/-- On `(0, 1/2)`, `PaperLib.InformationTheory.qInv` is strictly convex. -/
theorem strictConvexOn_qInv : StrictConvexOn ℝ (Set.Ioo 0 (1 / 2)) qInv := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 (1 / 2))
    (continuousOn_qInv.mono fun ε hε ↦ ⟨hε.1, hε.2.trans (by norm_num)⟩) ?_
  rw [interior_Ioo]
  intro ε₁ h₁ ε₂ h₂ hlt
  have h₁' : ε₁ ∈ Set.Ioo 0 1 := ⟨h₁.1, h₁.2.trans (by norm_num)⟩
  have h₂' : ε₂ ∈ Set.Ioo 0 1 := ⟨h₂.1, h₂.2.trans (by norm_num)⟩
  rw [(hasDerivAt_qInv h₁').deriv, (hasDerivAt_qInv h₂').deriv]
  have hq_pos : 0 < qInv ε₂ := qInv_pos_of_mem_Ioo h₂
  have hq_lt : qInv ε₂ < qInv ε₁ := strictAntiOn_qInv h₁' h₂' hlt
  have hsq_lt : qInv ε₂ ^ 2 < qInv ε₁ ^ 2 := sq_lt_sq' (by linarith) hq_lt
  have hφ_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1 (qInv ε₁) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hφ_lt : ProbabilityTheory.gaussianPDFReal 0 1 (qInv ε₁) <
      ProbabilityTheory.gaussianPDFReal 0 1 (qInv ε₂) := by
    simp only [TauCeti.Probability.gaussianPDFReal_zero_one]
    gcongr
  exact neg_lt_neg (inv_strictAnti₀ hφ_pos hφ_lt)

/-- Derivative of the exponent-parametrized inverse tail function
$\vartheta \mapsto Q^{-1}(e^{-n\vartheta})$ whenever $e^{-n\vartheta} \in (0, 1)$. -/
theorem hasDerivAt_qInv_exp_neg {n : ℕ} {ϑ : ℝ}
    (hϑ : Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t : ℝ ↦ qInv (Real.exp (-(n : ℝ) * t)))
      ((n : ℝ) * Real.exp (-(n : ℝ) * ϑ) /
        ProbabilityTheory.gaussianPDFReal 0 1 (qInv (Real.exp (-(n : ℝ) * ϑ)))) ϑ := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t))
      (-(n : ℝ) * Real.exp (-(n : ℝ) * ϑ)) ϑ :=
    (((hasDerivAt_id' ϑ).const_mul (-(n : ℝ))).exp).congr_deriv (by ring)
  have hcomp := (hasDerivAt_qInv hϑ).comp ϑ hexp
  refine hcomp.congr_deriv ?_
  have hφ_ne : ProbabilityTheory.gaussianPDFReal 0 1 (qInv (Real.exp (-(n : ℝ) * ϑ))) ≠ 0 :=
    (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  field_simp [hφ_ne]

/-- Derivative of $\vartheta \mapsto Q^{-1}(e^{-n\vartheta})$ for positive blocklength `n > 0`
and positive error exponent `ϑ > 0`. -/
theorem hasDerivAt_qInv_exp_neg_of_pos {n : ℕ} (hn : 0 < n) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    HasDerivAt (fun t : ℝ ↦ qInv (Real.exp (-(n : ℝ) * t)))
      ((n : ℝ) * Real.exp (-(n : ℝ) * ϑ) /
        ProbabilityTheory.gaussianPDFReal 0 1 (qInv (Real.exp (-(n : ℝ) * ϑ)))) ϑ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact hasDerivAt_qInv_exp_neg ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩

/-- Strict concavity of $\vartheta \mapsto Q^{-1}(e^{-n\vartheta})$ on the half-line where
$e^{-n\vartheta} \in (0, 1/2)$ for positive `n > 0`, proved via the second derivative test and
Mills' ratio inequality `PaperLib.InformationTheory.mul_qFunc_lt_gaussianPDFReal`. -/
theorem strictConcaveOn_qInv_exp_neg {n : ℕ} (hn : 0 < n) :
    StrictConcaveOn ℝ {ϑ : ℝ | Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)}
      (fun ϑ : ℝ ↦ qInv (Real.exp (-(n : ℝ) * ϑ))) := by
  let D : Set ℝ := {ϑ : ℝ | Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)}
  let f : ℝ → ℝ := fun ϑ ↦ qInv (Real.exp (-(n : ℝ) * ϑ))
  let f' : ℝ → ℝ := fun ϑ ↦
    (n : ℝ) * Real.exp (-(n : ℝ) * ϑ) / ProbabilityTheory.gaussianPDFReal 0 1 (f ϑ)
  let f'' : ℝ → ℝ := fun ϑ ↦
    (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * ϑ) *
      (f ϑ * Real.exp (-(n : ℝ) * ϑ) - ProbabilityTheory.gaussianPDFReal 0 1 (f ϑ)) /
      (ProbabilityTheory.gaussianPDFReal 0 1 (f ϑ)) ^ 2
  have hD_open : IsOpen D := isOpen_Ioo.preimage (by fun_prop)
  have hD_convex : Convex ℝ D := by
    intro ϑ₁ h₁ ϑ₂ h₂ a b ha hb hab
    simp only [D, Set.mem_ofPred_eq, Set.mem_Ioo, smul_eq_mul]
    refine ⟨Real.exp_pos _, ?_⟩
    rcases le_total ϑ₁ ϑ₂ with hle | hle
    · have h1 : ϑ₁ ≤ a * ϑ₁ + b * ϑ₂ := by
        linarith [mul_le_mul_of_nonneg_left hle hb,
          show a * ϑ₁ + b * ϑ₁ = ϑ₁ by linear_combination ϑ₁ * hab]
      exact (Real.exp_le_exp.mpr (by nlinarith)).trans_lt h₁.2
    · have h1 : ϑ₂ ≤ a * ϑ₁ + b * ϑ₂ := by
        linarith [mul_le_mul_of_nonneg_left hle ha,
          show a * ϑ₂ + b * ϑ₂ = ϑ₂ by linear_combination ϑ₂ * hab]
      exact (Real.exp_le_exp.mpr (by nlinarith)).trans_lt h₂.2
  have hf_deriv : ∀ ϑ ∈ D, HasDerivAt f (f' ϑ) ϑ := fun ϑ hϑ ↦
    hasDerivAt_qInv_exp_neg ⟨hϑ.1, hϑ.2.trans (by norm_num)⟩
  have hf_cont : ContinuousOn f D :=
    fun ϑ hϑ ↦ (hf_deriv ϑ hϑ).continuousAt.continuousWithinAt
  have hf'_deriv : ∀ ϑ ∈ D, HasDerivAt f' (f'' ϑ) ϑ := by
    intro ϑ hϑ
    let p : ℝ → ℝ := fun u ↦ Real.exp (-(n : ℝ) * u)
    let q : ℝ → ℝ := fun u ↦ ProbabilityTheory.gaussianPDFReal 0 1 (f u)
    have hq_ne : q ϑ ≠ 0 := (gaussianPDFReal_pos 0 1 (f ϑ) one_ne_zero).ne'
    have hp : HasDerivAt p (-(n : ℝ) * p ϑ) ϑ :=
      (((hasDerivAt_id' ϑ).const_mul (-(n : ℝ))).exp).congr_deriv (by ring)
    have hq : HasDerivAt q (-(n : ℝ) * f ϑ * p ϑ) ϑ := by
      have hcomp := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (f ϑ)).comp ϑ
        (hf_deriv ϑ hϑ)
      refine hcomp.congr_deriv ?_
      simp only [sub_zero, NNReal.coe_one, div_one, f', p]
      change -f ϑ * ProbabilityTheory.gaussianPDFReal 0 1 (f ϑ) *
        ((n : ℝ) * Real.exp (-(n : ℝ) * ϑ) / ProbabilityTheory.gaussianPDFReal 0 1 (f ϑ)) =
        -(n : ℝ) * f ϑ * Real.exp (-(n : ℝ) * ϑ)
      have hφ_ne : ProbabilityTheory.gaussianPDFReal 0 1 (f ϑ) ≠ 0 :=
        (gaussianPDFReal_pos 0 1 (f ϑ) one_ne_zero).ne'
      field_simp [hφ_ne]
    have hdiv := (hp.div hq hq_ne).const_mul (n : ℝ)
    convert hdiv using 1
    · ext u
      simp only [f', p, q, Pi.div_apply]
      ring
    · simp only [f'', p, q]
      ring
  refine strictConcaveOn_of_deriv2_neg' hD_convex hf_cont fun ϑ hϑ ↦ ?_
  have hev : deriv f =ᶠ[𝓝 ϑ] f' :=
    Filter.eventually_of_mem (hD_open.mem_nhds hϑ) fun u hu ↦ (hf_deriv u hu).deriv
  have hf2 : (deriv^[2] f) ϑ = f'' ϑ :=
    ((hf'_deriv ϑ hϑ).congr_of_eventuallyEq hev).deriv
  rw [hf2]
  have hϑ_Ioo : Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 1 := ⟨hϑ.1, hϑ.2.trans (by norm_num)⟩
  have hmills : f ϑ * Real.exp (-(n : ℝ) * ϑ) -
      ProbabilityTheory.gaussianPDFReal 0 1 (f ϑ) < 0 := by
    have h := mul_qFunc_lt_gaussianPDFReal (f ϑ)
    rw [show qFunc (f ϑ) = Real.exp (-(n : ℝ) * ϑ) from qFunc_qInv hϑ_Ioo] at h
    linarith
  have hφ_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1 (f ϑ) :=
    gaussianPDFReal_pos 0 1 (f ϑ) one_ne_zero
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hmills) (sq_pos_of_pos hφ_pos)

/-! ### Asymptotics of the inverse Q-function -/

/-- Logarithmic tail asymptotic: $\log Q(x) / x^2 \to -1 / 2$ as $x \to +\infty$. -/
theorem tendsto_log_qFunc_div_sq_atTop :
    Filter.Tendsto (fun x : ℝ ↦ Real.log (qFunc x) / x ^ 2) Filter.atTop (nhds (-1 / 2)) := by
  let c : ℝ := Real.log (Real.sqrt (2 * Real.pi))
  have hupper : ∀ᶠ x : ℝ in atTop, Real.log (qFunc x) / x ^ 2 ≤ -c / x ^ 2 - 1 / 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hq_le : qFunc x ≤ ProbabilityTheory.gaussianPDFReal 0 1 x :=
      (qFunc_lt_gaussianPDFReal_div hx_pos).le.trans
        (div_le_self (gaussianPDFReal_nonneg 0 1 x) hx)
    have hlog_le : Real.log (qFunc x) ≤ -c - x ^ 2 / 2 := by
      have h1 := Real.log_le_log (qFunc_pos x) hq_le
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_pos _).ne',
        Real.log_inv, Real.log_exp] at h1
      linarith [show c = Real.log (Real.sqrt (2 * Real.pi)) from rfl]
    rw [div_le_iff₀ (sq_pos_of_pos hx_pos)]
    have hx2 : x ^ 2 ≠ 0 := (sq_pos_of_pos hx_pos).ne'
    calc Real.log (qFunc x) ≤ -c - x ^ 2 / 2 := hlog_le
      _ = (-c / x ^ 2 - 1 / 2) * x ^ 2 := by field_simp [hx2]
  have hlower : ∀ᶠ x : ℝ in atTop,
      -(Real.log x / x ^ 2) - c / x ^ 2 - (1 + 1 / x) ^ 2 / 2 ≤ Real.log (qFunc x) / x ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hdiv_le : 1 / x ≤ 1 := div_le_one_of_le₀ hx hx_pos.le
    have hφ_le : ProbabilityTheory.gaussianPDFReal 0 1 (x + 1) ≤
        ProbabilityTheory.gaussianPDFReal 0 1 (x + 1 / x) :=
      TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
        (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) (by linarith)
    have hφ_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1 (x + 1) :=
      gaussianPDFReal_pos 0 1 (x + 1) one_ne_zero
    have hprod_le : (1 / x) * ProbabilityTheory.gaussianPDFReal 0 1 (x + 1) ≤ qFunc x :=
      (mul_le_mul_of_nonneg_left hφ_le (by positivity)).trans (lower_bound_qFunc hx_pos)
    have hlog_ge : -Real.log x - c - (x + 1) ^ 2 / 2 ≤ Real.log (qFunc x) := by
      have h1 := Real.log_le_log (mul_pos (by positivity) hφ_pos) hprod_le
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        Real.log_mul (by positivity) (mul_ne_zero
          (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_pos _).ne'),
        Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_pos _).ne',
        one_div, Real.log_inv, Real.log_inv, Real.log_exp] at h1
      linarith [show c = Real.log (Real.sqrt (2 * Real.pi)) from rfl]
    rw [le_div_iff₀ (sq_pos_of_pos hx_pos)]
    calc (-(Real.log x / x ^ 2) - c / x ^ 2 - (1 + 1 / x) ^ 2 / 2) * x ^ 2
        = -Real.log x - c - (x + 1) ^ 2 / 2 := by field_simp [hx_ne]
      _ ≤ Real.log (qFunc x) := hlog_ge
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x ^ 2) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := 2) (by norm_num)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _hx
    rw [Real.rpow_two]
  have hpow2 : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
    tendsto_pow_atTop (α := ℝ) (by norm_num)
  have hc_div : Tendsto (fun x : ℝ ↦ c / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow2
  have hinv_x : Tendsto (fun x : ℝ ↦ (1 + 1 / x) ^ 2 / 2) atTop (𝓝 (1 / 2)) := by
    have h : Tendsto (fun x : ℝ ↦ ((1 : ℝ) + 1 / x) ^ 2 / 2) atTop (𝓝 (((1 : ℝ) + 0) ^ 2 / 2)) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).pow 2).div_const 2
    simpa using h
  have htend_upper : Tendsto (fun x : ℝ ↦ -c / x ^ 2 - 1 / 2) atTop (𝓝 (-1 / 2)) := by
    have h := hc_div.neg.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    simpa [neg_div] using h
  have htend_lower :
      Tendsto (fun x : ℝ ↦ -(Real.log x / x ^ 2) - c / x ^ 2 - (1 + 1 / x) ^ 2 / 2)
        atTop (𝓝 (-1 / 2)) := by
    have h := (hlog_div.neg.sub hc_div).sub hinv_x
    rw [show (-1 / 2 : ℝ) = -0 - 0 - 1 / 2 by norm_num]
    exact h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lower htend_upper hlower hupper

/-- Asymptotic equivalence of the inverse $Q$-function on exponential tails:
$Q^{-1}(e^{-x}) / \sqrt{2x} \to 1$ as $x \to +\infty$. -/
theorem tendsto_qInv_exp_neg_div_sqrt :
    Filter.Tendsto (fun x : ℝ ↦ qInv (Real.exp (-x)) / Real.sqrt (2 * x))
      Filter.atTop (nhds 1) := by
  have hexp_nhds : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
      Eventually.of_forall fun x ↦ Real.exp_pos (-x)⟩
  have hqinv_top : Tendsto (fun x : ℝ ↦ qInv (Real.exp (-x))) atTop atTop :=
    tendsto_qInv_nhdsGT_zero.comp hexp_nhds
  have hcomp : Tendsto (fun x : ℝ ↦
      Real.log (qFunc (qInv (Real.exp (-x)))) / (qInv (Real.exp (-x))) ^ 2)
      atTop (𝓝 (-1 / 2)) :=
    tendsto_log_qFunc_div_sq_atTop.comp hqinv_top
  have hneg_div : Tendsto (fun x : ℝ ↦ -x / (qInv (Real.exp (-x))) ^ 2)
      atTop (𝓝 (-1 / 2)) := by
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx_Ioo : Real.exp (-x) ∈ Set.Ioo 0 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
    rw [qFunc_qInv hx_Ioo, Real.log_exp]
  have htwo_div : Tendsto (fun x : ℝ ↦ 2 * x / (qInv (Real.exp (-x))) ^ 2) atTop (𝓝 1) := by
    have h := hneg_div.const_mul (-2 : ℝ)
    have h' : Tendsto (fun x : ℝ ↦ (-2 : ℝ) * (-x / (qInv (Real.exp (-x))) ^ 2))
        atTop (𝓝 1) := by
      convert h using 2
      ring
    exact h'.congr fun x ↦ by ring
  have hsqrt : Tendsto (fun x : ℝ ↦ Real.sqrt (2 * x) / qInv (Real.exp (-x))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt (2 * x / (qInv (Real.exp (-x))) ^ 2))
        atTop (𝓝 (Real.sqrt 1)) :=
      continuous_sqrt.continuousAt.tendsto.comp htwo_div
    rw [Real.sqrt_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hqinv_top.eventually (eventually_gt_atTop 0)]
      with x hx hqx
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hqx.le]
  have hinv := hsqrt.inv₀ one_ne_zero
  rw [inv_one] at hinv
  exact hinv.congr fun x ↦ inv_div _ _

/-! ### Normal-approximation rate and curvature -/

/-- The second-order normal-approximation coding rate at blocklength `n`, capacity `C`, channel
dispersion `V`, and target block error probability `ε`:
$R(n, C, V, \varepsilon) = C - \sqrt{V / n}\,Q^{-1}(\varepsilon)$. -/
def normalApproxRate (n : ℕ) (C V ε : ℝ) : ℝ :=
  C - Real.sqrt (V / n) * qInv ε

/-- Definitional unfolding of `PaperLib.InformationTheory.normalApproxRate`. -/
theorem normalApproxRate_def (n : ℕ) (C V ε : ℝ) :
    normalApproxRate n C V ε = C - Real.sqrt (V / n) * qInv ε := by rfl

/-- At error probability `1 / 2`, the normal-approximation rate equals the capacity `C`. -/
theorem normalApproxRate_half (n : ℕ) (C V : ℝ) :
    normalApproxRate n C V (1 / 2) = C := by
  rw [normalApproxRate_def, qInv_half, mul_zero, sub_zero]

/-- Simp-normal form at `2⁻¹`: `normalApproxRate n C V 2⁻¹ = C`. -/
@[simp]
theorem normalApproxRate_inv_two (n : ℕ) (C V : ℝ) :
    normalApproxRate n C V 2⁻¹ = C := by
  simp [normalApproxRate_def]

/-- At blocklength `n = 0`, the totalized normal-approximation rate reduces to `C`. -/
@[simp]
theorem normalApproxRate_zero_blocklength (C V ε : ℝ) :
    normalApproxRate 0 C V ε = C := by
  simp [normalApproxRate_def]

/-- At zero dispersion `V = 0`, the normal-approximation rate reduces to `C`. -/
@[simp]
theorem normalApproxRate_zero_var (n : ℕ) (C ε : ℝ) :
    normalApproxRate n C 0 ε = C := by
  simp [normalApproxRate_def]

/-- For positive blocklength `n > 0`, positive dispersion `V > 0`, and error probability
`ε ∈ (0, 1/2)`, the normal-approximation rate is strictly below capacity `C`. -/
theorem normalApproxRate_lt_capacity {n : ℕ} {C V ε : ℝ} (hn : 0 < n) (hV : 0 < V)
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) :
    normalApproxRate n C V ε < C := by
  rw [normalApproxRate_def, sub_lt_self_iff]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hV (Nat.cast_pos.mpr hn))) (qInv_pos_of_mem_Ioo hε)

/-- For `n > 0` and `V > 0`, `PaperLib.InformationTheory.normalApproxRate n C V` is strictly
increasing in the error probability `ε ∈ (0, 1)`. -/
theorem strictMonoOn_normalApproxRate {n : ℕ} {C V : ℝ} (hn : 0 < n) (hV : 0 < V) :
    StrictMonoOn (normalApproxRate n C V) (Set.Ioo 0 1) := by
  intro ε₁ h₁ ε₂ h₂ hlt
  have hs : 0 < Real.sqrt (V / n) := Real.sqrt_pos.mpr (div_pos hV (Nat.cast_pos.mpr hn))
  rw [normalApproxRate_def, normalApproxRate_def]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (strictAntiOn_qInv h₁ h₂ hlt) hs) C

/-- Error-exponent parametrization of the normal-approximation rate:
$\vartheta \mapsto R(n, C, V, e^{-n\vartheta})$. -/
def normalApproxRateByExp (n : ℕ) (C V ϑ : ℝ) : ℝ :=
  normalApproxRate n C V (Real.exp (-(n : ℝ) * ϑ))

/-- Definitional unfolding of `PaperLib.InformationTheory.normalApproxRateByExp`. -/
theorem normalApproxRateByExp_def (n : ℕ) (C V ϑ : ℝ) :
    normalApproxRateByExp n C V ϑ = normalApproxRate n C V (Real.exp (-(n : ℝ) * ϑ)) := by rfl

/-- Normal-approximation rate inversion equivalence: for `n > 0`, `V > 0`, and `ε ∈ (0, 1)`,
$Q((C - R) / \sqrt{V / n}) = \varepsilon \iff R = R(n, C, V, \varepsilon)$. -/
theorem qFunc_sub_div_eq_iff {n : ℕ} {C V R ε : ℝ} (hn : 0 < n) (hV : 0 < V)
    (hε : ε ∈ Set.Ioo 0 1) :
    qFunc ((C - R) / Real.sqrt (V / n)) = ε ↔ R = normalApproxRate n C V ε := by
  have hs_ne : Real.sqrt (V / n) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hV (Nat.cast_pos.mpr hn))).ne'
  rw [← qInv_eq_iff_of_mem_Ioo hε, eq_comm, div_eq_iff hs_ne, normalApproxRate_def]
  constructor <;> intro h <;> linarith

/-- Strict convexity of the normal-approximation rate as a function of the error exponent `ϑ` on
the domain where $e^{-n\vartheta} \in (0, 1/2)$, for `n > 0` and `V > 0`. -/
theorem strictConvexOn_normalApproxRateByExp {n : ℕ} {C V : ℝ} (hn : 0 < n) (hV : 0 < V) :
    StrictConvexOn ℝ {ϑ : ℝ | Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)}
      (normalApproxRateByExp n C V) := by
  have hc : 0 < Real.sqrt (V / n) := Real.sqrt_pos.mpr (div_pos hV (Nat.cast_pos.mpr hn))
  have hg := strictConcaveOn_qInv_exp_neg hn
  refine ⟨hg.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := hg.2 hx hy hxy ha hb hab
  simp only [normalApproxRateByExp, normalApproxRate, smul_eq_mul] at hlt ⊢
  nlinarith [show a * C + b * C = C by linear_combination C * hab]

/-- Strict concavity of the normal-approximation rate `normalApproxRate n C V` as a function of
the error probability `ε ∈ (0, 1/2)`, for `n > 0` and `V > 0`. -/
theorem strictConcaveOn_normalApproxRate {n : ℕ} {C V : ℝ} (hn : 0 < n) (hV : 0 < V) :
    StrictConcaveOn ℝ (Set.Ioo 0 (1 / 2)) (normalApproxRate n C V) := by
  have hc : 0 < Real.sqrt (V / n) := Real.sqrt_pos.mpr (div_pos hV (Nat.cast_pos.mpr hn))
  have hg := strictConvexOn_qInv
  refine ⟨hg.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := hg.2 hx hy hxy ha hb hab
  simp only [normalApproxRate, smul_eq_mul] at hlt ⊢
  nlinarith [show a * C + b * C = C by linear_combination C * hab]

/-- Strict convexity of the asymptotic rate-exponent curve
$\vartheta \mapsto C - \sqrt{2V\vartheta}$ on `(0, ∞)` for positive dispersion `V > 0`. -/
theorem strictConvexOn_normalApproxRateAsymp {C V : ℝ} (hV : 0 < V) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun ϑ : ℝ ↦ C - Real.sqrt (2 * V * ϑ)) := by
  have hderiv : ∀ ϑ ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ C - Real.sqrt (2 * V * t))
        (-(V / Real.sqrt (2 * V * ϑ))) ϑ := by
    intro ϑ (hϑ : 0 < ϑ)
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * V * t) (2 * V) ϑ := by
      simpa using (hasDerivAt_id' ϑ).const_mul (2 * V)
    have hsqrt := (hlin.sqrt (by positivity)).const_sub C
    refine hsqrt.congr_deriv ?_
    have hs_ne : Real.sqrt (2 * V * ϑ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hs_ne]
  have hcont : ContinuousOn (fun ϑ : ℝ ↦ C - Real.sqrt (2 * V * ϑ)) (Set.Ioi 0) :=
    fun ϑ hϑ ↦ (hderiv ϑ hϑ).continuousAt.continuousWithinAt
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) hcont ?_
  rw [interior_Ioi]
  intro ϑ₁ (h₁ : 0 < ϑ₁) ϑ₂ (h₂ : 0 < ϑ₂) hlt
  rw [(hderiv ϑ₁ h₁).deriv, (hderiv ϑ₂ h₂).deriv]
  have hs₁ : 0 < Real.sqrt (2 * V * ϑ₁) := Real.sqrt_pos.mpr (by positivity)
  have hs_lt : Real.sqrt (2 * V * ϑ₁) < Real.sqrt (2 * V * ϑ₂) :=
    Real.sqrt_lt_sqrt (by positivity) (by gcongr)
  exact neg_lt_neg (div_lt_div_of_pos_left hV hs₁ hs_lt)

end PaperLib.InformationTheory
