module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Kaniadakis Deformed Functions, Classical Kaniadakis Entropy, and Kernel Concavity

This module defines the one-parameter Kaniadakis deformed exponential and logarithm (`exp_α` and
`ln_α`), the Kaniadakis entropy kernel `kaniadakisKernel`, and the discrete classical Kaniadakis
entropy `pmfKaniadakisEntropy` on finite probability mass functions, and develops the differential
calculus, strict concavity, interior critical-point bounds, and chord-slope antitonicity of
`kaniadakisKernel`.

## Main declarations

- `InformationTheory.kaniadakisExp`, `InformationTheory.kaniadakisExp_def`,
  `InformationTheory.kaniadakisExp_zero_param`, `InformationTheory.kaniadakisExp_zero`,
  `InformationTheory.kaniadakisExp_pos`, `InformationTheory.kaniadakisExp_eq_rpow`.
- `InformationTheory.kaniadakisLog`, `InformationTheory.kaniadakisLog_def`,
  `InformationTheory.kaniadakisLog_zero_param`, `InformationTheory.kaniadakisLog_one`,
  `InformationTheory.kaniadakisExp_kaniadakisLog`, `InformationTheory.kaniadakisLog_kaniadakisExp`.
- `InformationTheory.kaniadakisKernel`, `InformationTheory.kaniadakisKernel_def`,
  `InformationTheory.kaniadakisKernel_of_pos`, `InformationTheory.kaniadakisKernel_of_nonpos`,
  `InformationTheory.kaniadakisKernel_zero`, `InformationTheory.kaniadakisKernel_one`,
  `InformationTheory.kaniadakisKernel_of_neg`, `InformationTheory.kaniadakisKernel_neg_param`,
  `InformationTheory.kaniadakisKernel_eq_neg_mul_kaniadakisLog`,
  `InformationTheory.kaniadakisKernel_eq_two_mul_sinh`,
  `InformationTheory.kaniadakisKernel_div_self`,
  `InformationTheory.kaniadakisKernel_nonneg_of_le_one`,
  `InformationTheory.kaniadakisKernel_pos_of_Ioo`.
- `InformationTheory.pmfKaniadakisEntropy`, `InformationTheory.pmfKaniadakisEntropy_def`,
  `InformationTheory.pmfKaniadakisEntropy_zero_param`,
  `InformationTheory.pmfKaniadakisEntropy_of_ne_zero`,
  `InformationTheory.pmfKaniadakisEntropy_pure`, `InformationTheory.pmfKaniadakisEntropy_nonneg`.
- `InformationTheory.hasDerivAt_kaniadakisKernel`,
  `InformationTheory.deriv_kaniadakisKernel_of_pos`,
  `InformationTheory.continuous_kaniadakisKernel`.
- `InformationTheory.kaniadakisCritPoint`, `InformationTheory.kaniadakisCritPoint_def`,
  `InformationTheory.kaniadakisCritPoint_of_mem_Ioo`,
  `InformationTheory.kaniadakisCritPoint_of_notMem_Ioo`,
  `InformationTheory.kaniadakisCritPoint_zero`, `InformationTheory.kaniadakisCritPoint_one`,
  `InformationTheory.kaniadakisCritPoint_pos`,
  `InformationTheory.deriv_kaniadakisKernel_eq_zero_iff`,
  `InformationTheory.deriv_kaniadakisKernel_pos_iff`,
  `InformationTheory.deriv_kaniadakisKernel_neg_iff`,
  `InformationTheory.kaniadakisCritPoint_lt_exp_neg_one`,
  `InformationTheory.kaniadakisCritPoint_lt_half`,
  `InformationTheory.tendsto_kaniadakisCritPoint_nhdsGT_zero`.
- `InformationTheory.strictConcaveOn_kaniadakisKernel`,
  `InformationTheory.strictMonoOn_kaniadakisKernel_Icc`,
  `InformationTheory.strictAntiOn_kaniadakisKernel_Ici`,
  `InformationTheory.strictAntiOn_kaniadakisKernel_Ici_half`,
  `InformationTheory.isMaxOn_kaniadakisKernel_Ici`.
- `InformationTheory.kaniadakisKernel_div_self_strictAntiOn`,
  `InformationTheory.kaniadakisKernel_ge_mul_of_mem_Icc`,
  `InformationTheory.kaniadakisKernel_gt_mul_of_mem_Ioo`.

## Formalization Notes

None.

## References

* Narayan S Iyer, Shraddha Sharma, *Quantum-Kaniadakis entropy as a measure of quantum
  correlations through implicit bounds*, arXiv:2510.07241 (2025) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter

namespace InformationTheory

/-! ### Section 1: Kaniadakis Deformed Functions and Discrete Entropy -/

section DeformedFunctions

/-- The Kaniadakis $\alpha$-deformed exponential function $\exp_\alpha(x)$, equal to
$\exp(\alpha^{-1} \mathrm{arsinh}(\alpha x))$ for $\alpha \neq 0$ and $\exp(x)$ for $\alpha = 0$.
-/
def kaniadakisExp (α x : ℝ) : ℝ :=
  if α = 0 then Real.exp x else Real.exp (α⁻¹ * Real.arsinh (α * x))

/-- Definitional unfolding of `InformationTheory.kaniadakisExp`. -/
theorem kaniadakisExp_def (α x : ℝ) :
    kaniadakisExp α x =
      if α = 0 then Real.exp x else Real.exp (α⁻¹ * Real.arsinh (α * x)) := by rfl

/-- At parameter $\alpha = 0$, `kaniadakisExp 0 x` reduces to `Real.exp x`. -/
@[simp, grind =]
theorem kaniadakisExp_zero_param (x : ℝ) : kaniadakisExp 0 x = Real.exp x := by
  simp [kaniadakisExp_def]

/-- For every parameter $\alpha \in \mathbb{R}$, $\exp_\alpha(0) = 1$. -/
@[simp]
theorem kaniadakisExp_zero (α : ℝ) : kaniadakisExp α 0 = 1 := by
  by_cases hα : α = 0
  · simp [hα]
  · simp [kaniadakisExp_def, hα]

/-- The Kaniadakis deformed exponential is strictly positive everywhere on $\mathbb{R}$. -/
theorem kaniadakisExp_pos (α x : ℝ) : 0 < kaniadakisExp α x := by
  rw [kaniadakisExp_def]
  split_ifs <;> exact Real.exp_pos _

/-- Power representation $\exp_\alpha(x) = (\sqrt{1 + \alpha^2 x^2} + \alpha x)^{1/\alpha}$ for
nonzero $\alpha$. -/
theorem kaniadakisExp_eq_rpow {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    kaniadakisExp α x = (√(1 + α ^ 2 * x ^ 2) + α * x) ^ α⁻¹ := by
  have hexp : √(1 + α ^ 2 * x ^ 2) + α * x = Real.exp (Real.arsinh (α * x)) := by
    rw [Real.exp_arsinh]
    ring_nf
  have hpos : 0 < √(1 + α ^ 2 * x ^ 2) + α * x := hexp ▸ Real.exp_pos _
  rw [kaniadakisExp_def, ite_eq_right hα, Real.rpow_def_of_pos hpos, hexp, Real.log_exp, mul_comm]

/-- The Kaniadakis $\alpha$-deformed logarithm $\ln_\alpha(x)$, equal to
$\frac{x^\alpha - x^{-\alpha}}{2\alpha}$ for $\alpha \neq 0$ and $\log x$ for $\alpha = 0$. -/
def kaniadakisLog (α x : ℝ) : ℝ :=
  if α = 0 then Real.log x else (2 * α)⁻¹ * (x ^ α - x ^ (-α))

/-- Definitional unfolding of `InformationTheory.kaniadakisLog`. -/
theorem kaniadakisLog_def (α x : ℝ) :
    kaniadakisLog α x =
      if α = 0 then Real.log x else (2 * α)⁻¹ * (x ^ α - x ^ (-α)) := by rfl

/-- At parameter $\alpha = 0$, `kaniadakisLog 0 x` reduces to `Real.log x`. -/
@[simp, grind =]
theorem kaniadakisLog_zero_param (x : ℝ) : kaniadakisLog 0 x = Real.log x := by
  simp [kaniadakisLog_def]

/-- For every parameter $\alpha \in \mathbb{R}$, $\ln_\alpha(1) = 0$. -/
@[simp]
theorem kaniadakisLog_one (α : ℝ) : kaniadakisLog α 1 = 0 := by
  by_cases hα : α = 0
  · simp [hα]
  · simp [kaniadakisLog_def, hα]

/-- Right-inverse identity $\exp_\alpha(\ln_\alpha(x)) = x$ for $x > 0$. -/
theorem kaniadakisExp_kaniadakisLog (α : ℝ) {x : ℝ} (hx : 0 < x) :
    kaniadakisExp α (kaniadakisLog α x) = x := by
  by_cases hα : α = 0
  · subst hα; simp [Real.exp_log hx]
  · rw [kaniadakisExp_def, kaniadakisLog_def, ite_eq_right hα, ite_eq_right hα]
    have hsinh : α * ((2 * α)⁻¹ * (x ^ α - x ^ (-α))) = Real.sinh (α * Real.log x) := by
      rw [Real.sinh_eq, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx,
        mul_comm (Real.log x) α, mul_comm (Real.log x) (-α), neg_mul]
      field_simp
    rw [hsinh, Real.arsinh_sinh, inv_mul_cancel_left₀ hα, Real.exp_log hx]

/-- Left-inverse identity $\ln_\alpha(\exp_\alpha(x)) = x$ for all $x \in \mathbb{R}$. -/
theorem kaniadakisLog_kaniadakisExp (α x : ℝ) :
    kaniadakisLog α (kaniadakisExp α x) = x := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [kaniadakisLog_def, kaniadakisExp_def, ite_eq_right hα, ite_eq_right hα]
    set u : ℝ := Real.arsinh (α * x)
    have hp1 : Real.exp (α⁻¹ * u) ^ α = Real.exp u := by
      rw [← Real.exp_mul, show α⁻¹ * u * α = u by field_simp]
    have hp2 : Real.exp (α⁻¹ * u) ^ (-α) = Real.exp (-u) := by
      rw [← Real.exp_mul, show α⁻¹ * u * -α = -u by field_simp]
    have hsinh : Real.exp u - Real.exp (-u) = 2 * Real.sinh u := by
      rw [Real.sinh_eq]; ring
    rw [hp1, hp2, hsinh, Real.sinh_arsinh]
    field_simp

/-- The Kaniadakis entropy kernel $x \mapsto x^{1 - \alpha} - x^{1 + \alpha}$ for $x > 0$,
extended by $0$ on $(-\infty, 0]$ so that the endpoint convention $0 \ln_\alpha(0) = 0$ holds
across all parameters $\alpha \in \mathbb{R}$. -/
def kaniadakisKernel (α x : ℝ) : ℝ :=
  if 0 < x then x ^ (1 - α) - x ^ (1 + α) else 0

/-- Definitional unfolding of `InformationTheory.kaniadakisKernel`. -/
theorem kaniadakisKernel_def (α x : ℝ) :
    kaniadakisKernel α x = if 0 < x then x ^ (1 - α) - x ^ (1 + α) else 0 := by rfl

/-- Evaluation of `InformationTheory.kaniadakisKernel` on strictly positive arguments $x > 0$. -/
theorem kaniadakisKernel_of_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    kaniadakisKernel α x = x ^ (1 - α) - x ^ (1 + α) := by
  simp [kaniadakisKernel_def, hx]

/-- Vanishing of `InformationTheory.kaniadakisKernel` on nonpositive arguments $x \le 0$. -/
theorem kaniadakisKernel_of_nonpos (α : ℝ) {x : ℝ} (hx : x ≤ 0) :
    kaniadakisKernel α x = 0 := by
  simp [kaniadakisKernel_def, hx.not_gt]

/-- For every $\alpha \in \mathbb{R}$, `kaniadakisKernel α 0 = 0`. -/
@[simp]
theorem kaniadakisKernel_zero (α : ℝ) : kaniadakisKernel α 0 = 0 :=
  kaniadakisKernel_of_nonpos α le_rfl

/-- For every $\alpha \in \mathbb{R}$, `kaniadakisKernel α 1 = 0`. -/
@[simp]
theorem kaniadakisKernel_one (α : ℝ) : kaniadakisKernel α 1 = 0 := by
  simp [kaniadakisKernel_of_pos α zero_lt_one]

/-- Vanishing of `InformationTheory.kaniadakisKernel` on strictly negative arguments $x < 0$. -/
theorem kaniadakisKernel_of_neg (α : ℝ) {x : ℝ} (hx : x < 0) :
    kaniadakisKernel α x = 0 :=
  kaniadakisKernel_of_nonpos α hx.le

/-- Oddness of `InformationTheory.kaniadakisKernel` in the deformation parameter:
`kaniadakisKernel (-α) x = -kaniadakisKernel α x`. -/
theorem kaniadakisKernel_neg_param (α x : ℝ) :
    kaniadakisKernel (-α) x = -kaniadakisKernel α x := by
  by_cases hx : 0 < x
  · simp [kaniadakisKernel_of_pos, hx, sub_eq_add_neg, add_comm]
  · simp [kaniadakisKernel_of_nonpos, le_of_not_gt hx]

/-- Identity relating `kaniadakisKernel α x` to `-2 α x ln_α(x)` for $x > 0$ and $\alpha \neq 0$.
-/
theorem kaniadakisKernel_eq_neg_mul_kaniadakisLog {α x : ℝ} (hx : 0 < x) (hα : α ≠ 0) :
    kaniadakisKernel α x = -(2 * α * x * kaniadakisLog α x) := by
  rw [kaniadakisKernel_of_pos α hx, kaniadakisLog_def, ite_eq_right hα,
    sub_eq_add_neg 1 α, Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
  field_simp
  ring

/-- Hyperbolic sine representation `kaniadakisKernel α x = 2 * x * Real.sinh (-α * Real.log x)` for
$x > 0$. -/
theorem kaniadakisKernel_eq_two_mul_sinh (α : ℝ) {x : ℝ} (hx : 0 < x) :
    kaniadakisKernel α x = 2 * x * Real.sinh (-α * Real.log x) := by
  rw [kaniadakisKernel_of_pos α hx, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx,
    Real.sinh_eq, show Real.log x * (1 - α) = Real.log x + -α * Real.log x by ring,
    show Real.log x * (1 + α) = Real.log x + -(-α * Real.log x) by ring,
    Real.exp_add, Real.exp_add, Real.exp_log hx]
  ring

/-- Ratio identity `kaniadakisKernel α x / x = x ^ (-α) - x ^ α` for $x > 0$. -/
theorem kaniadakisKernel_div_self (α : ℝ) {x : ℝ} (hx : 0 < x) :
    kaniadakisKernel α x / x = x ^ (-α) - x ^ α := by
  rw [kaniadakisKernel_of_pos α hx, sub_eq_add_neg 1 α, Real.rpow_add hx, Real.rpow_add hx,
    Real.rpow_one, ← mul_sub, mul_div_cancel_left₀ _ hx.ne']

/-- Nonnegativity of `kaniadakisKernel α x` for $\alpha \ge 0$ and $x \le 1$. -/
theorem kaniadakisKernel_nonneg_of_le_one {α x : ℝ} (hα : 0 ≤ α) (hx : x ≤ 1) :
    0 ≤ kaniadakisKernel α x := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [kaniadakisKernel_of_nonpos α hx0]
  · rw [kaniadakisKernel_eq_two_mul_sinh α hx0]
    exact mul_nonneg (by positivity)
      (Real.sinh_nonneg_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hα)
        (Real.log_nonpos hx0.le hx)))

/-- Strict positivity of `kaniadakisKernel α x` for $\alpha > 0$ and $x \in (0, 1)$. -/
theorem kaniadakisKernel_pos_of_Ioo {α x : ℝ} (hα : 0 < α) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < kaniadakisKernel α x := by
  rw [kaniadakisKernel_eq_two_mul_sinh α hx0]
  exact mul_pos (by positivity)
    (Real.sinh_pos_iff.mpr (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hα) (Real.log_neg hx0 hx1)))

end DeformedFunctions

section DiscreteEntropy

/-- Discrete classical Kaniadakis $\alpha$-entropy of a probability mass function `p : PMF X` on a
finite type `X`, reducing to Shannon entropy at $\alpha = 0$ and given by
$(2\alpha)^{-1} \sum_{x \in X} \bigl(p(x)^{1 - \alpha} - p(x)^{1 + \alpha}\bigr)$ for
$\alpha \neq 0$. -/
def pmfKaniadakisEntropy {X : Type*} [Fintype X] (α : ℝ) (p : PMF X) : ℝ :=
  if α = 0 then -∑ x, (p x).toReal * Real.log (p x).toReal
  else (2 * α)⁻¹ * ∑ x, kaniadakisKernel α (p x).toReal

/-- Definitional unfolding of `InformationTheory.pmfKaniadakisEntropy`. -/
theorem pmfKaniadakisEntropy_def {X : Type*} [Fintype X] (α : ℝ) (p : PMF X) :
    pmfKaniadakisEntropy α p =
      if α = 0 then -∑ x, (p x).toReal * Real.log (p x).toReal
      else (2 * α)⁻¹ * ∑ x, kaniadakisKernel α (p x).toReal := by rfl

/-- At parameter $\alpha = 0$, `pmfKaniadakisEntropy 0 p` equals the discrete Shannon entropy
$-\sum_{x \in X} p(x) \log p(x)$. -/
@[simp, grind =]
theorem pmfKaniadakisEntropy_zero_param {X : Type*} [Fintype X] (p : PMF X) :
    pmfKaniadakisEntropy 0 p = -∑ x, (p x).toReal * Real.log (p x).toReal := by
  simp [pmfKaniadakisEntropy_def]

/-- For nonzero $\alpha$, `pmfKaniadakisEntropy α p` equals
$(2\alpha)^{-1} \sum_{x \in X} \mathrm{kaniadakisKernel}(\alpha, p(x))$. -/
theorem pmfKaniadakisEntropy_of_ne_zero {X : Type*} [Fintype X] {α : ℝ} (hα : α ≠ 0)
    (p : PMF X) :
    pmfKaniadakisEntropy α p = (2 * α)⁻¹ * ∑ x, kaniadakisKernel α (p x).toReal := by
  simp [pmfKaniadakisEntropy_def, hα]

/-- Discrete Kaniadakis entropy of a Dirac point mass `PMF.pure a` vanishes for every
$\alpha \in \mathbb{R}$. -/
@[simp]
theorem pmfKaniadakisEntropy_pure {X : Type*} [Fintype X] (α : ℝ) (a : X) :
    pmfKaniadakisEntropy α (PMF.pure a) = 0 := by
  classical
  by_cases hα : α = 0
  · subst hα
    rw [pmfKaniadakisEntropy_zero_param, neg_eq_zero]
    exact Finset.sum_eq_zero fun x _ ↦ by by_cases hx : x = a <;> simp [PMF.pure_apply, hx]
  · rw [pmfKaniadakisEntropy_of_ne_zero hα, mul_eq_zero]
    right
    exact Finset.sum_eq_zero fun x _ ↦ by by_cases hx : x = a <;> simp [PMF.pure_apply, hx]

/-- Nonnegativity of discrete Kaniadakis entropy for $\alpha \ge 0$. -/
theorem pmfKaniadakisEntropy_nonneg {X : Type*} [Fintype X] {α : ℝ} (hα : 0 ≤ α) (p : PMF X) :
    0 ≤ pmfKaniadakisEntropy α p := by
  by_cases hα0 : α = 0
  · subst hα0
    rw [pmfKaniadakisEntropy_zero_param, ← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    have hp0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    have hp1 : (p x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
    have hlog : Real.log (p x).toReal ≤ 0 := Real.log_nonpos hp0 hp1
    rw [show -((p x).toReal * Real.log (p x).toReal) = (p x).toReal * -Real.log (p x).toReal by
      ring]
    exact mul_nonneg hp0 (neg_nonneg.mpr hlog)
  · rw [pmfKaniadakisEntropy_of_ne_zero hα0]
    refine mul_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le hα)) ?_
    exact Finset.sum_nonneg fun x _ ↦
      kaniadakisKernel_nonneg_of_le_one hα
        (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x))

end DiscreteEntropy

/-! ### Section 2: Calculus, Critical Point, Concavity, and Chord Monotonicity -/

section KernelCalculus

/-- Derivative of `InformationTheory.kaniadakisKernel` at any strictly positive argument $x > 0$:
$\frac{\mathrm{d}}{\mathrm{d}x}(x^{1 - \alpha} - x^{1 + \alpha}) =
(1 - \alpha) x^{-\alpha} - (1 + \alpha) x^\alpha$. -/
theorem hasDerivAt_kaniadakisKernel {α x : ℝ} (hx : 0 < x) :
    HasDerivAt (kaniadakisKernel α) ((1 - α) * x ^ (-α) - (1 + α) * x ^ α) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
    have hd := Real.hasDerivAt_rpow_const (x := x) (p := 1 - α) (Or.inl hx.ne')
    rwa [show (1 - α) - 1 = -α by ring] at hd
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (1 + α)) ((1 + α) * x ^ α) x := by
    have hd := Real.hasDerivAt_rpow_const (x := x) (p := 1 + α) (Or.inl hx.ne')
    rwa [show (1 + α) - 1 = α by ring] at hd
  refine (h1.sub h2).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact kaniadakisKernel_of_pos α hy

/-- Formula for `deriv (kaniadakisKernel α) x` on $(0, \infty)$. -/
theorem deriv_kaniadakisKernel_of_pos {α x : ℝ} (hx : 0 < x) :
    deriv (kaniadakisKernel α) x = (1 - α) * x ^ (-α) - (1 + α) * x ^ α :=
  (hasDerivAt_kaniadakisKernel hx).deriv

/-- Continuity of `InformationTheory.kaniadakisKernel` on $\mathbb{R}$ for $\alpha \in (0, 1)$. -/
theorem continuous_kaniadakisKernel {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (kaniadakisKernel α) := by
  have h1 : 0 < 1 - α := sub_pos.mpr hα.2
  have h2 : 0 < 1 + α := by linarith [hα.1]
  have h_eq : kaniadakisKernel α =
      fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else x ^ (1 - α) - x ^ (1 + α) := by
    ext x
    by_cases hx : x ≤ 0
    · simp [hx, kaniadakisKernel_of_nonpos α hx]
    · have hx_pos : 0 < x := not_le.mp hx
      simp [hx, kaniadakisKernel_of_pos α hx_pos]
  rw [h_eq]
  refine Continuous.if_le continuous_const
    ((Real.continuous_rpow_const h1.le).sub (Real.continuous_rpow_const h2.le))
    continuous_id continuous_const fun x hx ↦ ?_
  subst hx
  simp [Real.zero_rpow h1.ne', Real.zero_rpow h2.ne']

/-- The unique interior critical point
$x_*(\alpha) \coloneqq \bigl(\frac{1 - \alpha}{1 + \alpha}\bigr)^{1/(2\alpha)}$ of
`InformationTheory.kaniadakisKernel` on $(0, \infty)$ for $\alpha \in (0, 1)$, extended by $0$
outside $(0, 1)$. -/
def kaniadakisCritPoint (α : ℝ) : ℝ :=
  if α ∈ Set.Ioo (0 : ℝ) 1 then ((1 - α) / (1 + α)) ^ ((2 * α)⁻¹) else 0

/-- Definitional unfolding of `InformationTheory.kaniadakisCritPoint`. -/
theorem kaniadakisCritPoint_def (α : ℝ) :
    kaniadakisCritPoint α =
      if α ∈ Set.Ioo (0 : ℝ) 1 then ((1 - α) / (1 + α)) ^ ((2 * α)⁻¹) else 0 := by rfl

/-- Evaluation of `InformationTheory.kaniadakisCritPoint` for $\alpha \in (0, 1)$. -/
theorem kaniadakisCritPoint_of_mem_Ioo {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    kaniadakisCritPoint α = ((1 - α) / (1 + α)) ^ ((2 * α)⁻¹) := by
  simp [kaniadakisCritPoint_def, hα]

/-- Vanishing of `InformationTheory.kaniadakisCritPoint` outside $(0, 1)$. -/
theorem kaniadakisCritPoint_of_notMem_Ioo {α : ℝ} (hα : α ∉ Set.Ioo (0 : ℝ) 1) :
    kaniadakisCritPoint α = 0 := by
  simp [kaniadakisCritPoint_def, hα]

@[simp, grind =]
theorem kaniadakisCritPoint_zero : kaniadakisCritPoint 0 = 0 := by
  simp [kaniadakisCritPoint_def, Set.mem_Ioo]

@[simp, grind =]
theorem kaniadakisCritPoint_one : kaniadakisCritPoint 1 = 0 := by
  simp [kaniadakisCritPoint_def, Set.mem_Ioo]

/-- Strict positivity of `InformationTheory.kaniadakisCritPoint` for $\alpha \in (0, 1)$. -/
theorem kaniadakisCritPoint_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < kaniadakisCritPoint α := by
  rw [kaniadakisCritPoint_of_mem_Ioo hα]
  exact Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hα.2) (by linarith [hα.1])) _

private lemma kaniadakisCritPoint_rpow_two_mul {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    kaniadakisCritPoint α ^ (2 * α) = (1 - α) / (1 + α) := by
  have hr : 0 < (1 - α) / (1 + α) := div_pos (sub_pos.mpr hα.2) (by linarith [hα.1])
  have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα.1.ne'
  rw [kaniadakisCritPoint_of_mem_Ioo hα, ← Real.rpow_mul hr.le, inv_mul_cancel₀ h2α,
    Real.rpow_one]

private lemma deriv_kaniadakisKernel_eq_mul_sub_rpow {α x : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hx : 0 < x) :
    deriv (kaniadakisKernel α) x =
      (1 + α) * x ^ (-α) * (kaniadakisCritPoint α ^ (2 * α) - x ^ (2 * α)) := by
  have h1p : (1 + α) ≠ 0 := by linarith [hα.1]
  have hpow : x ^ (-α) * x ^ (2 * α) = x ^ α := by
    rw [← Real.rpow_add hx, show -α + 2 * α = α by ring]
  rw [deriv_kaniadakisKernel_of_pos hx, kaniadakisCritPoint_rpow_two_mul hα]
  calc
    (1 - α) * x ^ (-α) - (1 + α) * x ^ α
      = (1 + α) * ((1 - α) / (1 + α)) * x ^ (-α) - (1 + α) * (x ^ (-α) * x ^ (2 * α)) := by
          rw [mul_div_cancel₀ _ h1p, hpow]
    _ = (1 + α) * x ^ (-α) * ((1 - α) / (1 + α) - x ^ (2 * α)) := by ring

/-- On $(0, \infty)$ with $\alpha \in (0, 1)$, `deriv (kaniadakisKernel α) x = 0` holds if and
only if $x = x_*(\alpha)$. -/
theorem deriv_kaniadakisKernel_eq_zero_iff {α x : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hx : 0 < x) :
    deriv (kaniadakisKernel α) x = 0 ↔ x = kaniadakisCritPoint α := by
  have hc : 0 < kaniadakisCritPoint α := kaniadakisCritPoint_pos hα
  have h2α : 0 < 2 * α := mul_pos two_pos hα.1
  have hfac : 0 < (1 + α) * x ^ (-α) :=
    mul_pos (by linarith [hα.1]) (Real.rpow_pos_of_pos hx _)
  rw [deriv_kaniadakisKernel_eq_mul_sub_rpow hα hx, mul_eq_zero_iff_left hfac.ne',
    sub_eq_zero, eq_comm]
  exact ⟨fun h ↦ le_antisymm
      ((Real.rpow_le_rpow_iff hx.le hc.le h2α).mp h.le)
      ((Real.rpow_le_rpow_iff hc.le hx.le h2α).mp h.ge),
    fun h ↦ h ▸ rfl⟩

/-- On $(0, \infty)$ with $\alpha \in (0, 1)$, `0 < deriv (kaniadakisKernel α) x` holds if and
only if $x < x_*(\alpha)$. -/
theorem deriv_kaniadakisKernel_pos_iff {α x : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hx : 0 < x) :
    0 < deriv (kaniadakisKernel α) x ↔ x < kaniadakisCritPoint α := by
  have hc : 0 < kaniadakisCritPoint α := kaniadakisCritPoint_pos hα
  have h2α : 0 < 2 * α := mul_pos two_pos hα.1
  have hfac : 0 < (1 + α) * x ^ (-α) :=
    mul_pos (by linarith [hα.1]) (Real.rpow_pos_of_pos hx _)
  rw [deriv_kaniadakisKernel_eq_mul_sub_rpow hα hx, mul_pos_iff_of_pos_left hfac, sub_pos]
  exact Real.rpow_lt_rpow_iff hx.le hc.le h2α

/-- On $(0, \infty)$ with $\alpha \in (0, 1)$, `deriv (kaniadakisKernel α) x < 0` holds if and
only if $x_*(\alpha) < x$. -/
theorem deriv_kaniadakisKernel_neg_iff {α x : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hx : 0 < x) :
    deriv (kaniadakisKernel α) x < 0 ↔ kaniadakisCritPoint α < x := by
  have hc : 0 < kaniadakisCritPoint α := kaniadakisCritPoint_pos hα
  have h2α : 0 < 2 * α := mul_pos two_pos hα.1
  have hfac : 0 < (1 + α) * x ^ (-α) :=
    mul_pos (by linarith [hα.1]) (Real.rpow_pos_of_pos hx _)
  rw [deriv_kaniadakisKernel_eq_mul_sub_rpow hα hx, mul_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · exact (Real.rpow_lt_rpow_iff hc.le hx.le h2α).mp (sub_neg.mp hneg)
    · linarith
  · intro hlt
    exact Or.inl ⟨hfac, sub_neg.mpr ((Real.rpow_lt_rpow_iff hc.le hx.le h2α).mpr hlt)⟩

private lemma hasDerivAt_log_one_sub_sub_log_one_add {t : ℝ} (ht1 : 1 - t ≠ 0) (ht2 : 1 + t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 - s) - Real.log (1 + s))
      (-(1 - t)⁻¹ - (1 + t)⁻¹) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((-1) / (1 - t)) t :=
    ((hasDerivAt_id t).const_sub (1 : ℝ)).log ht1
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
    ((hasDerivAt_id t).const_add (1 : ℝ)).log ht2
  convert hd1.sub hd2 using 1
  ring

/-- For every $\alpha \in (0, 1)$, the critical point satisfies $x_*(\alpha) < e^{-1}$. -/
theorem kaniadakisCritPoint_lt_exp_neg_one {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    kaniadakisCritPoint α < Real.exp (-1) := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 - t) - Real.log (1 + t) + 2 * t
  have hcont : ContinuousOn φ (Set.Icc 0 α) := by
    refine ((ContinuousOn.sub ?_ ?_).add (continuous_const.mul continuous_id).continuousOn)
    · exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn fun t ht ↦
        (sub_pos.mpr (ht.2.trans_lt hα.2)).ne'
    · exact ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun t ht ↦
        (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne'
  have hanti : StrictAntiOn φ (Set.Icc 0 α) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 α) hcont ?_
    rw [interior_Icc]
    intro t ht
    have ht_lt1 : t < 1 := ht.2.trans hα.2
    have h1m : 0 < 1 - t := sub_pos.mpr ht_lt1
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hd : HasDerivAt φ (-(1 - t)⁻¹ - (1 + t)⁻¹ + 2) t :=
      (hasDerivAt_log_one_sub_sub_log_one_add h1m.ne' h1p.ne').add h2t
    rw [hd.deriv]
    have hval : -(1 - t)⁻¹ - (1 + t)⁻¹ + 2 = -(2 * t ^ 2) / ((1 - t) * (1 + t)) := by
      field_simp
      ring
    rw [hval]
    exact div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (mul_pos two_pos (sq_pos_of_pos ht.1))) (mul_pos h1m h1p)
  have hφ_lt : φ α < φ 0 :=
    hanti ⟨le_rfl, hα.1.le⟩ ⟨hα.1.le, le_rfl⟩ hα.1
  have hφ0 : φ 0 = 0 := by simp [φ]
  have h1m : 0 < 1 - α := sub_pos.mpr hα.2
  have h1p : 0 < 1 + α := by linarith [hα.1]
  have hr : 0 < (1 - α) / (1 + α) := div_pos h1m h1p
  have hlog : Real.log ((1 - α) / (1 + α)) < -2 * α := by
    rw [Real.log_div h1m.ne' h1p.ne']
    linarith
  have h2α : 0 < 2 * α := mul_pos two_pos hα.1
  rw [kaniadakisCritPoint_of_mem_Ioo hα, Real.rpow_def_of_pos hr, Real.exp_lt_exp]
  exact (mul_inv_lt_iff₀ h2α).mpr (by linarith)

/-- For every $\alpha \in (0, 1)$, the critical point satisfies $x_*(\alpha) < \frac{1}{2}$. -/
theorem kaniadakisCritPoint_lt_half {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    kaniadakisCritPoint α < (2 : ℝ)⁻¹ := by
  refine (kaniadakisCritPoint_lt_exp_neg_one hα).trans ?_
  rw [Real.exp_neg, inv_lt_inv₀ (Real.exp_pos 1) zero_lt_two]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

/-- Right-hand limit $\lim_{\alpha \to 0^+} x_*(\alpha) = e^{-1}$. -/
theorem tendsto_kaniadakisCritPoint_nhdsGT_zero :
    Tendsto kaniadakisCritPoint (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-1))) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) - Real.log (1 + t)
  have hg_deriv : HasDerivAt g (-2) 0 := by
    have hd := hasDerivAt_log_one_sub_sub_log_one_add (t := 0) (by norm_num) (by norm_num)
    convert hd using 1
    norm_num
  have hslope : Tendsto (slope g 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2)) :=
    hg_deriv.tendsto_slope.mono_left
      (nhdsWithin_mono 0 (s := Set.Ioi 0) (t := ({0} : Set ℝ)ᶜ) fun _ hα ↦ hα.ne')
  have hmul : Tendsto (fun α : ℝ ↦ (2 : ℝ)⁻¹ * slope g 0 α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    simpa [show (2 : ℝ)⁻¹ * (-2) = -1 by norm_num] using
      (tendsto_const_nhds (x := (2 : ℝ)⁻¹)).mul hslope
  have hexp : Tendsto (fun α : ℝ ↦ Real.exp ((2 : ℝ)⁻¹ * slope g 0 α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-1))) :=
    (Real.continuous_exp.tendsto (-1)).comp hmul
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
  refine hexp.congr' ?_
  filter_upwards [hmem] with α hα
  have h1m : 0 < 1 - α := sub_pos.mpr hα.2
  have h1p : 0 < 1 + α := by linarith [hα.1]
  have hr : 0 < (1 - α) / (1 + α) := div_pos h1m h1p
  have hg0 : g 0 = 0 := by simp [g]
  rw [kaniadakisCritPoint_of_mem_Ioo hα, Real.rpow_def_of_pos hr]
  congr 1
  rw [slope_def_field, hg0, sub_zero, sub_zero, Real.log_div h1m.ne' h1p.ne']
  dsimp only [g]
  ring

/-- Strict concavity of `InformationTheory.kaniadakisKernel` on $[0, \infty)$ for
$\alpha \in (0, 1)$. -/
theorem strictConcaveOn_kaniadakisKernel {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictConcaveOn ℝ (Set.Ici 0) (kaniadakisKernel α) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (continuous_kaniadakisKernel hα).continuousOn ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [deriv_kaniadakisKernel_of_pos hx, deriv_kaniadakisKernel_of_pos hy]
  have h1m : 0 < 1 - α := sub_pos.mpr hα.2
  have h1p : 0 < 1 + α := by linarith [hα.1]
  exact sub_lt_sub
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx hxy (neg_lt_zero.mpr hα.1)) h1m)
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hxy hα.1) h1p)

/-- Strict monotonicity of `InformationTheory.kaniadakisKernel` on $[0, x_*(\alpha)]$ for
$\alpha \in (0, 1)$. -/
theorem strictMonoOn_kaniadakisKernel_Icc {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (kaniadakisKernel α) (Set.Icc 0 (kaniadakisCritPoint α)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (kaniadakisCritPoint α))
    (continuous_kaniadakisKernel hα).continuousOn ?_
  rw [interior_Icc]
  intro x hx
  exact (deriv_kaniadakisKernel_pos_iff hα hx.1).mpr hx.2

/-- Strict antitonicity of `InformationTheory.kaniadakisKernel` on $[x_*(\alpha), \infty)$ for
$\alpha \in (0, 1)$. -/
theorem strictAntiOn_kaniadakisKernel_Ici {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (kaniadakisKernel α) (Set.Ici (kaniadakisCritPoint α)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (kaniadakisCritPoint α))
    (continuous_kaniadakisKernel hα).continuousOn ?_
  rw [interior_Ici]
  intro x hx
  exact (deriv_kaniadakisKernel_neg_iff hα ((kaniadakisCritPoint_pos hα).trans hx)).mpr hx

/-- Strict antitonicity of `InformationTheory.kaniadakisKernel` on $[\frac{1}{2}, \infty)$ for
$\alpha \in (0, 1)$. -/
theorem strictAntiOn_kaniadakisKernel_Ici_half {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (kaniadakisKernel α) (Set.Ici (2⁻¹ : ℝ)) :=
  (strictAntiOn_kaniadakisKernel_Ici hα).mono
    (Set.Ici_subset_Ici.mpr (kaniadakisCritPoint_lt_half hα).le)

/-- For $\alpha \in (0, 1)$, `InformationTheory.kaniadakisCritPoint` maximizes
`InformationTheory.kaniadakisKernel` over $[0, \infty)$. -/
theorem isMaxOn_kaniadakisKernel_Ici {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsMaxOn (kaniadakisKernel α) (Set.Ici 0) (kaniadakisCritPoint α) := by
  intro x hx
  have hc0 : 0 ≤ kaniadakisCritPoint α := (kaniadakisCritPoint_pos hα).le
  rcases le_total x (kaniadakisCritPoint α) with hxc | hcx
  · exact (strictMonoOn_kaniadakisKernel_Icc hα).monotoneOn ⟨hx, hxc⟩ ⟨hc0, le_rfl⟩ hxc
  · exact (strictAntiOn_kaniadakisKernel_Ici hα).antitoneOn le_rfl hcx hcx

/-- Strict antitonicity of the chord-slope ratio $x \mapsto \kappa_\alpha(x) / x$ on $(0, \infty)$
for every $\alpha > 0$. -/
theorem kaniadakisKernel_div_self_strictAntiOn {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (fun x ↦ kaniadakisKernel α x / x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [kaniadakisKernel_div_self α hx, kaniadakisKernel_div_self α hy]
  exact sub_lt_sub (Real.rpow_lt_rpow_of_neg hx hxy (neg_lt_zero.mpr hα))
    (Real.rpow_lt_rpow hx.le hxy hα)

/-- Chord lower bound $\frac{\kappa_\alpha(c)}{c} x \le \kappa_\alpha(x)$ for $\alpha \ge 0$,
$c > 0$, and $x \in [0, c]$. -/
theorem kaniadakisKernel_ge_mul_of_mem_Icc {α c x : ℝ} (hα : 0 ≤ α) (hc : 0 < c)
    (hx : x ∈ Set.Icc 0 c) :
    (kaniadakisKernel α c / c) * x ≤ kaniadakisKernel α x := by
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp
  · rcases hα.eq_or_lt with rfl | hα_pos
    · simp [kaniadakisKernel_of_pos 0 hc, kaniadakisKernel_of_pos 0 hx_pos]
    · exact (le_div_iff₀ hx_pos).mp
        ((kaniadakisKernel_div_self_strictAntiOn hα_pos).antitoneOn hx_pos hc hx.2)

/-- Strict chord lower bound $\frac{\kappa_\alpha(c)}{c} x < \kappa_\alpha(x)$ for $\alpha > 0$,
$c > 0$, and $x \in (0, c)$. -/
theorem kaniadakisKernel_gt_mul_of_mem_Ioo {α c x : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hx : x ∈ Set.Ioo 0 c) :
    (kaniadakisKernel α c / c) * x < kaniadakisKernel α x :=
  (lt_div_iff₀ hx.1).mp (kaniadakisKernel_div_self_strictAntiOn hα hx.1 hc hx.2)

end KernelCalculus

end InformationTheory
