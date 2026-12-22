module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Activation Functions: Logistic Sigmoid, Softplus, ReLU, Leaky ReLU, and Swish/SiLU

This module develops the real calculus, convexity, global extremum, and sharp Lipschitz theory of
five standard scalar activation functions under standard Lean axioms:

1. `SpecialActivation.logisticSigmoid`: the logistic sigmoid $\sigma(x) = (1 + e^{-x})^{-1}$,
   bridging `Real.sigmoid` and `Real.tanh`, establishing its $C^\omega$ smoothness, first and
   second derivatives, and sharp global $(1/4)$-Lipschitz constant.
2. `SpecialActivation.softplusFn`: the inverse-temperature scaled softplus
   $\mathrm{softplus}_\beta(x) = \beta^{-1} \log(1 + e^{\beta x})$, proving $C^\omega$
   smoothness, derivatives $\mathrm{softplus}_\beta'(x) = \sigma(\beta x)$, convexity, global
   $1$-Lipschitz regularity, and sharp uniform approximation bounds
   $0 < \mathrm{softplus}_\beta(x) - \max(x, 0) \le (\log 2)/\beta$.
3. `SpecialActivation.reluFn`: the rectified linear unit $\mathrm{ReLU}(x) = \max(x, 0)$, with
   positive homogeneity, subadditivity, convexity, $1$-Lipschitz regularity, piecewise
   derivatives, and non-differentiability at $0$.
4. `SpecialActivation.leakyReluFn`: the leaky ReLU
   $\mathrm{LReLU}_\alpha(x) = x$ for $x \ge 0$ and $\alpha x$ for $x < 0$, with exact
   Lipschitz constant $\max(1, |\alpha|)$, convexity for $\alpha \le 1$, monotonicity, and
   non-differentiability at $0$ for $\alpha \ne 1$.
5. `SpecialActivation.swishSiluFn`: the Swish/SiLU activation
   $\mathrm{Swish}(x) = x \sigma(x)$, with antisymmetric reflection identity, derivative symmetry
   $\mathrm{Swish}'(x) + \mathrm{Swish}'(-x) = 1$, global lower bounds
   $-e^{-1} < -1/3 < \mathrm{Swish}(x)$, existence and uniqueness of the global minimizer
   $x_0 \in (-2, -1)$ characterized by $e^{x_0} + x_0 + 1 = 0$, and sharp Lipschitz bounds
   showing $\mathrm{Swish}$ is $(1 + e^{-2})$-Lipschitz (and $(6/5)$-Lipschitz) but not
   $1$-Lipschitz.

## Main declarations

* `SpecialActivation.logisticSigmoid`: logistic sigmoid, `Real.sigmoid` and `Real.tanh` bridges,
  `C^n` smoothness, derivatives, and sharp `(1/4)`-Lipschitz regularity.
* `SpecialActivation.softplusFn`: inverse-temperature softplus, `C^n` smoothness, convexity,
  `1`-Lipschitz regularity, and sharp `0 < softplusFn β x - max x 0 ≤ log 2 / β` bounds.
* `SpecialActivation.reluFn`: ReLU positive homogeneity, subadditivity, convexity, `1`-Lipschitz
  regularity, piecewise derivatives, and non-differentiability at `0`.
* `SpecialActivation.leakyReluFn`: leaky ReLU with exact `max 1 |α|`-Lipschitz regularity,
  convexity for `α ≤ 1`, monotonicity, and non-differentiability at `0` for `α ≠ 1`.
* `SpecialActivation.swishSiluFn`: Swish/SiLU activation, derivative symmetry, global lower
  bounds, unique global minimizer characterization, and uniform Lipschitz bounds with sharpness.
-/

public section

open scoped NNReal

namespace SpecialActivation

/-! ### Private Calculus Helpers -/

private lemma abs_le_of_lipschitzWith_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ} {K : ℝ≥0}
    (hL : LipschitzWith K f) (hf : HasDerivAt f f' x) : |f'| ≤ K := by
  have h_tend := (hasDerivAt_iff_tendsto_slope_zero.mp hf).norm
  have h_le : ∀ᶠ t : ℝ in nhdsWithin 0 ({0}ᶜ), ‖t⁻¹ • (f (x + t) - f x)‖ ≤ (K : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    have hdist : |f (x + t) - f x| ≤ (K : ℝ) * |t| := by
      simpa [Real.dist_eq, add_sub_cancel_left] using hL.dist_le_mul (x + t) x
    calc
      |t|⁻¹ * |f (x + t) - f x| ≤ |t|⁻¹ * ((K : ℝ) * |t|) :=
        mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr (abs_nonneg t))
      _ = (K : ℝ) := by field_simp [abs_ne_zero.mpr ht0]
  have h_out : ‖f'‖ ≤ (K : ℝ) := le_of_tendsto h_tend h_le
  simpa [Real.norm_eq_abs] using h_out

private lemma exp_neg_two_lt_fifth : Real.exp (-2 : ℝ) < 1 / 5 := by
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : (5 : ℝ) < Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by positivity)]
  linarith

/-! ### 1. Logistic Sigmoid -/

/-- The logistic sigmoid function $\sigma(x) = (1 + e^{-x})^{-1}$, defined via `Real.sigmoid`. -/
noncomputable def logisticSigmoid (x : ℝ) : ℝ := Real.sigmoid x

/-- Definitional formula for `logisticSigmoid`. -/
theorem logisticSigmoid_def (x : ℝ) : logisticSigmoid x = (1 + Real.exp (-x))⁻¹ :=
  Real.sigmoid_def x

/-- `logisticSigmoid` coincides pointwise with `Real.sigmoid`. -/
theorem logisticSigmoid_eq_sigmoid (x : ℝ) : logisticSigmoid x = Real.sigmoid x := by
  rfl

/-- The logistic sigmoid at $0$ equals $1/2$. -/
@[simp, grind =]
theorem logisticSigmoid_zero : logisticSigmoid 0 = 2⁻¹ :=
  Real.sigmoid_zero

/-- The logistic sigmoid is strictly positive everywhere on $\mathbb{R}$. -/
theorem logisticSigmoid_pos (x : ℝ) : 0 < logisticSigmoid x :=
  Real.sigmoid_pos x

/-- The logistic sigmoid is nonnegative everywhere on $\mathbb{R}$. -/
theorem logisticSigmoid_nonneg (x : ℝ) : 0 ≤ logisticSigmoid x :=
  Real.sigmoid_nonneg x

/-- The logistic sigmoid is strictly less than $1$ everywhere on $\mathbb{R}$. -/
theorem logisticSigmoid_lt_one (x : ℝ) : logisticSigmoid x < 1 :=
  Real.sigmoid_lt_one x

/-- The logistic sigmoid is bounded above by $1$ everywhere on $\mathbb{R}$. -/
theorem logisticSigmoid_le_one (x : ℝ) : logisticSigmoid x ≤ 1 :=
  Real.sigmoid_le_one x

/-- The logistic sigmoid takes values in the open unit interval $(0, 1)$. -/
theorem logisticSigmoid_mem_Ioo (x : ℝ) : logisticSigmoid x ∈ Set.Ioo 0 1 :=
  ⟨logisticSigmoid_pos x, logisticSigmoid_lt_one x⟩

/-- The range of the logistic sigmoid is the open unit interval $(0, 1)$. -/
theorem range_logisticSigmoid : Set.range logisticSigmoid = Set.Ioo 0 1 :=
  Real.range_sigmoid

/-- Reflection symmetry $\sigma(-x) = 1 - \sigma(x)$. -/
theorem logisticSigmoid_neg (x : ℝ) : logisticSigmoid (-x) = 1 - logisticSigmoid x :=
  Real.sigmoid_neg x

/-- Hyperbolic tangent representation $\sigma(x) = \frac{1 + \tanh(x / 2)}{2}$. -/
theorem logisticSigmoid_eq_tanh (x : ℝ) :
    logisticSigmoid x = (1 + Real.tanh (x / 2)) / 2 := by
  rw [logisticSigmoid_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos1 : 0 < Real.exp (x / 2) := Real.exp_pos (x / 2)
  have hpos2 : 0 < Real.exp (-(x / 2)) := Real.exp_pos (-(x / 2))
  have hdenom : Real.exp (x / 2) + Real.exp (-(x / 2)) ≠ 0 := by linarith
  have hexp : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hdenom' : 1 + Real.exp (-x) ≠ 0 := by positivity
  field_simp [hdenom, hdenom']
  nlinarith [hexp, hprod]

/-- Expressing $\tanh(x)$ in terms of the logistic sigmoid. -/
theorem tanh_eq_two_mul_logisticSigmoid_sub_one (x : ℝ) :
    Real.tanh x = 2 * logisticSigmoid (2 * x) - 1 := by
  have h := logisticSigmoid_eq_tanh (2 * x)
  have hhalf : 2 * x / 2 = x := by ring
  rw [hhalf] at h
  linarith

/-- The logistic sigmoid is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_logisticSigmoid : StrictMono logisticSigmoid :=
  Real.sigmoid_strictMono

/-- $\lim_{x \to +\infty} \sigma(x) = 1$. -/
theorem tendsto_logisticSigmoid_atTop :
    Filter.Tendsto logisticSigmoid Filter.atTop (nhds 1) :=
  Real.tendsto_sigmoid_atTop

/-- $\lim_{x \to -\infty} \sigma(x) = 0$. -/
theorem tendsto_logisticSigmoid_atBot :
    Filter.Tendsto logisticSigmoid Filter.atBot (nhds 0) :=
  Real.tendsto_sigmoid_atBot

/-- The logistic sigmoid is $C^n$ for every smoothness order
$n \in \mathbb{N}\cup\{\infty,\omega\}$. -/
theorem contDiff_logisticSigmoid {n : WithTop ℕ∞} : ContDiff ℝ n logisticSigmoid :=
  ContDiff.of_le contDiff_sigmoid le_top

/-- First derivative of the logistic sigmoid: $\sigma'(x) = \sigma(x)(1 - \sigma(x))$. -/
theorem hasDerivAt_logisticSigmoid (x : ℝ) :
    HasDerivAt logisticSigmoid (logisticSigmoid x * (1 - logisticSigmoid x)) x :=
  Real.hasDerivAt_sigmoid x

/-- Pointwise formula for `deriv logisticSigmoid`. -/
theorem deriv_logisticSigmoid (x : ℝ) :
    deriv logisticSigmoid x = logisticSigmoid x * (1 - logisticSigmoid x) :=
  (hasDerivAt_logisticSigmoid x).deriv

/-- The derivative of the logistic sigmoid is strictly positive everywhere. -/
theorem deriv_logisticSigmoid_pos (x : ℝ) : 0 < deriv logisticSigmoid x := by
  rw [deriv_logisticSigmoid]
  exact mul_pos (logisticSigmoid_pos x) (sub_pos.mpr (logisticSigmoid_lt_one x))

/-- Uniform upper bound $\sigma'(x) \le 1 / 4$. -/
theorem deriv_logisticSigmoid_le_quarter (x : ℝ) : deriv logisticSigmoid x ≤ 1 / 4 := by
  rw [deriv_logisticSigmoid]
  nlinarith [sq_nonneg (logisticSigmoid x - 1 / 2)]

/-- The derivative of the logistic sigmoid attains its maximum $1/4$ at $0$. -/
theorem deriv_logisticSigmoid_zero : deriv logisticSigmoid 0 = 1 / 4 := by
  rw [deriv_logisticSigmoid, logisticSigmoid_zero]
  norm_num

/-- Absolute-value derivative bound $|\sigma'(x)| \le 1 / 4$. -/
theorem abs_deriv_logisticSigmoid_le_quarter (x : ℝ) : |deriv logisticSigmoid x| ≤ 1 / 4 := by
  rw [abs_of_pos (deriv_logisticSigmoid_pos x)]
  exact deriv_logisticSigmoid_le_quarter x

/-- Second derivative of the logistic sigmoid:
$\sigma''(x) = \sigma(x)(1 - \sigma(x))(1 - 2\sigma(x))$. -/
theorem hasDerivAt_deriv_logisticSigmoid (x : ℝ) :
    HasDerivAt (deriv logisticSigmoid)
      (logisticSigmoid x * (1 - logisticSigmoid x) * (1 - 2 * logisticSigmoid x)) x := by
  have heq : deriv logisticSigmoid = fun y ↦ logisticSigmoid y * (1 - logisticSigmoid y) :=
    funext deriv_logisticSigmoid
  rw [heq]
  have hs := hasDerivAt_logisticSigmoid x
  have h1 : HasDerivAt (fun y ↦ 1 - logisticSigmoid y)
      (-(logisticSigmoid x * (1 - logisticSigmoid x))) x :=
    hs.const_sub 1
  convert hs.mul h1 using 1
  ring

/-- The logistic sigmoid is globally $(1/4)$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_logisticSigmoid : LipschitzWith (1 / 4 : ℝ≥0) logisticSigmoid := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_logisticSigmoid x).differentiableAt)
  intro x
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  simpa using abs_deriv_logisticSigmoid_le_quarter x

/-- Pointwise Lipschitz inequality $|\sigma(x) - \sigma(y)| \le \frac{1}{4}|x - y|$. -/
theorem abs_logisticSigmoid_sub_le (x y : ℝ) :
    |logisticSigmoid x - logisticSigmoid y| ≤ (1 / 4 : ℝ) * |x - y| := by
  simpa [Real.dist_eq] using lipschitzWith_logisticSigmoid.dist_le_mul x y

/-- Sharpness of the $(1/4)$-Lipschitz constant for the logistic sigmoid. -/
theorem not_lipschitzWith_logisticSigmoid_of_lt_quarter {K : ℝ≥0} (hK : (K : ℝ) < 1 / 4) :
    ¬ LipschitzWith K logisticSigmoid := by
  intro hL
  have h0 : HasDerivAt logisticSigmoid (1 / 4 : ℝ) 0 := by
    simpa [logisticSigmoid_zero, show (2⁻¹ : ℝ) * (1 - 2⁻¹) = 1 / 4 by norm_num] using
      hasDerivAt_logisticSigmoid 0
  have hle := abs_le_of_lipschitzWith_hasDerivAt hL h0
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hle
  linarith

/-! ### 2. Scaled Softplus -/

/-- The inverse-temperature scaled softplus function
$\mathrm{softplus}_\beta(x) = \beta^{-1} \log(1 + e^{\beta x})$. -/
noncomputable def softplusFn (β x : ℝ) : ℝ := β⁻¹ * Real.log (1 + Real.exp (β * x))

/-- Definitional formula for `softplusFn`. -/
theorem softplusFn_def (β x : ℝ) :
    softplusFn β x = β⁻¹ * Real.log (1 + Real.exp (β * x)) := by rfl

/-- Evaluation of `softplusFn` at $x = 0$. -/
@[simp, grind =]
theorem softplusFn_zero (β : ℝ) : softplusFn β 0 = Real.log 2 / β := by
  rw [softplusFn_def, mul_zero, Real.exp_zero, div_eq_inv_mul]
  norm_num

/-- Totalized value of `softplusFn` at inverse temperature $\beta = 0$. -/
@[simp, grind =]
theorem softplusFn_zero_temp (x : ℝ) : softplusFn 0 x = 0 := by
  simp [softplusFn_def]

/-- At $\beta = 1$, `softplusFn 1 x = log (1 + exp x)`. -/
theorem softplusFn_one (x : ℝ) : softplusFn 1 x = Real.log (1 + Real.exp x) := by
  simp [softplusFn_def]

/-- For $\beta > 0$, `softplusFn β x` is strictly positive everywhere. -/
theorem softplusFn_pos {β : ℝ} (hβ : 0 < β) (x : ℝ) : 0 < softplusFn β x := by
  rw [softplusFn_def]
  have hgt : (1 : ℝ) < 1 + Real.exp (β * x) := by linarith [Real.exp_pos (β * x)]
  exact mul_pos (inv_pos.mpr hβ) (Real.log_pos hgt)

/-- Reflection difference identity $\mathrm{softplus}_\beta(x) - \mathrm{softplus}_\beta(-x) = x$
for every $\beta \ne 0$. -/
theorem softplusFn_sub_neg {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    softplusFn β x - softplusFn β (-x) = x := by
  rw [softplusFn_def, softplusFn_def]
  have hfac : 1 + Real.exp (β * x) = Real.exp (β * x) * (1 + Real.exp (β * -x)) := by
    rw [mul_add, mul_one, ← Real.exp_add]
    have h0 : β * x + β * -x = 0 := by ring
    rw [h0, Real.exp_zero, add_comm]
  rw [hfac, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  field_simp [hβ]
  ring

/-- `softplusFn β` is $C^n$ for every smoothness order $n$ and every $\beta \in \mathbb{R}$. -/
theorem contDiff_softplusFn {n : WithTop ℕ∞} (β : ℝ) : ContDiff ℝ n (softplusFn β) := by
  have heq : softplusFn β = fun x ↦ β⁻¹ * Real.log (1 + Real.exp (β * x)) := rfl
  rw [heq]
  have hinner : ContDiff ℝ n (fun x : ℝ ↦ 1 + Real.exp (β * x)) :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).exp)
  have hne : ∀ x : ℝ, 1 + Real.exp (β * x) ≠ 0 := fun x ↦ by positivity
  exact contDiff_const.mul (hinner.log hne)

/-- First derivative of `softplusFn β`: $\mathrm{softplus}_\beta'(x) = \sigma(\beta x)$
for every $\beta \ne 0$. -/
theorem hasDerivAt_softplusFn {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    HasDerivAt (softplusFn β) (logisticSigmoid (β * x)) x := by
  have heq : softplusFn β = fun y ↦ β⁻¹ * Real.log (1 + Real.exp (β * y)) := rfl
  rw [heq]
  have h1 : HasDerivAt (fun y : ℝ ↦ β * y) β x := by
    simpa using (hasDerivAt_id x).const_mul β
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (β * y)) (Real.exp (β * x) * β) x := by
    simpa [mul_comm] using (h1.exp).const_add (1 : ℝ)
  have hpos : 1 + Real.exp (β * x) ≠ 0 := by positivity
  have h3 := (h2.log hpos).const_mul β⁻¹
  convert h3 using 1
  rw [logisticSigmoid_def]
  have hpos' : 1 + Real.exp (-(β * x)) ≠ 0 := by positivity
  have hmul : Real.exp (β * x) * Real.exp (-(β * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hβ, hpos, hpos']
  linarith [hmul]

/-- Pointwise formula for `deriv (softplusFn β)` when $\beta \ne 0$. -/
theorem deriv_softplusFn {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    deriv (softplusFn β) x = logisticSigmoid (β * x) :=
  (hasDerivAt_softplusFn hβ x).deriv

/-- Second derivative of `softplusFn β` when $\beta \ne 0$:
$\mathrm{softplus}_\beta''(x) = \beta \sigma(\beta x)(1 - \sigma(\beta x))$. -/
theorem hasDerivAt_deriv_softplusFn {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    HasDerivAt (deriv (softplusFn β))
      (β * logisticSigmoid (β * x) * (1 - logisticSigmoid (β * x))) x := by
  have heq : deriv (softplusFn β) = fun y ↦ logisticSigmoid (β * y) :=
    funext (deriv_softplusFn hβ)
  rw [heq]
  have hlin : HasDerivAt (fun y : ℝ ↦ β * y) β x := by
    simpa using (hasDerivAt_id x).const_mul β
  have hcomp : HasDerivAt (fun y ↦ logisticSigmoid (β * y))
      (logisticSigmoid (β * x) * (1 - logisticSigmoid (β * x)) * β) x :=
    (hasDerivAt_logisticSigmoid (β * x)).comp x hlin
  convert hcomp using 1
  ring

/-- For $\beta > 0$, `softplusFn β` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_softplusFn {β : ℝ} (hβ : 0 < β) : StrictMono (softplusFn β) := by
  intro a b hab
  rw [softplusFn_def, softplusFn_def]
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hβ)
  apply Real.log_lt_log (by positivity)
  linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hβ)]

/-- For $\beta > 0$, `softplusFn β` is globally convex on $\mathbb{R}$. -/
theorem convexOn_univ_softplusFn {β : ℝ} (hβ : 0 < β) :
    ConvexOn ℝ Set.univ (softplusFn β) := by
  apply convexOn_of_deriv2_nonneg convex_univ
  · exact (contDiff_softplusFn (n := 2) β).continuous.continuousOn
  · exact (contDiff_softplusFn (n := 2) β).differentiable (by decide) |>.differentiableOn
  · intro x _
    have hdiff : DifferentiableAt ℝ (deriv (softplusFn β)) x :=
      (hasDerivAt_deriv_softplusFn hβ.ne' x).differentiableAt
    exact hdiff.differentiableWithinAt
  · intro x _
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply]
    rw [(hasDerivAt_deriv_softplusFn hβ.ne' x).deriv]
    exact mul_nonneg (mul_nonneg hβ.le (logisticSigmoid_nonneg _))
      (sub_nonneg.mpr (logisticSigmoid_le_one _))

/-- For every $\beta \in \mathbb{R}$, `softplusFn β` is globally $1$-Lipschitz. -/
theorem lipschitzWith_one_softplusFn (β : ℝ) : LipschitzWith 1 (softplusFn β) := by
  by_cases hβ : β = 0
  · subst hβ
    have hconst : softplusFn 0 = Function.const ℝ (0 : ℝ) := funext softplusFn_zero_temp
    rw [hconst]
    exact (LipschitzWith.const (0 : ℝ)).weaken zero_le_one
  · apply lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_softplusFn hβ x).differentiableAt)
    intro x
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, deriv_softplusFn hβ x,
      abs_of_pos (logisticSigmoid_pos _)]
    exact logisticSigmoid_le_one _

/-- Strict lower approximation bound
$0 < \mathrm{softplus}_\beta(x) - \max(x, 0)$ for $\beta > 0$. -/
theorem softplusFn_sub_max_pos {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    0 < softplusFn β x - max x 0 := by
  rw [sub_pos, max_lt_iff]
  refine ⟨?_, softplusFn_pos hβ x⟩
  rw [softplusFn_def]
  have hlog : β * x < Real.log (1 + Real.exp (β * x)) := by
    calc
      β * x = Real.log (Real.exp (β * x)) := (Real.log_exp (β * x)).symm
      _ < Real.log (1 + Real.exp (β * x)) :=
        Real.log_lt_log (Real.exp_pos _) (by linarith)
  have hmul := mul_lt_mul_of_pos_left hlog (inv_pos.mpr hβ)
  have hsimp : β⁻¹ * (β * x) = x := by field_simp [hβ.ne']
  linarith

/-- Sharp upper approximation bound
$\mathrm{softplus}_\beta(x) - \max(x, 0) \le (\log 2) / \beta$ for $\beta > 0$. -/
theorem softplusFn_sub_max_le {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    softplusFn β x - max x 0 ≤ Real.log 2 / β := by
  rw [softplusFn_def, div_eq_inv_mul]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hβ.le)
    apply Real.log_le_log (by positivity)
    have hbx : β * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le hx
    linarith [Real.exp_le_one_iff.mpr hbx]
  · rw [max_eq_left hx]
    have hbx : 0 ≤ β * x := mul_nonneg hβ.le hx
    have h1 : (1 : ℝ) ≤ Real.exp (β * x) := Real.one_le_exp hbx
    have hlog : Real.log (1 + Real.exp (β * x)) ≤ Real.log 2 + β * x := by
      calc
        Real.log (1 + Real.exp (β * x))
            ≤ Real.log (2 * Real.exp (β * x)) :=
              Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log (Real.exp (β * x)) :=
              Real.log_mul (by norm_num) (Real.exp_pos _).ne'
        _ = Real.log 2 + β * x := by rw [Real.log_exp]
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    have hsimp : β⁻¹ * (Real.log 2 + β * x) = β⁻¹ * Real.log 2 + x := by
      field_simp [hβ.ne']
    linarith

/-- Combined two-sided sharp ReLU approximation bounds for `softplusFn`. -/
theorem softplusFn_sub_max_bounds {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    0 < softplusFn β x - max x 0 ∧ softplusFn β x - max x 0 ≤ Real.log 2 / β :=
  ⟨softplusFn_sub_max_pos hβ x, softplusFn_sub_max_le hβ x⟩

/-- Pointwise convergence $\lim_{\beta \to +\infty} \mathrm{softplus}_\beta(x) = \max(x, 0)$. -/
theorem tendsto_softplusFn_atTop (x : ℝ) :
    Filter.Tendsto (fun β ↦ softplusFn β x) Filter.atTop (nhds (max x 0)) := by
  have hupper : Filter.Tendsto (fun β : ℝ ↦ max x 0 + Real.log 2 / β)
      Filter.atTop (nhds (max x 0)) := by
    have hdiv : Filter.Tendsto (fun β : ℝ ↦ Real.log 2 / β) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa using tendsto_const_nhds.add hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    linarith [softplusFn_sub_max_pos hβ x]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    linarith [softplusFn_sub_max_le hβ x]

/-! ### 3. Rectified Linear Unit (ReLU) -/

/-- The rectified linear unit $\mathrm{ReLU}(x) = \max(x, 0)$. -/
def reluFn (x : ℝ) : ℝ := max x 0

/-- Definitional formula for `reluFn`. -/
theorem reluFn_def (x : ℝ) : reluFn x = max x 0 := by rfl

/-- Evaluation of `reluFn` at $0$. -/
theorem reluFn_zero : reluFn 0 = 0 := by
  simp [reluFn_def]

/-- `reluFn x = x` for $x \ge 0$. -/
@[simp, grind =]
theorem reluFn_of_nonneg {x : ℝ} (hx : 0 ≤ x) : reluFn x = x :=
  max_eq_left hx

/-- `reluFn x = 0` for $x \le 0$. -/
@[simp, grind =]
theorem reluFn_of_nonpos {x : ℝ} (hx : x ≤ 0) : reluFn x = 0 :=
  max_eq_right hx

/-- `reluFn` is nonnegative everywhere. -/
theorem reluFn_nonneg (x : ℝ) : 0 ≤ reluFn x :=
  le_max_right x 0

/-- `x ≤ reluFn x` everywhere. -/
theorem le_reluFn (x : ℝ) : x ≤ reluFn x :=
  le_max_left x 0

/-- `reluFn x ≤ |x|` everywhere. -/
theorem reluFn_le_abs (x : ℝ) : reluFn x ≤ |x| := by
  rw [reluFn_def]
  exact max_le (le_abs_self x) (abs_nonneg x)

/-- Decomposition identity $\mathrm{ReLU}(x) - \mathrm{ReLU}(-x) = x$. -/
theorem reluFn_sub_reluFn_neg (x : ℝ) : reluFn x - reluFn (-x) = x := by
  rcases le_total 0 x with hx | hx
  · rw [reluFn_of_nonneg hx, reluFn_of_nonpos (neg_nonpos.mpr hx), sub_zero]
  · rw [reluFn_of_nonpos hx, reluFn_of_nonneg (neg_nonneg.mpr hx), zero_sub, neg_neg]

/-- Absolute value identity $\mathrm{ReLU}(x) + \mathrm{ReLU}(-x) = |x|$. -/
theorem reluFn_add_reluFn_neg (x : ℝ) : reluFn x + reluFn (-x) = |x| := by
  rcases le_total 0 x with hx | hx
  · rw [reluFn_of_nonneg hx, reluFn_of_nonpos (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  · rw [reluFn_of_nonpos hx, reluFn_of_nonneg (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]

/-- Positive homogeneity $\mathrm{ReLU}(c x) = c \mathrm{ReLU}(x)$ for $c \ge 0$. -/
theorem reluFn_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    reluFn (c * x) = c * reluFn x := by
  rw [reluFn_def, reluFn_def, mul_max_of_nonneg x 0 hc, mul_zero]

/-- Subadditivity $\mathrm{ReLU}(x + y) \le \mathrm{ReLU}(x) + \mathrm{ReLU}(y)$. -/
theorem reluFn_add_le (x y : ℝ) : reluFn (x + y) ≤ reluFn x + reluFn y := by
  rw [reluFn_def]
  exact max_le (add_le_add (le_reluFn x) (le_reluFn y))
    (add_nonneg (reluFn_nonneg x) (reluFn_nonneg y))

/-- `reluFn` is globally monotone on $\mathbb{R}$. -/
theorem monotone_reluFn : Monotone reluFn := by
  intro a b hab
  exact max_le_max_right 0 hab

/-- `reluFn` is globally convex on $\mathbb{R}$. -/
theorem convexOn_univ_reluFn : ConvexOn ℝ Set.univ reluFn := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc
    reluFn (a * x + b * y) ≤ reluFn (a * x) + reluFn (b * y) := reluFn_add_le _ _
    _ = a * reluFn x + b * reluFn y := by
      rw [reluFn_mul_of_nonneg ha, reluFn_mul_of_nonneg hb]

/-- `reluFn` is globally $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_one_reluFn : LipschitzWith 1 reluFn := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, reluFn_def]
  exact abs_max_sub_max_le_abs x y 0

/-- `reluFn` is globally continuous on $\mathbb{R}$. -/
theorem continuous_reluFn : Continuous reluFn :=
  lipschitzWith_one_reluFn.continuous

/-- Derivative of `reluFn` on $(0, \infty)$ is $1$. -/
theorem hasDerivAt_reluFn_of_pos {x : ℝ} (hx : 0 < x) : HasDerivAt reluFn 1 x := by
  refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact reluFn_of_nonneg (Set.mem_Ioi.mp hy).le

/-- Derivative of `reluFn` on $(-\infty, 0)$ is $0$. -/
theorem hasDerivAt_reluFn_of_neg {x : ℝ} (hx : x < 0) : HasDerivAt reluFn 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact reluFn_of_nonpos (Set.mem_Iio.mp hy).le

/-- Pointwise derivative of `reluFn` for $x > 0$. -/
theorem deriv_reluFn_of_pos {x : ℝ} (hx : 0 < x) : deriv reluFn x = 1 :=
  (hasDerivAt_reluFn_of_pos hx).deriv

/-- Pointwise derivative of `reluFn` for $x < 0$. -/
theorem deriv_reluFn_of_neg {x : ℝ} (hx : x < 0) : deriv reluFn x = 0 :=
  (hasDerivAt_reluFn_of_neg hx).deriv

/-- `reluFn` is not differentiable at $0$. -/
theorem not_differentiableAt_reluFn_zero : ¬ DifferentiableAt ℝ reluFn 0 := by
  intro h
  have hr : HasDerivWithinAt reluFn 1 (Set.Ici 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
      (fun y hy ↦ reluFn_of_nonneg hy) reluFn_zero
  have hl : HasDerivWithinAt reluFn 0 (Set.Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun y hy ↦ reluFn_of_nonpos hy) reluFn_zero
  have h1 : deriv reluFn 0 = 1 :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hr
  have h0 : deriv reluFn 0 = 0 :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hl
  linarith

/-! ### 4. Leaky ReLU -/

/-- The leaky rectified linear unit with negative-slope parameter $\alpha \in \mathbb{R}$. -/
noncomputable def leakyReluFn (α x : ℝ) : ℝ := if 0 ≤ x then x else α * x

/-- Definitional formula for `leakyReluFn`. -/
theorem leakyReluFn_def (α x : ℝ) : leakyReluFn α x = if 0 ≤ x then x else α * x := by rfl

/-- Evaluation of `leakyReluFn` at $0$. -/
theorem leakyReluFn_zero (α : ℝ) : leakyReluFn α 0 = 0 := by
  simp [leakyReluFn_def]

/-- `leakyReluFn α x = x` for $x \ge 0$. -/
@[simp, grind =]
theorem leakyReluFn_of_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) : leakyReluFn α x = x := by
  rw [leakyReluFn_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

/-- `leakyReluFn α x = α * x` for $x < 0$. -/
@[simp, grind =]
theorem leakyReluFn_of_neg (α : ℝ) {x : ℝ} (hx : x < 0) : leakyReluFn α x = α * x := by
  rw [leakyReluFn_def, ite_eq_right_iff]
  exact fun h ↦ absurd hx (not_lt.mpr h)

/-- At slope $\alpha = 0$, `leakyReluFn 0` coincides with `reluFn`. -/
@[simp, grind =]
theorem leakyReluFn_zero_slope (x : ℝ) : leakyReluFn 0 x = reluFn x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [leakyReluFn_of_nonneg 0 hx, reluFn_of_nonneg hx]
  · rw [leakyReluFn_of_neg 0 hx, zero_mul, reluFn_of_nonpos hx.le]

/-- At slope $\alpha = 1$, `leakyReluFn 1` is the identity function. -/
@[simp, grind =]
theorem leakyReluFn_one_slope (x : ℝ) : leakyReluFn 1 x = x := by
  rw [leakyReluFn_def]
  split_ifs <;> ring

/-- For $\alpha \le 1$, `leakyReluFn α x = max x (α * x)`. -/
theorem leakyReluFn_eq_max_of_le_one {α : ℝ} (hα : α ≤ 1) (x : ℝ) :
    leakyReluFn α x = max x (α * x) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [leakyReluFn_of_nonneg α hx]
    symm
    exact max_eq_left (by nlinarith)
  · rw [leakyReluFn_of_neg α hx]
    symm
    exact max_eq_right (by nlinarith)

/-- Positive homogeneity $\mathrm{LReLU}_\alpha(c x) = c \mathrm{LReLU}_\alpha(x)$ for $c \ge 0$. -/
theorem leakyReluFn_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (α x : ℝ) :
    leakyReluFn α (c * x) = c * leakyReluFn α x := by
  rcases hc.eq_or_lt with rfl | hc'
  · simp
  · rcases le_or_gt 0 x with hx | hx
    · rw [leakyReluFn_of_nonneg α (mul_nonneg hc'.le hx), leakyReluFn_of_nonneg α hx]
    · rw [leakyReluFn_of_neg α (mul_neg_of_pos_of_neg hc' hx), leakyReluFn_of_neg α hx]
      ring

/-- For $\alpha \ge 0$, `leakyReluFn α` is globally monotone. -/
theorem monotone_leakyReluFn {α : ℝ} (hα : 0 ≤ α) : Monotone (leakyReluFn α) := by
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · rw [leakyReluFn_of_nonneg α hx, leakyReluFn_of_nonneg α (hx.trans hxy)]
    exact hxy
  · rcases le_or_gt 0 y with hy | hy
    · rw [leakyReluFn_of_neg α hx, leakyReluFn_of_nonneg α hy]
      nlinarith
    · rw [leakyReluFn_of_neg α hx, leakyReluFn_of_neg α hy]
      exact mul_le_mul_of_nonneg_left hxy hα

/-- For $\alpha > 0$, `leakyReluFn α` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_leakyReluFn {α : ℝ} (hα : 0 < α) : StrictMono (leakyReluFn α) := by
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · rw [leakyReluFn_of_nonneg α hx, leakyReluFn_of_nonneg α (hx.trans hxy.le)]
    exact hxy
  · rcases le_or_gt 0 y with hy | hy
    · rw [leakyReluFn_of_neg α hx, leakyReluFn_of_nonneg α hy]
      nlinarith
    · rw [leakyReluFn_of_neg α hx, leakyReluFn_of_neg α hy]
      exact mul_lt_mul_of_pos_left hxy hα

/-- For $\alpha \le 1$, `leakyReluFn α` is globally convex on $\mathbb{R}$. -/
theorem convexOn_univ_leakyReluFn {α : ℝ} (hα : α ≤ 1) :
    ConvexOn ℝ Set.univ (leakyReluFn α) := by
  have heq : leakyReluFn α = fun x ↦ max x (α * x) :=
    funext (leakyReluFn_eq_max_of_le_one hα)
  rw [heq]
  have hid : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x) := convexOn_id convex_univ
  have hmul : ConvexOn ℝ Set.univ (fun x : ℝ ↦ α * x) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  exact hid.sup hmul

/-- Sharp pointwise Lipschitz inequality for `leakyReluFn α` for arbitrary
$\alpha \in \mathbb{R}$. -/
theorem abs_leakyReluFn_sub_le (α x y : ℝ) :
    |leakyReluFn α x - leakyReluFn α y| ≤ max 1 |α| * |x - y| := by
  have h1 : (1 : ℝ) ≤ max 1 |α| := le_max_left 1 |α|
  have hα : |α| ≤ max 1 |α| := le_max_right 1 |α|
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [leakyReluFn_of_nonneg α hx, leakyReluFn_of_nonneg α hy]
    nlinarith [abs_nonneg (x - y)]
  · rw [leakyReluFn_of_nonneg α hx, leakyReluFn_of_neg α hy]
    have habs : |x - y| = x - y := abs_of_pos (by linarith)
    calc
      |x - α * y| = |x + -(α * y)| := by ring_nf
      _ ≤ |x| + |-(α * y)| := abs_add_le _ _
      _ = x + |α| * (-y) := by
        rw [abs_neg, abs_mul, abs_of_nonneg hx, abs_of_neg hy]
      _ ≤ max 1 |α| * x + max 1 |α| * (-y) := by nlinarith
      _ = max 1 |α| * |x - y| := by rw [habs]; ring
  · rw [leakyReluFn_of_neg α hx, leakyReluFn_of_nonneg α hy]
    have habs : |x - y| = y - x := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
    calc
      |α * x - y| = |α * x + -y| := by ring_nf
      _ ≤ |α * x| + |-y| := abs_add_le _ _
      _ = |α| * (-x) + y := by
        rw [abs_neg, abs_mul, abs_of_neg hx, abs_of_nonneg hy]
      _ ≤ max 1 |α| * (-x) + max 1 |α| * y := by nlinarith
      _ = max 1 |α| * |x - y| := by rw [habs]; ring
  · rw [leakyReluFn_of_neg α hx, leakyReluFn_of_neg α hy]
    have hfac : α * x - α * y = α * (x - y) := by ring
    rw [hfac, abs_mul]
    exact mul_le_mul_of_nonneg_right hα (abs_nonneg _)

/-- Exact Lipschitz regularity of `leakyReluFn α` with constant $\max(1, |\alpha|)$. -/
theorem lipschitzWith_leakyReluFn (α : ℝ) :
    LipschitzWith (Real.toNNReal (max 1 |α|)) (leakyReluFn α) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hnn : 0 ≤ max (1 : ℝ) |α| := le_trans zero_le_one (le_max_left 1 |α|)
  simpa [Real.dist_eq, Real.coe_toNNReal _ hnn] using abs_leakyReluFn_sub_le α x y

/-- For $|\alpha| \le 1$, `leakyReluFn α` is globally $1$-Lipschitz. -/
theorem lipschitzWith_one_leakyReluFn {α : ℝ} (hα : |α| ≤ 1) :
    LipschitzWith 1 (leakyReluFn α) := by
  have hmax : max (1 : ℝ) |α| = 1 := max_eq_left hα
  simpa [hmax] using lipschitzWith_leakyReluFn α

/-- Derivative of `leakyReluFn α` on $(0, \infty)$ is $1$. -/
theorem hasDerivAt_leakyReluFn_of_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (leakyReluFn α) 1 x := by
  refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact leakyReluFn_of_nonneg α (Set.mem_Ioi.mp hy).le

/-- Derivative of `leakyReluFn α` on $(-\infty, 0)$ is $\alpha$. -/
theorem hasDerivAt_leakyReluFn_of_neg (α : ℝ) {x : ℝ} (hx : x < 0) :
    HasDerivAt (leakyReluFn α) α x := by
  refine (by simpa using (hasDerivAt_id x).const_mul α :
    HasDerivAt (fun y : ℝ ↦ α * y) α x).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact leakyReluFn_of_neg α (Set.mem_Iio.mp hy)

/-- Pointwise derivative of `leakyReluFn α` for $x > 0$. -/
theorem deriv_leakyReluFn_of_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (leakyReluFn α) x = 1 :=
  (hasDerivAt_leakyReluFn_of_pos α hx).deriv

/-- Pointwise derivative of `leakyReluFn α` for $x < 0$. -/
theorem deriv_leakyReluFn_of_neg (α : ℝ) {x : ℝ} (hx : x < 0) :
    deriv (leakyReluFn α) x = α :=
  (hasDerivAt_leakyReluFn_of_neg α hx).deriv

/-- For $\alpha \ne 1$, `leakyReluFn α` is not differentiable at $0$. -/
theorem not_differentiableAt_leakyReluFn_zero {α : ℝ} (hα : α ≠ 1) :
    ¬ DifferentiableAt ℝ (leakyReluFn α) 0 := by
  intro h
  have hr : HasDerivWithinAt (leakyReluFn α) 1 (Set.Ici 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
      (fun y hy ↦ leakyReluFn_of_nonneg α hy) (leakyReluFn_zero α)
  have hl : HasDerivWithinAt (leakyReluFn α) α (Set.Iic 0) 0 := by
    have hmul : HasDerivAt (fun y : ℝ ↦ α * y) α 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul α
    refine hmul.hasDerivWithinAt.congr (fun y hy ↦ ?_) (by simp)
    rcases (Set.mem_Iic.mp hy).eq_or_lt with rfl | hy'
    · simp
    · exact leakyReluFn_of_neg α hy'
  have h1 : deriv (leakyReluFn α) 0 = 1 :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hr
  have h2 : deriv (leakyReluFn α) 0 = α :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hl
  exact hα (h2.symm.trans h1)

/-! ### 5. Swish / SiLU Activation -/

/-- The Swish / SiLU activation function $\mathrm{Swish}(x) = x \sigma(x)$. -/
noncomputable def swishSiluFn (x : ℝ) : ℝ := x * logisticSigmoid x

/-- Definitional formula for `swishSiluFn`. -/
theorem swishSiluFn_def (x : ℝ) : swishSiluFn x = x * logisticSigmoid x := by rfl

/-- Evaluation of `swishSiluFn` at $0$. -/
@[simp, grind =]
theorem swishSiluFn_zero : swishSiluFn 0 = 0 := by
  simp [swishSiluFn_def]

/-- Antisymmetric reflection identity $\mathrm{Swish}(x) - \mathrm{Swish}(-x) = x$. -/
theorem swishSiluFn_sub_swishSiluFn_neg (x : ℝ) : swishSiluFn x - swishSiluFn (-x) = x := by
  rw [swishSiluFn_def, swishSiluFn_def, logisticSigmoid_neg]
  ring

/-- `swishSiluFn` is $C^n$ for every smoothness order $n$. -/
theorem contDiff_swishSiluFn {n : WithTop ℕ∞} : ContDiff ℝ n swishSiluFn := by
  have heq : swishSiluFn = fun x ↦ x * logisticSigmoid x := funext swishSiluFn_def
  rw [heq]
  exact contDiff_id.mul contDiff_logisticSigmoid

/-- First derivative of `swishSiluFn`:
$\mathrm{Swish}'(x) = \sigma(x)\bigl(1 + x(1 - \sigma(x))\bigr)$. -/
theorem hasDerivAt_swishSiluFn (x : ℝ) :
    HasDerivAt swishSiluFn
      (logisticSigmoid x * (1 + x * (1 - logisticSigmoid x))) x := by
  have heq : swishSiluFn = fun y ↦ y * logisticSigmoid y := funext swishSiluFn_def
  rw [heq]
  have hmul : HasDerivAt (fun y ↦ y * logisticSigmoid y)
      (1 * logisticSigmoid x + x * (logisticSigmoid x * (1 - logisticSigmoid x))) x :=
    (hasDerivAt_id x).mul (hasDerivAt_logisticSigmoid x)
  convert hmul using 1
  ring

/-- Pointwise formula for `deriv swishSiluFn`. -/
theorem deriv_swishSiluFn (x : ℝ) :
    deriv swishSiluFn x = logisticSigmoid x * (1 + x * (1 - logisticSigmoid x)) :=
  (hasDerivAt_swishSiluFn x).deriv

/-- Derivative reflection symmetry $\mathrm{Swish}'(x) + \mathrm{Swish}'(-x) = 1$. -/
theorem deriv_swishSiluFn_add_neg (x : ℝ) :
    deriv swishSiluFn x + deriv swishSiluFn (-x) = 1 := by
  rw [deriv_swishSiluFn, deriv_swishSiluFn, logisticSigmoid_neg]
  ring

private lemma logisticSigmoid_eq_exp_div (x : ℝ) :
    logisticSigmoid x = Real.exp x / (1 + Real.exp x) := by
  rw [logisticSigmoid_def]
  have h1 : 1 + Real.exp (-x) ≠ 0 := by positivity
  have h2 : 1 + Real.exp x ≠ 0 := by positivity
  have hmul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [h1, h2]
  linarith [hmul]

/-- Rational exponential identity for $\mathrm{Swish}'(x) - 1$. -/
theorem deriv_swishSiluFn_sub_one (x : ℝ) :
    deriv swishSiluFn x - 1 = ((x - 1) * Real.exp x - 1) / (1 + Real.exp x) ^ 2 := by
  rw [deriv_swishSiluFn, logisticSigmoid_eq_exp_div]
  have hpos : 1 + Real.exp x ≠ 0 := by positivity
  field_simp [hpos]
  ring

private lemma deriv_swishSiluFn_eq_factor (x : ℝ) :
    deriv swishSiluFn x =
      logisticSigmoid x * (Real.exp x + x + 1) / (1 + Real.exp x) := by
  rw [deriv_swishSiluFn, logisticSigmoid_eq_exp_div]
  have hpos : 1 + Real.exp x ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- Strict global lower bound $-1/3 < \mathrm{Swish}(x)$. -/
theorem neg_third_lt_swishSiluFn (x : ℝ) : -(1 / 3 : ℝ) < swishSiluFn x := by
  rcases le_or_gt 0 x with hx | hx
  · have hnn : 0 ≤ swishSiluFn x :=
      mul_nonneg hx (logisticSigmoid_nonneg x)
    linarith
  · set t := -x with ht_def
    have ht : 0 < t := neg_pos.mpr hx
    have hsum : ∑ i ∈ Finset.range 4, t ^ i / (i.factorial : ℝ) ≤ Real.exp t :=
      Real.sum_le_exp_of_nonneg ht.le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
    have hcube : 0 < t ^ 3 / 6 := by positivity
    have hpoly : 3 * t < 1 + Real.exp t := by
      nlinarith [sq_nonneg (t - 2)]
    rw [swishSiluFn_def, logisticSigmoid_def, show -x = t from rfl,
      show x = -t by linarith]
    have hden : 0 < 1 + Real.exp t := by positivity
    rw [neg_mul, ← div_eq_mul_inv, neg_lt_neg_iff, div_lt_iff₀ hden]
    linarith

/-- Sharp exponential global lower bound $-e^{-1} < \mathrm{Swish}(x)$. -/
theorem neg_exp_neg_one_lt_swishSiluFn (x : ℝ) : -Real.exp (-1) < swishSiluFn x := by
  rcases le_or_gt 0 x with hx | hx
  · have hnn : 0 ≤ swishSiluFn x := mul_nonneg hx (logisticSigmoid_nonneg x)
    linarith [Real.exp_pos (-1 : ℝ)]
  · set t := -x with ht_def
    have ht : 0 < t := neg_pos.mpr hx
    have hle : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
    have hmul : t * Real.exp 1 ≤ Real.exp t := by
      have hexp : Real.exp (t - 1) * Real.exp 1 = Real.exp t := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hstrict : t * Real.exp 1 < 1 + Real.exp t := by linarith
    have hden : 0 < 1 + Real.exp t := by positivity
    have hinv : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    rw [swishSiluFn_def, logisticSigmoid_def, show -x = t from rfl,
      show x = -t by linarith, neg_mul, ← div_eq_mul_inv, neg_lt_neg_iff, hinv,
      div_lt_iff₀ hden, ← div_eq_inv_mul, lt_div_iff₀ (Real.exp_pos 1)]
    linarith

/-- Characterization of global minimizers of `swishSiluFn`: $x_0$ is a global minimizer if and
only if $e^{x_0} + x_0 + 1 = 0$, in which case $x_0 \in (-2, -1)$ and
$\mathrm{Swish}(x_0) = x_0 + 1 < 0$. -/
theorem isMinOn_swishSiluFn_iff (x₀ : ℝ) :
    IsMinOn swishSiluFn Set.univ x₀ ↔ Real.exp x₀ + x₀ + 1 = 0 := by
  let g : ℝ → ℝ := fun x ↦ Real.exp x + x + 1
  have hg_mono : StrictMono g := fun a b hab ↦ by
    dsimp [g]
    linarith [Real.exp_lt_exp.mpr hab]
  constructor
  · intro hmin
    have hderiv0 : deriv swishSiluFn x₀ = 0 :=
      (hmin.isLocalMin Filter.univ_mem).deriv_eq_zero
    rw [deriv_swishSiluFn_eq_factor] at hderiv0
    have hden : (1 + Real.exp x₀ : ℝ) ≠ 0 := by positivity
    have hsig : logisticSigmoid x₀ ≠ 0 := (logisticSigmoid_pos x₀).ne'
    have hmul0 : logisticSigmoid x₀ * (Real.exp x₀ + x₀ + 1) = 0 :=
      (div_eq_zero_iff.mp hderiv0).resolve_right hden
    exact (mul_eq_zero.mp hmul0).resolve_left hsig
  · intro hg0
    have hanti : StrictAntiOn swishSiluFn (Set.Iic x₀) := by
      apply strictAntiOn_of_deriv_neg (convex_Iic x₀)
      · exact (contDiff_swishSiluFn (n := 1)).continuous.continuousOn
      · intro x hx
        rw [interior_Iic] at hx
        rw [deriv_swishSiluFn_eq_factor]
        have hgx : Real.exp x + x + 1 < 0 := by
          have := hg_mono (Set.mem_Iio.mp hx)
          dsimp [g] at this
          linarith
        exact div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (logisticSigmoid_pos x) hgx) (by positivity)
    have hmono : StrictMonoOn swishSiluFn (Set.Ici x₀) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici x₀)
      · exact (contDiff_swishSiluFn (n := 1)).continuous.continuousOn
      · intro x hx
        rw [interior_Ici] at hx
        rw [deriv_swishSiluFn_eq_factor]
        have hgx : 0 < Real.exp x + x + 1 := by
          have := hg_mono (Set.mem_Ioi.mp hx)
          dsimp [g] at this
          linarith
        exact div_pos (mul_pos (logisticSigmoid_pos x) hgx) (by positivity)
    intro x _
    rcases le_total x x₀ with hx | hx
    · exact hanti.antitoneOn hx le_rfl hx
    · exact hmono.monotoneOn le_rfl hx hx

/-- If $x_0$ satisfies $e^{x_0} + x_0 + 1 = 0$, then $x_0 \in (-2, -1)$ and
$\mathrm{Swish}(x_0) = x_0 + 1 < 0$. -/
theorem swishSiluFn_minimizer_props {x₀ : ℝ} (h : Real.exp x₀ + x₀ + 1 = 0) :
    x₀ ∈ Set.Ioo (-2 : ℝ) (-1) ∧ swishSiluFn x₀ = x₀ + 1 ∧ swishSiluFn x₀ < 0 := by
  have hx_lt : x₀ < -1 := by linarith [Real.exp_pos x₀]
  have hx_gt : -2 < x₀ := by
    by_contra hle
    push Not at hle
    have hexp : Real.exp x₀ ≤ Real.exp (-2) := Real.exp_le_exp.mpr hle
    have hlt1 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hval : swishSiluFn x₀ = x₀ + 1 := by
    rw [swishSiluFn_def, logisticSigmoid_eq_exp_div]
    have h1 : 1 + Real.exp x₀ = -x₀ := by linarith
    have h2 : Real.exp x₀ = -(x₀ + 1) := by linarith
    have hxne : x₀ ≠ 0 := by linarith
    rw [h1, h2]
    field_simp [hxne]
  exact ⟨⟨hx_gt, hx_lt⟩, hval, by linarith⟩

/-- `swishSiluFn` admits a unique global minimizer on $\mathbb{R}$. -/
theorem existsUnique_isMinOn_swishSiluFn :
    ∃! x₀ : ℝ, IsMinOn swishSiluFn Set.univ x₀ := by
  let g : ℝ → ℝ := fun x ↦ Real.exp x + x + 1
  have hg_cont : Continuous g := (Real.continuous_exp.add continuous_id).add continuous_const
  have hg_mono : StrictMono g := fun a b hab ↦ by
    dsimp [g]
    linarith [Real.exp_lt_exp.mpr hab]
  have hneg : g (-2) < 0 := by
    dsimp [g]
    have hlt1 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hpos : 0 < g (-1) := by
    dsimp [g]
    linarith [Real.exp_pos (-1 : ℝ)]
  have hmem : (0 : ℝ) ∈ Set.Icc (g (-2)) (g (-1)) := ⟨hneg.le, hpos.le⟩
  obtain ⟨x₀, _, hx₀⟩ :=
    intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1) hg_cont.continuousOn hmem
  refine ⟨x₀, (isMinOn_swishSiluFn_iff x₀).mpr hx₀, fun y hy ↦ ?_⟩
  have hy0 : g y = 0 := (isMinOn_swishSiluFn_iff y).mp hy
  exact hg_mono.injective (hy0.trans hx₀.symm)

/-- Uniform strict upper bound $\mathrm{Swish}'(x) < 1 + e^{-2}$. -/
theorem deriv_swishSiluFn_lt_one_add_exp_neg_two (x : ℝ) :
    deriv swishSiluFn x < 1 + Real.exp (-2) := by
  have hsub := deriv_swishSiluFn_sub_one x
  have hlin : x - 1 ≤ Real.exp (x - 2) := by
    linarith [Real.add_one_le_exp (x - 2)]
  have hexp_split : Real.exp (x - 2) = Real.exp x * Real.exp (-2) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  have hmul : (x - 1) * Real.exp x ≤ Real.exp (-2) * (Real.exp x) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (hlin.trans_eq hexp_split) (Real.exp_pos x).le
    nlinarith
  have hsq : (Real.exp x) ^ 2 < (1 + Real.exp x) ^ 2 := by
    nlinarith [Real.exp_pos x]
  have hnum : (x - 1) * Real.exp x - 1 < Real.exp (-2) * (1 + Real.exp x) ^ 2 := by
    have h1 : Real.exp (-2) * (Real.exp x) ^ 2 < Real.exp (-2) * (1 + Real.exp x) ^ 2 :=
      mul_lt_mul_of_pos_left hsq (Real.exp_pos _)
    linarith
  have hden : 0 < (1 + Real.exp x) ^ 2 := by positivity
  have hdiv : ((x - 1) * Real.exp x - 1) / (1 + Real.exp x) ^ 2 < Real.exp (-2) :=
    (div_lt_iff₀ hden).mpr hnum
  linarith

/-- Uniform strict lower bound $-e^{-2} < \mathrm{Swish}'(x)$. -/
theorem neg_exp_neg_two_lt_deriv_swishSiluFn (x : ℝ) :
    -Real.exp (-2) < deriv swishSiluFn x := by
  have hsym := deriv_swishSiluFn_add_neg x
  have hup := deriv_swishSiluFn_lt_one_add_exp_neg_two (-x)
  linarith

/-- Uniform derivative norm bound $|\mathrm{Swish}'(x)| \le 1 + e^{-2}$. -/
theorem abs_deriv_swishSiluFn_le (x : ℝ) :
    |deriv swishSiluFn x| ≤ 1 + Real.exp (-2) := by
  rw [abs_le]
  exact ⟨by linarith [neg_exp_neg_two_lt_deriv_swishSiluFn x],
    (deriv_swishSiluFn_lt_one_add_exp_neg_two x).le⟩

/-- Rational derivative norm bound $|\mathrm{Swish}'(x)| \le 6 / 5$. -/
theorem abs_deriv_swishSiluFn_le_six_fifths (x : ℝ) :
    |deriv swishSiluFn x| ≤ 6 / 5 := by
  linarith [abs_deriv_swishSiluFn_le x, exp_neg_two_lt_fifth]

/-- `swishSiluFn` is globally $(1 + e^{-2})$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_swishSiluFn :
    LipschitzWith (Real.toNNReal (1 + Real.exp (-2))) swishSiluFn := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_swishSiluFn x).differentiableAt)
  intro x
  have hnn : 0 ≤ 1 + Real.exp (-2 : ℝ) := by positivity
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hnn]
  exact abs_deriv_swishSiluFn_le x

/-- `swishSiluFn` is globally $(6 / 5)$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_six_fifths_swishSiluFn :
    LipschitzWith (6 / 5 : ℝ≥0) swishSiluFn := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_swishSiluFn x).differentiableAt)
  intro x
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  simpa using abs_deriv_swishSiluFn_le_six_fifths x

/-- At $x = 2$, $\mathrm{Swish}'(2) > 1$. -/
theorem one_lt_deriv_swishSiluFn_two : 1 < deriv swishSiluFn 2 := by
  have hsub := deriv_swishSiluFn_sub_one 2
  have hexp : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hpos : 0 < ((2 - 1) * Real.exp 2 - 1) / (1 + Real.exp 2) ^ 2 := by
    apply div_pos
    · linarith
    · positivity
  linarith

/-- Sharpness: `swishSiluFn` is not $1$-Lipschitz on $\mathbb{R}$. -/
theorem not_lipschitzWith_one_swishSiluFn : ¬ LipschitzWith 1 swishSiluFn := by
  intro hL
  have h2 : HasDerivAt swishSiluFn (deriv swishSiluFn 2) 2 := by
    rw [deriv_swishSiluFn]
    exact hasDerivAt_swishSiluFn 2
  have hle := abs_le_of_lipschitzWith_hasDerivAt hL h2
  have hgt := one_lt_deriv_swishSiluFn_two
  rw [abs_of_pos (by linarith)] at hle
  norm_num at hle
  linarith

/-- Non-degenerate negative witness: $\mathrm{Swish}(-1) < 0$. -/
theorem swishSiluFn_neg_one_lt_zero : swishSiluFn (-1) < 0 := by
  rw [swishSiluFn_def]
  exact mul_neg_of_neg_of_pos (by norm_num) (logisticSigmoid_pos _)

/-- Non-degenerate positive witness: $\mathrm{Swish}(1) > 0$. -/
theorem swishSiluFn_one_pos : 0 < swishSiluFn 1 := by
  rw [swishSiluFn_def]
  exact mul_pos (by norm_num) (logisticSigmoid_pos _)

end SpecialActivation

end
