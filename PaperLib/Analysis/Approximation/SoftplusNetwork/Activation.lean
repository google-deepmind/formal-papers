/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rescaled Softplus Activation and 1D Cosine $C^1$ Smoothing

Develops the Layer 3 scalar activation theory for the rescaled Softplus family
$\mathrm{sp}_\tau(z) = \tau^{-1} \ln(1 + e^{\tau z})$ built on `Real.softplus` and its $C^1$
smoothing approximation to one-dimensional cosine modes on $[-1, 1]$:

1. **Rescaled Softplus activation (`Real.rescaledSoftplus`)**:
   positivity, strict domination over `Real.relu`, uniform $O(\tau^{-1})$ ReLU approximation as
   $\tau \to +\infty$, divergence at $z = 0$ as $\tau \to 0^+$ (refuting the informal claim
   $\mathrm{sp}_\tau \to \mathrm{ReLU}$ as $\tau \to 0$), exact first and second derivatives,
   $C^\infty$ smoothness, $1$-Lipschitzness, $(\tau / 4)$-Lipschitzness of the derivative, and
   uniform $W^{1,\infty}$ bounds on $[-2, 2]$.
2. **1D cosine ReLU integral and $C^1$ Softplus smoothing (`Real.cosSoftplusApprox`)**:
   the exact identity
   $\cos(\xi z) = 1 - \xi^2 \int_0^1 \cos(\xi t)(\mathrm{ReLU}(z - t) +
   \mathrm{ReLU}(-z - t))\,dt$ on $[-1, 1]$, together with uniform $C^0$ and $C^1$ error bounds of
   order $O(\xi^2 \tau^{-1})$ when replacing `Real.relu` by `Real.rescaledSoftplus τ`.

## Main declarations

* `Real.rescaledSoftplus`, `Real.rescaledSoftplus_def`, `Real.rescaledSoftplus_zero`,
  `Real.rescaledSoftplus_one`, `Real.rescaledSoftplus_pos`, `Real.lt_rescaledSoftplus`,
  `Real.relu_lt_rescaledSoftplus`, `Real.rescaledSoftplus_sub_relu_pos`,
  `Real.rescaledSoftplus_sub_relu_le`, `Real.abs_rescaledSoftplus_sub_relu_le`,
  `Real.tendsto_rescaledSoftplus_atTop`, `Real.tendsto_rescaledSoftplus_zero_nhdsGT`,
  `Real.not_tendsto_rescaledSoftplus_zero_nhdsGT`.
* `Real.hasDerivAt_rescaledSoftplus`, `Real.differentiable_rescaledSoftplus`,
  `Real.continuous_rescaledSoftplus`, `Real.deriv_rescaledSoftplus`,
  `Real.continuous_deriv_rescaledSoftplus`, `Real.deriv_rescaledSoftplus_pos`,
  `Real.deriv_rescaledSoftplus_lt_one`, `Real.abs_deriv_rescaledSoftplus_le_one`,
  `Real.lipschitzWith_rescaledSoftplus`, `Real.abs_rescaledSoftplus_sub_le`,
  `Real.hasDerivAt_deriv_rescaledSoftplus`, `Real.deriv_deriv_rescaledSoftplus`,
  `Real.contDiff_rescaledSoftplus`, `Real.abs_deriv_deriv_rescaledSoftplus_le`,
  `Real.lipschitzWith_deriv_rescaledSoftplus`, `Real.abs_deriv_rescaledSoftplus_sub_le`,
  `Real.abs_rescaledSoftplus_le_of_abs_le`, `Real.abs_rescaledSoftplus_le_add_log_two_div`,
  `Real.abs_rescaledSoftplus_le_add_inv`, `Real.abs_rescaledSoftplus_le_three`,
  `Real.abs_rescaledSoftplus_add_deriv_le`.
* `Real.cos_eq_one_sub_sq_mul_integral_relu`, `Real.cosSoftplusApprox`,
  `Real.cosSoftplusApprox_def`, `Real.cosSoftplusApprox_neg`,
  `Real.abs_cosSoftplusApprox_sub_cos_le`, `Real.hasDerivAt_cosSoftplusApprox`,
  `Real.deriv_cosSoftplusApprox`, `Real.abs_deriv_cosSoftplusApprox_sub_le`.

## References

* Jianfeng Lu, Yulong Lu, *A Priori Generalization Error Analysis of Two-Layer Neural Networks
  for Solving High Dimensional Schr\"odinger Eigenvalue Problems*, arXiv:2105.01228 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace Real

/-! ### 1. Rescaled Softplus Activation Function -/

section RescaledSoftplus

/-- Rescaled Softplus activation $\mathrm{sp}_\tau(z) = \tau^{-1} \ln(1 + e^{\tau z})$. -/
def rescaledSoftplus (τ z : ℝ) : ℝ := τ⁻¹ * Real.softplus (τ * z)

/-- Definitional expansion of `Real.rescaledSoftplus`. -/
theorem rescaledSoftplus_def (τ z : ℝ) :
    rescaledSoftplus τ z = τ⁻¹ * Real.softplus (τ * z) := rfl

@[simp, grind =] theorem rescaledSoftplus_zero (τ : ℝ) :
    rescaledSoftplus τ 0 = Real.log 2 / τ := by
  rw [rescaledSoftplus_def, mul_zero, Real.softplus_zero, div_eq_inv_mul]

@[simp, grind =] theorem rescaledSoftplus_one (z : ℝ) :
    rescaledSoftplus 1 z = Real.softplus z := by
  rw [rescaledSoftplus_def, inv_one, one_mul, one_mul]

@[simp, grind =] theorem rescaledSoftplus_zero_scale (z : ℝ) :
    rescaledSoftplus 0 z = 0 := by
  rw [rescaledSoftplus_def, inv_zero, zero_mul]

/-- For $\tau > 0$, `Real.rescaledSoftplus τ z` is strictly positive everywhere. -/
theorem rescaledSoftplus_pos {τ : ℝ} (hτ : 0 < τ) (z : ℝ) : 0 < rescaledSoftplus τ z :=
  mul_pos (inv_pos.mpr hτ) (Real.softplus_pos _)

/-- For $\tau > 0$, `Real.rescaledSoftplus τ z` is nonnegative everywhere. -/
theorem rescaledSoftplus_nonneg {τ : ℝ} (hτ : 0 < τ) (z : ℝ) : 0 ≤ rescaledSoftplus τ z :=
  (rescaledSoftplus_pos hτ z).le

/-- For $\tau > 0$, `z < Real.rescaledSoftplus τ z` for all `z : ℝ`. -/
theorem lt_rescaledSoftplus {τ : ℝ} (hτ : 0 < τ) (z : ℝ) : z < rescaledSoftplus τ z := by
  rw [rescaledSoftplus_def]
  have h := mul_lt_mul_of_pos_left (Real.lt_softplus (τ * z)) (inv_pos.mpr hτ)
  rwa [inv_mul_cancel_left₀ hτ.ne'] at h

/-- For $\tau > 0$, `Real.rescaledSoftplus τ` strictly dominates `Real.relu` everywhere. -/
theorem relu_lt_rescaledSoftplus {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    Real.relu z < rescaledSoftplus τ z := by
  rw [Real.relu_def]
  exact max_lt (rescaledSoftplus_pos hτ z) (lt_rescaledSoftplus hτ z)

/-- For $\tau > 0$, `Real.rescaledSoftplus τ z - Real.relu z` is strictly positive. -/
theorem rescaledSoftplus_sub_relu_pos {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    0 < rescaledSoftplus τ z - Real.relu z :=
  sub_pos.mpr (relu_lt_rescaledSoftplus hτ z)

/-- Uniform upper bound `rescaledSoftplus τ z - relu z ≤ log 2 / τ` for all $\tau > 0$ and
$z \in \mathbb{R}$. -/
theorem rescaledSoftplus_sub_relu_le {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    rescaledSoftplus τ z - Real.relu z ≤ Real.log 2 / τ := by
  rcases le_total z 0 with hz | hz
  · rw [Real.relu_of_nonpos hz, sub_zero, rescaledSoftplus_def, div_eq_inv_mul]
    have hsp : Real.softplus (τ * z) ≤ Real.log 2 := by
      rw [Real.softplus_def]
      exact Real.log_le_log (by positivity)
        (by linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hτ.le hz)])
    exact mul_le_mul_of_nonneg_left hsp (inv_nonneg.mpr hτ.le)
  · rw [Real.relu_of_nonneg hz, rescaledSoftplus_def, div_eq_inv_mul]
    have hsub : Real.softplus (τ * z) - τ * z ≤ Real.log 2 := by
      rw [Real.softplus_def]
      have hpos : 0 < Real.exp (τ * z) := Real.exp_pos _
      have hlog : Real.log (1 + Real.exp (τ * z)) - τ * z =
          Real.log (1 + Real.exp (-(τ * z))) := by
        have h1 : Real.log (1 + Real.exp (τ * z)) - Real.log (Real.exp (τ * z)) =
            Real.log ((1 + Real.exp (τ * z)) / Real.exp (τ * z)) :=
          (Real.log_div (by positivity) hpos.ne').symm
        rw [Real.log_exp] at h1
        rw [h1, add_div, div_self hpos.ne', one_div, ← Real.exp_neg, add_comm]
      rw [hlog]
      exact Real.log_le_log (by positivity)
        (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hτ.le hz))])
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hτ.le)
    rwa [mul_sub, inv_mul_cancel_left₀ hτ.ne'] at hmul

/-- Uniform absolute ReLU approximation error `|rescaledSoftplus τ z - relu z| ≤ log 2 / τ`. -/
theorem abs_rescaledSoftplus_sub_relu_le {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    |rescaledSoftplus τ z - Real.relu z| ≤ Real.log 2 / τ := by
  rw [abs_of_pos (rescaledSoftplus_sub_relu_pos hτ z)]
  exact rescaledSoftplus_sub_relu_le hτ z

/-- Pointwise convergence `rescaledSoftplus τ z → relu z` as $\tau \to +\infty$. -/
theorem tendsto_rescaledSoftplus_atTop (z : ℝ) :
    Tendsto (fun τ ↦ rescaledSoftplus τ z) atTop (nhds (Real.relu z)) := by
  have hlow : ∀ᶠ τ : ℝ in atTop, Real.relu z ≤ rescaledSoftplus τ z :=
    eventually_atTop.mpr ⟨1, fun τ hτ ↦ (relu_lt_rescaledSoftplus (by linarith) z).le⟩
  have hhigh : ∀ᶠ τ : ℝ in atTop, rescaledSoftplus τ z ≤ Real.relu z + Real.log 2 / τ :=
    eventually_atTop.mpr ⟨1, fun τ hτ ↦ by
      have hτ0 : 0 < τ := by linarith
      linarith [rescaledSoftplus_sub_relu_le hτ0 z]⟩
  have hlim : Tendsto (fun τ : ℝ ↦ Real.relu z + Real.log 2 / τ) atTop (nhds (Real.relu z)) := by
    have hdiv : Tendsto (fun τ : ℝ ↦ Real.log 2 / τ) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using (tendsto_const_nhds (x := Real.relu z)).add hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlow hhigh

/-- Divergence at the origin as $\tau \to 0^+$: `rescaledSoftplus τ 0 → +∞` along `𝓝[>] 0`,
refuting the informal claim that $\mathrm{sp}_\tau \to \mathrm{ReLU}$ as $\tau \to 0$. -/
theorem tendsto_rescaledSoftplus_zero_nhdsGT :
    Tendsto (fun τ ↦ rescaledSoftplus τ 0) (nhdsWithin 0 (Ioi 0)) atTop := by
  simp_rw [rescaledSoftplus_zero, div_eq_mul_inv]
  exact Filter.Tendsto.const_mul_atTop (Real.log_pos one_lt_two) tendsto_inv_nhdsGT_zero

/-- Explicit negation of convergence at `0` as $\tau \to 0^+$. -/
theorem not_tendsto_rescaledSoftplus_zero_nhdsGT :
    ¬ Tendsto (fun τ ↦ rescaledSoftplus τ 0) (nhdsWithin 0 (Ioi 0)) (nhds (Real.relu 0)) := fun h ↦
  not_tendsto_nhds_of_tendsto_atTop tendsto_rescaledSoftplus_zero_nhdsGT (Real.relu 0) h

/-- First derivative of `Real.rescaledSoftplus τ` for $\tau \ne 0$:
$\mathrm{sp}_\tau'(z) = e^{\tau z} / (1 + e^{\tau z})$. -/
theorem hasDerivAt_rescaledSoftplus {τ : ℝ} (hτ : τ ≠ 0) (z : ℝ) :
    HasDerivAt (rescaledSoftplus τ) (Real.exp (τ * z) / (1 + Real.exp (τ * z))) z := by
  have hfun : rescaledSoftplus τ = fun y ↦ τ⁻¹ * Real.softplus (τ * y) :=
    funext (rescaledSoftplus_def τ)
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ ↦ τ * y) τ z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul τ
  have h3 := ((Real.hasDerivAt_softplus (τ * z)).comp z h1).const_mul τ⁻¹
  have heq : τ⁻¹ * (Real.exp (τ * z) / (1 + Real.exp (τ * z)) * τ) =
      Real.exp (τ * z) / (1 + Real.exp (τ * z)) := by field_simp [hτ]
  simpa only [Function.comp_def, heq] using h3

/-- `Real.rescaledSoftplus τ` is differentiable on `ℝ` for every $\tau \in \mathbb{R}$. -/
theorem differentiable_rescaledSoftplus (τ : ℝ) : Differentiable ℝ (rescaledSoftplus τ) := by
  by_cases hτ : τ = 0
  · subst hτ
    rw [show rescaledSoftplus 0 = fun _ ↦ 0 from funext rescaledSoftplus_zero_scale]
    exact differentiable_const 0
  · exact fun z ↦ (hasDerivAt_rescaledSoftplus hτ z).differentiableAt

/-- `Real.rescaledSoftplus τ` is continuous on `ℝ` for every $\tau \in \mathbb{R}$. -/
theorem continuous_rescaledSoftplus (τ : ℝ) : Continuous (rescaledSoftplus τ) :=
  (differentiable_rescaledSoftplus τ).continuous

@[simp] theorem deriv_rescaledSoftplus {τ : ℝ} (hτ : τ ≠ 0) (z : ℝ) :
    deriv (rescaledSoftplus τ) z = Real.exp (τ * z) / (1 + Real.exp (τ * z)) :=
  (hasDerivAt_rescaledSoftplus hτ z).deriv

/-- Continuity of `deriv (rescaledSoftplus τ)` on `ℝ` for every $\tau \in \mathbb{R}$. -/
theorem continuous_deriv_rescaledSoftplus (τ : ℝ) : Continuous (deriv (rescaledSoftplus τ)) := by
  by_cases hτ : τ = 0
  · subst hτ
    rw [show deriv (rescaledSoftplus 0) = fun _ ↦ 0 from funext fun z ↦ by
      rw [show rescaledSoftplus 0 = fun _ ↦ 0 from funext rescaledSoftplus_zero_scale, deriv_const]]
    exact continuous_const
  · rw [show deriv (rescaledSoftplus τ) = fun u ↦ Real.exp (τ * u) / (1 + Real.exp (τ * u)) from
      funext (deriv_rescaledSoftplus hτ)]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div
      (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      (fun _ ↦ by positivity)

/-- For $\tau \ne 0$, the first derivative of `rescaledSoftplus τ` is strictly positive. -/
theorem deriv_rescaledSoftplus_pos {τ : ℝ} (hτ : τ ≠ 0) (z : ℝ) :
    0 < deriv (rescaledSoftplus τ) z := by
  rw [deriv_rescaledSoftplus hτ z]; positivity

/-- For $\tau \ne 0$, the first derivative of `rescaledSoftplus τ` is strictly less than $1$. -/
theorem deriv_rescaledSoftplus_lt_one {τ : ℝ} (hτ : τ ≠ 0) (z : ℝ) :
    deriv (rescaledSoftplus τ) z < 1 := by
  rw [deriv_rescaledSoftplus hτ z, div_lt_one (by positivity)]; linarith

/-- For all $\tau, z \in \mathbb{R}$, `|deriv (rescaledSoftplus τ) z| ≤ 1`. -/
theorem abs_deriv_rescaledSoftplus_le_one (τ z : ℝ) : |deriv (rescaledSoftplus τ) z| ≤ 1 := by
  by_cases hτ : τ = 0
  · subst hτ
    rw [show rescaledSoftplus 0 = fun _ ↦ 0 from funext rescaledSoftplus_zero_scale, deriv_const]
    norm_num
  · rw [abs_of_pos (deriv_rescaledSoftplus_pos hτ z)]
    exact (deriv_rescaledSoftplus_lt_one hτ z).le

/-- `Real.rescaledSoftplus τ` is `1`-Lipschitz on `ℝ` for every $\tau \in \mathbb{R}$. -/
theorem lipschitzWith_rescaledSoftplus (τ : ℝ) : LipschitzWith 1 (rescaledSoftplus τ) := by
  refine lipschitzWith_of_nnNorm_deriv_le (differentiable_rescaledSoftplus τ) fun z ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs]
  exact abs_deriv_rescaledSoftplus_le_one τ z

/-- Pointwise $1$-Lipschitz inequality for `Real.rescaledSoftplus`. -/
theorem abs_rescaledSoftplus_sub_le (τ z₁ z₂ : ℝ) :
    |rescaledSoftplus τ z₁ - rescaledSoftplus τ z₂| ≤ |z₁ - z₂| := by
  simpa [Real.dist_eq] using (lipschitzWith_rescaledSoftplus τ).dist_le_mul z₁ z₂

/-- Strict monotonicity of `Real.rescaledSoftplus τ` for $\tau > 0$. -/
theorem strictMono_rescaledSoftplus {τ : ℝ} (hτ : 0 < τ) : StrictMono (rescaledSoftplus τ) :=
  fun _ _ hab ↦ mul_lt_mul_of_pos_left
    (Real.strictMono_softplus (mul_lt_mul_of_pos_left hab hτ)) (inv_pos.mpr hτ)

/-- Second derivative of `Real.rescaledSoftplus τ` for $\tau \ne 0$:
$\mathrm{sp}_\tau''(z) = \tau e^{\tau z} / (1 + e^{\tau z})^2$. -/
theorem hasDerivAt_deriv_rescaledSoftplus {τ : ℝ} (hτ : τ ≠ 0) (z : ℝ) :
    HasDerivAt (deriv (rescaledSoftplus τ))
      (τ * Real.exp (τ * z) / (1 + Real.exp (τ * z)) ^ 2) z := by
  have hfun : deriv (rescaledSoftplus τ) = fun y ↦ Real.exp (τ * y) / (1 + Real.exp (τ * y)) :=
    funext (deriv_rescaledSoftplus hτ)
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ ↦ τ * y) τ z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul τ
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (τ * y)) (τ * Real.exp (τ * z)) z := by
    simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (τ * z)).comp z h1
  have hq := hexp.div (hexp.const_add 1) (by positivity)
  convert hq using 1
  ring

/-- Closed form of the second derivative of `Real.rescaledSoftplus τ` for $\tau \ne 0$. -/
theorem deriv_deriv_rescaledSoftplus {τ : ℝ} (hτ : τ ≠ 0) (z : ℝ) :
    deriv (deriv (rescaledSoftplus τ)) z = τ * Real.exp (τ * z) / (1 + Real.exp (τ * z)) ^ 2 :=
  (hasDerivAt_deriv_rescaledSoftplus hτ z).deriv

/-- `Real.rescaledSoftplus τ` is $C^n$ smooth for every `n : WithTop ℕ∞` and
$\tau \in \mathbb{R}$. -/
theorem contDiff_rescaledSoftplus {n : WithTop ℕ∞} (τ : ℝ) :
    ContDiff ℝ n (rescaledSoftplus τ) := by
  have hfun : rescaledSoftplus τ = fun z ↦ τ⁻¹ * Real.log (1 + Real.exp (τ * z)) :=
    funext fun z ↦ by rw [rescaledSoftplus_def, Real.softplus_def]
  rw [hfun]
  refine contDiff_const.mul (ContDiff.log ?_ fun z ↦ by positivity)
  exact contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- Uniform second-derivative bound `|sp_τ''(z)| ≤ τ / 4` for $\tau > 0$. -/
theorem abs_deriv_deriv_rescaledSoftplus_le {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    |deriv (deriv (rescaledSoftplus τ)) z| ≤ τ / 4 := by
  rw [deriv_deriv_rescaledSoftplus hτ.ne' z, abs_of_pos (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
  nlinarith [sq_nonneg (1 - Real.exp (τ * z))]

/-- For $\tau > 0$, `deriv (rescaledSoftplus τ)` is $(\tau / 4)$-Lipschitz on `ℝ`. -/
theorem lipschitzWith_deriv_rescaledSoftplus {τ : ℝ} (hτ : 0 < τ) :
    LipschitzWith (Real.toNNReal (τ / 4)) (deriv (rescaledSoftplus τ)) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun z ↦ (hasDerivAt_deriv_rescaledSoftplus hτ.ne' z).differentiableAt) fun z ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs]
  exact abs_deriv_deriv_rescaledSoftplus_le hτ z

/-- Pointwise $(\tau / 4)$-Lipschitz bound for `deriv (rescaledSoftplus τ)`. -/
theorem abs_deriv_rescaledSoftplus_sub_le {τ : ℝ} (hτ : 0 < τ) (z₁ z₂ : ℝ) :
    |deriv (rescaledSoftplus τ) z₁ - deriv (rescaledSoftplus τ) z₂| ≤ (τ / 4) * |z₁ - z₂| := by
  have h := (lipschitzWith_deriv_rescaledSoftplus hτ).dist_le_mul z₁ z₂
  simpa only [Real.dist_eq, Real.coe_toNNReal _ (by positivity : 0 ≤ τ / 4)] using h

/-- Bound `|rescaledSoftplus τ z| ≤ R + log 2 / τ` whenever `|z| ≤ R` and $\tau > 0$. -/
theorem abs_rescaledSoftplus_le_of_abs_le {τ z R : ℝ} (hτ : 0 < τ) (hz : |z| ≤ R) :
    |rescaledSoftplus τ z| ≤ R + Real.log 2 / τ := by
  rw [abs_of_pos (rescaledSoftplus_pos hτ z)]
  have hrelu : Real.relu z ≤ R := by
    rw [Real.relu_def]; exact max_le ((abs_nonneg z).trans hz) ((le_abs_self z).trans hz)
  linarith [rescaledSoftplus_sub_relu_le hτ z]

/-- Bound `|rescaledSoftplus τ z| ≤ 2 + log 2 / τ` on $[-2, 2]$ for $\tau > 0$. -/
theorem abs_rescaledSoftplus_le_add_log_two_div {τ z : ℝ} (hτ : 0 < τ) (hz : |z| ≤ 2) :
    |rescaledSoftplus τ z| ≤ 2 + Real.log 2 / τ :=
  abs_rescaledSoftplus_le_of_abs_le hτ hz

/-- Bound `|rescaledSoftplus τ z| ≤ 2 + τ⁻¹` on $[-2, 2]$ for $\tau > 0$. -/
theorem abs_rescaledSoftplus_le_add_inv {τ z : ℝ} (hτ : 0 < τ) (hz : |z| ≤ 2) :
    |rescaledSoftplus τ z| ≤ 2 + τ⁻¹ := by
  have hlog : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hdiv : Real.log 2 / τ ≤ τ⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hτ.le) hlog.le
  linarith [abs_rescaledSoftplus_le_add_log_two_div hτ hz]

/-- Uniform bound `|rescaledSoftplus τ z| ≤ 3` on $[-2, 2]$ for $\tau \ge 1$. -/
theorem abs_rescaledSoftplus_le_three {τ z : ℝ} (hτ : 1 ≤ τ) (hz : |z| ≤ 2) :
    |rescaledSoftplus τ z| ≤ 3 := by
  have hτ0 : 0 < τ := by linarith
  linarith [abs_rescaledSoftplus_le_add_inv hτ0 hz, inv_le_one_of_one_le₀ hτ]

/-- Combined $W^{1,\infty}$ bound `|sp_τ(z)| + |sp_τ'(z)| ≤ 3 + τ⁻¹` on $[-2, 2]$ for $\tau > 0$. -/
theorem abs_rescaledSoftplus_add_deriv_le {τ z : ℝ} (hτ : 0 < τ) (hz : |z| ≤ 2) :
    |rescaledSoftplus τ z| + |deriv (rescaledSoftplus τ) z| ≤ 3 + τ⁻¹ := by
  linarith [abs_rescaledSoftplus_le_add_inv hτ hz, abs_deriv_rescaledSoftplus_le_one τ z]

end RescaledSoftplus

/-! ### 2. 1D Cosine ReLU Integral and $C^1$ Softplus Smoothing on $[-1, 1]$ -/

section CosineSoftplus

private lemma cos_eq_one_sub_sq_mul_integral_relu_of_mem_Icc_zero_one {ξ z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) :
    Real.cos (ξ * z) =
      1 - ξ ^ 2 * ∫ t in (0 : ℝ)..1,
        Real.cos (ξ * t) * (Real.relu (z - t) + Real.relu (-z - t)) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hint_eq :
      ∫ t in (0 : ℝ)..1, Real.cos (ξ * t) * (Real.relu (z - t) + Real.relu (-z - t)) =
        (∫ t in (0 : ℝ)..z, Real.cos (ξ * t) * (z - t)) + ∫ t in z..1, (0 : ℝ) := by
    have hcont : Continuous (fun t : ℝ ↦
        Real.cos (ξ * t) * (Real.relu (z - t) + Real.relu (-z - t))) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 z) (hcont.intervalIntegrable z 1)]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hz.1] at ht
      rw [Real.relu_of_nonneg (sub_nonneg.mpr ht.2),
        Real.relu_of_nonpos (by linarith [hz.1, ht.1]), add_zero]
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hz.2] at ht
      rw [Real.relu_of_nonpos (sub_nonpos.mpr ht.1),
        Real.relu_of_nonpos (by linarith [hz.1, ht.1]), add_zero, mul_zero]
  rw [hint_eq, intervalIntegral.integral_zero, add_zero]
  let F : ℝ → ℝ := fun t ↦ (z - t) * Real.sin (ξ * t) / ξ - Real.cos (ξ * t) / ξ ^ 2
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) z, HasDerivAt F (Real.cos (ξ * t) * (z - t)) t := fun t _ ↦ by
    have hm : HasDerivAt (fun s : ℝ ↦ ξ * s) ξ t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul ξ
    have h1 : HasDerivAt (fun s : ℝ ↦ z - s) (-1) t := (hasDerivAt_id' t).const_sub z
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (ξ * s)) (Real.cos (ξ * t) * ξ) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (ξ * t)).comp t hm
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.cos (ξ * s)) (-(Real.sin (ξ * t) * ξ)) t := by
      simpa only [Function.comp_def, neg_mul] using (Real.hasDerivAt_cos (ξ * t)).comp t hm
    have hderiv := ((h1.mul h2).div_const ξ).sub (h3.div_const (ξ ^ 2))
    convert hderiv using 1; field_simp [hξ]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun t ↦ Real.cos (ξ * t) * (z - t)).intervalIntegrable 0 z)]
  simp only [F, sub_self, zero_mul, zero_div, zero_sub, mul_zero, Real.sin_zero, Real.cos_zero]
  field_simp [hξ]; ring

/-- Exact 1D cosine ReLU integral representation on $[-1, 1]$: for every $\xi \in \mathbb{R}$
and $z \in [-1, 1]$,
$\cos(\xi z) = 1 - \xi^2 \int_0^1 \cos(\xi t)(\mathrm{ReLU}(z - t) +
\mathrm{ReLU}(-z - t))\,dt$. -/
theorem cos_eq_one_sub_sq_mul_integral_relu (ξ : ℝ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Real.cos (ξ * z) =
      1 - ξ ^ 2 * ∫ t in (0 : ℝ)..1,
        Real.cos (ξ * t) * (Real.relu (z - t) + Real.relu (-z - t)) := by
  rcases le_total 0 z with hz0 | hz0
  · exact cos_eq_one_sub_sq_mul_integral_relu_of_mem_Icc_zero_one ⟨hz0, hz.2⟩
  · have h := cos_eq_one_sub_sq_mul_integral_relu_of_mem_Icc_zero_one (ξ := ξ)
      ⟨neg_nonneg.mpr hz0, by linarith [hz.1]⟩
    rw [mul_neg, Real.cos_neg] at h
    rw [h]
    congr 2
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [neg_neg, add_comm]

/-- Smooth Softplus approximation to $z \mapsto \cos(\xi z)$ on $[-1, 1]$ obtained by replacing
`Real.relu` with `Real.rescaledSoftplus τ` in the cosine integral representation. -/
def cosSoftplusApprox (ξ τ z : ℝ) : ℝ :=
  1 - ξ ^ 2 * ∫ t in (0 : ℝ)..1,
    Real.cos (ξ * t) * (rescaledSoftplus τ (z - t) + rescaledSoftplus τ (-z - t))

/-- Definitional expansion of `Real.cosSoftplusApprox`. -/
theorem cosSoftplusApprox_def (ξ τ z : ℝ) :
    cosSoftplusApprox ξ τ z =
      1 - ξ ^ 2 * ∫ t in (0 : ℝ)..1,
        Real.cos (ξ * t) * (rescaledSoftplus τ (z - t) + rescaledSoftplus τ (-z - t)) := rfl

@[simp, grind =] theorem cosSoftplusApprox_neg (ξ τ z : ℝ) :
    cosSoftplusApprox ξ τ (-z) = cosSoftplusApprox ξ τ z := by
  simp only [cosSoftplusApprox_def, neg_neg]
  congr 2
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Uniform $C^0$ error of `cosSoftplusApprox` on $[-1, 1]$:
$|\mathrm{cosSoftplusApprox}\,\xi\,\tau\,z - \cos(\xi z)| \le 2\xi^2 (\ln 2 / \tau)$. -/
theorem abs_cosSoftplusApprox_sub_cos_le (ξ : ℝ) {τ z : ℝ} (hτ : 0 < τ)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    |cosSoftplusApprox ξ τ z - Real.cos (ξ * z)| ≤ 2 * ξ ^ 2 * (Real.log 2 / τ) := by
  rw [cosSoftplusApprox_def, cos_eq_one_sub_sq_mul_integral_relu ξ hz]
  have hf1 : IntervalIntegrable (fun t ↦
      Real.cos (ξ * t) * (rescaledSoftplus τ (z - t) + rescaledSoftplus τ (-z - t)))
      volume 0 1 := by
    have hcont : Continuous (fun t ↦
        Real.cos (ξ * t) * (rescaledSoftplus τ (z - t) + rescaledSoftplus τ (-z - t))) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (((continuous_rescaledSoftplus τ).comp (continuous_const.sub continuous_id)).add
          ((continuous_rescaledSoftplus τ).comp (continuous_const.sub continuous_id)))
    exact hcont.intervalIntegrable 0 1
  have hf2 : IntervalIntegrable (fun t ↦
      Real.cos (ξ * t) * (Real.relu (z - t) + Real.relu (-z - t))) volume 0 1 :=
    (by fun_prop : Continuous fun t ↦
      Real.cos (ξ * t) * (Real.relu (z - t) + Real.relu (-z - t))).intervalIntegrable 0 1
  have hsub :
      (1 - ξ ^ 2 * ∫ t in (0 : ℝ)..1,
          Real.cos (ξ * t) * (rescaledSoftplus τ (z - t) + rescaledSoftplus τ (-z - t))) -
        (1 - ξ ^ 2 * ∫ t in (0 : ℝ)..1,
          Real.cos (ξ * t) * (Real.relu (z - t) + Real.relu (-z - t))) =
      -(ξ ^ 2 * ∫ t in (0 : ℝ)..1,
        Real.cos (ξ * t) *
          ((rescaledSoftplus τ (z - t) - Real.relu (z - t)) +
            (rescaledSoftplus τ (-z - t) - Real.relu (-z - t)))) := by
    have halg : ∀ a b c : ℝ, (1 - a * b) - (1 - a * c) = -(a * (b - c)) := fun _ _ _ ↦ by ring
    rw [halg, ← intervalIntegral.integral_sub hf1 hf2]
    congr 2
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hsub, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ξ)]
  have hbd :
      |∫ t in (0 : ℝ)..1,
        Real.cos (ξ * t) *
          ((rescaledSoftplus τ (z - t) - Real.relu (z - t)) +
            (rescaledSoftplus τ (-z - t) - Real.relu (-z - t)))| ≤ 2 * (Real.log 2 / τ) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 2 * (Real.log 2 / τ)) fun t _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |Real.cos (ξ * t)| *
              |(rescaledSoftplus τ (z - t) - Real.relu (z - t)) +
                (rescaledSoftplus τ (-z - t) - Real.relu (-z - t))|
            ≤ 1 * (|rescaledSoftplus τ (z - t) - Real.relu (z - t)| +
                |rescaledSoftplus τ (-z - t) - Real.relu (-z - t)|) :=
              mul_le_mul (Real.abs_cos_le_one _) (abs_add_le _ _) (abs_nonneg _) zero_le_one
          _ ≤ 1 * (Real.log 2 / τ + Real.log 2 / τ) := by
              gcongr
              · exact abs_rescaledSoftplus_sub_relu_le hτ (z - t)
              · exact abs_rescaledSoftplus_sub_relu_le hτ (-z - t)
          _ = 2 * (Real.log 2 / τ) := by ring
    simpa [Real.norm_eq_abs] using hnorm
  calc ξ ^ 2 * |_| ≤ ξ ^ 2 * (2 * (Real.log 2 / τ)) := mul_le_mul_of_nonneg_left hbd (sq_nonneg ξ)
    _ = 2 * ξ ^ 2 * (Real.log 2 / τ) := by ring

/-- Exact derivative of `cosSoftplusApprox ξ τ` via differentiation under the integral sign. -/
theorem hasDerivAt_cosSoftplusApprox (ξ τ z : ℝ) :
    HasDerivAt (cosSoftplusApprox ξ τ)
      (-ξ ^ 2 * ∫ t in (0 : ℝ)..1,
        Real.cos (ξ * t) *
          (deriv (rescaledSoftplus τ) (z - t) - deriv (rescaledSoftplus τ) (-z - t))) z := by
  let F : ℝ → ℝ → ℝ := fun y t ↦
    Real.cos (ξ * t) * (rescaledSoftplus τ (y - t) + rescaledSoftplus τ (-y - t))
  let F' : ℝ → ℝ → ℝ := fun y t ↦
    Real.cos (ξ * t) * (deriv (rescaledSoftplus τ) (y - t) - deriv (rescaledSoftplus τ) (-y - t))
  have hderiv_pt : ∀ y t, HasDerivAt (fun s ↦ F s t) (F' y t) y := fun y t ↦ by
    have h1 : HasDerivAt (fun s ↦ rescaledSoftplus τ (s - t))
        (deriv (rescaledSoftplus τ) (y - t)) y := by
      have ha := (differentiable_rescaledSoftplus τ (y - t)).hasDerivAt.comp y
        ((hasDerivAt_id' y).sub_const t)
      have hf : (fun s ↦ rescaledSoftplus τ (s - t)) = (rescaledSoftplus τ ∘ fun x ↦ x - t) := rfl
      rw [hf]
      simpa only [mul_one] using ha
    have h2 : HasDerivAt (fun s ↦ rescaledSoftplus τ (-s - t))
        (-deriv (rescaledSoftplus τ) (-y - t)) y := by
      have hb := (differentiable_rescaledSoftplus τ (-y - t)).hasDerivAt.comp y
        ((hasDerivAt_neg y).sub_const t)
      have hf : (fun s ↦ rescaledSoftplus τ (-s - t)) =
          (rescaledSoftplus τ ∘ fun x ↦ -x - t) := rfl
      rw [hf]
      simpa only [mul_neg_one] using hb
    have hsum := (h1.add h2).const_mul (Real.cos (ξ * t))
    simpa only [F, F', Pi.add_apply, sub_eq_add_neg] using hsum
  have hF_cont : ∀ y, Continuous (F y) := fun y ↦
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (((continuous_rescaledSoftplus τ).comp (continuous_const.sub continuous_id)).add
        ((continuous_rescaledSoftplus τ).comp (continuous_const.sub continuous_id)))
  have hF'_cont : Continuous (F' z) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (((continuous_deriv_rescaledSoftplus τ).comp (continuous_const.sub continuous_id)).sub
        ((continuous_deriv_rescaledSoftplus τ).comp (continuous_const.sub continuous_id)))
  have hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ y ∈ Metric.ball z 1, ‖F' y t‖ ≤ (2 : ℝ) :=
    Filter.Eventually.of_forall fun t _ y _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc |Real.cos (ξ * t)| *
            |deriv (rescaledSoftplus τ) (y - t) - deriv (rescaledSoftplus τ) (-y - t)|
          ≤ 1 * (|deriv (rescaledSoftplus τ) (y - t)| + |deriv (rescaledSoftplus τ) (-y - t)|) :=
            mul_le_mul (Real.abs_cos_le_one _) (abs_sub _ _) (abs_nonneg _) zero_le_one
        _ ≤ 1 * (1 + 1) := by
            gcongr
            · exact abs_deriv_rescaledSoftplus_le_one τ (y - t)
            · exact abs_deriv_rescaledSoftplus_le_one τ (-y - t)
        _ = 2 := by norm_num
  have hint_deriv :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z zero_lt_one)
      (Filter.Eventually.of_forall fun y ↦ (hF_cont y).aestronglyMeasurable)
      ((hF_cont z).intervalIntegrable 0 1) hF'_cont.aestronglyMeasurable hbound
      (intervalIntegrable_const (c := (2 : ℝ)))
      (Filter.Eventually.of_forall fun t _ y _ ↦ hderiv_pt y t)).2
  have hfun : cosSoftplusApprox ξ τ = fun y ↦ 1 - ξ ^ 2 * ∫ t in (0 : ℝ)..1, F y t :=
    funext fun y ↦ cosSoftplusApprox_def ξ τ y
  rw [hfun]
  have hfinal := (hint_deriv.const_mul (ξ ^ 2)).const_sub 1
  convert hfinal using 1; ring

/-- Derivative formula for `Real.cosSoftplusApprox`. -/
theorem deriv_cosSoftplusApprox (ξ τ z : ℝ) :
    deriv (cosSoftplusApprox ξ τ) z =
      -ξ ^ 2 * ∫ t in (0 : ℝ)..1,
        Real.cos (ξ * t) *
          (deriv (rescaledSoftplus τ) (z - t) - deriv (rescaledSoftplus τ) (-z - t)) :=
  (hasDerivAt_cosSoftplusApprox ξ τ z).deriv

private lemma abs_integral_cos_mul_deriv_rescaledSoftplus_le {ξ τ c a b : ℝ}
    (hτ : 0 < τ) (hab : a ≤ b) (hca : c - a ≤ 0) :
    |∫ t in a..b, Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (c - t)| ≤ Real.log 2 / τ := by
  have hdom : IntervalIntegrable (fun t ↦ deriv (rescaledSoftplus τ) (c - t)) volume a b :=
    ((continuous_deriv_rescaledSoftplus τ).comp
      (continuous_const.sub continuous_id)).intervalIntegrable a b
  have hle := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t ↦ Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (c - t)) hab
    (Filter.Eventually.of_forall fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (deriv_rescaledSoftplus_pos hτ.ne' (c - t))]
      exact mul_le_of_le_one_left (deriv_rescaledSoftplus_pos hτ.ne' _).le (Real.abs_cos_le_one _))
    hdom
  have hftc : ∫ t in a..b, deriv (rescaledSoftplus τ) (c - t) =
      rescaledSoftplus τ (c - a) - rescaledSoftplus τ (c - b) := by
    have hd : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s ↦ -rescaledSoftplus τ (c - s))
          (deriv (rescaledSoftplus τ) (c - t)) t := fun t _ ↦ by
      have h1 := ((hasDerivAt_rescaledSoftplus hτ.ne' (c - t)).comp t
        ((hasDerivAt_id' t).const_sub c)).neg
      have hf : (fun s ↦ -rescaledSoftplus τ (c - s)) = (-rescaledSoftplus τ ∘ HSub.hSub c) := rfl
      rw [hf]
      convert h1 using 1
      rw [deriv_rescaledSoftplus hτ.ne' (c - t)]; ring
    simpa only [neg_sub_neg] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hdom
  have hmono : rescaledSoftplus τ (c - a) ≤ rescaledSoftplus τ 0 :=
    (strictMono_rescaledSoftplus hτ).monotone hca
  rw [Real.norm_eq_abs, hftc] at hle
  linarith [rescaledSoftplus_pos hτ (c - b), rescaledSoftplus_zero τ]

private lemma abs_deriv_cosSoftplusApprox_sub_le_of_mem_Icc_zero_one (ξ : ℝ) {τ z : ℝ}
    (hτ : 0 < τ) (hz : z ∈ Icc (0 : ℝ) 1) :
    |deriv (cosSoftplusApprox ξ τ) z - (-ξ * Real.sin (ξ * z))| ≤
      3 * ξ ^ 2 * (Real.log 2 / τ) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [deriv_cosSoftplusApprox]
  have hcd := continuous_deriv_rescaledSoftplus τ
  have hcos : Continuous (fun t : ℝ ↦ Real.cos (ξ * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin : -ξ * Real.sin (ξ * z) = -ξ ^ 2 * ∫ t in (0 : ℝ)..z, Real.cos (ξ * t) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) z,
        HasDerivAt (fun s ↦ Real.sin (ξ * s) / ξ) (Real.cos (ξ * t)) t := fun t _ ↦ by
      have hm : HasDerivAt (fun s : ℝ ↦ ξ * s) ξ t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul ξ
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (ξ * s) / ξ) (Real.cos (ξ * t) * ξ / ξ) t := by
        simpa only [Function.comp_def] using ((Real.hasDerivAt_sin (ξ * t)).comp t hm).div_const ξ
      convert h1 using 1; field_simp [hξ]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcos.intervalIntegrable 0 z)]
    simp; field_simp [hξ]
  rw [deriv_cosSoftplusApprox, hsin]
  have hcont_pos : Continuous (fun t ↦ Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (z - t)) :=
    hcos.mul (hcd.comp (continuous_const.sub continuous_id))
  have hcont_neg : Continuous (fun t ↦ Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (-z - t)) :=
    hcos.mul (hcd.comp (continuous_const.sub continuous_id))
  have hsplit :
      (∫ t in (0 : ℝ)..1,
        Real.cos (ξ * t) *
          (deriv (rescaledSoftplus τ) (z - t) - deriv (rescaledSoftplus τ) (-z - t))) =
      (∫ t in (0 : ℝ)..z, Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (z - t)) +
        (∫ t in z..1, Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (z - t)) -
        (∫ t in (0 : ℝ)..1, Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (-z - t)) := by
    have hcongr :
        (∫ t in (0 : ℝ)..1,
          Real.cos (ξ * t) *
            (deriv (rescaledSoftplus τ) (z - t) - deriv (rescaledSoftplus τ) (-z - t))) =
        (∫ t in (0 : ℝ)..1, Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (z - t)) -
          ∫ t in (0 : ℝ)..1, Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (-z - t) := by
      rw [← intervalIntegral.integral_sub (hcont_pos.intervalIntegrable 0 1)
        (hcont_neg.intervalIntegrable 0 1)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_pos.intervalIntegrable 0 z) (hcont_pos.intervalIntegrable z 1)]
  have hI1 :
      |(∫ t in (0 : ℝ)..z, Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (z - t)) -
        ∫ t in (0 : ℝ)..z, Real.cos (ξ * t)| ≤ Real.log 2 / τ := by
    rw [← intervalIntegral.integral_sub (hcont_pos.intervalIntegrable 0 z)
      (hcos.intervalIntegrable 0 z)]
    have hdom : IntervalIntegrable (fun t ↦ 1 - deriv (rescaledSoftplus τ) (z - t)) volume 0 z :=
      (continuous_const.sub (hcd.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 z
    have hle := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t ↦ Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (z - t) - Real.cos (ξ * t))
      hz.1 (Filter.Eventually.of_forall fun t _ ↦ by
        rw [Real.norm_eq_abs, show Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (z - t) -
          Real.cos (ξ * t) = -(Real.cos (ξ * t) * (1 - deriv (rescaledSoftplus τ) (z - t))) by ring,
          abs_neg, abs_mul,
          abs_of_pos (sub_pos.mpr (deriv_rescaledSoftplus_lt_one hτ.ne' (z - t)))]
        exact mul_le_of_le_one_left (sub_nonneg.mpr (deriv_rescaledSoftplus_lt_one hτ.ne' _).le)
          (Real.abs_cos_le_one _)) hdom
    have hftc : ∫ t in (0 : ℝ)..z, (1 - deriv (rescaledSoftplus τ) (z - t)) =
        rescaledSoftplus τ 0 - rescaledSoftplus τ (-z) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) z,
          HasDerivAt (fun s ↦ rescaledSoftplus τ (s - z))
            (1 - deriv (rescaledSoftplus τ) (z - t)) t := fun t _ ↦ by
        have h1 := (hasDerivAt_rescaledSoftplus hτ.ne' (t - z)).comp t
          ((hasDerivAt_id' t).sub_const z)
        have hf : (fun s ↦ rescaledSoftplus τ (s - z)) =
            (rescaledSoftplus τ ∘ fun x ↦ x - z) := rfl
        rw [hf]
        convert h1 using 1
        rw [mul_one, deriv_rescaledSoftplus hτ.ne' (z - t)]
        have hne : Real.exp (τ * (z - t)) ≠ 0 := (Real.exp_pos _).ne'
        have hexp : Real.exp (τ * (t - z)) = (Real.exp (τ * (z - t)))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hexp]; field_simp [hne]; linarith
      simpa only [sub_self, zero_sub] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hdom
    rw [Real.norm_eq_abs, hftc, rescaledSoftplus_zero] at hle
    linarith [rescaledSoftplus_pos hτ (-z)]
  have hI2 := abs_integral_cos_mul_deriv_rescaledSoftplus_le (ξ := ξ) (c := z) hτ hz.2 (by linarith)
  have hI3 := abs_integral_cos_mul_deriv_rescaledSoftplus_le (ξ := ξ) (c := -z) hτ zero_le_one
    (by linarith [hz.1])
  rw [hsplit]
  set A := ∫ t in (0 : ℝ)..z, Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (z - t)
  set B := ∫ t in (0 : ℝ)..z, Real.cos (ξ * t)
  set C := ∫ t in z..1, Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (z - t)
  set D := ∫ t in (0 : ℝ)..1, Real.cos (ξ * t) * deriv (rescaledSoftplus τ) (-z - t)
  have hrw : -ξ ^ 2 * (A + C - D) - -ξ ^ 2 * B = -(ξ ^ 2 * ((A - B) + C - D)) := by ring
  rw [hrw, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ξ)]
  have hsum : |(A - B) + C - D| ≤ 3 * (Real.log 2 / τ) := by
    linarith [abs_sub ((A - B) + C) D, abs_add_le (A - B) C]
  calc ξ ^ 2 * |(A - B) + C - D| ≤ ξ ^ 2 * (3 * (Real.log 2 / τ)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg ξ)
    _ = 3 * ξ ^ 2 * (Real.log 2 / τ) := by ring

/-- Uniform $C^1$ derivative approximation error of `cosSoftplusApprox` on $[-1, 1]$:
$|\mathrm{cosSoftplusApprox}'(\xi, \tau, z) - (-\xi\sin(\xi z))| \le
3\xi^2 (\ln 2 / \tau)$. -/
theorem abs_deriv_cosSoftplusApprox_sub_le (ξ : ℝ) {τ z : ℝ} (hτ : 0 < τ)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    |deriv (cosSoftplusApprox ξ τ) z - (-ξ * Real.sin (ξ * z))| ≤
      3 * ξ ^ 2 * (Real.log 2 / τ) := by
  rcases le_total 0 z with hz0 | hz0
  · exact abs_deriv_cosSoftplusApprox_sub_le_of_mem_Icc_zero_one ξ hτ ⟨hz0, hz.2⟩
  · have hodd : deriv (cosSoftplusApprox ξ τ) (-z) = -deriv (cosSoftplusApprox ξ τ) z := by
      have h1 := (hasDerivAt_cosSoftplusApprox ξ τ (-z)).comp z (hasDerivAt_neg z)
      have h2 : cosSoftplusApprox ξ τ ∘ Neg.neg = cosSoftplusApprox ξ τ :=
        funext (cosSoftplusApprox_neg ξ τ)
      rw [h2] at h1
      have heq := h1.unique (hasDerivAt_cosSoftplusApprox ξ τ z)
      rw [deriv_cosSoftplusApprox, deriv_cosSoftplusApprox]; linarith
    have h := abs_deriv_cosSoftplusApprox_sub_le_of_mem_Icc_zero_one ξ hτ
      ⟨neg_nonneg.mpr hz0, by linarith [hz.1]⟩
    rw [hodd, mul_neg, Real.sin_neg] at h
    convert h using 1
    rw [show -deriv (cosSoftplusApprox ξ τ) z - -ξ * -Real.sin (ξ * z) =
      -(deriv (cosSoftplusApprox ξ τ) z - -ξ * Real.sin (ξ * z)) by ring, abs_neg]

end CosineSoftplus

end Real
