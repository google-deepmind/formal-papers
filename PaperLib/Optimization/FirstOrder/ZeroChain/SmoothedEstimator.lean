/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ZeroChain.ChainFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Integrated-Bump Cutoff, Smooth Tail Gates, and Mean-Squared Smooth Estimator

Smooth transition cutoffs (`IsSmoothCutoff`) on $[1/4, 1/2]$, the explicit $C^\infty$
integrated-bump cutoff `zeroChainGammaBump` built from `zeroChainBumpKernel` with sharp derivative
bounds $0 \le \Gamma_{\mathrm{bump}}' \le 6$ and $|\Gamma_{\mathrm{bump}}''| \le 128$, smooth
Euclidean tail gates `zeroChainTheta` interpolating between $\mathrm{prog}_{1/4}$ and
$\mathrm{prog}_{1/2}$ with global $C^1$ regularity and gradient norm bound $K_\Gamma^2$, and the
Bernoulli-$p$ mean-squared smooth gradient estimator `zeroChainSmoothedGrad` for `zeroChainFn`.

## Main declarations

* `Optimization.IsSmoothCutoff`, `Optimization.isSmoothCutoff_def`,
  `Optimization.isSmoothCutoff_iff`: $K_\Gamma$-Lipschitz $C^1$ cutoffs on $[1/4, 1/2]$ and their
  even compositions `t ↦ Γ |t|`.
* `Optimization.zeroChainBumpKernel`, `Optimization.zeroChainBumpKernelDeriv`,
  `Optimization.zeroChainBumpMass`, `Optimization.zeroChainGammaBump`,
  `Optimization.zeroChainGammaBumpDeriv`, `Optimization.zeroChainGammaBumpDeriv2`: $C^\infty$
  integrated-bump cutoff $\Gamma_{\mathrm{bump}}$ with `isSmoothCutoff_zeroChainGammaBump`
  ($K_\Gamma = 6$) and `abs_zeroChainGammaBumpDeriv2_le` ($|\Gamma_{\mathrm{bump}}''| \le 128$).
* `Optimization.zeroChainTailNorm`, `Optimization.zeroChainTheta`,
  `Optimization.zeroChainThetaBump`, `Optimization.zeroChainThetaGrad`: smooth tail gates
  $\Theta_{\Gamma, i}$ with threshold sandwich bounds, global Fréchet differentiability
  (`hasFDerivAt_zeroChainTheta`), local constancy, and `norm_zeroChainThetaGrad_le`.
* `Optimization.zeroChainVarsigma`, `Optimization.zeroChainEll1Bar`,
  `Optimization.zeroChainBernoulliMeasure`, `Optimization.zeroChainGatePerturb`,
  `Optimization.zeroChainSmoothedGrad`: Bernoulli-$p$ mean-squared smooth estimator $\bar g_T$
  with single-coordinate localization, global $170$-Lipschitzness of $h_T$, unbiasedness,
  probability-$p$ zero-chain property (`isFirstOrderProbZeroChain_zeroChainSmoothedGrad`), bounded
  variance $\varsigma^2 (1 - p) / p$ ($\varsigma = 23$), mean-squared smoothness $\bar\ell_1^2 / p$
  ($\bar\ell_1 = 328$), and $L^2$ integrability (`memLp_two_zeroChainSmoothedGrad`).

## References

* Zhirayr Tovmasyan, Artavazd Maranjyan, Peter Richtárik, *Rennala MVR: Improved Time Complexity
  for Parallel Stochastic Optimization via Momentum-Based Variance Reduction*, arXiv:2605.08871
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Optimization

/-! ### Smooth cutoffs on `[1 / 4, 1 / 2]` -/

section SmoothCutoff

/-- A function `Γ : ℝ → ℝ` is a `KΓ`-Lipschitz smooth cutoff on `[1 / 4, 1 / 2]` if `0 ≤ KΓ`,
`Γ ∈ C¹(ℝ)`, `Γ t = 0` for `t ≤ 1 / 4`, `Γ t = 1` for `t ≥ 1 / 2`, and `0 ≤ deriv Γ t ≤ KΓ`
everywhere. -/
def IsSmoothCutoff (KΓ : ℝ) (Γ : ℝ → ℝ) : Prop :=
  0 ≤ KΓ ∧ ContDiff ℝ 1 Γ ∧ (∀ t ≤ (1 / 4 : ℝ), Γ t = 0) ∧
    (∀ t : ℝ, 1 / 2 ≤ t → Γ t = 1) ∧ ∀ t : ℝ, 0 ≤ deriv Γ t ∧ deriv Γ t ≤ KΓ

theorem isSmoothCutoff_def (KΓ : ℝ) (Γ : ℝ → ℝ) :
    IsSmoothCutoff KΓ Γ = (0 ≤ KΓ ∧ ContDiff ℝ 1 Γ ∧ (∀ t ≤ (1 / 4 : ℝ), Γ t = 0) ∧
      (∀ t : ℝ, 1 / 2 ≤ t → Γ t = 1) ∧ ∀ t : ℝ, 0 ≤ deriv Γ t ∧ deriv Γ t ≤ KΓ) := rfl

@[simp, grind =]
theorem isSmoothCutoff_iff {KΓ : ℝ} {Γ : ℝ → ℝ} :
    IsSmoothCutoff KΓ Γ ↔ 0 ≤ KΓ ∧ ContDiff ℝ 1 Γ ∧ (∀ t ≤ (1 / 4 : ℝ), Γ t = 0) ∧
      (∀ t : ℝ, 1 / 2 ≤ t → Γ t = 1) ∧ ∀ t : ℝ, 0 ≤ deriv Γ t ∧ deriv Γ t ≤ KΓ := Iff.rfl

/-- Constructor for `IsSmoothCutoff` from an explicit continuous derivative `Γ'`. -/
theorem isSmoothCutoff_of_hasDerivAt {KΓ : ℝ} {Γ Γ' : ℝ → ℝ} (hK : 0 ≤ KΓ)
    (hd : ∀ t, HasDerivAt Γ (Γ' t) t) (hcont : Continuous Γ')
    (h0 : ∀ t ≤ (1 / 4 : ℝ), Γ t = 0) (h1 : ∀ t : ℝ, 1 / 2 ≤ t → Γ t = 1)
    (hb : ∀ t, 0 ≤ Γ' t ∧ Γ' t ≤ KΓ) : IsSmoothCutoff KΓ Γ := by
  have hdeq : deriv Γ = Γ' := funext fun t ↦ (hd t).deriv
  refine ⟨hK, contDiff_one_iff_deriv.2 ⟨fun t ↦ (hd t).differentiableAt, hdeq ▸ hcont⟩, h0, h1,
    fun t ↦ hdeq ▸ hb t⟩

namespace IsSmoothCutoff

variable {KΓ : ℝ} {Γ : ℝ → ℝ}

theorem nonneg (h : IsSmoothCutoff KΓ Γ) : 0 ≤ KΓ := h.1

theorem contDiff (h : IsSmoothCutoff KΓ Γ) : ContDiff ℝ 1 Γ := h.2.1

theorem differentiable (h : IsSmoothCutoff KΓ Γ) : Differentiable ℝ Γ :=
  h.contDiff.differentiable one_ne_zero

theorem continuous (h : IsSmoothCutoff KΓ Γ) : Continuous Γ := h.contDiff.continuous

theorem continuous_deriv (h : IsSmoothCutoff KΓ Γ) : Continuous (deriv Γ) :=
  (contDiff_one_iff_deriv.1 h.contDiff).2

theorem hasDerivAt (h : IsSmoothCutoff KΓ Γ) (t : ℝ) : HasDerivAt Γ (deriv Γ t) t :=
  (h.differentiable t).hasDerivAt

theorem eq_zero_of_le (h : IsSmoothCutoff KΓ Γ) {t : ℝ} (ht : t ≤ 1 / 4) : Γ t = 0 := h.2.2.1 t ht

theorem eq_one_of_ge (h : IsSmoothCutoff KΓ Γ) {t : ℝ} (ht : 1 / 2 ≤ t) : Γ t = 1 := h.2.2.2.1 t ht

theorem deriv_nonneg (h : IsSmoothCutoff KΓ Γ) (t : ℝ) : 0 ≤ deriv Γ t := (h.2.2.2.2 t).1

theorem deriv_le (h : IsSmoothCutoff KΓ Γ) (t : ℝ) : deriv Γ t ≤ KΓ := (h.2.2.2.2 t).2

theorem abs_deriv_le (h : IsSmoothCutoff KΓ Γ) (t : ℝ) : |deriv Γ t| ≤ KΓ := by
  rw [abs_of_nonneg (h.deriv_nonneg t)]; exact h.deriv_le t

theorem monotone (h : IsSmoothCutoff KΓ Γ) : Monotone Γ :=
  monotone_of_deriv_nonneg h.differentiable h.deriv_nonneg

theorem nonneg_apply (h : IsSmoothCutoff KΓ Γ) (t : ℝ) : 0 ≤ Γ t := by
  rcases le_total t (1 / 4) with ht | ht
  · rw [h.eq_zero_of_le ht]
  · rw [← h.eq_zero_of_le (le_refl (1 / 4 : ℝ))]; exact h.monotone ht

theorem le_one (h : IsSmoothCutoff KΓ Γ) (t : ℝ) : Γ t ≤ 1 := by
  rcases le_total t (1 / 2) with ht | ht
  · rw [← h.eq_one_of_ge (le_refl (1 / 2 : ℝ))]; exact h.monotone ht
  · rw [h.eq_one_of_ge ht]

theorem mem_Icc (h : IsSmoothCutoff KΓ Γ) (t : ℝ) : Γ t ∈ Icc (0 : ℝ) 1 :=
  ⟨h.nonneg_apply t, h.le_one t⟩

theorem deriv_eq_zero_of_lt (h : IsSmoothCutoff KΓ Γ) {t : ℝ} (ht : t < 1 / 4) : deriv Γ t = 0 := by
  have hev : Γ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ h.eq_zero_of_le hs.le
  rw [hev.deriv_eq, deriv_const]

theorem deriv_eq_zero_of_le (h : IsSmoothCutoff KΓ Γ) {t : ℝ} (ht : t ≤ 1 / 4) : deriv Γ t = 0 := by
  rcases ht.lt_or_eq with hlt | rfl
  · exact h.deriv_eq_zero_of_lt hlt
  · exact tendsto_nhds_unique (l := 𝓝[<] (1 / 4 : ℝ))
      (h.continuous_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hs ↦
        (h.deriv_eq_zero_of_lt hs).symm))

theorem deriv_eq_zero_of_gt (h : IsSmoothCutoff KΓ Γ) {t : ℝ} (ht : 1 / 2 < t) : deriv Γ t = 0 := by
  have hev : Γ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ h.eq_one_of_ge hs.le
  rw [hev.deriv_eq, deriv_const]

theorem deriv_eq_zero_of_ge (h : IsSmoothCutoff KΓ Γ) {t : ℝ} (ht : 1 / 2 ≤ t) : deriv Γ t = 0 := by
  rcases ht.lt_or_eq with hlt | rfl
  · exact h.deriv_eq_zero_of_gt hlt
  · exact tendsto_nhds_unique (l := 𝓝[>] (1 / 2 : ℝ))
      (h.continuous_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hs ↦
        (h.deriv_eq_zero_of_gt hs).symm))

theorem lipschitz (h : IsSmoothCutoff KΓ Γ) (s t : ℝ) : |Γ s - Γ t| ≤ KΓ * |s - t| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ h.differentiable u)
    (fun u _ ↦ by simpa [Real.norm_eq_abs] using h.abs_deriv_le u) convex_univ (mem_univ t)
    (mem_univ s)
  simpa [Real.norm_eq_abs] using hmvt

/-- For any `KΓ`-Lipschitz smooth cutoff `Γ`, the even composition `s ↦ Γ |s|` is differentiable
everywhere with derivative `Real.sign t * deriv Γ |t|`. -/
theorem hasDerivAt_comp_abs (h : IsSmoothCutoff KΓ Γ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Γ |s|) (Real.sign t * deriv Γ |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, abs_of_neg ht]
    refine (((h.hasDerivAt (-t)).comp t (hasDerivAt_neg t)).congr_deriv
      (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs using by simp [abs_of_neg hs]
  · rw [Real.sign_zero, zero_mul]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 4)]
      with s hs
    exact h.eq_zero_of_le (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  · rw [Real.sign_of_pos ht, abs_of_pos ht, one_mul]
    refine (h.hasDerivAt t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using by rw [abs_of_pos hs]

theorem deriv_comp_abs (h : IsSmoothCutoff KΓ Γ) (t : ℝ) :
    deriv (fun s : ℝ ↦ Γ |s|) t = Real.sign t * deriv Γ |t| :=
  (h.hasDerivAt_comp_abs t).deriv

theorem deriv_comp_abs_eq_zero_of_abs_le (h : IsSmoothCutoff KΓ Γ) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    Real.sign t * deriv Γ |t| = 0 := by rw [h.deriv_eq_zero_of_le ht, mul_zero]

theorem abs_deriv_comp_abs_le (h : IsSmoothCutoff KΓ Γ) (t : ℝ) :
    |Real.sign t * deriv Γ (|t|)| ≤ KΓ := by
  rw [abs_mul]
  have hs : |Real.sign t| ≤ 1 := by
    rcases Real.sign_apply_eq t with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  exact (mul_le_mul hs (h.abs_deriv_le |t|) (abs_nonneg _) zero_le_one).trans_eq (one_mul KΓ)

/-- The even composition `s ↦ Γ |s|` belongs to `C¹(ℝ)`. -/
theorem contDiff_comp_abs (h : IsSmoothCutoff KΓ Γ) : ContDiff ℝ 1 (fun s : ℝ ↦ Γ |s|) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (h.hasDerivAt_comp_abs t).differentiableAt,
    continuous_iff_continuousAt.2 fun t ↦ ?_⟩
  rw [funext h.deriv_comp_abs]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine ((h.continuous_deriv.comp continuous_neg).neg.continuousAt (x := t)).congr ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp [Real.sign_of_neg hs, abs_of_neg hs]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 4)]
      with s hs
    exact (h.deriv_comp_abs_eq_zero_of_abs_le
      (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)).symm
  · refine (h.continuous_deriv.continuousAt (x := t)).congr ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [Real.sign_of_pos hs, abs_of_pos hs, one_mul]

end IsSmoothCutoff

end SmoothCutoff

/-! ### Integrated-bump cutoff `Γ_bump` and sharp derivative bounds -/

section IntegratedBump

/-- Smooth bump kernel `Λ(t) = exp (-1 / (100 * (t - 1 / 4) * (1 / 2 - t)))` on `(1 / 4, 1 / 2)`
and `0` outside, expressed globally via `expNegInvGlue`. -/
def zeroChainBumpKernel (t : ℝ) : ℝ := expNegInvGlue (100 * (t - 1 / 4) * (1 / 2 - t))

/-- Pointwise first derivative `Λ'(t)` of `Optimization.zeroChainBumpKernel`. -/
def zeroChainBumpKernelDeriv (t : ℝ) : ℝ :=
  (75 - 200 * t) / (100 * (t - 1 / 4) * (1 / 2 - t)) ^ 2 * zeroChainBumpKernel t

/-- Total mass `Z_Λ = ∫ τ in (1 / 4)..(1 / 2), Λ τ` of `Optimization.zeroChainBumpKernel`. -/
def zeroChainBumpMass : ℝ := ∫ τ in (1 / 4 : ℝ)..(1 / 2 : ℝ), zeroChainBumpKernel τ

/-- Integrated-bump cutoff `Γ_bump(t) = (∫ τ in (1 / 4)..t, Λ τ) / Z_Λ` on `[1 / 4, 1 / 2]`. -/
def zeroChainGammaBump (t : ℝ) : ℝ :=
  (∫ τ in (1 / 4 : ℝ)..t, zeroChainBumpKernel τ) / zeroChainBumpMass

/-- First derivative `Γ_bump'(t) = Λ(t) / Z_Λ` of `Optimization.zeroChainGammaBump`. -/
def zeroChainGammaBumpDeriv (t : ℝ) : ℝ := zeroChainBumpKernel t / zeroChainBumpMass

/-- Second derivative `Γ_bump''(t) = Λ'(t) / Z_Λ` of `Optimization.zeroChainGammaBump`. -/
def zeroChainGammaBumpDeriv2 (t : ℝ) : ℝ := zeroChainBumpKernelDeriv t / zeroChainBumpMass

theorem zeroChainBumpKernel_def (t : ℝ) :
    zeroChainBumpKernel t = expNegInvGlue (100 * (t - 1 / 4) * (1 / 2 - t)) := rfl

theorem zeroChainBumpKernelDeriv_def (t : ℝ) :
    zeroChainBumpKernelDeriv t =
      (75 - 200 * t) / (100 * (t - 1 / 4) * (1 / 2 - t)) ^ 2 * zeroChainBumpKernel t := rfl

theorem zeroChainBumpMass_def :
    zeroChainBumpMass = ∫ τ in (1 / 4 : ℝ)..(1 / 2 : ℝ), zeroChainBumpKernel τ := rfl

theorem zeroChainGammaBump_def (t : ℝ) :
    zeroChainGammaBump t =
      (∫ τ in (1 / 4 : ℝ)..t, zeroChainBumpKernel τ) / zeroChainBumpMass := rfl

theorem zeroChainGammaBumpDeriv_def (t : ℝ) :
    zeroChainGammaBumpDeriv t = zeroChainBumpKernel t / zeroChainBumpMass := rfl

theorem zeroChainGammaBumpDeriv2_def (t : ℝ) :
    zeroChainGammaBumpDeriv2 t = zeroChainBumpKernelDeriv t / zeroChainBumpMass := rfl

theorem zeroChainBumpKernel_eq_zero_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) :
    zeroChainBumpKernel t = 0 := expNegInvGlue.zero_of_nonpos (by nlinarith)

theorem zeroChainBumpKernel_eq_zero_of_half_le {t : ℝ} (ht : 1 / 2 ≤ t) :
    zeroChainBumpKernel t = 0 := expNegInvGlue.zero_of_nonpos (by nlinarith)

theorem zeroChainBumpKernel_nonneg (t : ℝ) : 0 ≤ zeroChainBumpKernel t := expNegInvGlue.nonneg _

theorem zeroChainBumpKernel_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (1 / 2)) :
    0 < zeroChainBumpKernel t := expNegInvGlue.pos_of_pos (by nlinarith [ht.1, ht.2])

theorem zeroChainBumpKernel_eq_exp_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (1 / 2)) :
    zeroChainBumpKernel t = Real.exp (-1 / (100 * (t - 1 / 4) * (1 / 2 - t))) := by
  have hpos : 0 < 100 * (t - 1 / 4) * (1 / 2 - t) := by nlinarith [ht.1, ht.2]
  simp only [zeroChainBumpKernel_def, expNegInvGlue, not_le.2 hpos, ↓reduceIte]; congr 1; ring

theorem zeroChainBumpKernel_le_exp (t : ℝ) :
    zeroChainBumpKernel t ≤ Real.exp (-(16 / 25 : ℝ)) := by
  have hle : 100 * (t - 1 / 4) * (1 / 2 - t) ≤ 25 / 16 := by nlinarith [sq_nonneg (t - 3 / 8)]
  rw [zeroChainBumpKernel_def]
  refine (expNegInvGlue.monotone hle).trans_eq ?_
  rw [expNegInvGlue, ite_eq_right_iff.2 fun h ↦ absurd h (by norm_num)]; congr 1; norm_num

/-- `Optimization.zeroChainBumpKernel` is `C^∞` on `ℝ`. -/
theorem contDiff_top_zeroChainBumpKernel : ContDiff ℝ (⊤ : ℕ∞) zeroChainBumpKernel :=
  (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul (contDiff_const.sub contDiff_id))

theorem continuous_zeroChainBumpKernel : Continuous zeroChainBumpKernel :=
  contDiff_top_zeroChainBumpKernel.continuous

/-- Pointwise first derivative of `Optimization.zeroChainBumpKernel`. -/
theorem hasDerivAt_zeroChainBumpKernel (t : ℝ) :
    HasDerivAt zeroChainBumpKernel (zeroChainBumpKernelDeriv t) t := by
  have hq : HasDerivAt (fun s : ℝ ↦ 100 * (s - 1 / 4) * (1 / 2 - s)) (75 - 200 * t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 100 * (s - 1 / 4)) 100 t := by
      simpa using ((hasDerivAt_id t).sub_const (1 / 4 : ℝ)).const_mul (100 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 / 2 : ℝ)).fun_sub (hasDerivAt_id t)
    exact (h1.fun_mul h2).congr_deriv (by ring)
  have he : HasDerivAt expNegInvGlue
      ((100 * (t - 1 / 4) * (1 / 2 - t))⁻¹ ^ 2 *
        expNegInvGlue (100 * (t - 1 / 4) * (1 / 2 - t)))
      (100 * (t - 1 / 4) * (1 / 2 - t)) := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (100 * (t - 1 / 4) * (1 / 2 - t))
  refine (he.comp t hq).congr_deriv ?_
  rw [zeroChainBumpKernelDeriv_def, zeroChainBumpKernel_def, div_eq_mul_inv, inv_pow]; ring

theorem zeroChainBumpKernelDeriv_eq_zero_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) :
    zeroChainBumpKernelDeriv t = 0 := by
  rw [zeroChainBumpKernelDeriv_def, zeroChainBumpKernel_eq_zero_of_le_quarter ht, mul_zero]

theorem zeroChainBumpKernelDeriv_eq_zero_of_half_le {t : ℝ} (ht : 1 / 2 ≤ t) :
    zeroChainBumpKernelDeriv t = 0 := by
  rw [zeroChainBumpKernelDeriv_def, zeroChainBumpKernel_eq_zero_of_half_le ht, mul_zero]

/-- Total bump mass `Z_Λ` is strictly positive. -/
theorem zeroChainBumpMass_pos : 0 < zeroChainBumpMass := by
  rw [zeroChainBumpMass_def]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (continuous_zeroChainBumpKernel.intervalIntegrable (μ := volume) _ _)
    (fun _ hτ ↦ zeroChainBumpKernel_pos_of_mem_Ioo hτ) (by norm_num)

theorem zeroChainGammaBump_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : zeroChainGammaBump t = 0 := by
  rw [zeroChainGammaBump_def]
  have hint : ∫ τ in (1 / 4 : ℝ)..t, zeroChainBumpKernel τ = 0 := by
    rw [intervalIntegral.integral_of_ge ht, neg_eq_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ hτ ↦
      zeroChainBumpKernel_eq_zero_of_le_quarter hτ.2
  rw [hint, zero_div]

theorem zeroChainGammaBump_eq_one_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : zeroChainGammaBump t = 1 := by
  rw [zeroChainGammaBump_def]
  have htail : ∫ τ in (1 / 2 : ℝ)..t, zeroChainBumpKernel τ = 0 := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ hτ ↦
      zeroChainBumpKernel_eq_zero_of_half_le hτ.1.le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (continuous_zeroChainBumpKernel.intervalIntegrable (μ := volume) (1 / 4 : ℝ) (1 / 2 : ℝ))
    (continuous_zeroChainBumpKernel.intervalIntegrable (μ := volume) (1 / 2 : ℝ) t)
  rw [htail, add_zero, ← zeroChainBumpMass_def] at hsplit
  rw [← hsplit, div_self zeroChainBumpMass_pos.ne']

/-- Pointwise first derivative of `Optimization.zeroChainGammaBump`. -/
theorem hasDerivAt_zeroChainGammaBump (t : ℝ) :
    HasDerivAt zeroChainGammaBump (zeroChainGammaBumpDeriv t) t := by
  have hcont := continuous_zeroChainBumpKernel
  exact ((intervalIntegral.integral_hasStrictDerivAt_right (hcont.intervalIntegrable (1 / 4) t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt).hasDerivAt).div_const _

/-- Pointwise second derivative of `Optimization.zeroChainGammaBump`. -/
theorem hasDerivAt_zeroChainGammaBumpDeriv (t : ℝ) :
    HasDerivAt zeroChainGammaBumpDeriv (zeroChainGammaBumpDeriv2 t) t :=
  (hasDerivAt_zeroChainBumpKernel t).div_const zeroChainBumpMass

/-- `Optimization.zeroChainGammaBump` is `C^∞` on `ℝ`. -/
theorem contDiff_top_zeroChainGammaBump : ContDiff ℝ (⊤ : ℕ∞) zeroChainGammaBump := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_zeroChainGammaBump t).differentiableAt, ?_⟩
  rw [show deriv zeroChainGammaBump = zeroChainGammaBumpDeriv from
    funext fun t ↦ (hasDerivAt_zeroChainGammaBump t).deriv]
  exact contDiff_top_zeroChainBumpKernel.div_const zeroChainBumpMass

/-- `Optimization.zeroChainGammaBump` belongs to `C²(ℝ)`. -/
theorem contDiff_two_zeroChainGammaBump : ContDiff ℝ 2 zeroChainGammaBump :=
  contDiff_top_zeroChainGammaBump.of_le (by simp)

theorem zeroChainGammaBumpDeriv_nonneg (t : ℝ) : 0 ≤ zeroChainGammaBumpDeriv t :=
  div_nonneg (zeroChainBumpKernel_nonneg t) zeroChainBumpMass_pos.le

theorem zeroChainGammaBump_mem_Icc (t : ℝ) : zeroChainGammaBump t ∈ Icc (0 : ℝ) 1 := by
  have hmono : Monotone zeroChainGammaBump :=
    monotone_of_deriv_nonneg (fun s ↦ (hasDerivAt_zeroChainGammaBump s).differentiableAt)
      fun s ↦ by
        rw [(hasDerivAt_zeroChainGammaBump s).deriv]; exact zeroChainGammaBumpDeriv_nonneg s
  refine ⟨?_, ?_⟩
  · rcases le_total t (1 / 4) with ht | ht
    · rw [zeroChainGammaBump_eq_zero_of_le ht]
    · rw [← zeroChainGammaBump_eq_zero_of_le (le_refl (1 / 4 : ℝ))]; exact hmono ht
  · rcases le_total t (1 / 2) with ht | ht
    · rw [← zeroChainGammaBump_eq_one_of_ge (le_refl (1 / 2 : ℝ))]; exact hmono ht
    · rw [zeroChainGammaBump_eq_one_of_ge ht]

theorem zeroChainGammaBump_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (1 / 2)) :
    zeroChainGammaBump t ∈ Ioo (0 : ℝ) 1 := by
  have hleft : 0 < ∫ τ in (1 / 4 : ℝ)..t, zeroChainBumpKernel τ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (continuous_zeroChainBumpKernel.intervalIntegrable (μ := volume) _ _)
      (fun _ hτ ↦ zeroChainBumpKernel_pos_of_mem_Ioo ⟨hτ.1, hτ.2.trans ht.2⟩) ht.1
  have hright : 0 < ∫ τ in t..(1 / 2 : ℝ), zeroChainBumpKernel τ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (continuous_zeroChainBumpKernel.intervalIntegrable (μ := volume) _ _)
      (fun _ hτ ↦ zeroChainBumpKernel_pos_of_mem_Ioo ⟨ht.1.trans hτ.1, hτ.2⟩) ht.2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (continuous_zeroChainBumpKernel.intervalIntegrable (μ := volume) (1 / 4 : ℝ) t)
    (continuous_zeroChainBumpKernel.intervalIntegrable (μ := volume) t (1 / 2 : ℝ))
  rw [← zeroChainBumpMass_def] at hsplit; rw [zeroChainGammaBump_def]
  exact ⟨div_pos hleft zeroChainBumpMass_pos, (div_lt_one zeroChainBumpMass_pos).2 (by linarith)⟩

/-! #### Sharp numerical bounds on `Z_Λ`, `Γ_bump'`, and `Γ_bump''` -/

private def bumpProfile (u : ℝ) : ℝ :=
  Real.exp (16 / 25) * zeroChainBumpKernel (3 / 8 + u / 8)

private def bumpDerivSq (v : ℝ) : ℝ := v * (1 + v) ^ 3 * Real.exp (-(32 * v / 25))

private def p5 (t : ℝ) : ℝ := 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120

private def vStar : ℝ := (17 + Real.sqrt 489) / 16

private lemma nonneg_of_deriv_mono_zero {f f' : ℝ → ℝ} (h0 : f 0 = 0) (h0' : f' 0 = 0)
    (hd : ∀ s, HasDerivAt f (f' s) s) (hm : Monotone f') (t : ℝ) : 0 ≤ f t := by
  rcases le_total 0 t with ht | ht
  · have := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [interior_Ici] at hu; rw [(hd u).deriv, ← h0']; exact hm hu.le)
      (by simp) ht ht
    linarith
  · have := antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [interior_Iic] at hu; rw [(hd u).deriv, ← h0']; exact hm hu.le)
      ht (by simp) ht
    linarith

private lemma p5_le_exp (t : ℝ) : p5 t ≤ Real.exp t := by
  let g1 : ℝ → ℝ := fun s ↦ Real.exp s - (1 + s)
  let g2 : ℝ → ℝ := fun s ↦ Real.exp s - (1 + s + s ^ 2 / 2)
  let g3 : ℝ → ℝ := fun s ↦ Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6)
  let g4 : ℝ → ℝ := fun s ↦ Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24)
  let g5 : ℝ → ℝ := fun s ↦ Real.exp s - p5 s
  have hd2 : ∀ s, HasDerivAt g2 (g1 s) s := fun s ↦
    ((Real.hasDerivAt_exp s).fun_sub (((hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id s))
      |>.fun_add ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv (by dsimp [g1]; ring)
  have hm2 : Monotone g2 := monotone_of_deriv_nonneg (fun s ↦ (hd2 s).differentiableAt)
    fun s ↦ by rw [(hd2 s).deriv]; dsimp [g1]; linarith [Real.add_one_le_exp s]
  have hd3 : ∀ s, HasDerivAt g3 (g2 s) s := fun s ↦
    ((Real.hasDerivAt_exp s).fun_sub ((((hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id s))
      |>.fun_add ((hasDerivAt_pow 2 s).div_const 2)).fun_add
      ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv (by dsimp [g2]; ring)
  have hg3 : ∀ s, 0 ≤ g3 s := nonneg_of_deriv_mono_zero (by simp [g3]) (by simp [g2]) hd3 hm2
  have hd4 : ∀ s, HasDerivAt g4 (g3 s) s := fun s ↦
    ((Real.hasDerivAt_exp s).fun_sub (((((hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id s))
      |>.fun_add ((hasDerivAt_pow 2 s).div_const 2)).fun_add ((hasDerivAt_pow 3 s).div_const 6))
      |>.fun_add ((hasDerivAt_pow 4 s).div_const 24))).congr_deriv (by dsimp [g3]; ring)
  have hm4 : Monotone g4 := monotone_of_deriv_nonneg (fun s ↦ (hd4 s).differentiableAt)
    fun s ↦ by rw [(hd4 s).deriv]; exact hg3 s
  have hd5 : ∀ s, HasDerivAt g5 (g4 s) s := fun s ↦
    ((Real.hasDerivAt_exp s).fun_sub ((((((hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id s))
      |>.fun_add ((hasDerivAt_pow 2 s).div_const 2)).fun_add ((hasDerivAt_pow 3 s).div_const 6))
      |>.fun_add ((hasDerivAt_pow 4 s).div_const 24)).fun_add
      ((hasDerivAt_pow 5 s).div_const 120))).congr_deriv (by dsimp [g4]; ring)
  have h5 := nonneg_of_deriv_mono_zero (by simp [g5, p5]) (by simp [g4]) hd5 hm4 t
  dsimp [g5] at h5; linarith

private lemma bumpProfile_eq_exp {u : ℝ} (hu : |u| < 1) :
    bumpProfile u = Real.exp (-(16 * u ^ 2 / (25 * (1 - u ^ 2)))) := by
  have h1 : 3 / 8 + u / 8 ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    have := abs_lt.1 hu; constructor <;> linarith
  rw [bumpProfile, zeroChainBumpKernel_eq_exp_of_mem_Ioo h1, ← Real.exp_add]
  have hq : 100 * (3 / 8 + u / 8 - 1 / 4) * (1 / 2 - (3 / 8 + u / 8)) = 25 / 16 * (1 - u ^ 2) := by
    ring
  have hne : 1 - u ^ 2 ≠ 0 := by nlinarith [abs_lt.1 hu]
  rw [hq]; congr 1; field_simp [hne]; ring

private lemma bumpProfile_even (u : ℝ) : bumpProfile (-u) = bumpProfile u := by
  simp only [bumpProfile, zeroChainBumpKernel_def]; congr 2; ring

private lemma bumpProfile_nonneg (u : ℝ) : 0 ≤ bumpProfile u :=
  mul_nonneg (Real.exp_pos _).le (zeroChainBumpKernel_nonneg _)

private lemma differentiable_bumpProfile : Differentiable ℝ bumpProfile :=
  (contDiff_const.mul (contDiff_top_zeroChainBumpKernel.comp
    (contDiff_const.add (contDiff_id.div_const 8)))).differentiable (by simp)

private lemma continuous_bumpProfile : Continuous bumpProfile :=
  differentiable_bumpProfile.continuous

private lemma zeroChainBumpMass_eq_profile :
    zeroChainBumpMass = (1 / 4 : ℝ) * Real.exp (-(16 / 25 : ℝ)) *
      ∫ u in (0 : ℝ)..1, bumpProfile u := by
  have hsub := intervalIntegral.integral_comp_mul_add (f := zeroChainBumpKernel)
    (a := (-1 : ℝ)) (b := 1) (c := (1 / 8 : ℝ)) (by norm_num) (3 / 8 : ℝ)
  rw [show (1 / 8 : ℝ) * (-1) + 3 / 8 = 1 / 4 by norm_num,
    show (1 / 8 : ℝ) * 1 + 3 / 8 = 1 / 2 by norm_num, smul_eq_mul, inv_div] at hsub
  have hcongr : ∫ u in (-1 : ℝ)..1, zeroChainBumpKernel (1 / 8 * u + 3 / 8) =
      Real.exp (-(16 / 25 : ℝ)) * ∫ u in (-1 : ℝ)..1, bumpProfile u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [bumpProfile, ← mul_assoc, ← Real.exp_add, add_comm (1 / 8 * u) (3 / 8)]
    norm_num [div_eq_inv_mul]
  have hsym : ∫ u in (-1 : ℝ)..0, bumpProfile u = ∫ u in (0 : ℝ)..1, bumpProfile u := by
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) bumpProfile
    rw [neg_zero] at hneg
    have hev : ∫ u in (0 : ℝ)..1, bumpProfile (-u) = ∫ u in (0 : ℝ)..1, bumpProfile u :=
      intervalIntegral.integral_congr fun u _ ↦ bumpProfile_even u
    exact (hev ▸ hneg).symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (continuous_bumpProfile.intervalIntegrable (μ := volume) (-1 : ℝ) 0)
    (continuous_bumpProfile.intervalIntegrable (μ := volume) (0 : ℝ) 1)
  have hmass : zeroChainBumpMass =
      (1 / 8 : ℝ) * ∫ u in (-1 : ℝ)..1, zeroChainBumpKernel (1 / 8 * u + 3 / 8) := by
    rw [zeroChainBumpMass_def]; linarith
  rw [hmass, hcongr, ← hsplit, hsym]; ring

private lemma hasDerivAt_bumpDerivSq (v : ℝ) :
    HasDerivAt bumpDerivSq
      ((1 + v) ^ 2 * (25 + 68 * v - 32 * v ^ 2) / 25 * Real.exp (-(32 * v / 25))) v := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 3) (3 * (1 + v) ^ 2) v :=
    (((hasDerivAt_id v).const_add (1 : ℝ)).fun_pow 3).congr_deriv (by simp)
  have hp : HasDerivAt (fun s : ℝ ↦ s * (1 + s) ^ 3) ((1 + v) ^ 2 * (1 + 4 * v)) v :=
    ((hasDerivAt_id v).fun_mul h1).congr_deriv (by dsimp only [id]; ring)
  have hl : HasDerivAt (fun s : ℝ ↦ -(32 * s / 25)) (-(32 / 25)) v := by
    simpa using (((hasDerivAt_id v).const_mul (32 : ℝ)).div_const (25 : ℝ)).fun_neg
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-(32 * s / 25)))
      (-(32 / 25) * Real.exp (-(32 * v / 25))) v := hl.exp.congr_deriv (by ring)
  exact (hp.fun_mul he).congr_deriv (by ring)

private lemma vStar_bounds : (24445 : ℝ) / 10000 < vStar ∧ vStar < 24446 / 10000 := by
  have hsq : Real.sqrt 489 ^ 2 = 489 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 489 := Real.sqrt_nonneg 489
  rw [vStar]; constructor <;> nlinarith

private lemma quad_factor (v : ℝ) :
    25 + 68 * v - 32 * v ^ 2 = -32 * (v - vStar) * (v - (17 - Real.sqrt 489) / 16) := by
  have hsq : Real.sqrt 489 ^ 2 = 489 := Real.sq_sqrt (by norm_num)
  rw [vStar]; ring_nf; linarith

private lemma bumpDerivSq_monotoneOn : MonotoneOn bumpDerivSq (Icc 0 vStar) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 vStar)
    (fun v _ ↦ (hasDerivAt_bumpDerivSq v).continuousAt.continuousWithinAt)
    (fun v _ ↦ (hasDerivAt_bumpDerivSq v).differentiableAt.differentiableWithinAt) fun v hv ↦ ?_
  rw [interior_Icc] at hv; rw [(hasDerivAt_bumpDerivSq v).deriv, quad_factor]
  have hneg : (17 - Real.sqrt 489) / 16 < 0 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 489); nlinarith [Real.sqrt_nonneg 489]
  exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _)
    (by nlinarith [hv.1, hv.2])) (by norm_num)) (Real.exp_pos _).le

private lemma bumpDerivSq_antitoneOn : AntitoneOn bumpDerivSq (Ici vStar) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici vStar)
    (fun v _ ↦ (hasDerivAt_bumpDerivSq v).continuousAt.continuousWithinAt)
    (fun v _ ↦ (hasDerivAt_bumpDerivSq v).differentiableAt.differentiableWithinAt) fun v hv ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hv; rw [(hasDerivAt_bumpDerivSq v).deriv, quad_factor]
  have hneg : (17 - Real.sqrt 489) / 16 < 0 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 489); nlinarith [Real.sqrt_nonneg 489]
  have hpos : 0 < vStar := by linarith [vStar_bounds.1]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith)) (by norm_num)) (Real.exp_pos _).le

private lemma bumpDerivSq_le_max {v : ℝ} (hv : 0 ≤ v) :
    (256 / 25 : ℝ) ^ 2 * bumpDerivSq v ≤ (2142 / 100 : ℝ) ^ 2 := by
  have hv_le : bumpDerivSq v ≤ bumpDerivSq vStar := by
    rcases le_total v vStar with h | h
    · exact bumpDerivSq_monotoneOn ⟨hv, h⟩ ⟨by linarith [vStar_bounds.1], le_rfl⟩ h
    · exact bumpDerivSq_antitoneOn le_rfl h h
  have hpoly : vStar * (1 + vStar) ^ 3 ≤ (24446 / 10000 : ℝ) * (1 + 24446 / 10000) ^ 3 := by
    have h1 := vStar_bounds.1; have h2 := vStar_bounds.2
    exact mul_le_mul h2.le (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity)
      (by positivity)
  have he_lo : (2718281828 : ℝ) / 1000000000 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : ((2718281828 : ℝ) / 1000000000) ^ 3 ≤ Real.exp 3 := by
    rw [show Real.exp 3 = Real.exp 1 ^ 3 by simp [← Real.exp_natCast_mul]]
    exact pow_le_pow_left₀ (by norm_num) he_lo 3
  set r : ℝ := 32 * (24445 / 10000 : ℝ) / 25 - 3
  have her : 1 + r + r ^ 2 / 2 ≤ Real.exp r := by
    have hs := Real.sum_le_exp_of_nonneg (by dsimp [r]; norm_num : 0 ≤ r) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
    norm_num at hs; linarith
  have hexp_lo : ((2718281828 : ℝ) / 1000000000) ^ 3 * (1 + r + r ^ 2 / 2) ≤
      Real.exp (32 * vStar / 25) := by
    have h1 : Real.exp (3 + r) ≤ Real.exp (32 * vStar / 25) :=
      Real.exp_le_exp.2 (by dsimp [r]; linarith [vStar_bounds.1])
    rw [Real.exp_add] at h1
    exact (mul_le_mul he3 her (by dsimp [r]; norm_num) (Real.exp_pos 3).le).trans h1
  have hstar : (256 / 25 : ℝ) ^ 2 * bumpDerivSq vStar ≤ (2142 / 100 : ℝ) ^ 2 := by
    rw [bumpDerivSq, Real.exp_neg, ← div_eq_mul_inv, mul_div_assoc',
      div_le_iff₀ (Real.exp_pos (32 * vStar / 25))]
    have hnum : (256 / 25 : ℝ) ^ 2 * ((24446 / 10000 : ℝ) * (1 + 24446 / 10000) ^ 3) ≤
        (2142 / 100 : ℝ) ^ 2 * (((2718281828 : ℝ) / 1000000000) ^ 3 * (1 + r + r ^ 2 / 2)) := by
      dsimp [r]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left hpoly (by positivity : (0 : ℝ) ≤ (256 / 25) ^ 2),
      mul_le_mul_of_nonneg_left hexp_lo (by positivity : (0 : ℝ) ≤ (2142 / 100) ^ 2)]
  exact (mul_le_mul_of_nonneg_left hv_le (by positivity)).trans hstar

private lemma abs_zeroChainBumpKernelDeriv_le (t : ℝ) :
    |zeroChainBumpKernelDeriv t| ≤ (2142 / 100 : ℝ) * Real.exp (-(16 / 25 : ℝ)) := by
  by_cases ht : t ∈ Ioo (1 / 4 : ℝ) (1 / 2)
  · set u : ℝ := 8 * t - 3
    have hu_lt : |u| < 1 := abs_lt.2 ⟨by dsimp [u]; linarith [ht.1], by dsimp [u]; linarith [ht.2]⟩
    have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [abs_lt.1 hu_lt]
    set v : ℝ := u ^ 2 / (1 - u ^ 2)
    have hq_eq : 100 * (t - 1 / 4) * (1 / 2 - t) = 25 / 16 * (1 - u ^ 2) := by dsimp [u]; ring
    have hd_eq : 75 - 200 * t = -25 * u := by dsimp [u]; ring
    have hker : zeroChainBumpKernel t =
        Real.exp (-(16 / 25 : ℝ)) * Real.exp (-(16 * v / 25)) := by
      rw [zeroChainBumpKernel_eq_exp_of_mem_Ioo ht, hq_eq, ← Real.exp_add]
      congr 1; dsimp [v]; field_simp [h1mu2.ne']; ring
    have hsq : |zeroChainBumpKernelDeriv t| ^ 2 =
        ((256 / 25 : ℝ) ^ 2 * bumpDerivSq v) * Real.exp (-(16 / 25 : ℝ)) ^ 2 := by
      rw [sq_abs, zeroChainBumpKernelDeriv_def, hker, hq_eq, hd_eq, bumpDerivSq, mul_pow, mul_pow,
        mul_pow, ← Real.exp_natCast_mul 2 (-(16 * v / 25)),
        show ((2 : ℕ) : ℝ) * -(16 * v / 25) = -(32 * v / 25) by push_cast; ring]
      dsimp [v]; field_simp [h1mu2.ne']; ring
    have hle_sq : |zeroChainBumpKernelDeriv t| ^ 2 ≤
        ((2142 / 100 : ℝ) * Real.exp (-(16 / 25 : ℝ))) ^ 2 := by
      rw [hsq, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (bumpDerivSq_le_max (div_nonneg (sq_nonneg u) h1mu2.le)) (sq_nonneg _)
    nlinarith [abs_nonneg (zeroChainBumpKernelDeriv t), Real.exp_pos (-(16 / 25 : ℝ))]
  · have hzero : zeroChainBumpKernelDeriv t = 0 := by
      rcases le_or_gt t (1 / 4) with h1 | h1
      · exact zeroChainBumpKernelDeriv_eq_zero_of_le_quarter h1
      · exact zeroChainBumpKernelDeriv_eq_zero_of_half_le (not_lt.1 fun h2 ↦ ht ⟨h1, h2⟩)
    rw [hzero, abs_zero]; positivity

private lemma hasDerivAt_bumpProfile_of_mem {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasDerivAt bumpProfile (-(32 / 25 : ℝ) * Real.sqrt (bumpDerivSq (u ^ 2 / (1 - u ^ 2)))) u := by
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
  have ht : 3 / 8 + u / 8 ∈ Ioo (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ 3 / 8 + s / 8) (1 / 8 : ℝ) u := by
    simpa using ((hasDerivAt_id u).div_const (8 : ℝ)).const_add (3 / 8 : ℝ)
  refine (((hasDerivAt_zeroChainBumpKernel (3 / 8 + u / 8)).comp u hlin).const_mul
    (Real.exp (16 / 25))).congr_deriv ?_
  rw [zeroChainBumpKernelDeriv_def, zeroChainBumpKernel_eq_exp_of_mem_Ioo ht,
    show 100 * (3 / 8 + u / 8 - 1 / 4) * (1 / 2 - (3 / 8 + u / 8)) = 25 / 16 * (1 - u ^ 2) by ring]
  set v : ℝ := u ^ 2 / (1 - u ^ 2)
  have hv_alg : bumpDerivSq v = (u / (1 - u ^ 2) ^ 2 * Real.exp (-(16 * v / 25))) ^ 2 := by
    rw [bumpDerivSq, mul_pow, ← Real.exp_natCast_mul 2 (-(16 * v / 25)),
      show ((2 : ℕ) : ℝ) * -(16 * v / 25) = -(32 * v / 25) by push_cast; ring]
    dsimp [v]; field_simp [h1mu2.ne']; ring
  rw [hv_alg, Real.sqrt_sq (mul_nonneg (div_nonneg hu0 (sq_nonneg _)) (Real.exp_pos _).le)]
  have hexp : Real.exp (16 / 25) * Real.exp (-1 / (25 / 16 * (1 - u ^ 2))) =
      Real.exp (-(16 * v / 25)) := by
    rw [← Real.exp_add]; congr 1; dsimp [v]; field_simp [h1mu2.ne']; ring
  have hcoeff : Real.exp (16 / 25) *
      ((75 - 200 * (3 / 8 + u / 8)) / (25 / 16 * (1 - u ^ 2)) ^ 2 *
        Real.exp (-1 / (25 / 16 * (1 - u ^ 2))) * (1 / 8)) =
      (75 - 200 * (3 / 8 + u / 8)) / (25 / 16 * (1 - u ^ 2)) ^ 2 * (1 / 8) *
        (Real.exp (16 / 25) * Real.exp (-1 / (25 / 16 * (1 - u ^ 2)))) := by ring
  rw [hcoeff, hexp]; field_simp [h1mu2.ne']; ring

private lemma bumpProfile_concaveOn : ConcaveOn ℝ (Icc (0 : ℝ) (21 / 25)) bumpProfile := by
  have hd_anti : AntitoneOn (deriv bumpProfile) (Icc (0 : ℝ) (21 / 25)) := by
    intro x hx y hy hxy
    rw [(hasDerivAt_bumpProfile_of_mem (u := x) hx.1 (by linarith [hx.2])).deriv,
      (hasDerivAt_bumpProfile_of_mem (u := y) hy.1 (by linarith [hy.2])).deriv]
    have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hvxy : x ^ 2 / (1 - x ^ 2) ≤ y ^ 2 / (1 - y ^ 2) := by
      rw [div_le_div_iff₀ hx1 hy1]; nlinarith [hx.1, hy.1]
    have hvy : y ^ 2 / (1 - y ^ 2) ≤ vStar := by
      have h1 : y ^ 2 / (1 - y ^ 2) ≤ (21 / 25 : ℝ) ^ 2 / (1 - (21 / 25) ^ 2) := by
        rw [div_le_div_iff₀ hy1 (by norm_num)]; nlinarith [hy.1, hy.2]
      linarith [vStar_bounds.1]
    have hsq := Real.sqrt_le_sqrt (bumpDerivSq_monotoneOn
      ⟨div_nonneg (sq_nonneg x) hx1.le, hvxy.trans hvy⟩
      ⟨div_nonneg (sq_nonneg y) hy1.le, hvy⟩ hvxy)
    linarith
  exact (hd_anti.mono interior_subset).concaveOn_of_deriv (convex_Icc 0 (21 / 25))
    continuous_bumpProfile.continuousOn differentiable_bumpProfile.differentiableOn

private lemma bumpProfile_antitoneOn : AntitoneOn bumpProfile (Icc (21 / 25 : ℝ) (17 / 20)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc (21 / 25) (17 / 20))
    continuous_bumpProfile.continuousOn differentiable_bumpProfile.differentiableOn fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hasDerivAt_bumpProfile_of_mem (u := u) (by linarith [hu.1]) (by linarith [hu.2])).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)

private lemma bumpProfile_convexOn : ConvexOn ℝ (Icc (17 / 20 : ℝ) (93 / 100)) bumpProfile := by
  have hd_mono : MonotoneOn (deriv bumpProfile) (Icc (17 / 20 : ℝ) (93 / 100)) := by
    intro x hx y hy hxy
    rw [(hasDerivAt_bumpProfile_of_mem (u := x) (by linarith [hx.1]) (by linarith [hx.2])).deriv,
      (hasDerivAt_bumpProfile_of_mem (u := y) (by linarith [hy.1]) (by linarith [hy.2])).deriv]
    have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hvxy : x ^ 2 / (1 - x ^ 2) ≤ y ^ 2 / (1 - y ^ 2) := by
      rw [div_le_div_iff₀ hx1 hy1]; nlinarith [hx.1, hy.1]
    have hvx : vStar ≤ x ^ 2 / (1 - x ^ 2) := by
      have h1 : (17 / 20 : ℝ) ^ 2 / (1 - (17 / 20) ^ 2) ≤ x ^ 2 / (1 - x ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) hx1]; nlinarith [hx.1, hx.2]
      linarith [vStar_bounds.2]
    have hsq := Real.sqrt_le_sqrt (bumpDerivSq_antitoneOn hvx (hvx.trans hvxy) hvxy)
    linarith
  exact (hd_mono.mono interior_subset).convexOn_of_deriv (convex_Icc (17 / 20) (93 / 100))
    continuous_bumpProfile.continuousOn differentiable_bumpProfile.differentiableOn

private lemma trapezoid_le_integral_of_concaveOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hconc : ConcaveOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b)) :
    (b - a) * ((f a + f b) / 2) ≤ ∫ u in a..b, f u := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hpos : 0 < b - a := sub_pos.2 hlt
    let L : ℝ → ℝ := fun u ↦ (1 - (u - a) / (b - a)) * f a + ((u - a) / (b - a)) * f b
    have hle : ∀ u ∈ Icc a b, L u ≤ f u := fun u hu ↦ by
      set t : ℝ := (u - a) / (b - a)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hu.1) hpos.le
      have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ((div_le_one hpos).2 (sub_le_sub_right hu.2 a))
      have hu_eq : (1 - t) • a + t • b = u := by
        simp only [smul_eq_mul, t]; field_simp [hpos.ne']; ring
      have h1 := hconc.2 (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) ht1 ht0 (sub_add_cancel 1 t)
      rw [hu_eq] at h1; simpa [L, t, smul_eq_mul] using h1
    have hLint : Continuous L := by dsimp [L]; fun_prop
    have hint_L : ∫ u in a..b, L u = (b - a) * ((f a + f b) / 2) := by
      have hanti : ∀ u : ℝ, HasDerivAt
          (fun s : ℝ ↦ (s - (s - a) ^ 2 / (2 * (b - a))) * f a +
            ((s - a) ^ 2 / (2 * (b - a))) * f b) (L u) u := fun u ↦ by
        have hsq : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2 / (2 * (b - a))) ((u - a) / (b - a)) u :=
          ((((hasDerivAt_id u).sub_const a).fun_pow 2).div_const (2 * (b - a))).congr_deriv
            (by dsimp only [id]; field_simp [hpos.ne']; ring)
        exact ((((hasDerivAt_id u).fun_sub hsq).mul_const (f a)).fun_add
          (hsq.mul_const (f b))).congr_deriv (by dsimp [L])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hanti u)
        (hLint.intervalIntegrable a b)]
      field_simp [hpos.ne']; ring
    rw [← hint_L]
    exact intervalIntegral.integral_mono_on hab (hLint.intervalIntegrable a b)
      (hcont.intervalIntegrable_of_Icc hab) hle

private lemma midpoint_le_integral_of_convexOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hconv : ConvexOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b)) :
    (b - a) * f ((a + b) / 2) ≤ ∫ u in a..b, f u := by
  have hrev : ∫ u in a..b, f (a + b - u) = ∫ u in a..b, f u := by
    rw [intervalIntegral.integral_comp_sub_left f (a + b), add_sub_cancel_left,
      add_sub_cancel_right]
  have hcont_rev : ContinuousOn (fun u ↦ f (a + b - u)) (Icc a b) :=
    hcont.comp (by fun_prop) fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hle : ∀ u ∈ Icc a b, 2 * f ((a + b) / 2) ≤ f u + f (a + b - u) := fun u hu ↦ by
    have hmem : a + b - u ∈ Icc a b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h1 := hconv.2 hu hmem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h1
    rw [show (1 / 2 : ℝ) * u + 1 / 2 * (a + b - u) = (a + b) / 2 by ring] at h1
    linarith
  have hint := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume))
    ((hcont.intervalIntegrable_of_Icc hab).add (hcont_rev.intervalIntegrable_of_Icc hab)) hle
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hcont.intervalIntegrable_of_Icc hab)
      (hcont_rev.intervalIntegrable_of_Icc hab), hrev] at hint
  linarith

private lemma trapezoid_grid_le_integral {f : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (hcont : Continuous f) :
    ∀ n : ℕ, ConcaveOn ℝ (Icc 0 ((n : ℝ) * h)) f →
      h * (∑ k ∈ Finset.range n, (f ((k : ℝ) * h) + f (((k + 1 : ℕ) : ℝ) * h)) / 2) ≤
        ∫ u in (0 : ℝ)..((n : ℝ) * h), f u
  | 0, _ => by simp
  | n + 1, hconc => by
    have hstep := trapezoid_le_integral_of_concaveOn
      (a := (n : ℝ) * h) (b := ((n + 1 : ℕ) : ℝ) * h) (by push_cast; nlinarith)
      (hconc.subset (Icc_subset_Icc (by positivity) le_rfl) (convex_Icc _ _)) hcont.continuousOn
    have hprev := trapezoid_grid_le_integral hh hcont n
      (hconc.subset (Icc_subset_Icc le_rfl (by push_cast; nlinarith)) (convex_Icc _ _))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (0 : ℝ) ((n : ℝ) * h))
      (hcont.intervalIntegrable (μ := volume) ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h))
    rw [Finset.sum_range_succ, mul_add]
    have hdiff : ((n + 1 : ℕ) : ℝ) * h - (n : ℝ) * h = h := by push_cast; ring
    rw [hdiff] at hstep; linarith

private lemma bumpProfile_ge_of_p5 {u a : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (ha : 0 ≤ a)
    (h : a ≤ p5 (-(8 * u ^ 2 / (25 * (1 - u ^ 2))))) : a ^ 2 ≤ bumpProfile u := by
  have hsq := pow_le_pow_left₀ ha (h.trans (p5_le_exp _)) 2
  rw [← Real.exp_natCast_mul] at hsq
  rw [bumpProfile_eq_exp (abs_lt.2 ⟨by linarith, hu1⟩)]
  exact hsq.trans_eq (by congr 1; push_cast; ring)

private lemma integral_bumpProfile_ge : (67 / 100 : ℝ) ≤ ∫ u in (0 : ℝ)..1, bumpProfile u := by
  have hci : ∀ a b : ℝ, IntervalIntegrable bumpProfile volume a b := fun a b ↦
    continuous_bumpProfile.intervalIntegrable (μ := volume) a b
  have hsplit : ∫ u in (0 : ℝ)..1, bumpProfile u =
      (∫ u in (0 : ℝ)..(21 / 25), bumpProfile u) +
        (∫ u in (21 / 25 : ℝ)..(17 / 20), bumpProfile u) +
        (∫ u in (17 / 20 : ℝ)..(93 / 100), bumpProfile u) +
        ∫ u in (93 / 100 : ℝ)..1, bumpProfile u := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals (hci 0 (21 / 25))
      (hci (21 / 25) (17 / 20))
    have s2 := intervalIntegral.integral_add_adjacent_intervals (hci 0 (17 / 20))
      (hci (17 / 20) (93 / 100))
    have s3 := intervalIntegral.integral_add_adjacent_intervals (hci 0 (93 / 100))
      (hci (93 / 100) 1)
    linarith
  have htail : 0 ≤ ∫ u in (93 / 100 : ℝ)..1, bumpProfile u :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ bumpProfile_nonneg u
  have htrap := trapezoid_grid_le_integral (f := bumpProfile) (h := 7 / 100) (by norm_num)
    continuous_bumpProfile 12 (by norm_num; exact bumpProfile_concaveOn)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at htrap; norm_num at htrap
  have hgap : (1 / 100 : ℝ) * bumpProfile (85 / 100) ≤
      ∫ u in (21 / 25 : ℝ)..(17 / 20), bumpProfile u := by
    have h1 := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hci (21 / 25) (17 / 20))
      fun u hu ↦ bumpProfile_antitoneOn hu ⟨by norm_num, le_rfl⟩ hu.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [show (85 / 100 : ℝ) = 17 / 20 by norm_num]; linarith
  have hmid : (8 / 100 : ℝ) * bumpProfile (89 / 100) ≤
      ∫ u in (17 / 20 : ℝ)..(93 / 100), bumpProfile u := by
    have h1 := midpoint_le_integral_of_convexOn (by norm_num : (17 / 20 : ℝ) ≤ 93 / 100)
      bumpProfile_convexOn continuous_bumpProfile.continuousOn
    norm_num at h1; linarith
  have f0 : bumpProfile 0 = 1 := by rw [bumpProfile_eq_exp (by norm_num)]; norm_num
  have f1 : ((9984 : ℝ) / 10000) ^ 2 ≤ bumpProfile (7 / 100) :=
    bumpProfile_ge_of_p5 (by norm_num) (by norm_num) (by norm_num) (by dsimp [p5]; norm_num)
  have f2 : ((9936 : ℝ) / 10000) ^ 2 ≤ bumpProfile (7 / 50) :=
    bumpProfile_ge_of_p5 (by norm_num) (by norm_num) (by norm_num) (by dsimp [p5]; norm_num)
  have f3 : ((9853 : ℝ) / 10000) ^ 2 ≤ bumpProfile (21 / 100) :=
    bumpProfile_ge_of_p5 (by norm_num) (by norm_num) (by norm_num) (by dsimp [p5]; norm_num)
  have f4 : ((9731 : ℝ) / 10000) ^ 2 ≤ bumpProfile (7 / 25) :=
    bumpProfile_ge_of_p5 (by norm_num) (by norm_num) (by norm_num) (by dsimp [p5]; norm_num)
  have f5 : ((9563 : ℝ) / 10000) ^ 2 ≤ bumpProfile (7 / 20) :=
    bumpProfile_ge_of_p5 (by norm_num) (by norm_num) (by norm_num) (by dsimp [p5]; norm_num)
  have f6 : ((9337 : ℝ) / 10000) ^ 2 ≤ bumpProfile (21 / 50) :=
    bumpProfile_ge_of_p5 (by norm_num) (by norm_num) (by norm_num) (by dsimp [p5]; norm_num)
  have f7 : ((9038 : ℝ) / 10000) ^ 2 ≤ bumpProfile (49 / 100) :=
    bumpProfile_ge_of_p5 (by norm_num) (by norm_num) (by norm_num) (by dsimp [p5]; norm_num)
  have f8 : ((8639 : ℝ) / 10000) ^ 2 ≤ bumpProfile (14 / 25) :=
    bumpProfile_ge_of_p5 (by norm_num) (by norm_num) (by norm_num) (by dsimp [p5]; norm_num)
  have f9 : ((8101 : ℝ) / 10000) ^ 2 ≤ bumpProfile (63 / 100) :=
    bumpProfile_ge_of_p5 (by norm_num) (by norm_num) (by norm_num) (by dsimp [p5]; norm_num)
  have f10 : ((7353 : ℝ) / 10000) ^ 2 ≤ bumpProfile (7 / 10) :=
    bumpProfile_ge_of_p5 (by norm_num) (by norm_num) (by norm_num) (by dsimp [p5]; norm_num)
  have f11 : ((6274 : ℝ) / 10000) ^ 2 ≤ bumpProfile (77 / 100) :=
    bumpProfile_ge_of_p5 (by norm_num) (by norm_num) (by norm_num) (by dsimp [p5]; norm_num)
  have f12 : ((4641 : ℝ) / 10000) ^ 2 ≤ bumpProfile (21 / 25) :=
    bumpProfile_ge_of_p5 (by norm_num) (by norm_num) (by norm_num) (by dsimp [p5]; norm_num)
  have f85 : ((4342 : ℝ) / 10000) ^ 2 ≤ bumpProfile (85 / 100) :=
    bumpProfile_ge_of_p5 (by norm_num) (by norm_num) (by norm_num) (by dsimp [p5]; norm_num)
  have f89 : ((2915 : ℝ) / 10000) ^ 2 ≤ bumpProfile (89 / 100) :=
    bumpProfile_ge_of_p5 (by norm_num) (by norm_num) (by norm_num) (by dsimp [p5]; norm_num)
  linarith

private lemma zeroChainBumpMass_ge :
    (67 / 400 : ℝ) * Real.exp (-(16 / 25 : ℝ)) ≤ zeroChainBumpMass := by
  rw [zeroChainBumpMass_eq_profile]
  nlinarith [integral_bumpProfile_ge, Real.exp_pos (-(16 / 25 : ℝ))]

/-- Sharp first-derivative bound `Γ_bump'(t) ≤ 6` for all `t : ℝ`. -/
theorem zeroChainGammaBumpDeriv_le_six (t : ℝ) : zeroChainGammaBumpDeriv t ≤ 6 := by
  rw [zeroChainGammaBumpDeriv_def, div_le_iff₀ zeroChainBumpMass_pos]
  exact (zeroChainBumpKernel_le_exp t).trans (by
    nlinarith [zeroChainBumpMass_ge, Real.exp_pos (-(16 / 25 : ℝ))])

/-- Sharp second-derivative bound `|Γ_bump''(t)| ≤ 128` for all `t : ℝ`. -/
theorem abs_zeroChainGammaBumpDeriv2_le (t : ℝ) : |zeroChainGammaBumpDeriv2 t| ≤ 128 := by
  rw [zeroChainGammaBumpDeriv2_def, abs_div, abs_of_pos zeroChainBumpMass_pos,
    div_le_iff₀ zeroChainBumpMass_pos]
  exact (abs_zeroChainBumpKernelDeriv_le t).trans (by
    nlinarith [zeroChainBumpMass_ge, Real.exp_pos (-(16 / 25 : ℝ))])

/-- `Optimization.zeroChainGammaBump` is a `6`-Lipschitz smooth cutoff on `[1 / 4, 1 / 2]`. -/
theorem isSmoothCutoff_zeroChainGammaBump : IsSmoothCutoff 6 zeroChainGammaBump :=
  isSmoothCutoff_of_hasDerivAt (by norm_num) hasDerivAt_zeroChainGammaBump
    (continuous_zeroChainBumpKernel.div_const _) (fun _ ht ↦ zeroChainGammaBump_eq_zero_of_le ht)
    (fun _ ht ↦ zeroChainGammaBump_eq_one_of_ge ht) fun t ↦
      ⟨zeroChainGammaBumpDeriv_nonneg t, zeroChainGammaBumpDeriv_le_six t⟩

end IntegratedBump

/-! ### Smooth tail gates `Θ_{Γ, i}` -/

section TailGates

/-- Euclidean tail norm `S_{Γ, i}(x) = (∑_{j ≥ i} Γ(|x_j|)^2)^{1/2}`. -/
def zeroChainTailNorm (Γ : ℝ → ℝ) {T : ℕ} (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) : ℝ :=
  Real.sqrt (∑ j : Fin T, if i ≤ j then (Γ |x j|) ^ 2 else 0)

/-- Smooth tail gate `Θ_{Γ, i}(x) = Γ (1 - S_{Γ, i}(x))`. -/
def zeroChainTheta (Γ : ℝ → ℝ) {T : ℕ} (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) : ℝ :=
  Γ (1 - zeroChainTailNorm Γ i x)

/-- Integrated-bump tail gate `Θ_i = Θ_{Γ_bump, i}`. -/
def zeroChainThetaBump {T : ℕ} (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) : ℝ :=
  zeroChainTheta zeroChainGammaBump i x

/-- Explicit Euclidean gradient `∇ Θ_{Γ, i}(x)` of `Optimization.zeroChainTheta`. -/
def zeroChainThetaGrad (Γ : ℝ → ℝ) {T : ℕ} (i : Fin T)
    (x : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun j : Fin T ↦
    if i ≤ j then
      -(deriv Γ (1 - zeroChainTailNorm Γ i x) / zeroChainTailNorm Γ i x) *
        (Γ |x j| * Real.sign (x j) * deriv Γ |x j|)
    else 0

theorem zeroChainTailNorm_def (Γ : ℝ → ℝ) {T : ℕ} (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainTailNorm Γ i x = Real.sqrt (∑ j : Fin T, if i ≤ j then (Γ |x j|) ^ 2 else 0) := rfl

theorem zeroChainTheta_def (Γ : ℝ → ℝ) {T : ℕ} (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainTheta Γ i x = Γ (1 - zeroChainTailNorm Γ i x) := rfl

theorem zeroChainThetaBump_def {T : ℕ} (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainThetaBump i x = zeroChainTheta zeroChainGammaBump i x := rfl

theorem zeroChainThetaGrad_def (Γ : ℝ → ℝ) {T : ℕ} (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainThetaGrad Γ i x = WithLp.toLp 2 fun j : Fin T ↦
      if i ≤ j then
        -(deriv Γ (1 - zeroChainTailNorm Γ i x) / zeroChainTailNorm Γ i x) *
          (Γ |x j| * Real.sign (x j) * deriv Γ |x j|)
      else 0 := rfl

@[simp, grind =]
theorem zeroChainThetaGrad_apply (Γ : ℝ → ℝ) {T : ℕ} (i : Fin T)
    (x : EuclideanSpace ℝ (Fin T)) (j : Fin T) :
    zeroChainThetaGrad Γ i x j =
      if i ≤ j then
        -(deriv Γ (1 - zeroChainTailNorm Γ i x) / zeroChainTailNorm Γ i x) *
          (Γ |x j| * Real.sign (x j) * deriv Γ |x j|)
      else 0 := rfl

theorem zeroChainTailNorm_nonneg (Γ : ℝ → ℝ) {T : ℕ} (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) :
    0 ≤ zeroChainTailNorm Γ i x := Real.sqrt_nonneg _

theorem continuous_zeroChainTailNorm {KΓ : ℝ} {Γ : ℝ → ℝ} (hΓ : IsSmoothCutoff KΓ Γ) {T : ℕ}
    (i : Fin T) : Continuous (zeroChainTailNorm Γ i) := by
  have hsum : ∀ s : Finset (Fin T), Continuous fun x : EuclideanSpace ℝ (Fin T) ↦
      ∑ j ∈ s, if i ≤ j then (Γ |x j|) ^ 2 else 0 := by
    classical
    intro s; refine Finset.induction_on s (by simpa using continuous_const) fun a s ha hs ↦ ?_
    simp only [Finset.sum_insert ha]
    refine Continuous.add ?_ hs
    by_cases hia : i ≤ a
    · simp only [hia, ↓reduceIte]
      exact (hΓ.continuous.comp (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) a).continuous))
        |>.pow 2
    · simp only [hia, ↓reduceIte]; exact continuous_const
  exact Real.continuous_sqrt.comp (hsum Finset.univ)

theorem zeroChainTheta_mem_Icc {KΓ : ℝ} {Γ : ℝ → ℝ} (hΓ : IsSmoothCutoff KΓ Γ) {T : ℕ} (i : Fin T)
    (x : EuclideanSpace ℝ (Fin T)) : zeroChainTheta Γ i x ∈ Icc (0 : ℝ) 1 := hΓ.mem_Icc _

theorem zeroChainTailNorm_eq_zero_of_coordProg_quarter_le {KΓ : ℝ} {Γ : ℝ → ℝ}
    (hΓ : IsSmoothCutoff KΓ Γ) {T : ℕ} {i : Fin T} {x : EuclideanSpace ℝ (Fin T)}
    (hi : zeroChainProg (1 / 4) x ≤ i.val) : zeroChainTailNorm Γ i x = 0 := by
  rw [zeroChainTailNorm_def]
  have hsum : (∑ j : Fin T, if i ≤ j then (Γ |x j|) ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij
    · rw [hΓ.eq_zero_of_le (abs_le_of_zeroChainProg_le (hi.trans hij))]; norm_num
    · rfl
  rw [hsum, Real.sqrt_zero]

/-- Whenever `zeroChainProg (1 / 4) x ≤ i.val` (1-indexed `i > prog_{1/4}(x)`), `Θ_{Γ, i}(x) = 1`.
-/
theorem zeroChainTheta_eq_one_of_coordProg_quarter_le {KΓ : ℝ} {Γ : ℝ → ℝ}
    (hΓ : IsSmoothCutoff KΓ Γ) {T : ℕ} {i : Fin T} {x : EuclideanSpace ℝ (Fin T)}
    (hi : zeroChainProg (1 / 4) x ≤ i.val) : zeroChainTheta Γ i x = 1 := by
  rw [zeroChainTheta_def, zeroChainTailNorm_eq_zero_of_coordProg_quarter_le hΓ hi, sub_zero]
  exact hΓ.eq_one_of_ge (by norm_num)

/-- Whenever `∃ j ≥ i, 1 / 2 ≤ |x j|`, the tail norm satisfies `1 ≤ zeroChainTailNorm Γ i x`. -/
theorem one_le_zeroChainTailNorm_of_half_le_abs {KΓ : ℝ} {Γ : ℝ → ℝ} (hΓ : IsSmoothCutoff KΓ Γ)
    {T : ℕ} {i : Fin T} {x : EuclideanSpace ℝ (Fin T)} (h : ∃ j : Fin T, i ≤ j ∧ 1 / 2 ≤ |x j|) :
    1 ≤ zeroChainTailNorm Γ i x := by
  obtain ⟨j₀, hij₀, hxj₀⟩ := h
  rw [zeroChainTailNorm_def]
  refine Real.le_sqrt_of_sq_le ?_
  calc (1 : ℝ) ^ 2 = if i ≤ j₀ then (Γ |x j₀|) ^ 2 else 0 := by
        simp [hij₀, hΓ.eq_one_of_ge hxj₀]
    _ ≤ ∑ j : Fin T, if i ≤ j then (Γ |x j|) ^ 2 else 0 :=
        Finset.single_le_sum (f := fun j : Fin T ↦ if i ≤ j then (Γ |x j|) ^ 2 else 0)
          (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j₀)

/-- Whenever `∃ j ≥ i, 1 / 2 ≤ |x j|`, `zeroChainTheta Γ i x = 0`. -/
theorem zeroChainTheta_eq_zero_of_half_le_abs {KΓ : ℝ} {Γ : ℝ → ℝ} (hΓ : IsSmoothCutoff KΓ Γ)
    {T : ℕ} {i : Fin T} {x : EuclideanSpace ℝ (Fin T)} (h : ∃ j : Fin T, i ≤ j ∧ 1 / 2 ≤ |x j|) :
    zeroChainTheta Γ i x = 0 := by
  rw [zeroChainTheta_def]
  exact hΓ.eq_zero_of_le (by linarith [one_le_zeroChainTailNorm_of_half_le_abs hΓ h])

/-- Whenever `i.val < zeroChainProg (1 / 2) x` (1-indexed `i ≤ prog_{1/2}(x)`), `1 ≤ S_{Γ, i}(x)`.
-/
theorem one_le_zeroChainTailNorm_of_lt_coordProg_half {KΓ : ℝ} {Γ : ℝ → ℝ}
    (hΓ : IsSmoothCutoff KΓ Γ) {T : ℕ} {i : Fin T} {x : EuclideanSpace ℝ (Fin T)}
    (hi : i.val < zeroChainProg (1 / 2) x) : 1 ≤ zeroChainTailNorm Γ i x := by
  obtain ⟨j₀, hj₀_eq, hj₀_gt⟩ := exists_abs_gt_of_zeroChainProg_pos (Nat.zero_le _ |>.trans_lt hi)
  exact one_le_zeroChainTailNorm_of_half_le_abs hΓ ⟨j₀, by change i.val ≤ j₀.val; omega, hj₀_gt.le⟩

/-- Whenever `i.val < zeroChainProg (1 / 2) x` (1-indexed `i ≤ prog_{1/2}(x)`), `Θ_{Γ, i}(x) = 0`.
-/
theorem zeroChainTheta_eq_zero_of_lt_coordProg_half {KΓ : ℝ} {Γ : ℝ → ℝ} (hΓ : IsSmoothCutoff KΓ Γ)
    {T : ℕ} {i : Fin T} {x : EuclideanSpace ℝ (Fin T)} (hi : i.val < zeroChainProg (1 / 2) x) :
    zeroChainTheta Γ i x = 0 := by
  rw [zeroChainTheta_def]
  exact hΓ.eq_zero_of_le (by linarith [one_le_zeroChainTailNorm_of_lt_coordProg_half hΓ hi])

/-- Threshold sandwich inequalities
`1{zeroChainProg (1/4) x ≤ i.val} ≤ Θ_{Γ, i}(x) ≤ 1{zeroChainProg (1/2) x ≤ i.val}`. -/
theorem zeroChainTheta_sandwich {KΓ : ℝ} {Γ : ℝ → ℝ} (hΓ : IsSmoothCutoff KΓ Γ) {T : ℕ} (i : Fin T)
    (x : EuclideanSpace ℝ (Fin T)) :
    (if zeroChainProg (1 / 4) x ≤ i.val then (1 : ℝ) else 0) ≤ zeroChainTheta Γ i x ∧
      zeroChainTheta Γ i x ≤ (if zeroChainProg (1 / 2) x ≤ i.val then (1 : ℝ) else 0) := by
  constructor <;> split_ifs with h
  · rw [zeroChainTheta_eq_one_of_coordProg_quarter_le hΓ h]
  · exact (zeroChainTheta_mem_Icc hΓ i x).1
  · exact (zeroChainTheta_mem_Icc hΓ i x).2
  · rw [zeroChainTheta_eq_zero_of_lt_coordProg_half hΓ (not_le.1 h)]

theorem zeroChainTheta_eventuallyEq_one_of_tailNorm_lt_half {KΓ : ℝ} {Γ : ℝ → ℝ}
    (hΓ : IsSmoothCutoff KΓ Γ) {T : ℕ} {i : Fin T} {x : EuclideanSpace ℝ (Fin T)}
    (h : zeroChainTailNorm Γ i x < 1 / 2) : zeroChainTheta Γ i =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin T) | zeroChainTailNorm Γ i y < 1 / 2} :=
    isOpen_lt (continuous_zeroChainTailNorm hΓ i) continuous_const
  filter_upwards [hopen.mem_nhds h] with y hy
  rw [zeroChainTheta_def]; exact hΓ.eq_one_of_ge (by linarith [hy])

theorem zeroChainTheta_eventuallyEq_zero_of_three_quarters_lt_tailNorm {KΓ : ℝ} {Γ : ℝ → ℝ}
    (hΓ : IsSmoothCutoff KΓ Γ) {T : ℕ} {i : Fin T} {x : EuclideanSpace ℝ (Fin T)}
    (h : 3 / 4 < zeroChainTailNorm Γ i x) : zeroChainTheta Γ i =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin T) | 3 / 4 < zeroChainTailNorm Γ i y} :=
    isOpen_lt continuous_const (continuous_zeroChainTailNorm hΓ i)
  filter_upwards [hopen.mem_nhds h] with y hy
  rw [zeroChainTheta_def]; exact hΓ.eq_zero_of_le (by linarith [hy])

theorem zeroChainThetaGrad_eq_zero_of_tailNorm_lt_half {KΓ : ℝ} {Γ : ℝ → ℝ}
    (hΓ : IsSmoothCutoff KΓ Γ) {T : ℕ} {i : Fin T} {x : EuclideanSpace ℝ (Fin T)}
    (h : zeroChainTailNorm Γ i x < 1 / 2) : zeroChainThetaGrad Γ i x = 0 := by
  ext j; simp only [zeroChainThetaGrad_apply, PiLp.zero_apply]
  rw [hΓ.deriv_eq_zero_of_ge (by linarith)]; simp

theorem zeroChainThetaGrad_eq_zero_of_three_quarters_lt_tailNorm {KΓ : ℝ} {Γ : ℝ → ℝ}
    (hΓ : IsSmoothCutoff KΓ Γ) {T : ℕ} {i : Fin T} {x : EuclideanSpace ℝ (Fin T)}
    (h : 3 / 4 < zeroChainTailNorm Γ i x) : zeroChainThetaGrad Γ i x = 0 := by
  ext j; simp only [zeroChainThetaGrad_apply, PiLp.zero_apply]
  rw [hΓ.deriv_eq_zero_of_le (by linarith)]; simp

theorem zeroChainThetaGrad_eq_zero_of_lt_coordProg_half {KΓ : ℝ} {Γ : ℝ → ℝ}
    (hΓ : IsSmoothCutoff KΓ Γ) {T : ℕ} {i : Fin T} {x : EuclideanSpace ℝ (Fin T)}
    (hi : i.val < zeroChainProg (1 / 2) x) : zeroChainThetaGrad Γ i x = 0 :=
  zeroChainThetaGrad_eq_zero_of_three_quarters_lt_tailNorm hΓ
    (by linarith [one_le_zeroChainTailNorm_of_lt_coordProg_half hΓ hi])

/-- Global Fréchet differentiability of `Optimization.zeroChainTheta` with gradient
`Optimization.zeroChainThetaGrad`. -/
theorem hasFDerivAt_zeroChainTheta {KΓ : ℝ} {Γ : ℝ → ℝ} (hΓ : IsSmoothCutoff KΓ Γ) {T : ℕ}
    (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (zeroChainTheta Γ i) (innerSL ℝ (zeroChainThetaGrad Γ i x)) x := by
  rcases lt_or_ge (zeroChainTailNorm Γ i x) (1 / 2) with hlt | hge
  · rw [zeroChainThetaGrad_eq_zero_of_tailNorm_lt_half hΓ hlt, map_zero]
    exact (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
      (zeroChainTheta_eventuallyEq_one_of_tailNorm_lt_half hΓ hlt)
  · have hS_pos : 0 < zeroChainTailNorm Γ i x := by linarith
    set Q : EuclideanSpace ℝ (Fin T) → ℝ :=
      fun y ↦ ∑ j : Fin T, if i ≤ j then (Γ |y j|) ^ 2 else 0
    have hQ_pos : 0 < Q x := by
      have hsq : zeroChainTailNorm Γ i x ^ 2 = Q x :=
        Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity)
      nlinarith
    have hterm : ∀ j : Fin T, HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin T) ↦ if i ≤ j then (Γ |y j|) ^ 2 else 0)
        (innerSL ℝ (if i ≤ j then
          (2 * Γ |x j| * Real.sign (x j) * deriv Γ |x j|) • EuclideanSpace.single j (1 : ℝ)
          else 0)) x := fun j ↦ by
      by_cases hij : i ≤ j
      · simp only [hij, ↓reduceIte]
        have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) ↦ y j)
            (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.congr_fderiv
            (by ext v; simp [PiLp.inner_apply])
        have hd := ((hasDerivAt_pow 2 (Γ |x j|)).comp (x j)
          (hΓ.hasDerivAt_comp_abs (x j))).comp_hasFDerivAt x hcoord
        exact hd.congr_fderiv (by
          ext v
          simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul,
            Nat.cast_ofNat, Nat.reduceSub, pow_one]
          ring)
      · simp only [hij, ↓reduceIte, map_zero]; exact hasFDerivAt_const (0 : ℝ) x
    have hQ_deriv := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
    have hS_deriv := (Real.hasDerivAt_sqrt hQ_pos.ne').comp_hasFDerivAt x hQ_deriv
    have hθ_deriv := (hΓ.hasDerivAt (1 - zeroChainTailNorm Γ i x)).comp_hasFDerivAt x
      ((hasFDerivAt_const (1 : ℝ) x).sub hS_deriv)
    refine hθ_deriv.congr_fderiv ?_
    ext v
    simp only [zero_sub, smul_apply, neg_apply, FunLike.coe_sum, Finset.sum_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [PiLp.inner_apply, mul_neg, ← neg_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, zeroChainThetaGrad_apply]
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte, real_inner_smul_left]
      have hsingle : ⟪EuclideanSpace.single j (1 : ℝ), v⟫ = v j := by
        rw [real_inner_comm]; simp [PiLp.inner_apply]
      rw [hsingle, show Real.sqrt (Q x) = zeroChainTailNorm Γ i x from rfl]
      field_simp [hS_pos.ne']
    · simp only [hij, ↓reduceIte, inner_zero_left, mul_zero]

/-- Global Euclidean gradient norm bound `‖∇ Θ_{Γ, i}(x)‖ ≤ KΓ ^ 2`. -/
theorem norm_zeroChainThetaGrad_le {KΓ : ℝ} {Γ : ℝ → ℝ} (hΓ : IsSmoothCutoff KΓ Γ) {T : ℕ}
    (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) : ‖zeroChainThetaGrad Γ i x‖ ≤ KΓ ^ 2 := by
  rcases eq_or_lt_of_le (zeroChainTailNorm_nonneg Γ i x) with hS0 | hS_pos
  · rw [zeroChainThetaGrad_eq_zero_of_tailNorm_lt_half hΓ (by linarith), norm_zero]
    exact sq_nonneg KΓ
  · set S : ℝ := zeroChainTailNorm Γ i x
    set d : ℝ := deriv Γ (1 - S)
    have hsum_sq : (∑ j : Fin T, if i ≤ j then (Γ |x j|) ^ 2 else 0) = S ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity)).symm
    have hnorm_sq : ‖zeroChainThetaGrad Γ i x‖ ^ 2 ≤ (KΓ ^ 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ j : Fin T, (zeroChainThetaGrad Γ i x j) ^ 2
        _ = (d / S) ^ 2 * ∑ j : Fin T,
              if i ≤ j then (Γ |x j|) ^ 2 * (Real.sign (x j) * deriv Γ |x j|) ^ 2 else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [zeroChainThetaGrad_apply]; split_ifs <;> ring
        _ ≤ (d / S) ^ 2 * ∑ j : Fin T, if i ≤ j then (Γ |x j|) ^ 2 * KΓ ^ 2 else 0 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (sq_nonneg _)
            split_ifs
            · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have := pow_le_pow_left₀ (abs_nonneg _) (hΓ.abs_deriv_comp_abs_le (x j)) 2
              rwa [sq_abs] at this
            · exact le_rfl
        _ = (d / S) ^ 2 * (KΓ ^ 2 * S ^ 2) := by
            congr 1; rw [← hsum_sq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        _ = d ^ 2 * KΓ ^ 2 := by field_simp [hS_pos.ne']
        _ ≤ KΓ ^ 2 * KΓ ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (hΓ.deriv_nonneg _) (hΓ.deriv_le _) 2) (sq_nonneg KΓ)
        _ = (KΓ ^ 2) ^ 2 := by ring
    nlinarith [norm_nonneg (zeroChainThetaGrad Γ i x), sq_nonneg KΓ]

/-- Specialized gradient norm bound `‖∇ Θ_i(x)‖ ≤ 36` for `zeroChainGammaBump`. -/
theorem norm_zeroChainThetaGrad_bump_le {T : ℕ} (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) :
    ‖zeroChainThetaGrad zeroChainGammaBump i x‖ ≤ 36 := by
  have := norm_zeroChainThetaGrad_le isSmoothCutoff_zeroChainGammaBump i x
  norm_num at this; exact this

end TailGates

/-! ### Bernoulli measure, gating perturbation `h_T`, and smoothed estimator `ḡ_T` -/

section SmoothedEstimator

/-- Absolute variance constant `ς = 23` for `Optimization.zeroChainSmoothedGrad`. -/
def zeroChainVarsigma : ℝ := 23

theorem zeroChainVarsigma_def : zeroChainVarsigma = 23 := rfl

/-- Absolute mean-squared smoothness constant `ℓ̄₁ = 328` for `zeroChainSmoothedGrad`. -/
def zeroChainEll1Bar : ℝ := 328

theorem zeroChainEll1Bar_def : zeroChainEll1Bar = 328 := rfl

/-- The `Bernoulli(p)` probability measure `(1 - p) δ₀ + p δ₁` on `ℝ`. -/
def zeroChainBernoulliMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac (1 : ℝ)

theorem zeroChainBernoulliMeasure_def (p : ℝ) :
    zeroChainBernoulliMeasure p =
      ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal p • Measure.dirac (1 : ℝ) := rfl

theorem isProbabilityMeasure_zeroChainBernoulliMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (zeroChainBernoulliMeasure p) :=
  ⟨by simp [zeroChainBernoulliMeasure_def, ← ENNReal.ofReal_add (sub_nonneg.2 hp1) hp0]⟩

theorem memLp_zeroChainBernoulliMeasure {E : Type*} [NormedAddCommGroup E] {p : ℝ} (q : ℝ≥0∞)
    (f : ℝ → E) : MemLp f q (zeroChainBernoulliMeasure p) := by
  have hdir : ∀ a : ℝ, MemLp f q (Measure.dirac a) := fun a ↦
    (memLp_const (f a)).ae_eq (ae_eq_dirac f).symm
  rw [zeroChainBernoulliMeasure_def]
  exact ((hdir 0).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((hdir 1).smul_measure ENNReal.ofReal_ne_top)

theorem integrable_zeroChainBernoulliMeasure {E : Type*} [NormedAddCommGroup E] {p : ℝ}
    (f : ℝ → E) : Integrable f (zeroChainBernoulliMeasure p) :=
  (memLp_one_iff_integrable).1 (memLp_zeroChainBernoulliMeasure 1 f)

/-- Exact expectation formula under `zeroChainBernoulliMeasure p`. -/
theorem integral_zeroChainBernoulliMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → E) :
    ∫ z, f z ∂zeroChainBernoulliMeasure p = (1 - p) • f 0 + p • f 1 := by
  have hdir : ∀ a : ℝ, Integrable f (Measure.dirac a) := fun a ↦
    (memLp_one_iff_integrable).1 ((memLp_const (f a)).ae_eq (ae_eq_dirac f).symm)
  rw [zeroChainBernoulliMeasure_def,
    integral_add_measure ((hdir 0).smul_measure ENNReal.ofReal_ne_top)
      ((hdir 1).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.2 hp1), ENNReal.toReal_ofReal hp0]

theorem integral_div_sub_one_zeroChainBernoulliMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∫ z, (z / p - 1) ∂zeroChainBernoulliMeasure p = 0 := by
  rw [integral_zeroChainBernoulliMeasure hp0.le hp1]; simp only [smul_eq_mul]
  field_simp [hp0.ne']; ring

theorem integral_div_sub_one_sq_zeroChainBernoulliMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∫ z, (z / p - 1) ^ 2 ∂zeroChainBernoulliMeasure p = (1 - p) / p := by
  rw [integral_zeroChainBernoulliMeasure hp0.le hp1]; simp only [smul_eq_mul]
  field_simp [hp0.ne']; ring

/-- Smooth gating perturbation field `h_T(x)` with coordinates `h_{T, i}(x) = ∇_i F_T(x) Θ_i(x)`. -/
def zeroChainGatePerturb (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun i : Fin T ↦ zeroChainGrad T x i * zeroChainThetaBump i x

theorem zeroChainGatePerturb_def (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainGatePerturb T x =
      WithLp.toLp 2 fun i : Fin T ↦ zeroChainGrad T x i * zeroChainThetaBump i x := rfl

@[simp, grind =]
theorem zeroChainGatePerturb_apply (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    zeroChainGatePerturb T x i = zeroChainGrad T x i * zeroChainThetaBump i x := rfl

/-- Mean-squared smooth Bernoulli-`p` gradient estimator
`ḡ_T(x, z) = ∇ F_T(x) + (z / p - 1) • h_T(x)`. -/
def zeroChainSmoothedGrad (T : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin T)) (z : ℝ) :
    EuclideanSpace ℝ (Fin T) :=
  zeroChainGrad T x + (z / p - 1) • zeroChainGatePerturb T x

theorem zeroChainSmoothedGrad_def (T : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin T)) (z : ℝ) :
    zeroChainSmoothedGrad T p x z =
      zeroChainGrad T x + (z / p - 1) • zeroChainGatePerturb T x := rfl

@[simp, grind =]
theorem zeroChainSmoothedGrad_apply (T : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin T)) (z : ℝ)
    (i : Fin T) :
    zeroChainSmoothedGrad T p x z i =
      zeroChainGrad T x i * (1 + zeroChainThetaBump i x * (z / p - 1)) := by
  simp only [zeroChainSmoothedGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    zeroChainGatePerturb_apply]
  ring

/-- Single-coordinate localization: `h_{T, i}(x) = 0` for all `i.val ≠ zeroChainProg (1 / 2) x`
(1-indexed `i ≠ prog_{1/2}(x) + 1`). -/
theorem zeroChainGatePerturb_eq_zero_of_ne {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (hi : i.val ≠ zeroChainProg (1 / 2) x) : zeroChainGatePerturb T x i = 0 := by
  rw [zeroChainGatePerturb_apply]
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · rw [zeroChainThetaBump_def,
      zeroChainTheta_eq_zero_of_lt_coordProg_half isSmoothCutoff_zeroChainGammaBump hlt, mul_zero]
  · rw [zeroChainGrad_eq_zero_of_coordProg_half_lt (Nat.succ_le_of_lt hgt), zero_mul]

private lemma exp_three_halves_lt_nine_halves : Real.exp (3 / 2) < 9 / 2 := by
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hsq : Real.exp (3 / 2) ^ 2 < (9 / 2 : ℝ) ^ 2 := by
    rw [← Real.exp_natCast_mul, show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) * (1 : ℝ) by push_cast; ring,
      Real.exp_natCast_mul]
    linarith [pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide : 3 ≠ 0)]
  nlinarith [Real.exp_pos (3 / 2)]

/-- Uniform Euclidean norm bound `‖h_T(x)‖ ≤ exp (3 / 2)`. -/
theorem norm_zeroChainGatePerturb_le (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    ‖zeroChainGatePerturb T x‖ ≤ Real.exp (3 / 2) := by
  have hsq : ‖zeroChainGatePerturb T x‖ ^ 2 ≤ Real.exp (3 / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    by_cases hk : zeroChainProg (1 / 2) x < T
    · set i₀ : Fin T := ⟨zeroChainProg (1 / 2) x, hk⟩
      have hsingle : ∑ i : Fin T, (zeroChainGatePerturb T x i) ^ 2 =
          (zeroChainGatePerturb T x i₀) ^ 2 := by
        refine Finset.sum_eq_single i₀ (fun i _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
        rw [zeroChainGatePerturb_eq_zero_of_ne (fun heq ↦ hne (Fin.ext heq))]; norm_num
      rw [hsingle, ← sq_abs, zeroChainGatePerturb_apply, abs_mul]
      have hg := abs_zeroChainGrad_le_of_abs_le_half
        (abs_le_of_zeroChainProg_le (i := i₀) (le_refl (zeroChainProg (1 / 2) x)))
      have hθ := zeroChainTheta_mem_Icc isSmoothCutoff_zeroChainGammaBump i₀ x
      have hprod : |zeroChainGrad T x i₀| * |zeroChainThetaBump i₀ x| ≤ Real.exp (3 / 2) := by
        rw [zeroChainThetaBump_def, abs_of_nonneg hθ.1]
        exact (mul_le_mul hg hθ.2 hθ.1 (Real.exp_pos _).le).trans_eq (mul_one _)
      exact pow_le_pow_left₀ (by positivity) hprod 2
    · rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [zeroChainGatePerturb_eq_zero_of_ne (by omega)]; norm_num]
      positivity
  nlinarith [norm_nonneg (zeroChainGatePerturb T x), Real.exp_pos (3 / 2)]

/-- Strict variance-constant bound `‖h_T(x)‖ < 23`. -/
theorem norm_zeroChainGatePerturb_lt_varsigma (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    ‖zeroChainGatePerturb T x‖ < zeroChainVarsigma := by
  rw [zeroChainVarsigma_def]; linarith [norm_zeroChainGatePerturb_le T x,
    exp_three_halves_lt_nine_halves]

/-- Global `170`-Lipschitz continuity of the gating perturbation field `h_T`. -/
theorem norm_zeroChainGatePerturb_sub_le (T : ℕ) (x y : EuclideanSpace ℝ (Fin T)) :
    ‖zeroChainGatePerturb T x - zeroChainGatePerturb T y‖ ≤ 170 * ‖x - y‖ := by
  let row : EuclideanSpace ℝ (Fin T) → Fin T → EuclideanSpace ℝ (Fin T) := fun z i ↦
    zeroChainThetaBump i z • zeroChainHessRow T z i +
      zeroChainGrad T z i • zeroChainThetaGrad zeroChainGammaBump i z
  let L : EuclideanSpace ℝ (Fin T) →
      EuclideanSpace ℝ (Fin T) →L[ℝ] EuclideanSpace ℝ (Fin T) := fun z ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin T ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin T ↦ innerSL ℝ (row z i))
  have hfderiv : ∀ z : EuclideanSpace ℝ (Fin T), HasFDerivAt (zeroChainGatePerturb T) (L z) z := by
    intro z
    have hcoord : ∀ i : Fin T,
        HasFDerivAt (fun w : EuclideanSpace ℝ (Fin T) ↦ zeroChainGatePerturb T w i)
          (innerSL ℝ (row z i)) z := fun i ↦
      ((hasFDerivAt_zeroChainGrad_coord T z i).fun_mul
        (hasFDerivAt_zeroChainTheta isSmoothCutoff_zeroChainGammaBump i z)).congr_fderiv
        (by ext v; simp [row, zeroChainThetaBump_def]; ring)
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin T ↦ ℝ)).symm.hasFDerivAt).comp z
      (hasFDerivAt_pi.2 hcoord)
  have hrow_zero : ∀ (z : EuclideanSpace ℝ (Fin T)) (i : Fin T),
      i.val ≠ zeroChainProg (1 / 2) z → row z i = 0 := fun z i hi ↦ by
    dsimp only [row]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rw [zeroChainThetaBump_def,
        zeroChainTheta_eq_zero_of_lt_coordProg_half isSmoothCutoff_zeroChainGammaBump hlt,
        zeroChainThetaGrad_eq_zero_of_lt_coordProg_half isSmoothCutoff_zeroChainGammaBump hlt,
        zero_smul, smul_zero, add_zero]
    · rw [zeroChainHessRow_eq_zero_of_coordProg_half_lt (Nat.succ_le_of_lt hgt),
        zeroChainGrad_eq_zero_of_coordProg_half_lt (Nat.succ_le_of_lt hgt),
        smul_zero, zero_smul, add_zero]
  have hrow_le : ∀ (z : EuclideanSpace ℝ (Fin T)) (i : Fin T),
      i.val = zeroChainProg (1 / 2) z → ‖row z i‖ ≤ 170 := fun z i hi ↦ by
    have hzi : |z i| ≤ 1 / 2 := abs_le_of_zeroChainProg_le hi.symm.le
    have hθ := zeroChainTheta_mem_Icc isSmoothCutoff_zeroChainGammaBump i z
    have hh := norm_zeroChainHessRow_le_of_abs_le_half hzi
    have hg := (abs_zeroChainGrad_le_of_abs_le_half hzi).trans exp_three_halves_lt_nine_halves.le
    have hθg := norm_zeroChainThetaGrad_bump_le i z
    calc ‖row z i‖
      _ ≤ ‖zeroChainThetaBump i z • zeroChainHessRow T z i‖ +
            ‖zeroChainGrad T z i • zeroChainThetaGrad zeroChainGammaBump i z‖ := norm_add_le _ _
      _ = |zeroChainThetaBump i z| * ‖zeroChainHessRow T z i‖ +
            |zeroChainGrad T z i| * ‖zeroChainThetaGrad zeroChainGammaBump i z‖ := by
          simp [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (79 / 10) + (9 / 2) * 36 := by
          rw [zeroChainThetaBump_def, abs_of_nonneg hθ.1]
          exact add_le_add (mul_le_mul hθ.2 hh (norm_nonneg _) zero_le_one)
            (mul_le_mul hg hθg (norm_nonneg _) (by norm_num))
      _ ≤ 170 := by norm_num
  have hop : ∀ z : EuclideanSpace ℝ (Fin T), ‖L z‖ ≤ 170 := fun z ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hsq : ‖L z v‖ ^ 2 ≤ (170 * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hcoord : ∀ i : Fin T, (L z v) i = ⟪row z i, v⟫ := fun _ ↦ rfl
      simp only [hcoord]
      by_cases hk : zeroChainProg (1 / 2) z < T
      · set i₀ : Fin T := ⟨zeroChainProg (1 / 2) z, hk⟩
        have hsingle : ∑ i : Fin T, ⟪row z i, v⟫ ^ 2 = ⟪row z i₀, v⟫ ^ 2 := by
          refine Finset.sum_eq_single i₀ (fun i _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
          rw [hrow_zero z i (fun heq ↦ hne (Fin.ext heq)), inner_zero_left]; norm_num
        rw [hsingle, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hrow_le z i₀ rfl) (norm_nonneg v))) 2
      · rw [Finset.sum_eq_zero fun i _ ↦ by
          rw [hrow_zero z i (by omega), inner_zero_left]; norm_num]
        positivity
    nlinarith [norm_nonneg (L z v), norm_nonneg v]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hfderiv z).hasFDerivWithinAt) (fun z _ ↦ hop z) convex_univ
    (mem_univ y) (mem_univ x)

theorem continuous_zeroChainGatePerturb (T : ℕ) : Continuous (zeroChainGatePerturb T) :=
  (LipschitzWith.of_dist_le_mul (K := (170 : NNReal)) fun x y ↦ by
    simpa [dist_eq_norm] using norm_zeroChainGatePerturb_sub_le T x y).continuous

/-- Joint continuity of `(x, z) ↦ zeroChainSmoothedGrad T p x z`. -/
theorem continuous_zeroChainSmoothedGrad (T : ℕ) (p : ℝ) :
    Continuous (Function.uncurry (zeroChainSmoothedGrad T p)) :=
  ((hasLipschitzGrad_zeroChainFn T).continuous_grad.comp continuous_fst).add
    (((continuous_snd.div_const p).sub continuous_const).smul
      ((continuous_zeroChainGatePerturb T).comp continuous_fst))

/-- Joint strong measurability of `(x, z) ↦ zeroChainSmoothedGrad T p x z`. -/
theorem stronglyMeasurable_zeroChainSmoothedGrad (T : ℕ) (p : ℝ) :
    StronglyMeasurable (Function.uncurry (zeroChainSmoothedGrad T p)) :=
  (continuous_zeroChainSmoothedGrad T p).stronglyMeasurable

/-- Square-integrability `MemLp (zeroChainSmoothedGrad T p x) 2 (zeroChainBernoulliMeasure p)`. -/
theorem memLp_two_zeroChainSmoothedGrad (T : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin T)) :
    MemLp (zeroChainSmoothedGrad T p x) 2 (zeroChainBernoulliMeasure p) :=
  memLp_zeroChainBernoulliMeasure 2 (zeroChainSmoothedGrad T p x)

/-- **Unbiasedness:** for `p ∈ (0, 1]`, `∫ z, ḡ_T(x, z) ∂μ_p = ∇ F_T(x)`. -/
theorem integral_zeroChainSmoothedGrad (T : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (x : EuclideanSpace ℝ (Fin T)) :
    ∫ z, zeroChainSmoothedGrad T p x z ∂zeroChainBernoulliMeasure p = zeroChainGrad T x := by
  rw [integral_zeroChainBernoulliMeasure hp0.le hp1]; ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zeroChainSmoothedGrad_apply]
  field_simp [hp0.ne']; ring

/-- **Probability-`p` zero-chain:** for `0 < p`, `zeroChainSmoothedGrad T p` is a
probability-`p` zero-chain under `zeroChainBernoulliMeasure p`. -/
theorem isFirstOrderProbZeroChain_zeroChainSmoothedGrad (T : ℕ) {p : ℝ} (hp0 : 0 < p) :
    IsFirstOrderProbZeroChain p (zeroChainBernoulliMeasure p) (zeroChainSmoothedGrad T p) := by
  rw [isFirstOrderProbZeroChain_iff]
  refine ⟨hp0.le, fun x ↦ ⟨?_, ?_⟩⟩
  · set A : Set ℝ :=
    {z | zeroChainProg 0 (zeroChainSmoothedGrad T p x z) = zeroChainProg (1 / 4) x + 1}
    have h0_notMem : (0 : ℝ) ∉ A := by
      intro hmem
      have hprog : zeroChainProg 0 (zeroChainSmoothedGrad T p x 0) ≤ zeroChainProg (1 / 4) x := by
        rw [zeroChainProg_def]; refine Finset.max'_le _ _ _ fun k hk ↦ ?_
        rcases Finset.mem_insert.1 hk with rfl | hk'
        · exact Nat.zero_le _
        · rcases Finset.mem_image.1 hk' with ⟨i, hi, rfl⟩
          have hpos : 0 < |zeroChainSmoothedGrad T p x 0 i| := (Finset.mem_filter.1 hi).2
          by_contra hlt
          have hθ := zeroChainTheta_eq_one_of_coordProg_quarter_le
            isSmoothCutoff_zeroChainGammaBump (show zeroChainProg (1 / 4) x ≤ i.val by omega)
          rw [zeroChainSmoothedGrad_apply, zeroChainThetaBump_def, hθ, zero_div] at hpos
          norm_num at hpos
      change zeroChainProg 0 (zeroChainSmoothedGrad T p x 0) = zeroChainProg (1 / 4) x + 1 at hmem
      omega
    have hsub : A ⊆ ({0} : Set ℝ)ᶜ := fun z hz h0 ↦ h0_notMem (Set.mem_singleton_iff.1 h0 ▸ hz)
    calc zeroChainBernoulliMeasure p A
      _ ≤ zeroChainBernoulliMeasure p ({0} : Set ℝ)ᶜ := measure_mono hsub
      _ = ENNReal.ofReal p := by
          rw [zeroChainBernoulliMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
            FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
            Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton 0).compl,
            Measure.dirac_apply' (1 : ℝ) (measurableSet_singleton 0).compl]
          simp
  · have hempty : {z : ℝ | zeroChainProg (1 / 4) x + 1 <
        zeroChainProg 0 (zeroChainSmoothedGrad T p x z)} = ∅ := by
      ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have hsupp : Function.support (zeroChainSmoothedGrad T p x z : Fin T → ℝ) ⊆
          Function.support (zeroChainGrad T x : Fin T → ℝ) := fun i hi ↦ by
        simp only [Function.mem_support, zeroChainSmoothedGrad_apply] at hi ⊢
        exact left_ne_zero_of_mul hi
      exact (zeroChainProg_zero_le_of_support_subset hsupp).trans
        ((coordProg_zeroChainGrad_le T x).trans
          (Nat.add_le_add_right (zeroChainProg_antitone x (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)) 1))
    rw [hempty, measure_empty]

/-- **Bounded variance:** for `p ∈ (0, 1]`,
`∫ z, ‖ḡ_T(x, z) - ∇ F_T(x)‖ ^ 2 ∂μ_p ≤ 23 ^ 2 * ((1 - p) / p)`. -/
theorem integral_norm_zeroChainSmoothedGrad_sub_sq_le (T : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (x : EuclideanSpace ℝ (Fin T)) :
    ∫ z, ‖zeroChainSmoothedGrad T p x z - zeroChainGrad T x‖ ^ 2 ∂zeroChainBernoulliMeasure p ≤
      zeroChainVarsigma ^ 2 * ((1 - p) / p) := by
  have hfun : (fun z : ℝ ↦ ‖zeroChainSmoothedGrad T p x z - zeroChainGrad T x‖ ^ 2) =
      fun z : ℝ ↦ (z / p - 1) ^ 2 * ‖zeroChainGatePerturb T x‖ ^ 2 := by
    ext z; rw [zeroChainSmoothedGrad_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  rw [hfun, integral_mul_const, integral_div_sub_one_sq_zeroChainBernoulliMeasure hp0 hp1, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_zeroChainGatePerturb_lt_varsigma T x).le 2)
    (div_nonneg (sub_nonneg.2 hp1) hp0.le)

/-- **Mean-squared smoothness:** for `p ∈ (0, 1]`,
`∫ z, ‖ḡ_T(x, z) - ḡ_T(y, z)‖ ^ 2 ∂μ_p ≤ (328 ^ 2 / p) * ‖x - y‖ ^ 2`. -/
theorem integral_norm_zeroChainSmoothedGrad_sub_grad_sq_le (T : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (x y : EuclideanSpace ℝ (Fin T)) :
    ∫ z, ‖zeroChainSmoothedGrad T p x z - zeroChainSmoothedGrad T p y z‖ ^ 2
        ∂zeroChainBernoulliMeasure p ≤
      (zeroChainEll1Bar ^ 2 / p) * ‖x - y‖ ^ 2 := by
  set u := zeroChainGrad T x - zeroChainGrad T y
  set v := zeroChainGatePerturb T x - zeroChainGatePerturb T y
  have hsub : ∀ z : ℝ, zeroChainSmoothedGrad T p x z - zeroChainSmoothedGrad T p y z =
      u + (z / p - 1) • v := fun z ↦ by
    simp only [zeroChainSmoothedGrad_def, u, v, smul_sub]; abel
  have hexact : ∫ z, ‖zeroChainSmoothedGrad T p x z - zeroChainSmoothedGrad T p y z‖ ^ 2
      ∂zeroChainBernoulliMeasure p = ‖u‖ ^ 2 + ((1 - p) / p) * ‖v‖ ^ 2 := by
    rw [integral_zeroChainBernoulliMeasure hp0.le hp1]
    simp only [hsub, smul_eq_mul, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      real_inner_smul_right, mul_pow, sq_abs]
    field_simp [hp0.ne']; ring
  rw [hexact, zeroChainEll1Bar_def]
  have hu : ‖u‖ ^ 2 ≤ 152 ^ 2 * ‖x - y‖ ^ 2 := by
    have h1 := (hasLipschitzGrad_zeroChainFn T).lipschitz x y
    rw [zeroChainEll1_def] at h1
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg u) h1 2
  have hv : ‖v‖ ^ 2 ≤ 170 ^ 2 * ‖x - y‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg v)
      (norm_zeroChainGatePerturb_sub_le T x y) 2
  have h1p : (1 : ℝ) ≤ 1 / p := (one_le_div hp0).2 hp1
  have h1mp : (1 - p) / p ≤ 1 / p := div_le_div_of_nonneg_right (by linarith) hp0.le
  calc ‖u‖ ^ 2 + ((1 - p) / p) * ‖v‖ ^ 2
    _ ≤ (1 / p) * (152 ^ 2 * ‖x - y‖ ^ 2) + (1 / p) * (170 ^ 2 * ‖x - y‖ ^ 2) :=
        add_le_add ((le_mul_of_one_le_left (sq_nonneg _) h1p).trans
            (mul_le_mul_of_nonneg_left hu (by positivity)))
          (mul_le_mul h1mp hv (sq_nonneg _) (by positivity))
    _ = ((152 ^ 2 + 170 ^ 2) / p) * ‖x - y‖ ^ 2 := by ring
    _ ≤ (328 ^ 2 / p) * ‖x - y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) hp0.le) (sq_nonneg _)

end SmoothedEstimator

end Optimization

end
