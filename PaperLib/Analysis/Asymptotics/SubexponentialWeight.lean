/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Lag Subexponential Weights and Exponential Convolutions

This module develops finite-lag subexponential weight functions $\gamma : [0, \infty) \to
(0, \infty)$ characterized by continuity on $[0, \infty)$, strict positivity on $[0, \infty)$,
and $\gamma(t - \theta) / \gamma(t) \to 1$ as $t \to +\infty$ for every lag $\theta > 0$:

1. **Definition, slow-variation lift, and uniform convergence**
   (`Asymptotics.IsFiniteLagSubexponential`): Karamata's Uniform Convergence Theorem lifts
   $\rho(t) = \gamma(\log t)$ ($t \ge 1$) to uniform convergence
   $\gamma(t \pm \theta) / \gamma(t) \to 1$ over compact lag intervals $\theta \in [0, \Theta]$.
2. **$C^1$ moving-average smoothing and logarithmic growth control**
   (`Asymptotics.movingAverageWeight`):
   $\Gamma_\delta(t) = \delta^{-1} \int_t^{t+\delta} \gamma(s)\,ds$ is strictly positive and
   continuously differentiable on $[0, \infty)$ (hence $(0, \infty)$) with right derivative at $0$,
   $\Gamma_\delta \sim \gamma$, and $\Gamma_\delta'(t) / \Gamma_\delta(t) \to 0$, yielding
   $\log \gamma(t) / t \to 0$ and exponential dominance.
3. **Exponential convolution asymptotics**: for $\alpha > 0$,
   $\int_0^t e^{-\alpha(t-s)} \gamma(s)\,ds \sim \alpha^{-1} \gamma(t)$, together with vector-valued
   $o(\gamma)$ and $O(\gamma)$ exponential convolution preservation.
4. **Closure properties and examples**: positive constants, sums, positive scalars, products,
   reciprocals, quotients, real powers, maxima, minima, asymptotic equivalences, slowly varying
   weights, stretched exponentials $A e^{B t^\alpha}$ ($0 < \alpha < 1$), antiderivatives,
   integrable tail integrals $\int_t^\infty \gamma(s)\,ds$, and exponential non-examples.

## Main declarations

- `Asymptotics.IsFiniteLagSubexponential`, `Asymptotics.isFiniteLagSubexponential_def`,
  `Asymptotics.isFiniteLagSubexponential_iff`,
  `Asymptotics.IsFiniteLagSubexponential.measurable_comp_log`,
  `Asymptotics.IsFiniteLagSubexponential.isSlowlyVarying_comp_log`,
  `Asymptotics.IsFiniteLagSubexponential.tendstoUniformlyOn_div_sub`,
  `Asymptotics.IsFiniteLagSubexponential.tendstoUniformlyOn_div_add`.
- `Asymptotics.movingAverageWeight`, `Asymptotics.movingAverageWeight_def`,
  `Asymptotics.IsFiniteLagSubexponential.contDiffOn_movingAverageWeight`,
  `Asymptotics.IsFiniteLagSubexponential.hasDerivWithinAt_movingAverageWeight`,
  `Asymptotics.IsFiniteLagSubexponential.hasDerivAt_movingAverageWeight`,
  `Asymptotics.IsFiniteLagSubexponential.isEquivalent_movingAverageWeight`,
  `Asymptotics.IsFiniteLagSubexponential.isFiniteLagSubexponential_movingAverageWeight`,
  `Asymptotics.IsFiniteLagSubexponential.tendsto_deriv_div_movingAverageWeight`,
  `Asymptotics.IsFiniteLagSubexponential.tendsto_log_div_atTop`.
- `Asymptotics.IsFiniteLagSubexponential.tendsto_integral_exp_sub_div`,
  `Asymptotics.IsFiniteLagSubexponential.isEquivalent_integral_exp_sub`,
  `Asymptotics.IsFiniteLagSubexponential.isLittleO_integral_exp_sub`,
  `Asymptotics.IsFiniteLagSubexponential.isBigO_atTop_integral_exp_sub`,
  `Asymptotics.IsFiniteLagSubexponential.isBigO_integral_exp_sub`.
- `Asymptotics.IsFiniteLagSubexponential.of_isSlowlyVarying`,
  `Asymptotics.isFiniteLagSubexponential_exp_rpow`,
  `Asymptotics.IsFiniteLagSubexponential.add`, `Asymptotics.IsFiniteLagSubexponential.mul`,
  `Asymptotics.IsFiniteLagSubexponential.inv`, `Asymptotics.IsFiniteLagSubexponential.max`,
  `Asymptotics.IsFiniteLagSubexponential.min`,
  `Asymptotics.IsFiniteLagSubexponential.isFiniteLagSubexponential_const_add_integral`,
  `Asymptotics.IsFiniteLagSubexponential.tailIntegral`,
  `Asymptotics.not_isFiniteLagSubexponential_exp`.

## References

* John A. D. Appleby, Emmet Lawless, *Weighted $L_\infty$ Asymptotic Characterisation of
  Perturbed Autonomous Linear Ordinary and Stochastic Differential Equations: Part I -- ODEs*,
  arXiv:2410.16421 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Definition, Slow-Variation Lift, and Uniform Convergence -/

/-- A weight function $\gamma : \mathbb{R} \to \mathbb{R}$ is **finite-lag subexponential** if it
is continuous on $[0, \infty)$, strictly positive on $[0, \infty)$, and satisfies
$\lim_{t \to +\infty} \gamma(t - \theta) / \gamma(t) = 1$ for every lag $\theta > 0$. -/
@[expose]
def IsFiniteLagSubexponential (γ : ℝ → ℝ) : Prop :=
  ContinuousOn γ (Ici 0) ∧ (∀ t ≥ 0, 0 < γ t) ∧
    ∀ θ > 0, Tendsto (fun t ↦ γ (t - θ) / γ t) atTop (𝓝 1)

/-- Definitional unfolding of `Asymptotics.IsFiniteLagSubexponential`. -/
lemma isFiniteLagSubexponential_def (γ : ℝ → ℝ) :
    IsFiniteLagSubexponential γ =
      (ContinuousOn γ (Ici 0) ∧ (∀ t ≥ 0, 0 < γ t) ∧
        ∀ θ > 0, Tendsto (fun t ↦ γ (t - θ) / γ t) atTop (𝓝 1)) := rfl

/-- Characterization of `Asymptotics.IsFiniteLagSubexponential`. -/
lemma isFiniteLagSubexponential_iff {γ : ℝ → ℝ} :
    IsFiniteLagSubexponential γ ↔
      ContinuousOn γ (Ici 0) ∧ (∀ t ≥ 0, 0 < γ t) ∧
        ∀ θ > 0, Tendsto (fun t ↦ γ (t - θ) / γ t) atTop (𝓝 1) := Iff.rfl

/-- Moving-average smoothing $\Gamma_\delta(t) = \delta^{-1} \int_t^{t + \delta} \gamma(s)\,ds$. -/
@[expose]
noncomputable def movingAverageWeight (δ : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  δ⁻¹ * ∫ s in t..(t + δ), γ s

/-- Definitional unfolding of `Asymptotics.movingAverageWeight`. -/
lemma movingAverageWeight_def (δ : ℝ) (γ : ℝ → ℝ) (t : ℝ) :
    movingAverageWeight δ γ t = δ⁻¹ * ∫ s in t..(t + δ), γ s := rfl

/-- Evaluation of `Asymptotics.movingAverageWeight` on a constant function when $\delta \ne 0$. -/
@[simp]
lemma movingAverageWeight_const {δ : ℝ} (hδ : δ ≠ 0) (c t : ℝ) :
    movingAverageWeight δ (fun _ ↦ c) t = c := by
  simp [movingAverageWeight_def, hδ]

namespace IsFiniteLagSubexponential

section Core

variable {γ : ℝ → ℝ} (hγ : IsFiniteLagSubexponential γ)
include hγ

/-- Continuity on $[0, \infty)$ for a finite-lag subexponential weight. -/
lemma continuousOn : ContinuousOn γ (Ici 0) := hγ.1

/-- Strict positivity on $[0, \infty)$ for a finite-lag subexponential weight. -/
lemma pos {t : ℝ} (ht : 0 ≤ t) : 0 < γ t := hγ.2.1 t ht

/-- Non-vanishing on $[0, \infty)$ for a finite-lag subexponential weight. -/
lemma ne_zero {t : ℝ} (ht : 0 ≤ t) : γ t ≠ 0 := (hγ.pos ht).ne'

/-- Eventual strict positivity of $\gamma$ as $t \to +\infty$. -/
lemma eventually_pos : ∀ᶠ t in atTop, 0 < γ t :=
  (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hγ.pos ht

/-- Interval integrability of $\gamma$ on $[a, b]$ whenever $0 \le a$ and $0 \le b$. -/
lemma intervalIntegrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable γ volume a b := by
  refine (hγ.continuousOn.mono ?_).intervalIntegrable
  exact fun _ hs ↦ (le_min ha hb).trans hs.1

private lemma continuousOn_integral_Ici :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, γ s) (Ici 0) := by
  have h0 : Continuous fun s : ℝ ↦ γ (max s 0) :=
    hγ.continuousOn.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hc : Continuous fun t ↦ ∫ s in (0 : ℝ)..t, γ (max s 0) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (h0.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  exact hc.continuousOn.congr fun t (ht : 0 ≤ t) ↦ intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht] at hs; rw [max_eq_left hs.1]

/-- Delayed ratio limit $\gamma(t - \theta) / \gamma(t) \to 1$ as $t \to +\infty$
for $\theta > 0$. -/
lemma tendsto_div_sub {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun t ↦ γ (t - θ) / γ t) atTop (𝓝 1) := hγ.2.2 θ hθ

/-- Delayed ratio limit $\gamma(t - \theta) / \gamma(t) \to 1$ for any $\theta \ge 0$. -/
lemma tendsto_div_sub_nonneg {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun t ↦ γ (t - θ) / γ t) atTop (𝓝 1) := by
  rcases hθ.eq_or_lt with rfl | hpos
  · refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [sub_zero, div_self (hγ.ne_zero ht)]
  · exact hγ.tendsto_div_sub hpos

/-- Forward shift ratio limit $\gamma(t + \theta) / \gamma(t) \to 1$ as $t \to +\infty$ for
$\theta \ge 0$. -/
theorem tendsto_div_add {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun t ↦ γ (t + θ) / γ t) atTop (𝓝 1) := by
  have hinv := ((hγ.tendsto_div_sub_nonneg hθ).comp
    (tendsto_atTop_add_const_right atTop θ tendsto_id)).inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr fun t ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [add_sub_cancel_right, inv_div]

/-- $\limsup_{t \to +\infty} \gamma(t - \theta) / \gamma(t) \le 1$ for every $\theta \ge 0$. -/
lemma limsup_div_sub_le_one {θ : ℝ} (hθ : 0 ≤ θ) :
    limsup (fun t ↦ γ (t - θ) / γ t) atTop ≤ 1 :=
  (hγ.tendsto_div_sub_nonneg hθ).limsup_eq.le

private noncomputable def logLift (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 1 then γ 0 else γ (Real.log t)

omit hγ in
private lemma logLift_eq_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    logLift γ t = γ (Real.log t) := by
  simp only [logLift, not_lt.mpr ht, ↓reduceIte]

/-- Borel measurability of the logarithmic lift $t \mapsto \gamma(\log t)$ ($t \ge 1$,
$\gamma(0)$ for $t < 1$). -/
theorem measurable_comp_log :
    Measurable (fun t ↦ if t < 1 then γ 0 else γ (Real.log t)) := by
  have hcont : Continuous fun x : ℝ ↦ γ (max x 0) :=
    hγ.continuousOn.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hfun : (fun t ↦ if t < 1 then γ 0 else γ (Real.log t)) =
      fun t ↦ if t < 1 then γ 0 else γ (max (Real.log t) 0) := by
    ext t
    split_ifs with ht
    · rfl
    · rw [max_eq_left (Real.log_nonneg (not_lt.mp ht))]
  rw [hfun]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (hcont.measurable.comp Real.measurable_log)

/-- The logarithmic lift $t \mapsto \gamma(\log t)$ ($t \ge 1$, $\gamma(0)$ for $t < 1$) is
slowly varying at $+\infty$. -/
theorem isSlowlyVarying_comp_log :
    IsSlowlyVarying (fun t ↦ if t < 1 then γ 0 else γ (Real.log t)) := by
  change IsSlowlyVarying (logLift γ)
  refine ⟨Eventually.of_forall fun t ↦ ?_, fun c hc ↦ ?_⟩
  · by_cases ht : t < 1
    · simp only [logLift, ht, ↓reduceIte]; exact hγ.pos le_rfl
    · simp only [logLift, ht, ↓reduceIte]; exact hγ.pos (Real.log_nonneg (not_lt.mp ht))
  · rcases le_total c 1 with hc1 | hc1
    · have hθ : 0 ≤ -Real.log c := neg_nonneg.mpr (Real.log_nonpos hc.le hc1)
      have hcomp := (hγ.tendsto_div_sub_nonneg hθ).comp Real.tendsto_log_atTop
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop c⁻¹] with t ht1 htc
      have hct1 : 1 ≤ c * t := by
        simpa only [mul_inv_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left htc hc.le
      dsimp only [Function.comp_apply]
      rw [logLift_eq_of_one_le hct1, logLift_eq_of_one_le ht1,
        Real.log_mul hc.ne' (zero_lt_one.trans_le ht1).ne', sub_neg_eq_add, add_comm]
    · have hθ : 0 ≤ Real.log c := Real.log_nonneg hc1
      have hcomp := (hγ.tendsto_div_add hθ).comp Real.tendsto_log_atTop
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      have hct1 : 1 ≤ c * t := one_le_mul_of_one_le_of_one_le hc1 ht1
      dsimp only [Function.comp_apply]
      rw [logLift_eq_of_one_le hct1, logLift_eq_of_one_le ht1,
        Real.log_mul hc.ne' (zero_lt_one.trans_le ht1).ne', add_comm]

/-- Uniform convergence on compact lag intervals $\theta \in [0, \Theta]$:
$\lim_{t \to +\infty} \sup_{\theta \in [0, \Theta]} |\gamma(t - \theta) / \gamma(t) - 1| = 0$. -/
theorem tendstoUniformlyOn_div_sub (Θ : ℝ) :
    TendstoUniformlyOn (fun t θ ↦ γ (t - θ) / γ t) (fun _ ↦ 1) atTop (Icc 0 Θ) := by
  let Θ' : ℝ := max Θ 1
  have hΘ'_pos : 0 < Θ' := zero_lt_one.trans_le (le_max_right Θ 1)
  have hL : IsSlowlyVarying (logLift γ) := hγ.isSlowlyVarying_comp_log
  have hunif := hL.tendstoUniformlyOn_div hγ.measurable_comp_log (Real.exp_pos (-Θ')) (b := 1)
  have h_all : TendstoUniformlyOn (fun t θ ↦ γ (t - θ) / γ t) (fun _ ↦ 1) atTop (Icc 0 Θ') := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    obtain ⟨X, hX⟩ := eventually_atTop.mp (hunif ε hε)
    refine eventually_atTop.mpr ⟨max Θ' (Real.log (max X 1)), fun t ht θ hθ ↦ ?_⟩
    have ht_ge : Θ' ≤ t := (le_max_left _ _).trans ht
    have hlog_le : Real.log (max X 1) ≤ t := (le_max_right _ _).trans ht
    have hexp_ge : X ≤ Real.exp t :=
      (le_max_left X 1).trans ((Real.log_le_iff_le_exp (by positivity)).mp hlog_le)
    have hc_mem : Real.exp (-θ) ∈ Icc (Real.exp (-Θ')) 1 :=
      ⟨Real.exp_le_exp.mpr (neg_le_neg hθ.2), Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ.1)⟩
    have hstep := hX (Real.exp t) hexp_ge (Real.exp (-θ)) hc_mem
    have hexp_sub : 1 ≤ Real.exp (-θ) * Real.exp t := by
      rw [← Real.exp_add, neg_add_eq_sub, Real.one_le_exp_iff]
      linarith [hθ.2]
    have hexp_t : 1 ≤ Real.exp t := Real.one_le_exp (hΘ'_pos.le.trans ht_ge)
    rw [logLift_eq_of_one_le hexp_sub, logLift_eq_of_one_le hexp_t,
      ← Real.exp_add, neg_add_eq_sub, Real.log_exp, Real.log_exp] at hstep
    exact hstep
  exact h_all.mono (Icc_subset_Icc_right (le_max_left Θ 1))

/-- Uniform convergence on compact forward-lag intervals $\theta \in [0, \Theta]$:
$\lim_{t \to +\infty} \sup_{\theta \in [0, \Theta]} |\gamma(t + \theta) / \gamma(t) - 1| = 0$. -/
theorem tendstoUniformlyOn_div_add (Θ : ℝ) :
    TendstoUniformlyOn (fun t θ ↦ γ (t + θ) / γ t) (fun _ ↦ 1) atTop (Icc 0 Θ) := by
  let Θ' : ℝ := max Θ 1
  have hsub := hγ.tendstoUniformlyOn_div_sub Θ'
  rw [Metric.tendstoUniformlyOn_iff] at hsub ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hsub (min (ε / 3) (1 / 2)) (lt_min (by positivity)
    (by norm_num)))
  refine eventually_atTop.mpr ⟨max T 0, fun t ht θ hθ ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have hθ' : θ ∈ Icc 0 Θ' := Icc_subset_Icc_right (le_max_left Θ 1) hθ
  have hstep := hT (t + θ) (by linarith [hθ.1]) θ hθ'
  rw [add_sub_cancel_right, Real.dist_eq, abs_sub_comm] at hstep
  have hr_half : 1 / 2 ≤ γ t / γ (t + θ) := by
    have h1 := (abs_lt.mp (hstep.trans_le (min_le_right _ _))).1
    linarith
  have hr_pos : 0 < γ t / γ (t + θ) := by linarith
  have hlt : |γ (t + θ) / γ t - 1| < ε := by
    have heq : γ (t + θ) / γ t - 1 = (1 - γ t / γ (t + θ)) / (γ t / γ (t + θ)) := by
      have hpos1 : 0 < γ t := hγ.pos ht0
      have hpos2 : 0 < γ (t + θ) := hγ.pos (by linarith [hθ.1])
      field_simp [hpos1.ne', hpos2.ne']
    rw [heq, abs_div, abs_of_pos hr_pos, abs_sub_comm, div_lt_iff₀ hr_pos]
    have h1 := hstep.trans_le (min_le_left _ _)
    nlinarith
  simpa only [Real.dist_eq, abs_sub_comm] using hlt

/-- Eventually on compact delayed intervals $\theta \in [0, \Theta]$,
$\frac{1}{2} \gamma(t) \le \gamma(t - \theta) \le 2 \gamma(t)$. -/
lemma eventually_bounds_sub (Θ : ℝ) :
    ∀ᶠ t in atTop, ∀ θ ∈ Icc 0 Θ, (1 / 2) * γ t ≤ γ (t - θ) ∧ γ (t - θ) ≤ 2 * γ t := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp (hγ.tendstoUniformlyOn_div_sub Θ) (1 / 2)
    (by norm_num)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hunif] with t ht hun θ hθ
  have hpos := hγ.pos ht
  have habs := abs_lt.mp (by simpa only [Real.dist_eq, abs_sub_comm] using hun θ hθ)
  exact ⟨(le_div_iff₀ hpos).mp (by linarith [habs.1]),
    (div_le_iff₀ hpos).mp (by linarith [habs.2])⟩

/-- Eventually on compact forward intervals $\theta \in [0, \Theta]$,
$\frac{1}{2} \gamma(t) \le \gamma(t + \theta) \le 2 \gamma(t)$. -/
lemma eventually_bounds_add (Θ : ℝ) :
    ∀ᶠ t in atTop, ∀ θ ∈ Icc 0 Θ, (1 / 2) * γ t ≤ γ (t + θ) ∧ γ (t + θ) ≤ 2 * γ t := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp (hγ.tendstoUniformlyOn_div_add Θ) (1 / 2)
    (by norm_num)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hunif] with t ht hun θ hθ
  have hpos := hγ.pos ht
  have habs := abs_lt.mp (by simpa only [Real.dist_eq, abs_sub_comm] using hun θ hθ)
  exact ⟨(le_div_iff₀ hpos).mp (by linarith [habs.1]),
    (div_le_iff₀ hpos).mp (by linarith [habs.2])⟩

/-! ### 2. $C^1$ Moving-Average Smoothing and Logarithmic Growth Control -/

private noncomputable def movingAverageExt (δ : ℝ) (γ : ℝ → ℝ) (u : ℝ) : ℝ :=
  δ⁻¹ * ((∫ s in (0 : ℝ)..(u + δ), γ (max s 0)) - ∫ s in (0 : ℝ)..u, γ (max s 0))

private lemma eqOn_movingAverageExt {δ : ℝ} (hδ : 0 < δ) :
    EqOn (movingAverageExt δ γ) (movingAverageWeight δ γ) (Ici 0) := fun u (hu : 0 ≤ u) ↦ by
  have huδ : 0 ≤ u + δ := add_nonneg hu hδ.le
  have hc1 : (∫ s in (0 : ℝ)..(u + δ), γ (max s 0)) = ∫ s in (0 : ℝ)..(u + δ), γ s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le huδ] at hs; rw [max_eq_left hs.1]
  have hc2 : (∫ s in (0 : ℝ)..u, γ (max s 0)) = ∫ s in (0 : ℝ)..u, γ s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hu] at hs; rw [max_eq_left hs.1]
  rw [movingAverageExt, movingAverageWeight_def, hc1, hc2]
  congr 1
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hγ.intervalIntegrable le_rfl hu) (hγ.intervalIntegrable hu huδ)]

private lemma hasDerivAt_movingAverageExt (δ u : ℝ) :
    HasDerivAt (movingAverageExt δ γ) (δ⁻¹ * (γ (max (u + δ) 0) - γ (max u 0))) u := by
  have hcont0 : Continuous fun s : ℝ ↦ γ (max s 0) :=
    hγ.continuousOn.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hd1 := ((hcont0.integral_hasStrictDerivAt 0 (u + δ)).hasDerivAt).comp u
    ((hasDerivAt_id u).add_const δ)
  have hd2 := (hcont0.integral_hasStrictDerivAt 0 u).hasDerivAt
  refine ((hd1.sub hd2).const_mul δ⁻¹).congr_deriv ?_
  change δ⁻¹ * (γ (max (u + δ) 0) * 1 - γ (max u 0)) = δ⁻¹ * (γ (max (u + δ) 0) - γ (max u 0))
  ring

private lemma contDiff_movingAverageExt (δ : ℝ) : ContDiff ℝ 1 (movingAverageExt δ γ) := by
  have hcont0 : Continuous fun s : ℝ ↦ γ (max s 0) :=
    hγ.continuousOn.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hγ.hasDerivAt_movingAverageExt δ u).differentiableAt, ?_⟩
  have hder : deriv (movingAverageExt δ γ) =
      fun u ↦ δ⁻¹ * (γ (max (u + δ) 0) - γ (max u 0)) :=
    funext fun u ↦ (hγ.hasDerivAt_movingAverageExt δ u).deriv
  rw [hder]
  exact continuous_const.mul ((hcont0.comp (continuous_add_const δ)).sub hcont0)

/-- Continuous differentiability (`C^1`) of `movingAverageWeight δ γ` on $[0, \infty)$ for
$\delta > 0$. -/
theorem contDiffOn_movingAverageWeight {δ : ℝ} (hδ : 0 < δ) :
    ContDiffOn ℝ 1 (movingAverageWeight δ γ) (Ici 0) :=
  (hγ.contDiff_movingAverageExt δ).contDiffOn.congr fun _ hu ↦ (hγ.eqOn_movingAverageExt hδ hu).symm

/-- Continuous differentiability (`C^1`) of `movingAverageWeight δ γ` on $(0, \infty)$ for
$\delta > 0$. -/
theorem contDiffOn_Ioi_movingAverageWeight {δ : ℝ} (hδ : 0 < δ) :
    ContDiffOn ℝ 1 (movingAverageWeight δ γ) (Ioi 0) :=
  (hγ.contDiffOn_movingAverageWeight hδ).mono Ioi_subset_Ici_self

/-- Continuity of `movingAverageWeight δ γ` on $[0, \infty)$ for $\delta > 0$. -/
lemma continuousOn_movingAverageWeight {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (movingAverageWeight δ γ) (Ici 0) :=
  (hγ.contDiffOn_movingAverageWeight hδ).continuousOn

/-- Strict positivity of `movingAverageWeight δ γ` on $[0, \infty)$ for $\delta > 0$. -/
lemma pos_movingAverageWeight {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    0 < movingAverageWeight δ γ t := by
  rw [movingAverageWeight_def]
  have hle : t ≤ t + δ := by linarith
  have hsub : Icc t (t + δ) ⊆ Ici 0 := fun s hs ↦ ht.trans hs.1
  obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨t, left_mem_Icc.mpr hle⟩
    (hγ.continuousOn.mono hsub)
  have hm_pos : 0 < γ m := hγ.pos (ht.trans hm_mem.1)
  have hint_pos : 0 < ∫ s in t..(t + δ), γ s := by
    have hlower : ∫ s in t..(t + δ), γ m ≤ ∫ s in t..(t + δ), γ s :=
      intervalIntegral.integral_mono_on hle intervalIntegrable_const
        (hγ.intervalIntegrable ht (by linarith)) fun s hs ↦ hm_min hs
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hlower
    linarith [mul_pos hδ hm_pos]
  exact mul_pos (inv_pos.mpr hδ) hint_pos

/-- Derivative of `movingAverageWeight δ γ` within $[0, \infty)$ at any $t \ge 0$ (in particular,
the right derivative $\delta^{-1}(\gamma(\delta) - \gamma(0))$ at $t = 0$):
$\Gamma_\delta'(t) = \delta^{-1}(\gamma(t + \delta) - \gamma(t))$. -/
theorem hasDerivWithinAt_movingAverageWeight {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (movingAverageWeight δ γ) (δ⁻¹ * (γ (t + δ) - γ t)) (Ici 0) t := by
  have hd := (hγ.hasDerivAt_movingAverageExt δ t).hasDerivWithinAt (s := Ici 0)
  rw [max_eq_left (add_nonneg ht hδ.le), max_eq_left ht] at hd
  exact hd.congr (fun _ hu ↦ (hγ.eqOn_movingAverageExt hδ hu).symm)
    (hγ.eqOn_movingAverageExt hδ ht).symm

/-- Classical derivative of `movingAverageWeight δ γ` at any $t > 0$:
$\Gamma_\delta'(t) = \delta^{-1}(\gamma(t + \delta) - \gamma(t))$. -/
theorem hasDerivAt_movingAverageWeight {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (movingAverageWeight δ γ) (δ⁻¹ * (γ (t + δ) - γ t)) t :=
  (hγ.hasDerivWithinAt_movingAverageWeight hδ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Asymptotic equivalence `movingAverageWeight δ γ ~[atTop] γ` for $\delta > 0$. -/
theorem isEquivalent_movingAverageWeight {δ : ℝ} (hδ : 0 < δ) :
    movingAverageWeight δ γ ~[atTop] γ := by
  rw [isEquivalent_iff_tendsto_one (hγ.eventually_pos.mono fun _ h ↦ h.ne')]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (hγ.tendstoUniformlyOn_div_add δ) (ε / 2) (half_pos hε))
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have hstep : ∀ θ ∈ Icc (0 : ℝ) δ, |γ (t + θ) / γ t - 1| ≤ ε / 2 := fun θ hθ ↦ by
    simpa only [Real.dist_eq, abs_sub_comm] using (hT t htT θ hθ).le
  have hshift : ∫ s in t..(t + δ), γ s = ∫ θ in (0 : ℝ)..δ, γ (t + θ) := by
    have h := intervalIntegral.integral_comp_add_left γ t (a := (0 : ℝ)) (b := δ)
    simpa only [add_zero] using h.symm
  have hint_t : IntervalIntegrable (fun θ ↦ γ (t + θ)) volume 0 δ :=
    (hγ.continuousOn.comp (continuous_const_add t).continuousOn (s := Icc (0 : ℝ) δ)
      fun θ (hθ : θ ∈ Icc (0 : ℝ) δ) ↦ mem_Ici.mpr (add_nonneg ht0 hθ.1)).intervalIntegrable_of_Icc
        hδ.le
  have hdiff : movingAverageWeight δ γ t / γ t - 1 =
      δ⁻¹ * ∫ θ in (0 : ℝ)..δ, (γ (t + θ) / γ t - 1) := by
    rw [movingAverageWeight_def, hshift, intervalIntegral.integral_sub (hint_t.div_const _)
      intervalIntegrable_const, intervalIntegral.integral_div,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [hδ.ne', (hγ.ne_zero ht0)]
  dsimp only [Pi.div_apply]
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
  have hint_norm : ‖∫ θ in (0 : ℝ)..δ, (γ (t + θ) / γ t - 1)‖ ≤ (ε / 2) * δ := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ)
      (C := ε / 2) (fun θ hθ ↦ by
        rw [uIoc_of_le hδ.le] at hθ
        rw [Real.norm_eq_abs]
        exact hstep θ ⟨hθ.1.le, hθ.2⟩)
    simpa only [sub_zero, abs_of_pos hδ, mul_comm] using hbound
  calc δ⁻¹ * |∫ θ in (0 : ℝ)..δ, (γ (t + θ) / γ t - 1)|
      ≤ δ⁻¹ * ((ε / 2) * δ) := by gcongr; simpa only [Real.norm_eq_abs] using hint_norm
    _ = ε / 2 := by field_simp [hδ.ne']
    _ < ε := half_lt_self hε

/-- Reciprocal closure for finite-lag subexponential weights. -/
theorem inv : IsFiniteLagSubexponential (fun t ↦ (γ t)⁻¹) :=
  ⟨fun t ht ↦ (hγ.continuousOn t ht).inv₀ (hγ.ne_zero ht), fun t ht ↦ inv_pos.mpr (hγ.pos ht),
    fun θ hθ ↦ by
      simpa only [inv_one, inv_div_inv, inv_div] using
        (hγ.tendsto_div_sub hθ).inv₀ one_ne_zero⟩

omit hγ in
/-- Preservation under asymptotic equivalence for continuous positive weights on $[0, \infty)$. -/
theorem of_isEquivalent {γ₁ γ₂ : ℝ → ℝ} (hγ₁ : IsFiniteLagSubexponential γ₁)
    (hcont : ContinuousOn γ₂ (Ici 0)) (hpos : ∀ t ≥ 0, 0 < γ₂ t) (heq : γ₂ ~[atTop] γ₁) :
    IsFiniteLagSubexponential γ₂ := by
  refine ⟨hcont, hpos, fun θ hθ ↦ ?_⟩
  have h1 := (isEquivalent_iff_tendsto_one (hγ₁.eventually_pos.mono fun _ h ↦ h.ne')).mp heq
  have h2 : Tendsto (fun t ↦ γ₂ (t - θ) / γ₁ (t - θ)) atTop (𝓝 1) :=
    (h1.comp (tendsto_atTop_add_const_right atTop (-θ) tendsto_id)).congr fun t ↦ by
      dsimp only [Function.comp_apply, Pi.div_apply, id_eq]; rw [← sub_eq_add_neg]
  have hprod := (h2.mul (hγ₁.tendsto_div_sub hθ)).mul (h1.inv₀ one_ne_zero)
  rw [one_mul, inv_one, mul_one] at hprod
  refine hprod.congr' ((eventually_ge_atTop (max θ 0)).mono fun t ht ↦ ?_)
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have htθ : 0 ≤ t - θ := by linarith [(le_max_left _ _).trans ht]
  dsimp only [Pi.div_apply]
  field_simp [hγ₁.ne_zero ht0, hγ₁.ne_zero htθ, (hpos t ht0).ne']

/-- Moving-average smoothing `movingAverageWeight δ γ` is itself finite-lag subexponential. -/
theorem isFiniteLagSubexponential_movingAverageWeight {δ : ℝ} (hδ : 0 < δ) :
    IsFiniteLagSubexponential (movingAverageWeight δ γ) :=
  hγ.of_isEquivalent (hγ.continuousOn_movingAverageWeight hδ)
    (fun _ ht ↦ hγ.pos_movingAverageWeight hδ ht) (hγ.isEquivalent_movingAverageWeight hδ)

/-- Relative derivative decay:
`deriv (movingAverageWeight δ γ) t / movingAverageWeight δ γ t → 0` as $t \to +\infty$
for $\delta > 0$. -/
theorem tendsto_deriv_div_movingAverageWeight {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t ↦ deriv (movingAverageWeight δ γ) t / movingAverageWeight δ γ t)
      atTop (𝓝 0) := by
  have heq := (isEquivalent_iff_tendsto_one (hγ.eventually_pos.mono fun _ h ↦ h.ne')).mp
    (hγ.isEquivalent_movingAverageWeight hδ)
  have hlim : Tendsto (fun t ↦ δ⁻¹ * (γ (t + δ) / γ t - 1) * (γ t / movingAverageWeight δ γ t))
      atTop (𝓝 (δ⁻¹ * (1 - 1) * 1⁻¹)) :=
    (((hγ.tendsto_div_add hδ.le).sub_const 1).const_mul δ⁻¹).mul
      ((heq.inv₀ one_ne_zero).congr fun t ↦ by dsimp only [Pi.div_apply]; rw [inv_div])
  rw [sub_self, mul_zero, zero_mul] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only
  rw [(hγ.hasDerivAt_movingAverageWeight hδ ht).deriv]
  field_simp [hδ.ne', hγ.ne_zero ht.le]

/-- Subexponential logarithmic growth: $\lim_{t \to +\infty} \log \gamma(t) / t = 0$. -/
theorem tendsto_log_div_atTop :
    Tendsto (fun t ↦ Real.log (γ t) / t) atTop (𝓝 0) := by
  let Γ := movingAverageWeight 1 γ
  have hΓ : IsFiniteLagSubexponential Γ := hγ.isFiniteLagSubexponential_movingAverageWeight one_pos
  have hΓ_lim : Tendsto (fun t ↦ Real.log (Γ t) / t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp
      (hγ.tendsto_deriv_div_movingAverageWeight one_pos) (ε / 2) (half_pos hε)
    let T : ℝ := max T₀ 1
    have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
    have hbound : ∀ t ≥ T, |Real.log (Γ t) - Real.log (Γ T)| ≤ (ε / 2) * (t - T) := by
      intro t ht
      have hderiv : ∀ s ∈ Icc T t,
          HasDerivWithinAt (fun u ↦ Real.log (Γ u)) (deriv Γ s / Γ s) (Icc T t) s := fun s hs ↦ by
        have hs_pos : 0 < s := hT_pos.trans_le hs.1
        have hd := hγ.hasDerivAt_movingAverageWeight one_pos hs_pos
        rw [← hd.deriv] at hd
        exact (hd.log (hΓ.pos hs_pos.le).ne').hasDerivWithinAt
      have hnorm : ∀ s ∈ Icc T t, ‖deriv Γ s / Γ s‖ ≤ ε / 2 := fun s hs ↦ by
        have hs' := hT₀ s ((le_max_left _ _).trans hs.1)
        rw [Real.dist_eq, sub_zero] at hs'; exact hs'.le
      have hres := (convex_Icc T t).norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv hnorm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)] at hres
    refine ⟨max T (2 * |Real.log (Γ T)| / ε + 1), fun t ht ↦ ?_⟩
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := hT_pos.trans_le htT
    have ht_log : 2 * |Real.log (Γ T)| / ε < t := by linarith [(le_max_right _ _).trans ht]
    have htri : |Real.log (Γ t)| ≤ (ε / 2) * (t - T) + |Real.log (Γ T)| := by
      have hle := abs_add_le (Real.log (Γ t) - Real.log (Γ T)) (Real.log (Γ T))
      rw [sub_add_cancel] at hle; linarith [hbound t htT]
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos]
    rw [div_lt_iff₀ hε] at ht_log
    nlinarith
  have heq := (isEquivalent_iff_tendsto_one (hγ.eventually_pos.mono fun _ h ↦ h.ne')).mp
    (hγ.isEquivalent_movingAverageWeight one_pos)
  have hlog_diff : Tendsto (fun t ↦ Real.log (γ t / Γ t)) atTop (𝓝 0) := by
    have hinv_lim : Tendsto (fun t ↦ γ t / Γ t) atTop (𝓝 1) := by
      simpa only [Pi.div_apply, inv_div, inv_one] using heq.inv₀ one_ne_zero
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hinv_lim
  have hsum := hΓ_lim.add (hlog_diff.div_atTop tendsto_id)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), hγ.eventually_pos, hΓ.eventually_pos]
    with t _ hγp hΓp
  dsimp only [id_eq]
  rw [Real.log_div hγp.ne' hΓp.ne', ← add_div, add_sub_cancel]

/-- Exponential dominance from below: $\lim_{t \to +\infty} e^{\varepsilon t} \gamma(t) = +\infty$
for every $\varepsilon > 0$. -/
theorem tendsto_exp_mul_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ Real.exp (ε * t) * γ t) atTop atTop := by
  have hev : ∀ᶠ t in atTop, Real.exp ((ε / 2) * t) ≤ Real.exp (ε * t) * γ t := by
    have hlog : ∀ᶠ t in atTop, dist (Real.log (γ t) / t) 0 < ε / 2 :=
      hγ.tendsto_log_div_atTop.eventually (Metric.ball_mem_nhds 0 (half_pos hε))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hγ.eventually_pos, hlog] with t ht hγp hl
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht] at hl
    have hlow : -(ε / 2) * t ≤ Real.log (γ t) := by
      linarith [(abs_lt.mp ((div_lt_iff₀ ht).mp hl)).1]
    calc Real.exp ((ε / 2) * t) = Real.exp (ε * t + (-(ε / 2) * t)) := by congr 1; ring
      _ = Real.exp (ε * t) * Real.exp (-(ε / 2) * t) := Real.exp_add _ _
      _ ≤ Real.exp (ε * t) * γ t := by gcongr; exact (Real.le_log_iff_exp_le hγp).mp hlow
  exact tendsto_atTop_mono' atTop hev
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hε)))

/-- Exponential dominance from above: $\lim_{t \to +\infty} e^{-\varepsilon t} \gamma(t) = 0$
for every $\varepsilon > 0$. -/
theorem tendsto_exp_neg_mul_nhds_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ Real.exp (-ε * t) * γ t) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp (hγ.inv.tendsto_exp_mul_atTop hε)).congr fun t ↦ by
    dsimp only [Function.comp_apply]
    rw [mul_inv, inv_inv, ← Real.exp_neg, neg_mul]

/-! ### 3. Exponential Convolution Asymptotics -/

private lemma integral_exp_sub_bracket
    {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδα : δ < α) (hδ1 : δ < 1) :
    ∀ᶠ t in atTop,
      ((1 - δ) * (1 - δ / 2) / (α + δ)) * (movingAverageWeight 1 γ t / γ t) - δ ≤
          (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s) / γ t ∧
        (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s) / γ t ≤
          ((1 + δ) / (α - δ)) * (movingAverageWeight 1 γ t / γ t) + δ := by
  let Γ := movingAverageWeight 1 γ
  have hΓ : IsFiniteLagSubexponential Γ := hγ.isFiniteLagSubexponential_movingAverageWeight one_pos
  have heq_Γ : Tendsto (fun t ↦ γ t / Γ t) atTop (𝓝 1) := by
    have h1 := (isEquivalent_iff_tendsto_one (hγ.eventually_pos.mono fun _ h ↦ h.ne')).mp
      (hγ.isEquivalent_movingAverageWeight one_pos)
    simpa [inv_one, inv_div] using h1.inv₀ one_ne_zero
  have hder_Γ : Tendsto (fun t ↦ (γ (t + 1) - γ t) / Γ t) atTop (𝓝 0) := by
    have h1 := hγ.tendsto_deriv_div_movingAverageWeight one_pos
    refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    rw [(hγ.hasDerivAt_movingAverageWeight one_pos ht).deriv, inv_one, one_mul]
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp heq_Γ δ hδ0
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hder_Γ δ hδ0
  let T : ℝ := max (max T₀ T₁) 1
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  have hT_le : ∀ s ≥ T, (1 - δ) * Γ s ≤ γ s ∧ γ s ≤ (1 + δ) * Γ s ∧
      -(δ * Γ s) ≤ γ (s + 1) - γ s ∧ γ (s + 1) - γ s ≤ δ * Γ s := fun s hs ↦ by
    have hΓs : 0 < Γ s := hΓ.pos (hT_pos.le.trans hs)
    have h1_d := hT₀ s (((le_max_left _ _).trans (le_max_left _ _)).trans hs)
    have h2_d := hT₁ s (((le_max_right _ _).trans (le_max_left _ _)).trans hs)
    rw [Real.dist_eq] at h1_d
    rw [Real.dist_eq, sub_zero] at h2_d
    have h1 := abs_lt.mp h1_d
    have h2 := abs_lt.mp h2_d
    have h2l : -δ * Γ s ≤ γ (s + 1) - γ s := (le_div_iff₀ hΓs).mp (by linarith [h2.1])
    exact ⟨(le_div_iff₀ hΓs).mp (by linarith [h1.1]), (div_le_iff₀ hΓs).mp (by linarith [h1.2]),
      by linarith, (div_le_iff₀ hΓs).mp (by linarith [h2.2])⟩
  let C₀ : ℝ := ∫ s in (0 : ℝ)..T, Real.exp (α * s) * γ s
  have hhead : ∀ᶠ t in atTop, |C₀ / (Real.exp (α * t) * γ t)| ≤ δ := by
    have h : Tendsto (fun t ↦ C₀ / (Real.exp (α * t) * γ t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hγ.tendsto_exp_mul_atTop hα)
    exact (h.eventually (Metric.ball_mem_nhds 0 hδ0)).mono fun _ ht ↦ by
      simpa only [Real.dist_eq, sub_zero] using ht.le
  have htail : ∀ᶠ t in atTop, |(Real.exp (α * T) * Γ T) / (Real.exp (α * t) * Γ t)| ≤ δ / 2 := by
    have h : Tendsto (fun t ↦ (Real.exp (α * T) * Γ T) / (Real.exp (α * t) * Γ t))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop (hΓ.tendsto_exp_mul_atTop hα)
    exact (h.eventually (Metric.ball_mem_nhds 0 (half_pos hδ0))).mono fun _ ht ↦ by
      simpa only [Real.dist_eq, sub_zero] using ht.le
  filter_upwards [eventually_ge_atTop T, hhead, htail] with t htT h_hd h_tl
  have ht_pos : 0 < t := hT_pos.trans_le htT
  have hγt : 0 < γ t := hγ.pos ht_pos.le
  have hΓt : 0 < Γ t := hΓ.pos ht_pos.le
  have hsubT : Icc T t ⊆ Ici 0 := fun s hs ↦ hT_pos.le.trans hs.1
  have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (α * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hcont_Γ : ContinuousOn (fun s ↦ Real.exp (α * s) * Γ s) (Icc T t) :=
    hcont_exp.continuousOn.mul (hΓ.continuousOn.mono hsubT)
  have hcont_γ : ContinuousOn (fun s ↦ Real.exp (α * s) * γ s) (Icc T t) :=
    hcont_exp.continuousOn.mul (hγ.continuousOn.mono hsubT)
  have hcont_F' : ContinuousOn (fun s ↦ Real.exp (α * s) * (α * Γ s + (γ (s + 1) - γ s)))
      (Icc T t) := by
    have hγ_add : ContinuousOn (fun s ↦ γ (s + 1)) (Icc T t) :=
      hγ.continuousOn.comp (continuous_add_const (1 : ℝ)).continuousOn (s := Icc T t)
        fun s (hs : s ∈ Icc T t) ↦ mem_Ici.mpr (add_nonneg (hT_pos.le.trans hs.1) zero_le_one)
    exact hcont_exp.continuousOn.mul ((continuousOn_const.mul (hΓ.continuousOn.mono hsubT)).add
      (hγ_add.sub (hγ.continuousOn.mono hsubT)))
  have hF_eq : Real.exp (α * t) * Γ t - Real.exp (α * T) * Γ T =
      ∫ s in T..t, Real.exp (α * s) * (α * Γ s + (γ (s + 1) - γ s)) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htT hcont_Γ (fun s hs ↦ ?_)
      (hcont_F'.intervalIntegrable_of_Icc htT)).symm
    have h1 : HasDerivAt (fun u ↦ Real.exp (α * u)) (α * Real.exp (α * s)) s := by
      simpa only [id_eq, mul_one, mul_comm α (Real.exp _)] using
        ((hasDerivAt_id s).const_mul α).exp
    have h2 := hγ.hasDerivAt_movingAverageWeight one_pos (hT_pos.trans hs.1)
    rw [inv_one, one_mul] at h2
    exact (h1.mul h2).congr_deriv (by ring)
  have hint_Γ : IntervalIntegrable (fun s ↦ Real.exp (α * s) * Γ s) volume T t :=
    hcont_Γ.intervalIntegrable_of_Icc htT
  have hint_γ : IntervalIntegrable (fun s ↦ Real.exp (α * s) * γ s) volume T t :=
    hcont_γ.intervalIntegrable_of_Icc htT
  have hint_F' : IntervalIntegrable
      (fun s ↦ Real.exp (α * s) * (α * Γ s + (γ (s + 1) - γ s))) volume T t :=
    hcont_F'.intervalIntegrable_of_Icc htT
  have h_J_up : ∫ s in T..t, Real.exp (α * s) * Γ s ≤ (1 / (α - δ)) * (Real.exp (α * t) * Γ t) := by
    have hmono : (α - δ) * ∫ s in T..t, Real.exp (α * s) * Γ s ≤
        Real.exp (α * t) * Γ t - Real.exp (α * T) * Γ T := by
      rw [hF_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on htT
        (IntervalIntegrable.const_mul hint_Γ (α - δ)) hint_F' fun s hs ↦ ?_
      have := (hT_le s hs.1).2.2.1
      have : 0 ≤ Real.exp (α * s) := (Real.exp_pos _).le
      nlinarith
    have h0 : 0 ≤ Real.exp (α * T) * Γ T := (mul_pos (Real.exp_pos _) (hΓ.pos hT_pos.le)).le
    have hαδ : 0 < α - δ := by linarith
    calc ∫ s in T..t, Real.exp (α * s) * Γ s
        ≤ (Real.exp (α * t) * Γ t - Real.exp (α * T) * Γ T) / (α - δ) :=
          (le_div_iff₀' hαδ).mpr hmono
      _ ≤ (Real.exp (α * t) * Γ t) / (α - δ) := div_le_div_of_nonneg_right (by linarith) hαδ.le
      _ = (1 / (α - δ)) * (Real.exp (α * t) * Γ t) := by ring
  have h_J_low : ((1 - δ / 2) / (α + δ)) * (Real.exp (α * t) * Γ t) ≤
      ∫ s in T..t, Real.exp (α * s) * Γ s := by
    have hmono : Real.exp (α * t) * Γ t - Real.exp (α * T) * Γ T ≤
        (α + δ) * ∫ s in T..t, Real.exp (α * s) * Γ s := by
      rw [hF_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on htT hint_F'
        (IntervalIntegrable.const_mul hint_Γ (α + δ)) fun s hs ↦ ?_
      have := (hT_le s hs.1).2.2.2
      have : 0 ≤ Real.exp (α * s) := (Real.exp_pos _).le
      nlinarith
    have h1 : 1 - δ / 2 ≤ 1 - Real.exp (α * T) * Γ T / (Real.exp (α * t) * Γ t) := by
      linarith [(abs_le.mp h_tl).2]
    have h2 : (1 - δ / 2) * (Real.exp (α * t) * Γ t) ≤
        Real.exp (α * t) * Γ t - Real.exp (α * T) * Γ T := by
      have hexp_pos : 0 < Real.exp (α * t) * Γ t := mul_pos (Real.exp_pos _) hΓt
      have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hexp_pos.ne'] at hmul
      linarith
    have hαδ : 0 < α + δ := by linarith
    calc ((1 - δ / 2) / (α + δ)) * (Real.exp (α * t) * Γ t)
        = ((1 - δ / 2) * (Real.exp (α * t) * Γ t)) / (α + δ) := by ring
      _ ≤ ∫ s in T..t, Real.exp (α * s) * Γ s := (div_le_iff₀' hαδ).mpr (h2.trans hmono)
  have h_sub_Γ : (1 - δ) * ∫ s in T..t, Real.exp (α * s) * Γ s ≤
        ∫ s in T..t, Real.exp (α * s) * γ s ∧
      ∫ s in T..t, Real.exp (α * s) * γ s ≤
        (1 + δ) * ∫ s in T..t, Real.exp (α * s) * Γ s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine ⟨intervalIntegral.integral_mono_on htT
        (IntervalIntegrable.const_mul hint_Γ (1 - δ)) hint_γ fun s hs ↦ ?_,
      intervalIntegral.integral_mono_on htT hint_γ
        (IntervalIntegrable.const_mul hint_Γ (1 + δ)) fun s hs ↦ ?_⟩
    · have := (hT_le s hs.1).1; have : 0 ≤ Real.exp (α * s) := (Real.exp_pos _).le; nlinarith
    · have := (hT_le s hs.1).2.1; have : 0 ≤ Real.exp (α * s) := (Real.exp_pos _).le; nlinarith
  have h_split : (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s) =
      Real.exp (-α * t) * (C₀ + ∫ s in T..t, Real.exp (α * s) * γ s) := by
    have hint_all : IntervalIntegrable (fun s ↦ Real.exp (α * s) * γ s) volume 0 t :=
      (hcont_exp.continuousOn.mul (hγ.continuousOn.mono Icc_subset_Ici_self))
        |>.intervalIntegrable_of_Icc ht_pos.le
    have h1 : IntervalIntegrable (fun s ↦ Real.exp (α * s) * γ s) volume 0 T :=
      hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hT_pos.le htT))
    have h2 : IntervalIntegrable (fun s ↦ Real.exp (α * s) * γ s) volume T t :=
      hint_all.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hT_pos.le htT) right_mem_uIcc)
    have heq_f : ∀ s, Real.exp (-α * (t - s)) * γ s =
        Real.exp (-α * t) * (Real.exp (α * s) * γ s) := fun s ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    simp_rw [heq_f, intervalIntegral.integral_const_mul]
    congr 1
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hexp_inv : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have h_head_eq : (Real.exp (-α * t) * C₀) / γ t = C₀ / (Real.exp (α * t) * γ t) := by
    rw [neg_mul, Real.exp_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have h_head_b : -δ ≤ (Real.exp (-α * t) * C₀) / γ t ∧ (Real.exp (-α * t) * C₀) / γ t ≤ δ := by
    rw [h_head_eq]; exact abs_le.mp h_hd
  rw [h_split, mul_add, add_div]
  have h_tail_low : ((1 - δ) * (1 - δ / 2) / (α + δ)) * (Γ t / γ t) ≤
      (Real.exp (-α * t) * ∫ s in T..t, Real.exp (α * s) * γ s) / γ t := by
    have hmul : (1 - δ) * (((1 - δ / 2) / (α + δ)) * (Real.exp (α * t) * Γ t)) ≤
        ∫ s in T..t, Real.exp (α * s) * γ s :=
      (mul_le_mul_of_nonneg_left h_J_low (by linarith)).trans h_sub_Γ.1
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le)
      hγt.le).trans' (le_of_eq ?_)
    have : Real.exp (-α * t) * ((1 - δ) * (((1 - δ / 2) / (α + δ)) * (Real.exp (α * t) * Γ t))) =
        (Real.exp (-α * t) * Real.exp (α * t)) * ((1 - δ) * (1 - δ / 2) / (α + δ) * Γ t) := by ring
    rw [this, hexp_inv, one_mul]; ring
  have h_tail_high : (Real.exp (-α * t) * ∫ s in T..t, Real.exp (α * s) * γ s) / γ t ≤
      ((1 + δ) / (α - δ)) * (Γ t / γ t) := by
    have hmul : ∫ s in T..t, Real.exp (α * s) * γ s ≤
        (1 + δ) * ((1 / (α - δ)) * (Real.exp (α * t) * Γ t)) :=
      h_sub_Γ.2.trans (mul_le_mul_of_nonneg_left h_J_up (by linarith))
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le)
      hγt.le).trans_eq ?_
    have : Real.exp (-α * t) * ((1 + δ) * ((1 / (α - δ)) * (Real.exp (α * t) * Γ t))) =
        (Real.exp (-α * t) * Real.exp (α * t)) * ((1 + δ) / (α - δ) * Γ t) := by ring
    rw [this, hexp_inv, one_mul]; ring
  exact ⟨by linarith, by linarith⟩

/-- Exact exponential convolution ratio limit:
$\lim_{t \to +\infty} \bigl(\int_0^t e^{-\alpha(t-s)} \gamma(s)\,ds\bigr) / \gamma(t) = \alpha^{-1}$
for any $\alpha > 0$. -/
theorem tendsto_integral_exp_sub_div {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s) / γ t)
      atTop (𝓝 α⁻¹) := by
  let low : ℝ → ℝ := fun d ↦ (1 - d) * (1 - d / 2) / (α + d) - d
  let high : ℝ → ℝ := fun d ↦ (1 + d) / (α - d) + d
  have hlow0 : ContinuousAt low 0 :=
    ((((continuousAt_const.sub continuousAt_id).mul
      (continuousAt_const.sub (continuousAt_id.div_const 2))).div
      (continuousAt_const.add continuousAt_id) (by simp [hα.ne'])).sub continuousAt_id)
  have hhigh0 : ContinuousAt high 0 :=
    (((continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (by simp [hα.ne'])).add continuousAt_id)
  have heq_Γ : Tendsto (fun t ↦ movingAverageWeight 1 γ t / γ t) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hγ.eventually_pos.mono fun _ h ↦ h.ne')).mp
      (hγ.isEquivalent_movingAverageWeight one_pos)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h_small : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      d ∈ Ioo (0 : ℝ) (min α 1) ∧ α⁻¹ - ε / 2 < low d ∧ high d < α⁻¹ + ε / 2 := by
    have hlow_mem : ∀ᶠ d in 𝓝 (0 : ℝ), α⁻¹ - ε / 2 < low d :=
      hlow0.tendsto.eventually (Ioi_mem_nhds (by simp [low]; linarith))
    have hhigh_mem : ∀ᶠ d in 𝓝 (0 : ℝ), high d < α⁻¹ + ε / 2 :=
      hhigh0.tendsto.eventually (Iio_mem_nhds (by simp [high]; linarith))
    have hlt : ∀ᶠ d in 𝓝 (0 : ℝ), d < min α 1 := Iio_mem_nhds (lt_min hα one_pos)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt, nhdsWithin_le_nhds hlow_mem,
      nhdsWithin_le_nhds hhigh_mem] with d hd0 hdl hl hh
    exact ⟨⟨hd0, hdl⟩, hl, hh⟩
  obtain ⟨δ, ⟨hδ0, hδ_min⟩, hlow_δ, hhigh_δ⟩ := h_small.exists
  have h_l : Tendsto (fun t ↦ ((1 - δ) * (1 - δ / 2) / (α + δ)) *
      (movingAverageWeight 1 γ t / γ t) - δ) atTop (𝓝 (low δ)) := by
    simpa [low] using (heq_Γ.const_mul _).sub_const δ
  have h_h : Tendsto (fun t ↦ ((1 + δ) / (α - δ)) *
      (movingAverageWeight 1 γ t / γ t) + δ) atTop (𝓝 (high δ)) := by
    simpa [high] using (heq_Γ.const_mul _).add_const δ
  have hbr := hγ.integral_exp_sub_bracket hα hδ0 (hδ_min.trans_le (min_le_left _ _))
    (hδ_min.trans_le (min_le_right _ _))
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hbr.and
    ((h_l.eventually (Ioi_mem_nhds (show α⁻¹ - ε / 2 < low δ by linarith))).and
      (h_h.eventually (Iio_mem_nhds (show high δ < α⁻¹ + ε / 2 by linarith)))))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨⟨hl1, hr1⟩, hl2, hr2⟩ := hT t ht
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Exponential convolution asymptotic equivalence:
$\int_0^t e^{-\alpha(t-s)} \gamma(s)\,ds \sim \alpha^{-1} \gamma(t)$ as $t \to +\infty$. -/
theorem isEquivalent_integral_exp_sub {α : ℝ} (hα : 0 < α) :
    (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s) ~[atTop]
      (fun t ↦ α⁻¹ * γ t) := by
  rw [isEquivalent_iff_tendsto_one ((hγ.eventually_pos.mono fun _ h ↦ mul_ne_zero (inv_ne_zero
    hα.ne') h.ne'))]
  have hlim := (hγ.tendsto_integral_exp_sub_div hα).const_mul α
  rw [mul_inv_cancel₀ hα.ne'] at hlim
  refine hlim.congr fun t ↦ ?_
  dsimp only [Pi.div_apply]
  field_simp [hα.ne']

private lemma norm_integral_exp_sub_le_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) {M T : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) {g : ℝ → E}
    (hg_int : ∀ t ≥ 0, IntervalIntegrable g volume 0 t)
    (hg_tail : ∀ s ≥ T, ‖g s‖ ≤ M * γ s) {t : ℝ} (ht : T ≤ t) :
    ‖∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) • g s‖ ≤
      Real.exp (-α * t) * (∫ s in (0 : ℝ)..T, Real.exp (α * s) * ‖g s‖) +
        M * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s := by
  have ht0 : 0 ≤ t := hT.trans ht
  have hcont_exp : Continuous fun s : ℝ ↦ Real.exp (-α * (t - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hint_norm : IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) * ‖g s‖) volume 0 t :=
    ((hg_int t ht0).norm).continuousOn_mul hcont_exp.continuousOn
  have hnorm_le : ‖∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) • g s‖ ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖g s‖ :=
    (intervalIntegral.norm_integral_le_integral_norm ht0).trans_eq <|
      intervalIntegral.integral_congr fun _ _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) * ‖g s‖) volume 0 T :=
    hint_norm.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hT ht))
  have h2 : IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) * ‖g s‖) volume T t :=
    hint_norm.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hT ht) right_mem_uIcc)
  have hhead_eq : ∫ s in (0 : ℝ)..T, Real.exp (-α * (t - s)) * ‖g s‖ =
      Real.exp (-α * t) * ∫ s in (0 : ℝ)..T, Real.exp (α * s) * ‖g s‖ := by
    have hrw : ∀ s, Real.exp (-α * (t - s)) * ‖g s‖ =
        Real.exp (-α * t) * (Real.exp (α * s) * ‖g s‖) := fun s ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    simp_rw [hrw, intervalIntegral.integral_const_mul]
  have hint_γ : IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) * γ s) volume 0 t :=
    (hγ.intervalIntegrable le_rfl ht0).continuousOn_mul hcont_exp.continuousOn
  have hγ1 : IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) * γ s) volume 0 T :=
    hint_γ.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hT ht))
  have hγ2 : IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) * γ s) volume T t :=
    hint_γ.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hT ht) right_mem_uIcc)
  have htail_le : ∫ s in T..t, Real.exp (-α * (t - s)) * ‖g s‖ ≤
      M * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s := by
    have hmono : ∫ s in T..t, Real.exp (-α * (t - s)) * ‖g s‖ ≤
        ∫ s in T..t, M * (Real.exp (-α * (t - s)) * γ s) :=
      intervalIntegral.integral_mono_on ht h2 (hγ2.const_mul M) fun s hs ↦ by
        have hgs := hg_tail s hs.1
        have hexp_nn : 0 ≤ Real.exp (-α * (t - s)) := (Real.exp_pos _).le
        nlinarith
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..T, Real.exp (-α * (t - s)) * γ s :=
      intervalIntegral.integral_nonneg hT fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (hγ.pos hs.1).le
    have hadd : ∫ s in T..t, Real.exp (-α * (t - s)) * γ s ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hγ1 hγ2]
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hadd hM)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hhead_eq] at hnorm_le
  exact hnorm_le.trans (add_le_add le_rfl htail_le)

/-- Little-$o$ exponential convolution preservation in any real normed space:
if $\|g(t)\| / \gamma(t) \to 0$ and $g$ is interval-integrable on $[0, t]$ for $t \ge 0$, then
$\|\int_0^t e^{-\alpha(t-s)} g(s)\,ds\| / \gamma(t) \to 0$ as $t \to +\infty$. -/
theorem isLittleO_integral_exp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 < α) {g : ℝ → E}
    (hg_int : ∀ t ≥ 0, IntervalIntegrable g volume 0 t)
    (hg : Tendsto (fun t ↦ ‖g t‖ / γ t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) • g s‖ / γ t)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg (ε * α / 4) (by positivity)
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  let C₀ : ℝ := ∫ s in (0 : ℝ)..T, Real.exp (α * s) * ‖g s‖
  have hhead : Tendsto (fun t ↦ C₀ / (Real.exp (α * t) * γ t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hγ.tendsto_exp_mul_atTop hα)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hhead (ε / 2) (half_pos hε)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp (hγ.tendsto_integral_exp_sub_div hα) α⁻¹
    (inv_pos.mpr hα)
  refine ⟨max T (max T₁ T₂), fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have htT₁ : T₁ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htT₂ : T₂ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hγt : 0 < γ t := hγ.pos (hT_nn.trans htT)
  have hsplit := hγ.norm_integral_exp_sub_le_split α hT_nn (M := ε * α / 4) (by positivity) hg_int
    (fun s hs ↦ (div_le_iff₀ (hγ.pos (hT_nn.trans hs))).mp <| by
      have h := hT₀ s ((le_max_left _ _).trans hs)
      rw [Real.dist_eq, sub_zero] at h; exact (abs_lt.mp h).2.le) htT
  have hhead_b : C₀ / (Real.exp (α * t) * γ t) < ε / 2 := by
    have h := hT₁ t htT₁; rw [Real.dist_eq, sub_zero] at h; exact lt_of_abs_lt h
  have hconv_b : (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s) / γ t < 2 * α⁻¹ := by
    have h := hT₂ t htT₂; rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
  have h_head_eq : (Real.exp (-α * t) * C₀) / γ t = C₀ / (Real.exp (α * t) * γ t) := by
    rw [neg_mul, Real.exp_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hγt.le)]
  calc ‖∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) • g s‖ / γ t
      ≤ (Real.exp (-α * t) * C₀) / γ t +
          (ε * α / 4) * ((∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s) / γ t) := by
        simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right hsplit hγt.le
    _ < ε / 2 + (ε * α / 4) * (2 * α⁻¹) := by
        rw [h_head_eq]
        exact add_lt_add hhead_b (mul_lt_mul_of_pos_left hconv_b (by positivity))
    _ = ε := by field_simp [hα.ne']; ring

/-- Asymptotic $O(\gamma)$ exponential convolution preservation in any real normed space:
if $g = O(\gamma)$ as $t \to +\infty$ and $g$ is interval-integrable on $[0, t]$ for all $t \ge 0$,
then $t \mapsto \int_0^t e^{-\alpha(t-s)} g(s)\,ds$ is $O(\gamma)$ as $t \to +\infty$. -/
theorem isBigO_atTop_integral_exp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 < α) {g : ℝ → E}
    (hg_int : ∀ t ≥ 0, IntervalIntegrable g volume 0 t) (hg : g =O[atTop] γ) :
    (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) • g s) =O[atTop] γ := by
  obtain ⟨K₀, hK₀⟩ := isBigO_iff.mp hg
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hK₀
  let K : ℝ := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  let C₀ : ℝ := ∫ s in (0 : ℝ)..T, Real.exp (α * s) * ‖g s‖
  have hhead : Tendsto (fun t ↦ C₀ / (Real.exp (α * t) * γ t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hγ.tendsto_exp_mul_atTop hα)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hhead 1 one_pos
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp (hγ.tendsto_integral_exp_sub_div hα) α⁻¹
    (inv_pos.mpr hα)
  refine isBigO_iff.mpr ⟨1 + 2 * K * α⁻¹, eventually_atTop.mpr ⟨max T (max T₁ T₂), fun t ht ↦ ?_⟩⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have htT₁ : T₁ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htT₂ : T₂ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hγt : 0 < γ t := hγ.pos (hT_nn.trans htT)
  have hsplit := hγ.norm_integral_exp_sub_le_split α hT_nn hK hg_int (fun s hs ↦ by
    have hs0 : 0 ≤ s := hT_nn.trans hs
    have h := hT₀ s ((le_max_left _ _).trans hs)
    rw [Real.norm_of_nonneg (hγ.pos hs0).le] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 0) (hγ.pos hs0).le)) htT
  have hhead_le : Real.exp (-α * t) * C₀ ≤ γ t := by
    have h := hT₁ t htT₁; rw [Real.dist_eq, sub_zero] at h
    have hlt := (abs_lt.mp h).2.le
    have heq : (Real.exp (-α * t) * C₀) / γ t = C₀ / (Real.exp (α * t) * γ t) := by
      rw [neg_mul, Real.exp_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [← heq, div_le_iff₀ hγt, one_mul] at hlt; exact hlt
  have hconv_le : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s ≤ 2 * α⁻¹ * γ t := by
    have h := hT₂ t htT₂; rw [Real.dist_eq] at h
    exact (div_lt_iff₀ hγt).mp (by linarith [(abs_lt.mp h).2]) |>.le
  rw [Real.norm_of_nonneg hγt.le]
  calc ‖∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) • g s‖
      ≤ Real.exp (-α * t) * C₀ + K * (2 * α⁻¹ * γ t) :=
        hsplit.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hconv_le hK))
    _ ≤ γ t + K * (2 * α⁻¹ * γ t) := add_le_add hhead_le le_rfl
    _ = (1 + 2 * K * α⁻¹) * γ t := by ring

/-- Big-$O$ exponential convolution preservation in any real normed space:
if $\|g(t)\| \le K \gamma(t)$ for all $t \ge 0$ and $g$ is interval-integrable on $[0, t]$, then
there exists $C > 0$ such that
$\|\int_0^t e^{-\alpha(t-s)} g(s)\,ds\| \le C \gamma(t)$ for all $t \ge 0$. -/
theorem isBigO_integral_exp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K) {g : ℝ → E}
    (hg_int : ∀ t ≥ 0, IntervalIntegrable g volume 0 t)
    (hg : ∀ t ≥ 0, ‖g t‖ ≤ K * γ t) :
    ∃ C > 0, ∀ t ≥ 0, ‖∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) • g s‖ ≤ C * γ t := by
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp (hγ.tendsto_integral_exp_sub_div hα) α⁻¹
    (inv_pos.mpr hα)
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right _ _
  have hcont_exp : ∀ t : ℝ, Continuous fun s : ℝ ↦ Real.exp (-α * (t - s)) := fun t ↦
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have h_all : ∀ t ≥ 0, ‖∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) • g s‖ ≤
      K * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s := fun t ht ↦ by
    have hnorm : ‖∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) • g s‖ ≤
        ∫ s in (0 : ℝ)..t, ‖Real.exp (-α * (t - s)) • g s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht
    have h1 : IntervalIntegrable (fun s ↦ ‖Real.exp (-α * (t - s)) • g s‖) volume 0 t :=
      (((hg_int t ht).continuousOn_smul (hcont_exp t).continuousOn).norm)
    have h2 : IntervalIntegrable (fun s ↦ K * (Real.exp (-α * (t - s)) * γ s)) volume 0 t :=
      ((hγ.intervalIntegrable le_rfl ht).continuousOn_mul (hcont_exp t).continuousOn).const_mul K
    refine hnorm.trans ((intervalIntegral.integral_mono_on ht h1 h2 fun s hs ↦ ?_).trans_eq
      (intervalIntegral.integral_const_mul K _))
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      show K * (Real.exp (-α * (t - s)) * γ s) = Real.exp (-α * (t - s)) * (K * γ s) by ring]
    exact mul_le_mul_of_nonneg_left (hg s hs.1) (Real.exp_pos _).le
  obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT_nonneg⟩
    (hγ.continuousOn.mono Icc_subset_Ici_self)
  have hm_pos : 0 < γ m := hγ.pos hm_mem.1
  let M₀ : ℝ := ∫ s in (0 : ℝ)..T, γ s
  let B : ℝ := max (2 * K * α⁻¹ + 1) (K * M₀ / γ m + 1)
  refine ⟨B, lt_max_of_lt_left (by linarith [show 0 ≤ 2 * K * α⁻¹ by positivity]), fun t ht ↦ ?_⟩
  rcases le_total t T with htT | hTt
  · have h_int_le : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s ≤ M₀ := by
      have h_le1 : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s ≤ ∫ s in (0 : ℝ)..t, γ s := by
        refine intervalIntegral.integral_mono_on ht
          ((hγ.intervalIntegrable le_rfl ht).continuousOn_mul (hcont_exp t).continuousOn)
          (hγ.intervalIntegrable le_rfl ht) fun s hs ↦ ?_
        have hexp_le : Real.exp (-α * (t - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
            (sub_nonneg.mpr hs.2))
        exact mul_le_of_le_one_left (hγ.pos hs.1).le hexp_le
      have h_le2 : ∫ s in (0 : ℝ)..t, γ s ≤ M₀ :=
        intervalIntegral.integral_mono_interval le_rfl ht htT
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ (hγ.pos hs.1.le).le)
          (hγ.intervalIntegrable le_rfl hT_nonneg)
      exact h_le1.trans h_le2
    have hM₀_nn : 0 ≤ M₀ := intervalIntegral.integral_nonneg hT_nonneg fun s hs ↦ (hγ.pos hs.1).le
    have hB1 : K * M₀ / γ m ≤ B := by
      linarith [le_max_right (2 * K * α⁻¹ + 1) (K * M₀ / γ m + 1)]
    have h_scale : K * M₀ ≤ B * γ t := by
      calc K * M₀ = (K * M₀ / γ m) * γ m := by field_simp [hm_pos.ne']
        _ ≤ B * γ m := mul_le_mul_of_nonneg_right hB1 hm_pos.le
        _ ≤ B * γ t := mul_le_mul_of_nonneg_left (hm_min ⟨ht, htT⟩) (by positivity)
    exact (h_all t ht).trans ((mul_le_mul_of_nonneg_left h_int_le hK).trans h_scale)
  · have h_lt : (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s) / γ t < 2 * α⁻¹ := by
      have h1_d := hT₀ t ((le_max_left _ _).trans hTt)
      rw [Real.dist_eq] at h1_d
      linarith [(abs_lt.mp h1_d).2]
    have h_int_le : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * γ s ≤ 2 * α⁻¹ * γ t :=
      (div_lt_iff₀ (hγ.pos ht)).mp h_lt |>.le
    have hB2 : 2 * K * α⁻¹ ≤ B := by
      linarith [le_max_left (2 * K * α⁻¹ + 1) (K * M₀ / γ m + 1)]
    calc ‖∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) • g s‖
        ≤ K * (2 * α⁻¹ * γ t) := (h_all t ht).trans (mul_le_mul_of_nonneg_left h_int_le hK)
      _ = (2 * K * α⁻¹) * γ t := by ring
      _ ≤ B * γ t := mul_le_mul_of_nonneg_right hB2 (hγ.pos ht).le

end Core

end IsFiniteLagSubexponential

/-! ### 4. Closure Properties and Canonical Examples -/

/-- Positive constants are finite-lag subexponential. -/
theorem isFiniteLagSubexponential_const {c : ℝ} (hc : 0 < c) :
    IsFiniteLagSubexponential (fun _ ↦ c) :=
  ⟨continuousOn_const, fun _ _ ↦ hc, fun _ _ ↦ by
    simp only [div_self hc.ne', tendsto_const_nhds]⟩

namespace IsFiniteLagSubexponential

/-- Sum closure for finite-lag subexponential weights. -/
theorem add {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsFiniteLagSubexponential γ₁)
    (h₂ : IsFiniteLagSubexponential γ₂) : IsFiniteLagSubexponential (fun t ↦ γ₁ t + γ₂ t) := by
  refine ⟨h₁.continuousOn.add h₂.continuousOn, fun t ht ↦ add_pos (h₁.pos ht) (h₂.pos ht),
    fun θ hθ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (h₁.tendsto_div_sub hθ) ε hε
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp (h₂.tendsto_div_sub hθ) ε hε
  refine ⟨max (max T₁ T₂) 0, fun t ht ↦ ?_⟩
  have htT₁ : T₁ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have htT₂ : T₂ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have h1 := hT₁ t htT₁
  have h2 := hT₂ t htT₂
  have hp1 : 0 < γ₁ t := h₁.pos ht0
  have hp2 : 0 < γ₂ t := h₂.pos ht0
  have hp : 0 < γ₁ t + γ₂ t := add_pos hp1 hp2
  rw [Real.dist_eq] at h1 h2 ⊢
  have he1 : |γ₁ (t - θ) - γ₁ t| < ε * γ₁ t := (div_lt_iff₀ hp1).mp <| by
    simpa only [div_sub' hp1.ne', mul_one, abs_div, abs_of_pos hp1] using h1
  have he2 : |γ₂ (t - θ) - γ₂ t| < ε * γ₂ t := (div_lt_iff₀ hp2).mp <| by
    simpa only [div_sub' hp2.ne', mul_one, abs_div, abs_of_pos hp2] using h2
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp,
    show γ₁ (t - θ) + γ₂ (t - θ) - (γ₁ t + γ₂ t) * 1 =
      (γ₁ (t - θ) - γ₁ t) + (γ₂ (t - θ) - γ₂ t) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Positive scalar multiple closure for finite-lag subexponential weights. -/
theorem const_mul {γ : ℝ → ℝ} (hγ : IsFiniteLagSubexponential γ) {c : ℝ} (hc : 0 < c) :
    IsFiniteLagSubexponential (fun t ↦ c * γ t) :=
  ⟨continuousOn_const.mul hγ.continuousOn, fun t ht ↦ mul_pos hc (hγ.pos ht), fun θ hθ ↦
    (hγ.tendsto_div_sub hθ).congr fun t ↦ by simp only [mul_div_mul_left _ _ hc.ne']⟩

/-- Product closure for finite-lag subexponential weights. -/
theorem mul {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsFiniteLagSubexponential γ₁)
    (h₂ : IsFiniteLagSubexponential γ₂) : IsFiniteLagSubexponential (fun t ↦ γ₁ t * γ₂ t) :=
  ⟨h₁.continuousOn.mul h₂.continuousOn, fun t ht ↦ mul_pos (h₁.pos ht) (h₂.pos ht),
    fun θ hθ ↦ by
      simpa only [mul_one, mul_div_mul_comm] using
        (h₁.tendsto_div_sub hθ).mul (h₂.tendsto_div_sub hθ)⟩

/-- Quotient closure for finite-lag subexponential weights. -/
theorem div {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsFiniteLagSubexponential γ₁)
    (h₂ : IsFiniteLagSubexponential γ₂) : IsFiniteLagSubexponential (fun t ↦ γ₁ t / γ₂ t) := by
  simpa only [div_eq_mul_inv] using h₁.mul h₂.inv

/-- Real power closure $t \mapsto \gamma(t)^\rho$ for any $\rho \in \mathbb{R}$. -/
theorem rpow_const {γ : ℝ → ℝ} (hγ : IsFiniteLagSubexponential γ) (ρ : ℝ) :
    IsFiniteLagSubexponential (fun t ↦ (γ t) ^ ρ) := by
  refine ⟨fun t ht ↦ ((hγ.continuousOn t ht).rpow_const (Or.inl (hγ.ne_zero ht))),
    fun t ht ↦ Real.rpow_pos_of_pos (hγ.pos ht) ρ, fun θ hθ ↦ ?_⟩
  have hlim := ((hγ.tendsto_div_sub hθ).rpow_const (Or.inl one_ne_zero) (p := ρ))
  rw [Real.one_rpow] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max θ 0)] with t ht
  have hp1 : 0 < γ t := hγ.pos ((le_max_right _ _).trans ht)
  have hp2 : 0 < γ (t - θ) := hγ.pos (by linarith [(le_max_left _ _).trans ht])
  exact Real.div_rpow hp2.le hp1.le ρ

private lemma abs_max_div_max_sub_one_le {a₁ a₂ b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    |max a₁ a₂ / max b₁ b₂ - 1| ≤ max |a₁ / b₁ - 1| |a₂ / b₂ - 1| := by
  have hbm : 0 < max b₁ b₂ := lt_max_of_lt_left hb₁
  let ε := max |a₁ / b₁ - 1| |a₂ / b₂ - 1|
  have hε1 : |a₁ - b₁| ≤ ε * b₁ := (div_le_iff₀ hb₁).mp <| by
    have hm : |a₁ / b₁ - 1| ≤ ε := le_max_left _ _
    rw [div_sub' hb₁.ne', mul_one, abs_div, abs_of_pos hb₁] at hm
    exact hm
  have hε2 : |a₂ - b₂| ≤ ε * b₂ := (div_le_iff₀ hb₂).mp <| by
    have hm : |a₂ / b₂ - 1| ≤ ε := le_max_right _ _
    rw [div_sub' hb₂.ne', mul_one, abs_div, abs_of_pos hb₂] at hm
    exact hm
  rw [div_sub' hbm.ne', abs_div, abs_of_pos hbm, mul_one, div_le_iff₀ hbm, abs_le]
  have hu1 : a₁ ≤ (1 + ε) * max b₁ b₂ := by
    have h1 := (abs_le.mp hε1).2
    nlinarith [le_max_left b₁ b₂, abs_nonneg (a₁ / b₁ - 1), le_max_left |a₁ / b₁ - 1| |a₂ / b₂ - 1|]
  have hu2 : a₂ ≤ (1 + ε) * max b₁ b₂ := by
    have h2 := (abs_le.mp hε2).2
    nlinarith [le_max_right b₁ b₂, abs_nonneg (a₂ / b₂ - 1),
      le_max_right |a₁ / b₁ - 1| |a₂ / b₂ - 1|]
  have hl : (1 - ε) * max b₁ b₂ ≤ max a₁ a₂ := by
    rcases le_total b₁ b₂ with h | h
    · rw [max_eq_right h]; exact ((by linarith [(abs_le.mp hε2).1] : (1 - ε) * b₂ ≤ a₂).trans
        (le_max_right _ _))
    · rw [max_eq_left h]; exact ((by linarith [(abs_le.mp hε1).1] : (1 - ε) * b₁ ≤ a₁).trans
        (le_max_left _ _))
  constructor
  · linarith
  · have hmax : max a₁ a₂ ≤ (1 + ε) * max b₁ b₂ := max_le hu1 hu2
    linarith

/-- Every slowly varying function that is continuous and strictly positive on $[0, \infty)$ is
finite-lag subexponential. -/
theorem of_isSlowlyVarying {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hcont : ContinuousOn L (Ici 0)) (hpos : ∀ t ≥ 0, 0 < L t) :
    IsFiniteLagSubexponential L := by
  refine ⟨hcont, hpos, fun θ hθ ↦ ?_⟩
  have hmeas : Measurable (fun t ↦ if 0 ≤ t then L t else 1) := by
    have hext : Continuous fun t : ℝ ↦ L (max t 0) :=
      hcont.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
    have hfun : (fun t ↦ if 0 ≤ t then L t else 1) = fun t ↦ if 0 ≤ t then L (max t 0) else 1 := by
      ext t
      split_ifs with ht
      · rw [max_eq_left ht]
      · rfl
    rw [hfun]
    exact Measurable.ite measurableSet_Ici hext.measurable measurable_const
  have hL' : IsSlowlyVarying (fun t ↦ if 0 ≤ t then L t else 1) :=
    hL.congr ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ by simp [ht])
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hL'.tendstoUniformlyOn_div hmeas (by norm_num : (0 : ℝ) < 1 / 2) (b := 2))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hunif ε hε)
  refine ⟨max T (2 * θ), fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht2θ : 2 * θ ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := (by positivity : 0 ≤ 2 * θ).trans ht2θ
  have hpos_t : 0 < t := (by positivity : 0 < 2 * θ).trans_le ht2θ
  have hc_mem : (t - θ) / t ∈ Icc (1 / 2 : ℝ) 2 :=
    ⟨(le_div_iff₀ hpos_t).mpr (by linarith), (div_le_iff₀ hpos_t).mpr (by linarith)⟩
  have hstep := hT t htT ((t - θ) / t) hc_mem
  have htθ0 : 0 ≤ t - θ := by linarith
  have hmul : (t - θ) / t * t = t - θ := div_mul_cancel₀ _ hpos_t.ne'
  rw [hmul] at hstep
  simp only [htθ0, ht0, ↓reduceIte] at hstep
  simpa only [Real.dist_eq, abs_sub_comm] using hstep

end IsFiniteLagSubexponential

/-- Stretched exponentials $t \mapsto A e^{B t^\alpha}$ ($A > 0$, $B \in \mathbb{R}$,
$0 < \alpha < 1$) are finite-lag subexponential. -/
theorem isFiniteLagSubexponential_exp_rpow {A B α : ℝ} (hA : 0 < A)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsFiniteLagSubexponential (fun t ↦ A * Real.exp (B * t ^ α)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ A * Real.exp (B * t ^ α)) (Ici 0) :=
    continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le))).continuousOn
  refine ⟨hcont, fun t _ ↦ mul_pos hA (Real.exp_pos _), fun θ hθ ↦ ?_⟩
  have hdiff_lim : Tendsto (fun t : ℝ ↦ (t - θ) ^ α - t ^ α) atTop (𝓝 0) := by
    have hmvt : ∀ t ≥ max (θ + 1) 1, |t ^ α - (t - θ) ^ α| ≤ α * θ * (t - θ) ^ (α - 1) := by
      intro t ht
      have htθ : 1 ≤ t - θ := by linarith [(le_max_left _ _).trans ht]
      have hderiv : ∀ s ∈ Icc (t - θ) t,
          HasDerivWithinAt (fun u : ℝ ↦ u ^ α) (α * s ^ (α - 1)) (Icc (t - θ) t) s := fun s hs ↦
        (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hs.1]))).hasDerivWithinAt
      have hbound : ∀ s ∈ Icc (t - θ) t, ‖α * s ^ (α - 1)‖ ≤ α * (t - θ) ^ (α - 1) := by
        intro s hs
        have hpos_s : 0 < s := by linarith [hs.1]
        rw [Real.norm_of_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hpos_s.le _))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) hs.1 (by linarith)) hα0.le
      have hres := (convex_Icc (t - θ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv hbound (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hθ] at hres
      linarith
    have hlim0 : Tendsto (fun t : ℝ ↦ α * θ * (t - θ) ^ (α - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ u ^ (-(1 - α))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (sub_pos.mpr hα1)
      have h2 := (h1.comp (tendsto_atTop_add_const_right atTop (-θ) tendsto_id)).const_mul (α * θ)
      rw [mul_zero] at h2
      exact h2.congr fun t ↦ by
        simp only [Function.comp_apply, id_eq, ← sub_eq_add_neg, neg_sub]
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim0)
    filter_upwards [eventually_ge_atTop (max (θ + 1) 1)] with t ht
    change |(t - θ) ^ α - t ^ α| ≤ α * θ * (t - θ) ^ (α - 1)
    rw [abs_sub_comm]
    exact hmvt t ht
  have hb : Tendsto (fun t : ℝ ↦ B * ((t - θ) ^ α - t ^ α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdiff_lim.const_mul B
  have hexp_lim := (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp hb
  rw [Real.exp_zero] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards with t
  dsimp only [Function.comp_apply]
  rw [mul_div_mul_left _ _ hA.ne', ← Real.exp_sub, mul_sub]

namespace IsFiniteLagSubexponential

/-- Antiderivative ratio convergence: for any finite-lag subexponential $\gamma$ and $\theta > 0$,
$\lim_{t \to +\infty} \bigl(\int_0^{t-\theta} \gamma(s)\,ds\bigr) /
  \bigl(\int_0^t \gamma(s)\,ds\bigr) = 1$,
and $\lim_{t \to +\infty} \bigl(c + \int_0^{t-\theta} \gamma(s)\,ds\bigr) /
  \bigl(c + \int_0^t \gamma(s)\,ds\bigr) = 1$ for any $c \ge 0$. -/
theorem tendsto_integral_sub_div_integral {γ : ℝ → ℝ} (hγ : IsFiniteLagSubexponential γ)
    {c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 < θ) :
    Tendsto (fun t ↦ (c + ∫ s in (0 : ℝ)..(t - θ), γ s) / (c + ∫ s in (0 : ℝ)..t, γ s))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := max (4 * θ / ε + 1) (θ + 1)
  have hM_pos : 0 < M := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hγ.eventually_bounds_add 0 |>.and
    (hγ.eventually_bounds_sub M))
  refine ⟨max T M, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have htM : M ≤ t := (le_max_right _ _).trans ht
  have htθ : 0 ≤ t - θ := by linarith [show θ + 1 ≤ M from le_max_right _ _]
  have ht0 : 0 ≤ t := hM_pos.le.trans htM
  have hsub_M : ∀ u ∈ Icc 0 M, (1 / 2) * γ t ≤ γ (t - u) ∧ γ (t - u) ≤ 2 * γ t :=
    (hT t htT).2
  have hint_M : IntervalIntegrable γ volume (t - M) t :=
    hγ.intervalIntegrable (by linarith) ht0
  have hint_θ : IntervalIntegrable γ volume (t - θ) t := hγ.intervalIntegrable htθ ht0
  have hden_ge : (M / 2) * γ t ≤ c + ∫ s in (0 : ℝ)..t, γ s := by
    have hlow1 : (M / 2) * γ t ≤ ∫ s in (t - M)..t, γ s := by
      have h := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_M
        fun s hs ↦ (hsub_M (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1.trans_eq
          (by rw [sub_sub_cancel])
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h
      linarith
    have h0 : 0 ≤ ∫ s in (0 : ℝ)..(t - M), γ s :=
      intervalIntegral.integral_nonneg (by linarith) fun s hs ↦ (hγ.pos hs.1).le
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hγ.intervalIntegrable le_rfl (by linarith)) hint_M
    linarith
  have hden_pos : 0 < c + ∫ s in (0 : ℝ)..t, γ s :=
    lt_of_lt_of_le (mul_pos (half_pos hM_pos) (hγ.pos ht0)) hden_ge
  have hnum_diff : (c + ∫ s in (0 : ℝ)..t, γ s) - (c + ∫ s in (0 : ℝ)..(t - θ), γ s) =
      ∫ s in (t - θ)..t, γ s := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hγ.intervalIntegrable le_rfl htθ) hint_θ
    linarith
  have hdiff_nonneg : 0 ≤ ∫ s in (t - θ)..t, γ s :=
    intervalIntegral.integral_nonneg (by linarith) fun s hs ↦ (hγ.pos (htθ.trans hs.1)).le
  have hdiff_le : ∫ s in (t - θ)..t, γ s ≤ 2 * θ * γ t := by
    have h := intervalIntegral.integral_mono_on (by linarith) hint_θ intervalIntegrable_const
      fun s hs ↦ by
        have hθM : t - s ∈ Icc 0 M :=
          ⟨by linarith [hs.2], by linarith [hs.1, show θ + 1 ≤ M from le_max_right _ _]⟩
        simpa only [sub_sub_cancel] using (hsub_M (t - s) hθM).2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h
    linarith
  rw [Real.dist_eq, div_sub' hden_pos.ne', abs_div, abs_of_pos hden_pos, mul_one, abs_sub_comm,
    hnum_diff, abs_of_nonneg hdiff_nonneg, div_lt_iff₀ hden_pos]
  have hεM : 4 * θ < ε * M := by
    have hM1 : 4 * θ / ε < M := by linarith [le_max_left (4 * θ / ε + 1) (θ + 1)]
    rw [div_lt_iff₀ hε] at hM1
    linarith
  have hγt_pos : 0 < γ t := hγ.pos ht0
  calc ∫ s in (t - θ)..t, γ s ≤ 2 * θ * γ t := hdiff_le
    _ = ((4 * θ) / 2) * γ t := by ring
    _ < ((ε * M) / 2) * γ t := by nlinarith
    _ = ε * ((M / 2) * γ t) := by ring
    _ ≤ ε * (c + ∫ s in (0 : ℝ)..t, γ s) := mul_le_mul_of_nonneg_left hden_ge hε.le

/-- Positive-offset antiderivative closure: for $c > 0$,
$t \mapsto c + \int_0^t \gamma(s)\,ds$ is finite-lag subexponential. -/
theorem isFiniteLagSubexponential_const_add_integral {γ : ℝ → ℝ}
    (hγ : IsFiniteLagSubexponential γ) {c : ℝ} (hc : 0 < c) :
    IsFiniteLagSubexponential (fun t ↦ c + ∫ s in (0 : ℝ)..t, γ s) := by
  refine ⟨continuousOn_const.add hγ.continuousOn_integral_Ici, fun t ht ↦ ?_,
    fun θ hθ ↦ hγ.tendsto_integral_sub_div_integral hc.le hθ⟩
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, γ s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ (hγ.pos hs.1).le
  linarith

/-- Tail-integral closure: if $\gamma$ is integrable on $(0, \infty)$, then
$t \mapsto \int_t^\infty \gamma(s)\,ds$ is finite-lag subexponential. -/
theorem tailIntegral {γ : ℝ → ℝ} (hγ : IsFiniteLagSubexponential γ)
    (hint : IntegrableOn γ (Ioi 0)) :
    IsFiniteLagSubexponential (fun t ↦ ∫ s in Ioi t, γ s) := by
  have heq_Ioi : ∀ t ≥ (0 : ℝ), ∫ s in Ioi t, γ s =
      (∫ s in Ioi 0, γ s) - ∫ s in (0 : ℝ)..t, γ s := fun t ht ↦ by
    have hadd := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ht))
    rw [Ioc_union_Ioi_eq_Ioi ht, ← intervalIntegral.integral_of_le ht] at hadd
    linarith
  have hcont : ContinuousOn (fun t ↦ ∫ s in Ioi t, γ s) (Ici 0) :=
    (continuousOn_const.sub hγ.continuousOn_integral_Ici).congr fun t ht ↦ heq_Ioi t ht
  have hpos : ∀ t ≥ (0 : ℝ), 0 < ∫ s in Ioi t, γ s := fun t ht ↦ by
    have hsub : Icc t (t + 1) ⊆ Ici 0 := fun _ hs ↦ ht.trans hs.1
    obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨t, left_mem_Icc.mpr (by linarith)⟩
      (hγ.continuousOn.mono hsub)
    have h1 : ∫ _ in t..(t + 1), γ m ≤ ∫ s in t..(t + 1), γ s :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hγ.intervalIntegrable ht (by linarith)) fun _ hs ↦ hm_min hs
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul,
      intervalIntegral.integral_of_le (by linarith)] at h1
    have hlow : 0 < ∫ s in Ioc t (t + 1), γ s := (hγ.pos (ht.trans hm_mem.1)).trans_le h1
    have hsplit := setIntegral_union (s := Ioc t (t + 1)) (t := Ioi (t + 1))
      Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hint.mono_set (Ioi_subset_Ioi ht)).mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi (by linarith)))
    rw [Ioc_union_Ioi_eq_Ioi (by linarith : t ≤ t + 1)] at hsplit
    have hnn : 0 ≤ ∫ s in Ioi (t + 1), γ s := setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      (hγ.pos (by linarith [ht, hs.out])).le
    linarith
  refine ⟨hcont, hpos, fun θ hθ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := max (4 * θ / ε + 1) 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((hγ.eventually_bounds_add M).and (hγ.eventually_bounds_sub θ))
  refine ⟨max T θ, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have htθ : 0 ≤ t - θ := by linarith [(le_max_right _ _).trans ht]
  have ht0 : 0 ≤ t := htθ.trans (by linarith)
  have hadd_M := (hT t htT).1
  have hsub_θ := (hT t htT).2
  have hden_ge : (M / 2) * γ t ≤ ∫ s in Ioi t, γ s := by
    have h := intervalIntegral.integral_mono_on (a := t) (b := t + M) (by linarith)
      intervalIntegrable_const (hγ.intervalIntegrable ht0 (by linarith)) fun s hs ↦
        (hadd_M (s - t) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.trans_eq
          (by rw [add_sub_cancel])
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h
    have hsplit := setIntegral_union (s := Ioc t (t + M)) (t := Ioi (t + M))
      Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hint.mono_set (Ioi_subset_Ioi ht0)).mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi (add_nonneg ht0 hM_pos.le)))
    rw [Ioc_union_Ioi_eq_Ioi (le_add_of_nonneg_right hM_pos.le),
      ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hM_pos.le)] at hsplit
    have hnn : 0 ≤ ∫ s in Ioi (t + M), γ s := setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      (hγ.pos (by linarith [ht0, mem_Ioi.mp hs])).le
    linarith
  have hdiff : (∫ s in Ioi (t - θ), γ s) - (∫ s in Ioi t, γ s) = ∫ s in (t - θ)..t, γ s := by
    rw [heq_Ioi (t - θ) htθ, heq_Ioi t ht0]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hγ.intervalIntegrable le_rfl htθ) (hγ.intervalIntegrable htθ ht0)]
  have hdiff_nn : 0 ≤ ∫ s in (t - θ)..t, γ s :=
    intervalIntegral.integral_nonneg (by linarith) fun s hs ↦ (hγ.pos (htθ.trans hs.1)).le
  have hdiff_le : ∫ s in (t - θ)..t, γ s ≤ 2 * θ * γ t := by
    have h := intervalIntegral.integral_mono_on (by linarith) (hγ.intervalIntegrable htθ ht0)
      intervalIntegrable_const fun s hs ↦ by
        simpa only [sub_sub_cancel] using
          (hsub_θ (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h
    linarith
  have hden_pos : 0 < ∫ s in Ioi t, γ s := hpos t ht0
  rw [Real.dist_eq, div_sub' hden_pos.ne', abs_div, abs_of_pos hden_pos, mul_one, hdiff,
    abs_of_nonneg hdiff_nn, div_lt_iff₀ hden_pos]
  have hεM : 4 * θ < ε * M := by
    have hM1 : 4 * θ / ε < M := by linarith [le_max_left (4 * θ / ε + 1) 1]
    rw [div_lt_iff₀ hε] at hM1; linarith
  have hγt_pos : 0 < γ t := hγ.pos ht0
  have hlt : 2 * θ * γ t < ε * ((M / 2) * γ t) := by nlinarith
  exact hdiff_le.trans_lt (hlt.trans_le (mul_le_mul_of_nonneg_left hden_ge hε.le))

/-- Pointwise maximum closure for finite-lag subexponential weights. -/
theorem max {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsFiniteLagSubexponential γ₁)
    (h₂ : IsFiniteLagSubexponential γ₂) :
    IsFiniteLagSubexponential (fun t ↦ max (γ₁ t) (γ₂ t)) := by
  refine ⟨by simpa only [← sup_eq_maxDefault] using h₁.continuousOn.sup h₂.continuousOn,
    fun t ht ↦ lt_max_of_lt_left (h₁.pos ht), fun θ hθ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (h₁.tendsto_div_sub hθ) ε hε
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp (h₂.tendsto_div_sub hθ) ε hε
  refine ⟨Max.max (Max.max T₁ T₂) 0, fun t ht ↦ ?_⟩
  have h1 := hT₁ t ((le_max_left _ _).trans ((le_max_left _ _).trans ht))
  have h2 := hT₂ t ((le_max_right _ _).trans ((le_max_left _ _).trans ht))
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  rw [Real.dist_eq] at h1 h2 ⊢
  exact (abs_max_div_max_sub_one_le (h₁.pos ht0) (h₂.pos ht0)).trans_lt (max_lt h1 h2)

/-- Pointwise minimum closure for finite-lag subexponential weights. -/
theorem min {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsFiniteLagSubexponential γ₁)
    (h₂ : IsFiniteLagSubexponential γ₂) :
    IsFiniteLagSubexponential (fun t ↦ min (γ₁ t) (γ₂ t)) := by
  have hinv := (h₁.inv.max h₂.inv).inv
  refine ⟨by simpa only [← inf_eq_minDefault] using h₁.continuousOn.inf h₂.continuousOn,
    fun t ht ↦ lt_min (h₁.pos ht) (h₂.pos ht), fun θ hθ ↦ ?_⟩
  refine (hinv.tendsto_div_sub hθ).congr' ((eventually_ge_atTop (Max.max θ 0)).mono fun t ht ↦ ?_)
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have htθ : 0 ≤ t - θ := by linarith [(le_max_left θ 0).trans ht]
  have hmin_eq (u : ℝ) (hu : 0 ≤ u) :
      (Max.max (γ₁ u)⁻¹ (γ₂ u)⁻¹)⁻¹ = Min.min (γ₁ u) (γ₂ u) := by
    rcases le_total (γ₁ u) (γ₂ u) with hle | hle
    · rw [max_eq_left (inv_anti₀ (h₁.pos hu) hle), inv_inv, min_eq_left hle]
    · rw [max_eq_right (inv_anti₀ (h₂.pos hu) hle), inv_inv, min_eq_right hle]
  rw [hmin_eq (t - θ) htθ, hmin_eq t ht0]

end IsFiniteLagSubexponential

/-- The exponential function $t \mapsto e^t$ is not finite-lag subexponential. -/
theorem not_isFiniteLagSubexponential_exp : ¬ IsFiniteLagSubexponential Real.exp := by
  intro h
  have hlim := h.tendsto_div_sub one_pos
  have heq : (fun t : ℝ ↦ Real.exp (t - 1) / Real.exp t) = fun _ ↦ Real.exp (-1) := by
    ext t; rw [← Real.exp_sub]; congr 1; ring
  rw [heq] at hlim
  have h1 := tendsto_nhds_unique hlim tendsto_const_nhds
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

/-- The decaying exponential $t \mapsto e^{-t}$ is not finite-lag subexponential. -/
theorem not_isFiniteLagSubexponential_exp_neg :
    ¬ IsFiniteLagSubexponential (fun t ↦ Real.exp (-t)) := fun h ↦
  not_isFiniteLagSubexponential_exp (by simpa only [Real.exp_neg, inv_inv] using h.inv)

/-- Non-vacuity witness for `IsFiniteLagSubexponential`. -/
theorem exists_isFiniteLagSubexponential : ∃ γ : ℝ → ℝ, IsFiniteLagSubexponential γ :=
  ⟨fun _ ↦ 1, isFiniteLagSubexponential_const one_pos⟩

/-- Non-tautology witness for `IsFiniteLagSubexponential`. -/
theorem exists_not_isFiniteLagSubexponential : ∃ γ : ℝ → ℝ, ¬ IsFiniteLagSubexponential γ :=
  ⟨Real.exp, not_isFiniteLagSubexponential_exp⟩

end Asymptotics
