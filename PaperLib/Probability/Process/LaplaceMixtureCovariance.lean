/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Laplace-Mixture Stationary Covariance Kernels and Fluctuation-Dissipation Relations

This module develops the theory of completely monotone stationary covariance functions represented
as Laplace transforms of finite positive spectral measures on $[0, \infty)$, together with their
companion relaxation response functions, fluctuation-dissipation identities, positive-semidefinite
kernel structure, and asymptotic Cesàro cross-covariance inequalities:

1. **Laplace-mixture covariance and response functions**: for an asymptotic floor $c_\infty \in
   \mathbb{R}$ and a measure $\mu$ on $\mathbb{R}$,
   `laplaceMixtureCov cInf μ τ = cInf + ∫ a, Real.exp (-a * τ) ∂μ` and
   `laplaceMixtureResp μ τ = ∫ a, a * Real.exp (-a * τ) ∂μ`, with endpoint evaluations,
   monotonicity on $[0, \infty)$, and exponential convergence to $c_\infty$ under a spectral gap
   $\mu((-\infty, \iota)) = 0$ ($\iota > 0$).
2. **Fluctuation-dissipation relation and integrated response**: for every finite measure $\mu$
   concentrated on $[0, \infty)$ and every lag $\tau > 0$, `laplaceMixtureCov cInf μ` is
   differentiable at $\tau$ with derivative `-laplaceMixtureResp μ τ`, yielding the integrated
   fluctuation-dissipation identity on compact subintervals of $(0, \infty)$ as well as global
   increment Lipschitz bounds when $\int a\,\mathrm{d}\mu(a) < \infty$.
3. **Positive-semidefinite covariance kernel and asymptotic Cesàro variance bound**: for
   $c_\infty \ge 0$ and $\mu$ finite and concentrated on $[0, \infty)$,
   `(t, s) ↦ laplaceMixtureCov cInf μ |t - s|` satisfies `ProbabilityTheory.IsCovarianceKernel`,
   and any $L^2$ process asymptotically governed by a time-translation-invariant covariance limit
   $c_{\mathrm{tti}}(\tau) \to c_\infty$ and cross-correlation limit $c_*$ satisfies the intrinsic
   variance inequality $\mathbb{E}[X_*^2] + c_\infty - 2 c_* \ge 0$.
4. **Sharpness and saturation witnesses**: exact single-mode Ornstein-Uhlenbeck evaluation for a
   weighted Dirac spectral measure and failure of decay to $c_\infty$ at zero spectral gap.

## Main declarations

* `ProbabilityTheory.laplaceMixtureCov`, `ProbabilityTheory.laplaceMixtureResp`: Laplace-mixture
  stationary covariance and companion response functions.
* `ProbabilityTheory.laplaceMixtureCov_zero`, `ProbabilityTheory.laplaceMixtureCov_zero_sub`,
  `ProbabilityTheory.antitoneOn_laplaceMixtureCov`,
  `ProbabilityTheory.laplaceMixtureCov_sub_le_exp`,
  `ProbabilityTheory.tendsto_laplaceMixtureCov_atTop`: endpoint mass, monotonicity, and spectral-gap
  exponential convergence.
* `ProbabilityTheory.hasDerivAt_laplaceMixtureCov`, `ProbabilityTheory.deriv_laplaceMixtureCov`,
  `ProbabilityTheory.neg_deriv_laplaceMixtureCov`,
  `ProbabilityTheory.intervalIntegral_laplaceMixtureResp`,
  `ProbabilityTheory.abs_laplaceMixtureCov_sub_le`,
  `ProbabilityTheory.two_mul_laplaceMixtureCov_zero_sub_le`: fluctuation-dissipation theorem,
  integrated response, and increment Lipschitz bounds.
* `ProbabilityTheory.isCovarianceKernel_exp_neg_mul_abs_sub`,
  `ProbabilityTheory.isCovarianceKernel_laplaceMixtureCov`: positive-semidefinite kernel property.
* `ProbabilityTheory.nonneg_secondMoment_add_ttiInf_sub_two_mul_crossLim`: asymptotic Cesàro
  positive-semidefiniteness bound for approximately stationary $L^2$ processes.
* `ProbabilityTheory.laplaceMixtureCov_smul_dirac`,
  `ProbabilityTheory.laplaceMixtureResp_smul_dirac`,
  `ProbabilityTheory.not_tendsto_laplaceMixtureCov_dirac_zero`: single-mode saturation and
  zero-gap counterexample.

## References

* Ramakrishna Tipireddy, Panos Stinis, Alexandre M. Tartakovsky, *Time-dependent stochastic
  basis adaptation for uncertainty quantification*, arXiv:2103.03316 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal Matrix

namespace ProbabilityTheory

/-! ### Private analytic helpers -/

section Helpers

private lemma mul_exp_neg_mul_le_div {a x r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hx : r ≤ x) :
    a * Real.exp (-a * x) ≤ 1 / r := by
  have h1 : a * r ≤ Real.exp (a * x) := by
    calc
      a * r ≤ a * x := mul_le_mul_of_nonneg_left hx ha
      _ ≤ a * x + 1 := le_add_of_nonneg_right zero_le_one
      _ ≤ Real.exp (a * x) := Real.add_one_le_exp (a * x)
  rw [le_div_iff₀ hr]
  calc
    a * Real.exp (-a * x) * r = (a * r) * Real.exp (-a * x) := by ring
    _ ≤ Real.exp (a * x) * Real.exp (-a * x) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero

private lemma abs_exp_neg_sub_exp_neg_le {a t s : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |Real.exp (-a * t) - Real.exp (-a * s)| ≤ a * |t - s| := by
  wlog hle : s ≤ t generalizing s t
  · rw [abs_sub_comm (Real.exp _), abs_sub_comm t s]
    exact this hs ht (le_of_not_ge hle)
  have hdiff : 0 ≤ t - s := sub_nonneg.mpr hle
  have hexp_le : Real.exp (-a * t) ≤ Real.exp (-a * s) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hexp_le), neg_sub, abs_of_nonneg hdiff]
  calc
    Real.exp (-a * s) - Real.exp (-a * t)
      = Real.exp (-a * s) * (1 - Real.exp (-a * (t - s))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]
          ring_nf
    _ ≤ 1 * (a * (t - s)) := by
          refine mul_le_mul ?_ ?_ (sub_nonneg.mpr ?_) zero_le_one
          · exact Real.exp_le_one_iff.mpr (by nlinarith)
          · linarith [Real.add_one_le_exp (-a * (t - s))]
          · exact Real.exp_le_one_iff.mpr (by nlinarith)
    _ = a * (t - s) := one_mul _

private lemma exp_neg_mul_abs_sub_eq_add_integral {a u w M : ℝ} (ha : 0 < a) (hu0 : 0 ≤ u)
    (hw0 : 0 ≤ w) (huM : u ≤ M) :
    Real.exp (-a * |u - w|) =
      Real.exp (-a * (u + w)) +
        2 * a * ∫ r in (0 : ℝ)..M,
          (Icc (0 : ℝ) u).indicator (fun r ↦ Real.exp (-a * (u - r))) r *
            (Icc (0 : ℝ) w).indicator (fun r ↦ Real.exp (-a * (w - r))) r := by
  set m := min u w
  have hm0 : 0 ≤ m := le_min hu0 hw0
  have hmM : m ≤ M := (min_le_left u w).trans huM
  have hind_eq :
      (fun r : ℝ ↦
        (Icc (0 : ℝ) u).indicator (fun r ↦ Real.exp (-a * (u - r))) r *
          (Icc (0 : ℝ) w).indicator (fun r ↦ Real.exp (-a * (w - r))) r) =
      (Icc (0 : ℝ) m).indicator (fun r ↦ Real.exp (-a * (u + w - 2 * r))) := by
    ext r
    by_cases hru : r ∈ Icc (0 : ℝ) u <;> by_cases hrw : r ∈ Icc (0 : ℝ) w
    · have hrm : r ∈ Icc (0 : ℝ) m := ⟨hru.1, le_min hru.2 hrw.2⟩
      rw [indicator_of_mem hru, indicator_of_mem hrw, indicator_of_mem hrm, ← Real.exp_add]
      congr 1
      ring
    · have hrm : r ∉ Icc (0 : ℝ) m := fun h ↦ hrw ⟨h.1, h.2.trans (min_le_right u w)⟩
      rw [indicator_of_notMem hrw, mul_zero, indicator_of_notMem hrm]
    · have hrm : r ∉ Icc (0 : ℝ) m := fun h ↦ hru ⟨h.1, h.2.trans (min_le_left u w)⟩
      rw [indicator_of_notMem hru, zero_mul, indicator_of_notMem hrm]
    · have hrm : r ∉ Icc (0 : ℝ) m := fun h ↦ hru ⟨h.1, h.2.trans (min_le_left u w)⟩
      rw [indicator_of_notMem hru, zero_mul, indicator_of_notMem hrm]
  rw [hind_eq]
  have hsplit :
      ∫ r in (0 : ℝ)..M, (Icc (0 : ℝ) m).indicator (fun r ↦ Real.exp (-a * (u + w - 2 * r))) r =
        ∫ r in (0 : ℝ)..m, Real.exp (-a * (u + w - 2 * r)) := by
    have hcont : Continuous (fun r : ℝ ↦ Real.exp (-a * (u + w - 2 * r))) := by fun_prop
    have hint1 : IntervalIntegrable
        (fun r ↦ (Icc (0 : ℝ) m).indicator (fun r ↦ Real.exp (-a * (u + w - 2 * r))) r)
        volume 0 m := by
      refine (hcont.intervalIntegrable 0 m).congr ?_
      intro r hr
      rw [uIoc_of_le hm0] at hr
      have hrm : r ∈ Icc (0 : ℝ) m := ⟨hr.1.le, hr.2⟩
      exact (indicator_of_mem hrm (fun r : ℝ ↦ Real.exp (-a * (u + w - 2 * r)))).symm
    have hint2 : IntervalIntegrable
        (fun r ↦ (Icc (0 : ℝ) m).indicator (fun r ↦ Real.exp (-a * (u + w - 2 * r))) r)
        volume m M := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
      intro r hr
      rw [uIoc_of_le hmM] at hr
      have hnot : r ∉ Icc (0 : ℝ) m := fun h ↦ hr.1.not_ge h.2
      exact (indicator_of_notMem hnot (fun r : ℝ ↦ Real.exp (-a * (u + w - 2 * r)))).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hz : ∫ r in m..M,
        (Icc (0 : ℝ) m).indicator (fun r ↦ Real.exp (-a * (u + w - 2 * r))) r = 0 := by
      rw [intervalIntegral.integral_of_le hmM]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      have hnot : r ∉ Icc (0 : ℝ) m := fun hm_mem ↦ hr.1.not_ge hm_mem.2
      exact indicator_of_notMem hnot (fun r : ℝ ↦ Real.exp (-a * (u + w - 2 * r)))
    rw [hz, add_zero]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with r hr
    rw [uIoc_of_le hm0] at hr
    have hrm : r ∈ Icc (0 : ℝ) m := ⟨hr.1.le, hr.2⟩
    exact indicator_of_mem hrm (fun r : ℝ ↦ Real.exp (-a * (u + w - 2 * r)))
  rw [hsplit]
  have hprim : ∀ r ∈ uIcc (0 : ℝ) m,
      HasDerivAt (fun x : ℝ ↦ (2 * a)⁻¹ * Real.exp (-a * (u + w - 2 * x)))
        (Real.exp (-a * (u + w - 2 * r))) r := by
    intro r _
    have hd : HasDerivAt (fun x : ℝ ↦ -a * (u + w - 2 * x)) (2 * a) r := by
      convert (((hasDerivAt_id r).const_mul (-2 : ℝ)).const_add (u + w)).const_mul (-a) using 1
      · ext x
        simp only [id_eq]
        ring
      · ring
    convert hd.exp.const_mul (2 * a)⁻¹ using 1
    have hne : 2 * a ≠ 0 := by positivity
    field_simp [hne]
  have hint_cont : Continuous (fun r : ℝ ↦ Real.exp (-a * (u + w - 2 * r))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hint_cont.intervalIntegrable 0 m)]
  have hne : 2 * a ≠ 0 := by positivity
  have habs : u + w - 2 * m = |u - w| := by
    simp only [m]
    rcases le_total u w with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [habs]
  field_simp [hne]
  ring_nf

end Helpers

/-! ### Definitions and basic properties -/

/-- Stationary covariance function represented as an asymptotic floor `cInf` plus the Laplace
transform of a spectral measure `μ` at lag `τ`:
`c(τ) = cInf + ∫ a, exp(-a τ) dμ(a)`. -/
noncomputable def laplaceMixtureCov (cInf : ℝ) (μ : Measure ℝ) (τ : ℝ) : ℝ :=
  cInf + ∫ a, Real.exp (-a * τ) ∂μ

theorem laplaceMixtureCov_def (cInf : ℝ) (μ : Measure ℝ) :
    laplaceMixtureCov cInf μ = fun τ ↦ cInf + ∫ a, Real.exp (-a * τ) ∂μ := by
  rfl

theorem laplaceMixtureCov_apply (cInf : ℝ) (μ : Measure ℝ) (τ : ℝ) :
    laplaceMixtureCov cInf μ τ = cInf + ∫ a, Real.exp (-a * τ) ∂μ := by
  rfl

/-- Companion relaxation response function given by the first-moment Laplace transform of the
spectral measure `μ` at lag `τ`:
`r(τ) = ∫ a, a exp(-a τ) dμ(a)`. -/
noncomputable def laplaceMixtureResp (μ : Measure ℝ) (τ : ℝ) : ℝ :=
  ∫ a, a * Real.exp (-a * τ) ∂μ

theorem laplaceMixtureResp_def (μ : Measure ℝ) :
    laplaceMixtureResp μ = fun τ ↦ ∫ a, a * Real.exp (-a * τ) ∂μ := by
  rfl

theorem laplaceMixtureResp_apply (μ : Measure ℝ) (τ : ℝ) :
    laplaceMixtureResp μ τ = ∫ a, a * Real.exp (-a * τ) ∂μ := by
  rfl

/-- For a finite measure `μ` concentrated on `[0, ∞)` and any nonnegative lag `τ ≥ 0`, the
exponential Laplace kernel `a ↦ exp(-a τ)` is `μ`-integrable. -/
theorem integrable_exp_neg_mul_of_ae_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ]
    (ha : ∀ᵐ a ∂μ, 0 ≤ a) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun a ↦ Real.exp (-a * τ)) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
  filter_upwards [ha] with a ha0
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- At zero lag `τ = 0`, the Laplace-mixture covariance equals `cInf + μ.real Set.univ`. -/
theorem laplaceMixtureCov_zero (μ : Measure ℝ) (cInf : ℝ) :
    laplaceMixtureCov cInf μ 0 = cInf + μ.real Set.univ := by
  simp [laplaceMixtureCov]

/-- The total relaxation amplitude `c(0) - cInf` equals the spectral mass `μ.real Set.univ`. -/
theorem laplaceMixtureCov_zero_sub (μ : Measure ℝ) (cInf : ℝ) :
    laplaceMixtureCov cInf μ 0 - cInf = μ.real Set.univ := by
  rw [laplaceMixtureCov_zero, add_sub_cancel_left]

/-- At every lag `τ`, `laplaceMixtureCov cInf μ τ - cInf` is nonnegative. -/
theorem laplaceMixtureCov_sub_cInf_nonneg (cInf : ℝ) (μ : Measure ℝ) (τ : ℝ) :
    0 ≤ laplaceMixtureCov cInf μ τ - cInf := by
  rw [laplaceMixtureCov_apply, add_sub_cancel_left]
  exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- The Laplace-mixture covariance is bounded below by its asymptotic floor `cInf`. -/
theorem laplaceMixtureCov_ge_cInf (cInf : ℝ) (μ : Measure ℝ) (τ : ℝ) :
    cInf ≤ laplaceMixtureCov cInf μ τ :=
  sub_nonneg.mp (laplaceMixtureCov_sub_cInf_nonneg cInf μ τ)

/-- When the spectral measure `μ` is concentrated on `[0, ∞)`, the companion response function is
nonnegative at every lag `τ`. -/
theorem laplaceMixtureResp_nonneg {μ : Measure ℝ} (ha : ∀ᵐ a ∂μ, 0 ≤ a) (τ : ℝ) :
    0 ≤ laplaceMixtureResp μ τ := by
  rw [laplaceMixtureResp_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ha] with a ha0 using mul_nonneg ha0 (Real.exp_pos _).le

/-- On `[0, ∞)`, `laplaceMixtureCov cInf μ` is antitone when `μ` is finite and concentrated on
`[0, ∞)`. -/
theorem antitoneOn_laplaceMixtureCov {μ : Measure ℝ} [IsFiniteMeasure μ] (ha : ∀ᵐ a ∂μ, 0 ≤ a)
    (cInf : ℝ) : AntitoneOn (laplaceMixtureCov cInf μ) (Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hle
  simp only [laplaceMixtureCov_apply, add_le_add_iff_left]
  refine integral_mono_ae (integrable_exp_neg_mul_of_ae_nonneg ha hτ₂)
    (integrable_exp_neg_mul_of_ae_nonneg ha hτ₁) ?_
  filter_upwards [ha] with a ha0
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Under a spectral lower bound `ι ≤ a` (`0 ≤ ι`) almost everywhere under `μ`, the excess
covariance `laplaceMixtureCov cInf μ τ - cInf` decays at rate `exp(-ι τ)` for all `τ ≥ 0`. -/
theorem laplaceMixtureCov_sub_le_exp {μ : Measure ℝ} [IsFiniteMeasure μ] {ι : ℝ} (hι : 0 ≤ ι)
    (ha : ∀ᵐ a ∂μ, ι ≤ a) (cInf : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    laplaceMixtureCov cInf μ τ - cInf ≤ μ.real Set.univ * Real.exp (-ι * τ) := by
  have ha0 : ∀ᵐ a ∂μ, 0 ≤ a := by filter_upwards [ha] with a h using hι.trans h
  rw [laplaceMixtureCov_apply, add_sub_cancel_left]
  calc
    ∫ a, Real.exp (-a * τ) ∂μ ≤ ∫ _, Real.exp (-ι * τ) ∂μ := by
      refine integral_mono_ae (integrable_exp_neg_mul_of_ae_nonneg ha0 hτ)
        (integrable_const _) ?_
      filter_upwards [ha] with a ha_ge
      exact Real.exp_le_exp.mpr (by nlinarith)
    _ = μ.real Set.univ * Real.exp (-ι * τ) := by
      rw [integral_const, smul_eq_mul]

/-- Under a strict spectral gap `0 < ι` with `ι ≤ a` almost everywhere under finite `μ`,
`laplaceMixtureCov cInf μ τ` converges to `cInf` as `τ → ∞`. -/
theorem tendsto_laplaceMixtureCov_atTop {μ : Measure ℝ} [IsFiniteMeasure μ] {ι : ℝ} (hι : 0 < ι)
    (ha : ∀ᵐ a ∂μ, ι ≤ a) (cInf : ℝ) :
    Tendsto (laplaceMixtureCov cInf μ) atTop (nhds cInf) := by
  have hexp : Tendsto (fun τ : ℝ ↦ cInf + μ.real Set.univ * Real.exp (-ι * τ)) atTop
      (nhds (cInf + μ.real Set.univ * 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hι))
  rw [mul_zero, add_zero] at hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · exact Eventually.of_forall (laplaceMixtureCov_ge_cInf cInf μ)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    linarith [laplaceMixtureCov_sub_le_exp hι.le ha cInf hτ]

/-! ### Fluctuation-dissipation theorem and Lipschitz regularity -/

/-- For a finite measure `μ` concentrated on `[0, ∞)` and any strictly positive lag `τ > 0`,
`a ↦ a * exp(-a τ)` is `μ`-integrable. -/
theorem integrable_mul_exp_neg_mul_of_pos {μ : Measure ℝ} [IsFiniteMeasure μ]
    (ha : ∀ᵐ a ∂μ, 0 ≤ a) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun a ↦ a * Real.exp (-a * τ)) μ := by
  refine Integrable.mono' (integrable_const (1 / τ)) (by fun_prop) ?_
  filter_upwards [ha] with a ha0
  rw [Real.norm_of_nonneg (mul_nonneg ha0 (Real.exp_pos _).le)]
  exact mul_exp_neg_mul_le_div ha0 hτ le_rfl

/-- **Fluctuation-dissipation derivative identity**: for any finite measure `μ` concentrated on
`[0, ∞)` and every `τ > 0`, `laplaceMixtureCov cInf μ` has derivative `-laplaceMixtureResp μ τ`
at `τ`. -/
theorem hasDerivAt_laplaceMixtureCov {μ : Measure ℝ} [IsFiniteMeasure μ] (ha : ∀ᵐ a ∂μ, 0 ≤ a)
    (cInf : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (laplaceMixtureCov cInf μ) (-laplaceMixtureResp μ τ) τ := by
  have hr : 0 < τ / 2 := half_pos hτ
  have hs_nhds : Metric.ball τ (τ / 2) ∈ nhds τ := Metric.ball_mem_nhds τ hr
  have hF_meas : ∀ᶠ x in nhds τ, AEStronglyMeasurable (fun a : ℝ ↦ Real.exp (-a * x)) μ :=
    Eventually.of_forall fun x ↦
      (by fun_prop : Continuous fun a : ℝ ↦ Real.exp (-a * x)).aestronglyMeasurable
  have hF_int : Integrable (fun a : ℝ ↦ Real.exp (-a * τ)) μ :=
    integrable_exp_neg_mul_of_ae_nonneg ha hτ.le
  have hF'_meas : AEStronglyMeasurable (fun a : ℝ ↦ -(a * Real.exp (-a * τ))) μ := by fun_prop
  have h_bound : ∀ᵐ a ∂μ, ∀ x ∈ Metric.ball τ (τ / 2),
      ‖-(a * Real.exp (-a * x))‖ ≤ 1 / (τ / 2) := by
    filter_upwards [ha] with a ha0 x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hx_ge : τ / 2 ≤ x := by linarith [abs_lt.mp hx]
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg ha0 (Real.exp_pos _).le)]
    exact mul_exp_neg_mul_le_div ha0 hr hx_ge
  have h_diff : ∀ᵐ a ∂μ, ∀ x ∈ Metric.ball τ (τ / 2),
      HasDerivAt (fun y : ℝ ↦ Real.exp (-a * y)) (-(a * Real.exp (-a * x))) x := by
    refine Eventually.of_forall fun a x _ ↦ ?_
    have hd : HasDerivAt (fun y : ℝ ↦ -a * y) (-a) x := by
      simpa using (hasDerivAt_id x).const_mul (-a)
    convert hd.exp using 1
    ring
  have hmain : HasDerivAt (fun x ↦ ∫ a, Real.exp (-a * x) ∂μ)
      (∫ a, -(a * Real.exp (-a * τ)) ∂μ) τ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
      h_bound (integrable_const _) h_diff).2
  have hconst := (hasDerivAt_const τ cInf).add hmain
  rw [zero_add, integral_neg] at hconst
  exact hconst

/-- Pointwise `deriv` form of the fluctuation-dissipation theorem at `τ > 0`. -/
theorem deriv_laplaceMixtureCov {μ : Measure ℝ} [IsFiniteMeasure μ] (ha : ∀ᵐ a ∂μ, 0 ≤ a)
    (cInf : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    deriv (laplaceMixtureCov cInf μ) τ = -laplaceMixtureResp μ τ :=
  (hasDerivAt_laplaceMixtureCov ha cInf hτ).deriv

/-- Exact fluctuation-dissipation relation `r(τ) = -c'(τ)` for `τ > 0`. -/
theorem neg_deriv_laplaceMixtureCov {μ : Measure ℝ} [IsFiniteMeasure μ] (ha : ∀ᵐ a ∂μ, 0 ≤ a)
    (cInf : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    -deriv (laplaceMixtureCov cInf μ) τ = laplaceMixtureResp μ τ := by
  rw [deriv_laplaceMixtureCov ha cInf hτ, neg_neg]

/-- Integrated fluctuation-dissipation identity on `[s, t] ⊆ (0, ∞)`:
`∫ τ in s..t, laplaceMixtureResp μ τ = laplaceMixtureCov cInf μ s - laplaceMixtureCov cInf μ t`. -/
theorem intervalIntegral_laplaceMixtureResp {μ : Measure ℝ} [IsFiniteMeasure μ]
    (ha : ∀ᵐ a ∂μ, 0 ≤ a) (cInf : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ∫ τ in s..t, laplaceMixtureResp μ τ =
      laplaceMixtureCov cInf μ s - laplaceMixtureCov cInf μ t := by
  have hpos : ∀ τ ∈ uIcc s t, 0 < τ := by
    rw [uIcc_of_le hst]
    exact fun τ hτ ↦ lt_of_lt_of_le hs hτ.1
  have hderiv : ∀ τ ∈ uIcc s t,
      HasDerivAt (fun x ↦ -laplaceMixtureCov cInf μ x) (laplaceMixtureResp μ τ) τ := by
    intro τ hτ
    have hd := (hasDerivAt_laplaceMixtureCov ha cInf (hpos τ hτ)).neg
    rw [neg_neg] at hd
    exact hd
  have hcont : ContinuousOn (laplaceMixtureResp μ) (uIcc s t) := by
    intro τ hτ
    have hτ_pos : 0 < τ := hpos τ hτ
    have hball : Metric.ball τ (τ / 2) ∈ nhds τ := Metric.ball_mem_nhds τ (half_pos hτ_pos)
    have hmeas : ∀ᶠ y in nhds τ,
        AEStronglyMeasurable (fun a : ℝ ↦ a * Real.exp (-a * y)) μ :=
      Eventually.of_forall fun y ↦
        (by fun_prop : Continuous fun a : ℝ ↦ a * Real.exp (-a * y)).aestronglyMeasurable
    have hca : ContinuousAt (fun x ↦ ∫ a, a * Real.exp (-a * x) ∂μ) τ := by
      refine MeasureTheory.continuousAt_of_dominated hmeas ?_
        (integrable_const (1 / (τ / 2))) ?_
      · filter_upwards [hball] with y hy
        filter_upwards [ha] with a ha0
        rw [Metric.mem_ball, Real.dist_eq] at hy
        have hy_ge : τ / 2 ≤ y := by linarith [abs_lt.mp hy]
        rw [Real.norm_of_nonneg (mul_nonneg ha0 (Real.exp_pos _).le)]
        exact mul_exp_neg_mul_le_div ha0 (half_pos hτ_pos) hy_ge
      · exact Eventually.of_forall fun a ↦
          (by fun_prop : Continuous fun y : ℝ ↦ a * Real.exp (-a * y)).continuousAt
    exact hca.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

/-- When `μ` is finite, concentrated on `[0, ∞)`, and has finite first moment `∫ a ∂μ`, the
covariance function is globally Lipschitz on `[0, ∞)` with constant `∫ a ∂μ`. -/
theorem abs_laplaceMixtureCov_sub_le {μ : Measure ℝ} [IsFiniteMeasure μ] (ha : ∀ᵐ a ∂μ, 0 ≤ a)
    (ha_int : Integrable id μ) (cInf : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |laplaceMixtureCov cInf μ t - laplaceMixtureCov cInf μ s| ≤ (∫ a, a ∂μ) * |t - s| := by
  have hsub : laplaceMixtureCov cInf μ t - laplaceMixtureCov cInf μ s =
      ∫ a, (Real.exp (-a * t) - Real.exp (-a * s)) ∂μ := by
    simp only [laplaceMixtureCov_apply, add_sub_add_left_eq_sub]
    rw [← integral_sub (integrable_exp_neg_mul_of_ae_nonneg ha ht)
      (integrable_exp_neg_mul_of_ae_nonneg ha hs)]
  rw [hsub]
  calc
    |∫ a, (Real.exp (-a * t) - Real.exp (-a * s)) ∂μ|
      ≤ ∫ a, |Real.exp (-a * t) - Real.exp (-a * s)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ a, a * |t - s| ∂μ := by
      refine integral_mono_ae ?_ (ha_int.mul_const |t - s|) ?_
      · exact ((integrable_exp_neg_mul_of_ae_nonneg ha ht).sub
          (integrable_exp_neg_mul_of_ae_nonneg ha hs)).abs
      · filter_upwards [ha] with a ha0 using abs_exp_neg_sub_exp_neg_le ha0 ht hs
    _ = (∫ a, a ∂μ) * |t - s| := integral_mul_const _ _

/-- Increment variance regularity bound `2 c(0) - 2 c(|t - s|) ≤ 2 (∫ a dμ) |t - s|` for stationary
Gaussian processes with covariance `(t, s) ↦ laplaceMixtureCov cInf μ |t - s|`. -/
theorem two_mul_laplaceMixtureCov_zero_sub_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (ha : ∀ᵐ a ∂μ, 0 ≤ a) (ha_int : Integrable id μ) (cInf t s : ℝ) :
    2 * laplaceMixtureCov cInf μ 0 - 2 * laplaceMixtureCov cInf μ |t - s| ≤
      2 * (∫ a, a ∂μ) * |t - s| := by
  have h0 : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  have hge : laplaceMixtureCov cInf μ |t - s| ≤ laplaceMixtureCov cInf μ 0 :=
    antitoneOn_laplaceMixtureCov ha cInf h0 (mem_Ici.mpr (abs_nonneg _)) (abs_nonneg _)
  have habs := abs_laplaceMixtureCov_sub_le ha ha_int cInf (abs_nonneg (t - s)) le_rfl
  rw [sub_zero, abs_abs, abs_of_nonpos (sub_nonpos.mpr hge), neg_sub] at habs
  linarith

/-! ### Positive-semidefinite covariance kernel and Cesàro variance bound -/

/-- For any `a ≥ 0`, the Ornstein-Uhlenbeck exponential kernel `(t, s) ↦ exp(-a |t - s|)` on `ℝ`
is positive semidefinite (`ProbabilityTheory.IsCovarianceKernel`). -/
theorem isCovarianceKernel_exp_neg_mul_abs_sub {a : ℝ} (ha : 0 ≤ a) :
    IsCovarianceKernel (fun t s : ℝ ↦ Real.exp (-a * |t - s|)) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa using (isCovarianceKernel_const (T := ℝ) zero_le_one)
  · rw [isCovarianceKernel_iff]
    intro I
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, abs_sub_comm]
    · intro x
      rcases I.eq_empty_or_nonempty with rfl | hI
      · simp [dotProduct]
      · set m : ℝ := I.inf' hI id
        set M : ℝ := I.sup' hI id
        set u : I → ℝ := fun i ↦ i.val - m
        have hu0 : ∀ i : I, 0 ≤ u i := fun i ↦ sub_nonneg.mpr (I.inf'_le id i.property)
        have huM : ∀ i : I, u i ≤ M - m := fun i ↦ sub_le_sub_right (I.le_sup' id i.property) m
        let A : Matrix I I ℝ := Matrix.of fun i j : I ↦ Real.exp (-a * |i.val - j.val|)
        have hquad : dotProduct (star x) (A.mulVec x) =
            ∑ i : I, ∑ j : I, x i * x j * Real.exp (-a * |u i - u j|) := by
          simp only [dotProduct, Matrix.mulVec, A, Matrix.of_apply, star_trivial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hsub : i.val - j.val = u i - u j := by simp [u]
          rw [hsub]
          ring
        change 0 ≤ dotProduct (star x) (A.mulVec x)
        rw [hquad]
        let g : I → ℝ → ℝ := fun i r ↦
          (Icc (0 : ℝ) (u i)).indicator (fun r ↦ Real.exp (-a * (u i - r))) r
        have hg_int : ∀ i j : I, IntervalIntegrable (fun r ↦ x i * x j * (g i r * g j r))
            volume 0 (M - m) := by
          intro i j
          have hmeas_i : StronglyMeasurable (g i) :=
            ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-a * (u i - r))).stronglyMeasurable
              ).indicator measurableSet_Icc
          have hmeas_j : StronglyMeasurable (g j) :=
            ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-a * (u j - r))).stronglyMeasurable
              ).indicator measurableSet_Icc
          have hbdd : ∀ r, ‖x i * x j * (g i r * g j r)‖ ≤ |x i * x j| := by
            intro r
            have hgi : |g i r| ≤ 1 := by
              by_cases hr : r ∈ Icc (0 : ℝ) (u i)
              · rw [show g i r = Real.exp (-a * (u i - r)) from indicator_of_mem hr _,
                  abs_of_pos (Real.exp_pos _)]
                exact Real.exp_le_one_iff.mpr (by nlinarith [hr.2])
              · simp [g, indicator_of_notMem hr]
            have hgj : |g j r| ≤ 1 := by
              by_cases hr : r ∈ Icc (0 : ℝ) (u j)
              · rw [show g j r = Real.exp (-a * (u j - r)) from indicator_of_mem hr _,
                  abs_of_pos (Real.exp_pos _)]
                exact Real.exp_le_one_iff.mpr (by nlinarith [hr.2])
              · simp [g, indicator_of_notMem hr]
            rw [Real.norm_eq_abs, abs_mul (x i * x j), abs_mul (g i r)]
            calc
              |x i * x j| * (|g i r| * |g j r|) ≤ |x i * x j| * (1 * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hgi hgj (abs_nonneg _) zero_le_one) (abs_nonneg _)
              _ = |x i * x j| := by ring
          exact (intervalIntegrable_const (c := |x i * x j|)).mono_fun'
            ((hmeas_i.mul hmeas_j).const_mul (x i * x j)).aestronglyMeasurable
            (Eventually.of_forall hbdd)
        have hM_nonneg : 0 ≤ M - m := by
          obtain ⟨i₀, hi₀⟩ := hI
          exact (hu0 ⟨i₀, hi₀⟩).trans (huM ⟨i₀, hi₀⟩)
        have hterm : ∀ i j : I, x i * x j * Real.exp (-a * |u i - u j|) =
            (x i * Real.exp (-a * u i)) * (x j * Real.exp (-a * u j)) +
              2 * a * ∫ r in (0 : ℝ)..(M - m), x i * x j * (g i r * g j r) := by
          intro i j
          rw [exp_neg_mul_abs_sub_eq_add_integral ha_pos (hu0 i) (hu0 j) (huM i)]
          have h1 : x i * x j * Real.exp (-a * (u i + u j)) =
              (x i * Real.exp (-a * u i)) * (x j * Real.exp (-a * u j)) := by
            rw [show -a * (u i + u j) = -a * u i + -a * u j by ring, Real.exp_add]
            ring
          have h2 : x i * x j * (2 * a * ∫ r in (0 : ℝ)..(M - m), g i r * g j r) =
              2 * a * ∫ r in (0 : ℝ)..(M - m), x i * x j * (g i r * g j r) := by
            calc
              x i * x j * (2 * a * ∫ r in (0 : ℝ)..(M - m), g i r * g j r)
                = 2 * a * ((x i * x j) * ∫ r in (0 : ℝ)..(M - m), g i r * g j r) := by ring
              _ = 2 * a * ∫ r in (0 : ℝ)..(M - m), x i * x j * (g i r * g j r) := by
                rw [← intervalIntegral.integral_const_mul (x i * x j)]
          rw [mul_add, h1]
          exact congrArg (_ + ·) h2
        simp_rw [hterm, Finset.sum_add_distrib]
        have hsq1 : ∑ i : I, ∑ j : I, (x i * Real.exp (-a * u i)) * (x j * Real.exp (-a * u j)) =
            (∑ i : I, x i * Real.exp (-a * u i)) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
        have hpull2a :
            (∑ i : I, ∑ j : I, 2 * a * ∫ r in (0 : ℝ)..(M - m), x i * x j * (g i r * g j r)) =
              2 * a * ∑ i : I, ∑ j : I, ∫ r in (0 : ℝ)..(M - m), x i * x j * (g i r * g j r) := by
          simp_rw [← Finset.mul_sum]
        have hsq2 : ∑ i : I, ∑ j : I, ∫ r in (0 : ℝ)..(M - m), x i * x j * (g i r * g j r) =
            ∫ r in (0 : ℝ)..(M - m), (∑ i : I, x i * g i r) ^ 2 := by
          simp_rw [intervalIntegral.integral_of_le hM_nonneg]
          have hsum_in : ∀ i : I,
              ∑ j : I, ∫ r in Ioc (0 : ℝ) (M - m), x i * x j * (g i r * g j r) =
                ∫ r in Ioc (0 : ℝ) (M - m), ∑ j : I, x i * x j * (g i r * g j r) :=
            fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ (hg_int i j).1).symm
          simp_rw [hsum_in]
          rw [← integral_finsetSum Finset.univ
            (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ (hg_int i j).1)]
          refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsq1, hpull2a, hsq2]
        have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..(M - m), (∑ i : I, x i * g i r) ^ 2 :=
          intervalIntegral.integral_nonneg hM_nonneg fun r _ ↦ sq_nonneg _
        positivity

/-- For `cInf ≥ 0` and any finite spectral measure `μ` concentrated on `[0, ∞)`, the stationary
Laplace-mixture kernel `(t, s) ↦ laplaceMixtureCov cInf μ |t - s|` on `ℝ` is a valid covariance
kernel (`ProbabilityTheory.IsCovarianceKernel`). -/
theorem isCovarianceKernel_laplaceMixtureCov {μ : Measure ℝ} [IsFiniteMeasure μ] {cInf : ℝ}
    (hc : 0 ≤ cInf) (ha : ∀ᵐ a ∂μ, 0 ≤ a) :
    IsCovarianceKernel (fun t s : ℝ ↦ laplaceMixtureCov cInf μ |t - s|) := by
  have hbase : IsCovarianceKernel (fun t s : ℝ ↦ ∫ a, Real.exp (-a * |t - s|) ∂μ) := by
    rw [isCovarianceKernel_iff]
    intro I
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, abs_sub_comm]
    · intro x
      let Aμ : Matrix I I ℝ := Matrix.of fun i j : I ↦ ∫ a, Real.exp (-a * |i.val - j.val|) ∂μ
      let Aa : ℝ → Matrix I I ℝ := fun a ↦ Matrix.of fun i j : I ↦ Real.exp (-a * |i.val - j.val|)
      have hquad : dotProduct (star x) (Aμ.mulVec x) =
          ∫ a, dotProduct (star x) ((Aa a).mulVec x) ∂μ := by
        simp only [dotProduct, Matrix.mulVec, Aμ, Aa, Matrix.of_apply, star_trivial,
          Finset.mul_sum]
        have hpull : ∀ i j : I,
            x i * ((∫ a, Real.exp (-a * |i.val - j.val|) ∂μ) * x j) =
              ∫ a, x i * (Real.exp (-a * |i.val - j.val|) * x j) ∂μ := fun i j ↦ by
          rw [← integral_mul_const, ← integral_const_mul]
        simp_rw [hpull]
        have hint : ∀ i j : I,
            Integrable (fun a ↦ x i * (Real.exp (-a * |i.val - j.val|) * x j)) μ := fun i j ↦
          ((integrable_exp_neg_mul_of_ae_nonneg ha (abs_nonneg _)).mul_const (x j)).const_mul (x i)
        trans ∑ i : I, ∫ a, ∑ j : I, x i * (Real.exp (-a * |i.val - j.val|) * x j) ∂μ
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
        · exact (integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hint i j).symm
      change 0 ≤ dotProduct (star x) (Aμ.mulVec x)
      rw [hquad]
      refine integral_nonneg_of_ae ?_
      filter_upwards [ha] with a ha0
      have hpsd := Matrix.posSemidef_iff_dotProduct_mulVec.mp
        ((isCovarianceKernel_iff.mp (isCovarianceKernel_exp_neg_mul_abs_sub ha0)) I)
      exact hpsd.2 x
  exact (isCovarianceKernel_const hc).add hbase

/-- **Asymptotic Cesàro cross-covariance inequality**: if an $L^2$ process `X` and target variable
`X_star` on a measure space `(Ω, P)` have correlations `∫ X_t X_s dP` and `∫ X_s X_star dP`
approximated at large times by `c_tti(t - s)` (with `c_tti(τ) → cInf`) and `c_star` up to an error
`ε(s) → 0`, then `0 ≤ ∫ X_star^2 dP + cInf - 2 * c_star`. -/
theorem nonneg_secondMoment_add_ttiInf_sub_two_mul_crossLim {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} {X_star : Ω → ℝ}
    {c_tti ε : ℝ → ℝ} {cInf c_star : ℝ}
    (hX : ∀ t, 0 ≤ t → MemLp (X t) 2 P) (hXs : MemLp X_star 2 P)
    (hcov : ∀ s t, 0 ≤ s → s ≤ t → |∫ ω, X t ω * X s ω ∂P - c_tti (t - s)| ≤ ε s)
    (hcross : ∀ s, 0 ≤ s → |∫ ω, X s ω * X_star ω ∂P - c_star| ≤ ε s)
    (hε : Tendsto ε atTop (nhds 0)) (hc : Tendsto c_tti atTop (nhds cInf)) :
    0 ≤ (∫ ω, (X_star ω) ^ 2 ∂P) + cInf - 2 * c_star := by
  by_contra! hlt
  set δ : ℝ := -((∫ ω, (X_star ω) ^ 2 ∂P) + cInf - 2 * c_star)
  have hδ : 0 < δ := neg_pos.mpr hlt
  set η : ℝ := δ / 10
  have hη : 0 < η := by positivity
  obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp hc η hη
  set L : ℝ := max 1 L₀
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left 1 L₀)
  have hL_spec : ∀ τ ≥ L, |c_tti τ - cInf| ≤ η := fun τ hτ ↦
    (hL₀ τ ((le_max_right 1 L₀).trans hτ)).le
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hε η hη
  set S : ℝ := max 0 S₀
  have hS_nn : 0 ≤ S := le_max_left 0 S₀
  have hS_spec : ∀ s ≥ S, ε s ≤ η := by
    intro s hs
    have hdist := (hS₀ s ((le_max_right 0 S₀).trans hs)).le
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans hdist
  set B : ℝ := |c_tti 0| + |cInf| + 4 * η
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (2 * B / δ)
  have hM_pos_nat : 0 < M + 1 := Nat.succ_pos M
  set N : ℕ := M + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hBN : B / (N : ℝ) < δ / 2 := by
    have hltN : 2 * B / δ < (N : ℝ) := hM_gt.trans (by exact_mod_cast Nat.lt_succ_self M)
    rw [div_lt_iff₀ hN_pos]
    have hmul := (div_lt_iff₀ hδ).mp hltN
    linarith
  let t : Fin N → ℝ := fun k ↦ S + (k.val : ℝ) * L
  have ht_ge_S : ∀ k : Fin N, S ≤ t k := fun k ↦
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL_pos.le)
  have ht_nn : ∀ k : Fin N, 0 ≤ t k := fun k ↦ hS_nn.trans (ht_ge_S k)
  have hint_prod : ∀ k₁ k₂ : Fin N, Integrable (fun ω ↦ X (t k₁) ω * X (t k₂) ω) P := fun k₁ k₂ ↦
    (hX (t k₁) (ht_nn k₁)).integrable_mul (hX (t k₂) (ht_nn k₂))
  have hint_cross : ∀ k : Fin N, Integrable (fun ω ↦ X (t k) ω * X_star ω) P := fun k ↦
    (hX (t k) (ht_nn k)).integrable_mul hXs
  have hint_star : Integrable (fun ω ↦ (X_star ω) ^ 2) P := hXs.integrable_sq
  have hsum_mem : MemLp (fun ω ↦ ((N : ℝ)⁻¹) * ∑ k : Fin N, X (t k) ω) 2 P :=
    (memLp_finsetSum Finset.univ fun k _ ↦ hX (t k) (ht_nn k)).const_mul _
  have hnonneg_sq :
      0 ≤ ∫ ω, (((N : ℝ)⁻¹) * (∑ k : Fin N, X (t k) ω) - X_star ω) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand :
      ∫ ω, (((N : ℝ)⁻¹) * (∑ k : Fin N, X (t k) ω) - X_star ω) ^ 2 ∂P =
        ((N : ℝ) ^ 2)⁻¹ * (∑ k₁ : Fin N, ∑ k₂ : Fin N, ∫ ω, X (t k₁) ω * X (t k₂) ω ∂P) -
          2 * (N : ℝ)⁻¹ * (∑ k : Fin N, ∫ ω, X (t k) ω * X_star ω ∂P) +
          ∫ ω, (X_star ω) ^ 2 ∂P := by
    let f1 : Ω → ℝ := fun ω ↦ (((N : ℝ)⁻¹) * ∑ k : Fin N, X (t k) ω) ^ 2
    let f2 : Ω → ℝ := fun ω ↦ 2 * (((N : ℝ)⁻¹) * ∑ k : Fin N, X (t k) ω) * X_star ω
    let f3 : Ω → ℝ := fun ω ↦ (X_star ω) ^ 2
    have h1 : Integrable f1 P := hsum_mem.integrable_sq
    have h2 : Integrable f2 P := by
      have hm : Integrable (fun ω ↦ (((N : ℝ)⁻¹) * ∑ k : Fin N, X (t k) ω) * X_star ω) P :=
        hsum_mem.integrable_mul hXs
      exact (hm.const_mul 2).congr (Eventually.of_forall fun ω ↦ by dsimp [f2]; ring)
    have h12 : Integrable (fun ω ↦ f1 ω - f2 ω) P := h1.sub h2
    have hrew : (fun ω ↦ (((N : ℝ)⁻¹) * (∑ k : Fin N, X (t k) ω) - X_star ω) ^ 2) =
        fun ω ↦ (f1 ω - f2 ω) + f3 ω := by
      ext ω
      dsimp [f1, f2, f3]
      ring
    rw [hrew, integral_add h12 hint_star, integral_sub h1 h2]
    congr 2
    · have hsq_sum : f1 =
          fun ω ↦ ((N : ℝ) ^ 2)⁻¹ * ∑ k₁ : Fin N, ∑ k₂ : Fin N, X (t k₁) ω * X (t k₂) ω := by
        ext ω
        dsimp [f1]
        rw [mul_pow, inv_pow, sq (∑ k : Fin N, X (t k) ω), Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.mul_sum _ _ _
      rw [hsq_sum, integral_const_mul]
      congr 1
      rw [integral_finsetSum Finset.univ fun k₁ _ ↦
        integrable_finsetSum Finset.univ fun k₂ _ ↦ hint_prod k₁ k₂]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      exact integral_finsetSum Finset.univ fun k₂ _ ↦ hint_prod k₁ k₂
    · have hcr_sum : f2 = fun ω ↦ (2 * (N : ℝ)⁻¹) * ∑ k : Fin N, X (t k) ω * X_star ω := by
        ext ω
        dsimp [f2]
        calc
          2 * (((N : ℝ)⁻¹) * ∑ k : Fin N, X (t k) ω) * X_star ω
            = (2 * (N : ℝ)⁻¹) * ((∑ k : Fin N, X (t k) ω) * X_star ω) := by ring
          _ = (2 * (N : ℝ)⁻¹) * ∑ k : Fin N, X (t k) ω * X_star ω := by rw [Finset.sum_mul]
      rw [hcr_sum, integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_cross k]
  have hcov_diag : ∀ k : Fin N, ∫ ω, X (t k) ω * X (t k) ω ∂P ≤ |c_tti 0| + η := by
    intro k
    have hb := (abs_sub_le_iff.mp (hcov (t k) (t k) (ht_nn k) le_rfl)).1
    have hεk := hS_spec (t k) (ht_ge_S k)
    rw [sub_self] at hb
    linarith [le_abs_self (c_tti 0)]
  have hcov_off : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ → ∫ ω, X (t k₁) ω * X (t k₂) ω ∂P ≤ cInf + 2 * η := by
    intro k₁ k₂ hne
    rcases lt_trichotomy k₁ k₂ with hlt_k | rfl | hgt_k
    · have hcomm : (∫ ω, X (t k₁) ω * X (t k₂) ω ∂P) = ∫ ω, X (t k₂) ω * X (t k₁) ω ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
      rw [hcomm]
      have hdiff_ge : L ≤ t k₂ - t k₁ := by
        have hnat : (1 : ℝ) ≤ (k₂.val : ℝ) - (k₁.val : ℝ) := by
          have hk : k₁.val + 1 ≤ k₂.val := hlt_k
          have hcast : (k₁.val : ℝ) + 1 ≤ (k₂.val : ℝ) := by exact_mod_cast hk
          linarith
        calc
          L = 1 * L := (one_mul L).symm
          _ ≤ ((k₂.val : ℝ) - (k₁.val : ℝ)) * L := mul_le_mul_of_nonneg_right hnat hL_pos.le
          _ = t k₂ - t k₁ := by dsimp [t]; ring
      have hb1 := (abs_sub_le_iff.mp
        (hcov (t k₁) (t k₂) (ht_nn k₁) (by linarith [hL_pos]))).1
      have hb2 := (abs_sub_le_iff.mp (hL_spec (t k₂ - t k₁) hdiff_ge)).1
      have hε1 := hS_spec (t k₁) (ht_ge_S k₁)
      linarith
    · exact (hne rfl).elim
    · have hdiff_ge : L ≤ t k₁ - t k₂ := by
        have hnat : (1 : ℝ) ≤ (k₁.val : ℝ) - (k₂.val : ℝ) := by
          have hk : k₂.val + 1 ≤ k₁.val := hgt_k
          have hcast : (k₂.val : ℝ) + 1 ≤ (k₁.val : ℝ) := by exact_mod_cast hk
          linarith
        calc
          L = 1 * L := (one_mul L).symm
          _ ≤ ((k₁.val : ℝ) - (k₂.val : ℝ)) * L := mul_le_mul_of_nonneg_right hnat hL_pos.le
          _ = t k₁ - t k₂ := by dsimp [t]; ring
      have hb1 := (abs_sub_le_iff.mp
        (hcov (t k₂) (t k₁) (ht_nn k₂) (by linarith [hL_pos]))).1
      have hb2 := (abs_sub_le_iff.mp (hL_spec (t k₁ - t k₂) hdiff_ge)).1
      have hε2 := hS_spec (t k₂) (ht_ge_S k₂)
      linarith
  have hpair_le : ∀ k₁ k₂ : Fin N, ∫ ω, X (t k₁) ω * X (t k₂) ω ∂P ≤
      if k₁ = k₂ then |c_tti 0| + η else cInf + 2 * η := by
    intro k₁ k₂
    split_ifs with heq
    · subst heq; exact hcov_diag k₁
    · exact hcov_off k₁ k₂ heq
  have hsum_pair :
      ∑ k₁ : Fin N, ∑ k₂ : Fin N, ∫ ω, X (t k₁) ω * X (t k₂) ω ∂P ≤
        (N : ℝ) * (|c_tti 0| + η) + ((N : ℝ) ^ 2 - (N : ℝ)) * (cInf + 2 * η) := by
    calc
      ∑ k₁ : Fin N, ∑ k₂ : Fin N, ∫ ω, X (t k₁) ω * X (t k₂) ω ∂P
        ≤ ∑ k₁ : Fin N, ∑ k₂ : Fin N, (if k₁ = k₂ then |c_tti 0| + η else cInf + 2 * η) :=
          Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦ hpair_le k₁ k₂
      _ = (N : ℝ) * (|c_tti 0| + η) + ((N : ℝ) ^ 2 - (N : ℝ)) * (cInf + 2 * η) := by
          have hinner : ∀ k₁ : Fin N,
              (∑ k₂ : Fin N, if k₁ = k₂ then |c_tti 0| + η else cInf + 2 * η) =
                (|c_tti 0| + η) + ((N : ℝ) - 1) * (cInf + 2 * η) := by
            intro k₁
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁)]
            simp only [↓reduceIte]
            congr 1
            have herase : ∀ k₂ ∈ Finset.univ.erase k₁,
                (if k₁ = k₂ then |c_tti 0| + η else cInf + 2 * η) = cInf + 2 * η := by
              intro k₂ hk₂
              have hne : k₁ ≠ k₂ := (Finset.ne_of_mem_erase hk₂).symm
              simp [hne]
            rw [Finset.sum_congr rfl herase, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            have h1 : (1 : ℕ) ≤ N := hM_pos_nat
            rw [Nat.cast_sub h1, Nat.cast_one]
          simp_rw [hinner]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hcross_sum :
      (N : ℝ) * (c_star - η) ≤ ∑ k : Fin N, ∫ ω, X (t k) ω * X_star ω ∂P := by
    calc
      (N : ℝ) * (c_star - η) = ∑ _k : Fin N, (c_star - η) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k : Fin N, ∫ ω, X (t k) ω * X_star ω ∂P := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hb := (abs_sub_le_iff.mp (hcross (t k) (ht_nn k))).2
        have hεk := hS_spec (t k) (ht_ge_S k)
        linarith
  have hscaled_pair :
      ((N : ℝ) ^ 2)⁻¹ * (∑ k₁ : Fin N, ∑ k₂ : Fin N, ∫ ω, X (t k₁) ω * X (t k₂) ω ∂P) ≤
        cInf + 2 * η + B / (N : ℝ) := by
    have hle1 :
        ((N : ℝ) ^ 2)⁻¹ * (∑ k₁ : Fin N, ∑ k₂ : Fin N, ∫ ω, X (t k₁) ω * X (t k₂) ω ∂P) ≤
          ((N : ℝ) ^ 2)⁻¹ *
            ((N : ℝ) * (|c_tti 0| + η) + ((N : ℝ) ^ 2 - (N : ℝ)) * (cInf + 2 * η)) :=
      mul_le_mul_of_nonneg_left hsum_pair (inv_nonneg.mpr (sq_nonneg _))
    have hrew :
        ((N : ℝ) ^ 2)⁻¹ *
            ((N : ℝ) * (|c_tti 0| + η) + ((N : ℝ) ^ 2 - (N : ℝ)) * (cInf + 2 * η)) =
          cInf + 2 * η + (|c_tti 0| + η - (cInf + 2 * η)) / (N : ℝ) := by
      have hne : (N : ℝ) ≠ 0 := hN_pos.ne'
      field_simp [hne]
      ring
    have hnum_le : |c_tti 0| + η - (cInf + 2 * η) ≤ B := by
      dsimp [B]
      linarith [neg_abs_le cInf, hη]
    have hdiv_le : (|c_tti 0| + η - (cInf + 2 * η)) / (N : ℝ) ≤ B / (N : ℝ) :=
      div_le_div_of_nonneg_right hnum_le hN_pos.le
    linarith
  have hscaled_cross :
      2 * (c_star - η) ≤ 2 * (N : ℝ)⁻¹ * (∑ k : Fin N, ∫ ω, X (t k) ω * X_star ω ∂P) := by
    have hne : (N : ℝ) ≠ 0 := hN_pos.ne'
    calc
      2 * (c_star - η) = 2 * (N : ℝ)⁻¹ * ((N : ℝ) * (c_star - η)) := by field_simp [hne]
      _ ≤ 2 * (N : ℝ)⁻¹ * (∑ k : Fin N, ∫ ω, X (t k) ω * X_star ω ∂P) :=
        mul_le_mul_of_nonneg_left hcross_sum (by positivity)
  rw [hexpand] at hnonneg_sq
  have htot :
      ((N : ℝ) ^ 2)⁻¹ * (∑ k₁ : Fin N, ∑ k₂ : Fin N, ∫ ω, X (t k₁) ω * X (t k₂) ω ∂P) -
          2 * (N : ℝ)⁻¹ * (∑ k : Fin N, ∫ ω, X (t k) ω * X_star ω ∂P) +
          ∫ ω, (X_star ω) ^ 2 ∂P ≤
        B / (N : ℝ) - δ + 4 * η := by
    dsimp only [δ]
    linarith [hscaled_pair, hscaled_cross]
  dsimp only [η] at htot
  linarith [hnonneg_sq, htot, hBN, hδ]

/-! ### Exact single-mode saturation and sharpness witnesses -/

/-- For a single-mode weighted Dirac spectral measure `w • Measure.dirac a` (`w : ℝ≥0`),
`laplaceMixtureCov cInf (w • Measure.dirac a) τ = cInf + w * exp(-a τ)`. -/
theorem laplaceMixtureCov_smul_dirac (cInf : ℝ) (w : ℝ≥0) (a τ : ℝ) :
    laplaceMixtureCov cInf ((w : ℝ≥0∞) • Measure.dirac a) τ =
      cInf + (w : ℝ) * Real.exp (-a * τ) := by
  simp [laplaceMixtureCov, NNReal.smul_def]

/-- For a single-mode weighted Dirac spectral measure `w • Measure.dirac a` (`w : ℝ≥0`),
`laplaceMixtureResp (w • Measure.dirac a) τ = w * (a * exp(-a τ))`. -/
theorem laplaceMixtureResp_smul_dirac (w : ℝ≥0) (a τ : ℝ) :
    laplaceMixtureResp ((w : ℝ≥0∞) • Measure.dirac a) τ =
      (w : ℝ) * (a * Real.exp (-a * τ)) := by
  simp [laplaceMixtureResp, NNReal.smul_def]

/-- Sharpness of the strict spectral gap `0 < ι` in `tendsto_laplaceMixtureCov_atTop`: for
`μ = Measure.dirac 0` (supported on `[0, ∞)` with `ι = 0`), `laplaceMixtureCov cInf (dirac 0) τ`
equals `cInf + 1` for all `τ` and does not converge to `cInf` as `τ → ∞`. -/
theorem not_tendsto_laplaceMixtureCov_dirac_zero (cInf : ℝ) :
    (∀ᵐ a ∂(Measure.dirac (0 : ℝ)), (0 : ℝ) ≤ a) ∧
      (∀ τ : ℝ, laplaceMixtureCov cInf (Measure.dirac 0) τ = cInf + 1) ∧
      ¬ Tendsto (laplaceMixtureCov cInf (Measure.dirac 0)) atTop (nhds cInf) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro τ
    simp [laplaceMixtureCov]
  · intro htend
    have hconst : laplaceMixtureCov cInf (Measure.dirac 0) = fun _ ↦ cInf + 1 := by
      ext τ; simp [laplaceMixtureCov]
    rw [hconst] at htend
    have heq : cInf + 1 = cInf := tendsto_nhds_unique tendsto_const_nhds htend
    linarith

end ProbabilityTheory
