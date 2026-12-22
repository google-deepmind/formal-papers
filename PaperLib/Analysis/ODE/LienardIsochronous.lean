/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.LienardCenter.Basic
public import PaperLib.Analysis.ODE.LienardCenter.Necessity
public import PaperLib.Analysis.ODE.LienardCenter.Polar
public import PaperLib.Analysis.ODE.LienardCenter.Sufficiency
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Analytic.Sign
import TauCeti.Analysis.ODE.Gronwall

/-!
# Sabatini's Isochronicity Criterion and Cubic Liénard Classification

Reusable theory characterizing real-analytic isochronous Liénard oscillators
`y'' + f(y) y' + g(y) = 0` on top of `PaperLib.Analysis.ODE.LienardCenter.*`:

1. **Sabatini jet decomposition & planar lift**: iterated `dslope` factors `Φ(y) = y³ ψ(y)` and
   `g(y) - g'(0) y = y³ γ(y)` globally on `ℝ` for odd analytic `(f, g)`, giving
   `sabatiniTau f g y = y⁶ σ(y)` (`σ = ψ² - γ` even near `0`) and `θ' = -ω + ω y⁴ σ(y) / (P² + Q²)`.
2. **Minimal period & Sabatini's (1999) criterion** (`ODE.isIsochronousCenter_period_eq`,
   `ODE.isIsochronousCenter_iff_odd_and_sabatiniTau_eq_zero`): any uniform minimal period equals
   `2 * π / √(deriv g 0)`, and `(0, 0)` is isochronous iff `f` is odd and `sabatiniTau f g = 0`
   near `0`.
3. **Cubic & radial Euler–Poisson classification** (`ODE.isIsochronousCenter_cubicLienard_iff`,
   `ODE.isIsochronousCenter_eulerPoissonLienard_iff`,
   `ODE.isIsochronousCenter_confinementLienard_iff`): `d = 1 ∨ d = 4` criterion and `d = 1, 2, 3, 4`
   witnesses.

## Main declarations

* `ODE.isIsochronousCenter_period_eq`, `ODE.exists_orbit_two_pi_div_sqrt_of_isIsochronousCenter`,
  `ODE.isIsochronousCenter_iff_odd_and_sabatiniTau_eq_zero`
* `ODE.sabatiniTau_linear_cubic`, `ODE.isIsochronousCenter_linear_cubic_iff`,
  `ODE.isIsochronousCenter_cubicLienard_real_iff`, `ODE.isIsochronousCenter_cubicLienard_iff`,
  `ODE.isIsochronousCenter_eulerPoissonLienard_real_iff`,
  `ODE.isIsochronousCenter_eulerPoissonLienard_iff`,
  `ODE.isIsochronousCenter_confinementLienard_iff`
* `ODE.isIsochronousCenter_eulerPoissonLienard_one`,
  `ODE.isIsochronousCenter_eulerPoissonLienard_four`, `ODE.isPhaseCenter_eulerPoissonLienard`,
  `ODE.isPhaseCenter_and_not_isIsochronousCenter_dim_two`,
  `ODE.isPhaseCenter_and_not_isIsochronousCenter_dim_three`

## References

* Olga S. Rozanova, *Criterion of singularity formation for radial solutions of the pressureless
  Euler-Poisson equations in exceptional dimension*, arXiv:2408.13794 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped Interval NNReal

namespace ODE

/-! ### 1. Sabatini Jet Decomposition and Local Coordinate Box -/

section SabatiniJet

private noncomputable def sabatiniPhi (f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, s * f s

private noncomputable def sabatiniA (f : ℝ → ℝ) : ℝ → ℝ := dslope (sabatiniPhi f) 0

private noncomputable def sabatiniPsi (f : ℝ → ℝ) : ℝ → ℝ := dslope (dslope (sabatiniA f) 0) 0

private noncomputable def sabatiniGamma (g : ℝ → ℝ) : ℝ → ℝ :=
  dslope (dslope (dslope (fun y ↦ g y - deriv g 0 * y) 0) 0) 0

private noncomputable def sabatiniSigma (f g : ℝ → ℝ) (y : ℝ) : ℝ :=
  sabatiniPsi f y ^ 2 - sabatiniGamma g y

private lemma odd_analytic_cubic_dslope {H : ℝ → ℝ} (hH_an : AnalyticAt ℝ H 0)
    (hH_odd : ∀ᶠ y in 𝓝 0, H (-y) = -H y) (hH0 : H 0 = 0) (hdH0 : deriv H 0 = 0) :
    let H₁ := dslope H 0; let H₂ := dslope H₁ 0; let H₃ := dslope H₂ 0
    AnalyticAt ℝ H₁ 0 ∧ AnalyticAt ℝ H₃ 0 ∧ H₁ 0 = 0 ∧ H₂ 0 = 0 ∧
      (∀ y, H y = y * H₁ y ∧ H₁ y = y ^ 2 * H₃ y ∧ H y = y ^ 3 * H₃ y) ∧
      (∀ᶠ y in 𝓝 0, H₃ (-y) = H₃ y) := by
  intro H₁ H₂ H₃; have hH₁_an : AnalyticAt ℝ H₁ 0 := hH_an.dslope 0
  have hH₂_an : AnalyticAt ℝ H₂ 0 := hH₁_an.dslope 0
  have hH₃_an : AnalyticAt ℝ H₃ 0 := hH₂_an.dslope 0
  have hH₁_0 : H₁ 0 = 0 := by rw [show H₁ 0 = deriv H 0 from dslope_same H 0, hdH0]
  have hH_eq1 : ∀ y, H y = y * H₁ y := fun y ↦ by
    have h := sub_smul_dslope H 0 y; rw [sub_zero, smul_eq_mul, hH0, sub_zero] at h; exact h.symm
  have hH₁_eq : ∀ y, H₁ y = y * H₂ y := fun y ↦ by
    have h := sub_smul_dslope H₁ 0 y; rw [sub_zero, smul_eq_mul, hH₁_0, sub_zero] at h; exact h.symm
  have hH_eq2 : ∀ y, H y = y ^ 2 * H₂ y := fun y ↦ by rw [hH_eq1 y, hH₁_eq y]; ring
  let q : ℝ → ℝ := fun y ↦ H₂ (-y) + H₂ y
  have hq_an : AnalyticAt ℝ q 0 := (hH₂_an.comp_of_eq analyticAt_id.neg (by simp)).add hH₂_an
  have hH₂_0 : H₂ 0 = 0 := by
    rcases hq_an.eventually_eq_zero_or_eventually_ne_zero with hq0 | hq_ne
    · have h0 : q 0 = 0 := hq0.self_of_nhds; dsimp only [q] at h0; rw [neg_zero] at h0; linarith
    · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
        (hH_odd.and (eventually_nhdsWithin_iff.mp hq_ne))
      have hr2_pos : 0 < r / 2 := half_pos hr
      obtain ⟨hodd_r2, hne_r2⟩ := hball (r / 2) (by
        rw [mem_ball_zero_iff, Real.norm_of_nonneg hr2_pos.le]; exact half_lt_self hr)
      have h1 := hH_eq2 (r / 2); have h2 := hH_eq2 (-(r / 2)); rw [hodd_r2, h1, neg_sq] at h2
      have hmul0 : (r / 2) ^ 2 * q (r / 2) = 0 := by dsimp only [q]; linear_combination -h2
      exact False.elim (hne_r2 hr2_pos.ne' (mul_left_cancel₀ (pow_ne_zero 2 hr2_pos.ne')
        (hmul0.trans (mul_zero _).symm)))
  have hH₂_eq : ∀ y, H₂ y = y * H₃ y := fun y ↦ by
    have h := sub_smul_dslope H₂ 0 y; rw [sub_zero, smul_eq_mul, hH₂_0, sub_zero] at h; exact h.symm
  have h_all : ∀ y, H y = y * H₁ y ∧ H₁ y = y ^ 2 * H₃ y ∧ H y = y ^ 3 * H₃ y := fun y ↦
    ⟨hH_eq1 y, by rw [hH₁_eq y, hH₂_eq y]; ring, by rw [hH_eq2 y, hH₂_eq y]; ring⟩
  refine ⟨hH₁_an, hH₃_an, hH₁_0, hH₂_0, h_all, hH_odd.mono fun y hy_odd ↦ ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [neg_zero]
  · have h1 := (h_all y).2.2; have h2 := (h_all (-y)).2.2; rw [hy_odd, h1] at h2
    exact mul_left_cancel₀ (pow_ne_zero 3 hy) (by linear_combination h2)

private lemma sabatini_jet_properties {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (hf_odd : ∀ᶠ y in 𝓝 0, f (-y) = -f y)
    (hg_odd : ∀ᶠ y in 𝓝 0, g (-y) = -g y) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    AnalyticAt ℝ (sabatiniA f) 0 ∧ AnalyticAt ℝ (sabatiniPsi f) 0 ∧
      AnalyticAt ℝ (sabatiniSigma f g) 0 ∧ sabatiniA f 0 = 0 ∧
      (∀ y, sabatiniA f y = y ^ 2 * sabatiniPsi f y ∧
        g y = deriv g 0 * y + y ^ 3 * sabatiniPsi f y ^ 2 - y ^ 3 * sabatiniSigma f g y ∧
        sabatiniTau f g y = y ^ 6 * sabatiniSigma f g y) ∧
      (∀ᶠ y in 𝓝 0, sabatiniSigma f g (-y) = sabatiniSigma f g y ∧
        HasDerivAt (sabatiniA f) (f y - y * sabatiniPsi f y) y) := by
  have hsf_an : AnalyticAt ℝ (fun s ↦ s * f s) 0 := analyticAt_id.mul hf
  have hΦ_an : AnalyticAt ℝ (sabatiniPhi f) 0 := analyticAt_intervalIntegral_zero hsf_an
  have hΦ_deriv := hasDerivAt_intervalIntegral_zero
    (hsf_an.eventually_analyticAt.mono fun _ hy ↦ hy.continuousAt)
  obtain ⟨r_f, hr_f, hball_f⟩ := Metric.eventually_nhds_iff_ball.1 hf_odd
  have hΦ_odd : ∀ᶠ y in 𝓝 0, sabatiniPhi f (-y) = -sabatiniPhi f y := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hr_f] with y hy
    exact intervalIntegral_zero_neg_of_even
      (fun s hs ↦ by
        rw [hball_f s (mem_ball_zero_iff.mpr (by simpa [Real.norm_eq_abs] using hs))]; ring)
      (by simpa [mem_ball_zero_iff, Real.norm_eq_abs] using hy)
  have hdΦ0 : deriv (sabatiniPhi f) 0 = 0 := by
    change deriv (fun x ↦ ∫ s in (0 : ℝ)..x, s * f s) 0 = 0
    simpa using hΦ_deriv.self_of_nhds.deriv
  obtain ⟨hA_an, hψ_an, hA0, hdA0_dslope, hΦ_all, hψ_even⟩ :=
    odd_analytic_cubic_dslope hΦ_an hΦ_odd (by simp [sabatiniPhi]) hdΦ0
  let g_nl : ℝ → ℝ := fun y ↦ g y - deriv g 0 * y
  have hgnl_an : AnalyticAt ℝ g_nl 0 := hg.sub (analyticAt_const.mul analyticAt_id)
  have hgnl_odd : ∀ᶠ y in 𝓝 0, g_nl (-y) = -g_nl y :=
    hg_odd.mono fun y hy ↦ by dsimp only [g_nl]; rw [hy]; ring
  have hdgnl0 : deriv g_nl 0 = 0 := by
    have hd : HasDerivAt g_nl (deriv g 0 - deriv g 0 * 1) 0 :=
      hg.differentiableAt.hasDerivAt.sub ((hasDerivAt_id' 0).const_mul (deriv g 0))
    rw [hd.deriv]; ring
  obtain ⟨_, hγ_an, _, _, hgnl_all, hγ_even⟩ :=
    odd_analytic_cubic_dslope hgnl_an hgnl_odd (by simp [g_nl, hg0]) hdgnl0
  have hσ_an : AnalyticAt ℝ (sabatiniSigma f g) 0 := (hψ_an.pow 2).sub hγ_an
  refine ⟨hA_an, hψ_an, hσ_an, hA0, fun y ↦ ?_, ?_⟩
  · have hA_eq : sabatiniA f y = y ^ 2 * sabatiniPsi f y := (hΦ_all y).2.1
    have hΦ_eq : sabatiniPhi f y = y ^ 3 * sabatiniPsi f y := (hΦ_all y).2.2
    have hgnl_eq : g y - deriv g 0 * y = y ^ 3 * sabatiniGamma g y := (hgnl_all y).2.2
    refine ⟨hA_eq, by dsimp only [sabatiniSigma]; linear_combination hgnl_eq, ?_⟩
    rw [sabatiniTau_apply]
    change sabatiniPhi f y ^ 2 - y ^ 3 * (g y - deriv g 0 * y) = y ^ 6 * sabatiniSigma f g y
    rw [hΦ_eq, hgnl_eq]; dsimp only [sabatiniSigma]; ring
  · filter_upwards [hψ_even, hγ_even, hΦ_deriv, hA_an.eventually_analyticAt] with
      y hyψ hyγ hyΦ hyA
    refine ⟨by dsimp only [sabatiniSigma, sabatiniPsi, sabatiniA, sabatiniGamma]; rw [hyψ, hyγ], ?_⟩
    have hA_d : HasDerivAt (sabatiniA f) (deriv (sabatiniA f) y) y :=
      hyA.differentiableAt.hasDerivAt
    have h_ev : (fun x ↦ ∫ s in (0 : ℝ)..x, s * f s) =ᶠ[𝓝 y] (fun x ↦ x * sabatiniA f x) :=
      .of_forall fun x ↦ (hΦ_all x).1
    have h_rel : 1 * sabatiniA f y + y * deriv (sabatiniA f) y = y * f y :=
      (((hasDerivAt_id' y).fun_mul hA_d).congr_of_eventuallyEq h_ev).unique hyΦ
    have hderiv_eq : deriv (sabatiniA f) y = f y - y * sabatiniPsi f y := by
      rcases eq_or_ne y 0 with rfl | hy
      · have hd0 : deriv (sabatiniA f) 0 = 0 := by
          rw [← dslope_same (sabatiniA f) 0]; exact hdA0_dslope
        rw [hd0, hf0]; ring
      · have hA_eq : sabatiniA f y = y ^ 2 * sabatiniPsi f y := (hΦ_all y).2.1
        rw [one_mul, hA_eq] at h_rel
        have hfac : y * (y * sabatiniPsi f y + deriv (sabatiniA f) y - f y) = 0 := by
          linear_combination h_rel
        linarith [mul_left_cancel₀ hy (hfac.trans (mul_zero y).symm)]
    exact hderiv_eq ▸ hA_d

private lemma lipschitzOnWith_Icc_of_deriv {F F' : ℝ → ℝ} {r : ℝ}
    (hF : ∀ x ∈ Icc (-r) r, HasDerivAt F (F' x) x) (hF' : ContinuousOn F' (Icc (-r) r)) :
    ∃ K : ℝ≥0, LipschitzOnWith K F (Icc (-r) r) := by
  rcases lt_or_ge r (-r) with hlt | _
  · exact ⟨0, by simp [Icc_eq_empty_of_lt hlt]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF'
  refine ⟨Real.toNNReal (max M 0), (convex_Icc (-r) r).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x hx ↦ (hF x hx).hasDerivWithinAt) fun x hx ↦ ?_⟩
  change ‖F' x‖ ≤ (Real.toNNReal (max M 0) : ℝ)
  exact (hM x hx).trans ((le_max_left M 0).trans_eq (Real.coe_toNNReal _ (le_max_right M 0)).symm)

private lemma exists_sabatini_box {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hf_odd : ∀ᶠ y in 𝓝 0, f (-y) = -f y) (hg_odd : ∀ᶠ y in 𝓝 0, g (-y) = -g y)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hg'0 : 0 < deriv g 0) {r_max : ℝ} (hr_max : 0 < r_max) :
    ∃ (r₀ M_σ : ℝ) (Lf Kg : ℝ≥0), 0 < r₀ ∧ r₀ ≤ r_max ∧ 0 ≤ M_σ ∧ M_σ * r₀ ^ 2 ≤ deriv g 0 / 2 ∧
      LipschitzOnWith Lf f (Icc (-r₀) r₀) ∧ LipschitzOnWith Kg g (Icc (-r₀) r₀) ∧
      ContinuousOn (sabatiniPsi f) (Icc (-r₀) r₀) ∧
      ContinuousOn (sabatiniSigma f g) (Icc (-r₀) r₀) ∧
      ∀ x ∈ Icc (-r₀) r₀, f (-x) = -f x ∧ g (-x) = -g x ∧
        sabatiniSigma f g (-x) = sabatiniSigma f g x ∧
        HasDerivAt (sabatiniA f) (f x - x * sabatiniPsi f x) x ∧ |sabatiniSigma f g x| ≤ M_σ := by
  obtain ⟨_, hψ_an, hσ_an, _, _, hjet_ev⟩ := sabatini_jet_properties hf hg hf_odd hg_odd hf0 hg0
  have hloc : ∀ᶠ x in 𝓝 (0 : ℝ), f (-x) = -f x ∧ g (-x) = -g x ∧
      sabatiniSigma f g (-x) = sabatiniSigma f g x ∧
      HasDerivAt (sabatiniA f) (f x - x * sabatiniPsi f x) x ∧
      HasDerivAt f (deriv f x) x ∧ ContinuousAt (deriv f) x ∧
      HasDerivAt g (deriv g x) x ∧ ContinuousAt (deriv g) x ∧
      ContinuousAt (sabatiniPsi f) x ∧ ContinuousAt (sabatiniSigma f g) x := by
    filter_upwards [hf_odd, hg_odd, hjet_ev, hf.eventually_analyticAt,
      hf.deriv.eventually_analyticAt, hg.eventually_analyticAt, hg.deriv.eventually_analyticAt,
      hψ_an.eventually_analyticAt, hσ_an.eventually_analyticAt] with
      x hfo hgo hj hfa hfda hga hgda hψa hσa
    exact ⟨hfo, hgo, hj.1, hj.2, hfa.differentiableAt.hasDerivAt, hfda.continuousAt,
      hga.differentiableAt.hasDerivAt, hgda.continuousAt, hψa.continuousAt, hσa.continuousAt⟩
  obtain ⟨r_b, hr_b, hball⟩ := Metric.eventually_nhds_iff_ball.1 hloc
  let r₁ := min r_max (r_b / 2); have hr₁_pos : 0 < r₁ := lt_min hr_max (half_pos hr_b)
  have hmem_b : ∀ x ∈ Icc (-r₁) r₁, x ∈ ball (0 : ℝ) r_b := fun x hx ↦ by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    have hle : r₁ ≤ r_b / 2 := min_le_right _ _
    exact ⟨by linarith [hx.1, hr_b], by linarith [hx.2, hr_b]⟩
  have hσ_c₁ : ContinuousOn (sabatiniSigma f g) (Icc (-r₁) r₁) :=
    fun x hx ↦ (hball x (hmem_b x hx)).2.2.2.2.2.2.2.2.2.continuousWithinAt
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ_c₁
  let M_σ := max M' 0; have hM_σ_nn : 0 ≤ M_σ := le_max_right _ _
  let r₀ := min r₁ √(deriv g 0 / (2 * (M_σ + 1)))
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (Real.sqrt_pos.mpr (by positivity))
  have hr₀_le_r₁ : r₀ ≤ r₁ := min_le_left _ _
  have hsub : Icc (-r₀) r₀ ⊆ Icc (-r₁) r₁ := fun x hx ↦ ⟨by linarith [hx.1], hx.2.trans hr₀_le_r₁⟩
  have hr₀_sq_bd : M_σ * r₀ ^ 2 ≤ deriv g 0 / 2 := by
    have h2 : r₀ ^ 2 ≤ deriv g 0 / (2 * (M_σ + 1)) :=
      (pow_le_pow_left₀ hr₀_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    calc M_σ * r₀ ^ 2 ≤ (M_σ + 1) * r₀ ^ 2 := by nlinarith [sq_nonneg r₀]
      _ ≤ (M_σ + 1) * (deriv g 0 / (2 * (M_σ + 1))) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = deriv g 0 / 2 := by field_simp [(by positivity : 0 < M_σ + 1)]
  obtain ⟨Lf, hLf⟩ := lipschitzOnWith_Icc_of_deriv
    (fun x hx ↦ (hball x (hmem_b x (hsub hx))).2.2.2.2.1)
    (fun x hx ↦ (hball x (hmem_b x (hsub hx))).2.2.2.2.2.1.continuousWithinAt)
  obtain ⟨Kg, hKg⟩ := lipschitzOnWith_Icc_of_deriv
    (fun x hx ↦ (hball x (hmem_b x (hsub hx))).2.2.2.2.2.2.1)
    (fun x hx ↦ (hball x (hmem_b x (hsub hx))).2.2.2.2.2.2.2.1.continuousWithinAt)
  refine ⟨r₀, M_σ, Lf, Kg, hr₀_pos, hr₀_le_r₁.trans (min_le_left _ _), hM_σ_nn, hr₀_sq_bd,
    hLf, hKg, fun x hx ↦ (hball x (hmem_b x (hsub hx))).2.2.2.2.2.2.2.2.1.continuousWithinAt,
    hσ_c₁.mono hsub, fun x hx ↦ ?_⟩
  have hb := hball x (hmem_b x (hsub hx))
  have hbd : |sabatiniSigma f g x| ≤ M' := by simpa [Real.norm_eq_abs] using hM' x (hsub hx)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hbd.trans (le_max_left _ _)⟩

end SabatiniJet

/-! ### 2. Global Liénard Uniqueness, Polar Angle Lift, and Periodic Orbit Integral -/

section SabatiniPolarOrbit

private lemma eq_of_isLienardSol_eq_at {f g y₁ y₂ : ℝ → ℝ} {r M t₀ : ℝ} {Lf Kg : ℝ≥0}
    (hsol₁ : IsLienardSol f g y₁) (hsol₂ : IsLienardSol f g y₂) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hLf : LipschitzOnWith Lf f (Icc (-r) r)) (hKg : LipschitzOnWith Kg g (Icc (-r) r))
    (hbnd₁ : ∀ t, y₁ t ∈ Icc (-r) r ∧ |deriv y₁ t| ≤ M) (hbnd₂ : ∀ t, y₂ t ∈ Icc (-r) r)
    (ht₀ : y₁ t₀ = y₂ t₀ ∧ deriv y₁ t₀ = deriv y₂ t₀) :
    ∀ t, y₁ t = y₂ t ∧ deriv y₁ t = deriv y₂ t := fun t ↦ by
  let x : ℝ → ℝ × ℝ := fun s ↦ (y₁ s - y₂ s, deriv y₁ s - deriv y₂ s)
  let x' : ℝ → ℝ × ℝ := fun s ↦
    (deriv y₁ s - deriv y₂ s,
      -(f (y₁ s) * deriv y₁ s + g (y₁ s)) - -(f (y₂ s) * deriv y₂ s + g (y₂ s)))
  let Mf := |f 0| + (Lf : ℝ) * r; let K := max 1 (Mf + (Lf : ℝ) * M + (Kg : ℝ))
  have h_eq := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (E := ℝ × ℝ) (f := x)
    (f' := x') (K := K) (a := min t t₀) (b := max t t₀) (c := t₀)
    (fun s _ ↦ HasDerivAt.hasDerivWithinAt
      (((hsol₁.hasDerivAt_deriv s).sub (hsol₂.hasDerivAt_deriv s)).prodMk
        ((hsol₁.hasDerivAt_second s).sub (hsol₂.hasDerivAt_second s))))
    (fun s _ ↦ by
      have hs₁ := (hbnd₁ s).1; have hs₂ := hbnd₂ s
      have hf₂_bd : |f (y₂ s)| ≤ Mf := by
        have h1 := hLf.dist_le_mul (y₂ s) hs₂ 0 ⟨by linarith, hr⟩
        rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
        linarith [abs_sub_abs_le_abs_sub (f (y₂ s)) (f 0), h1,
          mul_le_mul_of_nonneg_left (abs_le.mpr hs₂) Lf.coe_nonneg]
      have hff : |f (y₁ s) - f (y₂ s)| ≤ (Lf : ℝ) * |y₁ s - y₂ s| := by
        simpa [Real.dist_eq] using hLf.dist_le_mul (y₁ s) hs₁ (y₂ s) hs₂
      have hgg : |g (y₁ s) - g (y₂ s)| ≤ (Kg : ℝ) * |y₁ s - y₂ s| := by
        simpa [Real.dist_eq] using hKg.dist_le_mul (y₁ s) hs₁ (y₂ s) hs₂
      have hnx : ‖x s‖ = max |y₁ s - y₂ s| |deriv y₁ s - deriv y₂ s| := by simp [x, Prod.norm_def]
      have hnx' : ‖x' s‖ = max |deriv y₁ s - deriv y₂ s|
          |-(f (y₁ s) * deriv y₁ s + g (y₁ s)) - -(f (y₂ s) * deriv y₂ s + g (y₂ s))| := by
        simp [x', Prod.norm_def]
      rw [hnx, hnx']
      refine max_le ((le_max_right _ _).trans (le_mul_of_one_le_left (by positivity)
        (le_max_left 1 _))) ?_
      let N := max |y₁ s - y₂ s| |deriv y₁ s - deriv y₂ s|
      rw [show -(f (y₁ s) * deriv y₁ s + g (y₁ s)) - -(f (y₂ s) * deriv y₂ s + g (y₂ s)) =
          -(f (y₂ s) * (deriv y₁ s - deriv y₂ s)) - (f (y₁ s) - f (y₂ s)) * deriv y₁ s -
            (g (y₁ s) - g (y₂ s)) by ring]
      have ht1 : |-(f (y₂ s) * (deriv y₁ s - deriv y₂ s))| ≤ Mf * N := by
        rw [abs_neg, abs_mul]; exact (mul_le_mul_of_nonneg_right hf₂_bd (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      have ht2 : |(f (y₁ s) - f (y₂ s)) * deriv y₁ s| ≤ (Lf : ℝ) * M * N := by
        rw [abs_mul]
        exact (mul_le_mul hff (hbnd₁ s).2 (abs_nonneg _)
          (mul_nonneg Lf.coe_nonneg (abs_nonneg _))).trans
          (by rw [show (Lf : ℝ) * |y₁ s - y₂ s| * M = (Lf : ℝ) * M * |y₁ s - y₂ s| by ring]
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg Lf.coe_nonneg hM))
      have ht3 : |g (y₁ s) - g (y₂ s)| ≤ (Kg : ℝ) * N :=
        hgg.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) Kg.coe_nonneg)
      have h12 := abs_sub (-(f (y₂ s) * (deriv y₁ s - deriv y₂ s)))
        ((f (y₁ s) - f (y₂ s)) * deriv y₁ s)
      have h123 := abs_sub
        (-(f (y₂ s) * (deriv y₁ s - deriv y₂ s)) - (f (y₁ s) - f (y₂ s)) * deriv y₁ s)
        (g (y₁ s) - g (y₂ s))
      exact (by linarith : _ ≤ (Mf + (Lf : ℝ) * M + (Kg : ℝ)) * N).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)))
    ⟨min_le_right t t₀, le_max_right t t₀⟩ (by simp [x, ht₀.1, ht₀.2])
    t ⟨min_le_left t t₀, le_max_left t t₀⟩
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst h_eq), sub_eq_zero.mp (congrArg Prod.snd h_eq)⟩

private lemma neg_symm_of_isLienardSol_zero {f g y : ℝ → ℝ} {r M c : ℝ} {Lf Kg : ℝ≥0}
    (hsol : IsLienardSol f g y) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hLf : LipschitzOnWith Lf f (Icc (-r) r)) (hKg : LipschitzOnWith Kg g (Icc (-r) r))
    (hf_odd : ∀ x ∈ Icc (-r) r, f (-x) = -f x) (hg_odd : ∀ x ∈ Icc (-r) r, g (-x) = -g x)
    (hbnd : ∀ t, y t ∈ Icc (-r) r ∧ |deriv y t| ≤ M) (hy_c : y c = 0) :
    ∀ t, y (2 * c - t) = -y t := by
  let y_ref : ℝ → ℝ := fun s ↦ -y (-s)
  have href_sol : IsLienardSol f g y_ref :=
    hsol.neg_comp_neg_of_odd (fun s ↦ hf_odd _ (hbnd s).1) (fun s ↦ hg_odd _ (hbnd s).1)
  let y₂ : ℝ → ℝ := fun t ↦ y_ref (t + -(2 * c))
  have hy₂_sol : IsLienardSol f g y₂ := href_sol.comp_add_const (-(2 * c))
  have hy₂_eq : ∀ t, y₂ t = -y (2 * c - t) := fun t ↦ by dsimp only [y₂, y_ref]; congr 2; ring
  have hy₂_d_c : HasDerivAt y₂ (deriv y c) c := by
    have hinner : HasDerivAt (fun t : ℝ ↦ 2 * c - t) (-1) c := by
      simpa using (hasDerivAt_id' c).const_sub (2 * c)
    have hd : HasDerivAt (fun t : ℝ ↦ -y (2 * c - t)) (deriv y c) c :=
      (((hsol.hasDerivAt_deriv (2 * c - c)).comp c hinner).neg).congr_deriv
        (by rw [show 2 * c - c = c by ring]; ring)
    exact hd.congr_of_eventuallyEq (.of_forall hy₂_eq)
  have h_all := eq_of_isLienardSol_eq_at hsol hy₂_sol hr hM hLf hKg hbnd
    (fun t ↦ by
      rw [hy₂_eq t]; exact ⟨by linarith [(hbnd (2 * c - t)).1.2],
        by linarith [(hbnd (2 * c - t)).1.1]⟩)
    ⟨by rw [hy₂_eq c, show 2 * c - c = c by ring, hy_c, neg_zero], hy₂_d_c.deriv.symm⟩
  intro t; have h1 := (h_all t).1; rw [hy₂_eq t] at h1; linarith

private lemma global_polar_lift {P P' Q Q' : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (P' t) t) (hQ : ∀ t, HasDerivAt Q (Q' t) t)
    (hP' : Continuous P') (hQ' : Continuous Q') (hpos : ∀ t, 0 < P t ^ 2 + Q t ^ 2) :
    let ω_ang : ℝ → ℝ := fun t ↦ (P t * Q' t - Q t * P' t) / (P t ^ 2 + Q t ^ 2)
    ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ t, HasDerivAt θ (ω_ang t) t) ∧
      ∀ t, P t = √(P t ^ 2 + Q t ^ 2) * Real.cos (θ t) ∧
        Q t = √(P t ^ 2 + Q t ^ 2) * Real.sin (θ t) := by
  intro ω_ang
  have hP_c : Continuous P := continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt
  have hQ_c : Continuous Q := continuous_iff_continuousAt.mpr fun t ↦ (hQ t).continuousAt
  have hω_c : Continuous ω_ang :=
    ((hP_c.mul hQ').sub (hQ_c.mul hP')).div ((hP_c.pow 2).add (hQ_c.pow 2)) fun t ↦ (hpos t).ne'
  let ζ₀ : ℂ := ⟨P 0, Q 0⟩; let θ₀ : ℝ := Complex.arg ζ₀
  let θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in (0 : ℝ)..t, ω_ang s
  have hθ_d : ∀ t, HasDerivAt θ (ω_ang t) t :=
    fun t ↦ (hω_c.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add θ₀
  have hθ_c : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦ (hθ_d t).continuousAt
  let R : ℝ → ℝ := fun t ↦ √(P t ^ 2 + Q t ^ 2)
  have hR_pos : ∀ t, 0 < R t := fun t ↦ Real.sqrt_pos.mpr (hpos t)
  let p : ℝ → ℝ := fun t ↦ P t / R t; let q : ℝ → ℝ := fun t ↦ Q t / R t
  let c : ℝ → ℝ := fun t ↦ p t * Real.cos (θ t) + q t * Real.sin (θ t)
  let s : ℝ → ℝ := fun t ↦ -p t * Real.sin (θ t) + q t * Real.cos (θ t)
  have hcs_d : ∀ t, HasDerivAt c 0 t ∧ HasDerivAt s 0 t := fun t ↦ by
    have hRt_ne := (hR_pos t).ne'
    have hR_sq : R t ^ 2 = P t ^ 2 + Q t ^ 2 := Real.sq_sqrt (hpos t).le
    have hsum : HasDerivAt (fun x ↦ P x ^ 2 + Q x ^ 2) (2 * P t * P' t + 2 * Q t * Q' t) t := by
      convert ((hP t).pow 2).fun_add ((hQ t).pow 2) using 1; ring
    have hR_d := hsum.sqrt (hpos t).ne'
    have hp_d : HasDerivAt p (-(ω_ang t) * q t) t := by
      refine ((hP t).fun_div hR_d hRt_ne).congr_deriv ?_
      dsimp only [ω_ang, q]; rw [show √(P t ^ 2 + Q t ^ 2) = R t from rfl]
      field_simp [hRt_ne, (hpos t).ne']; rw [hR_sq]; ring
    have hq_d : HasDerivAt q (ω_ang t * p t) t := by
      refine ((hQ t).fun_div hR_d hRt_ne).congr_deriv ?_
      dsimp only [ω_ang, p]; rw [show √(P t ^ 2 + Q t ^ 2) = R t from rfl]
      field_simp [hRt_ne, (hpos t).ne']; rw [hR_sq]; ring
    have hcd := (Real.hasDerivAt_cos (θ t)).comp t (hθ_d t)
    have hsd := (Real.hasDerivAt_sin (θ t)).comp t (hθ_d t)
    exact ⟨((hp_d.fun_mul hcd).fun_add (hq_d.fun_mul hsd)).congr_deriv (by simp; ring),
      ((hp_d.neg.fun_mul hsd).fun_add (hq_d.fun_mul hcd)).congr_deriv (by simp; ring)⟩
  have hζ_norm : ‖ζ₀‖ = R 0 := by rw [Complex.norm_def]; simp [Complex.normSq, ζ₀, R, sq]
  have hR0_ne : R 0 ≠ 0 := (hR_pos 0).ne'
  have hp0 : p 0 = Real.cos θ₀ := by
    have h := (Complex.norm_mul_cos_arg ζ₀).symm; rw [hζ_norm] at h
    dsimp only [p]; rw [show P 0 = R 0 * Real.cos θ₀ from h, mul_div_cancel_left₀ _ hR0_ne]
  have hq0 : q 0 = Real.sin θ₀ := by
    have h := (Complex.norm_mul_sin_arg ζ₀).symm; rw [hζ_norm] at h
    dsimp only [q]; rw [show Q 0 = R 0 * Real.sin θ₀ from h, mul_div_cancel_left₀ _ hR0_ne]
  have hc0 : c 0 = 1 := by
    dsimp only [c, θ]; simp only [integral_same, add_zero, hp0, hq0]
    simpa [sq] using Real.cos_sq_add_sin_sq θ₀
  have hs0 : s 0 = 0 := by
    dsimp only [s, θ]; simp only [integral_same, add_zero, hp0, hq0]; ring
  refine ⟨θ, hθ_c, hθ_d, fun t ↦ ?_⟩
  have hc1 : c t = 1 := (is_const_of_deriv_eq_zero (fun x ↦ (hcs_d x).1.differentiableAt)
    (fun x ↦ (hcs_d x).1.deriv) t 0).trans hc0
  have hs1 : s t = 0 := (is_const_of_deriv_eq_zero (fun x ↦ (hcs_d x).2.differentiableAt)
    (fun x ↦ (hcs_d x).2.deriv) t 0).trans hs0
  have htrig := Real.cos_sq_add_sin_sq (θ t)
  have hp_eq : p t = Real.cos (θ t) := by
    have h1 : p t * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) =
        c t * Real.cos (θ t) - s t * Real.sin (θ t) := by dsimp only [c, s]; ring
    rw [htrig, mul_one, hc1, hs1] at h1; linarith
  have hq_eq : q t = Real.sin (θ t) := by
    have h1 : q t * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) =
        c t * Real.sin (θ t) + s t * Real.cos (θ t) := by dsimp only [c, s]; ring
    rw [htrig, mul_one, hc1, hs1] at h1; linarith
  exact ⟨by rw [← hp_eq]; dsimp only [p]; rw [mul_div_cancel₀ _ (hR_pos t).ne'],
    by rw [← hq_eq]; dsimp only [q]; rw [mul_div_cancel₀ _ (hR_pos t).ne']⟩

private lemma sabatini_periodic_orbit_integral {f g y : ℝ → ℝ} {r₀ M_σ M_v T : ℝ} {Lf Kg : ℝ≥0}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hf_odd : ∀ᶠ x in 𝓝 0, f (-x) = -f x) (hg_odd : ∀ᶠ x in 𝓝 0, g (-x) = -g x)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hg'0 : 0 < deriv g 0)
    (hr₀_pos : 0 < r₀) (hM_σ_nn : 0 ≤ M_σ) (hM_v_nn : 0 ≤ M_v)
    (hr₀_sq_bd : M_σ * r₀ ^ 2 ≤ deriv g 0 / 2)
    (hLf : LipschitzOnWith Lf f (Icc (-r₀) r₀)) (hKg : LipschitzOnWith Kg g (Icc (-r₀) r₀))
    (hψ_c : ContinuousOn (sabatiniPsi f) (Icc (-r₀) r₀))
    (hσ_c : ContinuousOn (sabatiniSigma f g) (Icc (-r₀) r₀))
    (hbox : ∀ x ∈ Icc (-r₀) r₀,
      f (-x) = -f x ∧ g (-x) = -g x ∧ sabatiniSigma f g (-x) = sabatiniSigma f g x ∧
      HasDerivAt (sabatiniA f) (f x - x * sabatiniPsi f x) x ∧ |sabatiniSigma f g x| ≤ M_σ)
    (hsol : IsLienardSol f g y) (hne0 : (y 0, deriv y 0) ≠ (0, 0)) (hT_pos : 0 < T)
    (hper : Function.Periodic y T) (hmin : ∀ T' ∈ Ioo 0 T, ¬ Function.Periodic y T')
    (hy_bnd : ∀ t, y t ∈ Icc (-r₀) r₀ ∧ |deriv y t| ≤ M_v) :
    let ω := √(deriv g 0)
    let P : ℝ → ℝ := fun t ↦ ω * y t; let Q : ℝ → ℝ := fun t ↦ deriv y t + sabatiniA f (y t)
    let h_err : ℝ → ℝ := fun t ↦ ω * (y t) ^ 4 * sabatiniSigma f g (y t) / (P t ^ 2 + Q t ^ 2)
    ∃ t_a t_b : ℝ, t_a < t_b ∧ T = 2 * (t_b - t_a) ∧ Continuous h_err ∧
      (∀ t, 0 < P t ^ 2 + Q t ^ 2) ∧ (∀ t ∈ Ioo t_a t_b, 0 < y t) ∧
      (∀ t, |h_err t| ≤ (M_σ / ω) * (y t) ^ 2) ∧
      ω * T - 2 * π = ∫ t in t_a..(t_a + T), h_err t := by
  intro ω P Q h_err
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hg'0
  have hω_sq : ω ^ 2 = deriv g 0 := Real.sq_sqrt hg'0.le
  obtain ⟨_, _, _, hA0, hjet_all, _⟩ := sabatini_jet_properties hf hg hf_odd hg_odd hf0 hg0
  have hPQ_pos : ∀ t, 0 < P t ^ 2 + Q t ^ 2 := fun t ↦ by
    by_contra! hle
    have hP0 : P t = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (P t), sq_nonneg (Q t)])
    have hQ0 : Q t = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (P t), sq_nonneg (Q t)])
    have hyt0 : y t = 0 := mul_left_cancel₀ hω_pos.ne' (hP0.trans (mul_zero ω).symm)
    have hdyt0 : deriv y t = 0 := by
      dsimp only [Q] at hQ0; rw [hyt0, hA0, add_zero] at hQ0; exact hQ0
    have hzero_sol : IsLienardSol f g (fun _ ↦ 0) :=
      ⟨fun _ ↦ 0, fun s ↦ hasDerivAt_const s 0, fun s ↦ by simpa [hg0] using hasDerivAt_const s 0⟩
    have h0 := eq_of_isLienardSol_eq_at hsol hzero_sol hr₀_pos.le hM_v_nn hLf hKg hy_bnd
      (fun _ ↦ ⟨by linarith, hr₀_pos.le⟩) ⟨hyt0, by rw [deriv_const]; exact hdyt0⟩ 0
    rw [deriv_const] at h0; exact hne0 (Prod.ext h0.1 h0.2)
  let P' : ℝ → ℝ := fun t ↦ ω * deriv y t
  let Q' : ℝ → ℝ := fun t ↦
    -(deriv g 0) * y t - y t * sabatiniPsi f (y t) * Q t + (y t) ^ 3 * sabatiniSigma f g (y t)
  have hP_d : ∀ t, HasDerivAt P (P' t) t := fun t ↦ (hsol.hasDerivAt_deriv t).const_mul ω
  have hQ_d : ∀ t, HasDerivAt Q (Q' t) t := fun t ↦ by
    have hA_yt := (hbox (y t) (hy_bnd t).1).2.2.2.1.comp t (hsol.hasDerivAt_deriv t)
    have h_all_yt := hjet_all (y t)
    refine ((hsol.hasDerivAt_second t).add hA_yt).congr_deriv ?_
    have hdy_eq : deriv y t = Q t - (y t) ^ 2 * sabatiniPsi f (y t) := by
      dsimp only [Q]; rw [h_all_yt.1]; ring
    dsimp only [Q']; rw [h_all_yt.2.1, hdy_eq]; ring
  have hy_c := hsol.continuous; have hdy_c := hsol.continuous_deriv
  have hψy_c : Continuous (fun t ↦ sabatiniPsi f (y t)) :=
    hψ_c.comp_continuous hy_c fun t ↦ (hy_bnd t).1
  have hσy_c : Continuous (fun t ↦ sabatiniSigma f g (y t)) :=
    hσ_c.comp_continuous hy_c fun t ↦ (hy_bnd t).1
  have hAy_c : Continuous (fun t ↦ sabatiniA f (y t)) := by
    rw [show (fun t ↦ sabatiniA f (y t)) = fun t ↦ (y t) ^ 2 * sabatiniPsi f (y t) from
      funext fun t ↦ (hjet_all (y t)).1]; exact (hy_c.pow 2).mul hψy_c
  have hQ_c : Continuous Q := hdy_c.add hAy_c
  have hP'_c : Continuous P' := continuous_const.mul hdy_c
  have hQ'_c : Continuous Q' :=
    (((continuous_const.mul hy_c).sub ((hy_c.mul hψy_c).mul hQ_c)).add ((hy_c.pow 3).mul hσy_c))
  obtain ⟨θ, hθ_c, hθ_d, hθ_eq⟩ := global_polar_lift hP_d hQ_d hP'_c hQ'_c hPQ_pos
  let ω_ang : ℝ → ℝ := fun t ↦ (P t * Q' t - Q t * P' t) / (P t ^ 2 + Q t ^ 2)
  have hω_ang_eq : ∀ t, ω_ang t = -ω + h_err t := fun t ↦ by
    have hne := (hPQ_pos t).ne'
    have hdy_eq : deriv y t = Q t - (y t) ^ 2 * sabatiniPsi f (y t) := by
      dsimp only [Q]; rw [(hjet_all (y t)).1]; ring
    have hnum : P t * Q' t - Q t * P' t =
        -ω * (P t ^ 2 + Q t ^ 2) + ω * (y t) ^ 4 * sabatiniSigma f g (y t) := by
      dsimp only [P, P', Q']; rw [← hω_sq, hdy_eq]; ring
    dsimp only [ω_ang, h_err]; rw [hnum, add_div, mul_div_cancel_right₀ (-ω) hne]
  have hh_err_c : Continuous h_err :=
    (((continuous_const.mul (hy_c.pow 4)).mul hσy_c).div
      (((continuous_const.mul hy_c).pow 2).add (hQ_c.pow 2)) fun t ↦ (hPQ_pos t).ne')
  have hh_err_bd : ∀ t, |h_err t| ≤ (M_σ / ω) * (y t) ^ 2 := fun t ↦ by
    dsimp only [h_err]; rw [abs_div, abs_of_pos (hPQ_pos t), div_le_iff₀ (hPQ_pos t)]
    have hσ_le : |sabatiniSigma f g (y t)| ≤ M_σ := (hbox (y t) (hy_bnd t).1).2.2.2.2
    have hP_le : (ω * y t) ^ 2 ≤ P t ^ 2 + Q t ^ 2 := by dsimp only [P]; linarith [sq_nonneg (Q t)]
    have hnum_eq : |ω * (y t) ^ 4 * sabatiniSigma f g (y t)| =
        (|sabatiniSigma f g (y t)| / ω) * (y t) ^ 2 * (ω * y t) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hω_pos, abs_of_nonneg (by positivity : 0 ≤ (y t) ^ 4)]
      field_simp [hω_pos.ne']
    rw [hnum_eq]
    calc (|sabatiniSigma f g (y t)| / ω) * (y t) ^ 2 * (ω * y t) ^ 2
        ≤ (M_σ / ω) * (y t) ^ 2 * (ω * y t) ^ 2 := by gcongr
      _ ≤ (M_σ / ω) * (y t) ^ 2 * (P t ^ 2 + Q t ^ 2) :=
          mul_le_mul_of_nonneg_left hP_le (by positivity)
  have hω_ang_le : ∀ t, ω_ang t ≤ -(ω / 2) := fun t ↦ by
    have hyt_sq : (y t) ^ 2 ≤ r₀ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hy_bnd t).1) 2
    have h1 : |h_err t| ≤ ω / 2 := calc |h_err t| ≤ (M_σ / ω) * (y t) ^ 2 := hh_err_bd t
      _ ≤ (M_σ / ω) * r₀ ^ 2 := mul_le_mul_of_nonneg_left hyt_sq (by positivity)
      _ = (M_σ * r₀ ^ 2) / ω := by ring
      _ ≤ (deriv g 0 / 2) / ω := div_le_div_of_nonneg_right hr₀_sq_bd hω_pos.le
      _ = ω / 2 := by rw [← hω_sq]; field_simp [hω_pos.ne']
    rw [hω_ang_eq t]; linarith [(abs_le.mp h1).2]
  have hθ_anti : StrictAnti θ := strictAnti_of_deriv_neg fun t ↦ by
    rw [(hθ_d t).deriv]; linarith [hω_ang_le t]
  let φ_lin : ℝ → ℝ := fun t ↦ θ t + (ω / 2) * t
  have hφ_d : ∀ t, HasDerivAt φ_lin (ω_ang t + ω / 2) t := fun t ↦
    (hθ_d t).add (((hasDerivAt_id' t).const_mul (ω / 2)).congr_deriv (mul_one _))
  have hφ_anti : Antitone φ_lin :=
    antitone_of_deriv_nonpos (fun t ↦ (hφ_d t).differentiableAt) fun t ↦ by
      rw [(hφ_d t).deriv]; linarith [hω_ang_le t]
  let B : ℝ := 2 * (|θ 0| + π) / ω; have hB_pos : 0 < B := by positivity
  have hθ_negB : π / 2 < θ (-B) := by
    have h := hφ_anti (by linarith : -B ≤ 0); dsimp only [φ_lin] at h
    have hmul : (ω / 2) * (-B) = -(|θ 0| + π) := by dsimp only [B]; field_simp [hω_pos.ne']
    rw [mul_zero, add_zero, hmul] at h; linarith [neg_abs_le (θ 0), Real.pi_pos]
  have hθ_posB : θ B < -(π / 2) := by
    have h := hφ_anti hB_pos.le; dsimp only [φ_lin] at h
    have hmul : (ω / 2) * B = |θ 0| + π := by dsimp only [B]; field_simp [hω_pos.ne']
    rw [mul_zero, add_zero, hmul] at h; linarith [le_abs_self (θ 0), Real.pi_pos]
  obtain ⟨t_a, _, hta_θ⟩ := intermediate_value_Icc' (by linarith : -B ≤ B) hθ_c.continuousOn
    ⟨hθ_posB.le.trans (by linarith [Real.pi_pos]), hθ_negB.le⟩
  obtain ⟨t_b, _, htb_θ⟩ := intermediate_value_Icc' (by linarith : -B ≤ B) hθ_c.continuousOn
    ⟨hθ_posB.le, (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 2).trans hθ_negB.le⟩
  have htab_lt : t_a < t_b := by
    by_contra! hle; linarith [hθ_anti.antitone hle, hta_θ, htb_θ, Real.pi_pos]
  let τ₁ := t_b - t_a
  have hya : y t_a = 0 := by
    have hP0 : P t_a = 0 := by rw [(hθ_eq t_a).1, hta_θ, Real.cos_pi_div_two, mul_zero]
    exact mul_left_cancel₀ hω_pos.ne' (hP0.trans (mul_zero ω).symm)
  have hyb : y t_b = 0 := by
    have hP0 : P t_b = 0 := by
      rw [(hθ_eq t_b).1, htb_θ, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
    exact mul_left_cancel₀ hω_pos.ne' (hP0.trans (mul_zero ω).symm)
  have hdya_pos : 0 < deriv y t_a := by
    have hQa : Q t_a = deriv y t_a := by dsimp only [Q]; rw [hya, hA0, add_zero]
    have hQ := (hθ_eq t_a).2; rw [hta_θ, Real.sin_pi_div_two, mul_one] at hQ
    exact (Real.sqrt_pos.mpr (hPQ_pos t_a)).trans_eq (hQ.symm.trans hQa)
  have hdyb_neg : deriv y t_b < 0 := by
    have hQb : Q t_b = deriv y t_b := by dsimp only [Q]; rw [hyb, hA0, add_zero]
    have hQ := (hθ_eq t_b).2; rw [htb_θ, Real.sin_neg, Real.sin_pi_div_two, mul_neg_one] at hQ
    exact (hQb.symm.trans hQ).trans_lt (neg_lt_zero.mpr (Real.sqrt_pos.mpr (hPQ_pos t_b)))
  have hy_Ioo_pos : ∀ t ∈ Ioo t_a t_b, 0 < y t := fun t ht ↦ by
    have hP_pos : 0 < P t := by
      rw [(hθ_eq t).1]
      exact mul_pos (Real.sqrt_pos.mpr (hPQ_pos t))
        (Real.cos_pos_of_mem_Ioo ⟨htb_θ ▸ hθ_anti ht.2, hta_θ ▸ hθ_anti ht.1⟩)
    exact pos_of_mul_pos_right hP_pos hω_pos.le
  have hsym_a : ∀ t, y (2 * t_a - t) = -y t :=
    neg_symm_of_isLienardSol_zero hsol hr₀_pos.le hM_v_nn hLf hKg
      (fun x hx ↦ (hbox x hx).1) (fun x hx ↦ (hbox x hx).2.1) hy_bnd hya
  have hsym_b : ∀ t, y (2 * t_b - t) = -y t :=
    neg_symm_of_isLienardSol_zero hsol hr₀_pos.le hM_v_nn hLf hKg
      (fun x hx ↦ (hbox x hx).1) (fun x hx ↦ (hbox x hx).2.1) hy_bnd hyb
  have hderiv_per : ∀ {p : ℝ}, Function.Periodic y p → deriv y (t_a + p) = deriv y t_a :=
    fun {p} hp ↦ by
      have hc : HasDerivAt (fun s ↦ y (s + p)) (deriv y (t_a + p)) t_a := by
        simpa [Function.comp_def] using
          (hsol.hasDerivAt_deriv (t_a + p)).comp t_a ((hasDerivAt_id' t_a).add_const p)
      exact ((hc.congr_of_eventuallyEq (.of_forall fun s ↦ (hp s).symm)).deriv).symm.trans
        (hsol.hasDerivAt_deriv t_a).deriv
  have hper_2τ : Function.Periodic y (2 * τ₁) := fun t ↦ by
    rw [show t + 2 * τ₁ = 2 * t_b - (2 * t_a - t) by dsimp only [τ₁]; ring,
      hsym_b, hsym_a, neg_neg]
  have hmin_2τ : ∀ T' ∈ Ioo 0 (2 * τ₁), ¬ Function.Periodic y T' := fun T' hT' hper' ↦ by
    have hyT' : y (t_a + T') = 0 := (hper' t_a).trans hya
    rcases lt_trichotomy T' τ₁ with hlt | heq | hgt
    · exact (hy_Ioo_pos (t_a + T') ⟨by linarith [hT'.1], by dsimp only [τ₁] at hlt; linarith⟩).ne'
        hyT'
    · have hd_eq := hderiv_per hper'
      rw [show t_a + T' = t_b by rw [heq]; dsimp only [τ₁]; ring] at hd_eq; linarith
    · have href_pos : 0 < y (2 * t_b - (t_a + T')) := hy_Ioo_pos (2 * t_b - (t_a + T'))
        ⟨by dsimp only [τ₁] at hT'; linarith [hT'.2], by dsimp only [τ₁] at hgt; linarith⟩
      rw [hsym_b (t_a + T'), hyT', neg_zero] at href_pos; exact lt_irrefl 0 href_pos
  have hT_eq_2τ : T = 2 * τ₁ := by
    rcases lt_trichotomy T (2 * τ₁) with hlt | heq | hgt
    · exact False.elim (hmin_2τ T ⟨hT_pos, hlt⟩ hper)
    · exact heq
    · exact False.elim (hmin (2 * τ₁) ⟨by dsimp only [τ₁]; linarith, hgt⟩ hper_2τ)
  have hθ_end : θ (t_a + T) = -(3 * π / 2) := by
    have htb_lt_end : t_b < t_a + T := by rw [hT_eq_2τ]; dsimp only [τ₁]; linarith
    have hcos_nz : ∀ s ∈ Ioo t_b (t_a + T), Real.cos (θ s) ≠ 0 := fun s hs hcos0 ↦ by
      have hp := hy_Ioo_pos (2 * t_b - s)
        ⟨by rw [hT_eq_2τ] at hs; dsimp only [τ₁] at hs; linarith [hs.2], by linarith [hs.1]⟩
      rw [hsym_b s] at hp; have hPs : P s = 0 := by rw [(hθ_eq s).1, hcos0, mul_zero]
      linarith [mul_left_cancel₀ hω_pos.ne' (hPs.trans (mul_zero ω).symm)]
    have h_ge : -(3 * π / 2) ≤ θ (t_a + T) := by
      by_contra! hlt
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' htb_lt_end.le hθ_c.continuousOn
        ⟨hlt.le, by rw [htb_θ]; linarith [Real.pi_pos]⟩
      have hs_oo : s ∈ Ioo t_b (t_a + T) := ⟨hs_mem.1.lt_of_ne fun h ↦ by
          rw [← h, htb_θ] at hs_eq; linarith [Real.pi_pos],
        hs_mem.2.lt_of_ne fun h ↦ by rw [h] at hs_eq; linarith⟩
      exact hcos_nz s hs_oo (by
        rw [hs_eq, show -(3 * π / 2) = π / 2 - 2 * π by ring, Real.cos_sub_two_pi,
          Real.cos_pi_div_two])
    have h_lt : θ (t_a + T) < -(π / 2) := htb_θ ▸ hθ_anti htb_lt_end
    have hy_end : y (t_a + T) = 0 := (hper t_a).trans hya
    have hP_end : P (t_a + T) = 0 := by dsimp only [P]; rw [hy_end, mul_zero]
    have hQ_end : Q (t_a + T) = deriv y t_a := by
      dsimp only [Q]; rw [hy_end, hA0, add_zero, hderiv_per hper]
    have hsin_end : Real.sin (θ (t_a + T)) = 1 := by
      have hQ_sin := (hθ_eq (t_a + T)).2
      rw [hP_end, hQ_end, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hdya_pos.le] at hQ_sin
      exact mul_left_cancel₀ hdya_pos.ne' (by linarith)
    have hcos_one : Real.cos (π / 2 - θ (t_a + T) - 2 * π) = 1 := by
      rw [Real.cos_sub_two_pi, Real.cos_pi_div_two_sub, hsin_end]
    rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])] at hcos_one
    linarith
  have hω_ang_c : Continuous ω_ang :=
    (continuous_const.add hh_err_c).congr fun t ↦ (hω_ang_eq t).symm
  have hint_ftc : ∫ t in t_a..(t_a + T), ω_ang t = θ (t_a + T) - θ t_a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hθ_d t)
      (hω_ang_c.intervalIntegrable t_a (t_a + T))
  have hint_split : ∫ t in t_a..(t_a + T), ω_ang t =
      -ω * T + ∫ t in t_a..(t_a + T), h_err t := by
    rw [intervalIntegral.integral_congr fun t _ ↦ hω_ang_eq t,
      intervalIntegral.integral_add intervalIntegrable_const
        (hh_err_c.intervalIntegrable t_a (t_a + T)),
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    ring
  refine ⟨t_a, t_b, htab_lt, hT_eq_2τ, hh_err_c, hPQ_pos, hy_Ioo_pos, hh_err_bd, ?_⟩
  rw [hta_θ, hθ_end] at hint_ftc; linarith

end SabatiniPolarOrbit

/-! ### 3. Sabatini's Isochronicity Criterion and Minimal Period Formula -/

section SabatiniMain

/-- **Uniqueness of the isochronous minimal period**: if `f, g : ℝ → ℝ` are real-analytic at `0`
with `g` odd near `0`, `f 0 = 0`, `g 0 = 0`, and `0 < deriv g 0`, then any uniform minimal period
`T > 0` witnessing `ODE.IsIsochronousCenter f g` equals `2 * Real.pi / Real.sqrt (deriv g 0)`. -/
theorem isIsochronousCenter_period_eq {f g : ℝ → ℝ} {T : ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hg_odd : ∀ᶠ y in 𝓝 0, g (-y) = -g y) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hg'0 : 0 < deriv g 0) (hT_pos : 0 < T)
    (hT : ∀ ε > 0, ∃ δ > 0, ∀ y₀ v₀ : ℝ, (y₀, v₀) ≠ (0, 0) → ‖(y₀, v₀)‖ < δ →
      ∃ y : ℝ → ℝ, IsLienardSol f g y ∧ y 0 = y₀ ∧ deriv y 0 = v₀ ∧
        Function.Periodic y T ∧ (∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic y T') ∧
        ∀ t, ‖(y t, deriv y t)‖ < ε) :
    T = 2 * Real.pi / Real.sqrt (deriv g 0) := by
  have hc_iso : IsIsochronousCenter f g := isIsochronousCenter_iff.mpr ⟨T, hT_pos, hT⟩
  have hf_odd : ∀ᶠ y in 𝓝 0, f (-y) = -f y :=
    (isPhaseCenter_iff_eventually_odd_of_analytic hf hg hg_odd hf0 hg0 hg'0).mp hc_iso.isPhaseCenter
  obtain ⟨r₀, M_σ, Lf, Kg, hr₀_pos, _, hM_σ_nn, hr₀_sq_bd, hLf, hKg, hψ_c, hσ_c, hbox⟩ :=
    exists_sabatini_box hf hg hf_odd hg_odd hf0 hg0 hg'0 zero_lt_one
  let ω := √(deriv g 0); have hω_pos : 0 < ω := Real.sqrt_pos.mpr hg'0
  suffices hmul : ω * T = 2 * π by exact eq_div_of_mul_eq hω_pos.ne' (by linarith)
  by_contra hne
  have hdiff_pos : 0 < |ω * T - 2 * π| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let C := T * ((M_σ + 1) / ω); have hC_pos : 0 < C := by positivity
  let ε := min r₀ √(|ω * T - 2 * π| / (2 * C))
  have hε_pos : 0 < ε := lt_min hr₀_pos (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨δ, hδ_pos, horb⟩ := hT ε hε_pos; have hv₀_pos : 0 < δ / 2 := half_pos hδ_pos
  obtain ⟨y, hsol, hy0, hdy0, hper, hmin, hbnd⟩ := horb 0 (δ / 2) (by simp [hv₀_pos.ne']) <| by
    rw [Prod.norm_def, norm_zero, Real.norm_of_nonneg hv₀_pos.le, max_eq_right hv₀_pos.le]
    exact half_lt_self hδ_pos
  have hy_ε : ∀ t, |y t| < ε := fun t ↦ (le_max_left |y t| |deriv y t|).trans_lt (hbnd t)
  have hdy_ε : ∀ t, |deriv y t| < ε := fun t ↦ (le_max_right |y t| |deriv y t|).trans_lt (hbnd t)
  have hy_bnd : ∀ t, y t ∈ Icc (-r₀) r₀ ∧ |deriv y t| ≤ ε := fun t ↦
    ⟨abs_le.mp ((hy_ε t).le.trans (min_le_left _ _)), (hdy_ε t).le⟩
  obtain ⟨t_a, _, _, _, _, _, _, hh_bd, hint_eq⟩ := sabatini_periodic_orbit_integral hf hg
    hf_odd hg_odd hf0 hg0 hg'0 hr₀_pos hM_σ_nn hε_pos.le hr₀_sq_bd hLf hKg hψ_c hσ_c hbox hsol
    (by rw [hy0, hdy0]; simp [hv₀_pos.ne']) hT_pos hper hmin hy_bnd
  let h_err : ℝ → ℝ := fun t ↦ ω * (y t) ^ 4 * sabatiniSigma f g (y t) /
    ((ω * y t) ^ 2 + (deriv y t + sabatiniA f (y t)) ^ 2)
  change ∀ t, |h_err t| ≤ (M_σ / ω) * (y t) ^ 2 at hh_bd
  change ω * T - 2 * π = ∫ t in t_a..(t_a + T), h_err t at hint_eq
  have h_pt_bd : ∀ t, |h_err t| ≤ ((M_σ + 1) / ω) * ε ^ 2 := fun t ↦ by
    have hyt_sq : (y t) ^ 2 ≤ ε ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hy_ε t).le 2
    calc |h_err t| ≤ (M_σ / ω) * (y t) ^ 2 := hh_bd t
      _ ≤ ((M_σ + 1) / ω) * (y t) ^ 2 := by gcongr; linarith
      _ ≤ ((M_σ + 1) / ω) * ε ^ 2 := mul_le_mul_of_nonneg_left hyt_sq (by positivity)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (f := h_err)
    (a := t_a) (b := t_a + T) (C := ((M_σ + 1) / ω) * ε ^ 2)
    fun t _ ↦ by simpa [Real.norm_eq_abs] using h_pt_bd t
  rw [Real.norm_eq_abs, ← hint_eq, add_sub_cancel_left, abs_of_pos hT_pos] at hint_le
  have hε_sq : ε ^ 2 ≤ |ω * T - 2 * π| / (2 * C) :=
    (pow_le_pow_left₀ hε_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
  have hC_lt : ((M_σ + 1) / ω) * ε ^ 2 * T ≤ |ω * T - 2 * π| / 2 := calc
    ((M_σ + 1) / ω) * ε ^ 2 * T = C * ε ^ 2 := by dsimp only [C]; ring
    _ ≤ C * (|ω * T - 2 * π| / (2 * C)) := mul_le_mul_of_nonneg_left hε_sq hC_pos.le
    _ = |ω * T - 2 * π| / 2 := by field_simp [hC_pos.ne']
  linarith

private lemma isIsochronousCenter_of_odd_and_sabatiniTau_eq_zero {f g : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hg_odd : ∀ᶠ y in 𝓝 0, g (-y) = -g y)
    (hf_odd : ∀ᶠ y in 𝓝 0, f (-y) = -f y) (hτ : ∀ᶠ y in 𝓝 0, sabatiniTau f g y = 0)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hg'0 : 0 < deriv g 0) : IsIsochronousCenter f g := by
  obtain ⟨_, _, hσ_an, _, hjet_all, _⟩ := sabatini_jet_properties hf hg hf_odd hg_odd hf0 hg0
  have hσ_ev0 : ∀ᶠ y in 𝓝 (0 : ℝ), sabatiniSigma f g y = 0 := by
    rcases hσ_an.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exact h0
    · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
        (hτ.and (eventually_nhdsWithin_iff.mp hne))
      have hr2_pos : 0 < r / 2 := half_pos hr
      obtain ⟨hτ_r2, hσ_ne⟩ := hball (r / 2) (by
        rw [mem_ball_zero_iff, Real.norm_of_nonneg hr2_pos.le]; exact half_lt_self hr)
      rw [(hjet_all (r / 2)).2.2] at hτ_r2
      exact False.elim (hσ_ne hr2_pos.ne'
        (mul_left_cancel₀ (pow_ne_zero 6 hr2_pos.ne') (hτ_r2.trans (mul_zero _).symm)))
  obtain ⟨r_τ, hr_τ, hball_σ⟩ := Metric.eventually_nhds_iff_ball.1 hσ_ev0
  obtain ⟨r₀, M_σ, Lf, Kg, hr₀_pos, hr₀_le, hM_σ_nn, hr₀_sq_bd, hLf, hKg, hψ_c, hσ_c, hbox⟩ :=
    exists_sabatini_box hf hg hf_odd hg_odd hf0 hg0 hg'0 (half_pos hr_τ)
  have hσ_zero_Icc : ∀ x ∈ Icc (-r₀) r₀, sabatiniSigma f g x = 0 := fun x hx ↦ hball_σ x <| by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    have hle := hr₀_le.trans (half_lt_self hr_τ).le
    exact ⟨by linarith [hx.1, hr_τ], by linarith [hx.2, hr_τ]⟩
  have hc_phase : IsPhaseCenter f g :=
    (isPhaseCenter_iff_eventually_odd_of_analytic hf hg hg_odd hf0 hg0 hg'0).mpr hf_odd
  let ω := √(deriv g 0); have hω_pos : 0 < ω := Real.sqrt_pos.mpr hg'0; let T_iso := 2 * π / ω
  refine isIsochronousCenter_iff.mpr ⟨T_iso, div_pos Real.two_pi_pos hω_pos, fun ε hε ↦ ?_⟩
  let ε' := min ε r₀; have hε'_pos : 0 < ε' := lt_min hε hr₀_pos
  obtain ⟨δ, hδ_pos, horb⟩ := isPhaseCenter_iff.mp hc_phase ε' hε'_pos
  refine ⟨δ, hδ_pos, fun y₀ v₀ hne hnorm ↦ ?_⟩
  obtain ⟨y, T_orb, hT_orb_pos, hsol, hy0, hdy0, hper, hmin, hbnd⟩ := horb y₀ v₀ hne hnorm
  have hy_bnd : ∀ t, y t ∈ Icc (-r₀) r₀ ∧ |deriv y t| ≤ ε' := fun t ↦
    ⟨abs_le.mp (((le_max_left |y t| |deriv y t|).trans_lt (hbnd t)).le.trans (min_le_right _ _)),
     ((le_max_right |y t| |deriv y t|).trans_lt (hbnd t)).le⟩
  obtain ⟨t_a, _, _, _, _, _, _, _, hint_eq⟩ := sabatini_periodic_orbit_integral hf hg
    hf_odd hg_odd hf0 hg0 hg'0 hr₀_pos hM_σ_nn hε'_pos.le hr₀_sq_bd hLf hKg hψ_c hσ_c hbox
    hsol (by rwa [hy0, hdy0]) hT_orb_pos hper hmin hy_bnd
  let h_err : ℝ → ℝ := fun t ↦ ω * (y t) ^ 4 * sabatiniSigma f g (y t) /
    ((ω * y t) ^ 2 + (deriv y t + sabatiniA f (y t)) ^ 2)
  change ω * T_orb - 2 * π = ∫ t in t_a..(t_a + T_orb), h_err t at hint_eq
  have h0 : ∀ t, h_err t = 0 := fun t ↦ by
    dsimp only [h_err]; rw [hσ_zero_Icc (y t) (hy_bnd t).1, mul_zero, zero_div]
  simp only [h0, intervalIntegral.integral_zero] at hint_eq
  have hT_eq : T_orb = T_iso := eq_div_of_mul_eq hω_pos.ne' (by linarith)
  rw [hT_eq] at hper hmin
  exact ⟨y, hsol, hy0, hdy0, hper, hmin, fun t ↦ (hbnd t).trans_le (min_le_left _ _)⟩

/-- **Sabatini's (1999) isochronicity criterion**: for real-analytic `f, g : ℝ → ℝ` at `0` with
`g` odd near `0`, `f 0 = 0`, `g 0 = 0`, and `0 < deriv g 0`, the origin `(0, 0)` is an isochronous
center for `y'' + f(y) y' + g(y) = 0` if and only if `f` is odd near `0` and `sabatiniTau f g`
vanishes on a neighborhood of `0`. -/
theorem isIsochronousCenter_iff_odd_and_sabatiniTau_eq_zero {f g : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hg_odd : ∀ᶠ y in 𝓝 0, g (-y) = -g y)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hg'0 : 0 < deriv g 0) :
    IsIsochronousCenter f g ↔
      (∀ᶠ y in 𝓝 0, f (-y) = -f y) ∧ (∀ᶠ y in 𝓝 0, sabatiniTau f g y = 0) := by
  refine ⟨fun hc ↦ ?_, fun ⟨hf_odd, hτ⟩ ↦
    isIsochronousCenter_of_odd_and_sabatiniTau_eq_zero hf hg hg_odd hf_odd hτ hf0 hg0 hg'0⟩
  have hf_odd : ∀ᶠ y in 𝓝 0, f (-y) = -f y :=
    (isPhaseCenter_iff_eventually_odd_of_analytic hf hg hg_odd hf0 hg0 hg'0).mp hc.isPhaseCenter
  refine ⟨hf_odd, ?_⟩; by_contra h_not_tau
  obtain ⟨_, _, hσ_an, _, hjet_all, hjet_ev⟩ := sabatini_jet_properties hf hg hf_odd hg_odd hf0 hg0
  have hσ_nz : ¬ (sabatiniSigma f g =ᶠ[𝓝 0] 0) := fun h0 ↦ h_not_tau <|
    h0.mono fun y hy ↦ by simp only [Pi.zero_apply] at hy; rw [(hjet_all y).2.2, hy, mul_zero]
  obtain ⟨a_s, b_s, h0_ab, hsign_eq⟩ := hσ_an.exists_Ioo_sign_eq
  obtain ⟨r_s, hr_s, hball_s⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.inter_mem
    (Ioo_mem_nhds h0_ab.1 h0_ab.2) (Filter.inter_mem (hjet_ev.mono fun _ h ↦ h.1)
      (eventually_nhdsWithin_iff.mp
        (hσ_an.eventually_eq_zero_or_eventually_ne_zero.resolve_left hσ_nz))))
  obtain ⟨r₀, M_σ, Lf, Kg, hr₀_pos, hr₀_le, hM_σ_nn, hr₀_sq_bd, hLf, hKg, hψ_c, hσ_c, hbox⟩ :=
    exists_sabatini_box hf hg hf_odd hg_odd hf0 hg0 hg'0 (half_pos hr_s)
  obtain ⟨s_sgn, h_sgn_pos⟩ : ∃ s_sgn : ℝ,
      ∀ x ∈ Icc (-r₀) r₀, x ≠ 0 → 0 < s_sgn * sabatiniSigma f g x := by
    have hr₀_half : r₀ / 2 ∈ ball (0 : ℝ) r_s := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hr₀_pos).le]
      exact (half_lt_self hr₀_pos).trans_le (hr₀_le.trans (half_lt_self hr_s).le)
    have hpos_sign : ∀ x ∈ Icc (-r₀) r₀, 0 < x →
        SignType.sign (sabatiniSigma f g x) = SignType.sign (sabatiniSigma f g (r₀ / 2)) :=
      fun x hx hx_pos ↦ hsign_eq x (hball_s x (by
        rw [mem_ball_zero_iff, Real.norm_of_nonneg hx_pos.le]
        exact hx.2.trans_lt (hr₀_le.trans_lt (half_lt_self hr_s)))).1 (r₀ / 2)
        (hball_s _ hr₀_half).1
        (by rw [sub_zero, sub_zero, sign_pos hx_pos, sign_pos (half_pos hr₀_pos)])
    have hall_sign : ∀ x ∈ Icc (-r₀) r₀, x ≠ 0 →
        SignType.sign (sabatiniSigma f g x) = SignType.sign (sabatiniSigma f g (r₀ / 2)) :=
      fun x hx hx_ne ↦ by
        rcases hx_ne.lt_or_gt with hx_neg | hx_pos
        · rw [← (hbox x hx).2.2.1]
          exact hpos_sign (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_pos.mpr hx_neg)
        · exact hpos_sign x hx hx_pos
    rcases ((hball_s (r₀ / 2) hr₀_half).2.2 (half_pos hr₀_pos).ne').lt_or_gt with hlt | hgt
    · exact ⟨-1, fun x hx hx_ne ↦ by
        linarith [sign_eq_neg_one_iff.mp ((hall_sign x hx hx_ne).trans (sign_neg hlt))]⟩
    · exact ⟨1, fun x hx hx_ne ↦ by
        linarith [sign_eq_one_iff.mp ((hall_sign x hx hx_ne).trans (sign_pos hgt))]⟩
  obtain ⟨T, hT_pos, hT_iso⟩ := isIsochronousCenter_iff.mp hc
  let ω := √(deriv g 0); have hω_pos : 0 < ω := Real.sqrt_pos.mpr hg'0
  have hT_val := isIsochronousCenter_period_eq hf hg hg_odd hf0 hg0 hg'0 hT_pos hT_iso
  have hωT_sub : ω * T - 2 * π = 0 := by rw [hT_val, mul_div_cancel₀ _ hω_pos.ne', sub_self]
  obtain ⟨δ, hδ_pos, horb⟩ := hT_iso r₀ hr₀_pos; have hv₀_pos : 0 < δ / 2 := half_pos hδ_pos
  obtain ⟨y, hsol, hy0, hdy0, hper, hmin, hbnd⟩ := horb 0 (δ / 2) (by simp [hv₀_pos.ne']) <| by
    rw [Prod.norm_def, norm_zero, Real.norm_of_nonneg hv₀_pos.le, max_eq_right hv₀_pos.le]
    exact half_lt_self hδ_pos
  have hy_bnd : ∀ t, y t ∈ Icc (-r₀) r₀ ∧ |deriv y t| ≤ r₀ := fun t ↦
    ⟨abs_le.mp ((le_max_left |y t| |deriv y t|).trans_lt (hbnd t)).le,
     ((le_max_right |y t| |deriv y t|).trans_lt (hbnd t)).le⟩
  obtain ⟨t_a, t_b, htab_lt, hT_2τ, hh_c, hPQ_pos, hy_Ioo_pos, _, hint_eq⟩ :=
    sabatini_periodic_orbit_integral hf hg hf_odd hg_odd hf0 hg0 hg'0 hr₀_pos hM_σ_nn hr₀_pos.le
      hr₀_sq_bd hLf hKg hψ_c hσ_c hbox hsol (by rw [hy0, hdy0]; simp [hv₀_pos.ne'])
      hT_pos hper hmin hy_bnd
  let h_err : ℝ → ℝ := fun t ↦ ω * (y t) ^ 4 * sabatiniSigma f g (y t) /
    ((ω * y t) ^ 2 + (deriv y t + sabatiniA f (y t)) ^ 2)
  change Continuous h_err at hh_c
  change ∀ t, 0 < (ω * y t) ^ 2 + (deriv y t + sabatiniA f (y t)) ^ 2 at hPQ_pos
  change ω * T - 2 * π = ∫ t in t_a..(t_a + T), h_err t at hint_eq
  rw [hωT_sub] at hint_eq; let hs : ℝ → ℝ := fun t ↦ s_sgn * h_err t
  have hhs_c : Continuous hs := continuous_const.mul hh_c
  have hint_hs : ∫ t in t_a..(t_a + T), hs t = 0 := by
    dsimp only [hs]; rw [intervalIntegral.integral_const_mul, ← hint_eq, mul_zero]
  have htb_le_end : t_b ≤ t_a + T := by rw [hT_2τ]; linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hhs_c.intervalIntegrable t_a t_b) (hhs_c.intervalIntegrable t_b (t_a + T))
  have hs_eq : ∀ t, hs t = ω * (y t) ^ 4 * (s_sgn * sabatiniSigma f g (y t)) /
      ((ω * y t) ^ 2 + (deriv y t + sabatiniA f (y t)) ^ 2) :=
    fun t ↦ by dsimp only [hs, h_err]; ring
  have h_nn : ∀ t, 0 ≤ hs t := fun t ↦ by
    rw [hs_eq t]; rcases eq_or_ne (y t) 0 with h0 | hne
    · rw [h0, zero_pow (by positivity), mul_zero, zero_mul, zero_div]
    · exact div_nonneg (mul_nonneg (mul_nonneg hω_pos.le (by positivity))
        (h_sgn_pos (y t) (hy_bnd t).1 hne).le) (hPQ_pos t).le
  have h_pos_ab : 0 < ∫ t in t_a..t_b, hs t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hhs_c.intervalIntegrable t_a t_b)
      (fun t ht ↦ by
        have hyp := hy_Ioo_pos t ht; rw [hs_eq t]
        exact div_pos (mul_pos (mul_pos hω_pos (pow_pos hyp 4))
          (h_sgn_pos (y t) (hy_bnd t).1 hyp.ne')) (hPQ_pos t)) htab_lt
  have h_nn_bc : 0 ≤ ∫ t in t_b..(t_a + T), hs t :=
    intervalIntegral.integral_nonneg htb_le_end fun t _ ↦ h_nn t
  linarith

/-- When `(0, 0)` is an analytic isochronous Liénard center with odd restoring force, every small
nontrivial initial state `(y₀, v₀) ≠ (0, 0)` spawns a global periodic Liénard solution whose strict
minimal period is explicitly `2 * Real.pi / Real.sqrt (deriv g 0)`. -/
theorem exists_orbit_two_pi_div_sqrt_of_isIsochronousCenter {f g : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hg_odd : ∀ᶠ y in 𝓝 0, g (-y) = -g y)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hg'0 : 0 < deriv g 0) (hc : IsIsochronousCenter f g)
    {ε : ℝ} (hε : 0 < ε) :
    let T := 2 * Real.pi / Real.sqrt (deriv g 0)
    ∃ δ > 0, ∀ y₀ v₀ : ℝ, (y₀, v₀) ≠ (0, 0) → ‖(y₀, v₀)‖ < δ →
      ∃ y : ℝ → ℝ, IsLienardSol f g y ∧ y 0 = y₀ ∧ deriv y 0 = v₀ ∧
        Function.Periodic y T ∧ (∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic y T') ∧
        ∀ t, ‖(y t, deriv y t)‖ < ε := by
  intro T; obtain ⟨T₀, hT₀_pos, hT₀⟩ := isIsochronousCenter_iff.mp hc
  rw [isIsochronousCenter_period_eq hf hg hg_odd hf0 hg0 hg'0 hT₀_pos hT₀] at hT₀; exact hT₀ ε hε

end SabatiniMain

/-! ### 4. Cubic Liénard, Radial Euler–Poisson Specializations, and Sharpness Witnesses -/

section CubicAndEulerPoisson

private lemma deriv_linear_cubic_zero (ω₀ β : ℝ) :
    deriv (fun x : ℝ ↦ ω₀ * x + β * x ^ 3) 0 = ω₀ := by
  have hd : HasDerivAt (fun x : ℝ ↦ ω₀ * x + β * x ^ 3) (ω₀ * 1 + β * (3 * (0 : ℝ) ^ 2)) 0 :=
    ((hasDerivAt_id' 0).const_mul ω₀).add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul β)
  rw [hd.deriv]; ring

/-- Explicit evaluation of Sabatini's functional for linear damping `f(y) = α * y` and cubic
restoring force `g(y) = ω₀ * y + β * y ^ 3`. -/
theorem sabatiniTau_linear_cubic (α ω₀ β y : ℝ) :
    sabatiniTau (fun x ↦ α * x) (fun x ↦ ω₀ * x + β * x ^ 3) y = ((α / 3) ^ 2 - β) * y ^ 6 := by
  rw [sabatiniTau_apply, deriv_linear_cubic_zero]
  have hint : (∫ s in (0 : ℝ)..y, s * (α * s)) = (α / 3) * y ^ 3 := by
    rw [intervalIntegral.integral_congr (fun s _ ↦ show s * (α * s) = α * s ^ 2 by ring),
      intervalIntegral.integral_const_mul, integral_pow 2]
    norm_num; ring
  rw [hint]; ring

/-- **Isochronicity criterion for linear-damping cubic-restoring Liénard oscillators**:
for `0 < ω₀`, the equation `y'' + α y y' + ω₀ y + β y³ = 0` has an isochronous center at `(0, 0)`
if and only if `α ^ 2 = 9 * β`. -/
theorem isIsochronousCenter_linear_cubic_iff {ω₀ : ℝ} (hω₀ : 0 < ω₀) (α β : ℝ) :
    IsIsochronousCenter (fun y ↦ α * y) (fun y ↦ ω₀ * y + β * y ^ 3) ↔ α ^ 2 = 9 * β := by
  have hf_an : AnalyticAt ℝ (fun y : ℝ ↦ α * y) 0 := analyticAt_const.mul analyticAt_id
  have hg_an : AnalyticAt ℝ (fun y : ℝ ↦ ω₀ * y + β * y ^ 3) 0 :=
    (analyticAt_const.mul analyticAt_id).add (analyticAt_const.mul (analyticAt_id.pow 3))
  rw [isIsochronousCenter_iff_odd_and_sabatiniTau_eq_zero hf_an hg_an
    (.of_forall fun y ↦ by ring) (by ring) (by ring) (by rw [deriv_linear_cubic_zero]; exact hω₀)]
  refine ⟨fun ⟨_, hτ⟩ ↦ ?_, fun hrel ↦ ⟨.of_forall fun y ↦ by ring, .of_forall fun y ↦ ?_⟩⟩
  · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hτ
    have hr2_pos : 0 < r / 2 := half_pos hr
    have hval := hball (r / 2) (by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hr2_pos.le]; exact half_lt_self hr)
    rw [sabatiniTau_linear_cubic] at hval
    linarith [mul_right_cancel₀ (pow_ne_zero 6 hr2_pos.ne') (hval.trans (zero_mul _).symm)]
  · rw [sabatiniTau_linear_cubic, show (α / 3) ^ 2 - β = 0 by linarith, zero_mul]

/-- **Real-parameter critical-dimension classification** for the cubic Liénard family
`y'' + (2 + d) y y' + ω₀ y + d y³ = 0` (`ω₀ > 0`): the origin is an isochronous center if and only
if `d = 1` or `d = 4`. -/
theorem isIsochronousCenter_cubicLienard_real_iff {ω₀ : ℝ} (hω₀ : 0 < ω₀) (d : ℝ) :
    IsIsochronousCenter (fun y ↦ (2 + d) * y) (fun y ↦ ω₀ * y + d * y ^ 3) ↔ d = 1 ∨ d = 4 := by
  rw [isIsochronousCenter_linear_cubic_iff hω₀]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> norm_num⟩
  have hfac : (d - 1) * (d - 4) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h4
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- **Natural-dimension critical-dimension classification** for the cubic Liénard family
`y'' + (2 + d) y y' + ω₀ y + d y³ = 0` (`ω₀ > 0`, `d : ℕ`), unifying the repulsive radial
Euler–Poisson characteristic ODE (`ω₀ = 1`) and quadratic-confinement variants
(`ω₀ = n₀ - k d > 0`): the origin is an isochronous center if and only if `d = 1` or `d = 4`. -/
theorem isIsochronousCenter_cubicLienard_iff {ω₀ : ℝ} (hω₀ : 0 < ω₀) (d : ℕ) :
    IsIsochronousCenter (fun y ↦ (2 + (d : ℝ)) * y) (fun y ↦ ω₀ * y + (d : ℝ) * y ^ 3) ↔
      d = 1 ∨ d = 4 := by rw [isIsochronousCenter_cubicLienard_real_iff hω₀]; norm_cast

/-- **Radial Euler–Poisson Liénard classification (`d : ℝ`)**: `y'' + (2 + d) y y' + y + d y³ = 0`
has an isochronous center at `(0, 0)` if and only if `d = 1` or `d = 4`. -/
theorem isIsochronousCenter_eulerPoissonLienard_real_iff (d : ℝ) :
    IsIsochronousCenter (fun y ↦ (2 + d) * y) (fun y ↦ y + d * y ^ 3) ↔ d = 1 ∨ d = 4 := by
  rw [show (fun y : ℝ ↦ y + d * y ^ 3) = fun y ↦ 1 * y + d * y ^ 3 from funext fun y ↦ by ring]
  exact isIsochronousCenter_cubicLienard_real_iff zero_lt_one d

/-- **Radial Euler–Poisson Liénard classification (`d : ℕ`)**: `y'' + (2 + d) y y' + y + d y³ = 0`
has an isochronous center at `(0, 0)` if and only if `d = 1` or `d = 4`. -/
theorem isIsochronousCenter_eulerPoissonLienard_iff (d : ℕ) :
    IsIsochronousCenter (fun y ↦ (2 + (d : ℝ)) * y) (fun y ↦ y + (d : ℝ) * y ^ 3) ↔
      d = 1 ∨ d = 4 := by rw [isIsochronousCenter_eulerPoissonLienard_real_iff]; norm_cast

/-- **Confinement Euler–Poisson Liénard classification** (`y'' + (2 + d) y y' + d y + d y³ = 0`
for `1 ≤ d`): the origin is an isochronous center if and only if `d = 1` or `d = 4`. -/
theorem isIsochronousCenter_confinementLienard_iff {d : ℕ} (hd : 1 ≤ d) :
    IsIsochronousCenter (fun y ↦ (2 + (d : ℝ)) * y) (fun y ↦ (d : ℝ) * y + (d : ℝ) * y ^ 3) ↔
      d = 1 ∨ d = 4 :=
  isIsochronousCenter_cubicLienard_iff (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) d

/-- **Positive isochronous witness (`d = 1`)**: the 1D Euler–Poisson Liénard equation
`y'' + 3 y y' + y + y³ = 0` has an isochronous center at `(0, 0)`. -/
theorem isIsochronousCenter_eulerPoissonLienard_one :
    IsIsochronousCenter (fun y : ℝ ↦ 3 * y) (fun y : ℝ ↦ y + y ^ 3) := by
  have h := (isIsochronousCenter_eulerPoissonLienard_iff 1).mpr (Or.inl rfl)
  rwa [show (fun y : ℝ ↦ (2 + ((1 : ℕ) : ℝ)) * y) = fun y ↦ 3 * y from funext fun y ↦ by norm_num,
    show (fun y : ℝ ↦ y + ((1 : ℕ) : ℝ) * y ^ 3) = fun y ↦ y + y ^ 3 from
      funext fun y ↦ by norm_num] at h

/-- **Positive isochronous witness (`d = 4`)**: the exceptional 4D Euler–Poisson Liénard equation
`y'' + 6 y y' + y + 4 y³ = 0` has an isochronous center at `(0, 0)`. -/
theorem isIsochronousCenter_eulerPoissonLienard_four :
    IsIsochronousCenter (fun y : ℝ ↦ 6 * y) (fun y : ℝ ↦ y + 4 * y ^ 3) := by
  have h := (isIsochronousCenter_eulerPoissonLienard_iff 4).mpr (Or.inr rfl)
  rwa [show (fun y : ℝ ↦ (2 + ((4 : ℕ) : ℝ)) * y) = fun y ↦ 6 * y from funext fun y ↦ by norm_num,
    show (fun y : ℝ ↦ y + ((4 : ℕ) : ℝ) * y ^ 3) = fun y ↦ y + 4 * y ^ 3 from
      funext fun y ↦ by norm_num] at h

/-- For every dimension `d : ℕ`, the radial Euler–Poisson Liénard equation
`y'' + (2 + d) y y' + y + d y³ = 0` has a local phase center at `(0, 0)`. -/
theorem isPhaseCenter_eulerPoissonLienard (d : ℕ) :
    IsPhaseCenter (fun y ↦ (2 + (d : ℝ)) * y) (fun y ↦ y + (d : ℝ) * y ^ 3) := by
  have hf_an : AnalyticAt ℝ (fun y : ℝ ↦ (2 + (d : ℝ)) * y) 0 := analyticAt_const.mul analyticAt_id
  have hg_an : AnalyticAt ℝ (fun y : ℝ ↦ 1 * y + (d : ℝ) * y ^ 3) 0 :=
    (analyticAt_const.mul analyticAt_id).add (analyticAt_const.mul (analyticAt_id.pow 3))
  rw [show (fun y : ℝ ↦ y + (d : ℝ) * y ^ 3) = fun y ↦ 1 * y + (d : ℝ) * y ^ 3 from
    funext fun y ↦ by ring]
  exact (isPhaseCenter_iff_eventually_odd_of_analytic hf_an hg_an
    (.of_forall fun y ↦ by ring) (by ring) (by ring)
    (by rw [deriv_linear_cubic_zero]; exact zero_lt_one)).mpr (.of_forall fun y ↦ by ring)

/-- **Sharpness witness (`d = 2`)**: `y'' + 4 y y' + y + 2 y³ = 0` has a local phase center at
`(0, 0)` (every small orbit is periodic), yet is NOT an isochronous center. -/
theorem isPhaseCenter_and_not_isIsochronousCenter_dim_two :
    IsPhaseCenter (fun y : ℝ ↦ 4 * y) (fun y : ℝ ↦ y + 2 * y ^ 3) ∧
      ¬ IsIsochronousCenter (fun y : ℝ ↦ 4 * y) (fun y : ℝ ↦ y + 2 * y ^ 3) := by
  have hp := isPhaseCenter_eulerPoissonLienard 2
  have hni : ¬ IsIsochronousCenter (fun y ↦ (2 + ((2 : ℕ) : ℝ)) * y)
      (fun y ↦ y + ((2 : ℕ) : ℝ) * y ^ 3) := by
    rw [isIsochronousCenter_eulerPoissonLienard_iff]; omega
  rw [show (fun y : ℝ ↦ (2 + ((2 : ℕ) : ℝ)) * y) = fun y ↦ 4 * y from funext fun y ↦ by norm_num,
    show (fun y : ℝ ↦ y + ((2 : ℕ) : ℝ) * y ^ 3) = fun y ↦ y + 2 * y ^ 3 from
      funext fun y ↦ by norm_num] at hp hni
  exact ⟨hp, hni⟩

/-- **Sharpness witness (`d = 3`)**: `y'' + 5 y y' + y + 3 y³ = 0` has a local phase center at
`(0, 0)` (every small orbit is periodic), yet is NOT an isochronous center. -/
theorem isPhaseCenter_and_not_isIsochronousCenter_dim_three :
    IsPhaseCenter (fun y : ℝ ↦ 5 * y) (fun y : ℝ ↦ y + 3 * y ^ 3) ∧
      ¬ IsIsochronousCenter (fun y : ℝ ↦ 5 * y) (fun y : ℝ ↦ y + 3 * y ^ 3) := by
  have hp := isPhaseCenter_eulerPoissonLienard 3
  have hni : ¬ IsIsochronousCenter (fun y ↦ (2 + ((3 : ℕ) : ℝ)) * y)
      (fun y ↦ y + ((3 : ℕ) : ℝ) * y ^ 3) := by
    rw [isIsochronousCenter_eulerPoissonLienard_iff]; omega
  rw [show (fun y : ℝ ↦ (2 + ((3 : ℕ) : ℝ)) * y) = fun y ↦ 5 * y from funext fun y ↦ by norm_num,
    show (fun y : ℝ ↦ y + ((3 : ℕ) : ℝ) * y ^ 3) = fun y ↦ y + 3 * y ^ 3 from
      funext fun y ↦ by norm_num] at hp hni
  exact ⟨hp, hni⟩

end CubicAndEulerPoisson

end ODE
