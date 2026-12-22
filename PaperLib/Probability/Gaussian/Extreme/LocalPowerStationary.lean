module

public import PaperLib.Probability.ExtremeValue.StationaryGaussian
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Local Power-Law Stationary Gaussian Processes, Gamma-Laplace Integrals, and Gaussian Tail Ratios

This module provides three analytic and probabilistic ingredients for extreme-value theory of
locally stationary and non-stationary Gaussian processes under standard Lean axioms:

1. **Existence of centered stationary Gaussian processes with local power-law correlation
   (`PaperLib.ProbabilityTheory.exists_localPowerStationaryGaussian`)**: for every index
   $0 < \alpha \le 2$ and scale $c > 0$, there exist a probability space $(\Omega, \mathcal{F},
   \mathbb{P})$, an everywhere-continuous centered stationary Gaussian process
   $Z = (Z_t)_{t \in \mathbb{R}}$, and its covariance function $\rho$ satisfying $\rho(0) = 1$ and
   $\rho(t) = 1 - c |t|^\alpha + o(|t|^\alpha)$ as $t \to 0$.
2. **Stretched-exponential Gamma-Laplace integrals and monotone Riemann sum bounds**:
   integrability (`PaperLib.ProbabilityTheory.integrableOn_exp_neg_mul_rpow_Ioi_of_pos`),
   closed-form evaluation $\int_0^\infty e^{-B x^\beta}\,\mathrm{d}x = \Gamma(1/\beta + 1) /
   B^{1/\beta}$ (`PaperLib.ProbabilityTheory.integral_Ioi_exp_neg_mul_rpow`), tail vanishing and
   compact convergence (`PaperLib.ProbabilityTheory.tendsto_integral_Ioi_exp_neg_mul_rpow_atTop`,
   `PaperLib.ProbabilityTheory.tendsto_integral_Icc_exp_neg_mul_rpow_atTop`), and quantitative
   Riemann sum error bounds for nonnegative antitone functions
   (`PaperLib.ProbabilityTheory.antitone_riemann_sum_sub_integral_le`,
   `PaperLib.ProbabilityTheory.antitone_riemann_sum_Ioi_le`).
3. **Uniform Gaussian upper-tail comparison bounds**: local asymptotic stability
   $Q(u + u^{-2}) / Q(u) \to 1$
   (`PaperLib.ProbabilityTheory.gaussianQ_add_inv_sq_ratio_tendsto_one`),
   two-sided uniform Mills' ratio comparisons for $1 \le u \le v$
   (`PaperLib.ProbabilityTheory.gaussianQ_div_gaussianQ_le_of_le`,
   `PaperLib.ProbabilityTheory.gaussianQ_div_gaussianQ_ge_of_le`), and outer-region
   exponential-Gaussian domination $Q(u / \sigma) \le 2 e^{-u^2(1 - \sigma)} Q(u)$ for $u \ge 1$
   and $\sigma \in (0, 1]$ (`PaperLib.ProbabilityTheory.gaussianQ_div_sigma_outer_le`).

## Main results

* `PaperLib.ProbabilityTheory.exists_localPowerStationaryGaussian`
* `PaperLib.ProbabilityTheory.integrableOn_exp_neg_mul_rpow_Ioi_of_pos`,
  `PaperLib.ProbabilityTheory.integral_Ioi_exp_neg_mul_rpow`,
  `PaperLib.ProbabilityTheory.tendsto_integral_Ioi_exp_neg_mul_rpow_atTop`,
  `PaperLib.ProbabilityTheory.tendsto_integral_Icc_exp_neg_mul_rpow_atTop`
* `PaperLib.ProbabilityTheory.antitone_riemann_sum_sub_integral_le`,
  `PaperLib.ProbabilityTheory.antitone_riemann_sum_Ioi_le`
* `PaperLib.ProbabilityTheory.gaussianQ_add_inv_sq_ratio_tendsto_one`,
  `PaperLib.ProbabilityTheory.gaussianQ_div_gaussianQ_le_of_le`,
  `PaperLib.ProbabilityTheory.gaussianQ_div_gaussianQ_ge_of_le`,
  `PaperLib.ProbabilityTheory.gaussianQ_div_sigma_outer_le`

## References

* J. Pickands III, *Upcrossing probabilities for stationary Gaussian processes*, Trans. Amer.
  Math. Soc. **145** (1969), 51–73, doi:10.1090/S0002-9947-1969-0250367-X.
* V. I. Piterbarg, *Asymptotic Methods in the Theory of Gaussian Processes and Fields*,
  Translations of Mathematical Monographs, Vol. 148, Amer. Math. Soc., 1996, ISBN 0-8218-0423-5.
* Krzysztof Bisewski, Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*,
  arXiv:2209.13972 (2022) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Real Topology

namespace PaperLib.ProbabilityTheory

/-! ### Existence of local power-law stationary Gaussian processes -/

section LocalPowerStationary

private lemma isGaussianProcess_trig_prod :
    IsGaussianProcess
      (fun (t : ℝ) (ω : ℝ × ℝ) ↦ Real.cos (√2 * t) * ω.1 + Real.sin (√2 * t) * ω.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have h1 : HasGaussianLaw (Prod.fst : ℝ × ℝ → ℝ) P := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    rw [(measurePreserving_fst : MeasurePreserving Prod.fst P (gaussianReal 0 1)).map_eq]
    infer_instance
  have h2 : HasGaussianLaw (Prod.snd : ℝ × ℝ → ℝ) P := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    rw [(measurePreserving_snd : MeasurePreserving Prod.snd P (gaussianReal 0 1)).map_eq]
    infer_instance
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P :=
    indepFun_prod₀ aemeasurable_id aemeasurable_id
  refine ⟨fun I ↦ ?_⟩
  let T : ℝ × ℝ →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun t : I ↦
      Real.cos (√2 * (t : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.sin (√2 * (t : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hres := (hindep.hasGaussianLaw h1 h2).map_fun T
  have heq : (fun ω : ℝ × ℝ ↦ T (ω.1, ω.2)) =
      fun ω : ℝ × ℝ ↦ I.restrict
        (fun t ↦ Real.cos (√2 * t) * ω.1 + Real.sin (√2 * t) * ω.2) := by
    ext ω t
    simp [T]
  rwa [heq] at hres

private lemma isCenteredStationaryGaussianProcess_trig_prod :
    IsCenteredStationaryGaussianProcess
      (fun (t : ℝ) (ω : ℝ × ℝ) ↦ Real.cos (√2 * t) * ω.1 + Real.sin (√2 * t) * ω.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (fun t : ℝ ↦ Real.cos (√2 * t)) where
  isGaussianProcess := isGaussianProcess_trig_prod
  integral_eval t := by
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    have hint1 : Integrable (Prod.fst : ℝ × ℝ → ℝ) P :=
      (measurePreserving_fst :
        MeasurePreserving Prod.fst P (gaussianReal 0 1)).integrable_comp_of_integrable
        (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))
    have hint2 : Integrable (Prod.snd : ℝ × ℝ → ℝ) P :=
      (measurePreserving_snd :
        MeasurePreserving Prod.snd P (gaussianReal 0 1)).integrable_comp_of_integrable
        (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))
    have hmean1 : ∫ ω : ℝ × ℝ, ω.1 ∂P = 0 := by
      have h := (measurePreserving_fst :
        MeasurePreserving Prod.fst P (gaussianReal 0 1)).hasLaw.integral_eq
      simpa [integral_id_gaussianReal] using h
    have hmean2 : ∫ ω : ℝ × ℝ, ω.2 ∂P = 0 := by
      have h := (measurePreserving_snd :
        MeasurePreserving Prod.snd P (gaussianReal 0 1)).hasLaw.integral_eq
      simpa [integral_id_gaussianReal] using h
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul, hmean1, hmean2, mul_zero, mul_zero, add_zero]
  covariance_eval s t := by
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    have hX1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P :=
      (memLp_id_gaussianReal 2).comp_measurePreserving
        (measurePreserving_fst : MeasurePreserving Prod.fst P (gaussianReal 0 1))
    have hX2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P :=
      (memLp_id_gaussianReal 2).comp_measurePreserving
        (measurePreserving_snd : MeasurePreserving Prod.snd P (gaussianReal 0 1))
    let c₁ := Real.cos (√2 * s)
    let s₁ := Real.sin (√2 * s)
    let c₂ := Real.cos (√2 * t)
    let s₂ := Real.sin (√2 * t)
    have hf1 : (fun ω : ℝ × ℝ ↦ c₁ * ω.1 + s₁ * ω.2) =
        (fun ω : ℝ × ℝ ↦ c₁ * ω.1) + (fun ω : ℝ × ℝ ↦ s₁ * ω.2) := rfl
    have hf2 : (fun ω : ℝ × ℝ ↦ c₂ * ω.1 + s₂ * ω.2) =
        (fun ω : ℝ × ℝ ↦ c₂ * ω.1) + (fun ω : ℝ × ℝ ↦ s₂ * ω.2) := rfl
    change cov[fun ω : ℝ × ℝ ↦ c₁ * ω.1 + s₁ * ω.2,
      fun ω : ℝ × ℝ ↦ c₂ * ω.1 + s₂ * ω.2; P] = Real.cos (√2 * (s - t))
    rw [hf1, hf2,
      covariance_add_left (hX1.const_mul c₁) (hX2.const_mul s₁)
        ((hX1.const_mul c₂).add (hX2.const_mul s₂)),
      covariance_add_right (hX1.const_mul c₁) (hX1.const_mul c₂) (hX2.const_mul s₂),
      covariance_add_right (hX2.const_mul s₁) (hX1.const_mul c₂) (hX2.const_mul s₂),
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right]
    have hlaw1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) P :=
      (measurePreserving_fst : MeasurePreserving Prod.fst P (gaussianReal 0 1)).hasLaw
    have hlaw2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) P :=
      (measurePreserving_snd : MeasurePreserving Prod.snd P (gaussianReal 0 1)).hasLaw
    have h11 : cov[Prod.fst, Prod.fst; P] = 1 := by
      rw [covariance_self measurable_fst.aemeasurable, hlaw1.variance_eq, variance_id_gaussianReal]
      simp
    have h22 : cov[Prod.snd, Prod.snd; P] = 1 := by
      rw [covariance_self measurable_snd.aemeasurable, hlaw2.variance_eq, variance_id_gaussianReal]
      simp
    have h12 : cov[Prod.fst, Prod.snd; P] = 0 :=
      (indepFun_prod₀ aemeasurable_id aemeasurable_id).covariance_eq_zero hX1 hX2
    have h21 : cov[Prod.snd, Prod.fst; P] = 0 := by rw [covariance_comm]; exact h12
    rw [h11, h22, h12, h21]
    have hcos : c₁ * (c₂ * 1) + c₁ * (s₂ * 0) + (s₁ * (c₂ * 0) + s₁ * (s₂ * 1)) =
        Real.cos (√2 * s - √2 * t) := by
      dsimp [c₁, s₁, c₂, s₂]
      rw [Real.cos_sub]
      ring
    rw [hcos, show √2 * s - √2 * t = √2 * (s - t) by ring]
  ae_continuous := .of_forall fun ω ↦ by fun_prop

private lemma isLittleO_cos_sqrt_two_sub :
    (fun t : ℝ ↦ Real.cos (√2 * t) - (1 - |t| ^ (2 : ℝ))) =o[𝓝 0]
      (fun t : ℝ ↦ |t| ^ (2 : ℝ)) := by
  have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hsin_o : (fun u : ℝ ↦ Real.sin u - u) =o[𝓝 0] (fun u : ℝ ↦ u) := by
    simpa using hasDerivAt_iff_isLittleO.mp hd
  have hsin_O : (fun u : ℝ ↦ Real.sin u + u) =O[𝓝 0] (fun u : ℝ ↦ u) := by
    simpa using hd.isBigO_sub.add (isBigO_refl _ _)
  have hprod : (fun u : ℝ ↦ (Real.sin u - u) * (Real.sin u + u)) =o[𝓝 0]
      (fun u : ℝ ↦ u * u) :=
    hsin_o.mul_isBigO hsin_O
  have htend : Tendsto (fun t : ℝ ↦ t / √2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.div_const √2).tendsto 0
  have hcomp := (hprod.comp_tendsto htend).const_mul_left (-2 : ℝ)
  have hsq2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  have hrew1 : (fun x : ℝ ↦
        -2 * ((fun u ↦ (Real.sin u - u) * (Real.sin u + u)) ∘ fun t ↦ t / √2) x) =
      fun t : ℝ ↦ Real.cos (√2 * t) - (1 - |t| ^ (2 : ℝ)) := by
    ext t
    simp only [Function.comp_apply]
    rw [Real.rpow_two, sq_abs]
    have hcos : Real.cos (√2 * t) = 1 - 2 * Real.sin (t / √2) ^ 2 := by
      have h := Real.cos_two_mul_eq_one_sub (x := t / √2)
      have harg : 2 * (t / √2) = √2 * t := by
        calc 2 * (t / √2) = (√2 * √2) * (t / √2) := by rw [hsq2]
          _ = √2 * (√2 * (t / √2)) := by ring
          _ = √2 * t := by rw [mul_div_cancel₀ t (Real.sqrt_pos.mpr two_pos).ne']
      rwa [harg] at h
    have hsqt : -2 * ((t / √2) * (t / √2)) = -t ^ 2 := by
      calc -2 * ((t / √2) * (t / √2)) = -(√2 * √2) * (t / √2) * (t / √2) := by
            rw [hsq2]; ring
        _ = -(√2 * (t / √2)) * (√2 * (t / √2)) := by ring
        _ = -t * t := by rw [mul_div_cancel₀ t (Real.sqrt_pos.mpr two_pos).ne']
        _ = -t ^ 2 := by ring
    rw [hcos]
    linear_combination -hsqt
  have hrew2 : ((fun u : ℝ ↦ u * u) ∘ fun t ↦ t / √2) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (|t| ^ (2 : ℝ)) := by
    ext t
    simp only [Function.comp_apply]
    rw [Real.rpow_two, sq_abs]
    calc (t / √2) * (t / √2) = (1 / (√2 * √2)) * t ^ 2 := by ring
      _ = (1 / 2 : ℝ) * t ^ 2 := by rw [hsq2]
  rw [hrew1, hrew2] at hcomp
  exact hcomp.trans_isBigO (isBigO_const_mul_self (1 / 2 : ℝ) _ _)

private lemma fbm_time_change_cov {α : ℝ}
    {P : Measure (ℝ≥0 → ℝ)} {B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) (s t : ℝ) :
    cov[fun ω ↦ Real.exp (-(α / 2) * s) * B (Real.exp s).toNNReal ω,
        fun ω ↦ Real.exp (-(α / 2) * t) * B (Real.exp t).toNNReal ω; P] =
      Real.cosh ((α / 2) * (s - t)) - (1 / 2 : ℝ) * |2 * Real.sinh ((s - t) / 2)| ^ α := by
  rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval, fbmCov_apply,
    Real.coe_toNNReal _ (Real.exp_pos s).le, Real.coe_toNNReal _ (Real.exp_pos t).le,
    show 2 * (α / 2) = α by ring]
  have hexp_s : Real.exp (-(α / 2) * s) * Real.exp (-(α / 2) * t) * Real.exp s ^ α =
      Real.exp ((α / 2) * (s - t)) := by
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hexp_t : Real.exp (-(α / 2) * s) * Real.exp (-(α / 2) * t) * Real.exp t ^ α =
      Real.exp (-((α / 2) * (s - t))) := by
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hexp_st : Real.exp (-(α / 2) * s) * Real.exp (-(α / 2) * t) *
      |Real.exp t - Real.exp s| ^ α = |2 * Real.sinh ((s - t) / 2)| ^ α := by
    have hpre : Real.exp (-(α / 2) * s) * Real.exp (-(α / 2) * t) =
        |Real.exp (-(s + t) / 2)| ^ α := by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_add]
      congr 1; ring
    rw [hpre, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul]
    congr 1
    have hmul : Real.exp (-(s + t) / 2) * (Real.exp t - Real.exp s) =
        -(2 * ((Real.exp ((s - t) / 2) - Real.exp (-((s - t) / 2))) / 2)) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add,
        show -(s + t) / 2 + t = -((s - t) / 2) by ring,
        show -(s + t) / 2 + s = (s - t) / 2 by ring]
      ring
    rw [Real.sinh_eq, hmul, abs_neg]
  rw [Real.cosh_eq ((α / 2) * (s - t))]
  linear_combination (1 / 2 : ℝ) * hexp_s + (1 / 2 : ℝ) * hexp_t - (1 / 2 : ℝ) * hexp_st

private lemma isLittleO_cosh_sub_one_rpow {α : ℝ} (hα : α < 2) :
    (fun t : ℝ ↦ Real.cosh ((α / 2) * t) - 1) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α) := by
  have hle_cosh : ∀ u : ℝ, |u| ≤ 1 → |Real.cosh u - 1| ≤ u ^ 2 := fun u hu ↦ by
    have h1 := Real.abs_exp_sub_one_sub_id_le hu
    have h2 := Real.abs_exp_sub_one_sub_id_le (by rwa [abs_neg] : |-u| ≤ 1)
    rw [Real.cosh_eq]
    have hid : (Real.exp u + Real.exp (-u)) / 2 - 1 =
        ((Real.exp u - 1 - u) + (Real.exp (-u) - 1 - (-u))) / 2 := by ring
    rw [hid, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    calc |Real.exp u - 1 - u + (Real.exp (-u) - 1 - -u)| / 2
        ≤ (|Real.exp u - 1 - u| + |Real.exp (-u) - 1 - -u|) / 2 :=
          div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two
      _ ≤ (u ^ 2 + (-u) ^ 2) / 2 := div_le_div_of_nonneg_right (add_le_add h1 h2) zero_le_two
      _ = u ^ 2 := by ring
  have hpow_o : (fun t : ℝ ↦ t ^ 2) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hgap : 0 < 2 - α := sub_pos.mpr hα
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (2 - α)) (𝓝 0) (𝓝 0) := by
      have h := (continuous_abs.rpow_const fun _ ↦ Or.inr hgap.le).tendsto 0
      simpa [Real.zero_rpow hgap.ne'] using h
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg t), Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) α)]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero]
      positivity
    · have habs_pos : 0 < |t| := abs_pos.mpr ht0
      have hsplit : t ^ 2 = |t| ^ (2 - α) * |t| ^ α := by
        rw [← Real.rpow_add habs_pos, sub_add_cancel, Real.rpow_two, sq_abs]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right ht.le (Real.rpow_nonneg (abs_nonneg t) α)
  have hbigO : (fun t : ℝ ↦ Real.cosh ((α / 2) * t) - 1) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(α / 2) ^ 2 + 1, ?_⟩
    have hball : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < 1 / (|α / 2| + 1) := by
      have h := continuous_abs.tendsto (0 : ℝ)
      rw [abs_zero] at h
      exact h.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hball] with t ht
    have hu : |(α / 2) * t| ≤ 1 := by
      rw [abs_mul]
      have h1 : |α / 2| < |α / 2| + 1 := lt_add_one _
      have hmul := mul_le_mul_of_nonneg_left ht.le (abs_nonneg (α / 2))
      have hle1 : |α / 2| * (1 / (|α / 2| + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        linarith
      linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg t)]
    calc |Real.cosh ((α / 2) * t) - 1|
        ≤ ((α / 2) * t) ^ 2 := hle_cosh _ hu
      _ = (α / 2) ^ 2 * t ^ 2 := by ring
      _ ≤ ((α / 2) ^ 2 + 1) * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
  exact hbigO.trans_isLittleO hpow_o

private lemma isLittleO_two_mul_sinh_half_abs_rpow_sub (α : ℝ) :
    (fun t : ℝ ↦ |2 * Real.sinh (t / 2)| ^ α - |t| ^ α) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ 2 * Real.sinh (t / 2)) 1 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).div_const 2).sinh.const_mul 2
    simpa using h
  have hslope : Tendsto (fun t : ℝ ↦ (2 * Real.sinh (t / 2)) / t) (𝓝[≠] 0) (𝓝 1) := by
    have h := (hasDerivAt_iff_tendsto_slope).mp hderiv
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope_def_field, sub_zero]
  have hrpow : Tendsto (fun t : ℝ ↦ |2 * Real.sinh (t / 2)| ^ α / |t| ^ α) (𝓝[≠] 0) (𝓝 1) := by
    have habs : Tendsto (fun t : ℝ ↦ |(2 * Real.sinh (t / 2)) / t|) (𝓝[≠] 0) (𝓝 1) := by
      have h : Tendsto (fun t : ℝ ↦ |(2 * Real.sinh (t / 2)) / t|) (𝓝[≠] 0) (𝓝 |1|) :=
        (continuous_abs.tendsto (1 : ℝ)).comp hslope
      simpa [abs_one] using h
    have hp := habs.rpow_const (p := α) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hp
    refine hp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [abs_div, Real.div_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hsub : Tendsto (fun t : ℝ ↦ |2 * Real.sinh (t / 2)| ^ α / |t| ^ α - 1) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hrpow.sub_const 1
  have hev := eventually_nhdsWithin_iff.mp (hsub.eventually (Metric.ball_mem_nhds 0 hε))
  filter_upwards [hev] with t ht
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) α)]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [zero_div, Real.sinh_zero, mul_zero, abs_zero, sub_self, abs_zero]
    positivity
  · have hball := ht ht0
    rw [Real.dist_eq, sub_zero] at hball
    have hpos : 0 < |t| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr ht0) α
    have hid : |2 * Real.sinh (t / 2)| ^ α - |t| ^ α =
        (|2 * Real.sinh (t / 2)| ^ α / |t| ^ α - 1) * |t| ^ α := by
      field_simp [hpos.ne']
    rw [hid, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right hball.le hpos.le

private lemma isLittleO_unit_scale {ρ : ℝ → ℝ} {α c : ℝ} (hα0 : 0 < α) (hc : 0 < c)
    (hρ : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) :
    (fun t : ℝ ↦ 1 ^ 2 * ρ (c ^ (1 / α) * t) - (1 - c * |t| ^ α)) =o[𝓝 0]
      (fun t : ℝ ↦ |t| ^ α) := by
  let lam : ℝ := c ^ (1 / α)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hc _
  have hlam_pow : lam ^ α = c := by
    dsimp only [lam]
    rw [← Real.rpow_mul hc.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have htend : Tendsto (fun t : ℝ ↦ lam * t) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ ↦ lam * t) := continuous_const.mul continuous_id
    simpa [mul_zero] using h.tendsto 0
  have hcomp := hρ.comp_tendsto htend
  have hscale : ∀ t : ℝ, |lam * t| ^ α = c * |t| ^ α := fun t ↦ by
    rw [abs_mul, abs_of_pos hlam_pos, Real.mul_rpow hlam_pos.le (abs_nonneg t), hlam_pow]
  have hrew1 : ((fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) ∘ fun t : ℝ ↦ lam * t) =
      fun t : ℝ ↦ 1 ^ 2 * ρ (lam * t) - (1 - c * |t| ^ α) := by
    ext t; simp only [Function.comp_apply]; rw [hscale t]; ring
  have hrew2 : ((fun t : ℝ ↦ |t| ^ α) ∘ fun t : ℝ ↦ lam * t) =
      fun t : ℝ ↦ c * |t| ^ α := by
    ext t; simp only [Function.comp_apply]; exact hscale t
  rw [hrew1, hrew2] at hcomp
  exact hcomp.trans_isBigO (isBigO_const_mul_self c _ _)

private lemma exists_unitPowerStationaryGaussian {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℝ → Ω → ℝ) (ρ : ℝ → ℝ),
      IsCenteredStationaryGaussianProcess Z P ρ ∧ (∀ ω, Continuous (Z · ω)) ∧
      ρ 0 = 1 ∧ (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α) := by
  rcases hα2.eq_or_lt with rfl | hα_lt
  · exact ⟨ℝ × ℝ, inferInstance, (gaussianReal 0 1).prod (gaussianReal 0 1), inferInstance,
      fun t ω ↦ Real.cos (√2 * t) * ω.1 + Real.sin (√2 * t) * ω.2,
      fun t ↦ Real.cos (√2 * t),
      isCenteredStationaryGaussianProcess_trig_prod, fun ω ↦ by fun_prop,
      by simp, isLittleO_cos_sqrt_two_sub⟩
  · obtain ⟨P, hP, B, hB, hB_cont, _, _⟩ :=
      exists_continuous_isFractionalBrownianMotion (H := α / 2) (by linarith) (by linarith)
    let U : ℝ → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ Real.exp (-(α / 2) * t) * B (Real.exp t).toNNReal ω
    let ρ₀ : ℝ → ℝ := fun t ↦ Real.cosh ((α / 2) * t) - (1 / 2 : ℝ) * |2 * Real.sinh (t / 2)| ^ α
    have hU_cont : ∀ ω, Continuous (U · ω) := fun ω ↦
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((hB_cont ω).comp (continuous_real_toNNReal.comp Real.continuous_exp))
    have hU : IsCenteredStationaryGaussianProcess U P ρ₀ :=
      { isGaussianProcess := by
          have h := (hB.isGaussianProcess.comp_right (fun t : ℝ ↦ (Real.exp t).toNNReal)).smul
            (fun t : ℝ ↦ Real.exp (-(α / 2) * t))
          simpa [Function.comp_def, U] using h
        integral_eval := fun t ↦ by
          dsimp only [U]; rw [integral_const_mul, hB.integral_eval, mul_zero]
        covariance_eval := fbm_time_change_cov hB
        ae_continuous := .of_forall hU_cont }
    let lam : ℝ := (2 : ℝ) ^ (1 / α)
    refine ⟨ℝ≥0 → ℝ, inferInstance, P, hP, fun t ω ↦ 1 * U (lam * t) ω,
      fun t ↦ 1 ^ 2 * ρ₀ (lam * t), hU.rescale 1 lam,
      fun ω ↦ continuous_const.mul ((hU_cont ω).comp (continuous_const.mul continuous_id)),
      by simp [ρ₀, Real.zero_rpow hα0.ne'], ?_⟩
    have hρ₀_o : (fun u : ℝ ↦ ρ₀ u - (1 - (1 / 2 : ℝ) * |u| ^ α)) =o[𝓝 0]
        (fun u : ℝ ↦ |u| ^ α) := by
      have hrew : (fun u : ℝ ↦ ρ₀ u - (1 - (1 / 2 : ℝ) * |u| ^ α)) =
          fun u : ℝ ↦ (Real.cosh ((α / 2) * u) - 1) -
            (1 / 2 : ℝ) * (|2 * Real.sinh (u / 2)| ^ α - |u| ^ α) := by
        ext u; dsimp [ρ₀]; ring
      rw [hrew]
      exact (isLittleO_cosh_sub_one_rpow hα_lt).sub
        ((isLittleO_two_mul_sinh_half_abs_rpow_sub α).const_mul_left (1 / 2 : ℝ))
    have hlam_pow : lam ^ α = 2 := by
      dsimp only [lam]; rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have htend : Tendsto (fun t : ℝ ↦ lam * t) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun t : ℝ ↦ lam * t) := continuous_const.mul continuous_id
      simpa [mul_zero] using h.tendsto 0
    have hcomp := hρ₀_o.comp_tendsto htend
    have hscale : ∀ t : ℝ, |lam * t| ^ α = 2 * |t| ^ α := fun t ↦ by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos two_pos _),
        Real.mul_rpow (Real.rpow_pos_of_pos two_pos _).le (abs_nonneg t), hlam_pow]
    have hrew1 : ((fun u : ℝ ↦ ρ₀ u - (1 - (1 / 2 : ℝ) * |u| ^ α)) ∘ fun t : ℝ ↦ lam * t) =
        fun t : ℝ ↦ 1 ^ 2 * ρ₀ (lam * t) - (1 - |t| ^ α) := by
      ext t; simp only [Function.comp_apply]; rw [hscale t]; ring
    have hrew2 : ((fun u : ℝ ↦ |u| ^ α) ∘ fun t : ℝ ↦ lam * t) = fun t : ℝ ↦ 2 * |t| ^ α := by
      ext t; simp only [Function.comp_apply]; exact hscale t
    rw [hrew1, hrew2] at hcomp
    exact hcomp.trans_isBigO (isBigO_const_mul_self (2 : ℝ) _ _)

/-- **Existence of centered stationary Gaussian processes with local power-law correlation**:
for every correlation exponent $0 < \alpha \le 2$ and scale $c > 0$, there exist a probability space
$(\Omega, \mathcal{F}, \mathbb{P})$, an everywhere-continuous centered stationary Gaussian process
$Z : \mathbb{R} \to \Omega \to \mathbb{R}$, and its covariance function $\rho : \mathbb{R} \to
\mathbb{R}$ such that $\rho(0) = 1$ and $\rho(t) - (1 - c |t|^\alpha) = o(|t|^\alpha)$ as
$t \to 0$. -/
theorem exists_localPowerStationaryGaussian {α c : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hc : 0 < c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℝ → Ω → ℝ) (ρ : ℝ → ℝ),
      IsCenteredStationaryGaussianProcess Z P ρ ∧
      (∀ ω, Continuous (Z · ω)) ∧
      ρ 0 = 1 ∧
      (fun t : ℝ ↦ ρ t - (1 - c * |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α) := by
  obtain ⟨Ω, mΩ, P, hP, Z₁, ρ₁, hZ₁, hZ₁_cont, hρ₁_zero, hρ₁_o⟩ :=
    exists_unitPowerStationaryGaussian hα0 hα2
  exact ⟨Ω, mΩ, P, hP, fun t ω ↦ 1 * Z₁ (c ^ (1 / α) * t) ω,
    fun t ↦ 1 ^ 2 * ρ₁ (c ^ (1 / α) * t), hZ₁.rescale 1 (c ^ (1 / α)),
    fun ω ↦ continuous_const.mul ((hZ₁_cont ω).comp (continuous_const.mul continuous_id)),
    by simp [hρ₁_zero], isLittleO_unit_scale hα0 hc hρ₁_o⟩

end LocalPowerStationary

/-! ### Laplace-Gamma integrals and monotone Riemann sums -/

section GammaLaplaceAndRiemann

/-- Integrability of $x \mapsto \exp(-B x^\beta)$ on $(0, \infty)$ for $B > 0$ and $\beta > 0$. -/
theorem integrableOn_exp_neg_mul_rpow_Ioi_of_pos {B β : ℝ} (hB : 0 < B) (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-B * x ^ β)) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := β) (s := 0) (b := B)
    (by norm_num) hβ hB
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_zero, one_mul]

/-- Closed-form Gamma-Laplace evaluation
$\int_0^\infty \exp(-B x^\beta)\,\mathrm{d}x = \Gamma(1/\beta + 1) / B^{1/\beta}$ for $B > 0$ and
$\beta > 0$. -/
theorem integral_Ioi_exp_neg_mul_rpow {B β : ℝ} (hB : 0 < B) (hβ : 0 < β) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-B * x ^ β) = Real.Gamma (1 / β + 1) / B ^ (1 / β) := by
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / β) (r := B)
    (one_div_pos.mpr hβ) hB
  have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ ↦ y ^ (1 / β - 1) * Real.exp (-(B * y))) hβ
  have hcongr : (∫ x in Set.Ioi (0 : ℝ),
      (β * x ^ (β - 1)) • ((x ^ β) ^ (1 / β - 1) * Real.exp (-(B * x ^ β)))) =
      ∫ x in Set.Ioi (0 : ℝ), β * Real.exp (-B * x ^ β) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    rw [smul_eq_mul, ← Real.rpow_mul hx_pos.le]
    have hpow : x ^ (β - 1) * x ^ (β * (1 / β - 1)) = 1 := by
      rw [← Real.rpow_add hx_pos,
        show (β - 1) + β * (1 / β - 1) = 0 by field_simp [hβ.ne']; ring, Real.rpow_zero]
    have hmul_eq : β * x ^ (β - 1) * (x ^ (β * (1 / β - 1)) * Real.exp (-(B * x ^ β))) =
        β * (x ^ (β - 1) * x ^ (β * (1 / β - 1))) * Real.exp (-B * x ^ β) := by
      rw [neg_mul]; ring
    rw [hmul_eq, hpow, mul_one]
  rw [hcongr, integral_const_mul] at hcomp
  have hdiv : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-B * x ^ β) =
      ((1 / B) ^ (1 / β) * Real.Gamma (1 / β)) / β :=
    (eq_div_iff_mul_eq hβ.ne').mpr (by rw [mul_comm]; exact hcomp.trans hgamma)
  rw [hdiv, Real.Gamma_add_one (one_div_ne_zero hβ.ne'), one_div, Real.inv_rpow hB.le]
  ring

/-- Tail vanishing $\int_M^\infty \exp(-B x^\beta)\,\mathrm{d}x \to 0$ as $M \to +\infty$ for
$B > 0$ and $\beta > 0$. -/
theorem tendsto_integral_Ioi_exp_neg_mul_rpow_atTop {B β : ℝ} (hB : 0 < B) (hβ : 0 < β) :
    Tendsto (fun M : ℝ ↦ ∫ x in Set.Ioi M, Real.exp (-B * x ^ β)) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-B * x ^ β)
  have hf_int : IntegrableOn f (Set.Ioi 0) := integrableOn_exp_neg_mul_rpow_Ioi_of_pos hB hβ
  have htend := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hf_int tendsto_id
  have hsub : Tendsto (fun M : ℝ ↦ (∫ x in Set.Ioi 0, f x) - ∫ x in (0 : ℝ)..M, f x)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∫ x in Set.Ioi 0, f x)).sub htend
    simpa [sub_self] using h
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  have hadd : ∫ x in Set.Ioi 0, f x = (∫ x in (0 : ℝ)..M, f x) + ∫ x in Set.Ioi M, f x := by
    rw [(Set.Ioc_union_Ioi_eq_Ioi hM).symm,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hf_int.mono_set Set.Ioc_subset_Ioi_self) (hf_int.mono_set (Set.Ioi_subset_Ioi hM)),
      intervalIntegral.integral_of_le hM]
  linarith

/-- Compact-interval convergence
$\int_{[0, M]} \exp(-B x^\beta)\,\mathrm{d}x \to \Gamma(1/\beta + 1) / B^{1/\beta}$ as
$M \to +\infty$ for $B > 0$ and $\beta > 0$. -/
theorem tendsto_integral_Icc_exp_neg_mul_rpow_atTop {B β : ℝ} (hB : 0 < B) (hβ : 0 < β) :
    Tendsto (fun M : ℝ ↦ ∫ x in Set.Icc (0 : ℝ) M, Real.exp (-B * x ^ β)) atTop
      (𝓝 (Real.Gamma (1 / β + 1) / B ^ (1 / β))) := by
  have htend := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_exp_neg_mul_rpow_Ioi_of_pos hB hβ) tendsto_id
  rw [integral_Ioi_exp_neg_mul_rpow hB hβ] at htend
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  simp only [id_eq]
  rw [intervalIntegral.integral_of_le hM, MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Quantitative left- and right-endpoint Riemann sum error bounds for a nonnegative antitone
function $f$ on $[0, \infty)$ over $[0, K h]$. -/
theorem antitone_riemann_sum_sub_integral_le {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ici 0))
    (hf0 : ∀ x ≥ 0, 0 ≤ f x) {h : ℝ} (hh : 0 < h) (K : ℕ) :
    0 ≤ (∑ k ∈ Finset.range K, h * f ((k : ℝ) * h)) - ∫ x in Set.Icc 0 ((K : ℝ) * h), f x ∧
    (∑ k ∈ Finset.range K, h * f ((k : ℝ) * h)) - ∫ x in Set.Icc 0 ((K : ℝ) * h), f x ≤ h * f 0 ∧
    0 ≤ (∫ x in Set.Icc 0 ((K : ℝ) * h), f x) - ∑ k ∈ Finset.range K, h * f (((k : ℝ) + 1) * h) ∧
    (∫ x in Set.Icc 0 ((K : ℝ) * h), f x) - ∑ k ∈ Finset.range K, h * f (((k : ℝ) + 1) * h) ≤
      h * f 0 := by
  let U : ℝ := ∑ k ∈ Finset.range K, h * f ((k : ℝ) * h)
  let L : ℝ := ∑ k ∈ Finset.range K, h * f (((k : ℝ) + 1) * h)
  let I : ℝ := ∫ x in Set.Icc 0 ((K : ℝ) * h), f x
  have hint_seg : ∀ k : ℕ, IntervalIntegrable f volume ((k : ℝ) * h) (((k : ℝ) + 1) * h) := fun k ↦
    (hf.mono fun x hx ↦ by
      rw [Set.uIcc_of_le (by linarith : (k : ℝ) * h ≤ ((k : ℝ) + 1) * h)] at hx
      exact le_trans (mul_nonneg (Nat.cast_nonneg k) hh.le) hx.1).intervalIntegrable
  have hI_eq : I = ∑ k ∈ Finset.range K, ∫ x in (k : ℝ) * h..((k : ℝ) + 1) * h, f x := by
    rw [show I = ∫ x in Set.Icc 0 ((K : ℝ) * h), f x from rfl,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (mul_nonneg (Nat.cast_nonneg K) hh.le)]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
      (a := fun k : ℕ ↦ (k : ℝ) * h) (n := K) fun k _ ↦ by simpa [Nat.cast_add] using hint_seg k
    simpa [Nat.cast_add, Nat.cast_one] using hadj.symm
  have hIU : I ≤ U := by
    rw [hI_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmono : (∫ x in (k : ℝ) * h..((k : ℝ) + 1) * h, f x) ≤
        ∫ _ in (k : ℝ) * h..((k : ℝ) + 1) * h, f ((k : ℝ) * h) :=
      intervalIntegral.integral_mono_on (by linarith) (hint_seg k) intervalIntegrable_const
        fun x hx ↦ hf (mul_nonneg (Nat.cast_nonneg k) hh.le)
          (le_trans (mul_nonneg (Nat.cast_nonneg k) hh.le) hx.1) hx.1
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (((k : ℝ) + 1) * h - (k : ℝ) * h) = h by ring] at hmono
    exact hmono
  have hLI : L ≤ I := by
    rw [hI_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmono : (∫ _ in (k : ℝ) * h..((k : ℝ) + 1) * h, f (((k : ℝ) + 1) * h)) ≤
        ∫ x in (k : ℝ) * h..((k : ℝ) + 1) * h, f x :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hint_seg k)
        fun x hx ↦ hf (le_trans (mul_nonneg (Nat.cast_nonneg k) hh.le) hx.1)
          (mul_nonneg (by positivity) hh.le) hx.2
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (((k : ℝ) + 1) * h - (k : ℝ) * h) = h by ring] at hmono
    exact hmono
  have hUL : U - L ≤ h * f 0 := by
    have hdiff : U - L =
      h * ∑ k ∈ Finset.range K, (f ((k : ℝ) * h) - f (((k + 1 : ℕ) : ℝ) * h)) := by
      dsimp [U, L]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    have htele : (∑ k ∈ Finset.range K, (f ((k : ℝ) * h) - f (((k + 1 : ℕ) : ℝ) * h))) =
        f 0 - f ((K : ℝ) * h) := by
      simpa using Finset.sum_range_sub' (fun k : ℕ ↦ f ((k : ℝ) * h)) K
    rw [hdiff, htele]
    have hfK : 0 ≤ f ((K : ℝ) * h) := hf0 ((K : ℝ) * h) (mul_nonneg (Nat.cast_nonneg K) hh.le)
    nlinarith
  exact ⟨sub_nonneg.mpr hIU, by linarith, sub_nonneg.mpr hLI, by linarith⟩

/-- Right-endpoint Riemann sum lower bound for $\int_M^\infty f(x)\,\mathrm{d}x$
of a nonnegative antitone integrable function on $[0, \infty)$. -/
theorem antitone_riemann_sum_Ioi_le {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ici 0))
    (hf0 : ∀ x ≥ 0, 0 ≤ f x) (hf_int : IntegrableOn f (Set.Ioi 0))
    {M : ℝ} (hM : 0 ≤ M) {h : ℝ} (hh : 0 < h) (K : ℕ) :
    ∑ k ∈ Finset.range K, h * f (M + ((k : ℝ) + 1) * h) ≤ ∫ x in Set.Ioi M, f x := by
  have hg_anti : AntitoneOn (fun x : ℝ ↦ f (M + x)) (Set.Ici 0) := fun x hx y hy hxy ↦
    hf (add_nonneg hM hx) (add_nonneg hM hy) (by linarith)
  have hle_shift := (antitone_riemann_sum_sub_integral_le hg_anti
    (fun x hx ↦ hf0 (M + x) (add_nonneg hM hx)) hh K).2.2.1
  have hKh : 0 ≤ (K : ℝ) * h := mul_nonneg (Nat.cast_nonneg K) hh.le
  have hint_eq : (∫ x in Set.Icc 0 ((K : ℝ) * h), f (M + x)) =
      ∫ y in Set.Ioc M (M + (K : ℝ) * h), f y := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hKh,
      intervalIntegral.integral_comp_add_left f M, add_zero,
      intervalIntegral.integral_of_le (by linarith)]
  have hle_Ioi : (∫ y in Set.Ioc M (M + (K : ℝ) * h), f y) ≤ ∫ y in Set.Ioi M, f y := by
    refine setIntegral_mono_set (hf_int.mono_set (Set.Ioi_subset_Ioi hM)) ?_
      (.of_forall fun y hy ↦ hy.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact hf0 y (le_trans hM (le_of_lt hy))
  linarith

end GammaLaplaceAndRiemann

/-! ### Uniform Mills ratio and `gaussianQ` tail comparison lemmas -/

section GaussianQComparisons

/-- Local stability of the standard Gaussian upper tail under $u^{-2}$ shifts:
$Q(u + u^{-2}) / Q(u) \to 1$ as $u \to +\infty$. -/
theorem gaussianQ_add_inv_sq_ratio_tendsto_one :
    Tendsto (fun u : ℝ ↦ gaussianQ (u + u⁻¹ ^ 2) / gaussianQ u) atTop (𝓝 1) := by
  have htend_shift : Tendsto (fun u : ℝ ↦ u + u⁻¹ ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun u : ℝ ↦ le_add_of_nonneg_right (sq_nonneg u⁻¹)) tendsto_id
  have hm1 := tendsto_mul_millsRatio_atTop.comp htend_shift
  have hm2 := tendsto_mul_millsRatio_atTop
  have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hrat : Tendsto (fun u : ℝ ↦ 1 / (1 + u⁻¹ ^ 3)) atTop (𝓝 1) := by
    have h : Tendsto (fun u : ℝ ↦ (1 : ℝ) / (1 + u⁻¹ ^ 3)) atTop (𝓝 (1 / (1 + 0 ^ 3))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.pow 3)) (by norm_num)
    simpa using h
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-u⁻¹ - u⁻¹ ^ 4 / 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun u : ℝ ↦ -u⁻¹ - u⁻¹ ^ 4 / 2) atTop (𝓝 0) := by
      simpa using hinv.neg.sub ((hinv.pow 4).div_const 2)
    have h1 : Tendsto (fun u : ℝ ↦ Real.exp (-u⁻¹ - u⁻¹ ^ 4 / 2)) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp h0
    rwa [Real.exp_zero] at h1
  have hprod : Tendsto (fun u : ℝ ↦
      ((u + u⁻¹ ^ 2) * millsRatio (u + u⁻¹ ^ 2)) / (u * millsRatio u) *
        (1 / (1 + u⁻¹ ^ 3)) * Real.exp (-u⁻¹ - u⁻¹ ^ 4 / 2)) atTop (𝓝 1) := by
    simpa using ((hm1.div hm2 one_ne_zero).mul hrat).mul hexp
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hu_ne : u ≠ 0 := hu.ne'
  have huv_pos : 0 < u + u⁻¹ ^ 2 := by positivity
  have hm_pos : 0 < millsRatio u := millsRatio_pos u
  have h13 : 1 + u⁻¹ ^ 3 ≠ 0 := by positivity
  have hsp : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
    TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp_eq : Real.exp (-((u + u⁻¹ ^ 2) ^ 2 / 2)) / Real.exp (-(u ^ 2 / 2)) =
      Real.exp (-u⁻¹ - u⁻¹ ^ 4 / 2) := by
    rw [← Real.exp_sub]; congr 1; field_simp [hu_ne]; ring
  calc ((u + u⁻¹ ^ 2) * millsRatio (u + u⁻¹ ^ 2)) / (u * millsRatio u) *
        (1 / (1 + u⁻¹ ^ 3)) * Real.exp (-u⁻¹ - u⁻¹ ^ 4 / 2)
      = (millsRatio (u + u⁻¹ ^ 2) / millsRatio u) * Real.exp (-u⁻¹ - u⁻¹ ^ 4 / 2) := by
        field_simp [hu_ne, huv_pos.ne', hm_pos.ne', h13]
    _ = (millsRatio (u + u⁻¹ ^ 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((u + u⁻¹ ^ 2) ^ 2 / 2)))) /
          (millsRatio u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)))) := by
        rw [← hexp_eq]; field_simp [hsp, hm_pos.ne']

private lemma gaussianQ_div_gaussianQ_eq (u v : ℝ) :
    gaussianQ v / gaussianQ u =
      (millsRatio v / millsRatio u) * Real.exp (-(v ^ 2 - u ^ 2) / 2) := by
  have hsp : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
    TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp_eq : Real.exp (-(v ^ 2 / 2)) / Real.exp (-(u ^ 2 / 2)) =
      Real.exp (-(v ^ 2 - u ^ 2) / 2) := by rw [← Real.exp_sub]; congr 1; ring
  calc (millsRatio v * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2 / 2)))) /
        (millsRatio u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))))
      = (millsRatio v / millsRatio u) *
          (Real.exp (-(v ^ 2 / 2)) / Real.exp (-(u ^ 2 / 2))) := by
        field_simp [hsp, (millsRatio_pos u).ne']
    _ = (millsRatio v / millsRatio u) * Real.exp (-(v ^ 2 - u ^ 2) / 2) := by rw [hexp_eq]

/-- Uniform upper ratio bound for `gaussianQ`: for $1 \le u \le v$,
$Q(v) / Q(u) \le \frac{u}{v} (1 + u^{-2}) \exp(-(v^2 - u^2)/2)$. -/
theorem gaussianQ_div_gaussianQ_le_of_le {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    gaussianQ v / gaussianQ u ≤ (u / v) * (1 + u⁻¹ ^ 2) * Real.exp (-(v ^ 2 - u ^ 2) / 2) := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
  have hm_div : millsRatio v / millsRatio u ≤ (u / v) * (1 + u⁻¹ ^ 2) := by
    calc millsRatio v / millsRatio u
        ≤ v⁻¹ / (u / (u ^ 2 + 1)) := div_le_div₀ (inv_nonneg.mpr hv_pos.le)
          (millsRatio_lt_inv hv_pos).le (div_pos hu_pos (by positivity))
          (div_add_one_lt_millsRatio u).le
      _ = (u / v) * (1 + u⁻¹ ^ 2) := by field_simp [hu_pos.ne', hv_pos.ne']
  rw [gaussianQ_div_gaussianQ_eq]
  exact mul_le_mul_of_nonneg_right hm_div (Real.exp_pos _).le

/-- Uniform lower ratio bound for `gaussianQ`: for $1 \le u \le v$,
$\frac{u}{v} (1 + v^{-2})^{-1} \exp(-(v^2 - u^2)/2) \le Q(v) / Q(u)$. -/
theorem gaussianQ_div_gaussianQ_ge_of_le {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    (u / v) * (1 + v⁻¹ ^ 2)⁻¹ * Real.exp (-(v ^ 2 - u ^ 2) / 2) ≤ gaussianQ v / gaussianQ u := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
  have hm_div : (u / v) * (1 + v⁻¹ ^ 2)⁻¹ ≤ millsRatio v / millsRatio u := by
    calc (u / v) * (1 + v⁻¹ ^ 2)⁻¹
        = (v / (v ^ 2 + 1)) / u⁻¹ := by
          field_simp [hu_pos.ne', hv_pos.ne', (by positivity : 1 + v⁻¹ ^ 2 ≠ 0)]
      _ ≤ millsRatio v / millsRatio u := div_le_div₀ (millsRatio_nonneg v)
          (div_add_one_lt_millsRatio v).le (millsRatio_pos u) (millsRatio_lt_inv hu_pos).le
  rw [gaussianQ_div_gaussianQ_eq]
  exact mul_le_mul_of_nonneg_right hm_div (Real.exp_pos _).le

/-- Outer-region exponential-Gaussian tail comparison: for $u \ge 1$ and $0 < \sigma \le 1$,
$Q(u / \sigma) \le 2 \exp(-u^2 (1 - \sigma)) Q(u)$. -/
theorem gaussianQ_div_sigma_outer_le {u σ : ℝ} (hu : 1 ≤ u) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    gaussianQ (u / σ) ≤ 2 * Real.exp (-(u ^ 2 * (1 - σ))) * gaussianQ u := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have huv : u ≤ u / σ := (le_div_iff₀ hσ0).mpr (by nlinarith)
  have hle := gaussianQ_div_gaussianQ_le_of_le hu huv
  have hpref : (u / (u / σ)) * (1 + u⁻¹ ^ 2) ≤ 2 := by
    have hrat : u / (u / σ) = σ := by field_simp [hu_pos.ne', hσ0.ne']
    have hinv_le : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
    have hsq_le : u⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hu_pos.le]
    rw [hrat]; nlinarith
  have hexp_arg : -((u / σ) ^ 2 - u ^ 2) / 2 ≤ -(u ^ 2 * (1 - σ)) := by
    have hdiff : -(u ^ 2 * (1 - σ)) - (-((u / σ) ^ 2 - u ^ 2) / 2) =
        u ^ 2 * (1 - σ) * (1 + σ - 2 * σ ^ 2) / (2 * σ ^ 2) := by
      field_simp [hσ0.ne']; ring
    have hnn : 0 ≤ u ^ 2 * (1 - σ) * (1 + σ - 2 * σ ^ 2) / (2 * σ ^ 2) := by
      have h1 : 0 ≤ 1 - σ := sub_nonneg.mpr hσ1
      have h2 : 0 ≤ 1 + σ - 2 * σ ^ 2 := by nlinarith
      positivity
    linarith
  have hdiv_le : gaussianQ (u / σ) / gaussianQ u ≤ 2 * Real.exp (-(u ^ 2 * (1 - σ))) :=
    hle.trans ((mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) zero_le_two))
  exact (div_le_iff₀ (gaussianQ_pos u)).mp hdiv_le

end GaussianQComparisons

end PaperLib.ProbabilityTheory

end
