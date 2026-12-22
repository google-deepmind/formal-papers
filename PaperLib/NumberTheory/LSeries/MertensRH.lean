/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import PaperLib.NumberTheory.LSeries.ChebyshevPsi1
public import TauCeti.NumberTheory.Mertens.Basic
public import TauCeti.NumberTheory.Mertens.CofinalCutoff
public import TauCeti.NumberTheory.Mertens.EulerProductBound
public import TauCeti.NumberTheory.Mertens.Rescaling
public import TauCeti.NumberTheory.Mertens.ThetaTransfer
public import TauCeti.NumberTheory.Mertens.Totient

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional Mertens Asymptotics for the Weighted von Mangoldt Sum under RH

This module derives the conditional Mertens asymptotic expansion for the weighted von Mangoldt
sum with explicit oscillatory zeta-zero term under `RiemannHypothesis`, starting from the smoothed
Chebyshev explicit formula `PaperLib.LSeries.chebyshev_psi1_explicit_formula`
(Ingham 1932, Ch. IV, Theorem 28).

## Main Results

* `PaperLib.LSeries.mertens_vonMangoldt_rh_asymptotic`: under `RiemannHypothesis`, for all `x ≥ 2`,
  $$\gamma + \log\log x - \sum_{2 \le n \le x} \frac{\Lambda(n)}{n \log n}
    = -\frac{\psi(x) - x}{x \log x} - \frac{\sum_{k=0}^\infty \frac{2\cos(t_k \log x)}{1/4+t_k^2}}
      {\sqrt{x}\,\log x} + O\!\left(\frac{1}{\sqrt{x}\,(\log x)^2}\right).$$

## References

- A. E. Ingham (1932), *The Distribution of Prime Numbers*, Cambridge Tracts in Mathematics
  and Mathematical Physics 30, Cambridge University Press, Chapter IV, Theorem 28, pp. 73–76.
- S. Ramanujan, annotated by J.-L. Nicolas and G. Robin (1997), *Highly composite numbers*,
  The Ramanujan Journal 1 (2), 119–153, §71, DOI `10.1023/a:1009764017495`.
- J.-L. Nicolas (2022), *The sum of divisors function and the Riemann hypothesis*, The Ramanujan
  Journal 58 (4), 1113–1157, DOI `10.1007/s11139-022-00572-6`.
-/

public section

open Filter Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt Topology

namespace PaperLib.LSeries

/-! ### 1. Calculus Helpers and Improper Integrals on `(x, ∞)` -/

/-- The Abel-summation weight `g(t) = -d/dt ((t log t)⁻¹) = (log t + 1) / (t² (log t)²)`. -/
noncomputable def mertensWeight (t : ℝ) : ℝ :=
  (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)

/-- The derivative `g'(t) = -(2 (log t)² + 3 log t + 2) / (t³ (log t)³)` of `mertensWeight`. -/
private noncomputable def mertensWeightDeriv (t : ℝ) : ℝ :=
  -((2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3))

/-- Derivative of `(u * log u)⁻¹` on `(1, ∞)`. -/
theorem hasDerivAt_inv_mul_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ (u * Real.log u)⁻¹) (-mertensWeight t) t := by
  have ht0 : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos ht
  have hmul : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log t + 1) t := by
    have h := (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0.ne')
    convert h using 1
    field_simp [ht0.ne']
  have hinv := hmul.inv (mul_pos ht0 hlog).ne'
  convert hinv using 1
  simp only [mertensWeight]
  field_simp [ht0.ne', hlog.ne']

private lemma hasDerivAt_mertensWeight {t : ℝ} (ht : 1 < t) :
    HasDerivAt mertensWeight (mertensWeightDeriv t) t := by
  have ht0 : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos ht
  have hnum : HasDerivAt (fun u : ℝ ↦ Real.log u + 1) (t⁻¹) t :=
    (Real.hasDerivAt_log ht0.ne').add_const 1
  have hden : HasDerivAt (fun u : ℝ ↦ u ^ 2 * (Real.log u) ^ 2)
      (2 * t * (Real.log t) ^ 2 + t ^ 2 * (2 * Real.log t * t⁻¹)) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      have h := (hasDerivAt_id' t).fun_pow 2
      convert h using 1; ring
    have h2 : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ 2) (2 * Real.log t * t⁻¹) t := by
      have h := (Real.hasDerivAt_log ht0.ne').fun_pow 2
      convert h using 1; ring
    exact h1.mul h2
  have hdiv : HasDerivAt mertensWeight _ t :=
    hnum.div hden (mul_pos (pow_pos ht0 2) (pow_pos hlog 2)).ne'
  convert hdiv using 1
  simp only [mertensWeightDeriv]
  field_simp [ht0.ne', hlog.ne']
  ring

private lemma hasDerivAt_log_log_sub_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u) - (Real.log u)⁻¹)
      (t * mertensWeight t) t := by
  have ht0 : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos ht
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) ((Real.log t)⁻¹ * t⁻¹) t := by
    have h := (Real.hasDerivAt_log hlog.ne').comp t (Real.hasDerivAt_log ht0.ne')
    exact h
  have h2 : HasDerivAt (fun u : ℝ ↦ (Real.log u)⁻¹) (-(t⁻¹) / (Real.log t) ^ 2) t :=
    (Real.hasDerivAt_log ht0.ne').inv hlog.ne'
  convert h1.sub h2 using 1
  simp only [mertensWeight]
  field_simp [ht0.ne', hlog.ne']
  ring

private lemma log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma mertensWeight_pos {t : ℝ} (ht : 2 ≤ t) : 0 < mertensWeight t := by
  have ht0 : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  simp only [mertensWeight]
  positivity

private lemma mertensWeight_le {t : ℝ} (ht : 2 ≤ t) :
    mertensWeight t ≤ 3 / (t ^ 2 * Real.log t) := by
  have ht0 : 0 < t := by linarith
  have hlog_ge : (1 : ℝ) / 2 ≤ Real.log t :=
    log_two_ge_half.trans (Real.log_le_log (by norm_num) ht)
  have hlog : 0 < Real.log t := by linarith
  simp only [mertensWeight]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : Real.log t + 1 ≤ 3 * Real.log t := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos (pow_pos ht0 2) hlog).le
  linarith

private lemma abs_mertensWeightDeriv_le {t : ℝ} (ht : 2 ≤ t) :
    |mertensWeightDeriv t| ≤ 16 / (t ^ 3 * Real.log t) := by
  have ht0 : 0 < t := by linarith
  have hlog_ge : (1 : ℝ) / 2 ≤ Real.log t :=
    log_two_ge_half.trans (Real.log_le_log (by norm_num) ht)
  have hlog : 0 < Real.log t := by linarith
  have hpos : 0 < (2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3) := by
    positivity
  simp only [mertensWeightDeriv, abs_neg, abs_of_pos hpos]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 3 * Real.log t ≤ 6 * (Real.log t) ^ 2 := by nlinarith
  have h2 : (2 : ℝ) ≤ 8 * (Real.log t) ^ 2 := by nlinarith
  have h3 : 2 * (Real.log t) ^ 2 + 3 * Real.log t + 2 ≤ 16 * (Real.log t) ^ 2 := by linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_pos (pow_pos ht0 3) hlog).le
  linarith

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at h
  linarith

private lemma integral_Ioi_rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi x, t ^ (-(3 : ℝ) / 2) = 2 / Real.sqrt x := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hx]
  have h1 : (-(3 : ℝ) / 2 + 1 : ℝ) = -(1 / 2) := by norm_num
  rw [h1, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  field_simp [Real.sqrt_pos.mpr hx]

private lemma integral_Ioi_rpow_neg_two {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi x, t ^ (-(2 : ℝ)) = x⁻¹ := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hx]
  norm_num [Real.rpow_neg_one]

/-- Integration by parts for `∫_{Ioi x} t^(ρ - 2) / log t dt` when `Re ρ = 1 / 2` and `x ≥ 2`. -/
private lemma integral_Ioi_cpow_div_log_ibp {ρ : ℂ} (hre : ρ.re = 1 / 2) {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (ρ - 2) / (Real.log t : ℂ)) (Set.Ioi x) ∧
    ‖(∫ t in Set.Ioi x, (t : ℂ) ^ (ρ - 2) / (Real.log t : ℂ)) +
        (x : ℂ) ^ (ρ - 1) / ((ρ - 1) * (Real.log x : ℂ))‖ ≤
      2 / (‖ρ - 1‖ * Real.sqrt x * (Real.log x) ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hρ1_ne : ρ - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hre] at this
    norm_num at this
  have hρ1_norm_pos : 0 < ‖ρ - 1‖ := norm_pos_iff.mpr hρ1_ne
  have hnorm_cpow : ∀ {t : ℝ}, 0 < t → ‖(t : ℂ) ^ (ρ - 2)‖ = t ^ (-(3 : ℝ) / 2) := fun {t} ht ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
    congr 1; simp [hre]; norm_num
  have hnorm_cpow1 : ∀ {t : ℝ}, 0 < t → ‖(t : ℂ) ^ (ρ - 1)‖ = t ^ (-((1 : ℝ) / 2)) :=
    fun {t} ht ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
      congr 1; simp [hre]; norm_num
  have hcont1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (ρ - 2) / (Real.log t : ℂ)) (Set.Ioi x) := by
    intro t ht
    have ht0 : 0 < t := hx0.trans ht
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.out])).ne'
    have h1 : ContinuousAt (fun u : ℝ ↦ (u : ℂ) ^ (ρ - 2)) t :=
      Complex.continuousAt_ofReal_cpow_const t (ρ - 2) (Or.inr ht0.ne')
    have h2 : ContinuousAt (fun u : ℝ ↦ (Real.log u : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht0.ne')
    exact (h1.div h2 (Complex.ofReal_ne_zero.mpr hlogt)).continuousWithinAt
  have hcont2 : ContinuousOn
      (fun t : ℝ ↦ (t : ℂ) ^ (ρ - 2) / ((ρ - 1) * (Real.log t : ℂ) ^ 2)) (Set.Ioi x) := by
    intro t ht
    have ht0 : 0 < t := hx0.trans ht
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.out])).ne'
    have h1 : ContinuousAt (fun u : ℝ ↦ (u : ℂ) ^ (ρ - 2)) t :=
      Complex.continuousAt_ofReal_cpow_const t (ρ - 2) (Or.inr ht0.ne')
    have h2 : ContinuousAt (fun u : ℝ ↦ (ρ - 1) * (Real.log u : ℂ) ^ 2) t :=
      continuousAt_const.mul ((Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log ht0.ne')).pow 2)
    have hden : (ρ - 1) * (Real.log t : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero hρ1_ne (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hlogt))
    exact (h1.div h2 hden).continuousWithinAt
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (-(3 : ℝ) / 2)) (Set.Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hx0
  have hint1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (ρ - 2) / (Real.log t : ℂ)) (Set.Ioi x) := by
    refine (hint_rpow.const_mul (Real.log x)⁻¹).mono'
      (hcont1.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hx0.trans ht
    have hlogt : Real.log x ≤ Real.log t := Real.log_le_log hx0 ht.le
    rw [norm_div, hnorm_cpow ht0, Complex.norm_real, Real.norm_of_nonneg (hlogx.le.trans hlogt),
      div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hlogx hlogt) (Real.rpow_nonneg ht0.le _)
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (ρ - 2) / ((ρ - 1) * (Real.log t : ℂ) ^ 2)) (Set.Ioi x) := by
    refine (hint_rpow.const_mul (‖ρ - 1‖ * (Real.log x) ^ 2)⁻¹).mono'
      (hcont2.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hx0.trans ht
    have hlogt : Real.log x ≤ Real.log t := Real.log_le_log hx0 ht.le
    rw [norm_div, hnorm_cpow ht0, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (hlogx.le.trans hlogt), div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
    refine inv_anti₀ (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogx.le hlogt 2) hρ1_norm_pos.le
  refine ⟨hint1, ?_⟩
  let F : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (ρ - 1) / ((ρ - 1) * (Real.log t : ℂ))
  have hderiv : ∀ t ∈ Set.Ici x, HasDerivAt F
      ((t : ℂ) ^ (ρ - 2) / (Real.log t : ℂ) -
        (t : ℂ) ^ (ρ - 2) / ((ρ - 1) * (Real.log t : ℂ) ^ 2)) t := by
    intro t ht
    have ht1 : 1 < t := by linarith [Set.mem_Ici.mp ht]
    have ht0 : 0 < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hcp : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (ρ - 1)) ((ρ - 1) * (t : ℂ) ^ (ρ - 2)) t := by
      have hc := hasDerivAt_ofReal_cpow_const ht0.ne' hρ1_ne
      convert hc using 1
      ring_nf
    have hlog_c : HasDerivAt (fun u : ℝ ↦ (Real.log u : ℂ)) ((t : ℂ)⁻¹) t := by
      simpa using (Real.hasDerivAt_log ht0.ne').ofReal_comp
    have hden : HasDerivAt (fun u : ℝ ↦ (ρ - 1) * (Real.log u : ℂ))
        ((ρ - 1) * (t : ℂ)⁻¹) t := hlog_c.const_mul (ρ - 1)
    have hden_ne : (ρ - 1) * (Real.log t : ℂ) ≠ 0 :=
      mul_ne_zero hρ1_ne (Complex.ofReal_ne_zero.mpr hlogt.ne')
    have hq := hcp.div hden hden_ne
    have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hpow_split : (t : ℂ) ^ (ρ - 1) = (t : ℂ) ^ (ρ - 2) * (t : ℂ) := by
      rw [show ρ - 1 = (ρ - 2) + 1 by ring, Complex.cpow_add _ _ ht_c, Complex.cpow_one]
    convert hq using 1
    rw [hpow_split]
    have hlog_ne : (Real.log t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogt.ne'
    field_simp [hρ1_ne, ht_c, hlog_ne]
  have hFTC : ∀ R : ℝ, x ≤ R →
      (∫ t in x..R, (t : ℂ) ^ (ρ - 2) / (Real.log t : ℂ)) -
        (∫ t in x..R, (t : ℂ) ^ (ρ - 2) / ((ρ - 1) * (Real.log t : ℂ) ^ 2)) =
      F R - F x := by
    intro R hR
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (ρ - 2) / (Real.log t : ℂ))
        volume x R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hint1.mono_set Set.Ioc_subset_Ioi_self)
    have hi2 : IntervalIntegrable
        (fun t : ℝ ↦ (t : ℂ) ^ (ρ - 2) / ((ρ - 1) * (Real.log t : ℂ) ^ 2)) volume x R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hint2.mono_set Set.Ioc_subset_Ioi_self)
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (by rw [Set.uIcc_of_le hR] at ht; exact ht.1)) (hi1.sub hi2)
  have hF_zero : Tendsto F atTop (𝓝 0) := by
    have hdom : Tendsto (fun R : ℝ ↦ (‖ρ - 1‖ * Real.log x)⁻¹ * R ^ (-((1 : ℝ) / 2)))
        atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (‖ρ - 1‖ * Real.log x)⁻¹
      simpa using h
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop x] with R hR
    have hR0 : 0 < R := hx0.trans_le hR
    have hlogR : Real.log x ≤ Real.log R := Real.log_le_log hx0 hR
    have hnormF : ‖F R‖ = (‖ρ - 1‖ * Real.log R)⁻¹ * R ^ (-((1 : ℝ) / 2)) := by
      simp only [F]
      rw [norm_div, norm_mul, hnorm_cpow1 hR0, Complex.norm_real,
        Real.norm_of_nonneg (hlogx.le.trans hlogR), div_eq_mul_inv, mul_comm]
    rw [hnormF]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hlogR hρ1_norm_pos.le))
      (Real.rpow_nonneg hR0.le _)
  have htend_lhs : Tendsto (fun R : ℝ ↦
      (∫ t in x..R, (t : ℂ) ^ (ρ - 2) / (Real.log t : ℂ)) -
        (∫ t in x..R, (t : ℂ) ^ (ρ - 2) / ((ρ - 1) * (Real.log t : ℂ) ^ 2))) atTop
      (𝓝 ((∫ t in Set.Ioi x, (t : ℂ) ^ (ρ - 2) / (Real.log t : ℂ)) -
        (∫ t in Set.Ioi x, (t : ℂ) ^ (ρ - 2) / ((ρ - 1) * (Real.log t : ℂ) ^ 2)))) :=
    (intervalIntegral_tendsto_integral_Ioi x hint1 tendsto_id).sub
      (intervalIntegral_tendsto_integral_Ioi x hint2 tendsto_id)
  have htend_rhs : Tendsto (fun R : ℝ ↦ F R - F x) atTop (𝓝 (0 - F x)) :=
    hF_zero.sub tendsto_const_nhds
  have heq : (∫ t in Set.Ioi x, (t : ℂ) ^ (ρ - 2) / (Real.log t : ℂ)) -
      (∫ t in Set.Ioi x, (t : ℂ) ^ (ρ - 2) / ((ρ - 1) * (Real.log t : ℂ) ^ 2)) = -F x := by
    have h := tendsto_nhds_unique (htend_lhs.congr' (by
      filter_upwards [eventually_ge_atTop x] with R hR
      exact hFTC R hR)) htend_rhs
    simpa using h
  have hsum_eq : (∫ t in Set.Ioi x, (t : ℂ) ^ (ρ - 2) / (Real.log t : ℂ)) + F x =
      ∫ t in Set.Ioi x, (t : ℂ) ^ (ρ - 2) / ((ρ - 1) * (Real.log t : ℂ) ^ 2) := by
    linear_combination heq
  change ‖(∫ t in Set.Ioi x, (t : ℂ) ^ (ρ - 2) / (Real.log t : ℂ)) + F x‖ ≤ _
  rw [hsum_eq]
  calc ‖∫ t in Set.Ioi x, (t : ℂ) ^ (ρ - 2) / ((ρ - 1) * (Real.log t : ℂ) ^ 2)‖
      ≤ ∫ t in Set.Ioi x, ‖(t : ℂ) ^ (ρ - 2) / ((ρ - 1) * (Real.log t : ℂ) ^ 2)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi x, (‖ρ - 1‖ * (Real.log x) ^ 2)⁻¹ * t ^ (-(3 : ℝ) / 2) := by
        refine setIntegral_mono_on hint2.norm (hint_rpow.const_mul _) measurableSet_Ioi
          fun t ht ↦ ?_
        have ht0 : 0 < t := hx0.trans ht
        have hlogt : Real.log x ≤ Real.log t := Real.log_le_log hx0 ht.le
        rw [norm_div, hnorm_cpow ht0, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (hlogx.le.trans hlogt), div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogx.le hlogt 2) hρ1_norm_pos.le))
          (Real.rpow_nonneg ht0.le _)
    _ = 2 / (‖ρ - 1‖ * Real.sqrt x * (Real.log x) ^ 2) := by
        rw [integral_const_mul, integral_Ioi_rpow_neg_three_halves hx0]
        field_simp [hρ1_norm_pos.ne', (Real.sqrt_pos.mpr hx0).ne', hlogx.ne']

/-! ### 2. Abel Summation Identity for the Weighted von Mangoldt Sum -/

private lemma sum_vonMangoldt_Icc_zero_eq_psi (t : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, Λ k = Chebyshev.psi t :=
  (Chebyshev.psi_eq_sum_Icc t).symm

private lemma integrableOn_psi_sub_id_mul_mertensWeight (hRH : RiemannHypothesis)
    {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (Chebyshev.psi t - t) * mertensWeight t) (Set.Ioi x) := by
  obtain ⟨C, hCpos, hC⟩ := abs_psi_sub_id_le_of_rh hRH
  have hx0 : 0 < x := by linarith
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (Chebyshev.psi t - t) * mertensWeight t)
      (volume.restrict (Set.Ioi x)) := by
    have hpsi : Measurable Chebyshev.psi := Chebyshev.psi_mono.measurable
    have hm1 : Measurable (fun t : ℝ ↦ Chebyshev.psi t - t) := hpsi.sub measurable_id
    have hm2 : Measurable mertensWeight := by
      unfold mertensWeight
      exact (Real.measurable_log.add measurable_const).div
        ((measurable_id.pow_const 2).mul (Real.measurable_log.pow_const 2))
    exact (hm1.mul hm2).aestronglyMeasurable
  have hint_dom : IntegrableOn (fun t : ℝ ↦ (12 * C) * t ^ (-(5 : ℝ) / 4)) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hx0).const_mul (12 * C)
  refine hint_dom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 2 ≤ t := hx.trans ht.le
  have ht0 : 0 < t := by linarith
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hpsi_bd := hC t ht2
  have hw_pos := mertensWeight_pos ht2
  have hw_le := mertensWeight_le ht2
  have hlog_rpow : Real.log t ≤ 4 * t ^ ((1 : ℝ) / 4) := by
    have h := Real.log_le_rpow_div ht0.le (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
  calc |Chebyshev.psi t - t| * mertensWeight t
      ≤ (C * Real.sqrt t * (Real.log t) ^ 2) * (3 / (t ^ 2 * Real.log t)) :=
        mul_le_mul hpsi_bd hw_le hw_pos.le (by positivity)
    _ = 3 * C * Real.sqrt t * Real.log t / t ^ 2 := by
        field_simp [ht0.ne', hlogt.ne']
    _ ≤ 3 * C * Real.sqrt t * (4 * t ^ ((1 : ℝ) / 4)) / t ^ 2 := by gcongr
    _ = 12 * C * t ^ (-(5 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, show t ^ (2 : ℕ) = t ^ (2 : ℝ) by norm_cast]
        rw [show 3 * C * t ^ ((1 : ℝ) / 2) * (4 * t ^ ((1 : ℝ) / 4)) / t ^ (2 : ℝ) =
            12 * C * (t ^ ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 4) / t ^ (2 : ℝ)) by ring]
        rw [← Real.rpow_add ht0, ← Real.rpow_sub ht0]
        norm_num

/-- Under `RiemannHypothesis`, Abel summation relates the Mertens error for `Λ(n)/(n log n)`
directly to `-(ψ(x) - x)/(x log x)` plus an improper integral over `(x, ∞)`. -/
private lemma mertens_vonMangoldt_eq_integral_Ioi (hRH : RiemannHypothesis)
    {x : ℝ} (hx : 2 ≤ x) :
    Real.eulerMascheroniConstant + Real.log (Real.log x) -
        ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n) =
      -(Chebyshev.psi x - x) / (x * Real.log x) +
        ∫ t in Set.Ioi x, (Chebyshev.psi t - t) * mertensWeight t := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hint := integrableOn_psi_sub_id_mul_mertensWeight hRH hx
  have hfin : ∀ R : ℝ, x ≤ R →
      (∑ n ∈ Finset.Icc 2 ⌊R⌋₊, Λ n / ((n : ℝ) * Real.log n) - Real.log (Real.log R)) -
        (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n) - Real.log (Real.log x)) =
      (Chebyshev.psi R - R) / (R * Real.log R) - (Chebyshev.psi x - x) / (x * Real.log x) +
        ∫ t in x..R, (Chebyshev.psi t - t) * mertensWeight t := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
    have hcont_w : ContinuousOn mertensWeight (Set.Icc x R) := by
      intro t ht
      have ht0 : 0 < t := hx0.trans_le ht.1
      have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      unfold mertensWeight
      have h1 : ContinuousAt (fun u : ℝ ↦ Real.log u + 1) t :=
        (Real.continuousAt_log ht0.ne').add continuousAt_const
      have h2 : ContinuousAt (fun u : ℝ ↦ u ^ 2 * (Real.log u) ^ 2) t :=
        (continuousAt_id.pow 2).mul ((Real.continuousAt_log ht0.ne').pow 2)
      exact (h1.div h2 (mul_pos (pow_pos ht0 2) (pow_pos hlt 2)).ne').continuousWithinAt
    have hd_inv : ∀ t ∈ Set.Icc x R,
        deriv (fun u : ℝ ↦ (u * Real.log u)⁻¹) t = -mertensWeight t := fun t ht ↦
      (hasDerivAt_inv_mul_log (by linarith [ht.1])).deriv
    have habel := sum_mul_eq_sub_sub_integral_mul (fun n : ℕ ↦ Λ n) hx0.le hR
      (f := fun u : ℝ ↦ (u * Real.log u)⁻¹)
      (fun t ht ↦ (hasDerivAt_inv_mul_log (by linarith [ht.1])).differentiableAt)
      (by
        rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hR]
        exact (hcont_w.neg.intervalIntegrable_of_Icc hR).congr
          (fun t ht ↦ (hd_inv t (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hR ▸ ht))).symm))
    rw [sum_vonMangoldt_Icc_zero_eq_psi, sum_vonMangoldt_Icc_zero_eq_psi,
      ← intervalIntegral.integral_of_le hR] at habel
    have hsum_split : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊R⌋₊, (n * Real.log n)⁻¹ * Λ n =
        (∑ n ∈ Finset.Icc 2 ⌊R⌋₊, Λ n / ((n : ℝ) * Real.log n)) -
          ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n) := by
      have hx_fl : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_cast)
      have hfl_le : ⌊x⌋₊ ≤ ⌊R⌋₊ := Nat.floor_mono hR
      have hdisj : Disjoint (Finset.Icc 2 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊R⌋₊) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        linarith [(Finset.mem_Icc.mp hn1).2, (Finset.mem_Ioc.mp hn2).1]
      have hunion : Finset.Icc 2 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊R⌋₊ = Finset.Icc 2 ⌊R⌋₊ := by
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hint_neg : (∫ t in x..R, deriv (fun u : ℝ ↦ (u * Real.log u)⁻¹) t *
          ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, Λ k) =
        -(∫ t in x..R, Chebyshev.psi t * mertensWeight t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hR] at ht
      rw [hd_inv t ht, sum_vonMangoldt_Icc_zero_eq_psi]
      ring
    have hi_lin : IntervalIntegrable (fun t : ℝ ↦ t * mertensWeight t) volume x R :=
      (continuousOn_id.mul hcont_w).intervalIntegrable_of_Icc hR
    have hint_lin : ∫ t in x..R, t * mertensWeight t =
        (Real.log (Real.log R) - (Real.log R)⁻¹) -
          (Real.log (Real.log x) - (Real.log x)⁻¹) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_log_log_sub_inv_log
          (by rw [Set.uIcc_of_le hR] at ht; linarith [ht.1]))
        hi_lin
    have hint_psi_w : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.psi t * mertensWeight t)
        volume x R := by
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ (Chebyshev.psi t - t) * mertensWeight t)
          volume x R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
          (hint.mono_set Set.Ioc_subset_Ioi_self)
      exact (hi1.add hi_lin).congr fun t _ ↦ by ring
    have hint_sub : ∫ t in x..R, (Chebyshev.psi t - t) * mertensWeight t =
        (∫ t in x..R, Chebyshev.psi t * mertensWeight t) - ∫ t in x..R, t * mertensWeight t := by
      rw [← intervalIntegral.integral_sub hint_psi_w hi_lin]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsum_split, hint_neg] at habel
    rw [hint_sub, hint_lin]
    have h1 : (R * Real.log R)⁻¹ * Chebyshev.psi R - (Real.log R)⁻¹ =
        (Chebyshev.psi R - R) / (R * Real.log R) := by
      field_simp [hR0.ne', hlogR.ne']
    have h2 : (x * Real.log x)⁻¹ * Chebyshev.psi x - (Real.log x)⁻¹ =
        (Chebyshev.psi x - x) / (x * Real.log x) := by
      field_simp [hx0.ne', hlogx.ne']
    linarith
  have htend_lhs : Tendsto (fun R : ℝ ↦
      (∑ n ∈ Finset.Icc 2 ⌊R⌋₊, Λ n / ((n : ℝ) * Real.log n) - Real.log (Real.log R)) -
        (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n) - Real.log (Real.log x)))
      atTop
      (𝓝 (Real.eulerMascheroniConstant -
        (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n) - Real.log (Real.log x)))) :=
    TauCeti.tendsto_sum_Icc_vonMangoldt_div_mul_log_sub_log_log.sub tendsto_const_nhds
  have hbd_zero : Tendsto (fun R : ℝ ↦ (Chebyshev.psi R - R) / (R * Real.log R)) atTop (𝓝 0) := by
    obtain ⟨C, hCpos, hC⟩ := abs_psi_sub_id_le_of_rh hRH
    have hdom : Tendsto (fun R : ℝ ↦ (4 * C) * R ^ (-((1 : ℝ) / 4))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (4 * C)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
    have hlog_rpow : Real.log R ≤ 4 * R ^ ((1 : ℝ) / 4) := by
      have h := Real.log_le_rpow_div hR0.le (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hR0 hlogR)]
    calc |Chebyshev.psi R - R| / (R * Real.log R)
        ≤ (C * Real.sqrt R * (Real.log R) ^ 2) / (R * Real.log R) :=
          div_le_div_of_nonneg_right (hC R hR) (mul_pos hR0 hlogR).le
      _ = C * Real.log R / Real.sqrt R := by
          have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR0.le
          have hsq_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
          rw [div_eq_div_iff (mul_pos hR0 hlogR).ne' hsq_pos.ne']
          have h1 : C * Real.sqrt R * (Real.log R) ^ 2 * Real.sqrt R =
              C * (Real.sqrt R * Real.sqrt R) * (Real.log R) ^ 2 := by ring
          rw [h1, hsq]; ring
      _ ≤ C * (4 * R ^ ((1 : ℝ) / 4)) / Real.sqrt R := by gcongr
      _ = (4 * C) * R ^ (-((1 : ℝ) / 4)) := by
          rw [Real.sqrt_eq_rpow, show C * (4 * R ^ ((1 : ℝ) / 4)) / R ^ ((1 : ℝ) / 2) =
              (4 * C) * (R ^ ((1 : ℝ) / 4) / R ^ ((1 : ℝ) / 2)) by ring,
            ← Real.rpow_sub hR0]
          norm_num
  have htend_rhs : Tendsto (fun R : ℝ ↦
      (Chebyshev.psi R - R) / (R * Real.log R) - (Chebyshev.psi x - x) / (x * Real.log x) +
        ∫ t in x..R, (Chebyshev.psi t - t) * mertensWeight t) atTop
      (𝓝 (0 - (Chebyshev.psi x - x) / (x * Real.log x) +
        ∫ t in Set.Ioi x, (Chebyshev.psi t - t) * mertensWeight t)) :=
    (hbd_zero.sub tendsto_const_nhds).add (intervalIntegral_tendsto_integral_Ioi x hint tendsto_id)
  have heq := tendsto_nhds_unique (htend_lhs.congr' (by
    filter_upwards [eventually_ge_atTop x] with R hR
    exact hfin R hR)) htend_rhs
  have hneg : -(Chebyshev.psi x - x) / (x * Real.log x) =
      -((Chebyshev.psi x - x) / (x * Real.log x)) := by ring
  linarith

/-! ### 3. Second Integration by Parts (Fubini) and Explicit Formula -/

private noncomputable def psi1Err (s : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..s, Chebyshev.psi t) - s ^ 2 / 2

private lemma integral_psi_sub_id_eq_psi1Err (x s : ℝ) :
    ∫ t in x..s, (Chebyshev.psi t - t) = psi1Err s - psi1Err x := by
  have hi_psi_0x := intervalIntegrable_psi 0 x
  have hi_psi_xs := intervalIntegrable_psi x s
  have hi_id : IntervalIntegrable (fun t : ℝ ↦ t) volume x s :=
    continuous_id.intervalIntegrable x s
  rw [intervalIntegral.integral_sub hi_psi_xs hi_id, integral_id]
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi_psi_0x hi_psi_xs
  simp only [psi1Err]
  linarith

private lemma integrableOn_psi1Err_mul_mertensWeightDeriv (hRH : RiemannHypothesis)
    {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun s : ℝ ↦ psi1Err s * mertensWeightDeriv s) (Set.Ioi x) := by
  obtain ⟨C, hCpos, hC⟩ := abs_psi1_sub_half_sq_le_of_rh hRH
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ psi1Err s * mertensWeightDeriv s)
      (volume.restrict (Set.Ioi x)) := by
    have hcont1 : Continuous psi1Err := continuous_psi1.sub ((continuous_pow 2).div_const 2)
    have hm2 : Measurable mertensWeightDeriv := by
      unfold mertensWeightDeriv
      exact (((measurable_const.mul (Real.measurable_log.pow_const 2)).add
        (measurable_const.mul Real.measurable_log)).add measurable_const).div
        ((measurable_id.pow_const 3).mul (Real.measurable_log.pow_const 3)) |>.neg
    exact (hcont1.measurable.mul hm2).aestronglyMeasurable
  have hint_dom : IntegrableOn
      (fun s : ℝ ↦ (16 * C / Real.log x) * s ^ (-(3 : ℝ) / 2)) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hx0).const_mul (16 * C / Real.log x)
  refine hint_dom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs2 : 2 ≤ s := hx.trans hs.le
  have hs0 : 0 < s := by linarith
  have hlogs : Real.log x ≤ Real.log s := Real.log_le_log hx0 hs.le
  rw [Real.norm_eq_abs, abs_mul]
  calc |psi1Err s| * |mertensWeightDeriv s|
      ≤ (C * s ^ ((3 : ℝ) / 2)) * (16 / (s ^ 3 * Real.log s)) :=
        mul_le_mul (hC s hs2) (abs_mertensWeightDeriv_le hs2) (abs_nonneg _) (by positivity)
    _ ≤ (C * s ^ ((3 : ℝ) / 2)) * (16 / (s ^ 3 * Real.log x)) := by gcongr
    _ = (16 * C / Real.log x) * s ^ (-(3 : ℝ) / 2) := by
        rw [show s ^ (3 : ℕ) = s ^ (3 : ℝ) by norm_cast,
          show (C * s ^ ((3 : ℝ) / 2)) * (16 / (s ^ (3 : ℝ) * Real.log x)) =
            (16 * C / Real.log x) * (s ^ ((3 : ℝ) / 2) / s ^ (3 : ℝ)) by ring,
          ← Real.rpow_sub hs0]
        norm_num

/-- Second integration by parts on `(x, ∞)` via Fubini on `[x, R]`, avoiding jump-point
differentiability of `ψ₁`. -/
private lemma integral_psi_sub_id_mul_mertensWeight_eq (hRH : RiemannHypothesis)
    {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, (Chebyshev.psi t - t) * mertensWeight t =
      -psi1Err x * mertensWeight x -
        ∫ s in Set.Ioi x, psi1Err s * mertensWeightDeriv s := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hint1 := integrableOn_psi_sub_id_mul_mertensWeight hRH hx
  have hint2 := integrableOn_psi1Err_mul_mertensWeightDeriv hRH hx
  have hfin : ∀ R : ℝ, x ≤ R →
      ∫ t in x..R, (Chebyshev.psi t - t) * mertensWeight t =
        psi1Err R * mertensWeight R - psi1Err x * mertensWeight x -
          ∫ s in x..R, psi1Err s * mertensWeightDeriv s := by
    intro R hR
    have hcont_wd : ContinuousOn mertensWeightDeriv (Set.Icc x R) := by
      intro s hs
      have hs0 : 0 < s := hx0.trans_le hs.1
      have hls : 0 < Real.log s := Real.log_pos (by linarith [hs.1])
      unfold mertensWeightDeriv
      have h1 : ContinuousAt (fun u : ℝ ↦ 2 * (Real.log u) ^ 2 + 3 * Real.log u + 2) s :=
        ((continuousAt_const.mul ((Real.continuousAt_log hs0.ne').pow 2)).add
          (continuousAt_const.mul (Real.continuousAt_log hs0.ne'))).add continuousAt_const
      have h2 : ContinuousAt (fun u : ℝ ↦ u ^ 3 * (Real.log u) ^ 3) s :=
        (continuousAt_id.pow 3).mul ((Real.continuousAt_log hs0.ne').pow 3)
      exact (h1.div h2 (mul_pos (pow_pos hs0 3) (pow_pos hls 3)).ne').neg.continuousWithinAt
    have hw_ftc : ∀ t ∈ Set.Icc x R,
        mertensWeight t = mertensWeight R - ∫ s in t..R, mertensWeightDeriv s := by
      intro t ht
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hasDerivAt_mertensWeight (by
          rw [Set.uIcc_of_le ht.2] at hs; linarith [ht.1, hs.1]))
        ((hcont_wd.mono (Set.Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
      linarith
    have hi_psi_id : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.psi t - t) volume x R :=
      (intervalIntegrable_psi x R).sub (continuous_id.intervalIntegrable x R)
    let f : ℝ → ℝ → ℝ := fun t s ↦
      if t < s then (Chebyshev.psi t - t) * mertensWeightDeriv s else 0
    have hf_int : Integrable (Function.uncurry f) ((volume.restrict (Set.Ioc x R)).prod
        (volume.restrict (Set.Ioc x R))) := by
      have hI1 : Integrable (fun t : ℝ ↦ Chebyshev.psi t - t) (volume.restrict (Set.Ioc x R)) :=
        hi_psi_id.1
      have hI2 : Integrable mertensWeightDeriv (volume.restrict (Set.Ioc x R)) :=
        (hcont_wd.intervalIntegrable_of_Icc hR).1
      have hprod : Integrable (fun p : ℝ × ℝ ↦ (Chebyshev.psi p.1 - p.1) * mertensWeightDeriv p.2)
          ((volume.restrict (Set.Ioc x R)).prod (volume.restrict (Set.Ioc x R))) :=
        hI1.mul_prod hI2
      have hmeas_lt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
        measurableSet_lt measurable_fst measurable_snd
      exact (hprod.indicator hmeas_lt).congr (Filter.Eventually.of_forall fun p ↦ by
        simp only [Set.indicator, Set.mem_ofPred_eq, Function.uncurry, f])
    have hfub := integral_integral_swap hf_int
    have hlhs_fub : (∫ t in Set.Ioc x R, ∫ s in Set.Ioc x R, f t s) =
        ∫ t in x..R, (Chebyshev.psi t - t) * (∫ s in t..R, mertensWeightDeriv s) := by
      rw [intervalIntegral.integral_of_le hR]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hts_eq : (∫ s in Set.Ioc x R, f t s) =
          (Chebyshev.psi t - t) * ∫ s in Set.Ioc t R, mertensWeightDeriv s := by
        rw [← integral_const_mul]
        have hsub : Set.Ioc t R ⊆ Set.Ioc x R := Set.Ioc_subset_Ioc_left ht.1.le
        have hres : (∫ s in Set.Ioc x R,
            (Set.Ioc t R).indicator (fun s ↦ (Chebyshev.psi t - t) * mertensWeightDeriv s) s) =
            ∫ s in Set.Ioc t R, (Chebyshev.psi t - t) * mertensWeightDeriv s := by
          rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
        rw [← hres]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        by_cases hlt : t < s
        · simp [f, hlt, hs.2]
        · simp [f, hlt]
      rw [hts_eq, intervalIntegral.integral_of_le ht.2]
    have hrhs_fub : (∫ s in Set.Ioc x R, ∫ t in Set.Ioc x R, f t s) =
        ∫ s in x..R, (psi1Err s - psi1Err x) * mertensWeightDeriv s := by
      rw [intervalIntegral.integral_of_le hR]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hst_eq : (∫ t in Set.Ioc x R, f t s) =
          (∫ t in Set.Ioo x s, (Chebyshev.psi t - t)) * mertensWeightDeriv s := by
        rw [← integral_mul_const]
        have hsub : Set.Ioo x s ⊆ Set.Ioc x R := fun t ht ↦ ⟨ht.1, ht.2.le.trans hs.2⟩
        have hres : (∫ t in Set.Ioc x R,
            (Set.Ioo x s).indicator (fun t ↦ (Chebyshev.psi t - t) * mertensWeightDeriv s) t) =
            ∫ t in Set.Ioo x s, (Chebyshev.psi t - t) * mertensWeightDeriv s := by
          rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
        rw [← hres]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        by_cases hlt : t < s
        · simp [f, hlt, ht.1]
        · simp [f, hlt]
      have hIoo_Ioc : (∫ t in Set.Ioo x s, (Chebyshev.psi t - t)) =
          ∫ t in Set.Ioc x s, (Chebyshev.psi t - t) :=
        setIntegral_congr_set Ioo_ae_eq_Ioc
      rw [hst_eq, hIoo_Ioc, ← intervalIntegral.integral_of_le hs.1.le,
        integral_psi_sub_id_eq_psi1Err]
    have hswap : (∫ t in x..R, (Chebyshev.psi t - t) * (∫ s in t..R, mertensWeightDeriv s)) =
        ∫ s in x..R, (psi1Err s - psi1Err x) * mertensWeightDeriv s := by
      rw [← hlhs_fub, ← hrhs_fub]; exact hfub
    have hrew : ∫ t in x..R, (Chebyshev.psi t - t) * mertensWeight t =
        (∫ t in x..R, (Chebyshev.psi t - t) * mertensWeight R) -
          ∫ t in x..R, (Chebyshev.psi t - t) * (∫ s in t..R, mertensWeightDeriv s) := by
      have hi_full : IntervalIntegrable (fun t : ℝ ↦ (Chebyshev.psi t - t) * mertensWeight t)
          volume x R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
          (hint1.mono_set Set.Ioc_subset_Ioi_self)
      have hi_const : IntervalIntegrable (fun t : ℝ ↦ (Chebyshev.psi t - t) * mertensWeight R)
          volume x R := hi_psi_id.mul_const _
      have hi_inner : IntervalIntegrable
          (fun t : ℝ ↦ (Chebyshev.psi t - t) * (∫ s in t..R, mertensWeightDeriv s)) volume x R := by
        refine (hi_const.sub hi_full).congr fun t ht ↦ ?_
        rw [Set.uIoc_of_le hR] at ht
        have hw := hw_ftc t (Set.Ioc_subset_Icc_self ht)
        rw [hw]; ring
      rw [← intervalIntegral.integral_sub hi_const hi_inner]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hR] at ht
      rw [hw_ftc t ht]; ring
    have hi_U : IntervalIntegrable (fun s : ℝ ↦ psi1Err s * mertensWeightDeriv s) volume x R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hint2.mono_set Set.Ioc_subset_Ioi_self)
    have hi_Ux : IntervalIntegrable (fun s : ℝ ↦ psi1Err x * mertensWeightDeriv s) volume x R :=
      (hcont_wd.intervalIntegrable_of_Icc hR).const_mul _
    have hsplit_rhs : ∫ s in x..R, (psi1Err s - psi1Err x) * mertensWeightDeriv s =
        (∫ s in x..R, psi1Err s * mertensWeightDeriv s) -
          psi1Err x * (mertensWeight R - mertensWeight x) := by
      rw [show (∫ s in x..R, (psi1Err s - psi1Err x) * mertensWeightDeriv s) =
            (∫ s in x..R, psi1Err s * mertensWeightDeriv s) -
              ∫ s in x..R, psi1Err x * mertensWeightDeriv s by
          rw [← intervalIntegral.integral_sub hi_U hi_Ux]
          exact intervalIntegral.integral_congr fun s _ ↦ by ring]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hasDerivAt_mertensWeight (by rw [Set.uIcc_of_le hR] at hs; linarith [hs.1]))
          (hcont_wd.intervalIntegrable_of_Icc hR)]
    rw [hrew, hswap, hsplit_rhs, intervalIntegral.integral_mul_const,
      integral_psi_sub_id_eq_psi1Err]
    ring
  have hUR_zero : Tendsto (fun R : ℝ ↦ psi1Err R * mertensWeight R) atTop (𝓝 0) := by
    obtain ⟨C, hCpos, hC⟩ := abs_psi1_sub_half_sq_le_of_rh hRH
    have hdom : Tendsto (fun R : ℝ ↦ (3 * C / Real.log x) * R ^ (-((1 : ℝ) / 2)))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (3 * C / Real.log x)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop x] with R hR
    have hR2 : 2 ≤ R := hx.trans hR
    have hR0 : 0 < R := by linarith
    have hlogR : Real.log x ≤ Real.log R := Real.log_le_log hx0 hR
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mertensWeight_pos hR2)]
    calc |psi1Err R| * mertensWeight R
        ≤ (C * R ^ ((3 : ℝ) / 2)) * (3 / (R ^ 2 * Real.log R)) :=
          mul_le_mul (hC R hR2) (mertensWeight_le hR2) (mertensWeight_pos hR2).le (by positivity)
      _ ≤ (C * R ^ ((3 : ℝ) / 2)) * (3 / (R ^ 2 * Real.log x)) := by gcongr
      _ = (3 * C / Real.log x) * R ^ (-((1 : ℝ) / 2)) := by
          rw [show R ^ (2 : ℕ) = R ^ (2 : ℝ) by norm_cast,
            show (C * R ^ ((3 : ℝ) / 2)) * (3 / (R ^ (2 : ℝ) * Real.log x)) =
              (3 * C / Real.log x) * (R ^ ((3 : ℝ) / 2) / R ^ (2 : ℝ)) by ring,
            ← Real.rpow_sub hR0]
          norm_num
  have htend_lhs := intervalIntegral_tendsto_integral_Ioi x hint1 tendsto_id
  have htend_rhs : Tendsto (fun R : ℝ ↦
      psi1Err R * mertensWeight R - psi1Err x * mertensWeight x -
        ∫ s in x..R, psi1Err s * mertensWeightDeriv s) atTop
      (𝓝 (0 - psi1Err x * mertensWeight x -
        ∫ s in Set.Ioi x, psi1Err s * mertensWeightDeriv s)) :=
    (hUR_zero.sub tendsto_const_nhds).sub
      (intervalIntegral_tendsto_integral_Ioi x hint2 tendsto_id)
  have heq := tendsto_nhds_unique (htend_lhs.congr' (by
    filter_upwards [eventually_ge_atTop x] with R hR
    exact hfin R hR)) htend_rhs
  linarith

/-- Evaluating `zetaZeroVal` at `zetaZeroConj.symm i` yields `conj (zetaZeroVal i)`. -/
private lemma zetaZeroVal_zetaZeroConj_symm (i : Complex.ZetaZeroIdx) :
    Complex.zetaZeroVal (Complex.zetaZeroConj.symm i) = starRingEnd ℂ (Complex.zetaZeroVal i) := by
  have h := Complex.zetaZeroVal_zetaZeroConj (Complex.zetaZeroConj.symm i)
  rw [Equiv.apply_symm_apply] at h
  have hc := congrArg (starRingEnd ℂ) h
  simpa using hc.symm

/-- Equivalence pairing `Complex.ZetaZeroIdx` with two copies of `Complex.UpperHalfZetaZeroIdx`. -/
private noncomputable def zetaZeroIdxEquivUpperHalfSum :
    Complex.UpperHalfZetaZeroIdx ⊕ Complex.UpperHalfZetaZeroIdx ≃ Complex.ZetaZeroIdx where
  toFun := Sum.elim Subtype.val (fun u ↦ Complex.zetaZeroConj u.val)
  invFun := fun i ↦
    if h : 0 < (Complex.zetaZeroVal i).im then Sum.inl ⟨i, h⟩
    else Sum.inr ⟨Complex.zetaZeroConj.symm i, by
      rw [zetaZeroVal_zetaZeroConj_symm, Complex.conj_im]
      have hne := (Complex.zetaZeroVal_mem_criticalStrip i).2.2
      have hle : (Complex.zetaZeroVal i).im ≤ 0 := not_lt.mp h
      linarith [lt_of_le_of_ne hle hne]⟩
  left_inv := fun s ↦ by
    rcases s with u | u
    · simp [u.property]
    · have hneg : ¬ 0 < (Complex.zetaZeroVal (Complex.zetaZeroConj u.val)).im := by
        rw [Complex.zetaZeroVal_zetaZeroConj, Complex.conj_im]
        linarith [u.property]
      dsimp only [Sum.elim_inr]
      rw [dite_eq_right hneg]
      congr 1
      exact Subtype.ext (Equiv.symm_apply_apply Complex.zetaZeroConj u.val)
  right_inv := fun i ↦ by
    by_cases h : 0 < (Complex.zetaZeroVal i).im
    · simp [h]
    · dsimp only
      rw [dite_eq_right h, Sum.elim_inr]
      exact Equiv.apply_symm_apply Complex.zetaZeroConj i

/-- Pairing a summable sum over `Complex.ZetaZeroIdx` into upper-half zeros and their
conjugates. -/
private lemma tsum_zetaZeroIdx_eq_tsum_upperHalf {f : Complex.ZetaZeroIdx → ℂ} (hf : Summable f) :
    ∑' i : Complex.ZetaZeroIdx, f i =
      ∑' u : Complex.UpperHalfZetaZeroIdx, (f u.val + f (Complex.zetaZeroConj u.val)) := by
  rw [← zetaZeroIdxEquivUpperHalfSum.tsum_eq]
  have hf1 : Summable (fun u : Complex.UpperHalfZetaZeroIdx ↦ f u.val) :=
    hf.comp_injective Subtype.val_injective
  have hf2 : Summable (fun u : Complex.UpperHalfZetaZeroIdx ↦ f (Complex.zetaZeroConj u.val)) :=
    hf.comp_injective (Complex.zetaZeroConj.injective.comp Subtype.val_injective)
  have hsum := Summable.tsum_sum (f := f ∘ zetaZeroIdxEquivUpperHalfSum) hf1 hf2
  simpa [zetaZeroIdxEquivUpperHalfSum] using hsum.trans (hf1.tsum_add hf2).symm

/-- Under `RiemannHypothesis`, the conditional Mertens asymptotic formula for the weighted
von Mangoldt sum holds uniformly for all `x ≥ 2`. -/
theorem mertens_vonMangoldt_rh_asymptotic (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(Real.eulerMascheroniConstant + Real.log (Real.log x) -
          ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n)) -
        (-(Chebyshev.psi x - x) / (x * Real.log x) -
          Complex.zetaZeroOscSum (Real.log x) / (Real.sqrt x * Real.log x))| ≤
        C / (Real.sqrt x * (Real.log x) ^ 2) := by
  let S : ℝ := ∑' i : Complex.ZetaZeroIdx, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹
  have hS_summ : Summable (fun i : Complex.ZetaZeroIdx ↦ (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) :=
    Complex.summable_zetaZeroVal_inv_norm_sq
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  let C_R : ℝ := Real.log (2 * Real.pi) + |(logDeriv riemannZeta (-1)).re| + 1
  have hC_R_pos : 0 < C_R := by
    have : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
    positivity
  let C : ℝ := 23 * S + 38 * C_R + 1
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_ge : (1 : ℝ) / 2 ≤ Real.log x :=
    log_two_ge_half.trans (Real.log_le_log (by norm_num) hx)
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  rw [mertens_vonMangoldt_eq_integral_Ioi hRH hx,
    integral_psi_sub_id_mul_mertensWeight_eq hRH hx]
  have hcancel :
      (-(Chebyshev.psi x - x) / (x * Real.log x) +
        (-psi1Err x * mertensWeight x - ∫ s in Set.Ioi x, psi1Err s * mertensWeightDeriv s)) -
      (-(Chebyshev.psi x - x) / (x * Real.log x) -
        Complex.zetaZeroOscSum (Real.log x) / (Real.sqrt x * Real.log x)) =
      (-psi1Err x * mertensWeight x - ∫ s in Set.Ioi x, psi1Err s * mertensWeightDeriv s) +
        Complex.zetaZeroOscSum (Real.log x) / (Real.sqrt x * Real.log x) := by ring
  rw [hcancel]
  let Z : ℝ → ℝ := fun s ↦
    (∑' i : Complex.ZetaZeroIdx,
      ((s : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
        (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re
  let R_U : ℝ → ℝ := fun s ↦
    -s * Real.log (2 * Real.pi) + (logDeriv riemannZeta (-1)).re -
      (1 / 2 * Real.log ((s + 1) / (s - 1)) + s / 2 * Real.log (1 - s⁻¹ ^ 2))
  have hU_eq : ∀ s : ℝ, 2 ≤ s → psi1Err s = -Z s + R_U s := fun s hs ↦ by
    simp only [psi1Err, Z, R_U]
    rw [chebyshev_psi1_explicit_formula (by linarith : 1 < s)]
    ring
  have hZ_bd : ∀ s : ℝ, 2 ≤ s → |Z s| ≤ S * s ^ ((3 : ℝ) / 2) := fun s hs ↦ by
    have hs0 : 0 < s := by linarith
    have hnorm := norm_tsum_le_tsum_norm (summable_psi1_zeroTerm hs0).norm
    have hterm : ∀ i : Complex.ZetaZeroIdx,
        ‖((s : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))‖ ≤
        (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ * s ^ ((3 : ℝ) / 2) := fun i ↦ by
      have hre : (Complex.zetaZeroVal i).re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH i
      have hρ_pos : 0 < ‖Complex.zetaZeroVal i‖ :=
        norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i)
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs0,
        show (Complex.zetaZeroVal i + 1).re = 3 / 2 by simp [hre]; norm_num,
        div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs0.le _)
      refine inv_anti₀ (pow_pos hρ_pos 2) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (norm_zetaZeroVal_le_norm_add_one i) hρ_pos.le
    calc |Z s| ≤ ‖∑' i : Complex.ZetaZeroIdx,
            ((s : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))‖ := Complex.abs_re_le_norm _
      _ ≤ ∑' i : Complex.ZetaZeroIdx,
            ‖((s : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))‖ := hnorm
      _ ≤ ∑' i : Complex.ZetaZeroIdx,
            (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ * s ^ ((3 : ℝ) / 2) :=
          (summable_psi1_zeroTerm hs0).norm.tsum_le_tsum hterm (hS_summ.mul_right _)
      _ = S * s ^ ((3 : ℝ) / 2) := tsum_mul_right
  have hRU_bd : ∀ s : ℝ, 2 ≤ s → |R_U s| ≤ C_R * s := fun s hs ↦ by
    have hs0 : 0 < s := by linarith
    have hlog2pi : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
    have htriv := abs_trivialZeroTerm_le hs
    have htriv_le : 2 / s ≤ s := by rw [div_le_iff₀ hs0]; nlinarith
    have hconst_le : |(logDeriv riemannZeta (-1)).re| ≤ |(logDeriv riemannZeta (-1)).re| * s :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    simp only [R_U]
    calc |-s * Real.log (2 * Real.pi) + (logDeriv riemannZeta (-1)).re -
            (1 / 2 * Real.log ((s + 1) / (s - 1)) + s / 2 * Real.log (1 - s⁻¹ ^ 2))|
        ≤ |-s * Real.log (2 * Real.pi) + (logDeriv riemannZeta (-1)).re| +
            |1 / 2 * Real.log ((s + 1) / (s - 1)) + s / 2 * Real.log (1 - s⁻¹ ^ 2)| :=
          abs_sub _ _
      _ ≤ (|-s * Real.log (2 * Real.pi)| + |(logDeriv riemannZeta (-1)).re|) + 2 / s :=
          add_le_add (abs_add_le _ _) htriv
      _ = s * Real.log (2 * Real.pi) + |(logDeriv riemannZeta (-1)).re| + 2 / s := by
          rw [abs_mul, abs_neg, abs_of_pos hs0, abs_of_pos hlog2pi]
      _ ≤ C_R * s := by simp only [C_R]; nlinarith
  have hRU_cont : ContinuousOn R_U (Set.Ioi x) := by
    intro s hs
    have hs1 : 1 < s := by linarith [hs.out]
    have hs0 : 0 < s := by linarith
    have hs_sub : 0 < s - 1 := by linarith
    have hinv_nn : 0 ≤ s⁻¹ := by positivity
    have h1m : 0 < 1 - s⁻¹ ^ 2 := by
      have hinv_le : s⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hs0 (by norm_num)]; linarith [hs.out]
      nlinarith
    unfold R_U
    have h1 : ContinuousAt (fun u : ℝ ↦ -u * Real.log (2 * Real.pi) +
        (logDeriv riemannZeta (-1)).re) s :=
      (continuousAt_id.neg.mul continuousAt_const).add continuousAt_const
    have h2 : ContinuousAt (fun u : ℝ ↦ 1 / 2 * Real.log ((u + 1) / (u - 1))) s := by
      have hrat : ContinuousAt (fun u : ℝ ↦ (u + 1) / (u - 1)) s :=
        (continuousAt_id.add continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) hs_sub.ne'
      have hrat_pos : 0 < (s + 1) / (s - 1) := div_pos (by linarith) hs_sub
      exact continuousAt_const.mul
        (ContinuousAt.comp (f := fun u : ℝ ↦ (u + 1) / (u - 1))
          (Real.continuousAt_log hrat_pos.ne') hrat)
    have h3 : ContinuousAt (fun u : ℝ ↦ u / 2 * Real.log (1 - u⁻¹ ^ 2)) s := by
      have harg : ContinuousAt (fun u : ℝ ↦ 1 - u⁻¹ ^ 2) s :=
        continuousAt_const.sub ((continuousAt_id.inv₀ hs0.ne').pow 2)
      exact (continuousAt_id.div_const 2).mul
        (ContinuousAt.comp (f := fun u : ℝ ↦ 1 - u⁻¹ ^ 2)
          (Real.continuousAt_log h1m.ne') harg)
    exact (h1.sub (h2.add h3)).continuousWithinAt
  have hZ_meas : AEStronglyMeasurable Z (volume.restrict (Set.Ioi x)) := by
    have hU_meas : AEStronglyMeasurable psi1Err (volume.restrict (Set.Ioi x)) :=
      (continuous_psi1.sub ((continuous_pow 2).div_const 2)).measurable.aestronglyMeasurable
    have hRU_meas : AEStronglyMeasurable R_U (volume.restrict (Set.Ioi x)) :=
      hRU_cont.aestronglyMeasurable measurableSet_Ioi
    refine (hRU_meas.sub hU_meas).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [Pi.sub_apply]
    linarith [hU_eq s (hx.trans hs.le)]
  have hint_rpow32 : IntegrableOn (fun s : ℝ ↦ s ^ (-(3 : ℝ) / 2)) (Set.Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hx0
  have hint_rpow2 : IntegrableOn (fun s : ℝ ↦ s ^ (-(2 : ℝ))) (Set.Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hx0
  have hint_Z_main : IntegrableOn (fun s : ℝ ↦ Z s * (2 / (s ^ 3 * Real.log s))) (Set.Ioi x) := by
    have hm : Measurable (fun s : ℝ ↦ 2 / (s ^ 3 * Real.log s)) :=
      measurable_const.div ((measurable_id.pow_const 3).mul Real.measurable_log)
    refine (hint_rpow32.const_mul (2 * S / Real.log x)).mono'
      (hZ_meas.mul hm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs2 : 2 ≤ s := hx.trans hs.le
    have hs0 : 0 < s := by linarith
    have hlogs : Real.log x ≤ Real.log s := Real.log_le_log hx0 hs.le
    have hlogs_pos : 0 < Real.log s := hlogx.trans_le hlogs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 / (s ^ 3 * Real.log s))]
    calc |Z s| * (2 / (s ^ 3 * Real.log s))
        ≤ (S * s ^ ((3 : ℝ) / 2)) * (2 / (s ^ 3 * Real.log x)) := by
          refine mul_le_mul (hZ_bd s hs2) ?_ (by positivity) (by positivity)
          gcongr
      _ = (2 * S / Real.log x) * s ^ (-(3 : ℝ) / 2) := by
          rw [show s ^ (3 : ℕ) = s ^ (3 : ℝ) by norm_cast,
            show (S * s ^ ((3 : ℝ) / 2)) * (2 / (s ^ (3 : ℝ) * Real.log x)) =
              (2 * S / Real.log x) * (s ^ ((3 : ℝ) / 2) / s ^ (3 : ℝ)) by ring,
            ← Real.rpow_sub hs0]
          norm_num
  have hint_Z_rem : IntegrableOn
      (fun s : ℝ ↦ Z s * ((3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3))) (Set.Ioi x) := by
    have hm : Measurable (fun s : ℝ ↦ (3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3)) :=
      ((measurable_const.mul Real.measurable_log).add measurable_const).div
        ((measurable_id.pow_const 3).mul (Real.measurable_log.pow_const 3))
    refine (hint_rpow32.const_mul (7 * S / (Real.log x) ^ 2)).mono'
      (hZ_meas.mul hm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs2 : 2 ≤ s := hx.trans hs.le
    have hs0 : 0 < s := by linarith
    have hlogs : Real.log x ≤ Real.log s := Real.log_le_log hx0 hs.le
    have hlogs_ge : (1 : ℝ) / 2 ≤ Real.log s := hlogx_ge.trans hlogs
    have hlogs_pos : 0 < Real.log s := hlogx.trans_le hlogs
    have hpos : 0 < (3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    have h32 : (3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3) ≤
        7 / (s ^ 3 * (Real.log s) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 3 * Real.log s + 2 ≤ 7 * Real.log s := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos (pow_pos hs0 3) (pow_pos hlogs_pos 2)).le
      linarith
    calc |Z s| * ((3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3))
        ≤ (S * s ^ ((3 : ℝ) / 2)) * (7 / (s ^ 3 * (Real.log x) ^ 2)) := by
          refine mul_le_mul (hZ_bd s hs2) (h32.trans ?_) hpos.le (by positivity)
          gcongr
      _ = (7 * S / (Real.log x) ^ 2) * s ^ (-(3 : ℝ) / 2) := by
          rw [show s ^ (3 : ℕ) = s ^ (3 : ℝ) by norm_cast,
            show (S * s ^ ((3 : ℝ) / 2)) * (7 / (s ^ (3 : ℝ) * (Real.log x) ^ 2)) =
              (7 * S / (Real.log x) ^ 2) * (s ^ ((3 : ℝ) / 2) / s ^ (3 : ℝ)) by ring,
            ← Real.rpow_sub hs0]
          norm_num
  have hint_RU : IntegrableOn (fun s : ℝ ↦ R_U s * mertensWeightDeriv s) (Set.Ioi x) := by
    have hm : Measurable mertensWeightDeriv := by
      unfold mertensWeightDeriv
      exact (((measurable_const.mul (Real.measurable_log.pow_const 2)).add
        (measurable_const.mul Real.measurable_log)).add measurable_const).div
        ((measurable_id.pow_const 3).mul (Real.measurable_log.pow_const 3)) |>.neg
    refine (hint_rpow2.const_mul (16 * C_R / Real.log x)).mono'
      ((hRU_cont.aestronglyMeasurable measurableSet_Ioi).mul hm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs2 : 2 ≤ s := hx.trans hs.le
    have hs0 : 0 < s := by linarith
    have hlogs : Real.log x ≤ Real.log s := Real.log_le_log hx0 hs.le
    rw [Real.norm_eq_abs, abs_mul]
    calc |R_U s| * |mertensWeightDeriv s|
        ≤ (C_R * s) * (16 / (s ^ 3 * Real.log x)) := by
          refine mul_le_mul (hRU_bd s hs2) ((abs_mertensWeightDeriv_le hs2).trans ?_)
            (abs_nonneg _) (by positivity)
          gcongr
      _ = (16 * C_R / Real.log x) * s ^ (-(2 : ℝ)) := by
          rw [show s ^ (-(2 : ℝ)) = (s ^ (2 : ℕ))⁻¹ by
              rw [Real.rpow_neg hs0.le]; norm_cast]
          field_simp [hs0.ne', hlogx.ne']
  have hint_split : ∫ s in Set.Ioi x, psi1Err s * mertensWeightDeriv s =
      (∫ s in Set.Ioi x, Z s * (2 / (s ^ 3 * Real.log s))) +
      (∫ s in Set.Ioi x, Z s * ((3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3))) +
      (∫ s in Set.Ioi x, R_U s * mertensWeightDeriv s) := by
    have h12 : IntegrableOn (fun s : ℝ ↦ Z s * (2 / (s ^ 3 * Real.log s)) +
        Z s * ((3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3))) (Set.Ioi x) :=
      hint_Z_main.add hint_Z_rem
    have hsum123 : (∫ s in Set.Ioi x, Z s * (2 / (s ^ 3 * Real.log s))) +
        (∫ s in Set.Ioi x, Z s * ((3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3))) +
        (∫ s in Set.Ioi x, R_U s * mertensWeightDeriv s) =
        ∫ s in Set.Ioi x, ((Z s * (2 / (s ^ 3 * Real.log s)) +
          Z s * ((3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3))) +
          R_U s * mertensWeightDeriv s) := by
      rw [← integral_add hint_Z_main hint_Z_rem, ← integral_add h12 hint_RU]
    rw [hsum123]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs2 : 2 ≤ s := hx.trans hs.le
    have hs0 : 0 < s := by linarith
    have hlogs : 0 < Real.log s := Real.log_pos (by linarith)
    rw [hU_eq s hs2]
    simp only [mertensWeightDeriv]
    field_simp [hs0.ne', hlogs.ne']
    ring
  -- Interchange `∫_{Ioi x}` and `∑'_{i : ZetaZeroIdx}` for the main Z-integral
  let termZ : Complex.ZetaZeroIdx → ℝ → ℂ := fun i s ↦
    2 * (((s : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
      (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))) /
      ((s : ℂ) ^ 3 * (Real.log s : ℂ))
  have htermZ_eq : ∀ i : Complex.ZetaZeroIdx, ∀ s : ℝ, 0 < s →
      termZ i s = (2 / (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))) *
        ((s : ℂ) ^ (Complex.zetaZeroVal i - 2) / (Real.log s : ℂ)) := fun i s hs0 ↦ by
    have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    have hpow : (s : ℂ) ^ (Complex.zetaZeroVal i + 1) / (s : ℂ) ^ (3 : ℕ) =
        (s : ℂ) ^ (Complex.zetaZeroVal i - 2) := by
      rw [show (s : ℂ) ^ (3 : ℕ) = (s : ℂ) ^ (3 : ℂ) by norm_cast,
        ← Complex.cpow_sub _ _ hs_c]
      congr 1; ring
    simp only [termZ]
    calc 2 * ((s : ℂ) ^ (Complex.zetaZeroVal i + 1) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))) /
            ((s : ℂ) ^ 3 * (Real.log s : ℂ))
        = (2 / (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))) *
            (((s : ℂ) ^ (Complex.zetaZeroVal i + 1) / (s : ℂ) ^ 3) / (Real.log s : ℂ)) := by ring
      _ = _ := by rw [hpow]
  have htermZ_int : ∀ i : Complex.ZetaZeroIdx, IntegrableOn (termZ i) (Set.Ioi x) := fun i ↦ by
    have hre := Complex.zetaZeroVal_re_eq_half_of_rh hRH i
    have hi : IntegrableOn (fun s : ℝ ↦
        (2 / (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))) *
          ((s : ℂ) ^ (Complex.zetaZeroVal i - 2) / (Real.log s : ℂ))) (Set.Ioi x) :=
      (integral_Ioi_cpow_div_log_ibp hre hx).1.const_mul _
    exact hi.congr_fun (fun s hs ↦ (htermZ_eq i s (hx0.trans hs)).symm) measurableSet_Ioi
  have htermZ_norm_le : ∀ i : Complex.ZetaZeroIdx,
      ∫ s in Set.Ioi x, ‖termZ i s‖ ≤
        (4 / (Real.sqrt x * Real.log x)) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := fun i ↦ by
    have hre := Complex.zetaZeroVal_re_eq_half_of_rh hRH i
    have hρ_pos : 0 < ‖Complex.zetaZeroVal i‖ :=
      norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i)
    calc ∫ s in Set.Ioi x, ‖termZ i s‖
        ≤ ∫ s in Set.Ioi x, (2 / (‖Complex.zetaZeroVal i‖ ^ 2 * Real.log x)) *
            s ^ (-(3 : ℝ) / 2) := by
          refine setIntegral_mono_on (htermZ_int i).norm (hint_rpow32.const_mul _)
            measurableSet_Ioi fun s hs ↦ ?_
          have hs0 : 0 < s := hx0.trans hs
          have hlogs : Real.log x ≤ Real.log s := Real.log_le_log hx0 hs.le
          have hlogs_pos : 0 < Real.log s := hlogx.trans_le hlogs
          rw [htermZ_eq i s hs0, norm_mul, norm_div, norm_div, norm_mul,
            Complex.norm_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos hs0,
            show (Complex.zetaZeroVal i - 2).re = -(3 : ℝ) / 2 by simp [hre]; norm_num,
            Complex.norm_real, Real.norm_of_nonneg hlogs_pos.le]
          have hden_le : ‖Complex.zetaZeroVal i‖ ^ 2 ≤
              ‖Complex.zetaZeroVal i‖ * ‖Complex.zetaZeroVal i + 1‖ := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (norm_zetaZeroVal_le_norm_add_one i) hρ_pos.le
          have h1 : 2 / (‖Complex.zetaZeroVal i‖ * ‖Complex.zetaZeroVal i + 1‖) ≤
              2 / ‖Complex.zetaZeroVal i‖ ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (pow_pos hρ_pos 2) hden_le
          have h2 : s ^ (-(3 : ℝ) / 2) / Real.log s ≤ s ^ (-(3 : ℝ) / 2) / Real.log x :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hs0.le _) hlogx hlogs
          calc 2 / (‖Complex.zetaZeroVal i‖ * ‖Complex.zetaZeroVal i + 1‖) *
                (s ^ (-(3 : ℝ) / 2) / Real.log s)
              ≤ (2 / ‖Complex.zetaZeroVal i‖ ^ 2) * (s ^ (-(3 : ℝ) / 2) / Real.log x) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = _ := by ring
      _ = (4 / (Real.sqrt x * Real.log x)) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
          rw [integral_const_mul, integral_Ioi_rpow_neg_three_halves hx0]
          field_simp [hρ_pos.ne', hsqx.ne', hlogx.ne']
          ring
  have hsumm2 : Summable (fun i : Complex.ZetaZeroIdx ↦ ∫ s in Set.Ioi x, termZ i s) := by
    refine Summable.of_norm_bounded (g := fun i : Complex.ZetaZeroIdx ↦
        (4 / (Real.sqrt x * Real.log x)) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹)
      (hS_summ.mul_left _) fun i ↦ (norm_integral_le_integral_norm _).trans (htermZ_norm_le i)
  have htsum_int_eq : (∫ s in Set.Ioi x, Z s * (2 / (s ^ 3 * Real.log s))) =
      (∑' i : Complex.ZetaZeroIdx, ∫ s in Set.Ioi x, termZ i s).re := by
    have hZ_eq_tsum : ∀ s ∈ Set.Ioi x,
        (Z s * (2 / (s ^ 3 * Real.log s)) : ℝ) = ∑' i : Complex.ZetaZeroIdx, (termZ i s).re := by
      intro s hs
      have hs0 : 0 < s := hx0.trans hs
      have hsumm_s : Summable (fun i : Complex.ZetaZeroIdx ↦ termZ i s) := by
        have h := (summable_psi1_zeroTerm hs0).mul_right (((2 / (s ^ 3 * Real.log s) : ℝ) : ℂ))
        refine h.congr fun i ↦ ?_
        simp only [termZ]; push_cast; ring
      have htsum_mul : (∑' i : Complex.ZetaZeroIdx, termZ i s) =
          (∑' i : Complex.ZetaZeroIdx,
            ((s : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))) *
            ((2 / (s ^ 3 * Real.log s) : ℝ) : ℂ) := by
        rw [← tsum_mul_right]
        congr 1; ext i
        simp only [termZ]; push_cast; ring
      have hmap := Complex.reCLM.map_tsum hsumm_s
      simp only [Complex.reCLM_apply] at hmap
      rw [← hmap, htsum_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hZ_eq_tsum]
    let eCount : ℕ ⊕ ℕ ≃ Complex.ZetaZeroIdx :=
      (Equiv.sumCongr Complex.upperHalfZetaZeroEquivNat Complex.upperHalfZetaZeroEquivNat).trans
        zetaZeroIdxEquivUpperHalfSum
    have hre_int : ∀ j : ℕ ⊕ ℕ,
        IntegrableOn (fun s : ℝ ↦ (termZ (eCount j) s).re) (Set.Ioi x) := fun j ↦
      Complex.reCLM.integrable_comp (htermZ_int (eCount j))
    have hre_summ : Summable (fun j : ℕ ⊕ ℕ ↦
        ∫ s in Set.Ioi x, ‖(termZ (eCount j) s).re‖) := by
      have hS_e : Summable (fun j : ℕ ⊕ ℕ ↦
          (4 / (Real.sqrt x * Real.log x)) * (‖Complex.zetaZeroVal (eCount j)‖ ^ 2)⁻¹) :=
        (hS_summ.mul_left _).comp_injective eCount.injective
      refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) hS_e
      calc ∫ s in Set.Ioi x, ‖(termZ (eCount j) s).re‖
          ≤ ∫ s in Set.Ioi x, ‖termZ (eCount j) s‖ :=
            setIntegral_mono_on (hre_int j).norm (htermZ_int (eCount j)).norm measurableSet_Ioi
              fun s _ ↦ Complex.abs_re_le_norm (termZ (eCount j) s)
        _ ≤ _ := htermZ_norm_le (eCount j)
    have htsum_congr : ∀ s : ℝ,
        (∑' i : Complex.ZetaZeroIdx, (termZ i s).re) = ∑' j : ℕ ⊕ ℕ, (termZ (eCount j) s).re :=
      fun s ↦ (eCount.tsum_eq (fun i ↦ (termZ i s).re)).symm
    simp_rw [htsum_congr]
    rw [← integral_tsum_of_summable_integral_norm hre_int hre_summ]
    have hre_comm : ∀ j : ℕ ⊕ ℕ,
        ∫ s in Set.Ioi x, (termZ (eCount j) s).re = (∫ s in Set.Ioi x, termZ (eCount j) s).re :=
      fun j ↦ Complex.reCLM.integral_comp_comm (htermZ_int (eCount j))
    simp_rw [hre_comm]
    rw [eCount.tsum_eq (fun i ↦ (∫ s in Set.Ioi x, termZ i s).re)]
    exact (Complex.reCLM.map_tsum hsumm2).symm
  -- Combine boundary `+Z(x)/(x^2 log x)` and integral `-∫ Z(s) * 2/(s^3 log s)` zero-by-zero
  have hmain_comb :
      |Z x / (x ^ 2 * Real.log x) - (∫ s in Set.Ioi x, Z s * (2 / (s ^ 3 * Real.log s))) +
        Complex.zetaZeroOscSum (Real.log x) / (Real.sqrt x * Real.log x)| ≤
      (8 * S) / (Real.sqrt x * (Real.log x) ^ 2) := by
    rw [htsum_int_eq]
    have hZ_div : Z x / (x ^ 2 * Real.log x) =
        (∑' i : Complex.ZetaZeroIdx,
          ((x : ℂ) ^ (Complex.zetaZeroVal i - 1)) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1) * (Real.log x : ℂ))).re := by
      have hmul : (∑' i : Complex.ZetaZeroIdx,
          ((x : ℂ) ^ (Complex.zetaZeroVal i - 1)) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1) * (Real.log x : ℂ))) =
          (∑' i : Complex.ZetaZeroIdx,
            ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))) *
            (((x ^ 2 * Real.log x)⁻¹ : ℝ) : ℂ) := by
        rw [← tsum_mul_right]
        congr 1; ext i
        have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
        have hlogx_c : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogx.ne'
        have hρ0 : Complex.zetaZeroVal i ≠ 0 := Complex.zetaZeroVal_ne_zero i
        have hρ1 : Complex.zetaZeroVal i + 1 ≠ 0 := zetaZeroVal_add_one_ne_zero i
        have hpow : (x : ℂ) ^ (Complex.zetaZeroVal i + 1) / (x : ℂ) ^ (2 : ℕ) =
            (x : ℂ) ^ (Complex.zetaZeroVal i - 1) := by
          rw [show (x : ℂ) ^ (2 : ℕ) = (x : ℂ) ^ (2 : ℂ) by norm_cast,
            ← Complex.cpow_sub _ _ hx_c]
          congr 1; ring
        push_cast
        rw [← hpow]
        field_simp [hx_c, hlogx_c, hρ0, hρ1]
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        div_eq_mul_inv]
    have hosc_eq : Complex.zetaZeroOscSum (Real.log x) / (Real.sqrt x * Real.log x) =
        (∑' i : Complex.ZetaZeroIdx,
          ((x : ℂ) ^ (Complex.zetaZeroVal i - 1)) /
            (Complex.zetaZeroVal i * (1 - Complex.zetaZeroVal i) * (Real.log x : ℂ))).re := by
      have hS1 := Complex.sqrt_mul_tsum_S1_eq_zetaZeroOscSum_of_rh hRH hx0
      have hsumm_S1 : Summable (fun i : Complex.ZetaZeroIdx ↦
          ((x : ℂ) ^ (Complex.zetaZeroVal i - 1)) /
            (Complex.zetaZeroVal i * (1 - Complex.zetaZeroVal i))) := by
        refine Summable.of_norm_bounded (g := fun i : Complex.ZetaZeroIdx ↦
            (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ * (Real.sqrt x)⁻¹) (hS_summ.mul_right _) fun i ↦ ?_
        have hre := Complex.zetaZeroVal_re_eq_half_of_rh hRH i
        have h1m : ‖1 - Complex.zetaZeroVal i‖ = ‖Complex.zetaZeroVal i‖ := by
          rw [← Complex.norm_conj]
          congr 1
          apply Complex.ext <;> simp [hre]; norm_num
        rw [norm_div, norm_mul, h1m, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
          show (Complex.zetaZeroVal i - 1).re = -((1 : ℝ) / 2) by simp [hre]; norm_num,
          Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm, sq]
      have hpair := tsum_zetaZeroIdx_eq_tsum_upperHalf hsumm_S1
      simp only [Complex.zetaZeroVal_zetaZeroConj] at hpair
      have htsum_S1 : (∑' i : Complex.ZetaZeroIdx,
          ((x : ℂ) ^ (Complex.zetaZeroVal i - 1)) /
            (Complex.zetaZeroVal i * (1 - Complex.zetaZeroVal i))) =
          (Complex.zetaZeroOscSum (Real.log x) : ℂ) / (Real.sqrt x : ℂ) := by
        rw [hpair, ← hS1, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hsqx.ne')]
      have hdiv_log : (∑' i : Complex.ZetaZeroIdx,
          ((x : ℂ) ^ (Complex.zetaZeroVal i - 1)) /
            (Complex.zetaZeroVal i * (1 - Complex.zetaZeroVal i) * (Real.log x : ℂ))) =
          (Complex.zetaZeroOscSum (Real.log x) : ℂ) / ((Real.sqrt x : ℂ) * (Real.log x : ℂ)) := by
        rw [show (∑' i : Complex.ZetaZeroIdx,
              ((x : ℂ) ^ (Complex.zetaZeroVal i - 1)) /
                (Complex.zetaZeroVal i * (1 - Complex.zetaZeroVal i) * (Real.log x : ℂ))) =
            (∑' i : Complex.ZetaZeroIdx,
              ((x : ℂ) ^ (Complex.zetaZeroVal i - 1)) /
                (Complex.zetaZeroVal i * (1 - Complex.zetaZeroVal i))) * (Real.log x : ℂ)⁻¹ by
          rw [← tsum_mul_right]; congr 1; ext i
          rw [div_mul_eq_div_div, div_eq_mul_inv]]
        rw [htsum_S1, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      rw [hdiv_log]
      have hof : (Complex.zetaZeroOscSum (Real.log x) : ℂ) /
          ((Real.sqrt x : ℂ) * (Real.log x : ℂ)) =
          ((Complex.zetaZeroOscSum (Real.log x) / (Real.sqrt x * Real.log x) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hof, Complex.ofReal_re]
    rw [hZ_div, hosc_eq]
    have hsumm1 : Summable (fun i : Complex.ZetaZeroIdx ↦
        ((x : ℂ) ^ (Complex.zetaZeroVal i - 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1) * (Real.log x : ℂ))) := by
      have h := (summable_psi1_zeroTerm hx0).mul_right (((x ^ 2 * Real.log x)⁻¹ : ℝ) : ℂ)
      refine h.congr fun i ↦ ?_
      have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      have hlogx_c : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogx.ne'
      have hρ0 : Complex.zetaZeroVal i ≠ 0 := Complex.zetaZeroVal_ne_zero i
      have hρ1 : Complex.zetaZeroVal i + 1 ≠ 0 := zetaZeroVal_add_one_ne_zero i
      have hpow : (x : ℂ) ^ (Complex.zetaZeroVal i + 1) / (x : ℂ) ^ (2 : ℕ) =
          (x : ℂ) ^ (Complex.zetaZeroVal i - 1) := by
        rw [show (x : ℂ) ^ (2 : ℕ) = (x : ℂ) ^ (2 : ℂ) by norm_cast,
          ← Complex.cpow_sub _ _ hx_c]
        congr 1; ring
      push_cast; rw [← hpow]; field_simp [hx_c, hlogx_c, hρ0, hρ1]
    have hsumm3 : Summable (fun i : Complex.ZetaZeroIdx ↦
        ((x : ℂ) ^ (Complex.zetaZeroVal i - 1)) /
          (Complex.zetaZeroVal i * (1 - Complex.zetaZeroVal i) * (Real.log x : ℂ))) := by
      refine Summable.of_norm_bounded (g := fun i : Complex.ZetaZeroIdx ↦
          (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ * (Real.sqrt x * Real.log x)⁻¹)
        (hS_summ.mul_right _) fun i ↦ ?_
      have hre := Complex.zetaZeroVal_re_eq_half_of_rh hRH i
      have h1m : ‖1 - Complex.zetaZeroVal i‖ = ‖Complex.zetaZeroVal i‖ := by
        rw [← Complex.norm_conj]; congr 1; apply Complex.ext <;> simp [hre]; norm_num
      rw [norm_div, norm_mul, norm_mul, h1m, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
        show (Complex.zetaZeroVal i - 1).re = -((1 : ℝ) / 2) by simp [hre]; norm_num,
        Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, Complex.norm_real,
        Real.norm_of_nonneg hlogx.le]
      field_simp [(norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i)).ne', hsqx.ne', hlogx.ne']
      exact le_rfl
    let comb : Complex.ZetaZeroIdx → ℂ := fun i ↦
      ((x : ℂ) ^ (Complex.zetaZeroVal i - 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1) * (Real.log x : ℂ)) -
        (∫ s in Set.Ioi x, termZ i s) +
        ((x : ℂ) ^ (Complex.zetaZeroVal i - 1)) /
          (Complex.zetaZeroVal i * (1 - Complex.zetaZeroVal i) * (Real.log x : ℂ))
    have hcomb_re :
        (∑' i : Complex.ZetaZeroIdx,
          ((x : ℂ) ^ (Complex.zetaZeroVal i - 1)) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1) * (Real.log x : ℂ))).re -
        (∑' i : Complex.ZetaZeroIdx, ∫ s in Set.Ioi x, termZ i s).re +
        (∑' i : Complex.ZetaZeroIdx,
          ((x : ℂ) ^ (Complex.zetaZeroVal i - 1)) /
            (Complex.zetaZeroVal i * (1 - Complex.zetaZeroVal i) * (Real.log x : ℂ))).re =
        (∑' i : Complex.ZetaZeroIdx, comb i).re := by
      rw [← Complex.sub_re, ← Complex.add_re, ← hsumm1.tsum_sub hsumm2,
        ← (hsumm1.sub hsumm2).tsum_add hsumm3]
    rw [hcomb_re]
    have hterm_ibp : ∀ i : Complex.ZetaZeroIdx,
        ‖comb i‖ ≤ (8 / (Real.sqrt x * (Real.log x) ^ 2)) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ :=
      fun i ↦ by
        set ρ := Complex.zetaZeroVal i
        have hre : ρ.re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH i
        have hρ0 : ρ ≠ 0 := Complex.zetaZeroVal_ne_zero i
        have hρ1 : ρ + 1 ≠ 0 := zetaZeroVal_add_one_ne_zero i
        have hρm1 : ρ - 1 ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp [hre] at this; norm_num at this
        have h1mρ : 1 - ρ ≠ 0 := by intro h; apply hρm1; linear_combination -h
        have hlogx_c : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogx.ne'
        have hint_eq : ∫ s in Set.Ioi x, termZ i s =
            (2 / (ρ * (ρ + 1))) * ∫ s in Set.Ioi x, (s : ℂ) ^ (ρ - 2) / (Real.log s : ℂ) := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ htermZ_eq i s (hx0.trans hs)
        have halg : (x : ℂ) ^ (ρ - 1) / (ρ * (ρ + 1) * (Real.log x : ℂ)) +
            (x : ℂ) ^ (ρ - 1) / (ρ * (1 - ρ) * (Real.log x : ℂ)) =
            -(2 / (ρ * (ρ + 1))) * ((x : ℂ) ^ (ρ - 1) / ((ρ - 1) * (Real.log x : ℂ))) := by
          field_simp [hρ0, hρ1, hρm1, h1mρ, hlogx_c]
          ring
        have hrew : comb i =
            -(2 / (ρ * (ρ + 1))) *
              ((∫ s in Set.Ioi x, (s : ℂ) ^ (ρ - 2) / (Real.log s : ℂ)) +
                (x : ℂ) ^ (ρ - 1) / ((ρ - 1) * (Real.log x : ℂ))) := by
          simp only [comb, ρ]
          rw [hint_eq]
          linear_combination halg
        rw [hrew, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_ofNat]
        have hibp := (integral_Ioi_cpow_div_log_ibp hre hx).2
        have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
        have hρ_ge_half : (1 : ℝ) / 2 ≤ ‖ρ - 1‖ := by
          have := Complex.abs_re_le_norm (ρ - 1)
          simp only [Complex.sub_re, hre, Complex.one_re] at this
          norm_num at this
          exact this
        have hden_le : ‖ρ‖ ^ 2 ≤ ‖ρ‖ * ‖ρ + 1‖ := by
          rw [sq]; exact mul_le_mul_of_nonneg_left (norm_zetaZeroVal_le_norm_add_one i) hρ_pos.le
        calc 2 / (‖ρ‖ * ‖ρ + 1‖) *
                ‖(∫ s in Set.Ioi x, (s : ℂ) ^ (ρ - 2) / (Real.log s : ℂ)) +
                  (x : ℂ) ^ (ρ - 1) / ((ρ - 1) * (Real.log x : ℂ))‖
            ≤ (2 / ‖ρ‖ ^ 2) * (2 / ((1 / 2) * Real.sqrt x * (Real.log x) ^ 2)) := by
              refine mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (pow_pos hρ_pos 2) hden_le)
                (hibp.trans ?_) (norm_nonneg _) (by positivity)
              gcongr
          _ = (8 / (Real.sqrt x * (Real.log x) ^ 2)) * (‖ρ‖ ^ 2)⁻¹ := by
              field_simp [hρ_pos.ne', hsqx.ne', hlogx.ne']
              ring
    have hsumm_comb : Summable comb := (hsumm1.sub hsumm2).add hsumm3
    calc |(∑' i : Complex.ZetaZeroIdx, comb i).re|
        ≤ ‖∑' i : Complex.ZetaZeroIdx, comb i‖ := Complex.abs_re_le_norm _
      _ ≤ ∑' i : Complex.ZetaZeroIdx, ‖comb i‖ := norm_tsum_le_tsum_norm hsumm_comb.norm
      _ ≤ ∑' i : Complex.ZetaZeroIdx,
            (8 / (Real.sqrt x * (Real.log x) ^ 2)) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ :=
          hsumm_comb.norm.tsum_le_tsum hterm_ibp (hS_summ.mul_left _)
      _ = (8 * S) / (Real.sqrt x * (Real.log x) ^ 2) := by
          rw [tsum_mul_left]; ring
  -- Bound the remaining error terms
  have hZ_bd_err : |Z x / (x ^ 2 * (Real.log x) ^ 2)| ≤
      S / (Real.sqrt x * (Real.log x) ^ 2) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < x ^ 2 * (Real.log x) ^ 2)]
    calc |Z x| / (x ^ 2 * (Real.log x) ^ 2)
        ≤ (S * x ^ ((3 : ℝ) / 2)) / (x ^ 2 * (Real.log x) ^ 2) :=
          div_le_div_of_nonneg_right (hZ_bd x hx) (by positivity)
      _ = S / (Real.sqrt x * (Real.log x) ^ 2) := by
          have hx32 : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx0.le (by norm_num)]; norm_num
          have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
          rw [hx32, div_eq_div_iff (by positivity) (by positivity)]
          have h1 : S * (x * Real.sqrt x) * (Real.sqrt x * (Real.log x) ^ 2) =
              S * x * (Real.sqrt x * Real.sqrt x) * (Real.log x) ^ 2 := by ring
          rw [h1, hsq]; ring
  have hZ_int_rem : |∫ s in Set.Ioi x,
      Z s * ((3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3))| ≤
      (14 * S) / (Real.sqrt x * (Real.log x) ^ 2) := by
    calc |∫ s in Set.Ioi x, Z s * ((3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3))|
        ≤ ∫ s in Set.Ioi x, |Z s * ((3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioi x, (7 * S / (Real.log x) ^ 2) * s ^ (-(3 : ℝ) / 2) := by
          refine setIntegral_mono_on hint_Z_rem.abs (hint_rpow32.const_mul _) measurableSet_Ioi
            fun s hs ↦ ?_
          have hs2 : 2 ≤ s := hx.trans hs.le
          have hs0 : 0 < s := by linarith
          have hlogs : Real.log x ≤ Real.log s := Real.log_le_log hx0 hs.le
          have hlogs_ge : (1 : ℝ) / 2 ≤ Real.log s := hlogx_ge.trans hlogs
          have hlogs_pos : 0 < Real.log s := hlogx.trans_le hlogs
          have hpos : 0 < (3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3) := by positivity
          rw [abs_mul, abs_of_pos hpos]
          have h32 : (3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3) ≤
              7 / (s ^ 3 * (Real.log s) ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : 3 * Real.log s + 2 ≤ 7 * Real.log s := by linarith
            have h2 := mul_le_mul_of_nonneg_right h1
              (mul_pos (pow_pos hs0 3) (pow_pos hlogs_pos 2)).le
            linarith
          calc |Z s| * ((3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3))
              ≤ (S * s ^ ((3 : ℝ) / 2)) * (7 / (s ^ 3 * (Real.log x) ^ 2)) := by
                refine mul_le_mul (hZ_bd s hs2) (h32.trans ?_) hpos.le (by positivity)
                gcongr
            _ = (7 * S / (Real.log x) ^ 2) * s ^ (-(3 : ℝ) / 2) := by
                rw [show s ^ (3 : ℕ) = s ^ (3 : ℝ) by norm_cast,
                  show (S * s ^ ((3 : ℝ) / 2)) * (7 / (s ^ (3 : ℝ) * (Real.log x) ^ 2)) =
                    (7 * S / (Real.log x) ^ 2) * (s ^ ((3 : ℝ) / 2) / s ^ (3 : ℝ)) by ring,
                  ← Real.rpow_sub hs0]
                norm_num
      _ = (14 * S) / (Real.sqrt x * (Real.log x) ^ 2) := by
          rw [integral_const_mul, integral_Ioi_rpow_neg_three_halves hx0]
          field_simp [hsqx.ne', hlogx.ne']
          ring
  have hx_inv_le : 1 / (x * Real.log x) ≤ 2 / (Real.sqrt x * (Real.log x) ^ 2) := by
    rw [div_le_div_iff₀ (mul_pos hx0 hlogx) (by positivity)]
    have hlog2 := log_le_two_sqrt hx0
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    nlinarith [mul_pos hsqx hlogx]
  have hRU_bd_err : |R_U x * mertensWeight x| ≤ (6 * C_R) / (Real.sqrt x * (Real.log x) ^ 2) := by
    rw [abs_mul, abs_of_pos (mertensWeight_pos hx)]
    calc |R_U x| * mertensWeight x
        ≤ (C_R * x) * (3 / (x ^ 2 * Real.log x)) :=
          mul_le_mul (hRU_bd x hx) (mertensWeight_le hx) (mertensWeight_pos hx).le (by positivity)
      _ = 3 * C_R * (1 / (x * Real.log x)) := by field_simp [hx0.ne', hlogx.ne']
      _ ≤ 3 * C_R * (2 / (Real.sqrt x * (Real.log x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hx_inv_le (by positivity)
      _ = (6 * C_R) / (Real.sqrt x * (Real.log x) ^ 2) := by ring
  have hRU_int_err : |∫ s in Set.Ioi x, R_U s * mertensWeightDeriv s| ≤
      (32 * C_R) / (Real.sqrt x * (Real.log x) ^ 2) := by
    calc |∫ s in Set.Ioi x, R_U s * mertensWeightDeriv s|
        ≤ ∫ s in Set.Ioi x, |R_U s * mertensWeightDeriv s| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioi x, (16 * C_R / Real.log x) * s ^ (-(2 : ℝ)) := by
          refine setIntegral_mono_on hint_RU.abs (hint_rpow2.const_mul _) measurableSet_Ioi
            fun s hs ↦ ?_
          have hs2 : 2 ≤ s := hx.trans hs.le
          have hs0 : 0 < s := by linarith
          have hlogs : Real.log x ≤ Real.log s := Real.log_le_log hx0 hs.le
          rw [abs_mul]
          calc |R_U s| * |mertensWeightDeriv s|
              ≤ (C_R * s) * (16 / (s ^ 3 * Real.log x)) := by
                refine mul_le_mul (hRU_bd s hs2) ((abs_mertensWeightDeriv_le hs2).trans ?_)
                  (abs_nonneg _) (by positivity)
                gcongr
            _ = (16 * C_R / Real.log x) * s ^ (-(2 : ℝ)) := by
                rw [show s ^ (-(2 : ℝ)) = (s ^ (2 : ℕ))⁻¹ by
                    rw [Real.rpow_neg hs0.le]; norm_cast]
                field_simp [hs0.ne', hlogx.ne']
      _ = 16 * C_R * (1 / (x * Real.log x)) := by
          rw [integral_const_mul, integral_Ioi_rpow_neg_two hx0]
          field_simp [hx0.ne', hlogx.ne']
      _ ≤ 16 * C_R * (2 / (Real.sqrt x * (Real.log x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hx_inv_le (by positivity)
      _ = (32 * C_R) / (Real.sqrt x * (Real.log x) ^ 2) := by ring
  have hdecomp :
      (-psi1Err x * mertensWeight x - ∫ s in Set.Ioi x, psi1Err s * mertensWeightDeriv s) +
        Complex.zetaZeroOscSum (Real.log x) / (Real.sqrt x * Real.log x) =
      (Z x / (x ^ 2 * Real.log x) - (∫ s in Set.Ioi x, Z s * (2 / (s ^ 3 * Real.log s))) +
        Complex.zetaZeroOscSum (Real.log x) / (Real.sqrt x * Real.log x)) +
      Z x / (x ^ 2 * (Real.log x) ^ 2) -
      (∫ s in Set.Ioi x, Z s * ((3 * Real.log s + 2) / (s ^ 3 * (Real.log s) ^ 3))) -
      R_U x * mertensWeight x -
      (∫ s in Set.Ioi x, R_U s * mertensWeightDeriv s) := by
    have hZw : Z x * mertensWeight x =
        Z x / (x ^ 2 * Real.log x) + Z x / (x ^ 2 * (Real.log x) ^ 2) := by
      simp only [mertensWeight]
      field_simp [hx0.ne', hlogx.ne']
    rw [hU_eq x hx, hint_split]
    have hneg : -(-Z x + R_U x) * mertensWeight x =
        Z x * mertensWeight x - R_U x * mertensWeight x := by ring
    rw [hneg, hZw]
    ring
  rw [hdecomp]
  have htri : ∀ a b c d e : ℝ, |a + b - c - d - e| ≤ |a| + |b| + |c| + |d| + |e| :=
    fun a b c d e ↦
      calc |a + b - c - d - e| ≤ |a + b - c - d| + |e| := abs_sub _ _
        _ ≤ |a + b - c| + |d| + |e| := by linarith [abs_sub (a + b - c) d]
        _ ≤ |a + b| + |c| + |d| + |e| := by linarith [abs_sub (a + b) c]
        _ ≤ |a| + |b| + |c| + |d| + |e| := by linarith [abs_add_le a b]
  refine (htri _ _ _ _ _).trans ?_
  calc _ ≤ (8 * S) / (Real.sqrt x * (Real.log x) ^ 2) +
          S / (Real.sqrt x * (Real.log x) ^ 2) +
          (14 * S) / (Real.sqrt x * (Real.log x) ^ 2) +
          (6 * C_R) / (Real.sqrt x * (Real.log x) ^ 2) +
          (32 * C_R) / (Real.sqrt x * (Real.log x) ^ 2) := by
            linarith [hmain_comb, hZ_bd_err, hZ_int_rem, hRU_bd_err, hRU_int_err]
    _ = (23 * S + 38 * C_R) / (Real.sqrt x * (Real.log x) ^ 2) := by ring
    _ ≤ C / (Real.sqrt x * (Real.log x) ^ 2) :=
        div_le_div_of_nonneg_right (by simp only [C]; linarith) (by positivity)

end PaperLib.LSeries
