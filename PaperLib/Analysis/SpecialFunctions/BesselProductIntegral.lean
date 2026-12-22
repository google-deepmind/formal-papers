/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.CosinePower
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Cauchy's Beta–Cosine Integral and Watson's Bessel Product Formula

This module proves Cauchy's trigonometric Beta–Cosine integral over `[0, π / 2]` and Watson's
integral representation for the product of two Bessel functions of the first kind (Watson 1922,
*A Treatise on the Theory of Bessel Functions*, §5.43) under standard Lean axioms.

## Main declarations

* `Complex.integral_cos_cpow_mul_cos`, `Real.integral_cos_rpow_mul_cos`:
  Cauchy's Beta–Cosine integral evaluation of
  `∫ θ in 0..(π / 2), (cos θ) ^ ν * cos (lam * θ)` for `-1 < Re ν` (respectively `-1 < ν`).
* `Complex.besselJ_mul_besselJ_eq_integral`, `Real.besselJ_mul_besselJ_eq_integral`:
  Watson's Bessel product integral formula
  `J_α(z) J_β(z) = (2 / π) ∫ θ in 0..(π / 2), J_{α + β}(2 z cos θ) cos ((α - β) θ)`
  for `-1 < Re (α + β)` and `z ≠ 0` (respectively `-1 < α + β` and `0 < x`).

## References

* Parker Kuklinski, Michael Warnock, David A. Hague, *A Generalized Lerche-Newberger Formula*,
  arXiv:2201.00630 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Real Topology Interval

/-! ### Part 1: Cauchy's Beta–Cosine Integral -/

namespace Complex

private lemma norm_csin_le_exp (z : ℂ) : ‖sin z‖ ≤ Real.exp ‖z‖ := by
  rw [sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
  have h1 : ‖exp (-z * I)‖ ≤ Real.exp ‖z‖ := by
    rw [norm_exp]
    exact Real.exp_le_exp.mpr ((re_le_norm _).trans (by simp))
  have h2 : ‖exp (z * I)‖ ≤ Real.exp ‖z‖ := by
    rw [norm_exp]
    exact Real.exp_le_exp.mpr ((re_le_norm _).trans (by simp))
  calc ‖exp (-z * I) - exp (z * I)‖ / 2
      ≤ (‖exp (-z * I)‖ + ‖exp (z * I)‖) / 2 := by gcongr; exact norm_sub_le _ _
    _ ≤ (Real.exp ‖z‖ + Real.exp ‖z‖) / 2 := by gcongr
    _ = Real.exp ‖z‖ := by ring

private lemma norm_ccos_le_exp_abs_im (z : ℂ) : ‖cos z‖ ≤ Real.exp |z.im| := by
  rw [cos, norm_div, Complex.norm_ofNat]
  have h1 : ‖exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [norm_exp, show (z * I).re = -z.im by simp]
    exact Real.exp_le_exp.mpr (neg_le_abs z.im)
  have h2 : ‖exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [norm_exp, show (-z * I).re = z.im by simp]
    exact Real.exp_le_exp.mpr (le_abs_self z.im)
  calc ‖exp (z * I) + exp (-z * I)‖ / 2
      ≤ (‖exp (z * I)‖ + ‖exp (-z * I)‖) / 2 := by gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by gcongr
    _ = Real.exp |z.im| := by ring

private lemma intervalIntegrable_cos_rpow_neg_pi_div_two_pi_div_two {ν : ℂ} (hν : -1 < ν.re) :
    IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ) ^ ν.re) volume (-Real.pi / 2) (Real.pi / 2) :=
  Real.intervalIntegrable_cos_rpow hν ⟨le_rfl, by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], le_rfl⟩

private lemma intervalIntegrable_cos_cpow {ν : ℂ} (hν : -1 < ν.re) {a b : ℝ}
    (ha : a ∈ Icc (-Real.pi / 2) (Real.pi / 2))
    (hb : b ∈ Icc (-Real.pi / 2) (Real.pi / 2)) :
    IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ ν) volume a b := by
  have hall : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ ν) volume
      (-Real.pi / 2) (Real.pi / 2) := by
    have hcont : ContinuousOn (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ ν)
        (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
      intro θ hθ
      have hcos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
      exact ((continuous_ofReal.continuousAt.comp Real.continuous_cos.continuousAt).cpow
        continuousAt_const (ofReal_mem_slitPlane.mpr hcos)).continuousWithinAt
    have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ ν)
        (volume.restrict (Ι (-Real.pi / 2) (Real.pi / 2))) := by
      rw [uIoc_of_le (by linarith [Real.pi_pos]), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    refine (intervalIntegrable_cos_rpow_neg_pi_div_two_pi_div_two hν).mono_fun' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · rw [Real.cos_pi_div_two]
      by_cases hν0 : ν = 0
      · simp [hν0]
      · rw [ofReal_zero, zero_cpow hν0, norm_zero]
        exact Real.rpow_nonneg le_rfl _
    · have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hlt⟩
      rw [norm_cpow_eq_rpow_re_of_pos hcos]
  refine hall.mono_set (uIcc_subset_uIcc ?_ ?_) <;>
    rw [uIcc_of_le (by linarith [Real.pi_pos])]
  exacts [ha, hb]

private lemma analyticOnNhd_integral_cos_cpow_mul_cos {ν : ℂ} (hν : -1 < ν.re) :
    AnalyticOnNhd ℂ
      (fun lam : ℂ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ : ℂ) ^ ν * cos (lam * θ))
      univ := by
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  have hcos_int : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ ν) volume 0 (Real.pi / 2) :=
    intervalIntegrable_cos_cpow hν ⟨by linarith, hpi⟩ ⟨by linarith, le_rfl⟩
  have hre_int : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ) ^ ν.re) volume 0 (Real.pi / 2) :=
    Real.intervalIntegrable_cos_rpow hν ⟨by linarith, hpi⟩ ⟨by linarith, le_rfl⟩
  refine DifferentiableOn.analyticOnNhd (Differentiable.differentiableOn fun lam₀ ↦ ?_)
    isOpen_univ
  let F : ℂ → ℝ → ℂ := fun lam θ ↦ (Real.cos θ : ℂ) ^ ν * cos (lam * θ)
  let F' : ℂ → ℝ → ℂ := fun lam θ ↦ (Real.cos θ : ℂ) ^ ν * (-(θ : ℂ) * sin (lam * θ))
  let C : ℝ := (Real.pi / 2) * Real.exp ((‖lam₀‖ + 1) * (Real.pi / 2))
  let bound : ℝ → ℝ := fun θ ↦ C * (Real.cos θ) ^ ν.re
  have hF_meas : ∀ᶠ lam in 𝓝 lam₀,
      AEStronglyMeasurable (F lam) (volume.restrict (Ι 0 (Real.pi / 2))) := by
    refine Filter.Eventually.of_forall fun lam ↦ ?_
    have hi : IntervalIntegrable (F lam) volume 0 (Real.pi / 2) :=
      hcos_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))
    rw [uIoc_of_le hpi]
    exact hi.aestronglyMeasurable
  have hF_int : IntervalIntegrable (F lam₀) volume 0 (Real.pi / 2) :=
    hcos_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have hF'_meas :
      AEStronglyMeasurable (F' lam₀) (volume.restrict (Ι 0 (Real.pi / 2))) := by
    rw [uIoc_of_le hpi]
    exact (hcos_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable
  have h_bound : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (Real.pi / 2) →
      ∀ lam ∈ Metric.ball lam₀ 1, ‖F' lam θ‖ ≤ bound θ := by
    refine Filter.Eventually.of_forall fun θ hθ lam hlam ↦ ?_
    rw [uIoc_of_le hpi] at hθ
    have hθ_abs : ‖(θ : ℂ)‖ ≤ Real.pi / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hθ.1.le]
      exact hθ.2
    have hlam_norm : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hlam
      calc ‖lam‖ = ‖(lam - lam₀) + lam₀‖ := by ring_nf
        _ ≤ ‖lam - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖lam₀‖ := by linarith [hlam]
        _ = ‖lam₀‖ + 1 := by ring
    have hsin : ‖sin (lam * θ)‖ ≤ Real.exp ((‖lam₀‖ + 1) * (Real.pi / 2)) := by
      refine (norm_csin_le_exp (lam * θ)).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul]
      exact mul_le_mul hlam_norm hθ_abs (norm_nonneg _) (by positivity)
    have hcos_norm : ‖(Real.cos θ : ℂ) ^ ν‖ ≤ (Real.cos θ) ^ ν.re := by
      rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · rw [Real.cos_pi_div_two]
        by_cases hν0 : ν = 0
        · simp [hν0]
        · rw [ofReal_zero, zero_cpow hν0, norm_zero]
          exact Real.rpow_nonneg le_rfl _
      · have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hlt⟩
        rw [norm_cpow_eq_rpow_re_of_pos hcos]
    have hprod : ‖-(θ : ℂ) * sin (lam * θ)‖ ≤ C := by
      rw [norm_mul, norm_neg]
      exact mul_le_mul hθ_abs hsin (norm_nonneg _) (by positivity)
    calc ‖F' lam θ‖ = ‖(Real.cos θ : ℂ) ^ ν‖ * ‖-(θ : ℂ) * sin (lam * θ)‖ := norm_mul _ _
      _ ≤ (Real.cos θ) ^ ν.re * C := mul_le_mul hcos_norm hprod (norm_nonneg _)
          (Real.rpow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩) _)
      _ = bound θ := by simp [bound, mul_comm]
  have bound_int : IntervalIntegrable bound volume 0 (Real.pi / 2) := hre_int.const_mul C
  have h_diff : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (Real.pi / 2) →
      ∀ lam ∈ Metric.ball lam₀ 1, HasDerivAt (fun x ↦ F x θ) (F' lam θ) lam := by
    refine Filter.Eventually.of_forall fun θ _ lam _ ↦ ?_
    have h1 : HasDerivAt (fun x : ℂ ↦ x * (θ : ℂ)) (θ : ℂ) lam := by
      simpa using (hasDerivAt_id lam).mul_const (θ : ℂ)
    have h2 : HasDerivAt (fun x : ℂ ↦ cos (x * (θ : ℂ))) (-sin (lam * θ) * θ) lam :=
      h1.ccos
    refine (h2.const_mul ((Real.cos θ : ℂ) ^ ν)).congr_deriv ?_
    dsimp only [F']
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds lam₀ one_pos) hF_meas hF_int hF'_meas h_bound bound_int
    h_diff).2.differentiableAt

private lemma analyticOnNhd_rhs_cauchy_beta (ν : ℂ) :
    AnalyticOnNhd ℂ
      (fun lam : ℂ ↦ (Real.pi : ℂ) * Gamma (ν + 1) /
        ((2 : ℂ) ^ (ν + 1) * Gamma ((ν + lam) / 2 + 1) * Gamma ((ν - lam) / 2 + 1)))
      univ := by
  have heq : (fun lam : ℂ ↦ (Real.pi : ℂ) * Gamma (ν + 1) /
      ((2 : ℂ) ^ (ν + 1) * Gamma ((ν + lam) / 2 + 1) * Gamma ((ν - lam) / 2 + 1))) =
      fun lam : ℂ ↦ ((Real.pi : ℂ) * Gamma (ν + 1) / (2 : ℂ) ^ (ν + 1)) *
        ((Gamma ((ν + lam) / 2 + 1))⁻¹ * (Gamma ((ν - lam) / 2 + 1))⁻¹) := by
    ext lam
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    ring
  rw [heq]
  refine DifferentiableOn.analyticOnNhd (Differentiable.differentiableOn ?_) isOpen_univ
  refine Differentiable.const_mul (Differentiable.mul ?_ ?_) _
  · exact differentiable_one_div_Gamma.comp
      (((differentiable_const ν).add differentiable_id).div_const 2 |>.add (differentiable_const 1))
  · exact differentiable_one_div_Gamma.comp
      (((differentiable_const ν).sub differentiable_id).div_const 2 |>.add (differentiable_const 1))

private lemma csin_add_nat_mul_pi (z : ℂ) (k : ℕ) :
    sin (z + k * Real.pi) = (-1 : ℂ) ^ k * sin z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, sin_add_pi, ih, pow_succ]
    ring

private lemma summable_norm_binomialSeries (ν : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ‖Ring.choose ν k‖ * r ^ k := by
  have hmem : (r : ℂ) ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ ν).radius := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    exact lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr hr1) binomialSeries_radius_ge_one
  refine ((binomialSeries ℂ ν).summable_norm_apply hmem).congr fun k ↦ ?_
  simp only [binomialSeries_apply, List.prod_ofFn, Finset.prod_const, Finset.card_fin,
    smul_eq_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]

private lemma hasSum_integral_cexp_mul_one_add_mul_cexp_cpow (ν : ℂ) {μ : ℂ} (hμ : 0 < μ.re)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum
      (fun k : ℕ ↦ sin (Real.pi * μ) * ((-1 : ℂ) ^ k * Ring.choose ν k * (r : ℂ) ^ k / (μ + k)))
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        exp (-2 * I * μ * θ) * (1 + r * exp (-2 * I * θ)) ^ ν) := by
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    exp (-2 * I * μ * θ) * (Ring.choose ν k * (r : ℂ) ^ k * exp (-2 * I * k * θ))
  let C : ℝ := Real.exp (2 * |μ.im| * (Real.pi / 2))
  let bound : ℕ → ℝ → ℝ := fun k _ ↦ C * (‖Ring.choose ν k‖ * r ^ k)
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k)
      (volume.restrict (Ι (-Real.pi / 2) (Real.pi / 2))) := by
    intro k
    rw [uIoc_of_le (by linarith [Real.pi_pos])]
    exact ((by fun_prop :
      Continuous fun θ : ℝ ↦ F k θ).intervalIntegrable _ _).aestronglyMeasurable
  have h_bound : ∀ k : ℕ, ∀ᵐ θ ∂volume, θ ∈ Ι (-Real.pi / 2) (Real.pi / 2) →
      ‖F k θ‖ ≤ bound k θ := by
    intro k
    refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    have hθ_abs : |θ| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
    have h1 : ‖exp (-2 * I * μ * θ)‖ ≤ C := by
      rw [norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre : (-2 * I * μ * (θ : ℂ)).re = 2 * μ.im * θ := by
        simp [mul_assoc]
      rw [hre]
      calc 2 * μ.im * θ ≤ |2 * μ.im * θ| := le_abs_self _
        _ = 2 * |μ.im| * |θ| := by rw [abs_mul, abs_mul, abs_two]
        _ ≤ 2 * |μ.im| * (Real.pi / 2) := by gcongr
    have h2 : ‖exp (-2 * I * k * θ)‖ = 1 := by
      have harg : -2 * I * (k : ℂ) * (θ : ℂ) = ((-2 * (k : ℝ) * θ : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [harg, norm_exp_ofReal_mul_I]
    dsimp only [F, bound]
    rw [norm_mul, norm_mul, norm_mul, h2, mul_one, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsum_b : Summable (fun k : ℕ ↦ C * (‖Ring.choose ν k‖ * r ^ k)) :=
    (summable_norm_binomialSeries ν hr0 hr1).mul_left C
  have bound_summable : ∀ᵐ θ ∂volume, θ ∈ Ι (-Real.pi / 2) (Real.pi / 2) →
      Summable fun k : ℕ ↦ bound k θ :=
    Filter.Eventually.of_forall fun _ _ ↦ hsum_b
  have bound_int : IntervalIntegrable (fun θ ↦ ∑' k : ℕ, bound k θ) volume
      (-Real.pi / 2) (Real.pi / 2) := by
    dsimp only [bound]
    exact intervalIntegrable_const
  have h_lim : ∀ᵐ θ ∂volume, θ ∈ Ι (-Real.pi / 2) (Real.pi / 2) →
      HasSum (fun k : ℕ ↦ F k θ) (exp (-2 * I * μ * θ) * (1 + r * exp (-2 * I * θ)) ^ ν) := by
    refine Filter.Eventually.of_forall fun θ _ ↦ ?_
    have hz : (r : ℂ) * exp (-2 * I * θ) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr0]
      have hexp : ‖exp (-2 * I * (θ : ℂ))‖ = 1 := by
        have harg : -2 * I * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * I := by push_cast; ring
        rw [harg, norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
      exact ENNReal.ofReal_lt_one.mpr hr1
    have hs := (one_add_cpow_hasFPowerSeriesOnBall_zero (a := ν)).hasSum hz
    rw [zero_add] at hs
    refine (hs.mul_left (exp (-2 * I * μ * θ))).congr_fun fun k ↦ ?_
    dsimp only [F]
    simp only [binomialSeries_apply, List.prod_ofFn, Finset.prod_const, Finset.card_fin,
      smul_eq_mul, mul_pow, ← exp_natCast_mul]
    rw [show (k : ℂ) * (-2 * I * θ) = -2 * I * k * θ by ring]
    ring
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    bound_summable bound_int h_lim
  refine hdom.congr_fun fun k ↦ ?_
  have hw : -2 * I * (μ + k) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) I_ne_zero) ?_
    intro h0
    have hre := congrArg re h0
    simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hF_eq : (fun θ : ℝ ↦ F k θ) = fun θ : ℝ ↦
      (Ring.choose ν k * (r : ℂ) ^ k) * exp ((-2 * I * (μ + k)) * θ) := by
    ext θ
    dsimp only [F]
    have hexp : exp (-2 * I * μ * θ) * exp (-2 * I * k * θ) = exp ((-2 * I * (μ + k)) * θ) := by
      rw [← exp_add]
      congr 1
      ring
    rw [← hexp]
    ring
  rw [hF_eq, intervalIntegral.integral_const_mul, integral_exp_mul_complex hw]
  have hpi2_neg : ((-Real.pi / 2 : ℝ) : ℂ) = -(Real.pi : ℂ) / 2 := by push_cast; ring
  have hpi2_pos : ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by push_cast; rfl
  rw [hpi2_neg, hpi2_pos]
  have hexp_pos : (-2 * I * (μ + k)) * ((Real.pi : ℂ) / 2) = -(Real.pi * (μ + k) * I) := by ring
  have hexp_neg : (-2 * I * (μ + k)) * (-(Real.pi : ℂ) / 2) = Real.pi * (μ + k) * I := by ring
  rw [hexp_pos, hexp_neg]
  have hsin_eq : exp (-(Real.pi * (μ + k) * I)) - exp (Real.pi * (μ + k) * I) =
      -2 * I * sin (Real.pi * (μ + k)) := by
    rw [Complex.sin]
    field_simp [I_ne_zero]
    rw [I_sq]
    ring
  rw [hsin_eq, show Real.pi * (μ + k) = Real.pi * μ + k * Real.pi by ring,
    csin_add_nat_mul_pi (Real.pi * μ) k]
  have h2I : (-2 : ℂ) * I ≠ 0 := mul_ne_zero (neg_ne_zero.mpr two_ne_zero) I_ne_zero
  field_simp [hw, h2I]

private lemma hasSum_integral_cpow_mul_one_sub_mul_cpow (ν : ℂ) {μ : ℂ} (hμ : 0 < μ.re)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum
      (fun k : ℕ ↦ sin (Real.pi * μ) * ((-1 : ℂ) ^ k * Ring.choose ν k * (r : ℂ) ^ k / (μ + k)))
      (sin (Real.pi * μ) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (μ - 1) * (1 - (r : ℂ) * t) ^ ν) := by
  let G : ℕ → ℝ → ℂ := fun k t ↦
    Ring.choose ν k * (-1 : ℂ) ^ k * (r : ℂ) ^ k * (t : ℂ) ^ (μ + k - 1)
  let bound : ℕ → ℝ → ℝ := fun k t ↦ (‖Ring.choose ν k‖ * r ^ k) * t ^ (μ.re - 1)
  have hG_meas : ∀ k : ℕ, AEStronglyMeasurable (G k) (volume.restrict (Ι (0 : ℝ) 1)) := by
    intro k
    have hi : IntervalIntegrable (G k) volume 0 1 := by
      refine (intervalIntegral.intervalIntegrable_cpow' ?_).const_mul _
      simp only [sub_re, add_re, natCast_re, one_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [uIoc_of_le zero_le_one]
    exact hi.aestronglyMeasurable
  have h_bound : ∀ k : ℕ, ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖G k t‖ ≤ bound k t := by
    intro k
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hpow : ‖(t : ℂ) ^ (μ + k - 1)‖ ≤ t ^ (μ.re - 1) := by
      rw [norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [sub_re, add_re, natCast_re, one_re]
      have hsplit : μ.re + (k : ℝ) - 1 = (μ.re - 1) + (k : ℝ) := by ring
      rw [hsplit, Real.rpow_add ht0, Real.rpow_natCast]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (pow_le_one₀ ht0.le ht1)
    dsimp only [G, bound]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hsum_coeff := summable_norm_binomialSeries ν hr0 hr1
  have bound_summable : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → Summable fun k : ℕ ↦ bound k t :=
    Filter.Eventually.of_forall fun t _ ↦ hsum_coeff.mul_right (t ^ (μ.re - 1))
  have bound_int : IntervalIntegrable (fun t ↦ ∑' k : ℕ, bound k t) volume 0 1 := by
    have heq : (fun t : ℝ ↦ ∑' k : ℕ, bound k t) =
        fun t : ℝ ↦ (∑' k : ℕ, ‖Ring.choose ν k‖ * r ^ k) * t ^ (μ.re - 1) := by
      ext t; exact tsum_mul_right
    rw [heq]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have h_lim : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      HasSum (fun k : ℕ ↦ G k t) ((t : ℂ) ^ (μ - 1) * (1 - (r : ℂ) * t) ^ ν) := by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hrt : (-(r : ℂ) * t) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_mul, norm_neg,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0, Real.norm_of_nonneg ht0.le]
      exact ENNReal.ofReal_lt_one.mpr (by nlinarith)
    have hs := (one_add_cpow_hasFPowerSeriesOnBall_zero (a := ν)).hasSum hrt
    rw [zero_add, neg_mul, ← sub_eq_add_neg] at hs
    refine (hs.mul_left ((t : ℂ) ^ (μ - 1))).congr_fun fun k ↦ ?_
    dsimp only [G]
    simp only [binomialSeries_apply, List.prod_ofFn, Finset.prod_const, Finset.card_fin,
      smul_eq_mul]
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    have hcpow : (t : ℂ) ^ (μ - 1) * (t : ℂ) ^ k = (t : ℂ) ^ (μ + k - 1) := by
      rw [← cpow_natCast (t : ℂ) k, ← cpow_add _ _ htc]
      congr 1; ring
    have hrpow : (-((r : ℂ) * t)) ^ k = (-1 : ℂ) ^ k * (r : ℂ) ^ k * (t : ℂ) ^ k := by
      rw [show -((r : ℂ) * (t : ℂ)) = (-1 : ℂ) * (r : ℂ) * (t : ℂ) by ring, mul_pow, mul_pow]
    rw [hrpow]
    calc Ring.choose ν k * (-1 : ℂ) ^ k * (r : ℂ) ^ k * (t : ℂ) ^ (μ + k - 1)
        = Ring.choose ν k * (-1 : ℂ) ^ k * (r : ℂ) ^ k * ((t : ℂ) ^ (μ - 1) * (t : ℂ) ^ k) := by
          rw [hcpow]
      _ = (t : ℂ) ^ (μ - 1) * (Ring.choose ν k * ((-1 : ℂ) ^ k * (r : ℂ) ^ k * (t : ℂ) ^ k)) := by
          ring
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence bound hG_meas h_bound
    bound_summable bound_int h_lim
  refine (hdom.mul_left (sin (Real.pi * μ))).congr_fun fun k ↦ ?_
  dsimp only [G]
  rw [intervalIntegral.integral_const_mul, integral_cpow (Or.inl (by
    simp only [sub_re, add_re, natCast_re, one_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]))]
  have hmk : μ + k ≠ 0 := by
    intro h0
    have hre := congrArg re h0
    simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [show μ + (k : ℂ) - 1 + 1 = μ + k by ring, ofReal_zero, ofReal_one, one_cpow,
    zero_cpow hmk, sub_zero]
  ring

private lemma exp_cpow_eq_cexp_mul (ν : ℂ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    (exp (I * θ)) ^ ν = exp (I * ν * θ) := by
  have him : -Real.pi < (I * (θ : ℂ)).im ∧ (I * (θ : ℂ)).im ≤ Real.pi := by
    simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  rw [cpow_def_of_ne_zero (exp_ne_zero _), log_exp him.1 him.2]
  congr 1
  ring

private lemma integrand_rewrite_for_limit (ν lam : ℂ) {r θ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    exp (-2 * I * ((lam - ν) / 2) * θ) * (1 + r * exp (-2 * I * θ)) ^ ν =
      exp (-I * lam * θ) *
        (((1 + r) * Real.cos θ : ℂ) + I * ((1 - r) * Real.sin θ)) ^ ν := by
  have h1 : 0 < (exp (I * θ)).re := by
    have harg : I * (θ : ℂ) = (θ : ℂ) * I := mul_comm I θ
    rw [harg, exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have h2 : 0 < (1 + (r : ℂ) * exp (-2 * I * θ)).re := by
    have harg : -2 * I * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [add_re, one_re, harg, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      exp_ofReal_mul_I_re]
    nlinarith [hr0, hr1, Real.neg_one_le_cos (-2 * θ)]
  have hprod : exp (I * θ) * (1 + (r : ℂ) * exp (-2 * I * θ)) =
      ((1 + r) * Real.cos θ : ℂ) + I * ((1 - r) * Real.sin θ) := by
    have hexp1 : exp (I * θ) = (Real.cos θ : ℂ) + I * Real.sin θ := by
      rw [mul_comm I θ, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
      ring
    have hexp2 : exp (I * θ) * exp (-2 * I * θ) = (Real.cos θ : ℂ) - I * Real.sin θ := by
      rw [← exp_add, show I * (θ : ℂ) + -2 * I * θ = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [mul_add, mul_one, mul_left_comm (exp (I * θ)) (r : ℂ), hexp2, hexp1]
    push_cast
    ring
  have hcpow : exp (I * ν * θ) * (1 + (r : ℂ) * exp (-2 * I * θ)) ^ ν =
      (((1 + r) * Real.cos θ : ℂ) + I * ((1 - r) * Real.sin θ)) ^ ν := by
    rw [← exp_cpow_eq_cexp_mul ν hθ, ← TauCeti.mul_cpow_of_re_pos h1 h2 ν, hprod]
  have hexp_split : exp (-2 * I * ((lam - ν) / 2) * θ) =
      exp (-I * lam * θ) * exp (I * ν * θ) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hexp_split, mul_assoc, hcpow]

private lemma tendsto_lhs_cauchy_beta {ν : ℂ} (hν : -1 < ν.re) (lam : ℂ) :
    Tendsto
      (fun r : ℝ ↦ ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        exp (-2 * I * ((lam - ν) / 2) * θ) * (1 + r * exp (-2 * I * θ)) ^ ν)
      (𝓝[<] 1)
      (𝓝 ((2 : ℂ) ^ (ν + 1) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ : ℂ) ^ ν * cos (lam * θ))) := by
  let F : ℝ → ℝ → ℂ := fun r θ ↦
    exp (-2 * I * ((lam - ν) / 2) * θ) * (1 + r * exp (-2 * I * θ)) ^ ν
  let f : ℝ → ℂ := fun θ ↦ exp (-I * lam * θ) * (2 : ℂ) ^ ν * (Real.cos θ : ℂ) ^ ν
  let M : ℝ :=
    Real.exp (|lam.im| * (Real.pi / 2)) * (max ((2 : ℝ) ^ ν.re) 1 * Real.exp (Real.pi * |ν.im|))
  let bound : ℝ → ℝ := fun θ ↦ M * (1 + (Real.cos θ) ^ ν.re)
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hF_meas : ∀ᶠ r in 𝓝[<] (1 : ℝ), AEStronglyMeasurable (F r)
      (volume.restrict (Ι (-Real.pi / 2) (Real.pi / 2))) := by
    filter_upwards [hIoo] with r hr
    have hcont : Continuous fun θ : ℝ ↦ F r θ := by
      refine Continuous.mul (by fun_prop) (Continuous.cpow ?_ continuous_const fun θ ↦ ?_)
      · fun_prop
      · refine Or.inl ?_
        have harg : -2 * I * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * I := by push_cast; ring
        rw [add_re, one_re, harg, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          exp_ofReal_mul_I_re]
        nlinarith [hr.1, hr.2, Real.neg_one_le_cos (-2 * θ)]
    rw [uIoc_of_le (by linarith [Real.pi_pos])]
    exact (hcont.intervalIntegrable _ _).aestronglyMeasurable
  have h_bound : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ᵐ θ ∂volume, θ ∈ Ι (-Real.pi / 2) (Real.pi / 2) →
      ‖F r θ‖ ≤ bound θ := by
    filter_upwards [hIoo] with r hr
    rw [ae_iff]
    have hsub : {θ : ℝ | ¬(θ ∈ Ι (-Real.pi / 2) (Real.pi / 2) → ‖F r θ‖ ≤ bound θ)} ⊆
        {Real.pi / 2} := by
      intro θ hθ
      simp only [mem_ofPred_eq, not_imp, not_le] at hθ
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      rcases eq_or_lt_of_le hθ.1.2 with rfl | hlt
      · rfl
      · exfalso
        have hθ_oo : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨hθ.1.1, hlt⟩
        have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_oo.1], hlt⟩
        dsimp only [F] at hθ
        rw [integrand_rewrite_for_limit ν lam hr.1 hr.2 hθ_oo] at hθ
        set w : ℂ := ((1 + r) * Real.cos θ : ℂ) + I * ((1 - r) * Real.sin θ)
        have hexp_le : ‖exp (-I * lam * θ)‖ ≤ Real.exp (|lam.im| * (Real.pi / 2)) := by
          rw [norm_exp]
          refine Real.exp_le_exp.mpr ?_
          have hre : (-I * lam * (θ : ℂ)).re = lam.im * θ := by simp [mul_assoc]
          rw [hre]
          have hθ_abs : |θ| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [hθ_oo.1], hlt.le⟩
          calc lam.im * θ ≤ |lam.im * θ| := le_abs_self _
            _ = |lam.im| * |θ| := abs_mul _ _
            _ ≤ |lam.im| * (Real.pi / 2) := by gcongr
        have hw_re : Real.cos θ ≤ ‖w‖ := by
          have hwre : w.re = (1 + r) * Real.cos θ := by
            have h1c : ((1 + r) * Real.cos θ : ℂ) = (((1 + r) * Real.cos θ : ℝ) : ℂ) := by
              push_cast; rfl
            have h2c : ((1 - r) * Real.sin θ : ℂ) = (((1 - r) * Real.sin θ : ℝ) : ℂ) := by
              push_cast; rfl
            dsimp only [w]
            rw [h1c, h2c, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]
            ring
          calc Real.cos θ ≤ (1 + r) * Real.cos θ := by nlinarith [hr.1, hcos]
            _ = w.re := hwre.symm
            _ ≤ ‖w‖ := re_le_norm w
        have hw_upper : ‖w‖ ≤ 2 := by
          have hw_prod : w = exp (I * θ) * (1 + (r : ℂ) * exp (-2 * I * θ)) := by
            have hexp1 : exp (I * θ) = (Real.cos θ : ℂ) + I * Real.sin θ := by
              rw [mul_comm I θ, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
              ring
            have hexp2 : exp (I * θ) * exp (-2 * I * θ) = (Real.cos θ : ℂ) - I * Real.sin θ := by
              rw [← exp_add, show I * (θ : ℂ) + -2 * I * θ = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
                exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, ofReal_neg]
              ring
            rw [mul_add, mul_one, mul_left_comm (exp (I * θ)) (r : ℂ), hexp2, hexp1]
            dsimp only [w]
            ring
          have hexp_n1 : ‖exp (I * (θ : ℂ))‖ = 1 := by
            rw [mul_comm, norm_exp_ofReal_mul_I]
          have hexp_n2 : ‖exp (-2 * I * (θ : ℂ))‖ = 1 := by
            rw [show -2 * I * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * I by push_cast; ring,
              norm_exp_ofReal_mul_I]
          rw [hw_prod, norm_mul, hexp_n1, one_mul]
          calc ‖1 + (r : ℂ) * exp (-2 * I * θ)‖
              ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * exp (-2 * I * θ)‖ := norm_add_le _ _
            _ = 1 + r * 1 := by
                rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hexp_n2]
            _ ≤ 2 := by linarith [hr.2]
        have hrpow_le : ‖w‖ ^ ν.re ≤ max ((2 : ℝ) ^ ν.re) 1 * (1 + (Real.cos θ) ^ ν.re) := by
          rcases le_or_gt 0 ν.re with hnn | hneg
          · calc ‖w‖ ^ ν.re ≤ (2 : ℝ) ^ ν.re := Real.rpow_le_rpow (norm_nonneg w) hw_upper hnn
              _ ≤ max ((2 : ℝ) ^ ν.re) 1 * 1 := by
                  rw [mul_one]; exact le_max_left _ _
              _ ≤ max ((2 : ℝ) ^ ν.re) 1 * (1 + (Real.cos θ) ^ ν.re) := by
                  gcongr; linarith [Real.rpow_nonneg hcos.le ν.re]
          · calc ‖w‖ ^ ν.re ≤ (Real.cos θ) ^ ν.re :=
                  Real.rpow_le_rpow_of_nonpos hcos hw_re hneg.le
              _ ≤ 1 * (1 + (Real.cos θ) ^ ν.re) := by linarith
              _ ≤ max ((2 : ℝ) ^ ν.re) 1 * (1 + (Real.cos θ) ^ ν.re) := by
                  gcongr; exact le_max_right _ _
        have harg_inv : (Real.exp (w.arg * ν.im))⁻¹ ≤ Real.exp (Real.pi * |ν.im|) := by
          rw [← Real.exp_neg, Real.exp_le_exp]
          have h1 : |w.arg * ν.im| ≤ Real.pi * |ν.im| := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_arg_le_pi w) (abs_nonneg _)
          linarith [neg_abs_le (w.arg * ν.im)]
        have hw_cpow : ‖w ^ ν‖ ≤ max ((2 : ℝ) ^ ν.re) 1 * Real.exp (Real.pi * |ν.im|) *
            (1 + (Real.cos θ) ^ ν.re) := by
          calc ‖w ^ ν‖ ≤ ‖w‖ ^ ν.re / Real.exp (w.arg * ν.im) := norm_cpow_le w ν
            _ = ‖w‖ ^ ν.re * (Real.exp (w.arg * ν.im))⁻¹ := div_eq_mul_inv _ _
            _ ≤ ‖w‖ ^ ν.re * Real.exp (Real.pi * |ν.im|) :=
                mul_le_mul_of_nonneg_left harg_inv (Real.rpow_nonneg (norm_nonneg w) _)
            _ ≤ (max ((2 : ℝ) ^ ν.re) 1 * (1 + (Real.cos θ) ^ ν.re)) *
                  Real.exp (Real.pi * |ν.im|) := by gcongr
            _ = max ((2 : ℝ) ^ ν.re) 1 * Real.exp (Real.pi * |ν.im|) *
                  (1 + (Real.cos θ) ^ ν.re) := by ring
        have hle : ‖exp (-I * lam * θ) * w ^ ν‖ ≤ bound θ := by
          rw [norm_mul]
          calc ‖exp (-I * lam * θ)‖ * ‖w ^ ν‖
              ≤ Real.exp (|lam.im| * (Real.pi / 2)) *
                  (max ((2 : ℝ) ^ ν.re) 1 * Real.exp (Real.pi * |ν.im|) *
                    (1 + (Real.cos θ) ^ ν.re)) :=
                  mul_le_mul hexp_le hw_cpow (norm_nonneg _) (by positivity)
            _ = bound θ := by dsimp [bound, M]; ring
        exact hθ.2.not_ge hle
    exact measure_mono_null hsub (measure_singleton _)
  have bound_int : IntervalIntegrable bound volume (-Real.pi / 2) (Real.pi / 2) :=
    (intervalIntegrable_const.add
      (intervalIntegrable_cos_rpow_neg_pi_div_two_pi_div_two hν)).const_mul M
  have h_lim : ∀ᵐ θ ∂volume, θ ∈ Ι (-Real.pi / 2) (Real.pi / 2) →
      Tendsto (fun r ↦ F r θ) (𝓝[<] 1) (𝓝 (f θ)) := by
    rw [ae_iff]
    have hsub : {θ : ℝ | ¬(θ ∈ Ι (-Real.pi / 2) (Real.pi / 2) →
        Tendsto (fun r ↦ F r θ) (𝓝[<] 1) (𝓝 (f θ)))} ⊆ {Real.pi / 2} := by
      intro θ hθ
      simp only [mem_ofPred_eq, not_imp] at hθ
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      rcases eq_or_lt_of_le hθ.1.2 with rfl | hlt
      · rfl
      · exfalso
        have hθ_oo : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨hθ.1.1, hlt⟩
        have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_oo.1], hlt⟩
        have hev : (fun r ↦ F r θ) =ᶠ[𝓝[<] 1]
            fun r ↦ exp (-I * lam * θ) *
              (((1 + r) * Real.cos θ : ℂ) + I * ((1 - r) * Real.sin θ)) ^ ν := by
          filter_upwards [hIoo] with r hr
          exact integrand_rewrite_for_limit ν lam hr.1 hr.2 hθ_oo
        have ht_base : Tendsto
            (fun r : ℝ ↦ (((1 + r) * Real.cos θ : ℂ) + I * ((1 - r) * Real.sin θ)))
            (𝓝[<] 1) (𝓝 ((2 * Real.cos θ : ℝ) : ℂ)) := by
          have hc : Continuous fun r : ℝ ↦
              (((1 + r) * Real.cos θ : ℂ) + I * ((1 - r) * Real.sin θ)) := by fun_prop
          have ht1 := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
          simpa [one_add_one_eq_two] using ht1
        have ht_cpow : Tendsto
            (fun r : ℝ ↦ (((1 + r) * Real.cos θ : ℂ) + I * ((1 - r) * Real.sin θ)) ^ ν)
            (𝓝[<] 1) (𝓝 (((2 * Real.cos θ : ℝ) : ℂ) ^ ν)) :=
          (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (by positivity))).tendsto.comp ht_base
        have ht_all := ht_cpow.const_mul (exp (-I * lam * θ))
        rw [ofReal_mul, ofReal_mul_cpow zero_le_two _ ν, ofReal_ofNat] at ht_all
        have hf_eq : exp (-I * lam * θ) * ((2 : ℂ) ^ ν * (Real.cos θ : ℂ) ^ ν) = f θ := by
          dsimp [f]; ring
        rw [hf_eq] at ht_all
        exact hθ.2 (ht_all.congr' hev.symm)
    exact measure_mono_null hsub (measure_singleton _)
  have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
    bound_int h_lim
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  have hc_neg : Continuous fun θ : ℝ ↦ exp (-I * lam * θ) * (2 : ℂ) ^ ν := by fun_prop
  have hL_int : IntervalIntegrable f volume (-Real.pi / 2) 0 :=
    (intervalIntegrable_cos_cpow hν ⟨le_rfl, by linarith⟩
      ⟨by linarith, hpi⟩).continuousOn_mul hc_neg.continuousOn
  have hR_int : IntervalIntegrable f volume 0 (Real.pi / 2) :=
    (intervalIntegrable_cos_cpow hν ⟨by linarith, hpi⟩
      ⟨by linarith, le_rfl⟩).continuousOn_mul hc_neg.continuousOn
  have hneg : ∫ θ in (-Real.pi / 2)..(0 : ℝ), f θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), exp (I * lam * θ) * (2 : ℂ) ^ ν * (Real.cos θ : ℂ) ^ ν := by
    have hcomp := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi / 2) f).symm
    rw [neg_zero, show -(Real.pi / 2) = -Real.pi / 2 by ring] at hcomp
    rw [hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [f]
    rw [Real.cos_neg, ofReal_neg]
    congr 2; ring_nf
  have hsplit : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f θ =
      (2 : ℂ) ^ (ν + 1) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ : ℂ) ^ ν * cos (lam * θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hL_int hR_int, hneg]
    have hR1 : IntervalIntegrable
        (fun θ : ℝ ↦ exp (I * lam * θ) * (2 : ℂ) ^ ν * (Real.cos θ : ℂ) ^ ν)
        volume 0 (Real.pi / 2) := by
      have hc_pos : Continuous fun θ : ℝ ↦ exp (I * lam * θ) * (2 : ℂ) ^ ν := by fun_prop
      refine ((intervalIntegrable_cos_cpow hν ⟨by linarith, hpi⟩
        ⟨by linarith, le_rfl⟩).continuousOn_mul hc_pos.continuousOn).congr ?_
      intro θ _; ring
    rw [← intervalIntegral.integral_add hR1 hR_int]
    have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        (exp (I * lam * θ) * (2 : ℂ) ^ ν * (Real.cos θ : ℂ) ^ ν + f θ)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (2 : ℂ) ^ (ν + 1) * ((Real.cos θ : ℂ) ^ ν * cos (lam * θ)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp [f]
      rw [cpow_add _ _ two_ne_zero, cpow_one, Complex.cos]
      have harg : exp (I * lam * θ) + exp (-I * lam * θ) =
          exp (lam * θ * I) + exp (-(lam * θ) * I) := by
        congr 1 <;> congr 1 <;> ring
      calc exp (I * lam * θ) * (2 : ℂ) ^ ν * (Real.cos θ : ℂ) ^ ν +
            exp (-I * lam * θ) * (2 : ℂ) ^ ν * (Real.cos θ : ℂ) ^ ν
          = (2 : ℂ) ^ ν * (Real.cos θ : ℂ) ^ ν * (exp (I * lam * θ) + exp (-I * lam * θ)) := by
            ring
        _ = (2 : ℂ) ^ ν * (Real.cos θ : ℂ) ^ ν *
              (exp (lam * θ * I) + exp (-(lam * θ) * I)) := by rw [harg]
        _ = (2 : ℂ) ^ ν * 2 * ((Real.cos θ : ℂ) ^ ν *
              ((exp (lam * θ * I) + exp (-(lam * θ) * I)) / 2)) := by ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  rwa [← hsplit]

private lemma tendsto_rhs_cauchy_beta {ν μ : ℂ} (hν : -1 < ν.re) (hμ : 0 < μ.re) :
    Tendsto
      (fun r : ℝ ↦ sin (Real.pi * μ) *
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (μ - 1) * (1 - (r : ℂ) * t) ^ ν)
      (𝓝[<] 1)
      (𝓝 (sin (Real.pi * μ) * betaIntegral μ (ν + 1))) := by
  let F : ℝ → ℝ → ℂ := fun r t ↦ (t : ℂ) ^ (μ - 1) * (1 - (r : ℂ) * t) ^ ν
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (μ - 1) * (1 - (t : ℂ)) ^ ((ν + 1) - 1)
  let bound : ℝ → ℝ := fun t ↦ t ^ (μ.re - 1) + t ^ (μ.re - 1) * (1 - t) ^ ν.re
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hF_meas : ∀ᶠ r in 𝓝[<] (1 : ℝ), AEStronglyMeasurable (F r) (volume.restrict (Ι 0 1)) := by
    filter_upwards [hIoo] with r hr
    have hcont : ContinuousOn (F r) (Ioo 0 1) := by
      intro t ht
      have h1rt : (1 - (r : ℂ) * t) ∈ slitPlane := by
        rw [show (1 - (r : ℂ) * t) = ((1 - r * t : ℝ) : ℂ) by push_cast; rfl]
        exact ofReal_mem_slitPlane.mpr (by nlinarith [ht.1, ht.2, hr.1, hr.2])
      exact ((((continuous_ofReal.continuousAt.cpow continuousAt_const
        (ofReal_mem_slitPlane.mpr ht.1)).mul
        ((continuousAt_const.sub (continuousAt_const.mul continuous_ofReal.continuousAt)).cpow
          continuousAt_const h1rt)))).continuousWithinAt
    rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have h_bound : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖F r t‖ ≤ bound t := by
    filter_upwards [hIoo] with r hr
    rw [ae_iff]
    have hsub : {t : ℝ | ¬(t ∈ Ι (0 : ℝ) 1 → ‖F r t‖ ≤ bound t)} ⊆ {1} := by
      intro t ht
      simp only [mem_ofPred_eq, not_imp, not_le] at ht
      rw [uIoc_of_le zero_le_one] at ht
      rcases eq_or_lt_of_le ht.1.2 with rfl | hlt
      · rfl
      · exfalso
        have ht0 : 0 < t := ht.1.1
        have h1rt : 0 < 1 - r * t := by nlinarith [hr.1, hr.2, ht0, hlt]
        have h1t : 0 < 1 - t := by linarith
        have hnorm : ‖F r t‖ = t ^ (μ.re - 1) * (1 - r * t) ^ ν.re := by
          dsimp only [F]
          have hrt_eq : (1 - (r : ℂ) * t) = ((1 - r * t : ℝ) : ℂ) := by push_cast; rfl
          rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, hrt_eq,
            norm_cpow_eq_rpow_re_of_pos h1rt, sub_re, one_re]
        have hfac : (1 - r * t) ^ ν.re ≤ 1 + (1 - t) ^ ν.re := by
          rcases le_or_gt 0 ν.re with hnn | hneg
          · have hle1 : (1 - r * t) ^ ν.re ≤ 1 :=
              Real.rpow_le_one h1rt.le (by nlinarith [hr.1, ht0]) hnn
            linarith [Real.rpow_nonneg h1t.le ν.re]
          · have hle2 : (1 - r * t) ^ ν.re ≤ (1 - t) ^ ν.re :=
              Real.rpow_le_rpow_of_nonpos h1t (by nlinarith [hr.2, ht0]) hneg.le
            linarith
        have hle : ‖F r t‖ ≤ bound t := by
          rw [hnorm]
          dsimp only [bound]
          calc t ^ (μ.re - 1) * (1 - r * t) ^ ν.re
              ≤ t ^ (μ.re - 1) * (1 + (1 - t) ^ ν.re) :=
                  mul_le_mul_of_nonneg_left hfac (Real.rpow_nonneg ht0.le _)
            _ = t ^ (μ.re - 1) + t ^ (μ.re - 1) * (1 - t) ^ ν.re := by ring
        exact ht.2.not_ge hle
    exact measure_mono_null hsub (measure_singleton _)
  have bound_int : IntervalIntegrable bound volume 0 1 := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (μ.re - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (μ.re - 1) * (1 - t) ^ ν.re) volume 0 1 := by
      simpa using TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hμ (by linarith : 0 < ν.re + 1)
        (u := 0) (v := 1)
    exact h1.add h2
  have h_lim : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → Tendsto (fun r ↦ F r t) (𝓝[<] 1) (𝓝 (f t)) := by
    rw [ae_iff]
    have hsub : {t : ℝ | ¬(t ∈ Ι (0 : ℝ) 1 →
        Tendsto (fun r ↦ F r t) (𝓝[<] 1) (𝓝 (f t)))} ⊆ {1} := by
      intro t ht
      simp only [mem_ofPred_eq, not_imp] at ht
      rw [uIoc_of_le zero_le_one] at ht
      rcases eq_or_lt_of_le ht.1.2 with rfl | hlt
      · rfl
      · exfalso
        have h1t : (1 - (t : ℂ)) ∈ slitPlane := by
          rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl]
          exact ofReal_mem_slitPlane.mpr (by linarith)
        have hc : ContinuousAt (fun r : ℝ ↦ (1 - (r : ℂ) * t) ^ ν) 1 := by
          have hc1 : ContinuousAt (fun r : ℝ ↦ (1 - (r : ℂ) * t)) 1 := by fun_prop
          exact hc1.cpow continuousAt_const (by simpa using h1t)
        have ht1 : Tendsto (fun r : ℝ ↦ (t : ℂ) ^ (μ - 1) * (1 - (r : ℂ) * t) ^ ν)
            (𝓝[<] 1) (𝓝 ((t : ℂ) ^ (μ - 1) * (1 - (t : ℂ)) ^ ν)) := by
          simpa using (hc.tendsto.mono_left nhdsWithin_le_nhds).const_mul ((t : ℂ) ^ (μ - 1))
        apply ht.2
        simpa [F, f] using ht1
    exact measure_mono_null hsub (measure_singleton _)
  have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
    bound_int h_lim
  exact ht.const_mul (sin (Real.pi * μ))

/-- **Cauchy's Beta–Cosine integral (complex form)**: for `ν : ℂ` with `-1 < ν.re` and every
`lam : ℂ`,
`∫ θ in 0..(π / 2), (Real.cos θ : ℂ) ^ ν * Complex.cos (lam * θ) =`
`π * Gamma (ν + 1) / (2 ^ (ν + 1) * Gamma ((ν + lam) / 2 + 1) * Gamma ((ν - lam) / 2 + 1))`. -/
theorem integral_cos_cpow_mul_cos {ν : ℂ} (hν : -1 < ν.re) (lam : ℂ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ : ℂ) ^ ν * cos (lam * θ) =
      (Real.pi : ℂ) * Gamma (ν + 1) /
        ((2 : ℂ) ^ (ν + 1) * Gamma ((ν + lam) / 2 + 1) * Gamma ((ν - lam) / 2 + 1)) := by
  let L : ℂ → ℂ := fun w ↦
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ : ℂ) ^ ν * cos (w * θ)
  let R : ℂ → ℂ := fun w ↦
    (Real.pi : ℂ) * Gamma (ν + 1) /
      ((2 : ℂ) ^ (ν + 1) * Gamma ((ν + w) / 2 + 1) * Gamma ((ν - w) / 2 + 1))
  let U : Set ℂ := {w : ℂ | ν.re < w.re ∧ w.re < ν.re + 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re (continuous_const.add continuous_const))
  have h_strip : ∀ w ∈ U, L w = R w := by
    intro w hw
    set μ : ℂ := (w - ν) / 2
    have hμ_pos : 0 < μ.re := by
      simp only [μ, div_ofNat_re, sub_re]
      linarith [hw.1]
    have hμ_lt : μ.re < 1 := by
      simp only [μ, div_ofNat_re, sub_re]
      linarith [hw.2]
    have h1μ_pos : 0 < (1 - μ).re := by simp only [sub_re, one_re]; linarith
    have hev_eq : ∀ᶠ r : ℝ in 𝓝[<] 1,
        (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          exp (-2 * I * μ * θ) * (1 + r * exp (-2 * I * θ)) ^ ν) =
          sin (Real.pi * μ) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (μ - 1) * (1 - (r : ℂ) * t) ^ ν := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact (hasSum_integral_cexp_mul_one_add_mul_cexp_cpow ν hμ_pos hr.1.le hr.2).unique
        (hasSum_integral_cpow_mul_one_sub_mul_cpow ν hμ_pos hr.1.le hr.2)
    have htL := tendsto_lhs_cauchy_beta hν w
    have htR := tendsto_rhs_cauchy_beta (ν := ν) hν hμ_pos
    have hlim_eq : (2 : ℂ) ^ (ν + 1) * L w = sin (Real.pi * μ) * betaIntegral μ (ν + 1) :=
      tendsto_nhds_unique htL (htR.congr' (hev_eq.mono fun _ h ↦ h.symm))
    have hν1_pos : 0 < (ν + 1).re := by simp only [add_re, one_re]; linarith
    rw [betaIntegral_eq_Gamma_mul_div μ (ν + 1) hμ_pos hν1_pos] at hlim_eq
    have hrefl := Gamma_mul_Gamma_one_sub μ
    have hGμ : Gamma μ ≠ 0 := Gamma_ne_zero_of_re_pos hμ_pos
    have hG1μ : Gamma (1 - μ) ≠ 0 := Gamma_ne_zero_of_re_pos h1μ_pos
    have hsin_ne : sin (Real.pi * μ) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hrefl
      exact mul_ne_zero hGμ hG1μ hrefl
    have hsin_G : sin (Real.pi * μ) * Gamma μ = (Real.pi : ℂ) / Gamma (1 - μ) :=
      eq_div_of_mul_eq hG1μ (by linear_combination (eq_div_iff hsin_ne).mp hrefl)
    have h2pow : (2 : ℂ) ^ (ν + 1) ≠ 0 :=
      (cpow_ne_zero_iff.mpr (Or.inl two_ne_zero))
    have hadd : μ + (ν + 1) = (ν + w) / 2 + 1 := by simp only [μ]; ring
    have hsub : 1 - μ = (ν - w) / 2 + 1 := by simp only [μ]; ring
    rw [← mul_div_assoc, ← mul_assoc, hsin_G, hadd, hsub] at hlim_eq
    change (2 : ℂ) ^ (ν + 1) * L w = _ at hlim_eq
    have hLw : L w = ((Real.pi : ℂ) / Gamma ((ν - w) / 2 + 1) * Gamma (ν + 1) /
        Gamma ((ν + w) / 2 + 1)) / (2 : ℂ) ^ (ν + 1) := by
      rw [← hlim_eq, mul_div_cancel_left₀ _ h2pow]
    rw [hLw]
    dsimp only [R]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hmem : ν + 1 ∈ U := by
    simp only [U, mem_ofPred_eq, add_re, one_re]
    constructor <;> linarith
  have hfreq : ∃ᶠ w in 𝓝[≠] (ν + 1), L w = R w := by
    have hev : ∀ᶠ w in 𝓝[≠] (ν + 1), L w = R w :=
      mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (hU_open.mem_nhds hmem) h_strip)
    exact hev.frequently
  exact congrFun ((analyticOnNhd_integral_cos_cpow_mul_cos hν).eq_of_frequently_eq
    (analyticOnNhd_rhs_cauchy_beta ν) hfreq) lam

end Complex

namespace Real

/-- **Cauchy's Beta–Cosine integral (real form)**: for `ν : ℝ` with `-1 < ν` and every `lam : ℝ`,
`∫ θ in 0..(π / 2), Real.cos θ ^ ν * Real.cos (lam * θ) =`
`π * Gamma (ν + 1) / (2 ^ (ν + 1) * Gamma ((ν + lam) / 2 + 1) * Gamma ((ν - lam) / 2 + 1))`. -/
theorem integral_cos_rpow_mul_cos {ν : ℝ} (hν : -1 < ν) (lam : ℝ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), cos θ ^ ν * cos (lam * θ) =
      π * Gamma (ν + 1) /
        ((2 : ℝ) ^ (ν + 1) * Gamma ((ν + lam) / 2 + 1) * Gamma ((ν - lam) / 2 + 1)) := by
  have hC := Complex.integral_cos_cpow_mul_cos (ν := (ν : ℂ)) (by simpa using hν) (lam : ℂ)
  have hpi : 0 ≤ π / 2 := by positivity
  have hint : (∫ θ in (0 : ℝ)..(π / 2), ((cos θ ^ ν * cos (lam * θ) : ℝ) : ℂ)) =
      ∫ θ in (0 : ℝ)..(π / 2), (cos θ : ℂ) ^ (ν : ℂ) * Complex.cos ((lam : ℂ) * θ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hpi] at hθ
    have hcos_nn : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hcos_nn, Complex.ofReal_cos]
    push_cast
    rfl
  rw [← hint, intervalIntegral.integral_ofReal] at hC
  have hrhs : (Real.pi : ℂ) * Complex.Gamma ((ν : ℂ) + 1) /
      ((2 : ℂ) ^ ((ν : ℂ) + 1) * Complex.Gamma (((ν : ℂ) + lam) / 2 + 1) *
        Complex.Gamma (((ν : ℂ) - lam) / 2 + 1)) =
      ((π * Gamma (ν + 1) /
        ((2 : ℝ) ^ (ν + 1) * Gamma ((ν + lam) / 2 + 1) * Gamma ((ν - lam) / 2 + 1)) : ℝ) : ℂ) := by
    rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl,
      show ((ν : ℂ) + lam) / 2 + 1 = (((ν + lam) / 2 + 1 : ℝ) : ℂ) by push_cast; rfl,
      show ((ν : ℂ) - lam) / 2 + 1 = (((ν - lam) / 2 + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_cpow zero_le_two]
    push_cast
    rfl
  rw [hrhs] at hC
  exact Complex.ofReal_injective hC

end Real

/-! ### Part 2: Watson's Bessel Product Integral Formula -/

namespace Complex

private lemma summable_norm_besselJ_series (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Summable fun m : ℕ ↦
      ‖(-1 : ℂ) ^ m * (z / 2) ^ (2 * (m : ℂ) + ν) / (m.factorial * Gamma (m + ν + 1))‖ := by
  obtain ⟨K, hK⟩ := exists_nat_ge (1 - (ν.re + 1))
  have hK1 : 1 ≤ (ν + K + 1).re := by
    simp only [add_re, natCast_re, one_re]
    linarith
  have hGne : Gamma (ν + K + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have hGpos : 0 < ‖Gamma (ν + K + 1)‖ := norm_pos_iff.mpr hGne
  let C : ℝ := ‖(z / 2) ^ ν‖ / ‖Gamma (ν + K + 1)‖
  rw [← summable_nat_add_iff K]
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((Real.summable_pow_div_factorial (‖(z / 2) ^ 2‖)).comp_injective
      (add_left_injective K)).mul_left C)
  have hpow : (z / 2) ^ (2 * ((k + K : ℕ) : ℂ) + ν) =
      (z / 2) ^ ν * ((z / 2) ^ 2) ^ (k + K) := by
    rw [show 2 * ((k + K : ℕ) : ℂ) + ν = ν + ((2 * (k + K) : ℕ) : ℂ) by push_cast; ring,
      cpow_add _ _ hz2, cpow_natCast, pow_mul]
  have hgam : ‖Gamma (ν + K + 1)‖ ≤ ‖Gamma ((k + K : ℕ) + ν + 1)‖ := by
    simpa [add_assoc, add_comm, add_left_comm] using
      norm_Gamma_le_norm_Gamma_add_of_one_le_re hK1 k
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, hpow, norm_mul, norm_pow]
  calc ‖(z / 2) ^ ν‖ * ‖(z / 2) ^ 2‖ ^ (k + K) /
        (((k + K).factorial : ℝ) * ‖Gamma ((k + K : ℕ) + ν + 1)‖)
      ≤ ‖(z / 2) ^ ν‖ * ‖(z / 2) ^ 2‖ ^ (k + K) /
          (((k + K).factorial : ℝ) * ‖Gamma (ν + K + 1)‖) := by gcongr
    _ = C * (‖(z / 2) ^ 2‖ ^ (k + K) / ((k + K).factorial : ℝ)) := by
        dsimp [C]; ring

private lemma one_div_Gamma_add_nat_eq_prod_Ico_mul_one_div_Gamma (x : ℂ) {a b : ℕ}
    (hab : a ≤ b) :
    (Gamma (x + a))⁻¹ = (∏ j ∈ Finset.Ico a b, (x + j)) * (Gamma (x + b))⁻¹ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.prod_Ico_succ_top hab, ih, mul_assoc]
    congr 1
    rw [Nat.cast_succ, ← add_assoc]
    exact one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (x + b)

private lemma chuVandermonde_poly {R : Type*} [CommRing R] (N : ℕ) (x y : R) :
    ∑ m ∈ Finset.range (N + 1), (N.choose m : R) *
        (∏ j ∈ Finset.Ico m N, (x + j)) * (∏ j ∈ Finset.Ico (N - m) N, (y + j)) =
      ∏ j ∈ Finset.Ico N (2 * N), (x + y - 1 + j) := by
  induction N generalizing x y with
  | zero => simp
  | succ N ih =>
    let A : ℕ → R := fun m ↦
      (∏ j ∈ Finset.Ico m (N + 1), (x + j)) * (∏ j ∈ Finset.Ico (N + 1 - m) (N + 1), (y + j))
    have hsplit : ∑ m ∈ Finset.range (N + 2), ((N + 1).choose m : R) * A m =
        (∑ m ∈ Finset.range (N + 1), (N.choose m : R) * A m) +
          ∑ k ∈ Finset.range (N + 1), (N.choose k : R) * A (k + 1) := by
      rw [Finset.sum_range_succ' (fun m ↦ ((N + 1).choose m : R) * A m) (N + 1)]
      have hsucc : ∑ k ∈ Finset.range (N + 1), ((N + 1).choose (k + 1) : R) * A (k + 1) =
          (∑ k ∈ Finset.range (N + 1), (N.choose (k + 1) : R) * A (k + 1)) +
            ∑ k ∈ Finset.range (N + 1), (N.choose k : R) * A (k + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      have hshift : (∑ k ∈ Finset.range (N + 1), (N.choose (k + 1) : R) * A (k + 1)) +
          ((N + 1).choose 0 : R) * A 0 =
          ∑ m ∈ Finset.range (N + 1), (N.choose m : R) * A m := by
        rw [Finset.sum_range_succ (fun k ↦ (N.choose (k + 1) : R) * A (k + 1)) N,
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N), Nat.cast_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ' (fun m ↦ (N.choose m : R) * A m) N, Nat.choose_zero_right,
          Nat.choose_zero_right]
      rw [hsucc]
      linear_combination hshift
    have h1 : ∑ m ∈ Finset.range (N + 1), (N.choose m : R) * A m =
        (x + N) * ∏ j ∈ Finset.Ico N (2 * N), (x + (y + 1) - 1 + j) := by
      rw [← ih x (y + 1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hxm : ∏ j ∈ Finset.Ico m (N + 1), (x + j) =
          (x + N) * ∏ j ∈ Finset.Ico m N, (x + j) := by
        rw [Finset.prod_Ico_succ_top hm_le, mul_comm]
      have hym : ∏ j ∈ Finset.Ico (N + 1 - m) (N + 1), (y + j) =
          ∏ j ∈ Finset.Ico (N - m) N, (y + 1 + j) := by
        rw [show N + 1 - m = N - m + 1 by omega]
        refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Ico] at hj ⊢
          omega
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_Ico] at hj₁ hj₂
          omega
        · intro b hb
          rw [Finset.mem_Ico] at hb
          exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [Finset.mem_Ico] at hj
          have hj1 : 1 ≤ j := by omega
          have hj_eq : (j : R) = ((j - 1 : ℕ) : R) + 1 := by
            conv_lhs => rw [← Nat.sub_add_cancel hj1, Nat.cast_add, Nat.cast_one]
          rw [hj_eq]
          ring
      dsimp only [A]
      rw [hxm, hym]
      ring
    have h2 : ∑ k ∈ Finset.range (N + 1), (N.choose k : R) * A (k + 1) =
        (y + N) * ∏ j ∈ Finset.Ico N (2 * N), (x + 1 + y - 1 + j) := by
      rw [← ih (x + 1) y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hxk : ∏ j ∈ Finset.Ico (k + 1) (N + 1), (x + j) =
          ∏ j ∈ Finset.Ico k N, (x + 1 + j) := by
        refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Ico] at hj ⊢
          omega
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_Ico] at hj₁ hj₂
          omega
        · intro b hb
          rw [Finset.mem_Ico] at hb
          exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [Finset.mem_Ico] at hj
          have hj1 : 1 ≤ j := by omega
          have hj_eq : (j : R) = ((j - 1 : ℕ) : R) + 1 := by
            conv_lhs => rw [← Nat.sub_add_cancel hj1, Nat.cast_add, Nat.cast_one]
          rw [hj_eq]
          ring
      have hyk : ∏ j ∈ Finset.Ico (N + 1 - (k + 1)) (N + 1), (y + j) =
          (y + N) * ∏ j ∈ Finset.Ico (N - k) N, (y + j) := by
        rw [show N + 1 - (k + 1) = N - k by omega, Finset.prod_Ico_succ_top (Nat.sub_le N k),
          mul_comm]
      dsimp only [A]
      rw [hxk, hyk]
      ring
    have hp1 : ∏ j ∈ Finset.Ico N (2 * N), (x + (y + 1) - 1 + j) =
        ∏ j ∈ Finset.Ico (N + 1) (2 * N + 1), (x + y - 1 + j) := by
      refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro _ _ _ _ h; omega
      · intro b hb
        rw [Finset.mem_Ico] at hb
        exact ⟨b - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _
        push_cast
        ring
    have hp2 : ∏ j ∈ Finset.Ico N (2 * N), (x + 1 + y - 1 + j) =
        ∏ j ∈ Finset.Ico (N + 1) (2 * N + 1), (x + y - 1 + j) := by
      refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro _ _ _ _ h; omega
      · intro b hb
        rw [Finset.mem_Ico] at hb
        exact ⟨b - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _
        push_cast
        ring
    have hstep : ∏ j ∈ Finset.Ico (N + 1) (2 * (N + 1)), (x + y - 1 + j) =
        ((x + N) + (y + N)) * ∏ j ∈ Finset.Ico (N + 1) (2 * N + 1), (x + y - 1 + j) := by
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
        Finset.prod_Ico_succ_top (by omega : N + 1 ≤ 2 * N + 1), mul_comm]
      congr 1
      push_cast
      ring
    have hlhs : ∑ m ∈ Finset.range (N + 2), ((N + 1).choose m : R) *
        (∏ j ∈ Finset.Ico m (N + 1), (x + j)) *
        (∏ j ∈ Finset.Ico (N + 1 - m) (N + 1), (y + j)) =
        ∑ m ∈ Finset.range (N + 2), ((N + 1).choose m : R) * A m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [A]; ring
    rw [hlhs, hsplit, h1, h2, hp1, hp2, ← add_mul, ← hstep]

private lemma chuVandermonde_Gamma_sum {α β : ℂ} (hab : -1 < (α + β).re) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        (1 : ℂ) / (m.factorial * (N - m).factorial *
          Gamma (m + α + 1) * Gamma (N - m + β + 1)) =
      Gamma (2 * N + α + β + 1) /
        (N.factorial * Gamma (N + α + β + 1) * Gamma (N + α + 1) * Gamma (N + β + 1)) := by
  have hab' : -1 < α.re + β.re := by simpa only [add_re] using hab
  have h1 : ∀ m ∈ Finset.range (N + 1),
      (Gamma (m + α + 1))⁻¹ =
        (∏ j ∈ Finset.Ico m N, (α + 1 + j)) * (Gamma (N + α + 1))⁻¹ := by
    intro m hm
    have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simpa [add_assoc, add_comm, add_left_comm] using
      one_div_Gamma_add_nat_eq_prod_Ico_mul_one_div_Gamma (α + 1) hm_le
  have h2 : ∀ m ∈ Finset.range (N + 1),
      (Gamma (N - m + β + 1))⁻¹ =
        (∏ j ∈ Finset.Ico (N - m) N, (β + 1 + j)) * (Gamma (N + β + 1))⁻¹ := by
    intro m hm
    have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hcast : ((N - m : ℕ) : ℂ) = (N : ℂ) - m := Nat.cast_sub hm_le
    rw [← hcast]
    simpa [add_assoc, add_comm, add_left_comm] using
      one_div_Gamma_add_nat_eq_prod_Ico_mul_one_div_Gamma (β + 1) (Nat.sub_le N m)
  have h3 : (Gamma (N + α + β + 1))⁻¹ =
      (∏ j ∈ Finset.Ico N (2 * N), ((α + 1) + (β + 1) - 1 + j)) *
        (Gamma (2 * N + α + β + 1))⁻¹ := by
    have hI := one_div_Gamma_add_nat_eq_prod_Ico_mul_one_div_Gamma (α + β + 1)
      (by omega : N ≤ 2 * N)
    have hre1 : α + β + 1 + N = N + α + β + 1 := by ring
    have hre2 : α + β + 1 + ((2 * N : ℕ) : ℂ) = 2 * N + α + β + 1 := by push_cast; ring
    have hre3 : (∏ j ∈ Finset.Ico N (2 * N), (α + β + 1 + j)) =
        ∏ j ∈ Finset.Ico N (2 * N), ((α + 1) + (β + 1) - 1 + j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_; ring
    rw [hre1, hre2, hre3] at hI
    exact hI
  have hfac : ∀ m ∈ Finset.range (N + 1),
      ((N.choose m : ℂ) / (N.factorial : ℂ)) =
        1 / ((m.factorial : ℂ) * ((N - m).factorial : ℂ)) := by
    intro m hm
    have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hm1 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm2 : ((N - m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hN : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hch : (N.choose m : ℂ) * (m.factorial : ℂ) * ((N - m).factorial : ℂ) = N.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm_le
    field_simp [hm1, hm2, hN]
    linear_combination hch
  have hsum_eq : ∑ m ∈ Finset.range (N + 1),
      (1 : ℂ) / (m.factorial * (N - m).factorial * Gamma (m + α + 1) * Gamma (N - m + β + 1)) =
      ((N.factorial : ℂ) * Gamma (N + α + 1) * Gamma (N + β + 1))⁻¹ *
        ∑ m ∈ Finset.range (N + 1), (N.choose m : ℂ) *
          (∏ j ∈ Finset.Ico m N, (α + 1 + j)) * (∏ j ∈ Finset.Ico (N - m) N, (β + 1 + j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hfacm := hfac m hm
    have h1m := h1 m hm
    have h2m := h2 m hm
    calc (1 : ℂ) / (m.factorial * (N - m).factorial * Gamma (m + α + 1) * Gamma (N - m + β + 1))
        = (1 / ((m.factorial : ℂ) * ((N - m).factorial : ℂ))) *
            (Gamma (m + α + 1))⁻¹ * (Gamma (N - m + β + 1))⁻¹ := by
          simp only [div_eq_mul_inv, one_mul, mul_inv]
      _ = ((N.choose m : ℂ) / (N.factorial : ℂ)) *
            ((∏ j ∈ Finset.Ico m N, (α + 1 + j)) * (Gamma (N + α + 1))⁻¹) *
            ((∏ j ∈ Finset.Ico (N - m) N, (β + 1 + j)) * (Gamma (N + β + 1))⁻¹) := by
          rw [hfacm, h1m, h2m]
      _ = ((N.factorial : ℂ) * Gamma (N + α + 1) * Gamma (N + β + 1))⁻¹ *
            ((N.choose m : ℂ) * (∏ j ∈ Finset.Ico m N, (α + 1 + j)) *
              (∏ j ∈ Finset.Ico (N - m) N, (β + 1 + j))) := by
          rw [mul_inv, mul_inv, div_eq_mul_inv]
          ring
  rw [hsum_eq, chuVandermonde_poly N (α + 1) (β + 1)]
  have hG2N : Gamma (2 * N + α + β + 1) ≠ 0 := by
    refine Gamma_ne_zero_of_re_pos ?_
    simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
      one_re]
    linarith [Nat.cast_nonneg (α := ℝ) N, hab']
  have hprod_eq : ∏ j ∈ Finset.Ico N (2 * N), ((α + 1) + (β + 1) - 1 + j) =
      Gamma (2 * N + α + β + 1) / Gamma (N + α + β + 1) := by
    rw [div_eq_mul_inv, h3]
    calc (∏ j ∈ Finset.Ico N (2 * N), ((α + 1) + (β + 1) - 1 + j))
        = (Gamma (2 * N + α + β + 1) * (Gamma (2 * N + α + β + 1))⁻¹) *
            (∏ j ∈ Finset.Ico N (2 * N), ((α + 1) + (β + 1) - 1 + j)) := by
          rw [mul_inv_cancel₀ hG2N, one_mul]
      _ = Gamma (2 * N + α + β + 1) *
            ((∏ j ∈ Finset.Ico N (2 * N), ((α + 1) + (β + 1) - 1 + j)) *
              (Gamma (2 * N + α + β + 1))⁻¹) := by ring
  rw [hprod_eq]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma z_div_two_cpow_eq {z w : ℂ} :
    (z / 2) ^ w = z ^ w / (2 : ℂ) ^ w := by
  have h1 : z / 2 = ((2⁻¹ : ℝ) : ℂ) * z := by push_cast; ring
  rw [h1, ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 2⁻¹) z w,
    ofReal_inv, inv_cpow_ofReal_nonneg zero_le_two, ofReal_ofNat,
    div_eq_mul_inv, mul_comm]

/-- **Watson's Bessel product integral formula (complex form)**: for `α, β, z : ℂ` with
`-1 < (α + β).re` and `z ≠ 0`,
`besselJ α z * besselJ β z =`
`(2 / π) * ∫ θ in 0..(π / 2), besselJ (α + β) (2 * z * Real.cos θ) * cos ((α - β) * θ)`. -/
theorem besselJ_mul_besselJ_eq_integral {α β z : ℂ} (hab : -1 < (α + β).re) (hz : z ≠ 0) :
    besselJ α z * besselJ β z =
      (2 / (Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        besselJ (α + β) (2 * z * Real.cos θ) * cos ((α - β) * θ) := by
  have hab' : -1 < α.re + β.re := by simpa only [add_re] using hab
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  let F : ℕ → ℝ → ℂ := fun j θ ↦
    ((-1 : ℂ) ^ j * z ^ (2 * (j : ℂ) + (α + β)) / (j.factorial * Gamma (j + (α + β) + 1))) *
      ((Real.cos θ : ℂ) ^ (2 * (j : ℂ) + (α + β)) * cos ((α - β) * θ))
  let C₀ : ℝ := Real.exp (|(α - β).im| * (Real.pi / 2))
  let c : ℕ → ℝ := fun j ↦
    ‖(-1 : ℂ) ^ j * z ^ (2 * (j : ℂ) + (α + β)) / (j.factorial * Gamma (j + (α + β) + 1))‖
  let bound : ℕ → ℝ → ℝ := fun j θ ↦ c j * C₀ * (Real.cos θ) ^ (α + β).re
  have hF_meas : ∀ j : ℕ, AEStronglyMeasurable (F j) (volume.restrict (Ι 0 (Real.pi / 2))) := by
    intro j
    have hνj : -1 < (2 * (j : ℂ) + (α + β)).re := by
      simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero]
      linarith [Nat.cast_nonneg (α := ℝ) j, hab']
    have hi : IntervalIntegrable (F j) volume 0 (Real.pi / 2) :=
      ((intervalIntegrable_cos_cpow hνj ⟨by linarith, hpi⟩
        ⟨by linarith, le_rfl⟩).mul_continuousOn (Continuous.continuousOn (by fun_prop))).const_mul _
    rw [uIoc_of_le hpi]
    exact hi.aestronglyMeasurable
  have h_bound : ∀ j : ℕ, ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (Real.pi / 2) →
      ‖F j θ‖ ≤ bound j θ := by
    intro j
    rw [ae_iff]
    have hsub : {θ : ℝ | ¬(θ ∈ Ι (0 : ℝ) (Real.pi / 2) → ‖F j θ‖ ≤ bound j θ)} ⊆
        {Real.pi / 2} := by
      intro θ hθ
      simp only [mem_ofPred_eq, not_imp, not_le] at hθ
      rw [uIoc_of_le hpi] at hθ
      rcases eq_or_lt_of_le hθ.1.2 with rfl | hlt
      · rfl
      · exfalso
        have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1.1], hlt⟩
        have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
        have hpow_le : ‖(Real.cos θ : ℂ) ^ (2 * (j : ℂ) + (α + β))‖ ≤
            (Real.cos θ) ^ (α + β).re := by
          rw [norm_cpow_eq_rpow_re_of_pos hcos]
          simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero]
          rw [add_comm (2 * (j : ℝ)), Real.rpow_add hcos, show (2 : ℝ) * j = ((2 * j : ℕ) : ℝ) by
            push_cast; ring, Real.rpow_natCast]
          exact mul_le_of_le_one_right (Real.rpow_nonneg hcos.le _)
            (pow_le_one₀ hcos.le hcos1)
        have hcos_le : ‖cos ((α - β) * θ)‖ ≤ C₀ := by
          refine (norm_ccos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
          have him : ((α - β) * (θ : ℂ)).im = (α - β).im * θ := by simp
          rw [him, abs_mul, abs_of_nonneg hθ.1.1.le]
          exact mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)
        have hle : ‖F j θ‖ ≤ bound j θ := by
          dsimp only [F, bound, c]
          rw [norm_mul, norm_mul]
          calc ‖(-1 : ℂ) ^ j * z ^ (2 * (j : ℂ) + (α + β)) /
                  (j.factorial * Gamma (j + (α + β) + 1))‖ *
                (‖(Real.cos θ : ℂ) ^ (2 * (j : ℂ) + (α + β))‖ * ‖cos ((α - β) * θ)‖)
              ≤ c j * ((Real.cos θ) ^ (α + β).re * C₀) := by
                  gcongr
            _ = c j * C₀ * (Real.cos θ) ^ (α + β).re := by ring
        exact hθ.2.not_ge hle
    exact measure_mono_null hsub (measure_singleton _)
  have hc_sum : Summable c := by
    have hs := summable_norm_besselJ_series (α + β) (mul_ne_zero two_ne_zero hz)
    refine hs.congr fun j ↦ ?_
    simp only [c, mul_div_cancel_left₀ z two_ne_zero]
  have bound_summable : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (Real.pi / 2) →
      Summable fun j : ℕ ↦ bound j θ :=
    Filter.Eventually.of_forall fun θ _ ↦
      (hc_sum.mul_right C₀).mul_right ((Real.cos θ) ^ (α + β).re)
  have bound_int : IntervalIntegrable (fun θ : ℝ ↦ ∑' j : ℕ, bound j θ) volume
      0 (Real.pi / 2) := by
    have heq : (fun θ : ℝ ↦ ∑' j : ℕ, bound j θ) =
        fun θ : ℝ ↦ ((∑' j : ℕ, c j) * C₀) * (Real.cos θ) ^ (α + β).re := by
      ext θ
      dsimp only [bound]
      rw [← tsum_mul_right, ← tsum_mul_right]
    rw [heq]
    exact (Real.intervalIntegrable_cos_rpow hab ⟨by linarith, hpi⟩
      ⟨by linarith, le_rfl⟩).const_mul _
  have h_lim : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (Real.pi / 2) →
      HasSum (fun j : ℕ ↦ F j θ) (besselJ (α + β) (2 * z * Real.cos θ) * cos ((α - β) * θ)) := by
    rw [ae_iff]
    have hsub : {θ : ℝ | ¬(θ ∈ Ι (0 : ℝ) (Real.pi / 2) →
        HasSum (fun j : ℕ ↦ F j θ)
          (besselJ (α + β) (2 * z * Real.cos θ) * cos ((α - β) * θ)))} ⊆ {Real.pi / 2} := by
      intro θ hθ
      simp only [mem_ofPred_eq, not_imp] at hθ
      rw [uIoc_of_le hpi] at hθ
      rcases eq_or_lt_of_le hθ.1.2 with rfl | hlt
      · rfl
      · exfalso
        have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1.1], hlt⟩
        have hs := (hasSum_besselJ (α + β) (2 * z * Real.cos θ)).mul_right (cos ((α - β) * θ))
        refine hθ.2 (hs.congr_fun fun j ↦ ?_)
        dsimp only [F]
        have harg : 2 * z * (Real.cos θ : ℂ) / 2 = (Real.cos θ : ℂ) * z := by ring
        rw [harg, ofReal_mul_cpow hcos.le z (2 * (j : ℂ) + (α + β))]
        ring
    exact measure_mono_null hsub (measure_singleton _)
  have hdom := (intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    bound_summable bound_int h_lim).mul_left (2 / (Real.pi : ℂ))
  let a : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m * (z / 2) ^ (2 * (m : ℂ) + α) /
    (m.factorial * Gamma (m + α + 1))
  let b : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * (z / 2) ^ (2 * (n : ℂ) + β) /
    (n.factorial * Gamma (n + β + 1))
  have hcauchy : HasSum (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), a m * b (N - m))
      (besselJ α z * besselJ β z) := by
    have h := hasSum_sum_range_mul_of_summable_norm
      (summable_norm_besselJ_series α hz) (summable_norm_besselJ_series β hz)
    rwa [(hasSum_besselJ α z).tsum_eq, (hasSum_besselJ β z).tsum_eq] at h
  refine hcauchy.unique (hdom.congr_fun fun N ↦ ?_)
  have hF_eval : (2 / (Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(Real.pi / 2), F N θ =
      (-1 : ℂ) ^ N * (z / 2) ^ (2 * (N : ℂ) + (α + β)) *
        (Gamma (2 * N + α + β + 1) /
          (N.factorial * Gamma (N + α + β + 1) * Gamma (N + α + 1) * Gamma (N + β + 1))) := by
    have hνN : -1 < (2 * (N : ℂ) + (α + β)).re := by
      simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero]
      linarith [Nat.cast_nonneg (α := ℝ) N, hab']
    have hint := integral_cos_cpow_mul_cos hνN (α - β)
    have h1 : (2 * (N : ℂ) + (α + β) + (α - β)) / 2 + 1 = N + α + 1 := by ring
    have h2 : (2 * (N : ℂ) + (α + β) - (α - β)) / 2 + 1 = N + β + 1 := by ring
    rw [h1, h2] at hint
    have hF_const : (∫ θ in (0 : ℝ)..(Real.pi / 2), F N θ) =
        ((-1 : ℂ) ^ N * z ^ (2 * (N : ℂ) + (α + β)) /
          (N.factorial * Gamma (N + (α + β) + 1))) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            (Real.cos θ : ℂ) ^ (2 * (N : ℂ) + (α + β)) * cos ((α - β) * θ) :=
      intervalIntegral.integral_const_mul _ _
    rw [hF_const, hint]
    have h2pow : (2 : ℂ) ^ (2 * (N : ℂ) + (α + β) + 1) =
        (2 : ℂ) ^ (2 * (N : ℂ) + (α + β)) * 2 := by
      rw [cpow_add _ _ two_ne_zero, cpow_one]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hzdiv : z ^ (2 * (N : ℂ) + (α + β)) / (2 : ℂ) ^ (2 * (N : ℂ) + (α + β)) =
        (z / 2) ^ (2 * (N : ℂ) + (α + β)) :=
      z_div_two_cpow_eq.symm
    rw [h2pow]
    calc (2 / (Real.pi : ℂ)) *
          (((-1 : ℂ) ^ N * z ^ (2 * (N : ℂ) + (α + β)) /
            (N.factorial * Gamma (N + (α + β) + 1))) *
            ((Real.pi : ℂ) * Gamma (2 * N + (α + β) + 1) /
              ((2 : ℂ) ^ (2 * (N : ℂ) + (α + β)) * 2 *
                Gamma (N + α + 1) * Gamma (N + β + 1))))
        = (2 * (Real.pi : ℂ) / ((Real.pi : ℂ) * 2)) *
            ((-1 : ℂ) ^ N * (z ^ (2 * (N : ℂ) + (α + β)) /
              (2 : ℂ) ^ (2 * (N : ℂ) + (α + β))) *
              (Gamma (2 * N + α + β + 1) *
                (N.factorial : ℂ)⁻¹ * (Gamma (N + α + β + 1))⁻¹ *
                (Gamma (N + α + 1))⁻¹ * (Gamma (N + β + 1))⁻¹)) := by
            simp only [div_eq_mul_inv, mul_inv, add_assoc]
            ring
      _ = (-1 : ℂ) ^ N * (z / 2) ^ (2 * (N : ℂ) + (α + β)) *
            (Gamma (2 * N + α + β + 1) /
              (N.factorial * Gamma (N + α + β + 1) * Gamma (N + α + 1) * Gamma (N + β + 1))) := by
            rw [mul_comm (Real.pi : ℂ) 2, div_self (mul_ne_zero two_ne_zero hpi_ne), one_mul,
              hzdiv]
            simp only [div_eq_mul_inv, mul_inv]
            ring
  have hsum_N : ∑ m ∈ Finset.range (N + 1), a m * b (N - m) =
      (-1 : ℂ) ^ N * (z / 2) ^ (2 * (N : ℂ) + (α + β)) *
        ∑ m ∈ Finset.range (N + 1), (1 : ℂ) /
          (m.factorial * (N - m).factorial * Gamma (m + α + 1) * Gamma (N - m + β + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpow1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (N - m) = (-1 : ℂ) ^ N := by
      rw [← pow_add, add_comm, Nat.sub_add_cancel hm_le]
    have hcast : ((N - m : ℕ) : ℂ) = (N : ℂ) - m := Nat.cast_sub hm_le
    have hpow2 : (z / 2) ^ (2 * (m : ℂ) + α) * (z / 2) ^ (2 * ((N - m : ℕ) : ℂ) + β) =
        (z / 2) ^ (2 * (N : ℂ) + (α + β)) := by
      rw [← cpow_add _ _ hz2]
      congr 1
      rw [hcast]
      ring
    dsimp only [a, b]
    calc ((-1 : ℂ) ^ m * (z / 2) ^ (2 * (m : ℂ) + α) / (m.factorial * Gamma (m + α + 1))) *
          ((-1 : ℂ) ^ (N - m) * (z / 2) ^ (2 * ((N - m : ℕ) : ℂ) + β) /
            ((N - m).factorial * Gamma ((N - m : ℕ) + β + 1)))
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (N - m)) *
            ((z / 2) ^ (2 * (m : ℂ) + α) * (z / 2) ^ (2 * ((N - m : ℕ) : ℂ) + β)) *
            (1 / (m.factorial * (N - m).factorial *
              Gamma (m + α + 1) * Gamma (N - m + β + 1))) := by
            rw [hcast]
            simp only [div_eq_mul_inv, one_mul, mul_inv]
            ring
      _ = (-1 : ℂ) ^ N * (z / 2) ^ (2 * (N : ℂ) + (α + β)) *
            (1 / (m.factorial * (N - m).factorial *
              Gamma (m + α + 1) * Gamma (N - m + β + 1))) := by
            rw [hpow1, hpow2]
  rw [hF_eval, hsum_N, chuVandermonde_Gamma_sum hab N]

end Complex

namespace Real

/-- **Watson's Bessel product integral formula (real form)**: for `α, β, x : ℝ` with
`-1 < α + β` and `0 < x`,
`besselJ α x * besselJ β x =`
`(2 / π) * ∫ θ in 0..(π / 2), besselJ (α + β) (2 * x * Real.cos θ) * cos ((α - β) * θ)`. -/
theorem besselJ_mul_besselJ_eq_integral {α β x : ℝ} (hab : -1 < α + β) (hx : 0 < x) :
    besselJ α x * besselJ β x =
      (2 / π) * ∫ θ in (0 : ℝ)..(π / 2),
        besselJ (α + β) (2 * x * cos θ) * cos ((α - β) * θ) := by
  have hC := Complex.besselJ_mul_besselJ_eq_integral (α := (α : ℂ)) (β := (β : ℂ))
    (z := (x : ℂ)) (by simpa using hab) (Complex.ofReal_ne_zero.mpr hx.ne')
  have hpi : 0 ≤ π / 2 := by positivity
  have hint : (∫ θ in (0 : ℝ)..(π / 2),
      ((besselJ (α + β) (2 * x * cos θ) * cos ((α - β) * θ) : ℝ) : ℂ)) =
      ∫ θ in (0 : ℝ)..(π / 2),
        Complex.besselJ ((α : ℂ) + β) (2 * (x : ℂ) * Real.cos θ) *
          Complex.cos (((α : ℂ) - β) * θ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hpi] at hθ
    have hcos_nn : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have harg_nn : 0 ≤ 2 * x * cos θ := by positivity
    rw [Complex.ofReal_mul, ofReal_besselJ_of_nonneg (α + β) harg_nn, Complex.ofReal_cos]
    push_cast
    rfl
  rw [← ofReal_besselJ_of_pos α hx, ← ofReal_besselJ_of_pos β hx, ← Complex.ofReal_mul,
    ← hint, intervalIntegral.integral_ofReal] at hC
  have hrhs : (2 / (Real.pi : ℂ)) *
      ((∫ θ in (0 : ℝ)..(π / 2), besselJ (α + β) (2 * x * cos θ) * cos ((α - β) * θ) : ℝ) : ℂ) =
      (((2 / π) *
        ∫ θ in (0 : ℝ)..(π / 2), besselJ (α + β) (2 * x * cos θ) * cos ((α - β) * θ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hrhs] at hC
  exact Complex.ofReal_injective hC

end Real

end
