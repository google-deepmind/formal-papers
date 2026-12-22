/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaZeroCorrelation.ZeroCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StirlingRightHalf
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The Riemann–von Mangoldt Zero-Counting Formula and Argument Function `S(T)`

This module defines the horizontal logarithmic-derivative integral `riemannZetaHorizontalArg`, its
right-continuous limit `riemannZetaArg` (`S(T) = (1 / π) arg ζ(1 / 2 + i T)`), the smooth Stirling
main term `riemannVonMangoldtMain`, and the remainder `riemannVonMangoldtError`. Without assuming
the Riemann Hypothesis, it establishes the exact identity
`N(T) = θ(T) / π + 1 + S(T)` for all `T ≥ 0`, the real-analytic `O(1 / T)` Stirling expansion
`N(T) = (T / (2π)) log (T / (2πe)) + 7 / 8 + S(T) + R(T)` on `(0, ∞)` with explicit bound
`|R(T)| ≤ (3 + 2π) / (16π T) < 5 / (π T)` for all `T > 0`, the explicit Backlund bound
`|S(T)| ≤ 4 log T + 20` (`T ≥ 10`), and local boundedness, Borel measurability, and interval
integrability of `S(T)` and its short-interval increments `(S(t + h) - S(t))^2`.

## Main declarations

* `RiemannZeta.PairCorrelation.riemannZetaHorizontalArg`: horizontal logarithmic-derivative
  argument `-(1 / π) ∫_{1/2}^∞ Im(ζ'/ζ(σ + i t)) dσ`.
* `RiemannZeta.PairCorrelation.riemannZetaArg`: right-continuous argument function
  `S(T) = lim_{t → T⁺} riemannZetaHorizontalArg t`.
* `RiemannZeta.PairCorrelation.riemannVonMangoldtMain`,
  `RiemannZeta.PairCorrelation.riemannVonMangoldtMain_eq_sub`,
  `RiemannZeta.PairCorrelation.hasDerivAt_riemannVonMangoldtMain`,
  `RiemannZeta.PairCorrelation.analyticOnNhd_riemannVonMangoldtMain`,
  `RiemannZeta.PairCorrelation.continuousOn_riemannVonMangoldtMain`: smooth main term
  `(T / (2π)) log (T / (2πe)) + 7 / 8` and its derivative, real-analyticity, and continuity on
  `(0, ∞)`.
* `RiemannZeta.PairCorrelation.integral_Ioi_two_im_logDeriv_riemannZeta`,
  `RiemannZeta.PairCorrelation.integrableOn_Ioi_im_logDeriv_riemannZeta`,
  `RiemannZeta.PairCorrelation.riemannZetaHorizontalArg_eq_of_no_zeros`,
  `RiemannZeta.PairCorrelation.continuousAt_riemannZetaHorizontalArg`,
  `RiemannZeta.PairCorrelation.tendsto_riemannZetaHorizontalArg_nhdsWithin_gt`,
  `RiemannZeta.PairCorrelation.riemannZetaArg_eq_sub_theta`,
  `RiemannZeta.PairCorrelation.zeroCount_eq_theta_add_riemannZetaArg`,
  `RiemannZeta.PairCorrelation.riemannZetaArg_eq_horizontalArg_of_no_zeros`,
  `RiemannZeta.PairCorrelation.riemannZetaArg_zero`: absolute convergence, continuity away from
  zeros, exact evaluation of the horizontal integral, and right-continuous identity
  `N(T) = θ(T) / π + 1 + S(T)` for all `T ≥ 0`.
* `RiemannZeta.PairCorrelation.riemannVonMangoldtError`,
  `RiemannZeta.PairCorrelation.zeroCount_eq_main_add_arg_add_error`,
  `RiemannZeta.PairCorrelation.riemannVonMangoldtError_eq_sub`,
  `RiemannZeta.PairCorrelation.analyticOnNhd_riemannVonMangoldtError`,
  `RiemannZeta.PairCorrelation.analyticOnNhd_zeroCount_sub_main_sub_arg`,
  `RiemannZeta.PairCorrelation.continuousOn_riemannVonMangoldtError`,
  `RiemannZeta.PairCorrelation.continuousOn_zeroCount_sub_main_sub_arg`,
  `RiemannZeta.PairCorrelation.abs_riemannVonMangoldtError_le_sharp`,
  `RiemannZeta.PairCorrelation.riemannVonMangoldtError_sharp_lt_five_div`,
  `RiemannZeta.PairCorrelation.abs_riemannVonMangoldtError_lt`,
  `RiemannZeta.PairCorrelation.abs_riemannVonMangoldtError_le`,
  `RiemannZeta.PairCorrelation.riemannVonMangoldtError_isBigO_inv`,
  `RiemannZeta.PairCorrelation.zeroCount_sub_main_sub_arg_isBigO_inv`: real-analytic `O(1 / T)`
  Stirling remainder `R(T) = θ(T) / π + 1 - riemannVonMangoldtMain T` with
  `|R(T)| ≤ (3 + 2π) / (16π T) < 5 / (π T)` for all `T > 0`.
* `RiemannZeta.PairCorrelation.abs_riemannZetaArg_le`,
  `RiemannZeta.PairCorrelation.riemannZetaArg_isBigO_log`,
  `RiemannZeta.PairCorrelation.riemannZetaArg_isBigO_logScale`,
  `RiemannZeta.PairCorrelation.exists_abs_riemannZetaArg_le_on_Icc`,
  `RiemannZeta.PairCorrelation.measurable_zeroCount`,
  `RiemannZeta.PairCorrelation.measurable_restrict_Ici_riemannZetaArg`,
  `RiemannZeta.PairCorrelation.aestronglyMeasurable_riemannZetaArg_Ici`,
  `RiemannZeta.PairCorrelation.aestronglyMeasurable_riemannZetaArg_Icc`,
  `RiemannZeta.PairCorrelation.measurableOn_riemannZetaArg_Ici`,
  `RiemannZeta.PairCorrelation.intervalIntegrable_riemannZetaArg`,
  `RiemannZeta.PairCorrelation.intervalIntegrable_riemannZetaArg_shift`,
  `RiemannZeta.PairCorrelation.intervalIntegrable_riemannZetaArg_sub_sq`: Backlund bound
  `S(T) = O(log T)` and local boundedness, Borel measurability, and interval integrability of `S`.
-/

public section

open Filter Topology Asymptotics MeasureTheory

namespace RiemannZeta.PairCorrelation

/-! ## Canonical Definitions and Smooth Main Term -/

/-- Horizontal logarithmic-derivative integral
`-(1 / π) ∫_{1/2}^∞ Im(ζ'/ζ(σ + i t)) dσ` defining `(1 / π) arg ζ(1 / 2 + i t)` on zero-free
horizontal lines `Im s = t`. -/
noncomputable def riemannZetaHorizontalArg (t : ℝ) : ℝ :=
  -(Real.pi⁻¹ *
    ∫ σ in Set.Ioi (1 / 2 : ℝ), (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im)

/-- Definitional unfolding of `riemannZetaHorizontalArg`. -/
theorem riemannZetaHorizontalArg_def (t : ℝ) :
    riemannZetaHorizontalArg t =
      -(Real.pi⁻¹ *
        ∫ σ in Set.Ioi (1 / 2 : ℝ), (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im) := by
  rfl

/-- Right-continuous argument function `S(T) = lim_{t → T⁺} riemannZetaHorizontalArg t` of the
Riemann zeta function on the critical line. -/
noncomputable def riemannZetaArg (T : ℝ) : ℝ :=
  limUnder (𝓝[>] T) riemannZetaHorizontalArg

/-- Definitional unfolding of `riemannZetaArg`. -/
theorem riemannZetaArg_def (T : ℝ) :
    riemannZetaArg T = limUnder (𝓝[>] T) riemannZetaHorizontalArg := by
  rfl

/-- Smooth Stirling main term `(T / (2π)) log (T / (2πe)) + 7 / 8` in the Riemann–von Mangoldt
formula. -/
noncomputable def riemannVonMangoldtMain (T : ℝ) : ℝ :=
  (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8

/-- Definitional unfolding of `riemannVonMangoldtMain`. -/
theorem riemannVonMangoldtMain_def (T : ℝ) :
    riemannVonMangoldtMain T =
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8 := by
  rfl

/-- Algebraic expansion of `riemannVonMangoldtMain T` for `T > 0`. -/
theorem riemannVonMangoldtMain_eq_sub {T : ℝ} (hT : 0 < T) :
    riemannVonMangoldtMain T =
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8 := by
  rw [riemannVonMangoldtMain_def,
    show T / (2 * Real.pi * Real.exp 1) = (T / (2 * Real.pi)) / Real.exp 1 by ring,
    Real.log_div (div_pos hT (by positivity)).ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- For `T > 0`, the derivative of `riemannVonMangoldtMain` at `T` is
`log (T / (2π)) / (2π)`. -/
theorem hasDerivAt_riemannVonMangoldtMain {T : ℝ} (hT : 0 < T) :
    HasDerivAt riemannVonMangoldtMain (Real.log (T / (2 * Real.pi)) / (2 * Real.pi)) T := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h2pie : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have h1 : HasDerivAt (fun x ↦ x / (2 * Real.pi)) (1 / (2 * Real.pi)) T :=
    (hasDerivAt_id' T).div_const (2 * Real.pi)
  have h2 : HasDerivAt (fun x ↦ Real.log (x / (2 * Real.pi * Real.exp 1))) (1 / T) T := by
    have hdiv := ((hasDerivAt_id' T).div_const (2 * Real.pi * Real.exp 1)).log
      (div_pos hT h2pie).ne'
    convert hdiv using 1
    field_simp
  have hprod := (h1.fun_mul h2).add_const (7 / 8 : ℝ)
  have hlog : Real.log (T / (2 * Real.pi * Real.exp 1)) = Real.log (T / (2 * Real.pi)) - 1 := by
    rw [show T / (2 * Real.pi * Real.exp 1) = (T / (2 * Real.pi)) / Real.exp 1 by ring,
      Real.log_div (div_pos hT h2pi).ne' (Real.exp_pos 1).ne', Real.log_exp]
  have heq : riemannVonMangoldtMain =
      fun x ↦ x / (2 * Real.pi) * Real.log (x / (2 * Real.pi * Real.exp 1)) + 7 / 8 := by
    ext x; exact riemannVonMangoldtMain_def x
  rw [heq]
  convert hprod using 1
  rw [hlog]
  field_simp
  ring

/-- The smooth main term `riemannVonMangoldtMain` is real-analytic on `(0, ∞)`. -/
theorem analyticOnNhd_riemannVonMangoldtMain :
    AnalyticOnNhd ℝ riemannVonMangoldtMain (Set.Ioi 0) := by
  intro T hT
  have hT_pos : 0 < T := hT
  have heq : riemannVonMangoldtMain =
      fun t : ℝ ↦ (t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi * Real.exp 1)) + 7 / 8 := by
    ext t; exact riemannVonMangoldtMain_def t
  rw [heq]
  have hdiv : AnalyticAt ℝ (fun t : ℝ ↦ t / (2 * Real.pi * Real.exp 1)) T :=
    analyticAt_id.div_const
  exact ((analyticAt_id.div_const).mul (hdiv.log (by positivity))).add analyticAt_const

/-- The smooth main term `riemannVonMangoldtMain` is continuous on `(0, ∞)`. -/
theorem continuousOn_riemannVonMangoldtMain : ContinuousOn riemannVonMangoldtMain (Set.Ioi 0) :=
  analyticOnNhd_riemannVonMangoldtMain.continuousOn

/-! ## Exact Horizontal Integral Evaluation and Right-Continuous Limit -/

private lemma tendsto_riemannZeta_horizontal_atTop (t : ℝ) :
    Tendsto (fun σ : ℝ ↦ riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsumm2 : Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) + 1 : ℝ) ^ (2 : ℝ))) := by
    have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    refine ((summable_nat_add_iff 2).mpr h).congr fun n ↦ ?_
    simp only [one_div, Real.rpow_two, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring_nf
  set C₂ : ℝ := ∑' n : ℕ, 1 / (((n + 1 : ℕ) + 1 : ℝ) ^ (2 : ℝ))
  have hB0 : Tendsto (fun σ : ℝ ↦ C₂ * Real.exp (-Real.log 2 * (σ - 2))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun σ : ℝ ↦ -Real.log 2 * (σ - 2)) atTop atBot :=
      (tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id).const_mul_atTop_of_neg
        (neg_neg_of_pos (Real.log_pos one_lt_two))
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB0
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with σ hσ
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsumm : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := by
    refine ((summable_nat_add_iff 1).mpr (LSeriesSummable_one_iff.mpr hs1)).congr fun n ↦ ?_
    simp [LSeries.term]
  rw [hsumm.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one, add_sub_cancel_left]
  have hterm : ∀ n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤
      Real.exp (-Real.log 2 * (σ - 2)) * (1 / (((n + 1 : ℕ) + 1 : ℝ) ^ (2 : ℝ))) := by
    intro n
    set k : ℝ := ((n + 1 : ℕ) + 1 : ℝ)
    have hk2 : 2 ≤ k := by
      simp only [k]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hk_pos : 0 < k := by linarith
    rw [norm_div, norm_one,
      show (((n + 1 : ℕ) : ℂ) + 1) = (k : ℂ) by simp [k],
      Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, hs_re]
    have hsplit : k ^ σ = k ^ (σ - 2) * k ^ (2 : ℝ) := by
      rw [← Real.rpow_add hk_pos]; congr 1; ring
    have hpow_ge : (2 : ℝ) ^ (σ - 2) ≤ k ^ (σ - 2) :=
      Real.rpow_le_rpow zero_le_two hk2 (by linarith)
    have hexp_eq : Real.exp (-Real.log 2 * (σ - 2)) = ((2 : ℝ) ^ (σ - 2))⁻¹ := by
      rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_neg]; congr 1; ring
    rw [hsplit, ← one_div_mul_one_div, hexp_eq, inv_eq_one_div]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (Real.rpow_pos_of_pos zero_lt_two _) hpow_ge) (by positivity)
  have hsumm_shift : Summable (fun n : ℕ ↦ ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
    (hsumm.comp_injective Nat.succ_injective).norm
  calc ‖∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖
      ≤ ∑' n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsumm_shift
    _ ≤ ∑' n : ℕ, Real.exp (-Real.log 2 * (σ - 2)) *
          (1 / (((n + 1 : ℕ) + 1 : ℝ) ^ (2 : ℝ))) :=
        hsumm_shift.tsum_le_tsum hterm (hsumm2.mul_left _)
    _ = C₂ * Real.exp (-Real.log 2 * (σ - 2)) := by rw [tsum_mul_left, mul_comm]

private lemma integrableOn_Ioi_two_im_logDeriv_riemannZeta (t : ℝ) :
    IntegrableOn (fun σ : ℝ ↦ (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im)
      (Set.Ioi (2 : ℝ)) := by
  have hcont : ContinuousOn
      (fun σ : ℝ ↦ (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im)
      (Set.Ici (2 : ℝ)) := by
    intro σ hσ
    have hσ2 : 2 ≤ σ := hσ
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hs_re : 2 ≤ s.re := by simpa [s] using hσ2
    have hre3 := ExplicitPrimeAbundancy.third_le_re_riemannZeta_of_two_le_re hs_re
    have hζne : riemannZeta s ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre3; linarith
    have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this; linarith
    have hanal : AnalyticAt ℂ riemannZeta s :=
      (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) s hs1
    have hline : Continuous (fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    have hld : ContinuousAt (logDeriv riemannZeta) s :=
      hanal.deriv.continuousAt.div hanal.continuousAt hζne
    exact (Complex.continuous_im.continuousAt.comp
      (hld.comp (f := fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I)
        hline.continuousAt)).continuousWithinAt
  have hsumm_dom : Summable (fun n : ℕ ↦ 4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).mul_left 4
  set K : ℝ := Real.exp (Real.log 2 * (3 / 2)) * ∑' n : ℕ, 4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹
  have hdom : IntegrableOn (fun σ : ℝ ↦ K * Real.exp (-Real.log 2 * σ)) (Set.Ioi (2 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos (Real.log_pos one_lt_two)) 2).const_mul K
  refine hdom.mono'
    ((hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have hσ2 : (2 : ℝ) < σ := hσ
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (by linarith : 1 < s.re)
  have hnegL : logDeriv riemannZeta s =
      -LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    rw [logDeriv_apply]; linear_combination hL
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ ≤
        Real.exp (Real.log 2 * (3 / 2)) * Real.exp (-Real.log 2 * σ) *
          (4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    rcases eq_or_ne n 1 with rfl | hn1
    · have hΛ1 : ArithmeticFunction.vonMangoldt 1 = 0 := by
        have hle := ArithmeticFunction.vonMangoldt_le_log (n := 1)
        simp only [Nat.cast_one, Real.log_one] at hle
        linarith [ArithmeticFunction.vonMangoldt_nonneg (n := 1)]
      simp only [LSeries.term, one_ne_zero, ↓reduceIte, hΛ1,
        Complex.ofReal_zero, zero_div, norm_zero]
      positivity
    have hn2_nat : 2 ≤ n := by omega
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2_nat
    have hn_pos : (0 : ℝ) < n := by linarith
    rw [LSeries.norm_term_eq]
    simp only [hn0, ↓reduceIte, hs_re, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hn_pos] at h1
      linarith [ArithmeticFunction.vonMangoldt_le_log (n := n)]
    have hsplit : (n : ℝ) ^ σ = (n : ℝ) ^ (σ - 3 / 2) * (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hpow_ge : (2 : ℝ) ^ (σ - 3 / 2) ≤ (n : ℝ) ^ (σ - 3 / 2) :=
      Real.rpow_le_rpow zero_le_two hn2 (by linarith)
    have hexp_eq : Real.exp (Real.log 2 * (3 / 2)) * Real.exp (-Real.log 2 * σ) =
        ((2 : ℝ) ^ (σ - 3 / 2))⁻¹ := by
      rw [← Real.exp_add, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_neg]
      congr 1; ring
    have h32 : (4 * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) ^ (3 / 2 : ℝ) =
        4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
      rw [mul_div_assoc, ← Real.rpow_sub hn_pos,
        show (1 / 4 : ℝ) - 3 / 2 = -(5 / 4 : ℝ) by norm_num, Real.rpow_neg hn_pos.le]
    calc ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ
        ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) / ((n : ℝ) ^ (σ - 3 / 2) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [← hsplit]
          exact div_le_div_of_nonneg_right hΛ (by positivity)
      _ = ((n : ℝ) ^ (σ - 3 / 2))⁻¹ * ((4 * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) ^ (3 / 2 : ℝ)) := by
          field_simp
      _ ≤ ((2 : ℝ) ^ (σ - 3 / 2))⁻¹ * (4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) := by
          rw [h32]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _) hpow_ge) (by positivity)
      _ = Real.exp (Real.log 2 * (3 / 2)) * Real.exp (-Real.log 2 * σ) *
            (4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) := by rw [hexp_eq]
  have hsumm_norm : Summable (fun n : ℕ ↦
      ‖LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖) :=
    (hsumm_dom.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  calc ‖(logDeriv riemannZeta s).im‖
      ≤ ‖logDeriv riemannZeta s‖ := Complex.abs_im_le_norm _
    _ = ‖LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s‖ := by rw [hnegL, norm_neg]
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' n : ℕ, Real.exp (Real.log 2 * (3 / 2)) * Real.exp (-Real.log 2 * σ) *
          (4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
        hsumm_norm.tsum_le_tsum hterm_le (hsumm_dom.mul_left _)
    _ = K * Real.exp (-Real.log 2 * σ) := by
        rw [tsum_mul_left]
        simp only [K]
        ring

/-- Exact evaluation of the horizontal logarithmic-derivative integral on `(2, ∞)`:
`∫_{2}^∞ Im(ζ'/ζ(σ + i t)) dσ = -arg ζ(2 + i t)`. -/
theorem integral_Ioi_two_im_logDeriv_riemannZeta (t : ℝ) :
    ∫ σ in Set.Ioi (2 : ℝ), (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im =
      -(riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)).arg := by
  set f : ℝ → ℝ := fun σ ↦ (Complex.log (riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))).im
  set f' : ℝ → ℝ := fun σ ↦ (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im
  have hderiv : ∀ σ ∈ Set.Ici (2 : ℝ), HasDerivAt f (f' σ) σ := by
    intro σ hσ
    have hσ2 : 2 ≤ σ := hσ
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hs_re : 2 ≤ s.re := by simpa [s] using hσ2
    have hre3 := ExplicitPrimeAbundancy.third_le_re_riemannZeta_of_two_le_re hs_re
    have hslit : riemannZeta s ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
    have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this; linarith
    have hlogd : HasDerivAt (fun z : ℂ ↦ Complex.log (riemannZeta z))
        (logDeriv riemannZeta s) s :=
      (differentiableAt_riemannZeta hs1).hasDerivAt.clog hslit
    have hpath : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) 1 σ :=
      (Complex.ofRealCLM.hasDerivAt (x := σ)).add_const ((t : ℂ) * Complex.I)
    have hcomp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt σ (hlogd.scomp σ hpath)
    have hfun : (⇑Complex.imCLM ∘ (fun z : ℂ ↦ Complex.log (riemannZeta z)) ∘
        fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) = f := by
      ext x; simp [f, Complex.imCLM_apply]
    have hval : Complex.imCLM ((1 : ℂ) • logDeriv riemannZeta s) = f' σ := by
      simp [f', s, Complex.imCLM_apply]
    rwa [hfun, hval] at hcomp
  have hf_lim : Tendsto f atTop (𝓝 0) := by
    have hlog : Tendsto (fun σ : ℝ ↦ Complex.log (riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)))
        atTop (𝓝 (Complex.log 1)) :=
      ((Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt.tendsto).comp
        (tendsto_riemannZeta_horizontal_atTop t)
    simpa [f, Function.comp_def] using (Complex.continuous_im.tendsto _).comp hlog
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_two_im_logDeriv_riemannZeta t) hf_lim
  simpa [f, f', Complex.log_im] using hint

/-- On any horizontal line `Im s = t` (`t > 0`) free of zeros of `zetaEntireCompletion`,
`σ ↦ Im(ζ'/ζ(σ + i t))` is Lebesgue integrable on `(1 / 2, ∞)`. -/
theorem integrableOn_Ioi_im_logDeriv_riemannZeta {t : ℝ} (ht : 0 < t)
    (hno : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ t) :
    IntegrableOn (fun σ : ℝ ↦ (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im)
      (Set.Ioi (1 / 2 : ℝ)) volume := by
  have hne_ζ : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2,
      riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro σ hσ h0
    have hre_pos : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp; linarith [hσ.1]
    exact hno _ (ExplicitPrimeAbundancy.zetaEntireCompletion_eq_zero_of_riemannZeta_eq_zero
      h0 hre_pos) (by simp)
  have hint_Ioc : IntegrableOn
      (fun σ : ℝ ↦ (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im)
      (Set.Ioc (1 / 2 : ℝ) 2) :=
    (ExplicitPrimeAbundancy.continuousOn_logDeriv_zeta_horiz ht hne_ζ).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [(Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 / 2 : ℝ) ≤ 2)).symm]
  exact hint_Ioc.union (integrableOn_Ioi_two_im_logDeriv_riemannZeta t)

/-- On any horizontal line `Im s = t` (`t > 0`) free of zeros of `zetaEntireCompletion`,
`riemannZetaHorizontalArg t = zeroCount t - (θ(t) / π + 1)`. -/
theorem riemannZetaHorizontalArg_eq_of_no_zeros {t : ℝ} (ht : 0 < t)
    (hno : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ t) :
    riemannZetaHorizontalArg t =
      zeroCount t - (ExplicitPrimeAbundancy.riemannSiegelTheta t / Real.pi + 1) := by
  set g : ℝ → ℝ := fun σ ↦ (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im
  have hne_ζ : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2,
      riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro σ hσ h0
    have hre_pos : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp; linarith [hσ.1]
    exact hno _ (ExplicitPrimeAbundancy.zetaEntireCompletion_eq_zero_of_riemannZeta_eq_zero
      h0 hre_pos) (by simp)
  have hcont_Icc : ContinuousOn g (Set.Icc (1 / 2 : ℝ) 2) :=
    ExplicitPrimeAbundancy.continuousOn_logDeriv_zeta_horiz ht hne_ζ
  have hint_Ioc : IntegrableOn g (Set.Ioc (1 / 2 : ℝ) 2) :=
    hcont_Icc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_Ioi : IntegrableOn g (Set.Ioi (2 : ℝ)) :=
    integrableOn_Ioi_two_im_logDeriv_riemannZeta t
  have hdisj : Disjoint (Set.Ioc (1 / 2 : ℝ) 2) (Set.Ioi (2 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hunion : Set.Ioi (1 / 2 : ℝ) = Set.Ioc (1 / 2 : ℝ) 2 ∪ Set.Ioi (2 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 / 2 : ℝ) ≤ 2)).symm
  have hsplit : ∫ σ in Set.Ioi (1 / 2 : ℝ), g σ =
      (∫ σ in (1 / 2 : ℝ)..2, g σ) - (riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)).arg := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2),
      integral_Ioi_two_im_logDeriv_riemannZeta t, sub_eq_add_neg]
  have hid := ExplicitPrimeAbundancy.pi_mul_zetaZeroCount_eq ht hno
  rw [riemannZetaHorizontalArg_def, zeroCount_eq_explicitPrimeAbundancy]
  change -(Real.pi⁻¹ * ∫ σ in Set.Ioi (1 / 2 : ℝ), g σ) = _
  rw [hsplit]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  linarith [hid]

/-- `riemannZetaHorizontalArg` is continuous at every ordinate `t > 0` free of zeros of
`zetaEntireCompletion`. -/
theorem continuousAt_riemannZetaHorizontalArg {t : ℝ} (ht : 0 < t)
    (hno : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ t) :
    ContinuousAt riemannZetaHorizontalArg t := by
  classical
  have hfin := ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (t + 1)
  set D : Finset ℝ := (hfin.toFinset.image Complex.im).image (fun y ↦ |y - t|)
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ min (t / 2) 1 ∧
      ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → δ ≤ |ρ.im - t| := by
    have hbase : 0 < min (t / 2) 1 := lt_min (half_pos ht) zero_lt_one
    rcases D.eq_empty_or_nonempty with hemp | hne
    · refine ⟨min (t / 2) 1, hbase, le_rfl, fun ρ hρ ↦ ?_⟩
      by_contra! hlt
      have habs : |ρ.im| ≤ t + 1 := by
        rw [abs_le]
        have h1 := (abs_lt.mp hlt).1
        have h2 := (abs_lt.mp hlt).2
        exact ⟨by linarith [min_le_left (t / 2) 1], by linarith [min_le_right (t / 2) 1]⟩
      have hmem : |ρ.im - t| ∈ D :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr ⟨hρ, habs⟩))
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    · have hd_pos : 0 < D.min' hne := by
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (Finset.min'_mem D hne)
        obtain ⟨ρ, hρ_mem, rfl⟩ := Finset.mem_image.mp hy
        rw [← heq]
        exact abs_pos.mpr (sub_ne_zero.mpr (hno ρ (hfin.mem_toFinset.mp hρ_mem).1))
      refine ⟨min (min (t / 2) 1) (D.min' hne), lt_min hbase hd_pos, min_le_left _ _, fun ρ hρ ↦ ?_⟩
      by_contra! hlt
      have habs : |ρ.im| ≤ t + 1 := by
        rw [abs_le]
        have hδ_le : min (min (t / 2) 1) (D.min' hne) ≤ min (t / 2) 1 := min_le_left _ _
        have h1 := (abs_lt.mp hlt).1
        have h2 := (abs_lt.mp hlt).2
        exact ⟨by linarith [min_le_left (t / 2) 1], by linarith [min_le_right (t / 2) 1]⟩
      have hmem : |ρ.im - t| ∈ D :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr ⟨hρ, habs⟩))
      exact (not_lt_of_ge ((min_le_right _ _).trans (Finset.min'_le D _ hmem))) hlt
  obtain ⟨δ, hδ_pos, hδ_le, hno_ball⟩ := hex_δ
  have hcont : ContinuousAt
      (fun u : ℝ ↦ zeroCount t - (ExplicitPrimeAbundancy.riemannSiegelTheta u / Real.pi + 1)) t :=
    (continuous_const.sub
      ((ExplicitPrimeAbundancy.continuous_riemannSiegelTheta.div_const Real.pi).add
        continuous_const)).continuousAt
  refine hcont.congr ?_
  filter_upwards [Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)] with u hu
  have hu_pos : 0 < u := by linarith [hu.1, min_le_left (t / 2) 1, hδ_le]
  have hno_u : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ u := by
    intro ρ hρ heq
    have hlt : |ρ.im - t| < δ := by rw [heq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (not_lt_of_ge (hno_ball ρ hρ)) hlt
  have hno_seg : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 →
      ¬(min u t < ρ.im ∧ ρ.im ≤ max u t) := by
    intro ρ hρ ⟨h1, h2⟩
    have hlt : |ρ.im - t| < δ := by
      rw [abs_lt]
      rcases le_total u t with hut | htu
      · rw [min_eq_left hut] at h1; rw [max_eq_right hut] at h2
        exact ⟨by linarith [hu.1], by linarith⟩
      · rw [min_eq_right htu] at h1; rw [max_eq_left htu] at h2
        exact ⟨by linarith, by linarith [hu.2]⟩
    exact (not_lt_of_ge (hno_ball ρ hρ)) hlt
  have hN_minmax : zeroCount (max u t) = zeroCount (min u t) := by
    rw [zeroCount_eq_explicitPrimeAbundancy, zeroCount_eq_explicitPrimeAbundancy,
      ExplicitPrimeAbundancy.zetaZeroCount_eq_of_no_zeros (min_le_max) hno_seg]
  have hN_eq : zeroCount u = zeroCount t := by
    rcases le_total u t with hut | htu
    · simpa [min_eq_left hut, max_eq_right hut] using hN_minmax.symm
    · simpa [min_eq_right htu, max_eq_left htu] using hN_minmax
  rw [riemannZetaHorizontalArg_eq_of_no_zeros hu_pos hno_u, hN_eq]

/-- For every `T ≥ 0`, `riemannZetaHorizontalArg t` converges as `t → T⁺` to
`zeroCount T - (θ(T) / π + 1)`. -/
theorem tendsto_riemannZetaHorizontalArg_nhdsWithin_gt {T : ℝ} (hT : 0 ≤ T) :
    Filter.Tendsto riemannZetaHorizontalArg (𝓝[>] T)
      (𝓝 (zeroCount T - (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1))) := by
  classical
  have hfin := ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (T + 1)
  set S_above : Finset ℝ :=
    (hfin.toFinset.image Complex.im).filter (fun y ↦ T < y ∧ y ≤ T + 1)
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 →
        ¬(T < ρ.im ∧ ρ.im < T + δ) := by
    rcases S_above.eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, zero_lt_one, le_rfl, fun ρ hρ ⟨hgt, hlt⟩ ↦ ?_⟩
      have hρ_mem : ρ ∈ hfin.toFinset :=
        hfin.mem_toFinset.mpr ⟨hρ, by rw [abs_of_pos (by linarith)]; linarith⟩
      have hmem : ρ.im ∈ S_above :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hρ_mem, hgt, hlt.le⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    · set y₀ : ℝ := S_above.min' hne
      have hy₀_gt : T < y₀ := (Finset.mem_filter.mp (Finset.min'_mem S_above hne)).2.1
      refine ⟨min 1 ((y₀ - T) / 2), lt_min zero_lt_one (by linarith), min_le_left _ _,
        fun ρ hρ ⟨hgt, hlt⟩ ↦ ?_⟩
      have hlt_min : ρ.im < y₀ := by linarith [min_le_right 1 ((y₀ - T) / 2)]
      have hlt_T1 : ρ.im ≤ T + 1 := by linarith [min_le_left 1 ((y₀ - T) / 2)]
      have hρ_mem : ρ ∈ hfin.toFinset :=
        hfin.mem_toFinset.mpr ⟨hρ, by rw [abs_of_pos (by linarith)]; exact hlt_T1⟩
      have hmem : ρ.im ∈ S_above :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hρ_mem, hgt, hlt_T1⟩
      exact (not_lt_of_ge (Finset.min'_le S_above ρ.im hmem)) hlt_min
  obtain ⟨δ, hδ_pos, _, hno_Ioo⟩ := hex_δ
  have hcont : Continuous (fun t : ℝ ↦
      zeroCount T - (ExplicitPrimeAbundancy.riemannSiegelTheta t / Real.pi + 1)) :=
    continuous_const.sub
      ((ExplicitPrimeAbundancy.continuous_riemannSiegelTheta.div_const Real.pi).add
        continuous_const)
  have hlim_model : Tendsto
      (fun t : ℝ ↦ zeroCount T - (ExplicitPrimeAbundancy.riemannSiegelTheta t / Real.pi + 1))
      (𝓝[>] T) (𝓝 (zeroCount T - (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1))) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim_model.congr' ?_
  have hmem_Ioo : Set.Ioo T (T + δ) ∈ 𝓝[>] T :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith)))
  filter_upwards [hmem_Ioo] with t ht
  have ht_pos : 0 < t := by linarith [ht.1]
  have hno_t : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ t :=
    fun ρ hρ heq ↦ hno_Ioo ρ hρ ⟨heq ▸ ht.1, heq ▸ ht.2⟩
  have hno_seg : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 →
      ¬(T < ρ.im ∧ ρ.im ≤ t) :=
    fun ρ hρ ⟨h1, h2⟩ ↦ hno_Ioo ρ hρ ⟨h1, lt_of_le_of_lt h2 ht.2⟩
  have hN_eq : zeroCount t = zeroCount T := by
    rw [zeroCount_eq_explicitPrimeAbundancy, zeroCount_eq_explicitPrimeAbundancy,
      ExplicitPrimeAbundancy.zetaZeroCount_eq_of_no_zeros ht.1.le hno_seg]
  rw [riemannZetaHorizontalArg_eq_of_no_zeros ht_pos hno_t, hN_eq]

/-- Exact formula for `riemannZetaArg T` for all `T ≥ 0`:
`S(T) = N(T) - (θ(T) / π + 1)`. -/
theorem riemannZetaArg_eq_sub_theta {T : ℝ} (hT : 0 ≤ T) :
    riemannZetaArg T =
      zeroCount T - (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1) :=
  (tendsto_riemannZetaHorizontalArg_nhdsWithin_gt hT).limUnder_eq

/-- Exact Riemann–von Mangoldt argument identity for all `T ≥ 0`:
`N(T) = θ(T) / π + 1 + S(T)`. -/
theorem zeroCount_eq_theta_add_riemannZetaArg {T : ℝ} (hT : 0 ≤ T) :
    zeroCount T =
      ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1 + riemannZetaArg T := by
  linarith [riemannZetaArg_eq_sub_theta hT]

/-- When `Im s = T` (`T > 0`) contains no zeros of `zetaEntireCompletion`, the right-continuous
argument `riemannZetaArg T` equals `riemannZetaHorizontalArg T`. -/
theorem riemannZetaArg_eq_horizontalArg_of_no_zeros {T : ℝ} (hT : 0 < T)
    (hno : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ T) :
    riemannZetaArg T = riemannZetaHorizontalArg T := by
  rw [riemannZetaArg_eq_sub_theta hT.le, riemannZetaHorizontalArg_eq_of_no_zeros hT hno]

/-- At `T = 0`, `S(0) = -1`. -/
@[simp, grind =]
theorem riemannZetaArg_zero : riemannZetaArg 0 = -1 := by
  rw [riemannZetaArg_eq_sub_theta le_rfl, zeroCount_eq_zero_of_nonpos le_rfl,
    ExplicitPrimeAbundancy.riemannSiegelTheta_zero]
  ring

/-! ## Real-Analytic `O(1 / T)` Remainder and Riemann–von Mangoldt Decomposition -/

/-- Smooth Stirling remainder `R(T) = θ(T) / π + 1 - riemannVonMangoldtMain T` in the
Riemann–von Mangoldt decomposition. -/
noncomputable def riemannVonMangoldtError (T : ℝ) : ℝ :=
  ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1 - riemannVonMangoldtMain T

/-- Definitional unfolding of `riemannVonMangoldtError`. -/
theorem riemannVonMangoldtError_def (T : ℝ) :
    riemannVonMangoldtError T =
      ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1 - riemannVonMangoldtMain T := by
  rfl

/-- Exact Riemann–von Mangoldt decomposition for all `T ≥ 0`:
`N(T) = riemannVonMangoldtMain T + S(T) + R(T)`. -/
theorem zeroCount_eq_main_add_arg_add_error {T : ℝ} (hT : 0 ≤ T) :
    zeroCount T =
      riemannVonMangoldtMain T + riemannZetaArg T + riemannVonMangoldtError T := by
  rw [zeroCount_eq_theta_add_riemannZetaArg hT, riemannVonMangoldtError_def]
  ring

/-- For all `T ≥ 0`, `riemannVonMangoldtError T = N(T) - riemannVonMangoldtMain T - S(T)`. -/
theorem riemannVonMangoldtError_eq_sub {T : ℝ} (hT : 0 ≤ T) :
    riemannVonMangoldtError T =
      zeroCount T - riemannVonMangoldtMain T - riemannZetaArg T := by
  linarith [zeroCount_eq_main_add_arg_add_error hT]

private lemma analyticAt_riemannSiegelTheta (T : ℝ) :
    AnalyticAt ℝ ExplicitPrimeAbundancy.riemannSiegelTheta T := by
  have heq : ExplicitPrimeAbundancy.riemannSiegelTheta =
      fun t : ℝ ↦ Complex.imCLM (TauCeti.logGamma ((1 / 4 : ℂ) +
        (Complex.ofRealCLM t / 2) * Complex.I)) - (t / 2) * Real.log Real.pi := by
    ext t; simp [ExplicitPrimeAbundancy.riemannSiegelTheta_eq, Complex.imCLM_apply]
  rw [heq]
  set φ : ℝ → ℂ := fun t ↦ (1 / 4 : ℂ) + (Complex.ofRealCLM t / 2) * Complex.I
  have hφ : AnalyticAt ℝ φ T :=
    analyticAt_const.add (((Complex.ofRealCLM.analyticAt T).div_const).mul analyticAt_const)
  have hslit : φ T ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [φ]))
  have hlg : AnalyticAt ℝ (fun t ↦ TauCeti.logGamma (φ t)) T :=
    ((TauCeti.analyticOnNhd_logGamma (φ T) hslit).restrictScalars (𝕜 := ℝ)).comp hφ
  exact ((Complex.imCLM.analyticAt _).comp hlg).sub
    ((analyticAt_id.div_const).mul analyticAt_const)

/-- The Stirling remainder `riemannVonMangoldtError` is real-analytic on `(0, ∞)`. -/
theorem analyticOnNhd_riemannVonMangoldtError :
    AnalyticOnNhd ℝ riemannVonMangoldtError (Set.Ioi 0) :=
  fun T hT ↦ (((analyticAt_riemannSiegelTheta T).div_const).add analyticAt_const).sub
    (analyticOnNhd_riemannVonMangoldtMain T hT)

/-- On `(0, ∞)`, `N(T) - riemannVonMangoldtMain T - S(T)` is real-analytic. -/
theorem analyticOnNhd_zeroCount_sub_main_sub_arg :
    AnalyticOnNhd ℝ (fun T ↦ zeroCount T - riemannVonMangoldtMain T - riemannZetaArg T)
      (Set.Ioi 0) :=
  analyticOnNhd_riemannVonMangoldtError.congr isOpen_Ioi
    fun _ hT ↦ riemannVonMangoldtError_eq_sub (le_of_lt hT)

/-- The Stirling remainder `riemannVonMangoldtError` is continuous on `(0, ∞)`. -/
theorem continuousOn_riemannVonMangoldtError :
    ContinuousOn riemannVonMangoldtError (Set.Ioi 0) :=
  analyticOnNhd_riemannVonMangoldtError.continuousOn

/-- On `(0, ∞)`, `N(T) - riemannVonMangoldtMain T - S(T)` is continuous. -/
theorem continuousOn_zeroCount_sub_main_sub_arg :
    ContinuousOn (fun T ↦ zeroCount T - riemannVonMangoldtMain T - riemannZetaArg T)
      (Set.Ioi 0) :=
  analyticOnNhd_zeroCount_sub_main_sub_arg.continuousOn

private lemma abs_riemannSiegelTheta_sub_le_sharp {T : ℝ} (hT : 0 < T) :
    |ExplicitPrimeAbundancy.riemannSiegelTheta T -
        ((T / 2) * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)| ≤
      (3 + 2 * Real.pi) / (16 * T) := by
  set z : ℂ := (1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * Complex.I
  have hz_re : z.re = 1 / 4 := by simp [z]
  have hz_im : z.im = T / 2 := by simp [z]
  have hz_pos : 0 < z.re := by linarith
  have hnorm_sq : ‖z‖ ^ 2 = T ^ 2 / 4 + 1 / 16 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]; ring
  have hnorm_ge : T / 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z, hnorm_sq]
  have hnorm_pos : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.mp hnorm_pos
  have hst := Nat.ExplicitPrimeAbundancy.norm_logGamma_sub_asymp_le_of_re_pos hz_pos
  have him_st : |(TauCeti.logGamma z).im -
      ((T / 2) * Real.log ‖z‖ - (1 / 4) * z.arg - T / 2 - (T / 2) / (12 * ‖z‖ ^ 2))| ≤
      4 / (25 * T) := by
    have h1 := (Complex.abs_im_le_norm _).trans hst
    have h2 : 1 / (25 * ‖z‖ ^ 2) ≤ 4 / (25 * T) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (T - 1 / 2), hnorm_sq]
    refine (le_of_eq ?_).trans (h1.trans h2)
    congr 1
    have hinv_im : ((12 * z)⁻¹).im = -(T / 2) / (12 * ‖z‖ ^ 2) := by
      rw [Complex.inv_im, Complex.sq_norm]
      simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, map_mul,
        Complex.normSq_ofNat, hz_im]
      ring
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.log_re, Complex.log_im,
      Complex.ofReal_im, Complex.div_ofNat_im, Complex.one_im, zero_div, hz_re, hz_im,
      Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, hinv_im]
    ring
  set u₁ : ℝ := (T / 2) * (Real.log ‖z‖ - Real.log (T / 2))
  set u₂ : ℝ := -(1 / 4 : ℝ) * z.arg - (-Real.pi / 8)
  set u₃ : ℝ := -(T / 2) / (12 * ‖z‖ ^ 2)
  have hu₁ : 0 ≤ u₁ ∧ u₁ ≤ 1 / (16 * T) := by
    refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (Real.log_le_log (by positivity) hnorm_ge)),
      ?_⟩
    have hratio : ‖z‖ ^ 2 / (T / 2) ^ 2 = 1 + 1 / (4 * T ^ 2) := by
      rw [hnorm_sq]; field_simp; ring
    have hlog_eq : Real.log ‖z‖ - Real.log (T / 2) =
        (1 / 2) * Real.log (1 + 1 / (4 * T ^ 2)) := by
      have h1 : Real.log (‖z‖ ^ 2 / (T / 2) ^ 2) = 2 * (Real.log ‖z‖ - Real.log (T / 2)) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [hratio] at h1; linarith
    have hlog_up : Real.log (1 + 1 / (4 * T ^ 2)) ≤ 1 / (4 * T ^ 2) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (4 * T ^ 2))]
    calc u₁ = (T / 2) * ((1 / 2) * Real.log (1 + 1 / (4 * T ^ 2))) := by dsimp [u₁]; rw [hlog_eq]
      _ ≤ (T / 2) * ((1 / 2) * (1 / (4 * T ^ 2))) := by gcongr
      _ = 1 / (16 * T) := by field_simp [hT.ne']; ring
  have hu₂ : 0 ≤ u₂ ∧ u₂ ≤ 1 / (8 * T) := by
    have harg_eq : z.arg = Real.pi / 2 - Real.arctan (1 / (2 * T)) := by
      have hre_div : z.im / z.re = 2 * T := by rw [hz_re, hz_im]; field_simp; ring
      have harg_lt := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_pos))
      have htan : Real.tan z.arg = z.im / z.re := by
        rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz0]
        field_simp [hnorm_pos.ne', hz_pos.ne']
      rw [show z.arg = Real.arctan (z.im / z.re) by
          rw [← htan, Real.arctan_tan harg_lt.1 harg_lt.2],
        hre_div, show (1 / (2 * T) : ℝ) = (2 * T)⁻¹ from one_div _,
        Real.arctan_inv_of_pos (by positivity)]
      ring
    have hu₂_eq : u₂ = (1 / 4) * Real.arctan (1 / (2 * T)) := by dsimp [u₂]; rw [harg_eq]; ring
    rw [hu₂_eq]
    refine ⟨mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (by positivity)), ?_⟩
    set v : ℝ := 1 / (2 * T)
    have hv_pos : 0 < v := by positivity
    have harctan_le : Real.arctan v ≤ v := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := v) (f := Real.arctan) (f' := fun x ↦ (1 + x ^ 2)⁻¹)
        (fun x _ ↦ by simpa [one_div] using Real.hasDerivAt_arctan x)
        (ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun x _ ↦ by positivity))
      rw [Real.arctan_zero, sub_zero] at hftc
      rw [← hftc]
      refine (intervalIntegral.integral_mono_on hv_pos.le
        (ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun x _ ↦ by positivity))
        intervalIntegrable_const fun x _ ↦ inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])).trans
        (by simp)
    calc (1 / 4 : ℝ) * Real.arctan v ≤ (1 / 4 : ℝ) * v := by gcongr
      _ = 1 / (8 * T) := by dsimp [v]; field_simp [hT.ne']; ring
  have hu₃ : -(1 / (6 * T)) ≤ u₃ ∧ u₃ ≤ 0 := by
    refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)⟩
    dsimp only [u₃]
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hnorm_sq]
  have hdet : |u₁ + u₂ + u₃| ≤ 3 / (16 * T) := by
    rw [abs_le]
    have h6_16 : 1 / (6 * T) ≤ 3 / (16 * T) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h16_8 : 1 / (16 * T) + 1 / (8 * T) = 3 / (16 * T) := by field_simp [hT.ne']; ring
    exact ⟨by linarith [hu₁.1, hu₂.1, hu₃.1], by linarith [hu₁.2, hu₂.2, hu₃.2]⟩
  have hlog_pi : (T / 2) * Real.log (T / 2) - (T / 2) * Real.log Real.pi =
      (T / 2) * Real.log (T / (2 * Real.pi)) := by
    rw [show T / (2 * Real.pi) = (T / 2) / Real.pi by ring,
      Real.log_div (by positivity) Real.pi_pos.ne']
    ring
  have hsplit : ExplicitPrimeAbundancy.riemannSiegelTheta T -
        ((T / 2) * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) =
      ((TauCeti.logGamma z).im -
        ((T / 2) * Real.log ‖z‖ - (1 / 4) * z.arg - T / 2 - (T / 2) / (12 * ‖z‖ ^ 2))) +
        (u₁ + u₂ + u₃) := by
    rw [ExplicitPrimeAbundancy.riemannSiegelTheta_eq, ← hlog_pi]; dsimp only [z, u₁, u₂, u₃]; ring
  have hnum : 4 / (25 * T) + 3 / (16 * T) ≤ (3 + 2 * Real.pi) / (16 * T) := by
    rw [show 4 / (25 * T) + 3 / (16 * T) = 139 / (400 * T) by field_simp [hT.ne']; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_gt_three]
  exact (hsplit ▸ abs_add_le _ _).trans ((add_le_add him_st hdet).trans hnum)

/-- Sharp Binet–Stirling bound on `riemannVonMangoldtError`: for all `T > 0`,
`|R(T)| ≤ (3 + 2π) / (16π T)`. -/
theorem abs_riemannVonMangoldtError_le_sharp {T : ℝ} (hT : 0 < T) :
    |riemannVonMangoldtError T| ≤ (3 + 2 * Real.pi) / (16 * Real.pi * T) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrew : riemannVonMangoldtError T =
      (ExplicitPrimeAbundancy.riemannSiegelTheta T -
        ((T / 2) * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)) / Real.pi := by
    rw [riemannVonMangoldtError_def, riemannVonMangoldtMain_eq_sub hT]
    field_simp [hpi_pos.ne']
    ring
  rw [hrew, abs_div, abs_of_pos hpi_pos]
  calc |ExplicitPrimeAbundancy.riemannSiegelTheta T -
          ((T / 2) * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)| / Real.pi
      ≤ ((3 + 2 * Real.pi) / (16 * T)) / Real.pi :=
          div_le_div_of_nonneg_right (abs_riemannSiegelTheta_sub_le_sharp hT) hpi_pos.le
    _ = (3 + 2 * Real.pi) / (16 * Real.pi * T) := by rw [div_div]; ring

/-- Numerical comparison `(3 + 2π) / (16π T) < 5 / (π T)` for all `T > 0`. -/
theorem riemannVonMangoldtError_sharp_lt_five_div {T : ℝ} (hT : 0 < T) :
    (3 + 2 * Real.pi) / (16 * Real.pi * T) < 5 / (Real.pi * T) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_lt_four, mul_pos hpi_pos hT]

/-- Strict Stirling bound on `riemannVonMangoldtError`: for all `T > 0`,
`|R(T)| < 5 / (π T)`. -/
theorem abs_riemannVonMangoldtError_lt {T : ℝ} (hT : 0 < T) :
    |riemannVonMangoldtError T| < 5 / (Real.pi * T) :=
  (abs_riemannVonMangoldtError_le_sharp hT).trans_lt (riemannVonMangoldtError_sharp_lt_five_div hT)

/-- Explicit Stirling bound on `riemannVonMangoldtError`: for all `T > 0`,
`|R(T)| ≤ 5 / (π T)`. -/
theorem abs_riemannVonMangoldtError_le {T : ℝ} (hT : 0 < T) :
    |riemannVonMangoldtError T| ≤ 5 / (Real.pi * T) :=
  (abs_riemannVonMangoldtError_lt hT).le

/-- Asymptotic bound `riemannVonMangoldtError = O(T⁻¹)` as `T → +∞`. -/
theorem riemannVonMangoldtError_isBigO_inv :
    riemannVonMangoldtError =O[Filter.atTop] (fun T : ℝ ↦ T⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (5 / Real.pi) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT_pos : 0 < T := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hT_pos]
  calc |riemannVonMangoldtError T| ≤ 5 / (Real.pi * T) := abs_riemannVonMangoldtError_le hT_pos
    _ = 5 / Real.pi * T⁻¹ := by rw [div_mul_eq_div_div, div_eq_mul_inv]

/-- Asymptotic bound `N(T) - riemannVonMangoldtMain T - S(T) = O(T⁻¹)` as `T → +∞`. -/
theorem zeroCount_sub_main_sub_arg_isBigO_inv :
    (fun T ↦ zeroCount T - riemannVonMangoldtMain T - riemannZetaArg T)
      =O[Filter.atTop] (fun T : ℝ ↦ T⁻¹) := by
  refine riemannVonMangoldtError_isBigO_inv.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  linarith [zeroCount_eq_main_add_arg_add_error hT]

/-! ## Backlund Bound, Local Boundedness, and Interval Integrability -/

/-- Explicit Backlund bound on `riemannZetaArg`: for all `T ≥ 10`, `|S(T)| ≤ 4 log T + 20`. -/
theorem abs_riemannZetaArg_le {T : ℝ} (hT : 10 ≤ T) :
    |riemannZetaArg T| ≤ 4 * Real.log T + 20 := by
  rw [riemannZetaArg_eq_sub_theta (by linarith), zeroCount_eq_explicitPrimeAbundancy]
  exact ExplicitPrimeAbundancy.abs_zetaZeroCount_sub_le hT

/-- Asymptotic bound `S(T) = O(log T)` as `T → +∞`. -/
theorem riemannZetaArg_isBigO_log : riemannZetaArg =O[Filter.atTop] Real.log := by
  refine Asymptotics.IsBigO.of_bound 24 ?_
  filter_upwards [eventually_ge_atTop (max 10 (Real.exp 1))] with T hT
  have hT10 : 10 ≤ T := le_trans (le_max_left _ _) hT
  have hlog1 : 1 ≤ Real.log T := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) (le_trans (le_max_right _ _) hT)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log T)]
  linarith [abs_riemannZetaArg_le hT10]

/-- Asymptotic bound `S(T) = O(L(T))` as `T → +∞`. -/
theorem riemannZetaArg_isBigO_logScale : riemannZetaArg =O[Filter.atTop] logScale := by
  refine riemannZetaArg_isBigO_log.trans ?_
  refine Asymptotics.IsBigO.of_bound (2 * Real.pi) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT
  have hL_nn : 0 ≤ logScale T := logScale_nonneg hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hL_nn, logScale_def]
  field_simp [Real.pi_pos.ne']
  exact le_rfl

/-- Compact-interval boundedness of `riemannZetaArg` on `[0, B]` for every `B : ℝ`. -/
theorem exists_abs_riemannZetaArg_le_on_Icc (B : ℝ) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) B, |riemannZetaArg t| ≤ M := by
  set B' : ℝ := max B 0
  set h : ℝ → ℝ := fun t ↦ |ExplicitPrimeAbundancy.riemannSiegelTheta t / Real.pi + 1|
  have hh_cont : Continuous h :=
    ((ExplicitPrimeAbundancy.continuous_riemannSiegelTheta.div_const Real.pi).add
      continuous_const).abs
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B')).bddAbove_image hh_cont.continuousOn
  refine ⟨zeroCount B' + max K 0, add_nonneg (zeroCount_nonneg B') (le_max_right K 0), ?_⟩
  intro t ht
  have htB' : t ≤ B' := ht.2.trans (le_max_left B 0)
  have hK_le : h t ≤ max K 0 :=
    (hK ⟨t, ⟨ht.1, htB'⟩, rfl⟩).trans (le_max_left K 0)
  rw [riemannZetaArg_eq_sub_theta ht.1]
  calc |zeroCount t - (ExplicitPrimeAbundancy.riemannSiegelTheta t / Real.pi + 1)|
      ≤ |zeroCount t| + h t := abs_sub _ _
    _ = zeroCount t + h t := by rw [abs_of_nonneg (zeroCount_nonneg t)]
    _ ≤ zeroCount B' + max K 0 := add_le_add (zeroCount_mono htB') hK_le

/-- The monotone zero-counting function `zeroCount` is Borel measurable on `ℝ`. -/
theorem measurable_zeroCount : Measurable zeroCount :=
  Monotone.measurable fun _ _ h ↦ zeroCount_mono h

private lemma measurable_riemannZetaArg_model :
    Measurable (fun T : ℝ ↦
      zeroCount T - (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1)) :=
  measurable_zeroCount.sub
    ((ExplicitPrimeAbundancy.continuous_riemannSiegelTheta.div_const Real.pi).add
      continuous_const).measurable

/-- The restriction of `riemannZetaArg` to `[0, ∞)` is Borel measurable. -/
theorem measurable_restrict_Ici_riemannZetaArg :
    Measurable ((Set.Ici (0 : ℝ)).domRestrict riemannZetaArg) := by
  have heq : (Set.Ici (0 : ℝ)).domRestrict riemannZetaArg =
      (Set.Ici (0 : ℝ)).domRestrict (fun T : ℝ ↦
        zeroCount T - (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1)) := by
    ext ⟨T, hT⟩
    exact riemannZetaArg_eq_sub_theta hT
  rw [heq]
  exact measurable_riemannZetaArg_model.comp measurable_subtypeVal

/-- `riemannZetaArg` is a.e. strongly measurable on `[0, ∞)`. -/
theorem aestronglyMeasurable_riemannZetaArg_Ici :
    AEStronglyMeasurable riemannZetaArg (volume.restrict (Set.Ici (0 : ℝ))) :=
  measurable_riemannZetaArg_model.aestronglyMeasurable.congr
    ((ae_restrict_mem measurableSet_Ici).mono fun _ ht ↦ (riemannZetaArg_eq_sub_theta ht).symm)

/-- `riemannZetaArg` is a.e. strongly measurable on `[0, B]` for every `B : ℝ`. -/
theorem aestronglyMeasurable_riemannZetaArg_Icc (B : ℝ) :
    AEStronglyMeasurable riemannZetaArg (volume.restrict (Set.Icc (0 : ℝ) B)) :=
  aestronglyMeasurable_riemannZetaArg_Ici.mono_set Set.Icc_subset_Ici_self

/-- Measurability of `[0, ∞)` paired with a.e. strong measurability of `riemannZetaArg` on
`[0, ∞)`. -/
theorem measurableOn_riemannZetaArg_Ici :
    MeasurableSet (Set.Ici (0 : ℝ)) ∧
      AEStronglyMeasurable riemannZetaArg (volume.restrict (Set.Ici (0 : ℝ))) :=
  ⟨measurableSet_Ici, aestronglyMeasurable_riemannZetaArg_Ici⟩

/-- `riemannZetaArg` is interval-integrable on `[a, b]` for all `a, b ≥ 0`. -/
theorem intervalIntegrable_riemannZetaArg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable riemannZetaArg volume a b := by
  obtain ⟨M, _, hM⟩ := exists_abs_riemannZetaArg_le_on_Icc (max a b)
  have hsub : Set.uIoc a b ⊆ Set.Icc (0 : ℝ) (max a b) := fun t ht ↦
    ⟨(le_min ha hb).trans ht.1.le, ht.2⟩
  refine (intervalIntegrable_const (c := M)).mono_fun'
    (aestronglyMeasurable_riemannZetaArg_Ici.mono_set (hsub.trans Set.Icc_subset_Ici_self)) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Real.norm_eq_abs]
  exact hM t (hsub ht)

private lemma add_nonneg_of_mem_uIoc {a b h t : ℝ} (hah : 0 ≤ a + h) (hbh : 0 ≤ b + h)
    (ht : t ∈ Set.uIoc a b) : 0 ≤ t + h := by
  rcases le_total a b with hab | hba
  · rw [Set.uIoc_of_le hab] at ht; linarith [ht.1]
  · rw [Set.uIoc_of_ge hba] at ht; linarith [ht.1]

/-- For all `a, b, h : ℝ` with `0 ≤ a + h` and `0 ≤ b + h`, the shifted argument
`t ↦ riemannZetaArg (t + h)` is interval-integrable on `[a, b]`. -/
theorem intervalIntegrable_riemannZetaArg_shift {a b h : ℝ}
    (hah : 0 ≤ a + h) (hbh : 0 ≤ b + h) :
    IntervalIntegrable (fun t ↦ riemannZetaArg (t + h)) volume a b := by
  obtain ⟨M, _, hM⟩ := exists_abs_riemannZetaArg_le_on_Icc (max a b + h)
  have hsub : ∀ t ∈ Set.uIoc a b, t + h ∈ Set.Icc (0 : ℝ) (max a b + h) := fun t ht ↦
    ⟨add_nonneg_of_mem_uIoc hah hbh ht, add_le_add_left ht.2 h⟩
  have hmeas : AEStronglyMeasurable (fun t ↦ riemannZetaArg (t + h))
      (volume.restrict (Set.uIoc a b)) :=
    (measurable_riemannZetaArg_model.comp (measurable_id.add_const h)).aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦
        (riemannZetaArg_eq_sub_theta (hsub t ht).1).symm)
  refine (intervalIntegrable_const (c := M)).mono_fun' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Real.norm_eq_abs]
  exact hM (t + h) (hsub t ht)

/-- For all `a, b ≥ 0` and `h : ℝ` with `0 ≤ a + h` and `0 ≤ b + h`, the squared short-interval
increment `t ↦ (riemannZetaArg (t + h) - riemannZetaArg t) ^ 2` is interval-integrable on `[a, b]`.
-/
theorem intervalIntegrable_riemannZetaArg_sub_sq {a b h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hah : 0 ≤ a + h) (hbh : 0 ≤ b + h) :
    IntervalIntegrable (fun t ↦ (riemannZetaArg (t + h) - riemannZetaArg t) ^ 2) volume a b := by
  set B : ℝ := max (max a b) (max a b + h)
  obtain ⟨M, _, hM⟩ := exists_abs_riemannZetaArg_le_on_Icc B
  have hmeas_uIoc : AEStronglyMeasurable
      (fun t ↦ (riemannZetaArg (t + h) - riemannZetaArg t) ^ 2)
      (volume.restrict (Set.uIoc a b)) := by
    set g := fun x : ℝ ↦
      zeroCount x - (ExplicitPrimeAbundancy.riemannSiegelTheta x / Real.pi + 1)
    have hq_meas : Measurable (fun t : ℝ ↦ (g (t + h) - g t) ^ 2) :=
      ((measurable_riemannZetaArg_model.comp (measurable_id.add_const h)).sub
        measurable_riemannZetaArg_model).pow_const 2
    refine hq_meas.aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦ ?_)
    have ht0 : 0 ≤ t := (le_min ha hb).trans ht.1.le
    dsimp only [g]
    rw [← riemannZetaArg_eq_sub_theta (add_nonneg_of_mem_uIoc hah hbh ht),
      ← riemannZetaArg_eq_sub_theta ht0]
  refine (intervalIntegrable_const (c := (2 * M) ^ 2)).mono_fun' hmeas_uIoc ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have ht0 : 0 ≤ t := (le_min ha hb).trans ht.1.le
  have h1 : |riemannZetaArg (t + h)| ≤ M :=
    hM (t + h) ⟨add_nonneg_of_mem_uIoc hah hbh ht,
      (add_le_add_left ht.2 h).trans (le_max_right _ _)⟩
  have h2 : |riemannZetaArg t| ≤ M :=
    hM t ⟨ht0, ht.2.trans (le_max_left _ _)⟩
  have hsub_le : |riemannZetaArg (t + h) - riemannZetaArg t| ≤ 2 * M :=
    (abs_sub _ _).trans (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hsub_le 2

end RiemannZeta.PairCorrelation
