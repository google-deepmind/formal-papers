/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.BMOACarleson

import PaperLib.Analysis.CoronaCauchyBeltrami.WolffGreen
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Carleson Embedding and Universal Fefferman Pairing on $\mathrm{BMOA}(\mathbb{D})$

Pure-proof under standard Lean axioms of the weighted Carleson embedding for
`Complex.DiskBMOASpace` via Vitali sector
covering and Hardy–Littlewood maximal bounds, together with the universal Fefferman
$H^1$–$\mathrm{BMOA}$ pairing inequality on holomorphic functions and radial dilations:

- `Complex.bmoaCarlesonConst`, `Complex.bmoaCarlesonConst_pos`,
  `Complex.bmoaCarlesonConst_def`, `Complex.bmoa_carleson_embedding`: universal weighted
  Littlewood–Paley Carleson embedding.
- `Complex.feffermanBMOAConst`, `Complex.feffermanBMOAConst_pos`,
  `Complex.feffermanBMOAConst_def`, `Complex.norm_tsum_star_taylorCoeff_mul_le`,
  `Complex.norm_tsum_star_taylorCoeff_mul_pow_le`: universal Fefferman pairing inequality
.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### 1. Dyadic Poisson–Maximal Majorization and BMOA Carleson Embedding -/

section CarlesonEmbedding

private lemma poissonKernel_le_of_outer_annulus {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz_half : 1 / 2 ≤ ‖z‖) {θ₀ φ : ℝ} (hθ₀ : θ₀ ∈ closedBall (Complex.arg z) (1 - ‖z‖))
    (hφ : φ ∈ Icc (θ₀ - π) (θ₀ + π)) :
    poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) ≤
      256 * (1 - ‖z‖) / ((1 - ‖z‖) ^ 2 + (φ - θ₀) ^ 2) := by
  set r := ‖z‖; set h := 1 - r; set θ := Complex.arg z
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  have hh_pos : 0 < h := by linarith
  have hθ₀_dist : |θ₀ - θ| ≤ h := by simpa [Metric.mem_closedBall, Real.dist_eq] using hθ₀
  have hφ_dist : |φ - θ₀| ≤ π := abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hdiff_le : |φ - θ| ≤ π + 1 / 2 := by
    have ht : |φ - θ| ≤ |φ - θ₀| + |θ₀ - θ| := by
      simpa [sub_add_sub_cancel] using abs_add_le (φ - θ₀) (θ₀ - θ)
    linarith
  have hnorm_sq : ‖Complex.exp ((φ : ℂ) * I) - z‖ ^ 2 =
      h ^ 2 + 4 * r * Real.sin ((φ - θ) / 2) ^ 2 := by
    have hfac : Complex.exp ((φ : ℂ) * I) - z =
        Complex.exp ((θ : ℂ) * I) * (Complex.exp (((φ - θ : ℝ) : ℂ) * I) - (r : ℂ)) := by
      rw [mul_sub, ← Complex.exp_add, show (θ : ℂ) * I + ((φ - θ : ℝ) : ℂ) * I = (φ : ℂ) * I by
        push_cast; ring, mul_comm (Complex.exp _), Complex.norm_mul_exp_arg_mul_I]
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, sub_zero]
    have hcs : Real.cos (φ - θ) = 1 - 2 * Real.sin ((φ - θ) / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' ((φ - θ) / 2)
      rw [show 2 * ((φ - θ) / 2) = φ - θ by ring] at h1
      linarith [Real.sin_sq_add_cos_sq ((φ - θ) / 2)]
    nlinarith [hcs, Real.sin_sq_add_cos_sq (φ - θ)]
  have hsin_lb : |φ - θ| / 8 ≤ |Real.sin ((φ - θ) / 2)| := by
    set u := |φ - θ| / 2
    have hu0 : 0 ≤ u := by positivity
    have hu2 : u ≤ 2 := by dsimp only [u]; linarith [Real.pi_lt_d2]
    have hq : u / 4 ≤ Real.sin u := by
      by_cases hhalf : u ≤ π / 2
      · have h1 := Real.mul_le_sin hu0 hhalf
        have h2 : (1 / 4 : ℝ) ≤ 2 / π := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
        nlinarith
      · push Not at hhalf
        have h1 := Real.mul_le_sin (by linarith [Real.pi_gt_three] : 0 ≤ π - u) (by linarith)
        rw [Real.sin_pi_sub] at h1
        have h2 : u / 4 ≤ (2 / π) * (π - u) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) Real.pi_pos]
          nlinarith [Real.pi_gt_three]
        exact h2.trans h1
    have habs : |Real.sin ((φ - θ) / 2)| = Real.sin u := by
      rcases le_or_gt 0 (φ - θ) with hge | hlt
      · have hpos : (φ - θ) / 2 ≤ π := by
          dsimp only [u] at hu2; rw [abs_of_nonneg hge] at hu2; linarith [Real.pi_gt_three]
        rw [show u = (φ - θ) / 2 by simp [u, abs_of_nonneg hge],
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hpos)]
      · have hneg : -(φ - θ) / 2 ≤ π := by
          dsimp only [u] at hu2; rw [abs_of_neg hlt] at hu2; linarith [Real.pi_gt_three]
        rw [show u = -(φ - θ) / 2 by simp [u, abs_of_neg hlt],
          show Real.sin ((φ - θ) / 2) = -Real.sin (-(φ - θ) / 2) by
            rw [neg_div, Real.sin_neg, neg_neg], abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hneg)]
    rw [habs]; dsimp only [u] at hq; linarith
  have hsin_sq_lb : (φ - θ) ^ 2 / 64 ≤ Real.sin ((φ - θ) / 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsin_lb 2
    rw [sq_abs, div_pow, sq_abs] at h1; linarith
  have htri_sq : (φ - θ₀) ^ 2 ≤ 2 * (φ - θ) ^ 2 + 2 * h ^ 2 := by
    have h1 : |φ - θ₀| ≤ |φ - θ| + h := by
      have ht : |φ - θ₀| ≤ |φ - θ| + |θ - θ₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (φ - θ) (θ - θ₀)
      rw [abs_sub_comm θ θ₀] at ht; linarith
    have h2 : (φ - θ₀) ^ 2 ≤ (|φ - θ| + h) ^ 2 := by
      rw [← sq_abs (φ - θ₀)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (|φ - θ| - h), sq_abs (φ - θ)]
  have hden_lb : (1 / 128 : ℝ) * (h ^ 2 + (φ - θ₀) ^ 2) ≤ ‖Complex.exp ((φ : ℂ) * I) - z‖ ^ 2 := by
    rw [hnorm_sq]; nlinarith [sq_nonneg h, sq_nonneg (φ - θ)]
  have hden_pos : 0 < ‖Complex.exp ((φ : ℂ) * I) - z‖ ^ 2 := by
    have : 0 < (1 / 128 : ℝ) * (h ^ 2 + (φ - θ₀) ^ 2) := by positivity
    linarith
  rw [poissonKernel_def, sub_zero, sub_zero, Complex.norm_exp_ofReal_mul_I, one_pow,
    div_le_div_iff₀ hden_pos (by positivity)]
  nlinarith

private lemma maximalFunction_indicator_Icc_ne_top {g : ℝ → ℝ} (hg : Continuous g) (θ₀ : ℝ) :
    TauCeti.maximalFunction volume ((Icc (-3 * π) (3 * π)).indicator g) θ₀ ≠ ⊤ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -3 * π) (b := 3 * π)).exists_bound_of_continuousOn
    hg.continuousOn
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((TauCeti.maximalFunction_le_eLpNormEssSup volume _ θ₀).trans
      (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun φ ↦ by
        by_cases hφ : φ ∈ Icc (-3 * π) (3 * π)
        · rw [indicator_of_mem hφ, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hM φ hφ).trans (le_max_left M 0))
        · rw [indicator_of_notMem hφ, eNorm_zero]; exact bot_le)))

private lemma norm_le_sq_maximalFunction_of_outer_annulus {q : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hq : DifferentiableOn ℂ q (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz_half : 1 / 2 ≤ ‖z‖) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ closedBall (Complex.arg z) (1 - ‖z‖)) :
    ‖q z‖ ≤
      (400 * (TauCeti.maximalFunction volume
        ((Icc (-3 * π) (3 * π)).indicator (fun φ ↦ Real.sqrt ‖q (Complex.exp ((φ : ℂ) * I))‖))
        θ₀).toReal) ^ 2 := by
  set h := 1 - ‖z‖
  set g : ℝ → ℝ := fun φ ↦ Real.sqrt ‖q (Complex.exp ((φ : ℂ) * I))‖
  set gTilde : ℝ → ℝ := (Icc (-3 * π) (3 * π)).indicator g
  have hh_pos : 0 < h := by linarith [mem_ball_zero_iff.mp hz]
  have hθ₀_dist : |θ₀ - Complex.arg z| ≤ h := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hθ₀
  have hIcc_sub : Icc (θ₀ - π) (θ₀ + π) ⊆ Icc (-3 * π) (3 * π) := fun φ hφ ↦ by
    have h1 := Complex.neg_pi_lt_arg z; have h2 := Complex.arg_le_pi z
    have h3 := abs_le.mp hθ₀_dist
    exact ⟨by linarith [hφ.1, Real.pi_gt_three], by linarith [hφ.2, Real.pi_gt_three]⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (π / h)
  have hN : π < 2 ^ (N + 1) * h := (div_lt_iff₀ hh_pos).mp (hN_gt.trans (by
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).trans
      (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self N))))
  have hg_cont : Continuous g :=
    (hq.continuousOn.comp_continuous (by fun_prop) fun φ ↦ by
      rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I]; exact hR).norm.sqrt
  have hK_cont : Continuous (fun φ : ℝ ↦ poissonKernel 0 z (Complex.exp ((φ : ℂ) * I))) :=
    (TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp
      (by simpa [abs_one] using sphere_disjoint_ball) hz)).comp_continuous (by fun_prop) fun _ ↦ by
      simp
  have hP_lint : ENNReal.ofReal (TauCeti.planarPoissonIntegral (fun ζ ↦ Real.sqrt ‖q ζ‖) 0 1 z) =
      ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ φ in Icc (θ₀ - π) (θ₀ + π),
        ENNReal.ofReal (poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ) := by
    have hP_eq : TauCeti.planarPoissonIntegral (fun ζ ↦ Real.sqrt ‖q ζ‖) 0 1 z =
        (2 * π)⁻¹ * ∫ φ in (θ₀ - π)..(θ₀ + π),
          poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ := by
      rw [TauCeti.planarPoissonIntegral_def, Real.circleAverage_eq_integral_add (θ₀ - π)]
      simp only [smul_eq_mul, Pi.mul_apply, circleMap, zero_add, Complex.ofReal_one, one_mul]
      congr 1
      rw [intervalIntegral.integral_comp_add_right
        (fun φ ↦ poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ) (θ₀ - π)]
      congr 1 <;> ring
    have hP_ic : IntegrableOn (fun φ : ℝ ↦ poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ)
        (Icc (θ₀ - π) (θ₀ + π)) := (hK_cont.mul hg_cont).integrableOn_Icc
    rw [hP_eq, ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hP_ic
        (ae_restrict_of_forall_mem measurableSet_Icc fun φ _ ↦ mul_nonneg
          (TauCeti.poissonKernel_nonneg (by
            simpa only [sub_zero, Complex.norm_exp_ofReal_mul_I] using
              (mem_ball_zero_iff.mp hz).le))
          (Real.sqrt_nonneg _))]
  have hdyadic : ∀ φ ∈ Icc (θ₀ - π) (θ₀ + π),
      256 * h / (h ^ 2 + (φ - θ₀) ^ 2) ≤ ∑ k ∈ Finset.range (N + 1),
        (256 / (4 ^ k * h)) * (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun _ ↦ (1 : ℝ)) φ := by
    intro φ hφ
    have hnn : ∀ k ∈ Finset.range (N + 1), 0 ≤ (256 / (4 ^ k * h)) *
        (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun _ ↦ (1 : ℝ)) φ := fun k _ ↦
      mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    by_cases h0 : |φ - θ₀| < 2 * h
    · refine (le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.succ_pos N))))
      rw [indicator_of_mem (by simpa [Metric.mem_ball, Real.dist_eq] using h0), mul_one, pow_zero,
        one_mul, div_le_div_iff₀ (by positivity) hh_pos]
      nlinarith [sq_nonneg (φ - θ₀)]
    · push Not at h0; classical
      let S : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦ |φ - θ₀| < 2 ^ (k + 1) * h
      have hS_ne : S.Nonempty := ⟨N, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_self N),
          (abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩).trans_lt hN⟩⟩
      let k := S.min' hS_ne
      have hk_mem := Finset.min'_mem S hS_ne
      have hk_lt : |φ - θ₀| < 2 ^ (k + 1) * h := (Finset.mem_filter.mp hk_mem).2
      have hk_pos : 0 < k := by
        by_contra hle; have hk0 := Nat.eq_zero_of_not_pos hle
        rw [hk0, zero_add, pow_one] at hk_lt; linarith
      have hk_ge : 2 ^ k * h ≤ |φ - θ₀| := by
        by_contra hlt; push Not at hlt
        have hpred : k - 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
                                    omega), by rwa [Nat.sub_add_cancel hk_pos]⟩
        have := Finset.min'_le S (k - 1) hpred; omega
      have hsq_ge : 4 ^ k * h ^ 2 ≤ (φ - θ₀) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hk_ge 2
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs] at h1; norm_num at h1; exact h1
      refine (le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_filter.mp hk_mem).1))
      rw [indicator_of_mem (by simpa [Metric.mem_ball, Real.dist_eq] using hk_lt), mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg h]
  have hsum_le : (∫⁻ φ in Icc (θ₀ - π) (θ₀ + π),
      ENNReal.ofReal (poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ)) ≤
      ENNReal.ofReal 2048 * TauCeti.maximalFunction volume gTilde θ₀ := by
    have hpt : ∀ φ ∈ Icc (θ₀ - π) (θ₀ + π),
        ENNReal.ofReal (poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ) ≤
          ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (256 / (4 ^ k * h)) *
            (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun ψ ↦ ‖gTilde ψ‖ₑ) φ := fun φ hφ ↦ by
      have hprod : poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ ≤
          ∑ k ∈ Finset.range (N + 1), (256 / (4 ^ k * h)) *
            (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun _ ↦ (1 : ℝ)) φ * g φ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((poissonKernel_le_of_outer_annulus hz hz_half hθ₀ hφ).trans (hdyadic φ hφ))
          (Real.sqrt_nonneg _)
      refine (ENNReal.ofReal_le_ofReal hprod).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          (Real.sqrt_nonneg _)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]; gcongr
      by_cases hm : φ ∈ ball θ₀ (2 ^ (k + 1) * h)
      · rw [indicator_of_mem hm, indicator_of_mem hm, one_mul, ← ofReal_norm,
          Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ Real.sqrt_nonneg _) _),
          indicator_of_mem (hIcc_sub hφ)]
      · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul, ENNReal.ofReal_zero]
    calc (∫⁻ φ in Icc (θ₀ - π) (θ₀ + π),
            ENNReal.ofReal (poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ))
        ≤ ∫⁻ φ in Icc (θ₀ - π) (θ₀ + π), ∑ k ∈ Finset.range (N + 1),
            ENNReal.ofReal (256 / (4 ^ k * h)) *
              (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun ψ ↦ ‖gTilde ψ‖ₑ) φ :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = ∑ k ∈ Finset.range (N + 1), ∫⁻ φ in Icc (θ₀ - π) (θ₀ + π),
            ENNReal.ofReal (256 / (4 ^ k * h)) *
              (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun ψ ↦ ‖gTilde ψ‖ₑ) φ :=
          lintegral_finsetSum _ fun k _ ↦ measurable_const.mul
            ((hg_cont.measurable.indicator measurableSet_Icc).eNorm.indicator measurableSet_ball)
      _ ≤ ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (256 / (4 ^ k * h)) *
            (volume (ball θ₀ (2 ^ (k + 1) * h)) * TauCeti.maximalFunction volume gTilde θ₀) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_of_nonneg_left (((setLIntegral_le_lintegral _ _).trans_eq
            (lintegral_indicator measurableSet_ball _)).trans
            (TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction
              (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top))) bot_le
      _ = (∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (1024 * (1 / 2 : ℝ) ^ k)) *
            TauCeti.maximalFunction volume gTilde θ₀ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.volume_ball, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2
          rw [pow_succ, show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num,
            one_div, inv_pow]
          field_simp [hh_pos.ne']; norm_num
      _ ≤ ENNReal.ofReal 2048 * TauCeti.maximalFunction volume gTilde θ₀ := by
          gcongr; rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
          refine ENNReal.ofReal_le_ofReal ?_; rw [← Finset.mul_sum]
          have hgeom : ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
            rw [geom_sum_eq (by norm_num)]
            have hnn : 0 ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
            linarith [show ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (N + 1) by ring]
          nlinarith
  have hP_le_M : ENNReal.ofReal (Real.sqrt ‖q z‖) ≤
      ENNReal.ofReal 400 * TauCeti.maximalFunction volume gTilde θ₀ :=
    calc ENNReal.ofReal (Real.sqrt ‖q z‖)
        ≤ ENNReal.ofReal (TauCeti.planarPoissonIntegral (fun ζ ↦ Real.sqrt ‖q ζ‖) 0 1 z) :=
          ENNReal.ofReal_le_ofReal (sqrt_norm_le_planarPoissonIntegral hR hq hz)
      _ ≤ ENNReal.ofReal (2 * π)⁻¹ *
            (ENNReal.ofReal 2048 * TauCeti.maximalFunction volume gTilde θ₀) := by
          rw [hP_lint]; gcongr
      _ = ENNReal.ofReal ((2 * π)⁻¹ * 2048) * TauCeti.maximalFunction volume gTilde θ₀ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal 400 * TauCeti.maximalFunction volume gTilde θ₀ := by
          gcongr; rw [inv_mul_eq_div, div_le_iff₀ Real.two_pi_pos]; linarith [Real.pi_gt_three]
  have hsqrt : Real.sqrt ‖q z‖ ≤ 400 * (TauCeti.maximalFunction volume gTilde θ₀).toReal := by
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (maximalFunction_indicator_Icc_ne_top hg_cont θ₀))
      hP_le_M
    rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)] at hto
  simpa [Real.sq_sqrt (norm_nonneg _)] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2

/-- Universal Carleson embedding constant for `Complex.DiskBMOASpace`. -/
def bmoaCarlesonConst : ℝ := 32 / 9 * π + 2 * (18 * π * 400 ^ 2 * 32 * (6 * π))

/-- Definitional unfolding lemma for `bmoaCarlesonConst`. -/
theorem bmoaCarlesonConst_def :
    bmoaCarlesonConst = 32 / 9 * π + 2 * (18 * π * 400 ^ 2 * 32 * (6 * π)) := by rfl

/-- Positivity of the universal BMOA Carleson embedding constant `bmoaCarlesonConst`. -/
theorem bmoaCarlesonConst_pos : 0 < bmoaCarlesonConst := by unfold bmoaCarlesonConst; positivity

/-- **BMOA Carleson embedding**: for `f : DiskBMOASpace`, `0 < ρ < 1`, and `q` holomorphic on
`ball 0 R` (`1 < R`), the weighted Littlewood–Paley integral of `‖deriv f_ρ‖^2 * ‖q‖` is bounded
by `bmoaCarlesonConst * f.bmoaSeminorm ^ 2 * Real.circleAverage (‖q ·‖) 0 1`. -/
theorem bmoa_carleson_embedding (f : DiskBMOASpace) {ρ R : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hR : 1 < R) {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball (0 : ℂ) R)) :
    (∫ z in ball (0 : ℂ) 1,
        ‖deriv (fun w ↦ f ((ρ : ℂ) * w)) z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) ≤
      bmoaCarlesonConst * f.bmoaSeminorm ^ 2 * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
  let fρ : ℂ → ℂ := fun w ↦ f ((ρ : ℂ) * w)
  have hRρ : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
  have hfρ_diff : DifferentiableOn ℂ fρ (ball (0 : ℂ) ρ⁻¹) :=
    differentiableOn_dilate_inv f.differentiableOn hρ0
  have hcl : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR
  have hsph : sphere (0 : ℂ) |(1 : ℝ)| ⊆ ball (0 : ℂ) R := by
    rw [abs_one]; exact sphere_subset_closedBall.trans hcl
  have havg_nn : 0 ≤ Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
    have h0 := Real.circleAverage_mono (continuousOn_const.circleIntegrable')
      ((hq.continuousOn.mono hsph).norm).circleIntegrable' fun ζ _ ↦ norm_nonneg (q ζ)
    rwa [Real.circleAverage_const] at h0
  let B_in : Set ℂ := ball (0 : ℂ) (1 / 2)
  let A_out : Set ℂ := ball (0 : ℂ) 1 ∩ {w : ℂ | 1 / 2 ≤ ‖w‖}
  have hA_meas : MeasurableSet A_out :=
    measurableSet_ball.inter (measurableSet_le measurable_const continuous_norm.measurable)
  have hunion : ball (0 : ℂ) 1 = B_in ∪ A_out := by
    ext w; simp only [B_in, A_out, mem_union, mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq]
    constructor
    · intro hw
      rcases lt_or_ge ‖w‖ (1 / 2) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hw, h⟩
    · rintro (h | ⟨hw, _⟩)
      · linarith
      · exact hw
  have hdisj : Disjoint B_in A_out :=
    Set.disjoint_left.mpr fun w hwB hwA ↦ not_le.mpr (mem_ball_zero_iff.mp hwB) hwA.2
  have hprod_cl : ContinuousOn (fun z ↦ ‖deriv fρ z‖ ^ 2 * ‖q z‖) (closedBall (0 : ℂ) 1) :=
    (((hfρ_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
      (closedBall_subset_ball hRρ)).norm.pow 2).mul (hq.continuousOn.mono hcl).norm
  have hint_all : IntegrableOn (fun z ↦ ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖))
      (ball (0 : ℂ) 1) := by
    simpa [smul_eq_mul, mul_comm] using integrableOn_log_inv_norm_smul_of_continuousOn hprod_cl
  have hsplit : (∫ z in ball (0 : ℂ) 1, ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) =
      (∫ z in B_in, ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) +
      (∫ z in A_out, ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) := by
    rw [hunion, setIntegral_union hdisj hA_meas
      (hint_all.mono_set (by rw [hunion]; exact subset_union_left))
      (hint_all.mono_set (by rw [hunion]; exact subset_union_right))]
  have hlog_ball : (∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖)) = π / 2 := by
    have hlp := congrArg Complex.re
      (littlewood_paley_pairing_eq (R := 2) one_lt_two differentiableOn_id differentiableOn_id)
    have hlhs : (∫ θ : AddCircle (1 : ℝ),
        star (id (AddCircle.fourier (1 : ℤ) θ)) * id (AddCircle.fourier
            (1 : ℤ) θ) ∂AddCircle.haarAddCircle) = 1 := by
      rw [show (fun θ : AddCircle (1 : ℝ) ↦
          star (id (AddCircle.fourier (1 : ℤ) θ)) * id (AddCircle.fourier (1 : ℤ) θ)) =
              fun _ ↦ (1 : ℂ) by
        ext θ
        rw [id_eq, Complex.star_def, mul_comm, Complex.mul_conj', AddCircle.fourier_apply,
            one_zsmul,
          Circle.norm_coe]; simp]; simp
    have hrhs : (∫ z in ball (0 : ℂ) 1,
        star (deriv (id : ℂ → ℂ) z) * deriv (id : ℂ → ℂ) z * (Real.log (1 / ‖z‖) : ℂ)) =
        ((∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_ball fun z _ ↦ by simp
    rw [hlhs, hrhs, id_eq, mul_zero, zero_add, ← Complex.ofReal_mul, Complex.one_re,
      Complex.ofReal_re] at hlp
    have hmul : π / 2 * 1 = π / 2 * (2 / π * ∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖)) :=
      congrArg (π / 2 * ·) hlp
    have h1 : π / 2 * (2 / π * ∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖)) =
        ∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) := by field_simp [Real.pi_ne_zero]
    linarith
  have hinner : (∫ z in B_in, ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) ≤
      32 / 9 * π * f.bmoaSeminorm ^ 2 * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
    have hB_sub : B_in ⊆ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num)
    have hpt_in : ∀ z ∈ B_in, ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖) ≤
        (64 / 9 * f.bmoaSeminorm ^ 2 * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) *
          Real.log (1 / ‖z‖) := fun z hz ↦ by
      have hz1 : z ∈ ball (0 : ℂ) 1 := hB_sub hz
      have hρz_half : ‖(ρ : ℂ) * z‖ < 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
        nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      have hρz_ball : (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
      have hdf_le : ‖deriv fρ z‖ ≤ 4 / 3 * f.bmoaSeminorm := by
        rw [deriv_dilate_apply f.differentiableOn hρz_ball, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ0.le]
        have h34 : (3 / 4 : ℝ) ≤ 1 - ‖(ρ : ℂ) * z‖ ^ 2 := by
          nlinarith [norm_nonneg ((ρ : ℂ) * z)]
        nlinarith [f.one_sub_norm_sq_mul_norm_deriv_le_bmoaSeminorm hρz_ball,
          norm_nonneg (deriv f ((ρ : ℂ) * z))]
      have hq_le : ‖q z‖ ≤ 4 * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
        rw [holomorphic_eq_circleAverage_poissonKernel_smul hR hq hz1]
        have hK_cont : ContinuousOn (poissonKernel 0 z) (sphere (0 : ℂ) |(1 : ℝ)|) :=
          TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp
            (by simpa [abs_one] using sphere_disjoint_ball) hz1)
        have hnorm_le : ‖Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • q ζ) 0 1‖ ≤
            Real.circleAverage (fun ζ ↦ ‖poissonKernel 0 z ζ • q ζ‖) 0 1 := by
          rw [Real.circleAverage_def, Real.circleAverage_def, norm_smul,
            Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le) (by positivity)
        have hmono := Real.circleAverage_mono
          (f₁ := fun ζ ↦ ‖poissonKernel 0 z ζ • q ζ‖) (f₂ := fun ζ ↦ (4 : ℝ) * ‖q ζ‖)
          ((hK_cont.smul (hq.continuousOn.mono hsph)).norm).circleIntegrable'
          ((continuousOn_const (c := (4 : ℝ))).mul
            (hq.continuousOn.mono hsph).norm).circleIntegrable'
          (fun ζ hζ ↦ by
            rw [abs_one, mem_sphere_zero_iff_norm] at hζ
            rw [norm_smul, Real.norm_of_nonneg (TauCeti.poissonKernel_nonneg (by
              rw [sub_zero, sub_zero, hζ]; exact (mem_ball_zero_iff.mp hz1).le))]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [poissonKernel_def, sub_zero, sub_zero, hζ, one_pow]
            have hd : 1 / 2 ≤ ‖ζ - z‖ := by linarith [norm_sub_norm_le ζ z, mem_ball_zero_iff.mp hz]
            rw [div_le_iff₀ (by nlinarith)]; nlinarith [sq_nonneg ‖z‖])
        have h4 : Real.circleAverage (fun ζ ↦ (4 : ℝ) * ‖q ζ‖) 0 1 =
            4 * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
          simpa only [smul_eq_mul] using (Real.circleAverage_fun_smul
            (f := fun ζ ↦ ‖q ζ‖) (c := (0 : ℂ)) (R := 1) (a := (4 : ℝ)))
        exact hnorm_le.trans (hmono.trans_eq h4)
      have hlog_nn : 0 ≤ Real.log (1 / ‖z‖) := by
        rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
        · simp [← h0]
        · exact Real.log_nonneg ((one_le_div hpos).mpr (mem_ball_zero_iff.mp hz1).le)
      have hdf_sq : ‖deriv fρ z‖ ^ 2 ≤ 16 / 9 * f.bmoaSeminorm ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hdf_le 2]
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (q z)]) hlog_nn
    calc
      (∫ z in B_in, ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖))
          ≤ (64 / 9 * f.bmoaSeminorm ^ 2 * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) *
              ∫ z in B_in, Real.log (1 / ‖z‖) := by
            rw [← integral_const_mul]
            exact setIntegral_mono_on (hint_all.mono_set hB_sub)
              ((integrableOn_log_inv_norm_ball.mono_set hB_sub).const_mul _) measurableSet_ball
              hpt_in
        _ ≤ (64 / 9 * f.bmoaSeminorm ^ 2 * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) *
              ∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) := by
            refine mul_le_mul_of_nonneg_left
              (setIntegral_mono_set integrableOn_log_inv_norm_ball ?_ hB_sub.eventuallySubset)
              (by positivity)
            filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
            rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
            · simp [← h0]
            · exact Real.log_nonneg ((one_le_div hpos).mpr (mem_ball_zero_iff.mp hz).le)
        _ = 32 / 9 * π * f.bmoaSeminorm ^ 2 * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
            rw [hlog_ball]; ring
  have houter : (∫ z in A_out, ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) ≤
      2 * (18 * π * 400 ^ 2 * 32 * (6 * π)) * f.bmoaSeminorm ^ 2 *
        Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
    let gTilde : ℝ → ℝ :=
      (Icc (-3 * π) (3 * π)).indicator (fun φ ↦ Real.sqrt ‖q (Complex.exp ((φ : ℂ) * I))‖)
    let M_sq : ℝ → ℝ := fun θ₀ ↦ (400 * (TauCeti.maximalFunction volume gTilde θ₀).toReal) ^ 2
    have hg_cont : Continuous (fun φ : ℝ ↦ Real.sqrt ‖q (Complex.exp ((φ : ℂ) * I))‖) :=
      (hq.continuousOn.comp_continuous (by fun_prop) fun φ ↦ by
        rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I]; exact hR).norm.sqrt
    let wt : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (‖deriv fρ w‖ ^ 2 * (1 - ‖w‖ ^ 2))
    have hwt_meas : Measurable wt :=
      (((measurable_deriv fρ).norm.pow_const 2).mul
        (measurable_const.sub (continuous_norm.measurable.pow_const 2))).ennreal_ofReal
    let μ_ann : Measure ℂ := (bmoaCarlesonMeasure fρ).restrict {w : ℂ | 1 / 2 ≤ ‖w‖}
    have hμ_ann_eq : μ_ann = (volume.restrict A_out).withDensity wt := by
      simp only [μ_ann, bmoaCarlesonMeasure_def, wt]
      rw [restrict_withDensity (measurableSet_le measurable_const continuous_norm.measurable),
        Measure.restrict_restrict (measurableSet_le measurable_const continuous_norm.measurable),
        inter_comm]
    have hsec : ∀ (θ₀ : ℝ) {h : ℝ}, 0 < h → bmoaCarlesonMeasure fρ (bmoaCarlesonSector θ₀ h) ≤
        ENNReal.ofReal (9 * π * f.bmoaSeminorm ^ 2 * h) := fun θ₀ {h} hh ↦
      bmoaCarlesonMeasure_sector_le_of_poissonEnergy
        (fun _ hz₀ ↦ bmoaCarlesonMeasure_poissonEnergy_dilate_le f hρ0 hρ1 hz₀) θ₀ hh
    have hdist : ∀ t : ℝ, 0 < t → μ_ann {w : ℂ | t < ‖q w‖} ≤
        ENNReal.ofReal (18 * π * f.bmoaSeminorm ^ 2) * volume {θ₀ : ℝ | t < M_sq θ₀} := fun t _ ↦ by
      let E : Set ℂ := {w ∈ ball (0 : ℂ) 1 | 1 / 2 ≤ ‖w‖ ∧ t < ‖q w‖}
      have hμE : μ_ann {w : ℂ | t < ‖q w‖} = bmoaCarlesonMeasure fρ E := by
        have hcar : (bmoaCarlesonMeasure fρ).restrict (ball (0 : ℂ) 1) =
            bmoaCarlesonMeasure fρ := by
          rw [bmoaCarlesonMeasure_def, restrict_withDensity measurableSet_ball,
            Measure.restrict_restrict measurableSet_ball, inter_self]
        rw [Measure.restrict_apply' (measurableSet_le measurable_const continuous_norm.measurable)]
        nth_rw 1 [← hcar]; rw [Measure.restrict_apply' measurableSet_ball]
        exact congrArg (bmoaCarlesonMeasure fρ) (by
          ext w; exact ⟨fun ⟨⟨ht, hh⟩, hb⟩ ↦ ⟨hb, hh, ht⟩, fun ⟨hb, hh, ht⟩ ↦ ⟨⟨ht, hh⟩, hb⟩⟩)
      rw [hμE]
      obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
        Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
          E Complex.arg (fun w ↦ 1 - ‖w‖) (1 / 2) (fun w hw ↦ by linarith [hw.2.1]) 4 (by norm_num)
      have hu_cnt : u.Countable := hu_disj.countable_of_nonempty_interior fun w hw ↦
        ⟨Complex.arg w, (interior_mono ball_subset_closedBall) (by
          rw [isOpen_ball.interior_eq]
          exact mem_ball_self (by linarith [mem_ball_zero_iff.mp (hu_sub hw).1]))⟩
      have hE_sub : E ⊆ ⋃ b ∈ u, bmoaCarlesonSector (Complex.arg b) (4 * (1 - ‖b‖)) := fun w hw ↦ by
        obtain ⟨b, hbu, hsub⟩ := hu_cov w hw
        have hrw : 0 < 1 - ‖w‖ := by linarith [mem_ball_zero_iff.mp hw.1]
        have hp := hsub (by simp [Metric.mem_closedBall, abs_of_pos hrw] :
          Complex.arg w + (1 - ‖w‖) ∈ closedBall (Complex.arg w) (1 - ‖w‖))
        have hm := hsub (by simp [Metric.mem_closedBall, abs_of_pos hrw] :
          Complex.arg w - (1 - ‖w‖) ∈ closedBall (Complex.arg w) (1 - ‖w‖))
        rw [Metric.mem_closedBall, Real.dist_eq] at hp hm
        exact mem_biUnion hbu (mem_bmoaCarlesonSector_iff.mpr
          ⟨hw.1, by linarith [(abs_le.mp hp).2, (abs_le.mp hm).1], by
            simpa [Metric.mem_closedBall, Real.dist_eq] using hsub (mem_closedBall_self hrw.le)⟩)
      have hU_sub : (⋃ b ∈ u, closedBall (Complex.arg b) (1 - ‖b‖)) ⊆ {θ₀ : ℝ | t < M_sq θ₀} := by
        intro θ₀ hθ₀; obtain ⟨b, hbu, hθb⟩ := mem_iUnion₂.mp hθ₀; have hbE := hu_sub hbu
        exact hbE.2.2.trans_le
          (norm_le_sq_maximalFunction_of_outer_annulus hR hq hbE.1 hbE.2.1 hθb)
      calc bmoaCarlesonMeasure fρ E
          ≤ ∑' b : u, bmoaCarlesonMeasure fρ
              (bmoaCarlesonSector (Complex.arg b.val) (4 * (1 - ‖b.val‖))) :=
            (measure_mono hE_sub).trans (measure_biUnion_le _ hu_cnt _)
        _ ≤ ∑' b : u, ENNReal.ofReal (9 * π * f.bmoaSeminorm ^ 2 * (4 * (1 - ‖b.val‖))) :=
            tsum_le_tsum fun b ↦ hsec (Complex.arg b.val)
              (by linarith [mem_ball_zero_iff.mp (hu_sub b.property).1])
        _ = ENNReal.ofReal (18 * π * f.bmoaSeminorm ^ 2) *
              volume (⋃ b ∈ u, closedBall (Complex.arg b) (1 - ‖b‖)) := by
            rw [measure_biUnion hu_cnt hu_disj (fun _ _ ↦ measurableSet_closedBall),
              ← ENNReal.tsum_mul_left]
            refine tsum_congr fun b ↦ ?_
            rw [Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (18 * π * f.bmoaSeminorm ^ 2) * volume {θ₀ : ℝ | t < M_sq θ₀} := by
            gcongr
    have hq_aemeas : AEMeasurable (fun w : ℂ ↦ ‖q w‖) μ_ann := by
      have hμ_r : μ_ann.restrict (ball (0 : ℂ) 1) = μ_ann := by
        rw [hμ_ann_eq, restrict_withDensity measurableSet_ball,
          Measure.restrict_restrict measurableSet_ball, inter_eq_right.mpr inter_subset_left]
      rw [← hμ_r]
      exact ((hq.continuousOn.mono (ball_subset_ball hR.le)).norm).aemeasurable measurableSet_ball
    have hmax_L2 := TauCeti.lintegral_rpow_maximalFunction_le (f := gTilde) volume
      (hg_cont.measurable.indicator measurableSet_Icc).eNorm.aemeasurable (p := 2) one_lt_two
    rw [show TauCeti.maximalFunctionConst (Module.finrank ℝ ℝ) 2 = ENNReal.ofReal 32 by
      rw [TauCeti.maximalFunctionConst_def, Module.finrank_self, pow_one,
        show 2 * (2 : ℝ) * 2 ^ ((2 : ℝ) - 1) / ((2 : ℝ) - 1) = 8 by norm_num,
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]; norm_num] at hmax_L2
    have hgTilde_L2 : (∫⁻ θ₀ : ℝ, ‖gTilde θ₀‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal (6 * π * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) := by
      have hpt : (fun θ₀ : ℝ ↦ ‖gTilde θ₀‖ₑ ^ (2 : ℝ)) = (Icc (-3 * π) (3 * π)).indicator
          (fun θ₀ ↦ ENNReal.ofReal ‖q (Complex.exp ((θ₀ : ℂ) * I))‖) := by
        ext θ₀; by_cases hθ : θ₀ ∈ Icc (-3 * π) (3 * π)
        · simp only [gTilde, indicator_of_mem hθ]
          rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _), ENNReal.rpow_two,
            ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
        · dsimp only [gTilde]; rw [indicator_of_notMem hθ, indicator_of_notMem hθ]; simp
      have hqc : Continuous (fun θ₀ : ℝ ↦ ‖q (Complex.exp ((θ₀ : ℂ) * I))‖) :=
        (hq.continuousOn.comp_continuous (by fun_prop) fun φ ↦ by
          rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I]; exact hR).norm
      have hper : Function.Periodic (fun θ₀ : ℝ ↦ ‖q (Complex.exp ((θ₀ : ℂ) * I))‖) (2 * π) :=
        fun θ₀ ↦ by
          change ‖q (Complex.exp (((θ₀ + 2 * π : ℝ) : ℂ) * I))‖ = _
          rw [show ((θ₀ + 2 * π : ℝ) : ℂ) * I = (θ₀ : ℂ) * I + 2 * π * I by push_cast; ring,
            Complex.exp_periodic]
      have hint3 : (∫ θ₀ in (-3 * π)..(3 * π), ‖q (Complex.exp ((θ₀ : ℂ) * I))‖) =
          6 * π * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hqc.intervalIntegrable (-3 * π) π)
          (hqc.intervalIntegrable π (3 * π)),
          ← intervalIntegral.integral_add_adjacent_intervals (hqc.intervalIntegrable (-3 * π) (-π))
          (hqc.intervalIntegrable (-π) π)]
        have h1 := hper.intervalIntegral_add_eq (-3 * π) 0
        have h2 := hper.intervalIntegral_add_eq (-π) 0
        have h3 := hper.intervalIntegral_add_eq π 0
        rw [show -3 * π + 2 * π = -π by ring, zero_add] at h1
        rw [show -π + 2 * π = π by ring, zero_add] at h2
        rw [show π + 2 * π = 3 * π by ring, zero_add] at h3
        have hc : (∫ θ₀ in (0 : ℝ)..(2 * π), ‖q (Complex.exp ((θ₀ : ℂ) * I))‖) =
            2 * π * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
          rw [Real.circleAverage_def, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
          simp [circleMap]
        rw [h1, h2, h3, hc]; ring
      rw [hpt, lintegral_indicator measurableSet_Icc,
        ← ofReal_integral_eq_lintegral_ofReal hqc.integrableOn_Icc
          (.of_forall fun _ ↦ norm_nonneg _),
        integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), hint3]
    have hμ_lint : (∫⁻ w, ENNReal.ofReal ‖q w‖ ∂μ_ann) ≤
        ENNReal.ofReal (18 * π * 400 ^ 2 * 32 * (6 * π) * f.bmoaSeminorm ^ 2 *
          Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) := by
      calc (∫⁻ w, ENNReal.ofReal ‖q w‖ ∂μ_ann)
          = ∫⁻ t in Ioi (0 : ℝ), μ_ann {w : ℂ | t < ‖q w‖} :=
            lintegral_eq_lintegral_meas_lt μ_ann (.of_forall fun _ ↦ norm_nonneg _) hq_aemeas
        _ ≤ ENNReal.ofReal (18 * π * f.bmoaSeminorm ^ 2) *
              ∫⁻ t in Ioi (0 : ℝ), volume {θ₀ : ℝ | t < M_sq θ₀} := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact setLIntegral_mono' measurableSet_Ioi fun t ht ↦ hdist t ht
        _ = ENNReal.ofReal (18 * π * f.bmoaSeminorm ^ 2) *
              (ENNReal.ofReal (400 ^ 2) *
                ∫⁻ θ₀ : ℝ, (TauCeti.maximalFunction volume gTilde θ₀) ^ (2 : ℝ)) := by
            congr 1
            rw [← lintegral_eq_lintegral_meas_lt (f := M_sq) volume (.of_forall fun _ ↦ sq_nonneg _)
              ((measurable_const.mul (TauCeti.measurable_maximalFunction volume
                gTilde).ennreal_toReal).pow_const 2).aemeasurable,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun θ₀ ↦ ?_
            simp only [M_sq, mul_pow]
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (maximalFunction_indicator_Icc_ne_top hg_cont θ₀),
              ENNReal.rpow_two]
        _ ≤ ENNReal.ofReal (18 * π * f.bmoaSeminorm ^ 2) *
              (ENNReal.ofReal (400 ^ 2) * (ENNReal.ofReal 32 *
                ∫⁻ θ₀ : ℝ, ‖gTilde θ₀‖ₑ ^ (2 : ℝ))) := by gcongr
        _ = ENNReal.ofReal (18 * π * 400 ^ 2 * 32 * (6 * π) * f.bmoaSeminorm ^ 2 *
              Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) := by
            rw [hgTilde_L2]; repeat rw [← mul_assoc]
            repeat rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hint_A_wt : IntegrableOn (fun w ↦ ‖deriv fρ w‖ ^ 2 * (1 - ‖w‖ ^ 2) * ‖q w‖) A_out :=
      (((hprod_cl.mul
        ((continuousOn_const (c := (1 : ℝ))).sub (continuous_norm.continuousOn.pow 2))).congr
        fun w _ ↦ by
          change _ = (‖deriv fρ w‖ ^ 2 * ‖q w‖) * (1 - ‖w‖ ^ 2); ring).integrableOn_compact
        (isCompact_closedBall (0 : ℂ) 1)).mono_set
        (inter_subset_left.trans ball_subset_closedBall)
    have hA_wt_le : (∫ w in A_out, ‖deriv fρ w‖ ^ 2 * (1 - ‖w‖ ^ 2) * ‖q w‖) ≤
        18 * π * 400 ^ 2 * 32 * (6 * π) * f.bmoaSeminorm ^ 2 *
          Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
      have hq_meas : AEMeasurable (fun w : ℂ ↦ ENNReal.ofReal ‖q w‖) (volume.restrict A_out) :=
        (((hq.continuousOn.mono
          (inter_subset_left.trans (ball_subset_ball hR.le))).norm).aemeasurable
          hA_meas).ennreal_ofReal
      have hμ_eq : (∫⁻ w, ENNReal.ofReal ‖q w‖ ∂μ_ann) =
          ∫⁻ w in A_out, ENNReal.ofReal (‖deriv fρ w‖ ^ 2 * (1 - ‖w‖ ^ 2) * ‖q w‖) := by
        rw [hμ_ann_eq, lintegral_withDensity_eq_lintegral_mul₀ hwt_meas.aemeasurable hq_meas]
        refine setLIntegral_congr_fun hA_meas fun w hw ↦ ?_
        simp only [wt, Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _)
          (by nlinarith [mem_ball_zero_iff.mp hw.1, norm_nonneg w]))]
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
      rw [ofReal_integral_eq_lintegral_ofReal hint_A_wt
        (ae_restrict_of_forall_mem hA_meas fun w hw ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
          (by nlinarith [mem_ball_zero_iff.mp hw.1, norm_nonneg w])) (norm_nonneg _)), ← hμ_eq]
      exact hμ_lint
    calc (∫ z in A_out, ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖))
        ≤ 2 * ∫ z in A_out, ‖deriv fρ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * ‖q z‖ := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on (hint_all.mono_set inter_subset_left) (hint_A_wt.const_mul 2)
            hA_meas fun z hz ↦ ?_
          have hz_half : (1 / 2 : ℝ) ≤ ‖z‖ := hz.2
          have hz_pos : 0 < ‖z‖ := by linarith
          have hlog : Real.log (1 / ‖z‖) ≤ 2 * (1 - ‖z‖ ^ 2) :=
            (Real.log_le_sub_one_of_pos (div_pos one_pos hz_pos)).trans (by
              rw [div_sub_one hz_pos.ne', div_le_iff₀ hz_pos]
              nlinarith [mem_ball_zero_iff.mp hz.1, hz_half])
          have hm := mul_le_mul_of_nonneg_left hlog
            (mul_nonneg (sq_nonneg ‖deriv fρ z‖) (norm_nonneg (q z)))
          linarith
      _ ≤ 2 * (18 * π * 400 ^ 2 * 32 * (6 * π)) * f.bmoaSeminorm ^ 2 *
            Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by linarith
  rw [hsplit, bmoaCarlesonConst]; linarith

end CarlesonEmbedding

/-! ### 2. Universal Fefferman Pairing Inequality -/

section FeffermanPairing

/-- Universal constant in Fefferman's `BMOA`–`H¹` pairing bound. -/
def feffermanBMOAConst : ℝ := 1 + 4 / π * Real.sqrt (4 * π * bmoaCarlesonConst)

/-- Definitional unfolding lemma for `feffermanBMOAConst`. -/
theorem feffermanBMOAConst_def :
    feffermanBMOAConst = 1 + 4 / π * Real.sqrt (4 * π * bmoaCarlesonConst) := by rfl

/-- Positivity of the universal Fefferman pairing constant `feffermanBMOAConst`. -/
theorem feffermanBMOAConst_pos : 0 < feffermanBMOAConst := by
  unfold feffermanBMOAConst; positivity

private lemma integral_star_dilate_mul_eq_tsum (f : DiskBMOASpace) {ρ R : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hR : 1 < R) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) :
    (∫ θ : AddCircle (1 : ℝ),
        star (f ((ρ : ℂ) * AddCircle.fourier (1 : ℤ) θ)) * g (AddCircle.fourier
            (1 : ℤ) θ) ∂AddCircle.haarAddCircle) =
      ∑' n : ℕ, star (DiskBMOASpace.taylorCoeffCLM n f) *
        (iteratedDeriv n g 0 / (n.factorial : ℂ)) * (ρ : ℂ) ^ n := by
  let a : ℕ → ℂ := fun n ↦ DiskBMOASpace.taylorCoeffCLM n f
  let b : ℕ → ℂ := fun n ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)
  have hsum_f : ∀ θ : AddCircle (1 : ℝ), HasSum
      (fun n : ℕ ↦ star (a n) * (ρ : ℂ) ^ n * star (AddCircle.fourier (1 : ℤ) θ) ^ n)
      (star (f ((ρ : ℂ) * AddCircle.fourier (1 : ℤ) θ))) := fun θ ↦ by
    have h0 := (f.hasSum_taylorCoeffCLM_mul_pow (mul_fourier_mem_ball ⟨hρ0.le, hρ1⟩ θ)).map
      Complex.conjCLE Complex.conjCLE.continuous
    refine h0.congr_fun fun n ↦ ?_
    change star (a n) * (ρ : ℂ) ^ n * star (AddCircle.fourier (1 : ℤ) θ) ^ n =
      conj (a n * ((ρ : ℂ) * AddCircle.fourier (1 : ℤ) θ) ^ n)
    rw [mul_pow, map_mul, map_mul, map_pow, map_pow, Complex.conj_ofReal]
    simp only [Complex.star_def, mul_assoc]
  have hg_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ g (AddCircle.fourier (1 : ℤ) θ)) :=
    hg.continuousOn.comp_continuous (AddCircle.fourier (1 : ℤ)).continuous fun θ ↦ by
      rw [mem_ball_zero_iff, AddCircle.fourier_apply, one_zsmul, Circle.norm_coe]; exact hR
  obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  have hterm_int : ∀ n : ℕ, Integrable (fun θ : AddCircle (1 : ℝ) ↦
      star (a n) * (ρ : ℂ) ^ n * star (AddCircle.fourier (1 : ℤ) θ) ^ n * g (AddCircle.fourier
          (1 : ℤ) θ))
      AddCircle.haarAddCircle := fun n ↦
    (((continuous_const.mul ((continuous_star.comp (AddCircle.fourier
        (1 : ℤ)).continuous).pow n)).mul
      hg_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hterm_sum : Summable (fun n : ℕ ↦ ∫ θ : AddCircle (1 : ℝ),
      ‖star (a n) * (ρ : ℂ) ^ n * star (AddCircle.fourier (1 : ℤ) θ) ^ n * g (AddCircle.fourier
          (1 : ℤ) θ)‖
        ∂AddCircle.haarAddCircle) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left (‖f‖ * max Mg 0))
    have hle : ∀ θ : AddCircle (1 : ℝ),
        ‖star (a n) * (ρ : ℂ) ^ n * star (AddCircle.fourier (1 : ℤ) θ) ^ n * g (AddCircle.fourier
            (1 : ℤ) θ)‖ ≤
          ‖f‖ * max Mg 0 * ρ ^ n := fun θ ↦ by
      have hg_le : ‖g (AddCircle.fourier (1 : ℤ) θ)‖ ≤ max Mg 0 :=
        (hMg θ (mem_univ _)).trans (le_max_left _ _)
      rw [norm_mul, norm_mul, norm_mul, norm_star, norm_pow, norm_pow, norm_star, Complex.norm_real,
        Real.norm_of_nonneg hρ0.le]
      have hfour : ‖AddCircle.fourier (1 : ℤ) θ‖ = 1 := by
          rw [AddCircle.fourier_apply, one_zsmul, Circle.norm_coe]
      rw [hfour, one_pow, mul_one]
      exact (mul_le_mul
        (mul_le_mul_of_nonneg_right (f.norm_taylorCoeffCLM_le n) (pow_nonneg hρ0.le n))
        hg_le (norm_nonneg _) (mul_nonneg (norm_nonneg f) (pow_nonneg hρ0.le n))).trans_eq (by ring)
    exact (integral_mono (hterm_int n).norm (integrable_const _) hle).trans_eq (by simp)
  have hbn : ∀ n : ℕ, ∫ θ : AddCircle (1 : ℝ),
      star (AddCircle.fourier (1 : ℤ) θ) ^ n * g (AddCircle.fourier
          (1 : ℤ) θ) ∂AddCircle.haarAddCircle = b n := by
    intro n
    have hR0 : 1 < (1 + R) / 2 := by linarith
    have hR0_lt : (1 + R) / 2 < R := by linarith
    obtain ⟨M0, hM0⟩ := (isCompact_sphere (0 : ℂ) ((1 + R) / 2)).exists_bound_of_continuousOn
      (hg.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hR0_lt)))
    have hb_bd : ∀ k : ℕ, ‖b k‖ ≤ max M0 0 / ((1 + R) / 2) ^ k := fun k ↦ by
      have hcau : ‖iteratedDeriv k g 0‖ ≤ (k.factorial : ℝ) * max M0 0 / ((1 + R) / 2) ^ k :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
          (by linarith : (0 : ℝ) < (1 + R) / 2)
          (hg.diffContOnCl_ball (closedBall_subset_ball hR0_lt))
          fun z hz ↦ (hM0 z hz).trans (le_max_left M0 0)
      dsimp only [b]
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
      exact hcau.trans_eq (by rw [div_mul_eq_mul_div, mul_comm])
    have hsum_g : ∀ θ : AddCircle (1 : ℝ),
        HasSum (fun k : ℕ ↦ b k * AddCircle.fourier (1 : ℤ) θ ^ k) (g (AddCircle.fourier
            (1 : ℤ) θ)) := fun θ ↦
      (Complex.hasSum_taylorSeries_on_ball hg
        (by rw [mem_ball_zero_iff, AddCircle.fourier_apply, one_zsmul, Circle.norm_coe]; exact hR :
          AddCircle.fourier (1 : ℤ) θ ∈ ball (0 : ℂ) R)).congr_fun
        fun k ↦ by simp only [b, sub_zero, smul_eq_mul, div_eq_inv_mul]; ring
    have hg_term_int : ∀ k : ℕ, Integrable (fun θ : AddCircle (1 : ℝ) ↦
        star (AddCircle.fourier (1 : ℤ) θ) ^ n * (b k * AddCircle.fourier
            (1 : ℤ) θ ^ k)) AddCircle.haarAddCircle :=
      fun k ↦ (((continuous_star.comp (AddCircle.fourier (1 : ℤ)).continuous).pow n).mul
        (continuous_const.mul ((AddCircle.fourier
            (1 : ℤ)).continuous.pow k))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hg_term_sum : Summable (fun k : ℕ ↦ ∫ θ : AddCircle (1 : ℝ),
        ‖star (AddCircle.fourier (1 : ℤ) θ) ^ n * (b k * AddCircle.fourier (1 : ℤ) θ ^ k)‖
          ∂AddCircle.haarAddCircle) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity)
          ((inv_lt_one₀ (by linarith)).mpr hR0)).mul_left (max M0 0))
      have hle : ∀ θ : AddCircle (1 : ℝ),
          ‖star (AddCircle.fourier (1 : ℤ) θ) ^ n * (b k * AddCircle.fourier (1 : ℤ) θ ^ k)‖ ≤
            max M0 0 * (((1 + R) / 2)⁻¹) ^ k := fun θ ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_star, AddCircle.fourier_apply, one_zsmul,
          Circle.norm_coe, one_pow, one_pow, one_mul, mul_one]
        exact (hb_bd k).trans_eq (by rw [div_eq_mul_inv, inv_pow])
      exact (integral_mono (hg_term_int k).norm (integrable_const _) hle).trans_eq (by simp)
    have horth : ∀ k : ℕ, ∫ θ : AddCircle (1 : ℝ),
        star (AddCircle.fourier (1 : ℤ) θ) ^ n * (b k * AddCircle.fourier
            (1 : ℤ) θ ^ k) ∂AddCircle.haarAddCircle =
        if k = n then b k else 0 := fun k ↦ by
      have hrew : (fun θ : AddCircle (1 : ℝ) ↦
          star (AddCircle.fourier (1 : ℤ) θ) ^ n * (b k * AddCircle.fourier (1 : ℤ) θ ^ k)) =
          fun θ ↦ b k * AddCircle.fourier ((k : ℤ) - (n : ℤ)) θ := by
        ext θ
        rw [show star (AddCircle.fourier (1 : ℤ) θ) ^ n = AddCircle.fourier (-(n : ℤ)) θ by
          rw [AddCircle.fourier_apply, AddCircle.fourier_apply, one_zsmul, neg_zsmul,
            natCast_zsmul, AddCircle.toCircle_neg, AddCircle.toCircle_nsmul,
            Circle.coe_inv_eq_conj, Circle.coe_pow, map_pow]; rfl,
          show AddCircle.fourier (1 : ℤ) θ ^ k = AddCircle.fourier (k : ℤ) θ by
            rw [AddCircle.fourier_apply, AddCircle.fourier_apply, one_zsmul, natCast_zsmul,
              AddCircle.toCircle_nsmul, Circle.coe_pow],
          mul_left_comm, ← AddCircle.fourier_add, neg_add_eq_sub]
      rw [hrew, integral_const_mul]
      by_cases hkn : k = n
      · subst hkn; simp [AddCircle.fourier_apply]
      · have hne : (k : ℤ) - (n : ℤ) ≠ 0 := by omega
        have h0 : AddCircle.fourierCoeff (fun θ : AddCircle (1 : ℝ) ↦ AddCircle.fourier
            ((k : ℤ) - (n : ℤ)) θ) 0 =
            ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier ((k : ℤ) -
                (n : ℤ)) θ ∂AddCircle.haarAddCircle := by
          simp [AddCircle.fourierCoeff, AddCircle.fourier_apply]
        rw [← h0, AddCircle.fourierCoeff_fourier]; simp [hkn, Ne.symm hne]
    calc ∫ θ : AddCircle (1 : ℝ),
            star (AddCircle.fourier (1 : ℤ) θ) ^ n * g (AddCircle.fourier
                (1 : ℤ) θ) ∂AddCircle.haarAddCircle
        = ∫ θ : AddCircle (1 : ℝ),
            ∑' k : ℕ, star (AddCircle.fourier (1 : ℤ) θ) ^ n * (b k * AddCircle.fourier
                (1 : ℤ) θ ^ k)
            ∂AddCircle.haarAddCircle :=
          integral_congr_ae (Eventually.of_forall fun θ ↦ by
            dsimp only; rw [← ((hsum_g θ).mul_left _).tsum_eq])
      _ = ∑' k : ℕ, if k = n then b k else 0 :=
          (hasSum_integral_of_summable_integral_norm hg_term_int hg_term_sum).tsum_eq.symm.trans
            (tsum_congr horth)
      _ = b n := tsum_ite_eq n b
  calc ∫ θ : AddCircle (1 : ℝ),
          star (f ((ρ : ℂ) * AddCircle.fourier (1 : ℤ) θ)) * g (AddCircle.fourier
              (1 : ℤ) θ) ∂AddCircle.haarAddCircle
      = ∫ θ : AddCircle (1 : ℝ),
          ∑' n : ℕ, star (a n) * (ρ : ℂ) ^ n * star (AddCircle.fourier (1 : ℤ) θ) ^ n * g
              (AddCircle.fourier (1 : ℤ) θ)
          ∂AddCircle.haarAddCircle :=
        integral_congr_ae (Eventually.of_forall fun θ ↦ by
          dsimp only; rw [← ((hsum_f θ).mul_right _).tsum_eq])
    _ = ∑' n : ℕ, star (a n) * b n * (ρ : ℂ) ^ n := by
        rw [← (hasSum_integral_of_summable_integral_norm hterm_int hterm_sum).tsum_eq]
        refine tsum_congr fun n ↦ ?_
        rw [show (fun θ : AddCircle (1 : ℝ) ↦
            star (a n) * (ρ : ℂ) ^ n * star (AddCircle.fourier (1 : ℤ) θ) ^ n * g
                (AddCircle.fourier (1 : ℤ) θ)) =
            fun θ ↦ (star (a n) * (ρ : ℂ) ^ n) *
              (star (AddCircle.fourier (1 : ℤ) θ) ^ n * g (AddCircle.fourier
                  (1 : ℤ) θ)) by ext θ; ring,
          integral_const_mul, hbn n]; ring

/-- **Universal Fefferman pairing inequality** on functions holomorphic across `closedBall 0 1`:
for every `f : DiskBMOASpace` and `g` holomorphic on `ball 0 R` (`1 < R`), the Taylor pairing sum
is bounded by `feffermanBMOAConst * ‖f‖ * ∫ θ, ‖g (fourier 1 θ)‖ dθ`. -/
theorem norm_tsum_star_taylorCoeff_mul_le (f : DiskBMOASpace) {R : ℝ} (hR : 1 < R) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) :
    ‖∑' n : ℕ, star (DiskBMOASpace.taylorCoeffCLM n f) *
        (iteratedDeriv n g 0 / (n.factorial : ℂ))‖ ≤
      feffermanBMOAConst * ‖f‖ *
        ∫ θ : AddCircle (1 : ℝ), ‖g (AddCircle.fourier (1 : ℤ) θ)‖ ∂AddCircle.haarAddCircle := by
  have havg_eq : Real.circleAverage (fun ζ ↦ ‖g ζ‖) 0 1 =
      ∫ θ : AddCircle (1 : ℝ), ‖g (AddCircle.fourier (1 : ℤ) θ)‖ ∂AddCircle.haarAddCircle := by
    rw [← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by simp [AddCircle.fourier_apply])
  have hstep : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ‖∑' n : ℕ, star (DiskBMOASpace.taylorCoeffCLM n f) *
          (iteratedDeriv n g 0 / (n.factorial : ℂ)) * (ρ : ℂ) ^ n‖ ≤
        feffermanBMOAConst * ‖f‖ * Real.circleAverage (fun ζ ↦ ‖g ζ‖) 0 1 := fun ρ hρ0 hρ1 ↦ by
    rw [← integral_star_dilate_mul_eq_tsum f hρ0 hρ1 hR hg]
    let fρ : ℂ → ℂ := fun z ↦ f ((ρ : ℂ) * z)
    let R₀ : ℝ := min R ρ⁻¹
    have hR₀ : 1 < R₀ := lt_min hR ((one_lt_inv₀ hρ0).mpr hρ1)
    have hfρ_diff : DifferentiableOn ℂ fρ (ball (0 : ℂ) R₀) :=
      (differentiableOn_dilate_inv f.differentiableOn hρ0).mono
        (ball_subset_ball (min_le_right _ _))
    have hg0_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R₀) :=
      hg.mono (ball_subset_ball (min_le_left _ _))
    rw [littlewood_paley_pairing_eq hR₀ hfρ_diff hg0_diff]
    have hsph : sphere (0 : ℂ) |(1 : ℝ)| ⊆ ball (0 : ℂ) R := by
      rw [abs_one]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hR)
    have havg_nn : 0 ≤ Real.circleAverage (fun ζ ↦ ‖g ζ‖) 0 1 := by
      rw [havg_eq]; exact integral_nonneg fun _ ↦ norm_nonneg _
    have hg0_le : ‖g 0‖ ≤ Real.circleAverage (fun ζ ↦ ‖g ζ‖) 0 1 := by
      have hP := holomorphic_eq_circleAverage_poissonKernel_smul hR hg (mem_ball_self zero_lt_one)
      have heq : Real.circleAverage (fun ζ ↦ poissonKernel 0 0 ζ • g ζ) 0 1 =
          Real.circleAverage g 0 1 := Real.circleAverage_congr_sphere fun ζ hζ ↦ by
        rw [abs_one, mem_sphere_zero_iff_norm] at hζ; simp [poissonKernel_def, hζ]
      rw [hP, heq, Real.circleAverage_def, Real.circleAverage_def, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le) (by positivity)
    have hterm0 : ‖star (fρ 0) * g 0‖ ≤ ‖f 0‖ * Real.circleAverage (fun ζ ↦ ‖g ζ‖) 0 1 := by
      simp only [fρ, mul_zero, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left hg0_le (norm_nonneg _)
    let q : ℂ → ℂ := fun z ↦ g z - g 0
    have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) R) := hg.sub (differentiableOn_const _)
    have hq0 : q 0 = 0 := sub_self _
    have hderiv_q : ∀ z, deriv g z = deriv q z := fun _ ↦ by simp [q]
    have hterm1 : ‖((2 / π : ℝ) : ℂ) *
        ∫ z in ball (0 : ℂ) 1, star (deriv fρ z) * deriv g z * (Real.log (1 / ‖z‖) : ℂ)‖ ≤
        4 / π * Real.sqrt (4 * π * bmoaCarlesonConst) * f.bmoaSeminorm *
          Real.circleAverage (fun ζ ↦ ‖g ζ‖) 0 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hcl₀ : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R₀ := closedBall_subset_ball hR₀
      have hq_avg_nn : 0 ≤ Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
        have h0 := Real.circleAverage_mono continuousOn_const.circleIntegrable'
          ((hq_diff.continuousOn.mono hsph).norm).circleIntegrable' fun _ _ ↦ norm_nonneg _
        rwa [Real.circleAverage_const] at h0
      have hq_avg_le : Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 ≤
          2 * Real.circleAverage (fun ζ ↦ ‖g ζ‖) 0 1 := by
        have h1 : Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 ≤
            Real.circleAverage ((fun ζ ↦ ‖g ζ‖) + fun _ ↦ ‖g 0‖) 0 1 :=
          Real.circleAverage_mono ((hq_diff.continuousOn.mono hsph).norm).circleIntegrable'
            (((hg.continuousOn.mono hsph).norm).add continuousOn_const).circleIntegrable'
            fun ζ _ ↦ norm_sub_le (g ζ) (g 0)
        rw [Real.circleAverage_add ((hg.continuousOn.mono hsph).norm).circleIntegrable'
          continuousOn_const.circleIntegrable', Real.circleAverage_const] at h1
        linarith
      have hreg : ∀ m : ℕ, (2 / π) * ‖∫ z in ball (0 : ℂ) 1,
            star (deriv fρ z) * deriv g z * (Real.log (1 / ‖z‖) : ℂ)‖ ≤
          (2 / π) * Real.sqrt (4 * π * bmoaCarlesonConst) *
            (f.bmoaSeminorm + 1 / ((m : ℝ) + 1)) *
            (Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 + 1 / ((m : ℝ) + 1)) := fun m ↦ by
        set B := f.bmoaSeminorm + 1 / ((m : ℝ) + 1)
        set ε := Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 + 1 / ((m : ℝ) + 1)
        have hB : 0 < B := add_pos_of_nonneg_of_pos f.bmoaSeminorm_nonneg (by positivity)
        have hε : 0 < ε := add_pos_of_nonneg_of_pos hq_avg_nn (by positivity)
        have hbf_le : f.bmoaSeminorm ≤ B := le_add_of_nonneg_right (by positivity)
        have hq_le_ε : Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 ≤ ε :=
          le_add_of_nonneg_right (by positivity)
        let s : ℂ → ℝ := fun z ↦ Real.sqrt (‖q z‖ ^ 2 + ε ^ 2)
        have hs_pos : ∀ z, 0 < s z := fun z ↦ Real.sqrt_pos.mpr (by positivity)
        have hs_le : ∀ z, s z ≤ ‖q z‖ + ε := fun z ↦ by
          rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith [norm_nonneg (q z)]⟩
        let t : ℝ := Real.sqrt (2 * π) / (Real.sqrt (2 * bmoaCarlesonConst) * B)
        have ht : 0 < t := by have := bmoaCarlesonConst_pos; positivity
        have hpt_amgm : ∀ z ∈ ball (0 : ℂ) 1,
            ‖star (deriv fρ z) * deriv g z * (Real.log (1 / ‖z‖) : ℂ)‖ ≤
              (t / 2) * (‖deriv fρ z‖ ^ 2 * (‖q z‖ + ε) * Real.log (1 / ‖z‖)) +
              (1 / (2 * t)) * (‖deriv q z‖ ^ 2 / s z * Real.log (1 / ‖z‖)) := fun z hz ↦ by
          have hlog_nn : 0 ≤ Real.log (1 / ‖z‖) := by
            rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
            · simp [← h0]
            · exact Real.log_nonneg ((one_le_div hpos).mpr (mem_ball_zero_iff.mp hz).le)
          rw [hderiv_q z, norm_mul, norm_mul, norm_star, Complex.norm_real,
            Real.norm_of_nonneg hlog_nn]
          set A₁ := ‖deriv fρ z‖ * Real.sqrt (s z)
          set A₂ := ‖deriv q z‖ / Real.sqrt (s z)
          have hsr : 0 < Real.sqrt (s z) := Real.sqrt_pos.mpr (hs_pos z)
          have hAB : ‖deriv fρ z‖ * ‖deriv q z‖ = A₁ * A₂ := by
            dsimp only [A₁, A₂]; field_simp [hsr.ne']
          have hamgm : A₁ * A₂ ≤ (t / 2) * A₁ ^ 2 + (1 / (2 * t)) * A₂ ^ 2 := by
            have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
            have hsq : 0 ≤ (Real.sqrt t * A₁ - A₂ / Real.sqrt t) ^ 2 := sq_nonneg _
            have hsq_exp : (Real.sqrt t * A₁ - A₂ / Real.sqrt t) ^ 2 =
                t * A₁ ^ 2 - 2 * (A₁ * A₂) + A₂ ^ 2 / t := by
              calc (Real.sqrt t * A₁ - A₂ / Real.sqrt t) ^ 2
                  = Real.sqrt t ^ 2 * A₁ ^ 2 - 2 * ((Real.sqrt t * (Real.sqrt t)⁻¹) * (A₁ * A₂)) +
                      A₂ ^ 2 / Real.sqrt t ^ 2 := by ring
                _ = t * A₁ ^ 2 - 2 * (A₁ * A₂) + A₂ ^ 2 / t := by
                    rw [Real.sq_sqrt ht.le, mul_inv_cancel₀ hrt.ne', one_mul]
            rw [hsq_exp] at hsq
            rw [show (1 / (2 * t)) * A₂ ^ 2 = (A₂ ^ 2 / t) / 2 by field_simp [ht.ne']]; linarith
          have hA1 : A₁ ^ 2 ≤ ‖deriv fρ z‖ ^ 2 * (‖q z‖ + ε) := by
            dsimp only [A₁]; rw [mul_pow, Real.sq_sqrt (hs_pos z).le]
            exact mul_le_mul_of_nonneg_left (hs_le z) (sq_nonneg _)
          have hA2 : A₂ ^ 2 = ‖deriv q z‖ ^ 2 / s z := by
            dsimp only [A₂]; rw [div_pow, Real.sq_sqrt (hs_pos z).le]
          rw [hAB]
          calc A₁ * A₂ * Real.log (1 / ‖z‖)
              ≤ ((t / 2) * A₁ ^ 2 + (1 / (2 * t)) * A₂ ^ 2) * Real.log (1 / ‖z‖) :=
                mul_le_mul_of_nonneg_right hamgm hlog_nn
            _ ≤ ((t / 2) * (‖deriv fρ z‖ ^ 2 * (‖q z‖ + ε)) +
                  (1 / (2 * t)) * (‖deriv q z‖ ^ 2 / s z)) * Real.log (1 / ‖z‖) := by
                rw [hA2]; gcongr
            _ = (t / 2) * (‖deriv fρ z‖ ^ 2 * (‖q z‖ + ε) * Real.log (1 / ‖z‖)) +
                  (1 / (2 * t)) * (‖deriv q z‖ ^ 2 / s z * Real.log (1 / ‖z‖)) := by ring
        have hdfρ_cl : ContinuousOn (fun z ↦ ‖deriv fρ z‖ ^ 2) (closedBall (0 : ℂ) 1) :=
          ((hfρ_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.mono hcl₀).norm.pow 2
        have hdg_cl : ContinuousOn (fun z ↦ ‖deriv g z‖) (closedBall (0 : ℂ) 1) :=
          ((hg0_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.mono hcl₀).norm
        have hq_cl : ContinuousOn (fun z ↦ ‖q z‖) (closedBall (0 : ℂ) 1) :=
          (hq_diff.continuousOn.mono (closedBall_subset_ball hR)).norm
        have hint_n : IntegrableOn (fun z ↦ ‖star (deriv fρ z) * deriv g z *
            (Real.log (1 / ‖z‖) : ℂ)‖) (ball (0 : ℂ) 1) := by
          refine (integrableOn_log_inv_norm_smul_of_continuousOn
            (g := fun z ↦ ‖deriv fρ z‖ * ‖deriv g z‖)
            (((hfρ_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.mono hcl₀).norm.mul
              hdg_cl)).congr_fun (fun z hz ↦ ?_) measurableSet_ball
          have hlog_nn : 0 ≤ Real.log (1 / ‖z‖) := by
            rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
            · simp [← h0]
            · exact Real.log_nonneg ((one_le_div hpos).mpr (mem_ball_zero_iff.mp hz).le)
          dsimp only
          rw [smul_eq_mul, norm_mul, norm_mul, norm_star, Complex.norm_real,
            Real.norm_of_nonneg hlog_nn]; ring
        have hint_q : IntegrableOn (fun z ↦ ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖))
            (ball (0 : ℂ) 1) := by
          simpa [smul_eq_mul, mul_comm] using
            integrableOn_log_inv_norm_smul_of_continuousOn (hdfρ_cl.mul hq_cl)
        have hint_ε : IntegrableOn (fun z ↦ ‖deriv fρ z‖ ^ 2 * ε * Real.log (1 / ‖z‖))
            (ball (0 : ℂ) 1) := by
          simpa [smul_eq_mul, mul_comm] using
            integrableOn_log_inv_norm_smul_of_continuousOn (hdfρ_cl.mul continuousOn_const)
        have hint_lp : IntegrableOn (fun z ↦ ‖deriv q z‖ ^ 2 / s z * Real.log (1 / ‖z‖))
            (ball (0 : ℂ) 1) := by
          have hc : ContinuousOn (fun z ↦ ‖deriv q z‖ ^ 2 / s z) (closedBall (0 : ℂ) 1) :=
            (((hq_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
              (closedBall_subset_ball hR)).norm.pow 2).div
              ((hq_cl.pow 2).add continuousOn_const).sqrt fun z _ ↦ (hs_pos z).ne'
          simpa [smul_eq_mul, mul_comm] using integrableOn_log_inv_norm_smul_of_continuousOn hc
        have hC_pos := bmoaCarlesonConst_pos
        have hcar_q : (∫ z in ball (0 : ℂ) 1, ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) ≤
            bmoaCarlesonConst * B ^ 2 * ε :=
          (bmoa_carleson_embedding f hρ0 hρ1 hR hq_diff).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ f.bmoaSeminorm_nonneg hbf_le 2) hC_pos.le)
              hq_le_ε hq_avg_nn (by positivity))
        have hcar_ε : (∫ z in ball (0 : ℂ) 1, ‖deriv fρ z‖ ^ 2 * ε * Real.log (1 / ‖z‖)) ≤
            bmoaCarlesonConst * B ^ 2 * ε := by
          have h1 := bmoa_carleson_embedding f hρ0 hρ1 hR (q := fun _ ↦ (ε : ℂ))
            (differentiableOn_const _)
          simpa [Complex.norm_real, Real.norm_of_nonneg hε.le, Real.circleAverage_const] using
            h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ f.bmoaSeminorm_nonneg hbf_le 2)
                hC_pos.le) (by simpa [Real.norm_of_nonneg hε.le,
                  Real.circleAverage_const] using hε.le))
        have hlp : (∫ z in ball (0 : ℂ) 1, ‖deriv q z‖ ^ 2 / s z * Real.log (1 / ‖z‖)) ≤
            2 * π * ε :=
          (littlewood_paley_energy_le hR hq_diff hq0 hε).trans
            (mul_le_mul_of_nonneg_left hq_le_ε (by positivity))
        have hsum_qε : IntegrableOn (fun z ↦ ‖deriv fρ z‖ ^ 2 * (‖q z‖ + ε) *
            Real.log (1 / ‖z‖)) (ball (0 : ℂ) 1) :=
          (hint_q.add hint_ε).congr_fun (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring)
            measurableSet_ball
        have hint_le : ‖∫ z in ball (0 : ℂ) 1,
            star (deriv fρ z) * deriv g z * (Real.log (1 / ‖z‖) : ℂ)‖ ≤
            (t / 2) * (2 * bmoaCarlesonConst * B ^ 2 * ε) + (1 / (2 * t)) * (2 * π * ε) := by
          have h1 : ‖∫ z in ball (0 : ℂ) 1,
              star (deriv fρ z) * deriv g z * (Real.log (1 / ‖z‖) : ℂ)‖ ≤
              ∫ z in ball (0 : ℂ) 1,
                ((t / 2) * (‖deriv fρ z‖ ^ 2 * (‖q z‖ + ε) * Real.log (1 / ‖z‖)) +
                  (1 / (2 * t)) * (‖deriv q z‖ ^ 2 / s z * Real.log (1 / ‖z‖))) :=
            (norm_integral_le_integral_norm _).trans
              (setIntegral_mono_on hint_n ((hsum_qε.const_mul (t / 2)).add
                (hint_lp.const_mul (1 / (2 * t)))) measurableSet_ball hpt_amgm)
          rw [integral_add (hsum_qε.const_mul _) (hint_lp.const_mul _),
            integral_const_mul, integral_const_mul,
            show (∫ z in ball (0 : ℂ) 1, ‖deriv fρ z‖ ^ 2 * (‖q z‖ + ε) * Real.log (1 / ‖z‖)) =
              (∫ z in ball (0 : ℂ) 1, ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) +
              (∫ z in ball (0 : ℂ) 1, ‖deriv fρ z‖ ^ 2 * ε * Real.log (1 / ‖z‖)) by
              rw [← integral_add hint_q hint_ε]
              exact setIntegral_congr_fun measurableSet_ball fun _ _ ↦ by ring] at h1
          exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (mul_le_mul_of_nonneg_left hlp (by positivity)))
        have hopt : (t / 2) * (2 * bmoaCarlesonConst * B ^ 2 * ε) + (1 / (2 * t)) * (2 * π * ε) =
            Real.sqrt (4 * π * bmoaCarlesonConst) * B * ε := by
          have hne1 : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have hne2 : Real.sqrt (2 * bmoaCarlesonConst) ≠ 0 :=
            (Real.sqrt_pos.mpr (by positivity)).ne'
          dsimp only [t]
          calc (Real.sqrt (2 * π) / (Real.sqrt (2 * bmoaCarlesonConst) * B) / 2) *
                  (2 * bmoaCarlesonConst * B ^ 2 * ε) +
                (1 / (2 * (Real.sqrt (2 * π) / (Real.sqrt (2 * bmoaCarlesonConst) * B)))) *
                  (2 * π * ε)
              = (Real.sqrt (2 * π) * (Real.sqrt (2 * bmoaCarlesonConst) ^ 2 * B ^ 2 * ε)) /
                  (2 * Real.sqrt (2 * bmoaCarlesonConst) * B) +
                (Real.sqrt (2 * bmoaCarlesonConst) * B * (Real.sqrt (2 * π) ^ 2 * ε)) /
                  (2 * Real.sqrt (2 * π)) := by
                rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * π),
                  Real.sq_sqrt (by positivity : 0 ≤ 2 * bmoaCarlesonConst)]
                field_simp [hne1, hne2, hB.ne']
            _ = Real.sqrt (2 * π) * Real.sqrt (2 * bmoaCarlesonConst) * B * ε := by
                field_simp [hne1, hne2, hB.ne']; ring
            _ = Real.sqrt (4 * π * bmoaCarlesonConst) * B * ε := by
                rw [← Real.sqrt_mul (by positivity)]; congr 3; ring
        exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by rw [hopt]; ring)
      have htend_reg : Tendsto (fun m : ℕ ↦ (2 / π) * Real.sqrt (4 * π * bmoaCarlesonConst) *
            (f.bmoaSeminorm + 1 / ((m : ℝ) + 1)) *
            (Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 + 1 / ((m : ℝ) + 1))) atTop
          (𝓝 ((2 / π) * Real.sqrt (4 * π * bmoaCarlesonConst) * f.bmoaSeminorm *
            Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1)) := by
        have ht1 := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          (a := f.bmoaSeminorm)
        have ht2 := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          (a := Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1)
        rw [add_zero] at ht1 ht2
        exact (tendsto_const_nhds.mul ht1).mul ht2
      have hconst_nn : 0 ≤ (2 / π) * Real.sqrt (4 * π * bmoaCarlesonConst) * f.bmoaSeminorm :=
        mul_nonneg (by positivity) f.bmoaSeminorm_nonneg
      calc (2 / π) * ‖∫ z in ball (0 : ℂ) 1,
              star (deriv fρ z) * deriv g z * (Real.log (1 / ‖z‖) : ℂ)‖
          ≤ (2 / π) * Real.sqrt (4 * π * bmoaCarlesonConst) * f.bmoaSeminorm *
              Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 :=
            ge_of_tendsto htend_reg (Eventually.of_forall hreg)
        _ ≤ (2 / π) * Real.sqrt (4 * π * bmoaCarlesonConst) * f.bmoaSeminorm *
              (2 * Real.circleAverage (fun ζ ↦ ‖g ζ‖) 0 1) :=
            mul_le_mul_of_nonneg_left hq_avg_le hconst_nn
        _ = 4 / π * Real.sqrt (4 * π * bmoaCarlesonConst) * f.bmoaSeminorm *
              Real.circleAverage (fun ζ ↦ ‖g ζ‖) 0 1 := by ring
    have hnorm_sum := (norm_add_le _ _).trans (add_le_add hterm0 hterm1)
    have h1 : ‖f 0‖ * Real.circleAverage (fun ζ ↦ ‖g ζ‖) 0 1 ≤
        ‖f‖ * Real.circleAverage (fun ζ ↦ ‖g ζ‖) 0 1 :=
      mul_le_mul_of_nonneg_right f.norm_zero_apply_le havg_nn
    have h2 : 4 / π * Real.sqrt (4 * π * bmoaCarlesonConst) * f.bmoaSeminorm *
        Real.circleAverage (fun ζ ↦ ‖g ζ‖) 0 1 ≤
        4 / π * Real.sqrt (4 * π * bmoaCarlesonConst) * ‖f‖ *
        Real.circleAverage (fun ζ ↦ ‖g ζ‖) 0 1 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left f.bmoaSeminorm_le_norm (by positivity)) havg_nn
    rw [feffermanBMOAConst]; linarith
  rw [← havg_eq]
  have hR0 : 1 < (1 + R) / 2 := by linarith
  have hR0_lt : (1 + R) / 2 < R := by linarith
  obtain ⟨M0, hM0⟩ := (isCompact_sphere (0 : ℂ) ((1 + R) / 2)).exists_bound_of_continuousOn
    (hg.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hR0_lt)))
  let bound : ℕ → ℝ := fun n ↦ ‖f‖ * max M0 0 * (((1 + R) / 2)⁻¹) ^ n
  have hbound_sum : Summable bound :=
    (summable_geometric_of_lt_one (by positivity) ((inv_lt_one₀ (by linarith)).mpr hR0)).mul_left _
  have htend : Tendsto (fun k : ℕ ↦ ∑' n : ℕ, star (DiskBMOASpace.taylorCoeffCLM n f) *
      (iteratedDeriv n g 0 / (n.factorial : ℂ)) * (radSeq k : ℂ) ^ n) atTop
      (𝓝 (∑' n : ℕ, star (DiskBMOASpace.taylorCoeffCLM n f) *
        (iteratedDeriv n g 0 / (n.factorial : ℂ)))) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_)
      (Eventually.of_forall fun k n ↦ ?_)
    · simpa using
        tendsto_const_nhds.mul (((Complex.continuous_ofReal.tendsto 1).comp tendsto_radSeq).pow n)
    · rw [norm_mul, norm_mul, norm_star, norm_div, Complex.norm_natCast, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (radSeq_pos k).le]
      have ha_le : ‖DiskBMOASpace.taylorCoeffCLM n f‖ ≤ ‖f‖ := f.norm_taylorCoeffCLM_le n
      have hcau : ‖iteratedDeriv n g 0‖ ≤ (n.factorial : ℝ) * max M0 0 / ((1 + R) / 2) ^ n :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
          (by linarith : (0 : ℝ) < (1 + R) / 2)
          (hg.diffContOnCl_ball (closedBall_subset_ball hR0_lt))
          fun z hz ↦ (hM0 z hz).trans (le_max_left M0 0)
      have hb_le : ‖iteratedDeriv n g 0‖ / (n.factorial : ℝ) ≤
          max M0 0 * (((1 + R) / 2)⁻¹) ^ n := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
        exact hcau.trans_eq (by rw [div_eq_mul_inv, inv_pow]; ring)
      calc ‖DiskBMOASpace.taylorCoeffCLM n f‖ *
              (‖iteratedDeriv n g 0‖ / (n.factorial : ℝ)) * radSeq k ^ n
          ≤ ‖f‖ * (max M0 0 * (((1 + R) / 2)⁻¹) ^ n) * 1 :=
            mul_le_mul (mul_le_mul ha_le hb_le (by positivity) (norm_nonneg f))
              (pow_le_one₀ (radSeq_pos k).le (radSeq_lt_one k).le)
              (pow_nonneg (radSeq_pos k).le n) (by positivity)
        _ = bound n := by simp [bound, mul_assoc]
  exact le_of_tendsto htend.norm
    (Eventually.of_forall fun k ↦ hstep (radSeq k) (radSeq_pos k) (radSeq_lt_one k))

/-- **Universal Fefferman pairing inequality on radial dilations**: for every `f : DiskBMOASpace`,
`g` holomorphic on `ball (0 : ℂ) 1`, and `0 < r < 1`, the radially damped Taylor pairing is bounded
by `feffermanBMOAConst * ‖f‖ * ∫ θ, ‖g (r * fourier 1 θ)‖ dθ`. -/
theorem norm_tsum_star_taylorCoeff_mul_pow_le (f : DiskBMOASpace) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ‖∑' n : ℕ, star (DiskBMOASpace.taylorCoeffCLM n f) *
        (iteratedDeriv n g 0 / (n.factorial : ℂ)) * (r : ℂ) ^ n‖ ≤
      feffermanBMOAConst * ‖f‖ *
        ∫ θ : AddCircle (1 : ℝ), ‖g ((r : ℂ) * AddCircle.fourier
            (1 : ℤ) θ)‖ ∂AddCircle.haarAddCircle := by
  let gr : ℂ → ℂ := fun z ↦ g ((r : ℂ) * z)
  have hR : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hgr_diff : DifferentiableOn ℂ gr (ball (0 : ℂ) r⁻¹) := differentiableOn_dilate_inv hg hr0
  have hcoeff : ∀ n : ℕ, iteratedDeriv n gr 0 = (r : ℂ) ^ n * iteratedDeriv n g 0 := fun n ↦ by
    have hcd : ContDiffOn ℂ n g (ball (0 : ℂ) 1) := (hg.contDiffOn isOpen_ball).of_le le_top
    have hmaps : MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have h1 := iteratedDerivWithin_comp_const_smul (𝕜 := ℂ) (x := (0 : ℂ))
      (mem_ball_self zero_lt_one) isOpen_ball.uniqueDiffOn hcd (r : ℂ) hmaps
    simp only [smul_eq_mul, mul_zero] at h1
    rw [← iteratedDerivWithin_of_isOpen isOpen_ball (mem_ball_self zero_lt_one),
      ← iteratedDerivWithin_of_isOpen isOpen_ball (mem_ball_self zero_lt_one)]
    exact h1
  refine (le_of_eq ?_).trans (norm_tsum_star_taylorCoeff_mul_le f hR hgr_diff)
  congr 1; exact tsum_congr fun n ↦ by rw [hcoeff n]; ring

end FeffermanPairing

end Complex
