/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.Nevanlinna.PoissonJensen
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Levin's Minimum Modulus Theorem on Annuli

This module proves Levin's minimum modulus theorem in annulus form for holomorphic functions on a
closed disk (and in particular for entire functions), together with the elementary radial
polynomial product lower bound from which the avoiding circle is extracted.

## Main declarations

* `Complex.exists_radius_prod_norm_sub_ge`: for any finite tuple `a : Fin d → ℂ` and any open
  radial interval `(R₁, R₂)`, there exists a radius `r ∈ (R₁, R₂)` avoiding all moduli `‖a i‖`
  such that `∏ i, ‖w - a i‖ ≥ ((R₂ - R₁) / (2 e)) ^ d` on the circle `‖w‖ = r`.
* `Complex.exists_radius_norm_ge_exp_neg_of_holomorphic`: Levin's minimum modulus theorem on an
  annulus `((1 - δ) R, R)` for a holomorphic function `f` on `closedBall 0 (2 e R)` normalized by
  `f 0 = 1` and bounded by `M ≥ 1`: there exists `r ∈ ((1 - δ) R, R)` such that
  `‖f z‖ ≥ exp (-(2 + 2 log (8 e / δ)) log M)` for all `‖z‖ = r`.
* `Complex.exists_radius_norm_ge_exp_neg_of_entire`: specialization to entire functions.

## References

* Maksim V. Kukushkin, *Schatten-von Neumann classes with more subtle asymptotics than one of
  the power type*, arXiv:2303.11627 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open MeasureTheory Metric Set

private lemma intervalIntegrable_log_abs_sub (t R₁ R₂ : ℝ) :
    IntervalIntegrable (fun r ↦ Real.log |r - t|) volume R₁ R₂ := by
  have h : (fun r : ℝ ↦ Real.log |r - t|) = fun r ↦ Real.log (r - t) :=
    funext fun r ↦ Real.log_abs (r - t)
  rw [h]
  simpa only [sub_add_cancel] using
    (intervalIntegral.intervalIntegrable_log' (a := R₁ - t) (b := R₂ - t)).comp_sub_right t

private lemma mul_log_add_sub_mul_log_ge {L u : ℝ} (hL : 0 < L) (hu : 0 < u) :
    L * Real.log L ≤ (L + u) * Real.log (L + u) - u * Real.log u := by
  have h1 : Real.log L ≤ Real.log (L + u) := Real.log_le_log hL (by linarith)
  have h2 : Real.log u ≤ Real.log (L + u) := Real.log_le_log hu (by linarith)
  nlinarith

private lemma integral_log_abs_sub_ge (t : ℝ) {R₁ R₂ : ℝ} (hR : R₁ < R₂) :
    (R₂ - R₁) * Real.log ((R₂ - R₁) / (2 * Real.exp 1)) ≤
      ∫ r in R₁..R₂, Real.log |r - t| := by
  set L : ℝ := R₂ - R₁
  have hL : 0 < L := sub_pos.mpr hR
  have hint : ∫ r in R₁..R₂, Real.log |r - t| =
      (R₂ - t) * Real.log (R₂ - t) - (R₁ - t) * Real.log (R₁ - t) - L := by
    have hfun : (fun r : ℝ ↦ Real.log |r - t|) = fun r ↦ Real.log (r - t) :=
      funext fun r ↦ Real.log_abs (r - t)
    rw [hfun, intervalIntegral.integral_comp_sub_right (fun s ↦ Real.log s) t, integral_log]
    ring
  have hrhs : L * Real.log (L / (2 * Real.exp 1)) = L * Real.log (L / 2) - L := by
    rw [show L / (2 * Real.exp 1) = (L / 2) / Real.exp 1 by ring,
      Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    ring
  rw [hint, hrhs]
  suffices hcore : L * Real.log (L / 2) ≤
      (R₂ - t) * Real.log (R₂ - t) - (R₁ - t) * Real.log (R₁ - t) by linarith
  have hhalf_le : L * Real.log (L / 2) ≤ L * Real.log L := by gcongr; linarith
  rcases lt_or_ge t R₁ with hlt | hge
  · set u : ℝ := R₁ - t
    rw [show R₂ - t = L + u by simp [L, u]]
    exact hhalf_le.trans (mul_log_add_sub_mul_log_ge hL (sub_pos.mpr hlt))
  · rcases lt_or_ge R₂ t with hgt | hle
    · set v : ℝ := t - R₂
      rw [show R₂ - t = -v by simp [v], show R₁ - t = -(L + v) by simp [L, v],
        Real.log_neg_eq_log, Real.log_neg_eq_log]
      linarith [hhalf_le.trans (mul_log_add_sub_mul_log_ge hL (sub_pos.mpr hgt))]
    · set x : ℝ := R₂ - t
      set y : ℝ := t - R₁
      rw [show R₁ - t = -y by simp [y], Real.log_neg_eq_log]
      have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (sub_nonneg.mpr hle))
        (Set.mem_Ici.mpr (sub_nonneg.mpr hge))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      rw [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = L / 2 by simp [x, y, L]; ring] at hconv
      linarith

/-- For any finite family of complex points `a : Fin d → ℂ` and any open radial interval
`(R₁, R₂)`, there exists a radius `r ∈ (R₁, R₂)` distinct from every `‖a i‖` such that
`∏ i, ‖w - a i‖ ≥ ((R₂ - R₁) / (2 e)) ^ d` for every `w : ℂ` with `‖w‖ = r`.
In applications `0 ≤ R₁` so that `r > 0`; when `r < 0`, the condition `‖w‖ = r` is vacuous. -/
theorem exists_radius_prod_norm_sub_ge {d : ℕ} (a : Fin d → ℂ) {R₁ R₂ : ℝ} (hR : R₁ < R₂) :
    ∃ r ∈ Set.Ioo R₁ R₂, (∀ i, ‖a i‖ ≠ r) ∧
      ∀ w : ℂ, ‖w‖ = r → ((R₂ - R₁) / (2 * Real.exp 1)) ^ d ≤ ∏ i : Fin d, ‖w - a i‖ := by
  set L : ℝ := R₂ - R₁
  have hL : 0 < L := sub_pos.mpr hR
  set c : ℝ := (d : ℝ) * Real.log (L / (2 * Real.exp 1))
  let g : ℝ → ℝ := fun r ↦ ∑ i : Fin d, Real.log |r - ‖a i‖|
  have hg_int : IntervalIntegrable g volume R₁ R₂ := by
    have hsum_fn : g = ∑ i : Fin d, fun r : ℝ ↦ Real.log |r - ‖a i‖| := by
      ext r; simp [g]
    rw [hsum_fn]
    exact IntervalIntegrable.sum Finset.univ fun i _ ↦ intervalIntegrable_log_abs_sub ‖a i‖ R₁ R₂
  have havg : L * c ≤ ∫ r in R₁..R₂, g r := by
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ intervalIntegrable_log_abs_sub ‖a i‖ R₁ R₂]
    have hterm : ∑ _i : Fin d, L * Real.log (L / (2 * Real.exp 1)) ≤
        ∑ i : Fin d, ∫ r in R₁..R₂, Real.log |r - ‖a i‖| :=
      Finset.sum_le_sum fun i _ ↦ integral_log_abs_sub_ge ‖a i‖ hR
    simpa [c, mul_assoc, mul_left_comm] using hterm
  set S : Set ℝ := Set.range (fun i : Fin d ↦ ‖a i‖)
  have hS_null : volume S = 0 := (Set.finite_range _).measure_zero volume
  have hex : ∃ r ∈ Set.Ioo R₁ R₂, r ∉ S ∧ c ≤ g r := by
    by_contra h
    push Not at h
    let hfun : ℝ → ℝ := fun r ↦ c - g r
    have hh_int : IntegrableOn hfun (Set.Ioc R₁ R₂) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
        (intervalIntegrable_const.sub hg_int)
    have h_ae_nonneg : ∀ᵐ r ∂(volume.restrict (Set.Ioc R₁ R₂)), 0 ≤ hfun r := by
      have hbad : ∀ᵐ r ∂(volume.restrict (Set.Ioc R₁ R₂)), r ∉ S ∪ {R₂} :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_union_null hS_null (measure_singleton R₂)))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hbad] with r hr hnot
      exact (sub_pos.mpr (h r ⟨hr.1, lt_of_le_of_ne hr.2 fun e ↦ hnot (Or.inr e)⟩
        fun hs ↦ hnot (Or.inl hs))).le
    have hsupp_pos : 0 < volume (Function.support hfun ∩ Set.Ioc R₁ R₂) := by
      have hsub : Set.Ioo R₁ R₂ \ S ⊆ Function.support hfun ∩ Set.Ioc R₁ R₂ := fun r ⟨hr, hns⟩ ↦
        ⟨(sub_pos.mpr (h r hr hns)).ne', ⟨hr.1, hr.2.le⟩⟩
      have hpos : 0 < volume (Set.Ioo R₁ R₂ \ S) := by
        rw [measure_sdiff_null hS_null, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr hL
      exact lt_of_lt_of_le hpos (measure_mono hsub)
    have hint_pos : 0 < ∫ r in Set.Ioc R₁ R₂, hfun r :=
      (setIntegral_pos_iff_support_of_nonneg_ae h_ae_nonneg hh_int).mpr hsupp_pos
    have hint_eq : ∫ r in Set.Ioc R₁ R₂, hfun r = L * c - ∫ r in R₁..R₂, g r := by
      rw [← intervalIntegral.integral_of_le hR.le,
        intervalIntegral.integral_sub intervalIntegrable_const hg_int,
        intervalIntegral.integral_const, smul_eq_mul]
    linarith
  obtain ⟨r, hr_Ioo, hr_notS, hle⟩ := hex
  have hr_avoid : ∀ i : Fin d, ‖a i‖ ≠ r := fun i hi ↦ hr_notS ⟨i, hi⟩
  refine ⟨r, hr_Ioo, hr_avoid, fun w hw ↦ ?_⟩
  have hexp_lhs : Real.exp c = (L / (2 * Real.exp 1)) ^ d := by
    simp only [c]
    rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
  have hexp_rhs : Real.exp (g r) = ∏ i : Fin d, |r - ‖a i‖| := by
    simp only [g]
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦
      Real.exp_log (abs_pos.mpr (sub_ne_zero.mpr (hr_avoid i).symm))
  calc
    (L / (2 * Real.exp 1)) ^ d = Real.exp c := hexp_lhs.symm
    _ ≤ Real.exp (g r) := Real.exp_le_exp.mpr hle
    _ = ∏ i : Fin d, |r - ‖a i‖| := hexp_rhs
    _ ≤ ∏ i : Fin d, ‖w - a i‖ :=
      Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ by
        simpa [hw] using abs_norm_sub_norm_le w (a i)

private lemma neg_two_mul_log_le_planarPoissonIntegral {f : ℂ → ℂ} {R R₁ M : ℝ} {z : ℂ}
    (hR : 0 < R) (hR₁ : 2 * R < R₁) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R₁)) (hf0 : f 0 = 1)
    (hbd : ∀ ζ ∈ Metric.sphere (0 : ℂ) R₁, ‖f ζ‖ ≤ M) (hz : ‖z‖ ≤ R) :
    -2 * Real.log M ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R₁ z := by
  have hR₁_pos : 0 < R₁ := by linarith
  have hR₁_abs : |R₁| = R₁ := abs_of_pos hR₁_pos
  have hf_abs : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) |R₁|) := by rwa [hR₁_abs]
  have hf0_ne : f 0 ≠ 0 := by simp [hf0]
  have hz_ball : z ∈ Metric.ball (0 : ℂ) |R₁| := by rw [hR₁_abs, mem_ball_zero_iff]; linarith
  have hg_int : CircleIntegrable (fun ζ ↦ Real.log ‖f ζ‖) 0 R₁ :=
    (hf_abs.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have havg_nonneg : 0 ≤ Real.circleAverage (fun ζ ↦ Real.log ‖f ζ‖) 0 R₁ := by
    rw [hf_abs.circleAverage_log_norm hf0_ne]
    simp only [hf0, norm_one, Real.log_one, add_zero]
    refine finsum_nonneg fun u ↦ ?_
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |R₁|
    · by_cases hu0 : u = 0
      · subst hu0
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf_abs (by simp),
          (hf_abs 0 (by simp)).analyticOrderAt_eq_zero.mpr hf0_ne]
        simp
      · refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_abs u) ?_
        apply Real.log_nonneg
        have hu_le : ‖u‖ ≤ R₁ := by
          simpa [hR₁_abs, Metric.mem_closedBall, dist_zero_right] using hu
        rw [zero_sub, norm_neg, le_mul_inv_iff₀ (norm_pos_iff.mpr hu0), one_mul]
        exact hu_le
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hlog_le : ∀ ζ ∈ Metric.sphere (0 : ℂ) |R₁|, Real.log ‖f ζ‖ ≤ Real.log M := by
    intro ζ hζ
    rw [hR₁_abs] at hζ
    rcases eq_zero_or_norm_pos (f ζ) with h0 | hpos
    · simpa [h0] using Real.log_nonneg hM
    · exact Real.log_le_log hpos (hbd ζ hζ)
  have hker_le : ∀ ζ ∈ Metric.sphere (0 : ℂ) |R₁|, poissonKernel 0 z ζ ≤ 3 := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R₁ := by simpa [hR₁_abs, Metric.mem_sphere, dist_zero_right] using hζ
    have hd_pos : 0 < R₁ - ‖z‖ := by linarith
    have hdist : R₁ - ‖z‖ ≤ dist z ζ := by
      rw [dist_comm, dist_eq_norm]; linarith [norm_sub_norm_le ζ z]
    have hle := TauCeti.poissonKernel_le_of_le_dist hd_pos
      (Metric.ball_subset_closedBall hz_ball) hζ hdist
    have h3 : (R₁ ^ 2 - ‖z - 0‖ ^ 2) / (R₁ - ‖z‖) ^ 2 ≤ 3 := by
      rw [sub_zero, div_le_iff₀ (sq_pos_of_pos hd_pos)]
      nlinarith [norm_nonneg z]
    exact hle.trans h3
  have hK := TauCeti.continuousOn_poissonKernel (c := (0 : ℂ))
    (Set.disjoint_right.mp Metric.sphere_disjoint_ball hz_ball)
  have hg_sub_int : CircleIntegrable (fun ζ ↦ Real.log ‖f ζ‖ - Real.log M) 0 R₁ :=
    hg_int.sub continuousOn_const.circleIntegrable'
  have hmono : Real.circleAverage (fun ζ ↦ 3 * (Real.log ‖f ζ‖ - Real.log M)) 0 R₁ ≤
      Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * (Real.log ‖f ζ‖ - Real.log M)) 0 R₁ := by
    refine Real.circleAverage_mono
      (hg_sub_int.continuousOn_smul (continuousOn_const (c := (3 : ℝ))))
      (hg_sub_int.continuousOn_smul hK) fun ζ hζ ↦
      mul_le_mul_of_nonpos_right (hker_le ζ hζ) (sub_nonpos.mpr (hlog_le ζ hζ))
  have hLHS_eq : Real.circleAverage (fun ζ ↦ 3 * (Real.log ‖f ζ‖ - Real.log M)) 0 R₁ =
      3 * (Real.circleAverage (fun ζ ↦ Real.log ‖f ζ‖) 0 R₁ - Real.log M) := by
    rw [show (fun ζ ↦ 3 * (Real.log ‖f ζ‖ - Real.log M)) =
        (3 : ℝ) • ((fun ζ ↦ Real.log ‖f ζ‖) - fun _ : ℂ ↦ Real.log M) from rfl,
      Real.circleAverage_smul, smul_eq_mul,
      Real.circleAverage_sub hg_int continuousOn_const.circleIntegrable',
      Real.circleAverage_const]
  rw [← TauCeti.planarPoissonIntegral_sub_const hg_int hz_ball (Real.log M), hLHS_eq] at hmono
  linarith

private lemma norm_sub_div_le_norm_blaschkeFactor {R R₁ : ℝ} {a z : ℂ}
    (hR : 0 < R) (hR_le : R ≤ R₁) (hR₁_lt : R₁ < 3 * R)
    (ha : ‖a‖ < R₁) (hz : ‖z‖ ≤ R) :
    ‖z - a‖ / (4 * R) ≤ ‖ValueDistribution.blaschkeFactor R₁ a z‖ := by
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR hR_le
  have hden_pos : 0 < ‖(R₁ : ℂ) ^ 2 - starRingEnd ℂ a * z‖ :=
    norm_pos_iff.mpr (ValueDistribution.denom_blaschkeFactor_ne_zero hR₁_pos ha (hz.trans hR_le))
  have hden_le : ‖(R₁ : ℂ) ^ 2 - starRingEnd ℂ a * z‖ ≤ R₁ * (4 * R) := by
    calc
      ‖(R₁ : ℂ) ^ 2 - starRingEnd ℂ a * z‖
          ≤ ‖(R₁ : ℂ) ^ 2‖ + ‖starRingEnd ℂ a * z‖ := norm_sub_le _ _
      _ = R₁ ^ 2 + ‖a‖ * ‖z‖ := by
        simp [norm_pow, Complex.norm_real, abs_of_pos hR₁_pos]
      _ ≤ R₁ ^ 2 + R₁ * R := by nlinarith [norm_nonneg z]
      _ ≤ R₁ * (4 * R) := by nlinarith
  rw [ValueDistribution.blaschkeFactor_def, norm_div, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hR₁_pos]
  calc
    ‖z - a‖ / (4 * R) = R₁ * ‖z - a‖ / (R₁ * (4 * R)) := by field_simp [hR₁_pos.ne']
    _ ≤ R₁ * ‖z - a‖ / ‖(R₁ : ℂ) ^ 2 - starRingEnd ℂ a * z‖ :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

private lemma exists_avoiding_radius_and_divisor_bound {f : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) (2 * Real.exp 1 * R)))
    (hf0 : f 0 = 1)
    (hbd : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * Real.exp 1 * R), ‖f z‖ ≤ M) :
    ∃ R₁ ∈ Set.Ioo (2 * R) (5 / 2 * R),
      AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R₁) ∧
      (∀ u ∈ Metric.closedBall (0 : ℂ) R₁, meromorphicOrderAt f u ≠ ⊤) ∧
      (∀ ζ ∈ Metric.sphere (0 : ℂ) R₁,
        MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R₁) ζ = 0) ∧
      ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R₁) u : ℤ) : ℝ) ≤
        2 * Real.log M := by
  have hf_ball : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) (2 * Real.exp 1 * R)) :=
    (hf.mono Metric.ball_subset_closedBall).analyticOnNhd Metric.isOpen_ball
  set R₂ : ℝ := 5 / 2 * Real.exp (1 / 2) * R
  have hexp_half_gt : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp_half_sq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hR₂_lt : R₂ < 2 * Real.exp 1 * R := by
    have hmul : (5 / 2 : ℝ) * (Real.exp (1 / 2) * R) <
        (2 * Real.exp (1 / 2)) * (Real.exp (1 / 2) * R) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    calc
      R₂ = (5 / 2) * (Real.exp (1 / 2) * R) := by ring
      _ < (2 * Real.exp (1 / 2)) * (Real.exp (1 / 2) * R) := hmul
      _ = 2 * Real.exp 1 * R := by rw [← hexp_half_sq]; ring
  have hR₂_pos : 0 < R₂ := by positivity
  have hcb₂_sub : Metric.closedBall (0 : ℂ) R₂ ⊆ Metric.ball (0 : ℂ) (2 * Real.exp 1 * R) :=
    Metric.closedBall_subset_ball hR₂_lt
  have hfR₂ : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R₂) := hf_ball.mono hcb₂_sub
  have hf0_ne : f 0 ≠ 0 := by simp [hf0]
  have hntop₂ : ∀ u ∈ Metric.closedBall (0 : ℂ) R₂, meromorphicOrderAt f u ≠ ⊤ := by
    have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R₂ := Metric.mem_closedBall_self hR₂_pos.le
    have h0_ntop : meromorphicOrderAt f 0 ≠ ⊤ := by
      rw [(hfR₂ 0 h0_mem).meromorphicOrderAt_eq, (hfR₂ 0 h0_mem).analyticOrderAt_eq_zero.mpr hf0_ne]
      simp
    intro u hu
    exact hfR₂.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall (0 : ℂ) R₂).isPreconnected h0_mem hu h0_ntop
  set D₂ := MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R₂)
  have hfin₂ : ((fun z : ℂ ↦ ‖z‖) '' D₂.support).Finite :=
    (D₂.finiteSupport (isCompact_closedBall 0 R₂)).image _
  obtain ⟨R₁, hR₁_Ioo, hR₁_notMem⟩ :=
    ((Set.Ioo_infinite (by linarith : 2 * R < 5 / 2 * R)).sdiff hfin₂).nonempty
  have hR₁_pos : 0 < R₁ := by linarith [hR₁_Ioo.1]
  have hR₁_lt_R₂ : R₁ < R₂ := by
    have h1 : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
    have hmul : 5 / 2 * R * 1 < 5 / 2 * R * Real.exp (1 / 2) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    exact hR₁_Ioo.2.trans (by simpa only [R₂, mul_one, mul_right_comm] using hmul)
  have hcb₁_sub : Metric.closedBall (0 : ℂ) R₁ ⊆ Metric.closedBall (0 : ℂ) R₂ :=
    Metric.closedBall_subset_closedBall hR₁_lt_R₂.le
  have hfR₁ : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R₁) := hfR₂.mono hcb₁_sub
  refine ⟨R₁, hR₁_Ioo, hfR₁, fun u hu ↦ hntop₂ u (hcb₁_sub hu), ?_, ?_⟩
  · intro ζ hζ
    have hζ_norm : ‖ζ‖ = R₁ := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hζ_cb₁ : ζ ∈ Metric.closedBall (0 : ℂ) R₁ := Metric.sphere_subset_closedBall hζ
    have hD₂ζ : D₂ ζ = 0 := by
      by_contra hne
      exact hR₁_notMem ⟨ζ, hne, hζ_norm⟩
    rw [MeromorphicOn.divisor_apply hfR₁.meromorphicOn hζ_cb₁]
    rw [MeromorphicOn.divisor_apply hfR₂.meromorphicOn (hcb₁_sub hζ_cb₁)] at hD₂ζ
    exact hD₂ζ
  · have hfR₂_abs : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) |R₂|) := by
      rwa [abs_of_pos hR₂_pos]
    have hjensen := AnalyticOnNhd.sum_divisor_le (c := (0 : ℂ)) (r := R₁) (R := R₂) (M := M)
      (by simpa [abs_of_pos hR₁_pos]) (by simpa [abs_of_pos hR₁_pos, abs_of_pos hR₂_pos])
      hM hfR₂_abs hf0_ne
      (fun z hz ↦ hbd z (Metric.ball_subset_closedBall (hcb₂_sub (Metric.sphere_subset_closedBall
        (by simpa [abs_of_pos hR₂_pos] using hz)))))
    rw [abs_of_pos hR₁_pos, hf0, norm_one, div_one] at hjensen
    have hlog_ratio : (1 / 2 : ℝ) < Real.log (R₂ / R₁) := by
      have hgt : Real.exp (1 / 2) < R₂ / R₁ := by
        rw [lt_div_iff₀ hR₁_pos]
        have hmul : R₁ * Real.exp (1 / 2) < (5 / 2 * R) * Real.exp (1 / 2) :=
          mul_lt_mul_of_pos_right hR₁_Ioo.2 (Real.exp_pos _)
        have hR₂_eq : R₂ = (5 / 2 * R) * Real.exp (1 / 2) := by simp only [R₂]; ring
        linarith
      calc
        (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
        _ < Real.log (R₂ / R₁) := Real.log_lt_log (Real.exp_pos _) hgt
    calc
      ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R₁) u : ℤ) : ℝ)
          ≤ Real.log M / Real.log (R₂ / R₁) := hjensen
      _ ≤ Real.log M / (1 / 2) :=
        div_le_div_of_nonneg_left (Real.log_nonneg hM) (by norm_num) hlog_ratio.le
      _ = 2 * Real.log M := by ring

private lemma blaschke_sum_ge_of_prod_lb {R R₁ M δ : ℝ} {d : ℕ} {z : ℂ}
    {S : Finset ℂ} {D : ℂ → ℤ} {a : Fin d → ℂ}
    (hR : 0 < R) (hR_le : R ≤ R₁) (hR₁_lt : R₁ < 3 * R)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hz_le : ‖z‖ ≤ R)
    (hD_nn : ∀ u ∈ S, 0 ≤ D u) (hS_ball : ∀ u ∈ S, ‖u‖ < R₁) (hz_notS : z ∉ S)
    (hd_le : (d : ℝ) ≤ 2 * Real.log M)
    (hprod_expand : ∀ φ : ℂ → ℝ, ∏ i : Fin d, φ (a i) = ∏ u ∈ S, φ u ^ (D u).toNat)
    (hprod : (δ * R / (2 * Real.exp 1)) ^ d ≤ ∏ i : Fin d, ‖z - a i‖) :
    -(2 * Real.log M) * Real.log (8 * Real.exp 1 / δ) ≤
      ∑ u ∈ S, (D u : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor R₁ u z‖ := by
  have hstep1 :
      ∑ u ∈ S, ((D u).toNat : ℝ) * Real.log (‖z - u‖ / (4 * R)) ≤
      ∑ u ∈ S, (D u : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor R₁ u z‖ := by
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hnn : 0 ≤ D u := hD_nn u hu
    have hcast_u : ((D u).toNat : ℝ) = (D u : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast_u]
    have hzu : z ≠ u := fun heq ↦ hz_notS (heq ▸ hu)
    have hpos_div : 0 < ‖z - u‖ / (4 * R) :=
      div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzu)) (by positivity)
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos_div
        (norm_sub_div_le_norm_blaschkeFactor hR hR_le hR₁_lt (hS_ball u hu) hz_le))
      (by exact_mod_cast hnn)
  have hprod_pos_u : ∀ u ∈ S, (‖z - u‖ / (4 * R)) ^ (D u).toNat ≠ 0 := fun u hu ↦
    pow_ne_zero _ (div_ne_zero
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ hz_notS (heq ▸ hu))) (by positivity))
  have hstep2 :
      ∑ u ∈ S, ((D u).toNat : ℝ) * Real.log (‖z - u‖ / (4 * R)) =
      Real.log ((∏ i : Fin d, ‖z - a i‖) / (4 * R) ^ d) := by
    calc
      ∑ u ∈ S, ((D u).toNat : ℝ) * Real.log (‖z - u‖ / (4 * R))
          = ∑ u ∈ S, Real.log ((‖z - u‖ / (4 * R)) ^ (D u).toNat) :=
            Finset.sum_congr rfl fun u _ ↦ (Real.log_pow _ _).symm
      _ = Real.log (∏ u ∈ S, (‖z - u‖ / (4 * R)) ^ (D u).toNat) :=
            (Real.log_prod hprod_pos_u).symm
      _ = Real.log (∏ i : Fin d, (‖z - a i‖ / (4 * R))) := by
            rw [hprod_expand (fun u ↦ ‖z - u‖ / (4 * R))]
      _ = Real.log ((∏ i : Fin d, ‖z - a i‖) / (4 * R) ^ d) := by
            rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_lb : (δ / (8 * Real.exp 1)) ^ d ≤ (∏ i : Fin d, ‖z - a i‖) / (4 * R) ^ d := by
    have hquot : (δ / (8 * Real.exp 1)) ^ d =
        (δ * R / (2 * Real.exp 1)) ^ d / (4 * R) ^ d := by
      rw [← div_pow]; congr 1; field_simp [hR.ne']; ring
    rw [hquot]
    exact div_le_div_of_nonneg_right hprod (by positivity)
  have hlog_lb :
      -(d : ℝ) * Real.log (8 * Real.exp 1 / δ) ≤
      Real.log ((∏ i : Fin d, ‖z - a i‖) / (4 * R) ^ d) := by
    have hlog_pow :
        Real.log ((δ / (8 * Real.exp 1)) ^ d) = -(d : ℝ) * Real.log (8 * Real.exp 1 / δ) := by
      rw [Real.log_pow, show δ / (8 * Real.exp 1) = (8 * Real.exp 1 / δ)⁻¹ by field_simp,
        Real.log_inv]
      ring
    rw [← hlog_pow]
    exact Real.log_le_log (pow_pos (by positivity) d) hprod_lb
  have hlog_const_pos : 0 ≤ Real.log (8 * Real.exp 1 / δ) := by
    apply Real.log_nonneg
    rw [one_le_div hδ0]
    linarith [Real.one_le_exp zero_le_one]
  nlinarith [hstep1, hstep2, hlog_lb]

/-- **Levin's Minimum Modulus Theorem on Annuli**: for a function `f : ℂ → ℂ` differentiable on
`closedBall 0 (2 e R)` (`R > 0`) with `f 0 = 1` and `‖f z‖ ≤ M` (`M ≥ 1`) on that disk, and any
`δ ∈ (0, 1)`, there exists a radius `r ∈ ((1 - δ) R, R)` such that
`‖f z‖ ≥ exp (-(2 + 2 log (8 e / δ)) log M)` for every `z : ℂ` with `‖z‖ = r`. -/
theorem exists_radius_norm_ge_exp_neg_of_holomorphic {f : ℂ → ℂ} {R M δ : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) (2 * Real.exp 1 * R)))
    (hf0 : f 0 = 1)
    (hbd : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * Real.exp 1 * R), ‖f z‖ ≤ M) :
    ∃ r ∈ Set.Ioo ((1 - δ) * R) R, ∀ z : ℂ, ‖z‖ = r →
      Real.exp (-(2 + 2 * Real.log (8 * Real.exp 1 / δ)) * Real.log M) ≤ ‖f z‖ := by
  classical
  obtain ⟨R₁, hR₁_Ioo, hfR₁, hntop₁, hsph₁, hdiv_le⟩ :=
    exists_avoiding_radius_and_divisor_bound hR hM hf hf0 hbd
  have hR₁_pos : 0 < R₁ := by linarith [hR₁_Ioo.1]
  have hR₁_lt_big : R₁ < 2 * Real.exp 1 * R := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith [hR₁_Ioo.2]
  set D₁ := MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R₁)
  set S : Finset ℂ := (D₁.finiteSupport (isCompact_closedBall 0 R₁)).toFinset
  have hS_iff : ∀ u : ℂ, u ∈ S ↔ D₁ u ≠ 0 := fun u ↦ by simp [S, Function.mem_support]
  have hS_ball : ∀ u ∈ S, ‖u‖ < R₁ := by
    intro u hu
    have hD_ne : D₁ u ≠ 0 := (hS_iff u).mp hu
    have hu_cb : u ∈ Metric.closedBall (0 : ℂ) R₁ := by
      by_contra hnot; exact hD_ne (D₁.apply_eq_zero_of_notMem hnot)
    have hu_le : ‖u‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_cb
    refine lt_of_le_of_ne hu_le fun heq ↦ hD_ne (hsph₁ u ?_)
    simpa [Metric.mem_sphere, dist_zero_right] using heq
  set d : ℕ := ∑ u ∈ S, (D₁ u).toNat
  have hd_le : (d : ℝ) ≤ 2 * Real.log M := by
    have hsum_eq : (∑ᶠ u, D₁ u : ℤ) = ∑ u ∈ S, D₁ u :=
      finsum_eq_sum_of_support_subset _ fun u hu ↦ (hS_iff u).mpr hu
    have hcast : (d : ℝ) = ((∑ᶠ u, D₁ u : ℤ) : ℝ) := by
      rw [hsum_eq, Int.cast_sum]
      simp only [d, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact_mod_cast Int.toNat_of_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfR₁ u)
    rwa [hcast]
  -- Expand the divisor on `closedBall 0 R₁` into a tuple `a : Fin d → ℂ`.
  set I : Finset (Σ _ : ℂ, ℕ) := S.sigma fun u ↦ Finset.range (D₁ u).toNat
  have hI_card : I.card = d := by simp [I, d, Finset.card_sigma, Finset.card_range]
  let e : Fin d ≃ I := (I.equivFinOfCardEq hI_card).symm
  let a : Fin d → ℂ := fun i ↦ (e i).val.1
  have hprod_expand : ∀ φ : ℂ → ℝ, ∏ i : Fin d, φ (a i) = ∏ u ∈ S, φ u ^ (D₁ u).toNat := by
    intro φ
    calc
      ∏ i : Fin d, φ (a i) = ∏ x : I, φ x.val.1 :=
        Fintype.prod_equiv e (fun i ↦ φ (a i)) (fun x ↦ φ x.val.1) fun _ ↦ rfl
      _ = ∏ x ∈ I, φ x.1 := Finset.prod_coe_sort I fun x ↦ φ x.1
      _ = ∏ u ∈ S, ∏ _k ∈ Finset.range (D₁ u).toNat, φ u := by
        simpa [I] using Finset.prod_sigma S (fun u ↦ Finset.range (D₁ u).toNat) (fun x ↦ φ x.1)
      _ = ∏ u ∈ S, φ u ^ (D₁ u).toNat := Finset.prod_congr rfl fun u _ ↦ by simp
  -- Extract an avoiding radius `r ∈ ((1 - δ) R, R)` via the polynomial product bound.
  obtain ⟨r, hr_Ioo, hr_avoid, hr_prod⟩ :=
    exists_radius_prod_norm_sub_ge a (by nlinarith : (1 - δ) * R < R)
  refine ⟨r, hr_Ioo, fun z hz ↦ ?_⟩
  have hz_le_R : ‖z‖ ≤ R := by linarith [hr_Ioo.2]
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R₁ := by
    rw [mem_ball_zero_iff]; linarith [hR₁_Ioo.1]
  have hz_cb₁ : z ∈ Metric.closedBall (0 : ℂ) R₁ := Metric.ball_subset_closedBall hz_ball
  have hz_notS : z ∉ S := by
    intro hzS
    have hD_pos : 0 < (D₁ z).toNat := by
      have hnn : 0 ≤ D₁ z := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfR₁ z
      have hne : D₁ z ≠ 0 := (hS_iff z).mp hzS
      omega
    let i₀ : Fin d := e.symm ⟨⟨z, 0⟩, Finset.mem_sigma.mpr ⟨hzS, Finset.mem_range.mpr hD_pos⟩⟩
    exact hr_avoid i₀ (by simp [a, i₀, hz])
  have hfz0 : f z ≠ 0 := by
    intro h0
    have ha_ne_zero : analyticOrderAt f z ≠ 0 := (hfR₁ z hz_cb₁).analyticOrderAt_ne_zero.mpr h0
    have hntop_z : meromorphicOrderAt f z ≠ ⊤ := hntop₁ z hz_cb₁
    rw [(hfR₁ z hz_cb₁).meromorphicOrderAt_eq] at hntop_z
    have ha_ne_top : analyticOrderAt f z ≠ ⊤ := fun htop ↦ hntop_z (by simp [htop])
    have hD_ne : D₁ z ≠ 0 := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hfR₁ hz_cb₁]
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ha_ne_top
      rw [← hn] at ha_ne_zero ⊢
      intro hEq
      have hn0 : n = 0 := by simpa using hEq
      exact ha_ne_zero (by simp [hn0])
    exact hz_notS ((hS_iff z).mpr hD_ne)
  have hpj := ValueDistribution.poisson_jensen_formula hR₁_pos hfR₁.meromorphicOn
    hntop₁ hsph₁ hz_ball (hfR₁ z hz_cb₁) hfz0
  have hpoisson : -2 * Real.log M ≤
      TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R₁ z :=
    neg_two_mul_log_le_planarPoissonIntegral hR hR₁_Ioo.1 hM hfR₁ hf0
      (fun ζ hζ ↦ hbd ζ (Metric.closedBall_subset_closedBall hR₁_lt_big.le
        (Metric.sphere_subset_closedBall hζ))) hz_le_R
  have hblaschke_sum :
      ∑ᶠ u ∈ Metric.ball (0 : ℂ) R₁,
        (D₁ u : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor R₁ u z‖ =
      ∑ u ∈ S, (D₁ u : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor R₁ u z‖ := by
    refine finsum_mem_eq_sum_of_subset _ (fun u hu ↦ ?_)
      (fun u hu ↦ mem_ball_zero_iff.mpr (hS_ball u hu))
    simp only [Set.mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at hu
    exact (hS_iff u).mpr hu.2.1
  have hprod_z : (δ * R / (2 * Real.exp 1)) ^ d ≤ ∏ i : Fin d, ‖z - a i‖ := by
    simpa [show R - (1 - δ) * R = δ * R by ring] using hr_prod z hz
  have hblaschke_ge := blaschke_sum_ge_of_prod_lb hR (by linarith [hR₁_Ioo.1])
    (by linarith [hR₁_Ioo.2]) hδ0 hδ1 hz_le_R
    (fun u _ ↦ MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfR₁ u)
    hS_ball hz_notS hd_le hprod_expand hprod_z
  have hlog_fz : -(2 + 2 * Real.log (8 * Real.exp 1 / δ)) * Real.log M ≤ Real.log ‖f z‖ := by
    rw [hpj, hblaschke_sum]
    linarith
  calc
    Real.exp (-(2 + 2 * Real.log (8 * Real.exp 1 / δ)) * Real.log M)
        ≤ Real.exp (Real.log ‖f z‖) := Real.exp_le_exp.mpr hlog_fz
    _ = ‖f z‖ := Real.exp_log (norm_pos_iff.mpr hfz0)

/-- **Levin's Minimum Modulus Theorem for Entire Functions**: specialization of
`Complex.exists_radius_norm_ge_exp_neg_of_holomorphic` to globally differentiable functions
`f : ℂ → ℂ`. -/
theorem exists_radius_norm_ge_exp_neg_of_entire {f : ℂ → ℂ} {R M δ : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hf : Differentiable ℂ f) (hf0 : f 0 = 1)
    (hbd : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * Real.exp 1 * R), ‖f z‖ ≤ M) :
    ∃ r ∈ Set.Ioo ((1 - δ) * R) R, ∀ z : ℂ, ‖z‖ = r →
      Real.exp (-(2 + 2 * Real.log (8 * Real.exp 1 / δ)) * Real.log M) ≤ ‖f z‖ :=
  exists_radius_norm_ge_exp_neg_of_holomorphic hR hM hδ0 hδ1 hf.differentiableOn hf0 hbd

end Complex

end
