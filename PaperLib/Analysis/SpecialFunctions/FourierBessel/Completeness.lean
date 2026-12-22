/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.FourierBessel.GreenKernel

import Mathlib.Analysis.Calculus.Monotone

/-!
# Real-Order Bessel Eigenvector Classification and `L²((0, 1), dr)` Completeness

This module classifies all nonzero eigenvectors of the compact self-adjoint Liouville Green
operator `Real.besselGreenOp ν γ` (`ν ≥ 0`, `γ ≥ 0`) on `L²((0, 1), dr)` via a first-order singular
Wronskian identity at `r = 0⁺` and backward Lyapunov uniqueness from `r = 1`, and establishes
real `L²((0, 1), dr)` completeness for:
* the Fourier–Bessel Dirichlet envelopes `Real.fourierBesselEnvelope ν` for every real order
  `ν ≥ 0`,
* the pure-Neumann Dini–Bessel envelopes `Real.diniBesselEnvelope ν` for every positive real order
  `ν > 0` (`γ = ν⁻¹`), and
* the order-zero pure-Neumann Dini–Bessel envelopes `Real.diniBesselEnvelope 0` (including the
  zero-eigenvalue constant mode `k = 0`) via the Fubini primitive bridge from `ν = 1` Dirichlet
  Fourier–Bessel completeness, unified into `Real.orthogonal_span_diniBesselEnvelope_real` for all
  `ν ≥ 0`.

## Main declarations

* `Real.memLp_two_restrict_Ioo_of_continuous`: every continuous function on `ℝ` belongs to
  `L²((0, 1), dr)`.
* `Real.exists_eq_smul_sqrt_mul_besselJ_of_hasEigenvector`: complete classification of nonzero
  eigenvectors of `Real.besselGreenOp ν γ` (`ν ≥ 0`, `γ ≥ 0`) as scalar multiples of
  `r ↦ √r * J_ν(a * r)` with `a = (√λ)⁻¹ > 0` and boundary relation `J_ν(a) = a * γ * J_{ν + 1}(a)`.
* `Real.orthogonal_span_fourierBesselEnvelope_real`: real `L²((0, 1), dr)` completeness of
  `Real.fourierBesselEnvelope ν` for all `ν ≥ 0`.
* `Real.orthogonal_span_diniBesselEnvelope_pos_real`,
  `Real.orthogonal_span_diniBesselEnvelope_zero_real`,
  `Real.orthogonal_span_diniBesselEnvelope_real`: real `L²((0, 1), dr)` completeness of
  `Real.diniBesselEnvelope ν` for all `ν ≥ 0`.

## References

* Nikolay Filonov, Michael Levitin, Iosif Polterovich, David A. Sher, *P\'olya's conjecture for
  Euclidean balls*, arXiv:2203.07696 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Real

/-- Every continuous function `f : ℝ → ℝ` belongs to `L²((0, 1), dr)`. -/
theorem memLp_two_restrict_Ioo_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ hM r ⟨hr.1.le, hr.2.le⟩)

/-! ### 1. Singular Wronskian Eigenvector Classification for `Real.besselGreenOp` -/

private lemma integral_rpow_neg_bound {ν r : ℝ} (hν : 0 ≤ ν) (hr : r ∈ Ioc (0 : ℝ) 1) :
    (∫ s in r..1, s ^ (-ν)) ≤ (ν + 1 / 2)⁻¹ * r ^ (-(ν + 1 / 2)) := by
  set p := ν + 3 / 2
  have hp1 : 0 < ν + 1 / 2 := by linarith
  have hmono : (∫ s in r..1, s ^ (-ν)) ≤ ∫ s in r..1, s ^ (-p) := by
    refine intervalIntegral.integral_mono_on hr.2 ?_ ?_ fun s hs ↦ ?_
    · exact (continuousOn_id.rpow_const fun t ht ↦ by
        rw [uIcc_of_le hr.2] at ht; exact Or.inl (hr.1.trans_le ht.1).ne').intervalIntegrable
    · exact (continuousOn_id.rpow_const fun t ht ↦ by
        rw [uIcc_of_le hr.2] at ht; exact Or.inl (hr.1.trans_le ht.1).ne').intervalIntegrable
    · have hs_pos : 0 < s := hr.1.trans_le hs.1
      exact rpow_le_rpow_of_exponent_ge hs_pos hs.2 (by dsimp only [p]; linarith)
  have hftc : (∫ s in r..1, s ^ (-p)) = (ν + 1 / 2)⁻¹ * (r ^ (-(ν + 1 / 2)) - 1) := by
    let F : ℝ → ℝ := fun s ↦ -((ν + 1 / 2)⁻¹ * s ^ (-(ν + 1 / 2)))
    have hd : ∀ s ∈ uIcc r 1, HasDerivAt F (s ^ (-p)) s := fun s hs ↦ by
      rw [uIcc_of_le hr.2] at hs
      have hs_pos : 0 < s := hr.1.trans_le hs.1
      refine (((hasDerivAt_rpow_const (x := s) (p := -(ν + 1 / 2))
        (Or.inl hs_pos.ne')).const_mul (ν + 1 / 2)⁻¹).neg).congr_deriv ?_
      have hexp : -(ν + 1 / 2) - 1 = -p := by dsimp only [p]; ring
      rw [hexp]; field_simp [hp1.ne']
    have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ (-p)) volume r 1 :=
      (continuousOn_id.rpow_const fun t ht ↦ by
        rw [uIcc_of_le hr.2] at ht; exact Or.inl (hr.1.trans_le ht.1).ne').intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    dsimp only [F]
    rw [one_rpow]; ring
  refine hmono.trans (hftc.trans_le ?_)
  nlinarith [inv_pos.mpr hp1]

private def besselEigA (ν : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, s ^ ν * √s * w s

private def besselEigU (ν γ : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ t in r..1, (t ^ (2 * ν + 1))⁻¹ * besselEigA ν w t) + γ * besselEigA ν w 1

private lemma continuousOn_and_tendsto_besselEigAU {ν γ : ℝ} (hν : 0 ≤ ν)
    (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ContinuousOn (besselEigA ν w) (Icc (0 : ℝ) 1) ∧
      ContinuousOn (besselEigU ν γ w) (Ioc (0 : ℝ) 1) ∧
      (∃ Cw ≥ 0, ∀ r ∈ Ioc (0 : ℝ) 1,
        |besselEigU ν γ w r| ≤
          Cw * (ν + 1 / 2)⁻¹ * r ^ (-(ν + 1 / 2)) + |γ * besselEigA ν w 1|) ∧
      Tendsto (fun r ↦ besselEigA ν w r * besselEigU ν γ w r) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (besselEigU ν γ w) (-((r ^ (2 * ν + 1))⁻¹ * besselEigA ν w r)) r := by
  have hw_int : Integrable w (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Lp.memLp w).integrable one_le_two
  have hsw_int : IntervalIntegrable (fun s ↦ s ^ ν * √s * w s) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrable_rpow_mul_sqrt_mul hν hw_int)
  have hA_cont : ContinuousOn (besselEigA ν w) (Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, s ^ ν * √s * w s) (Icc (0 : ℝ) 1)
    simpa [uIcc_of_le zero_le_one] using
      (intervalIntegral.continuousOn_primitive_interval' hsw_int left_mem_uIcc)
  obtain ⟨Cw, hCw0, hCw_abs⟩ := intervalIntegral_rpow_mul_sqrt_mul_abs_le hν w
  have hA_bd : ∀ t ∈ Icc (0 : ℝ) 1, |besselEigA ν w t| ≤ Cw * t ^ (ν + 1) := fun t ht ↦ by
    rw [besselEigA, intervalIntegral.integral_of_le ht.1]
    refine abs_integral_le_integral_abs.trans ((Eq.le ?_).trans (hCw_abs t ht))
    rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (rpow_nonneg hs.1.le ν) (sqrt_nonneg s))]
  let g : ℝ → ℝ := fun t ↦ (t ^ (2 * ν + 1))⁻¹ * besselEigA ν w t
  have hg_cont : ContinuousOn g (Ioc (0 : ℝ) 1) :=
    (ContinuousOn.inv₀ (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))
      fun t (ht : t ∈ Ioc 0 1) ↦ (rpow_pos_of_pos ht.1 _).ne').mul
      (hA_cont.mono Ioc_subset_Icc_self)
  have hU_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (besselEigU ν γ w) (-g r) r := fun r hr ↦ by
    have hint : IntervalIntegrable g volume r 1 :=
      (hg_cont.mono fun t ht ↦ by
        rw [uIcc_of_le hr.2.le] at ht; exact ⟨hr.1.trans_le ht.1, ht.2⟩).intervalIntegrable
    exact (intervalIntegral.integral_hasDerivAt_left hint
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_cont.mono Ioo_subset_Ioc_self) r hr)
      ((hg_cont.mono Ioo_subset_Ioc_self).continuousAt (Ioo_mem_nhds hr.1 hr.2))).add_const _
  have hU_cont_Ioc : ContinuousOn (besselEigU ν γ w) (Ioc (0 : ℝ) 1) := fun r hr ↦ by
    set r0 := r / 2
    have hr0_pos : 0 < r0 := half_pos hr.1
    have hr0_lt : r0 < r := half_lt_self hr.1
    have hint : IntervalIntegrable g volume r0 1 :=
      (hg_cont.mono fun t ht ↦ by
        rw [uIcc_of_le (hr0_lt.trans_le hr.2).le] at ht
        exact ⟨hr0_pos.trans_le ht.1, ht.2⟩).intervalIntegrable
    have hc0 : ContinuousOn (fun x ↦ ∫ t in (1 : ℝ)..x, g t) (Icc r0 1) := by
      simpa [uIcc_of_ge (hr0_lt.trans_le hr.2).le] using
        (intervalIntegral.continuousOn_primitive_interval' hint.symm left_mem_uIcc)
    have hc_prim : ContinuousOn (besselEigU ν γ w) (Icc r0 1) :=
      (hc0.neg.congr fun x _ ↦ intervalIntegral.integral_symm 1 x).add continuousOn_const
    exact (hc_prim r ⟨hr0_lt.le, hr.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hr0_lt) |> fun h ↦ by
        filter_upwards [h, self_mem_nhdsWithin] with x hx1 hx2 using ⟨hx1, hx2.2⟩)
  have hU_bd : ∀ r ∈ Ioc (0 : ℝ) 1,
      |besselEigU ν γ w r| ≤
        Cw * (ν + 1 / 2)⁻¹ * r ^ (-(ν + 1 / 2)) + |γ * besselEigA ν w 1| := fun r hr ↦ by
    rw [besselEigU]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    rw [intervalIntegral.integral_of_le hr.2]
    have hg_le : ∀ s ∈ Ioc r 1, |g s| ≤ Cw * s ^ (-ν) := fun s hs ↦ by
      have hs_pos : 0 < s := hr.1.trans hs.1
      dsimp only [g]
      rw [abs_mul, abs_of_pos (inv_pos.mpr (rpow_pos_of_pos hs_pos _))]
      refine (mul_le_mul_of_nonneg_left (hA_bd s ⟨hs_pos.le, hs.2⟩) (by positivity)).trans_eq ?_
      have hsp : s ^ (2 * ν + 1) = s ^ ν * s ^ (ν + 1) := by rw [← rpow_add hs_pos]; congr 1; ring
      rw [hsp, rpow_neg hs_pos.le]
      field_simp [(rpow_pos_of_pos hs_pos ν).ne', (rpow_pos_of_pos hs_pos (ν + 1)).ne']
    have hint1 : IntegrableOn (fun s ↦ |g s|) (Ioc r 1) volume :=
      ((hg_cont.norm.mono fun s (hs : s ∈ Icc r 1) ↦
        ⟨hr.1.trans_le hs.1, hs.2⟩).integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun s ↦ Cw * s ^ (-ν)) (Ioc r 1) volume :=
      ((continuousOn_const.mul (continuousOn_id.rpow_const fun s (hs : s ∈ Icc r 1) ↦
        Or.inl (hr.1.trans_le hs.1).ne')).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    refine abs_integral_le_integral_abs.trans
      ((setIntegral_mono_on hint1 hint2 measurableSet_Ioc hg_le).trans ?_)
    rw [← intervalIntegral.integral_of_le hr.2, intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_rpow_neg_bound hν hr) hCw0).trans_eq (by ring)
  have hAU_tendsto :
      Tendsto (fun r ↦ besselEigA ν w r * besselEigU ν γ w r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let B : ℝ → ℝ := fun r ↦
      Cw ^ 2 * (ν + 1 / 2)⁻¹ * √r + Cw * |γ * besselEigA ν w 1| * r ^ (ν + 1)
    have hB_cont : Continuous B :=
      (continuous_const.mul continuous_sqrt).add
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)))
    have hB0 : B 0 = 0 := by simp [B, zero_rpow (by linarith : ν + 1 ≠ 0)]
    have hB_tend : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ht := (hB_cont.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
      rwa [hB0] at ht
    refine squeeze_zero_norm' ?_ hB_tend
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (hA_bd r ⟨hr.1.le, hr.2.le⟩) (hU_bd r ⟨hr.1, hr.2.le⟩) (abs_nonneg _)
      (mul_nonneg hCw0 (rpow_nonneg hr.1.le _))).trans_eq ?_
    have hr_sqrt : r ^ (ν + 1) * r ^ (-(ν + 1 / 2)) = √r := by
      rw [← rpow_add hr.1, show ν + 1 + -(ν + 1 / 2) = 1 / 2 by ring, sqrt_eq_rpow]
    dsimp only [B]; linear_combination Cw ^ 2 * (ν + 1 / 2)⁻¹ * hr_sqrt
  exact ⟨hA_cont, hU_cont_Ioc, ⟨Cw, hCw0, hU_bd⟩, hAU_tendsto, hU_deriv⟩

private lemma hasDerivAt_besselEigA_and_ae_eq {ν γ lam : ℝ} (hν : 0 ≤ ν) (hlam_ne : lam ≠ 0)
    {w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} (hw_eq : besselGreenOp ν γ w = lam • w)
    (hU_cont_Ioc : ContinuousOn (besselEigU ν γ w) (Ioc (0 : ℝ) 1)) {Cw : ℝ}
    (hU_bd : ∀ r ∈ Ioc (0 : ℝ) 1,
      |besselEigU ν γ w r| ≤
        Cw * (ν + 1 / 2)⁻¹ * r ^ (-(ν + 1 / 2)) + |γ * besselEigA ν w 1|) :
    ((w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun r ↦ lam⁻¹ * ((r ^ ν * √r) * besselEigU ν γ w r)) ∧
    (∃ MV ≥ 0, ∀ r ∈ Ioc (0 : ℝ) 1,
      |lam⁻¹ * ((r ^ ν * √r) * besselEigU ν γ w r)| ≤ MV) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (besselEigA ν w) (lam⁻¹ * t ^ (2 * ν + 1) * besselEigU ν γ w t) t := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hw_int : Integrable w μ := (Lp.memLp w).integrable one_le_two
  let V : ℝ → ℝ := fun r ↦ lam⁻¹ * ((r ^ ν * √r) * besselEigU ν γ w r)
  have hV_ae : (w : ℝ → ℝ) =ᵐ[μ] V := by
    filter_upwards [coeFn_besselGreenOp ν γ w,
      hw_eq ▸ Lp.coeFn_smul lam w, ae_restrict_mem measurableSet_Ioo] with r hr1 hr2 hrm
    have hrow : lam * w r = (r ^ ν * √r) * besselEigU ν γ w r := by
      have h1 := hr2.symm.trans hr1
      rwa [Pi.smul_apply, smul_eq_mul,
        integral_besselGreenKernel_mul_eq hν γ hw_int ⟨hrm.1, hrm.2.le⟩] at h1
    dsimp only [V]; rw [← hrow, inv_mul_cancel_left₀ hlam_ne]
  set MV : ℝ := |lam|⁻¹ * (max Cw 0 * (ν + 1 / 2)⁻¹ + |γ * besselEigA ν w 1|)
  have hMV0 : 0 ≤ MV := by positivity
  have hV_bd : ∀ r ∈ Ioc (0 : ℝ) 1, |V r| ≤ MV := fun r hr ↦ by
    dsimp only [V]
    rw [abs_mul, abs_mul, abs_inv,
      abs_of_pos (mul_pos (rpow_pos_of_pos hr.1 ν) (sqrt_pos.mpr hr.1))]
    have hr_prod : (r ^ ν * √r) * r ^ (-(ν + 1 / 2)) = 1 := by
      rw [sqrt_eq_rpow, ← rpow_add hr.1, ← rpow_add hr.1,
        show ν + 1 / 2 + -(ν + 1 / 2) = 0 by ring, rpow_zero]
    have hr_le1 : r ^ ν * √r ≤ 1 :=
      (mul_le_of_le_one_left (sqrt_nonneg r) (rpow_le_one hr.1.le hr.2 hν)).trans
        (sqrt_le_one.mpr hr.2)
    have hU_bd' : |besselEigU ν γ w r| ≤
        max Cw 0 * (ν + 1 / 2)⁻¹ * r ^ (-(ν + 1 / 2)) + |γ * besselEigA ν w 1| :=
      (hU_bd r hr).trans (add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left Cw 0) (by positivity))
        (rpow_nonneg hr.1.le _)) _)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_bd'
      (mul_nonneg (rpow_nonneg hr.1.le ν) (sqrt_nonneg r))) (by positivity)).trans ?_
    have hlin : (r ^ ν * √r) *
        (max Cw 0 * (ν + 1 / 2)⁻¹ * r ^ (-(ν + 1 / 2)) + |γ * besselEigA ν w 1|) =
        max Cw 0 * (ν + 1 / 2)⁻¹ + (r ^ ν * √r) * |γ * besselEigA ν w 1| := by
      linear_combination max Cw 0 * (ν + 1 / 2)⁻¹ * hr_prod
    rw [hlin]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hr_le1) _) (by positivity)
  let fV : ℝ → ℝ := fun s ↦ if s ∈ Ioc (0 : ℝ) 1 then s ^ ν * √s * V s else 0
  have hfV_cont : ContinuousOn fV (Icc (0 : ℝ) 1) := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · rw [ContinuousWithinAt, show fV 0 = 0 by simp [fV]]
      have htend : Tendsto (fun t : ℝ ↦ MV * √t) (𝓝[Icc 0 1] 0) (𝓝 0) := by
        have hcMV : Continuous fun t : ℝ ↦ MV * √t := continuous_const.mul continuous_sqrt
        have ht := (hcMV.continuousAt.continuousWithinAt (s := Icc (0 : ℝ) 1) (x := 0)).tendsto
        rwa [sqrt_zero, mul_zero] at ht
      refine squeeze_zero_norm' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_))
        htend
      dsimp only [fV]; split_ifs with htIoc
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos htIoc.1 ν),
          abs_of_pos (sqrt_pos.mpr htIoc.1)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right (rpow_le_one ht.1 ht.2 hν) (sqrt_nonneg t))
          (hV_bd t htIoc) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [norm_zero]; exact mul_nonneg hMV0 (sqrt_nonneg t)
    · have hcIoc : ContinuousOn (fun t ↦ t ^ ν * √t * V t) (Ioc (0 : ℝ) 1) :=
        (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν).mul continuous_sqrt.continuousOn).mul
          (continuousOn_const.mul (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν).mul
            continuous_sqrt.continuousOn).mul hU_cont_Ioc)))
      refine ((hcIoc s ⟨hs_pos, hs.2⟩).mono_of_mem_nhdsWithin (eventually_nhdsWithin_iff.mpr (by
        filter_upwards [Ioi_mem_nhds hs_pos] with t ht htIcc using
          ⟨ht, htIcc.2⟩))).congr_of_eventuallyEq (eventually_nhdsWithin_iff.mpr ?_)
            (by simp [fV, hs_pos, hs.2])
      filter_upwards [Ioi_mem_nhds hs_pos] with t ht htIcc using by simp [fV, ht.out, htIcc.2]
  have hA_eq_fV : ∀ t ∈ Icc (0 : ℝ) 1, besselEigA ν w t = ∫ s in (0 : ℝ)..t, fV s := fun t ht ↦ by
    rw [besselEigA, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) ?_)
    filter_upwards [hV_ae, ae_restrict_mem measurableSet_Ioo] with s hs hsm
    rw [hs]; simp [fV, hsm.1, hsm.2.le]
  have hA_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (besselEigA ν w) (lam⁻¹ * t ^ (2 * ν + 1) * besselEigU ν γ w t) t := fun t ht ↦ by
    have hint_fV : IntervalIntegrable fV volume 0 t :=
      (hfV_cont.mono fun s hs ↦ by
        rw [uIcc_of_le ht.1.le] at hs; exact ⟨hs.1, hs.2.trans ht.2.le⟩).intervalIntegrable
    have hd0 := intervalIntegral.integral_hasDerivAt_right hint_fV
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hfV_cont.mono Ioo_subset_Icc_self) t ht)
      ((hfV_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds ht.1 ht.2))
    have hev : besselEigA ν w =ᶠ[𝓝 t] fun x ↦ ∫ s in (0 : ℝ)..x, fV s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using hA_eq_fV x ⟨hx.1.le, hx.2.le⟩
    refine (hd0.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [fV, show t ∈ Ioc (0 : ℝ) 1 from ⟨ht.1, ht.2.le⟩, ite_true, V]
    have hsq_t : (t ^ ν * √t) ^ 2 = t ^ (2 * ν + 1) := by
      rw [mul_pow, sq_sqrt ht.1.le, sq, ← rpow_add ht.1, ← rpow_add_one ht.1.ne',
        show ν + ν + 1 = 2 * ν + 1 by ring]
    rw [← hsq_t]; ring
  exact ⟨hV_ae, ⟨MV, hMV0, hV_bd⟩, hA_deriv⟩

private lemma besselGreenOp_eigenvalue_pos {ν γ lam : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hlam_ne : lam ≠ 0) {w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} (hw_ne : w ≠ 0)
    (hA_cont : ContinuousOn (besselEigA ν w) (Icc (0 : ℝ) 1))
    (hU_cont_Ioc : ContinuousOn (besselEigU ν γ w) (Ioc (0 : ℝ) 1))
    (hAU_tendsto :
      Tendsto (fun r ↦ besselEigA ν w r * besselEigU ν γ w r) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hA_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (besselEigA ν w) (lam⁻¹ * t ^ (2 * ν + 1) * besselEigU ν γ w t) t)
    (hU_deriv : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (besselEigU ν γ w) (-((r ^ (2 * ν + 1))⁻¹ * besselEigA ν w r)) r) :
    0 < lam := by
  by_contra! hle
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let A := besselEigA ν w
  let U := besselEigU ν γ w
  let V : ℝ → ℝ := fun r ↦ lam⁻¹ * ((r ^ ν * √r) * U r)
  have hU1 : U 1 = γ * A 1 := by simp [U, A, besselEigU]
  have hA_Ioo0 : ∀ r0 ∈ Ioo (0 : ℝ) 1, A r0 = 0 := fun r0 hr0 ↦ by
    let q : ℝ → ℝ := fun t ↦ (t ^ (2 * ν + 1))⁻¹ * (A t) ^ 2
    have hq_cont : ContinuousOn q (Ioc (0 : ℝ) 1) :=
      (ContinuousOn.inv₀ (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))
        fun t (ht : t ∈ Ioc 0 1) ↦ (rpow_pos_of_pos ht.1 _).ne').mul
        ((hA_cont.mono Ioc_subset_Icc_self).pow 2)
    have hq_int_le : ∀ x ∈ Ioo (0 : ℝ) 1, (∫ t in x..1, q t) ≤ 0 := fun x hx ↦ by
      have hle_AU : ∀ r ∈ Ioo (0 : ℝ) x, (∫ t in x..1, q t) ≤ A r * U r := fun r hr ↦ by
        have hr_lt1 : r < 1 := hr.2.trans hx.2
        have hH_cont : ContinuousOn (fun t ↦ A t * U t) (Icc r 1) :=
          (hA_cont.mono fun t (ht : t ∈ Icc r 1) ↦ ⟨hr.1.le.trans ht.1, ht.2⟩).mul
            (hU_cont_Ioc.mono fun t (ht : t ∈ Icc r 1) ↦ ⟨hr.1.trans_le ht.1, ht.2⟩)
        have hH_deriv : ∀ t ∈ Ioo r 1,
            HasDerivAt (fun s ↦ A s * U s) (lam * (V t) ^ 2 - q t) t := fun t ht ↦ by
          have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans ht.1, ht.2⟩
          refine ((hA_deriv t htIoo).fun_mul (hU_deriv t htIoo)).congr_deriv ?_
          have hsq_t : (t ^ ν * √t) ^ 2 = t ^ (2 * ν + 1) := by
            rw [mul_pow, sq_sqrt htIoo.1.le, sq, ← rpow_add htIoo.1, ← rpow_add_one htIoo.1.ne',
              show ν + ν + 1 = 2 * ν + 1 by ring]
          dsimp only [V, q]; rw [mul_pow, mul_pow, hsq_t]
          field_simp [hlam_ne]; ring
        have hd_cont : ContinuousOn (fun t ↦ lam * (V t) ^ 2 - q t) (Icc r 1) :=
          (continuousOn_const.mul
            ((continuousOn_const.mul (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν).mul
              continuous_sqrt.continuousOn).mul
              (hU_cont_Ioc.mono fun t (ht : t ∈ Icc r 1) ↦
                ⟨hr.1.trans_le ht.1, ht.2⟩))).pow 2)).sub
            (hq_cont.mono fun t (ht : t ∈ Icc r 1) ↦ ⟨hr.1.trans_le ht.1, ht.2⟩)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr_lt1.le hH_cont
          hH_deriv (hd_cont.intervalIntegrable_of_Icc hr_lt1.le)
        have hmono1 : (∫ t in r..1, (lam * (V t) ^ 2 - q t)) ≤ ∫ t in r..1, -q t :=
          intervalIntegral.integral_mono_on hr_lt1.le
            (hd_cont.intervalIntegrable_of_Icc hr_lt1.le)
            ((hq_cont.neg.mono fun t (ht : t ∈ Icc r 1) ↦
              ⟨hr.1.trans_le ht.1, ht.2⟩).intervalIntegrable_of_Icc hr_lt1.le)
            fun t _ ↦ by nlinarith [sq_nonneg (V t)]
        rw [hftc, hU1, intervalIntegral.integral_neg] at hmono1
        have hsplit : (∫ t in r..x, q t) + (∫ t in x..1, q t) = ∫ t in r..1, q t :=
          intervalIntegral.integral_add_adjacent_intervals
            ((hq_cont.mono fun t ht ↦ by
              rw [uIcc_of_le hr.2.le] at ht
              exact ⟨hr.1.trans_le ht.1, ht.2.trans hx.2.le⟩).intervalIntegrable)
            ((hq_cont.mono fun t ht ↦ by
              rw [uIcc_of_le hx.2.le] at ht; exact ⟨hx.1.trans_le ht.1, ht.2⟩).intervalIntegrable)
        have hpos_rx : 0 ≤ ∫ t in r..x, q t :=
          intervalIntegral.integral_nonneg hr.2.le fun t ht ↦
            mul_nonneg (inv_nonneg.mpr (rpow_nonneg (hr.1.le.trans ht.1) _)) (sq_nonneg _)
        nlinarith [sq_nonneg (A 1)]
      exact ge_of_tendsto hAU_tendsto
        (by filter_upwards [Ioo_mem_nhdsGT hx.1] with r hr using hle_AU r hr)
    have hq_int_eq0 : ∀ x ∈ Ioo (0 : ℝ) 1, (∫ t in x..1, q t) = 0 := fun x hx ↦
      le_antisymm (hq_int_le x hx) (intervalIntegral.integral_nonneg hx.2.le fun t ht ↦
        mul_nonneg (inv_nonneg.mpr (rpow_nonneg (hx.1.le.trans ht.1) _)) (sq_nonneg _))
    have hint_r0 : IntervalIntegrable q volume r0 1 :=
      (hq_cont.mono fun t ht ↦ by
        rw [uIcc_of_le hr0.2.le] at ht; exact ⟨hr0.1.trans_le ht.1, ht.2⟩).intervalIntegrable
    have hd1 := intervalIntegral.integral_hasDerivAt_left hint_r0
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hq_cont.mono Ioo_subset_Ioc_self) r0 hr0)
      ((hq_cont.mono Ioo_subset_Ioc_self).continuousAt (Ioo_mem_nhds hr0.1 hr0.2))
    have hd2 : HasDerivAt (fun x ↦ ∫ t in x..1, q t) 0 r0 :=
      (hasDerivAt_const r0 (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds hr0.1 hr0.2) fun x hx ↦ hq_int_eq0 x hx)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (neg_eq_zero.mp (hd1.unique hd2))).resolve_left
      (inv_ne_zero (rpow_pos_of_pos hr0.1 _).ne'))
  have hA_Icc0 : ∀ t ∈ Icc (0 : ℝ) 1, A t = 0 := by
    refine Measure.eqOn_Icc_of_ae_eq (μ := volume) zero_ne_one ?_ hA_cont continuousOn_const
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hA_Ioo0 t ht
  have hsw_int : IntervalIntegrable (fun s ↦ s ^ ν * √s * w s) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrable_rpow_mul_sqrt_mul hν ((Lp.memLp w).integrable one_le_two))
  refine hw_ne (Lp.ext ?_)
  filter_upwards [ae_eq_zero_of_intervalIntegral_eq_zero hsw_int hA_Icc0, Lp.coeFn_zero ℝ 2 μ,
    ae_restrict_mem measurableSet_Ioo] with r hr0 hz hrm
  rw [hz, Pi.zero_apply]
  exact (mul_eq_zero.mp hr0).resolve_left
    (mul_pos (rpow_pos_of_pos hrm.1 ν) (sqrt_pos.mpr hrm.1)).ne'

private lemma hasDerivAt_besselWronskianPair {ν lam : ℝ} (hlam_pos : 0 < lam) :
    let a := (√lam)⁻¹
    let B1 : ℝ → ℝ := fun t ↦ t ^ (ν + 1) / a * besselJ (ν + 1) (a * t)
    let B2 : ℝ → ℝ := fun t ↦ lam * (t ^ (-ν) * besselJ ν (a * t))
    (∀ t > 0, HasDerivAt B1 (lam⁻¹ * t ^ (2 * ν + 1) * B2 t) t) ∧
      ∀ t > 0, HasDerivAt B2 (-(t ^ (2 * ν + 1))⁻¹ * B1 t) t := by
  set a : ℝ := (√lam)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (sqrt_pos.mpr hlam_pos)
  have hlam_a2 : lam * a ^ 2 = 1 := by
    dsimp only [a]; rw [inv_pow, sq_sqrt hlam_pos.le, mul_inv_cancel₀ hlam_pos.ne']
  let B1 : ℝ → ℝ := fun t ↦ t ^ (ν + 1) / a * besselJ (ν + 1) (a * t)
  let B2 : ℝ → ℝ := fun t ↦ lam * (t ^ (-ν) * besselJ ν (a * t))
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    refine (((hasDerivAt_rpow_const (Or.inl ht.ne')).div_const a).fun_mul
      ((hasDerivAt_besselJ_add_one ν (mul_pos ha_pos ht)).comp t hlin)).congr_deriv ?_
    have hrp1 : t ^ (ν + 1 - 1) * t = t ^ (ν + 1) := by rw [← rpow_add_one ht.ne']; congr 1; ring
    have hrp2 : t ^ (2 * ν + 1) * t ^ (-ν) = t ^ (ν + 1) := by rw [← rpow_add ht]; congr 1; ring
    dsimp only [B2, Function.comp_def]
    rw [show lam⁻¹ * t ^ (2 * ν + 1) * (lam * (t ^ (-ν) * besselJ ν (a * t))) =
      (lam⁻¹ * lam) * (t ^ (2 * ν + 1) * t ^ (-ν)) * besselJ ν (a * t) by ring,
      inv_mul_cancel₀ hlam_pos.ne', one_mul, hrp2]
    field_simp [ha_pos.ne', ht.ne']; linear_combination (ν + 1) * besselJ (ν + 1) (a * t) * hrp1
  · have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    refine (((hasDerivAt_rpow_const (Or.inl ht.ne')).fun_mul
      ((hasDerivAt_besselJ ν (mul_pos ha_pos ht)).comp t hlin)).const_mul lam).congr_deriv ?_
    have hrp1 : t ^ (-ν - 1) * t = t ^ (-ν) := by rw [← rpow_add_one ht.ne']; congr 1; ring
    have hrp2 : (t ^ (2 * ν + 1))⁻¹ * t ^ (ν + 1) = t ^ (-ν) := by
      rw [← rpow_neg ht.le, ← rpow_add ht]; congr 1; ring
    dsimp only [B1, Function.comp_def]
    rw [show -(t ^ (2 * ν + 1))⁻¹ * (t ^ (ν + 1) / a * besselJ (ν + 1) (a * t)) =
      -(((t ^ (2 * ν + 1))⁻¹ * t ^ (ν + 1)) / a * besselJ (ν + 1) (a * t)) by ring, hrp2]
    field_simp [ha_pos.ne', ht.ne']
    linear_combination -lam * a * ν * besselJ ν (a * t) * hrp1 -
      t * t ^ (-ν) * besselJ (ν + 1) (a * t) * hlam_a2

private lemma besselEigWronskian_eq_zero {ν γ lam : ℝ} (hν : 0 ≤ ν) (hlam_pos : 0 < lam)
    {w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (hA_cont : ContinuousOn (besselEigA ν w) (Icc (0 : ℝ) 1))
    (hU_cont_Ioc : ContinuousOn (besselEigU ν γ w) (Ioc (0 : ℝ) 1)) {MV : ℝ}
    (hV_bd : ∀ r ∈ Ioc (0 : ℝ) 1, |lam⁻¹ * ((r ^ ν * √r) * besselEigU ν γ w r)| ≤ MV)
    (hA_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (besselEigA ν w) (lam⁻¹ * t ^ (2 * ν + 1) * besselEigU ν γ w t) t)
    (hU_deriv : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (besselEigU ν γ w) (-((r ^ (2 * ν + 1))⁻¹ * besselEigA ν w r)) r) :
    ∀ r ∈ Ioc (0 : ℝ) 1,
      besselEigA ν w r * (lam * (r ^ (-ν) * besselJ ν ((√lam)⁻¹ * r))) -
        besselEigU ν γ w r * (r ^ (ν + 1) / (√lam)⁻¹ * besselJ (ν + 1) ((√lam)⁻¹ * r)) = 0 := by
  set a : ℝ := (√lam)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (sqrt_pos.mpr hlam_pos)
  let B1 : ℝ → ℝ := fun t ↦ t ^ (ν + 1) / a * besselJ (ν + 1) (a * t)
  let B2 : ℝ → ℝ := fun t ↦ lam * (t ^ (-ν) * besselJ ν (a * t))
  obtain ⟨hB1_deriv, hB2_deriv⟩ := hasDerivAt_besselWronskianPair (ν := ν) hlam_pos
  let W : ℝ → ℝ := fun t ↦ besselEigA ν w t * B2 t - besselEigU ν γ w t * B1 t
  have hW_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt W 0 t := fun t ht ↦
    (((hA_deriv t ht).fun_mul (hB2_deriv t ht.1)).fun_sub
      ((hU_deriv t ht).fun_mul (hB1_deriv t ht.1))).congr_deriv (by ring)
  have hW_cont_Ioc : ContinuousOn W (Ioc (0 : ℝ) 1) :=
    ((hA_cont.mono Ioc_subset_Icc_self).mul
      (continuousOn_const.mul ((continuousOn_id.rpow_const fun _ (ht : _ ∈ Ioc 0 1) ↦
        Or.inl ht.1.ne').mul
        ((continuous_besselJ hν).comp (continuous_const.mul continuous_id)).continuousOn))).sub
      (hU_cont_Ioc.mul (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)).div_const
        a).mul ((continuous_besselJ (by linarith)).comp
          (continuous_const.mul continuous_id)).continuousOn))
  have hW_tend0 : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ besselEigA ν w t * B2 t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      let B2_reg : ℝ → ℝ := fun t ↦ lam * ((a / 2) ^ ν * besselJOrderReduced ν ((a * t) ^ 2))
      have hB2_eq : ∀ t > 0, B2 t = B2_reg t := fun t ht ↦ by
        dsimp only [B2, B2_reg]
        rw [besselJ_eq_rpow_mul_besselJOrderReduced ν (a * t),
          show a * t / 2 = (a / 2) * t by ring, mul_rpow (half_pos ha_pos).le ht.le, rpow_neg ht.le]
        field_simp [(rpow_pos_of_pos ht ν).ne']
      have hreg_cont : Continuous B2_reg :=
        continuous_const.mul (continuous_const.mul ((contDiff_besselJOrderReduced ν).continuous.comp
          ((continuous_const.mul continuous_id).pow 2)))
      have hc0 := (hA_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto
      rw [show besselEigA ν w 0 = 0 by simp [besselEigA]] at hc0
      have htA' : Tendsto (besselEigA ν w) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        hc0.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT zero_lt_one |> fun h ↦ by
          filter_upwards [h] with t ht using ⟨ht.1.le, ht.2.le⟩))
      have ht1 := htA'.mul hreg_cont.continuousAt.continuousWithinAt.tendsto
      rw [zero_mul] at ht1
      exact ht1.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using by rw [hB2_eq t ht])
    have h2 : Tendsto (fun t ↦ besselEigU ν γ w t * B1 t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      let Maj : ℝ → ℝ := fun t ↦ lam / a * max MV 0 * √t * |besselJ (ν + 1) (a * t)|
      have hMaj_cont : Continuous Maj := ((continuous_const.mul continuous_sqrt).mul
        (((continuous_besselJ (by linarith)).comp (continuous_const.mul continuous_id)).abs))
      have ht := (hMaj_cont.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
      rw [show Maj 0 = 0 by simp [Maj]] at ht
      refine squeeze_zero_norm' ?_ ht
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      let Vt := lam⁻¹ * ((t ^ ν * √t) * besselEigU ν γ w t)
      have ht_split : besselEigU ν γ w t * B1 t = lam / a * Vt * √t * besselJ (ν + 1) (a * t) := by
        dsimp only [Vt, B1]
        have hrp : t ^ (ν + 1) = (t ^ ν * √t) * √t := by
          rw [mul_assoc, mul_self_sqrt ht.1.le, ← rpow_add_one ht.1.ne']
        rw [hrp]; field_simp [hlam_pos.ne', ha_pos.ne']
      rw [ht_split, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (div_pos hlam_pos ha_pos), abs_of_pos (sqrt_pos.mpr ht.1)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hV_bd t ⟨ht.1, ht.2.le⟩).trans (le_max_left MV 0))
          (by positivity)) (sqrt_nonneg t)) (abs_nonneg _)
    simpa using h1.sub h2
  have hW_const : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, W x = W y := fun x hx y hy ↦ by
    have hd : ∀ t ∈ uIcc x y, HasDerivAt W 0 t := fun t ht ↦ by
      rw [uIcc] at ht
      exact hW_deriv t ⟨lt_of_lt_of_le (lt_min hx.1 hy.1) ht.1,
        lt_of_le_of_lt ht.2 (max_lt hx.2 hy.2)⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at hftc
    exact hftc.symm
  have hW_Ioo0 : ∀ r ∈ Ioo (0 : ℝ) 1, W r = 0 := fun r hr ↦
    tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx using (hW_const x hx r hr).symm))
        hW_tend0
  intro r hr
  rcases hr.2.eq_or_lt with rfl | hr1
  · have hne : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.mpr zero_le_one)
    exact tendsto_nhds_unique
      ((hW_cont_Ioc 1 ⟨zero_lt_one, le_rfl⟩).tendsto.mono_left
        (nhdsWithin_mono 1 Ioo_subset_Ioc_self))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun x hx ↦ (hW_Ioo0 x hx).symm)))
  · exact hW_Ioo0 r ⟨hr.1, hr1⟩

private lemma besselEigU_eq_smul_lyapunov {ν γ lam c : ℝ} (hν : 0 ≤ ν) (hlam_pos : 0 < lam)
    {w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (hA_cont : ContinuousOn (besselEigA ν w) (Icc (0 : ℝ) 1))
    (hU_cont_Ioc : ContinuousOn (besselEigU ν γ w) (Ioc (0 : ℝ) 1))
    (hA_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (besselEigA ν w) (lam⁻¹ * t ^ (2 * ν + 1) * besselEigU ν γ w t) t)
    (hU_deriv : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (besselEigU ν γ w) (-((r ^ (2 * ν + 1))⁻¹ * besselEigA ν w r)) r)
    (hA1_eq : besselEigA ν w 1 = c * (1 ^ (ν + 1) / (√lam)⁻¹ * besselJ (ν + 1) ((√lam)⁻¹ * 1)))
    (hU1_eq : besselEigU ν γ w 1 = c * (lam * (1 ^ (-ν) * besselJ ν ((√lam)⁻¹ * 1)))) :
    ∀ r ∈ Ioo (0 : ℝ) 1,
      besselEigU ν γ w r = c * (lam * (r ^ (-ν) * besselJ ν ((√lam)⁻¹ * r))) := fun r hr ↦ by
  set a : ℝ := (√lam)⁻¹
  let B1 : ℝ → ℝ := fun t ↦ t ^ (ν + 1) / a * besselJ (ν + 1) (a * t)
  let B2 : ℝ → ℝ := fun t ↦ lam * (t ^ (-ν) * besselJ ν (a * t))
  obtain ⟨hB1_deriv, hB2_deriv⟩ := hasDerivAt_besselWronskianPair (ν := ν) hlam_pos
  let D1 : ℝ → ℝ := fun t ↦ besselEigA ν w t - c * B1 t
  let D2 : ℝ → ℝ := fun t ↦ besselEigU ν γ w t - c * B2 t
  let E : ℝ → ℝ := fun t ↦ D1 t ^ 2 + D2 t ^ 2
  set K : ℝ := 2 * (lam⁻¹ + (r ^ (2 * ν + 1))⁻¹)
  let L : ℝ → ℝ := fun t ↦ exp (K * t) * E t
  have hL1 : L 1 = 0 := by simp [L, E, D1, D2, B1, B2, a, hA1_eq, hU1_eq]
  have hL_cont : ContinuousOn L (Icc r 1) := by
    have hD1c : ContinuousOn D1 (Icc r 1) :=
      (hA_cont.mono fun t (ht : t ∈ Icc r 1) ↦ ⟨hr.1.le.trans ht.1, ht.2⟩).sub
        (continuousOn_const.mul
          (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)).div_const a).mul
            ((continuous_besselJ (by linarith)).comp
              (continuous_const.mul continuous_id)).continuousOn))
    have hD2c : ContinuousOn D2 (Icc r 1) :=
      (hU_cont_Ioc.mono fun t (ht : t ∈ Icc r 1) ↦ ⟨hr.1.trans_le ht.1, ht.2⟩).sub
        (continuousOn_const.mul (continuousOn_const.mul
          ((continuousOn_id.rpow_const fun _ (ht : _ ∈ Icc r 1) ↦
            Or.inl (hr.1.trans_le ht.1).ne').mul
            ((continuous_besselJ hν).comp (continuous_const.mul continuous_id)).continuousOn)))
    exact ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((hD1c.pow 2).add (hD2c.pow 2))
  have hL_deriv_nonneg : ∀ t ∈ interior (Icc r 1), 0 ≤ deriv L t := by
    rw [interior_Icc]; intro t ht
    have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans ht.1, ht.2⟩
    have hD1d : HasDerivAt D1 (lam⁻¹ * t ^ (2 * ν + 1) * D2 t) t :=
      ((hA_deriv t htIoo).fun_sub ((hB1_deriv t htIoo.1).const_mul c)).congr_deriv (by ring)
    have hD2d : HasDerivAt D2 (-(t ^ (2 * ν + 1))⁻¹ * D1 t) t :=
      ((hU_deriv t htIoo).fun_sub ((hB2_deriv t htIoo.1).const_mul c)).congr_deriv (by ring)
    have hEd : HasDerivAt E
        (2 * (lam⁻¹ * t ^ (2 * ν + 1) - (t ^ (2 * ν + 1))⁻¹) * D1 t * D2 t) t :=
      (((hD1d.pow 2).fun_add (hD2d.pow 2))).congr_deriv (by ring)
    have hLd : HasDerivAt L (exp (K * t) * (K * E t +
        2 * (lam⁻¹ * t ^ (2 * ν + 1) - (t ^ (2 * ν + 1))⁻¹) * D1 t * D2 t)) t :=
      ((((hasDerivAt_id t).const_mul K).exp).fun_mul hEd).congr_deriv (by dsimp only [id]; ring)
    rw [hLd.deriv]
    have ht_pos : 0 < t := htIoo.1
    have hr_pos : 0 < r := hr.1
    have ht_le1 : t ^ (2 * ν + 1) ≤ 1 := rpow_le_one ht_pos.le htIoo.2.le (by positivity)
    have ht_inv : (t ^ (2 * ν + 1))⁻¹ ≤ (r ^ (2 * ν + 1))⁻¹ :=
      inv_anti₀ (rpow_pos_of_pos hr_pos _) (rpow_le_rpow hr_pos.le ht.1.le (by positivity))
    have hcoef : |lam⁻¹ * t ^ (2 * ν + 1) - (t ^ (2 * ν + 1))⁻¹| ≤
        lam⁻¹ + (r ^ (2 * ν + 1))⁻¹ := by
      have h1 : 0 ≤ lam⁻¹ * t ^ (2 * ν + 1) := by positivity
      have h2 : lam⁻¹ * t ^ (2 * ν + 1) ≤ lam⁻¹ :=
        mul_le_of_le_one_right (inv_nonneg.mpr hlam_pos.le) ht_le1
      have h3 : 0 ≤ (t ^ (2 * ν + 1))⁻¹ := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h2d : 2 * |D1 t| * |D2 t| ≤ E t := by
      dsimp only [E]; have := two_mul_le_add_sq |D1 t| |D2 t|; rwa [sq_abs, sq_abs] at this
    have hprod_le : |2 * (lam⁻¹ * t ^ (2 * ν + 1) - (t ^ (2 * ν + 1))⁻¹) * D1 t * D2 t| ≤
        K * E t := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
        show 2 * |lam⁻¹ * t ^ (2 * ν + 1) - (t ^ (2 * ν + 1))⁻¹| * |D1 t| * |D2 t| =
          |lam⁻¹ * t ^ (2 * ν + 1) - (t ^ (2 * ν + 1))⁻¹| * (2 * |D1 t| * |D2 t|) by ring]
      refine (mul_le_mul hcoef h2d (by positivity) (by positivity)).trans ?_
      dsimp only [K]
      nlinarith [add_nonneg (sq_nonneg (D1 t)) (sq_nonneg (D2 t)), inv_pos.mpr hlam_pos,
        inv_pos.mpr (rpow_pos_of_pos hr_pos (2 * ν + 1))]
    exact mul_nonneg (exp_pos _).le (by linarith [(abs_le.mp hprod_le).1])
  have hL_diff : DifferentiableOn ℝ L (interior (Icc r 1)) := by
    rw [interior_Icc]; intro t ht
    have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans ht.1, ht.2⟩
    exact (((differentiableAt_id.const_mul K).exp).mul
      ((((hA_deriv t htIoo).fun_sub ((hB1_deriv t htIoo.1).const_mul c)).differentiableAt.pow 2).add
        (((hU_deriv t htIoo).fun_sub
          ((hB2_deriv t htIoo.1).const_mul c)).differentiableAt.pow 2))).differentiableWithinAt
  have hLr_le : L r ≤ 0 := hL1 ▸ monotoneOn_of_deriv_nonneg (convex_Icc r 1) hL_cont hL_diff
    hL_deriv_nonneg ⟨le_rfl, hr.2.le⟩ ⟨hr.2.le, le_rfl⟩ hr.2.le
  have hEr0 : E r = 0 := le_antisymm (nonpos_of_mul_nonpos_right hLr_le (exp_pos (K * r)))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by dsimp only [E] at hEr0; linarith [sq_nonneg (D1 r)]) (sq_nonneg (D2 r))))

/-- **Eigenvector classification for `Real.besselGreenOp ν γ` (`ν ≥ 0`, `γ ≥ 0`)**: every
eigenvector `w` with nonzero eigenvalue `lam` satisfies `0 < lam` and agrees almost everywhere on
`(0, 1)` with `r ↦ c * (√r * J_ν(a * r))` for some `c ≠ 0`, where `a = (√lam)⁻¹ > 0` satisfies the
boundary relation `J_ν(a) = a * γ * J_{ν + 1}(a)`. -/
theorem exists_eq_smul_sqrt_mul_besselJ_of_hasEigenvector {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    {lam : ℝ} (hlam_ne : lam ≠ 0) {w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (heig : Module.End.HasEigenvector
      (besselGreenOp ν γ :
        Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →ₗ[ℝ]
          Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) lam w) :
    0 < lam ∧ ∃ c : ℝ, c ≠ 0 ∧
      besselJ ν (√lam)⁻¹ = (√lam)⁻¹ * γ * besselJ (ν + 1) (√lam)⁻¹ ∧
      (w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun r ↦ c * (√r * besselJ ν ((√lam)⁻¹ * r)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hw_ne : w ≠ 0 := heig.2
  obtain ⟨hA_cont, hU_cont_Ioc, ⟨Cw, _, hU_bd⟩, hAU_tendsto, hU_deriv⟩ :=
    continuousOn_and_tendsto_besselEigAU (γ := γ) hν w
  obtain ⟨hV_ae, ⟨MV, _, hV_bd⟩, hA_deriv⟩ :=
    hasDerivAt_besselEigA_and_ae_eq hν hlam_ne heig.apply_eq_smul hU_cont_Ioc hU_bd
  have hlam_pos : 0 < lam :=
    besselGreenOp_eigenvalue_pos hν hγ hlam_ne hw_ne hA_cont hU_cont_Ioc hAU_tendsto
      hA_deriv hU_deriv
  refine ⟨hlam_pos, ?_⟩
  set a : ℝ := (√lam)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (sqrt_pos.mpr hlam_pos)
  have hlam_a2 : lam * a ^ 2 = 1 := by
    dsimp only [a]; rw [inv_pow, sq_sqrt hlam_pos.le, mul_inv_cancel₀ hlam_pos.ne']
  let B1 : ℝ → ℝ := fun t ↦ t ^ (ν + 1) / a * besselJ (ν + 1) (a * t)
  let B2 : ℝ → ℝ := fun t ↦ lam * (t ^ (-ν) * besselJ ν (a * t))
  have hW_eq0 :=
    besselEigWronskian_eq_zero hν hlam_pos hA_cont hU_cont_Ioc hV_bd hA_deriv hU_deriv
  have hB12_ne : B1 1 ^ 2 + B2 1 ^ 2 ≠ 0 := fun h0 ↦ by
    have hB1_0 : B1 1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (B2 1)]) (sq_nonneg (B1 1)))
    have hB2_0 : B2 1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (B1 1)]) (sq_nonneg (B2 1)))
    dsimp only [B1, B2] at hB1_0 hB2_0
    rw [one_rpow, one_div, mul_one] at hB1_0; rw [one_rpow, one_mul, mul_one] at hB2_0
    have hJa : besselJ ν a = 0 := (mul_eq_zero.mp hB2_0).resolve_left hlam_pos.ne'
    have hJ1a : besselJ (ν + 1) a = 0 :=
      (mul_eq_zero.mp hB1_0).resolve_left (inv_ne_zero ha_pos.ne')
    exact deriv_besselJ_ne_zero_of_eq_zero (by linarith) ha_pos hJa
      (by rw [deriv_besselJ ν ha_pos, hJa, hJ1a]; ring)
  set c : ℝ := (besselEigA ν w 1 * B1 1 + besselEigU ν γ w 1 * B2 1) / (B1 1 ^ 2 + B2 1 ^ 2)
  have hW1 : besselEigA ν w 1 * B2 1 - besselEigU ν γ w 1 * B1 1 = 0 :=
    hW_eq0 1 ⟨zero_lt_one, le_rfl⟩
  have hA1_eq : besselEigA ν w 1 = c * B1 1 := by
    dsimp only [c]; field_simp [hB12_ne]; linear_combination B2 1 * hW1
  have hU1_eq : besselEigU ν γ w 1 = c * B2 1 := by
    dsimp only [c]; field_simp [hB12_ne]; linear_combination -B1 1 * hW1
  have hU_eq_cB2 :=
    besselEigU_eq_smul_lyapunov hν hlam_pos hA_cont hU_cont_Ioc hA_deriv hU_deriv hA1_eq hU1_eq
  have hae_final : (w : ℝ → ℝ) =ᵐ[μ] fun r ↦ c * (√r * besselJ ν (a * r)) := by
    filter_upwards [hV_ae, ae_restrict_mem measurableSet_Ioo] with r hrV hrm
    rw [hrV, hU_eq_cB2 r hrm, rpow_neg hrm.1.le]; dsimp only [a]
    field_simp [hlam_pos.ne', (rpow_pos_of_pos hrm.1 ν).ne']
  have hc_ne : c ≠ 0 := fun hc0 ↦ hw_ne (Lp.ext (by
    filter_upwards [hae_final, Lp.coeFn_zero ℝ 2 μ] with r hr1 hr0
    rw [hr1, hc0, zero_mul, hr0, Pi.zero_apply]))
  have hbc : besselJ ν a = a * γ * besselJ (ν + 1) a := by
    have h1 : c * B2 1 = γ * (c * B1 1) := by rw [← hU1_eq, ← hA1_eq]; simp [besselEigU]
    have h2 : B2 1 = γ * B1 1 := mul_left_cancel₀ hc_ne (by linarith)
    dsimp only [B1, B2] at h2; rw [one_rpow, one_mul, one_rpow, one_div, mul_one] at h2
    have h3 : lam * a ^ 2 * besselJ ν a = a * γ * besselJ (ν + 1) a := by
      rw [show lam * a ^ 2 * besselJ ν a = a ^ 2 * (lam * besselJ ν a) by ring, h2]
      field_simp [ha_pos.ne']
    rwa [hlam_a2, one_mul] at h3
  exact ⟨c, hc_ne, hbc, hae_final⟩

/-! ### 2. Real `L²((0, 1), dr)` Completeness for All Real Orders `ν ≥ 0` -/

/-- **Real `L²((0, 1), dr)` completeness of `Real.fourierBesselEnvelope ν`** for every real order
`ν ≥ 0`. -/
theorem orthogonal_span_fourierBesselEnvelope_real {ν : ℝ} (hν : 0 ≤ ν) :
    (Submodule.span ℝ
      (range fun k : ℕ ↦ (memLp_two_restrict_Ioo_of_continuous
        (continuous_fourierBesselEnvelope hν k)).toLp
          (fourierBesselEnvelope ν k)))ᗮ = ⊥ := by
  have hν' : -1 < ν := by linarith
  set μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  obtain ⟨s, b, lam, hb_coe, hlam_ne, hlam_eig⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (isCompactOperator_besselGreenOp ν 0) (isSymmetric_besselGreenOp ν 0)
      (ker_besselGreenOp_eq_bot hν 0)
  rw [Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  refine b.repr.injective ?_
  ext i
  rw [b.repr_apply_apply, map_zero, FunLike.coe_zero, Pi.zero_apply]
  obtain ⟨hlam_pos, c, _, hbc, hae⟩ :=
    exists_eq_smul_sqrt_mul_besselJ_of_hasEigenvector hν le_rfl (hlam_ne i) (hlam_eig i)
  set a : ℝ := (√(lam i))⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (sqrt_pos.mpr hlam_pos)
  rw [mul_zero, zero_mul] at hbc
  obtain ⟨m, hm1, hm⟩ := (besselJ_eq_zero_iff_exists_besselJOrderZero hν' ha_pos).mp hbc
  cases m with
  | zero => omega
  | succ k =>
    set ψk := (memLp_two_restrict_Ioo_of_continuous (continuous_fourierBesselEnvelope hν k)).toLp
      (fourierBesselEnvelope ν k)
    have hbi_eq : b i = (c * √(fourierBesselNormSq ν k)) • ψk := by
      rw [congr_fun hb_coe i]
      refine Lp.ext ?_
      filter_upwards [hae, Lp.coeFn_smul (c * √(fourierBesselNormSq ν k)) ψk,
        MemLp.coeFn_toLp (memLp_two_restrict_Ioo_of_continuous
          (continuous_fourierBesselEnvelope hν k))] with r hr1 hr2 hr3
      rw [hr1, hr2, Pi.smul_apply, smul_eq_mul, hr3, fourierBesselEnvelope_def,
        fourierBesselMode_def, hm]
      field_simp [(sqrt_pos.mpr (fourierBesselNormSq_pos hν' k)).ne']
    rw [hbi_eq, inner_smul_left, conj_trivial, hg ψk (Submodule.subset_span ⟨k, rfl⟩), mul_zero]

/-- **Real `L²((0, 1), dr)` completeness of `Real.diniBesselEnvelope ν`** for every positive real
order `ν > 0`. -/
theorem orthogonal_span_diniBesselEnvelope_pos_real {ν : ℝ} (hν : 0 < ν) :
    (Submodule.span ℝ
      (range fun k : ℕ ↦ (memLp_two_restrict_Ioo_of_continuous
        (continuous_diniBesselEnvelope hν.le k)).toLp
          (diniBesselEnvelope ν k)))ᗮ = ⊥ := by
  set μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  obtain ⟨s, b, lam, hb_coe, hlam_ne, hlam_eig⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (isCompactOperator_besselGreenOp ν ν⁻¹) (isSymmetric_besselGreenOp ν ν⁻¹)
      (ker_besselGreenOp_eq_bot hν.le ν⁻¹)
  rw [Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  refine b.repr.injective ?_
  ext i
  rw [b.repr_apply_apply, map_zero, FunLike.coe_zero, Pi.zero_apply]
  obtain ⟨hlam_pos, c, _, hbc, hae⟩ :=
    exists_eq_smul_sqrt_mul_besselJ_of_hasEigenvector hν.le (inv_nonneg.mpr hν.le)
      (hlam_ne i) (hlam_eig i)
  set a : ℝ := (√(lam i))⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (sqrt_pos.mpr hlam_pos)
  have hda : deriv (besselJ ν) a = 0 := by
    rw [deriv_besselJ ν ha_pos, hbc]
    field_simp [ha_pos.ne', hν.ne']; ring
  obtain ⟨k, hk⟩ := (deriv_besselJ_eq_zero_iff_exists_besselJDerivPosZero hν.le ha_pos).mp hda
  have hk_root : diniBesselOrderRoot ν k = a := by
    rw [diniBesselOrderRoot_of_pos hν, hk]
  set ψk := (memLp_two_restrict_Ioo_of_continuous (continuous_diniBesselEnvelope hν.le k)).toLp
    (diniBesselEnvelope ν k)
  have hbi_eq : b i = (c * √(diniBesselNormSq ν k)) • ψk := by
    rw [congr_fun hb_coe i]
    refine Lp.ext ?_
    filter_upwards [hae, Lp.coeFn_smul (c * √(diniBesselNormSq ν k)) ψk,
      MemLp.coeFn_toLp (memLp_two_restrict_Ioo_of_continuous
        (continuous_diniBesselEnvelope hν.le k))] with r hr1 hr2 hr3
    rw [hr1, hr2, Pi.smul_apply, smul_eq_mul, hr3, diniBesselEnvelope_def, diniBesselMode_def,
      hk_root]
    field_simp [(sqrt_pos.mpr (diniBesselNormSq_pos hν.le k)).ne']
  rw [hbi_eq, inner_smul_left, conj_trivial, hg ψk (Submodule.subset_span ⟨k, rfl⟩), mul_zero]

private lemma integral_besselJ_one_mul_primitive_eq_zero {a : ℝ} (ha_pos : 0 < a)
    {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (h0_orth : (∫ r in (0 : ℝ)..1, √r * g r) = 0)
    (hgk_orth : (∫ r in Ioo (0 : ℝ) 1, √r * besselJ 0 (a * r) * g r) = 0) :
    (∫ s in Ioo (0 : ℝ) 1,
      besselJ 1 (a * s) * (∫ r in (0 : ℝ)..s, √r * g r)) = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hg_int : Integrable g μ := (Lp.memLp g).integrable one_le_two
  have hsg_mu : Integrable (fun r ↦ √r * g r) μ := by
    simpa using integrable_rpow_mul_sqrt_mul (le_rfl : 0 ≤ (0 : ℝ)) hg_int
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, √r * g r
  let F : ℝ → ℝ → ℝ := fun r s ↦
    ({p : ℝ × ℝ | p.1 ≤ p.2}).indicator (fun p ↦ (√p.1 * g p.1) * besselJ 1 (a * p.2)) (r, s)
  have hEm : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    (isClosed_le continuous_fst continuous_snd).measurableSet
  have hJ1_cont : Continuous fun s : ℝ ↦ besselJ 1 (a * s) :=
    (continuous_besselJ zero_le_one).comp (continuous_const.mul continuous_id)
  have hF_meas : AEStronglyMeasurable (uncurry F) (μ.prod μ) :=
    (hsg_mu.aestronglyMeasurable.comp_fst.mul
      hJ1_cont.aestronglyMeasurable.comp_snd).indicator hEm
  obtain ⟨MJ1, hMJ1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hJ1_cont.continuousOn
  have hF_int : Integrable (uncurry F) (μ.prod μ) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ max MJ1 0 * ‖√p.1 * g p.1‖) (μ.prod μ) :=
      (hsg_mu.norm.const_mul (max MJ1 0)).comp_fst μ
    refine hdom.mono' hF_meas ?_
    have hae_prod : ∀ᵐ p ∂μ.prod μ, p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      dsimp only [μ]; rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hae_prod] with p hp
    dsimp only [uncurry, F]
    by_cases hpE : p.1 ≤ p.2
    · rw [indicator_of_mem hpE, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hMJ1 p.2 ⟨hp.2.1.le, hp.2.2.le⟩).trans (le_max_left MJ1 0)) (norm_nonneg _)
    · rw [indicator_of_notMem hpE, norm_zero]
      exact mul_nonneg (le_max_right MJ1 0) (norm_nonneg _)
  have hfub := MeasureTheory.integral_integral_swap hF_int
  have hrhs : (∫ s, ∫ r, F r s ∂μ ∂μ) = ∫ s, besselJ 1 (a * s) * G s ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have h1 : (∫ r in Ioo (0 : ℝ) 1, F r s) =
        ∫ r in Ioo (0 : ℝ) 1, (Iic s).indicator (fun r ↦ besselJ 1 (a * s) * (√r * g r)) r :=
      setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
        dsimp only [F]
        by_cases hrs : r ≤ s
        · rw [indicator_of_mem hrs, indicator_of_mem hrs]; ring
        · rw [indicator_of_notMem hrs, indicator_of_notMem hrs]
    have hset : Ioo (0 : ℝ) 1 ∩ Iic s = Ioc (0 : ℝ) s := by
      ext r; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt hs.2⟩, h2⟩⟩
    rw [h1, setIntegral_indicator measurableSet_Iic, hset, integral_const_mul,
      ← intervalIntegral.integral_of_le hs.1.le]
  have hlhs : (∫ r, ∫ s, F r s ∂μ ∂μ) =
      a⁻¹ * ∫ r, √r * besselJ 0 (a * r) * g r ∂μ := by
    have hJ1_ivl : ∀ r ∈ Ioo (0 : ℝ) 1,
        (∫ s in r..1, besselJ 1 (a * s)) = (besselJ 0 (a * r) - besselJ 0 a) / a :=
      fun r hr ↦ by simpa using integral_rpow_neg_mul_besselJ_add_one 0 ha_pos ⟨hr.1, hr.2.le⟩
    have hrow : (∫ r, ∫ s, F r s ∂μ ∂μ) =
        ∫ r, (√r * g r) * ((besselJ 0 (a * r) - besselJ 0 a) / a) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have h1 : (∫ s in Ioo (0 : ℝ) 1, F r s) =
          ∫ s in Ioo (0 : ℝ) 1,
            (Ici r).indicator (fun s ↦ (√r * g r) * besselJ 1 (a * s)) s :=
        setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          dsimp only [F]
          by_cases hrs : r ≤ s
          · rw [indicator_of_mem hrs, indicator_of_mem hrs]
          · rw [indicator_of_notMem hrs, indicator_of_notMem hrs]
      have heq_set : Ioo (0 : ℝ) 1 ∩ Ici r = Ico r 1 := by
        ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hr.1.trans_le h1, h2⟩, h1⟩⟩
      rw [h1, setIntegral_indicator measurableSet_Ici, heq_set, integral_Ico_eq_integral_Ioo,
        integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr.2.le, hJ1_ivl r hr]
    have hcJ0_r : Continuous fun r : ℝ ↦ √r * besselJ 0 (a * r) :=
      continuous_sqrt.mul
        ((continuous_besselJ (le_rfl : 0 ≤ (0 : ℝ))).comp (continuous_const.mul continuous_id))
    have hint_a : Integrable (fun r ↦ a⁻¹ * (√r * besselJ 0 (a * r) * g r)) μ := by
      obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hcJ0_r.continuousOn
      exact (hg_int.bdd_mul hcJ0_r.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
          hM0 r ⟨hr.1.le, hr.2.le⟩)).const_mul a⁻¹
    have hint_b : Integrable (fun r ↦ (besselJ 0 a / a) * (√r * g r)) μ := hsg_mu.const_mul _
    have hsplit_r : (fun r ↦ (√r * g r) * ((besselJ 0 (a * r) - besselJ 0 a) / a)) =
        fun r ↦ a⁻¹ * (√r * besselJ 0 (a * r) * g r) - (besselJ 0 a / a) * (√r * g r) := by
      ext r; ring
    rw [hrow, hsplit_r, integral_sub hint_a hint_b, integral_const_mul, integral_const_mul]
    have heq_0 : (∫ r, √r * g r ∂μ) = ∫ r in (0 : ℝ)..1, √r * g r := by
      dsimp only [μ]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    rw [heq_0, h0_orth, mul_zero, sub_zero]
  change (∫ s, besselJ 1 (a * s) * G s ∂μ) = 0
  rw [← hrhs, ← hfub, hlhs]
  change a⁻¹ * (∫ r in Ioo (0 : ℝ) 1, √r * besselJ 0 (a * r) * g r) = 0
  rw [hgk_orth, mul_zero]

/-- **Real `L²((0, 1), dr)` completeness of `Real.diniBesselEnvelope 0`** via the Fubini primitive
bridge from `ν = 1` Dirichlet Fourier–Bessel completeness. -/
theorem orthogonal_span_diniBesselEnvelope_zero_real :
    (Submodule.span ℝ
      (range fun k : ℕ ↦ (memLp_two_restrict_Ioo_of_continuous
        (continuous_diniBesselEnvelope (le_rfl : 0 ≤ (0 : ℝ)) k)).toLp
          (diniBesselEnvelope 0 k)))ᗮ = ⊥ := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  rw [Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  have hg_int : Integrable g μ := (Lp.memLp g).integrable one_le_two
  have hsg_mu : Integrable (fun r ↦ √r * g r) μ := by
    simpa using integrable_rpow_mul_sqrt_mul (le_rfl : 0 ≤ (0 : ℝ)) hg_int
  have hsg_int : IntervalIntegrable (fun r ↦ √r * g r) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hsg_mu
  have h0_orth : (∫ r in (0 : ℝ)..1, √r * g r) = 0 := by
    set ψ0 := (memLp_two_restrict_Ioo_of_continuous
      (continuous_diniBesselEnvelope (le_rfl : 0 ≤ (0 : ℝ)) 0)).toLp (diniBesselEnvelope 0 0)
    have h0 := hg ψ0 (Submodule.subset_span ⟨0, rfl⟩)
    rw [MeasureTheory.L2.inner_def] at h0
    have hae : (fun r ↦ inner ℝ (ψ0 r) (g r)) =ᵐ[μ] fun r ↦ √2 * (√r * g r) := by
      filter_upwards [MemLp.coeFn_toLp (memLp_two_restrict_Ioo_of_continuous
        (continuous_diniBesselEnvelope (le_rfl : 0 ≤ (0 : ℝ)) 0))] with r
        (hr : ψ0 r = diniBesselEnvelope 0 0 r)
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hr, diniBesselEnvelope_zero_zero]; ring
    rw [integral_congr_ae hae, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sqrt_pos.mpr zero_lt_two).ne'
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, √r * g r
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one] using
      (intervalIntegral.continuousOn_primitive_interval' hsg_int left_mem_uIcc)
  obtain ⟨Cg, hCg0, hCg⟩ := intervalIntegral_rpow_mul_sqrt_mul_abs_le (le_rfl : 0 ≤ (0 : ℝ)) g
  have hG_bd : ∀ s ∈ Icc (0 : ℝ) 1, |G s| ≤ Cg * s := fun s hs ↦ by
    dsimp only [G]
    rw [intervalIntegral.integral_of_le hs.1]
    refine abs_integral_le_integral_abs.trans ?_
    have heq : (∫ r in Ioc (0 : ℝ) s, |√r * g r|) =
        ∫ r in (0 : ℝ)..s, r ^ (0 : ℝ) * √r * |g r| := by
      rw [intervalIntegral.integral_of_le hs.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
        rw [rpow_zero, one_mul, abs_mul, abs_of_nonneg (sqrt_nonneg r)]
    exact heq.trans_le (by simpa using hCg s hs)
  let h : ℝ → ℝ := fun s ↦ (√s)⁻¹ * G s
  have hh_meas : AEStronglyMeasurable h μ :=
    ((ContinuousOn.inv₀ continuous_sqrt.continuousOn fun s (hs : s ∈ Ioo 0 1) ↦
      (sqrt_pos.mpr hs.1).ne').mul (hG_cont.mono Ioo_subset_Icc_self)).aestronglyMeasurable
      measurableSet_Ioo
  have hh_mem : MemLp h 2 μ := by
    refine MemLp.of_bound hh_meas Cg ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (sqrt_pos.mpr hs.1))]
    calc (√s)⁻¹ * |G s| ≤ (√s)⁻¹ * (Cg * s) :=
          mul_le_mul_of_nonneg_left (hG_bd s ⟨hs.1.le, hs.2.le⟩) (by positivity)
      _ = Cg * ((√s)⁻¹ * (√s * √s)) := by rw [mul_self_sqrt hs.1.le]; ring
      _ = Cg * √s := by rw [inv_mul_cancel_left₀ (sqrt_pos.mpr hs.1).ne']
      _ ≤ Cg := mul_le_of_le_one_right hCg0 (sqrt_le_one.mpr hs.2.le)
  set hLp := hh_mem.toLp h
  have hh_orth : hLp ∈ (Submodule.span ℝ
      (range fun k : ℕ ↦ (memLp_two_restrict_Ioo_of_continuous
        (continuous_fourierBesselEnvelope zero_le_one k)).toLp
          (fourierBesselEnvelope 1 k)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, conj_trivial, hx, mul_zero]
    | mem _ hk =>
      rcases hk with ⟨k, rfl⟩
      set a := besselJOrderZero 1 (k + 1)
      have ha_pos : 0 < a := besselJOrderZero_pos (by norm_num) (Nat.succ_pos k)
      have ha_root : diniBesselOrderRoot 0 (k + 1) = a := by
        rw [diniBesselOrderRoot_zero_succ, besselJDerivPosZero_zero_order]
      have hg_dk : (∫ r, √r * besselJ 0 (a * r) * g r ∂μ) = 0 := by
        set ψk := (memLp_two_restrict_Ioo_of_continuous
          (continuous_diniBesselEnvelope le_rfl (k + 1))).toLp (diniBesselEnvelope 0 (k + 1))
        have hk0 := hg ψk (Submodule.subset_span ⟨k + 1, rfl⟩)
        rw [MeasureTheory.L2.inner_def] at hk0
        have hae : (fun r ↦ inner ℝ (ψk r) (g r)) =ᵐ[μ]
            fun r ↦ (√(diniBesselNormSq 0 (k + 1)))⁻¹ * (√r * besselJ 0 (a * r) * g r) := by
          filter_upwards [MemLp.coeFn_toLp (memLp_two_restrict_Ioo_of_continuous
            (continuous_diniBesselEnvelope le_rfl (k + 1)))] with r hr
          simp only [RCLike.inner_apply, conj_trivial]
          rw [hr, diniBesselEnvelope_def, diniBesselMode_def, ha_root]; ring
        rw [integral_congr_ae hae, integral_const_mul] at hk0
        exact (mul_eq_zero.mp hk0).resolve_left
          (inv_ne_zero (sqrt_pos.mpr (diniBesselNormSq_pos le_rfl (k + 1))).ne')
      have hJG0 : (∫ s, besselJ 1 (a * s) * G s ∂μ) = 0 :=
        integral_besselJ_one_mul_primitive_eq_zero ha_pos h0_orth hg_dk
      set ψ1k := (memLp_two_restrict_Ioo_of_continuous
        (continuous_fourierBesselEnvelope zero_le_one k)).toLp (fourierBesselEnvelope 1 k)
      rw [MeasureTheory.L2.inner_def]
      have hae_h : (fun s ↦ inner ℝ (ψ1k s) (hLp s)) =ᵐ[μ]
          fun s ↦ (√(fourierBesselNormSq 1 k))⁻¹ * (besselJ 1 (a * s) * G s) := by
        filter_upwards [MemLp.coeFn_toLp (memLp_two_restrict_Ioo_of_continuous
          (continuous_fourierBesselEnvelope zero_le_one k)),
          MemLp.coeFn_toLp hh_mem, ae_restrict_mem measurableSet_Ioo] with s hs1 hs2 hsm
        simp only [RCLike.inner_apply, conj_trivial]
        rw [hs1, hs2, fourierBesselEnvelope_def, fourierBesselMode_def]
        dsimp only [h, a]; field_simp [(sqrt_pos.mpr hsm.1).ne']
      rw [integral_congr_ae hae_h, integral_const_mul, hJG0, mul_zero]
  have hh0 : hLp = 0 := by
    rwa [orthogonal_span_fourierBesselEnvelope_real zero_le_one, Submodule.mem_bot] at hh_orth
  have hG_ae0 : G =ᵐ[μ] 0 := by
    filter_upwards [MemLp.coeFn_toLp hh_mem, hh0 ▸ Lp.coeFn_zero ℝ 2 μ,
      ae_restrict_mem measurableSet_Ioo] with s hs1 hs0 hsm
    exact (mul_eq_zero.mp (hs1.symm.trans hs0)).resolve_left
      (inv_ne_zero (sqrt_pos.mpr hsm.1).ne')
  have hG_Icc0 : ∀ s ∈ Icc (0 : ℝ) 1, G s = 0 := by
    refine Measure.eqOn_Icc_of_ae_eq (μ := volume) zero_ne_one ?_ hG_cont continuousOn_const
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  refine Lp.ext ?_
  filter_upwards [ae_eq_zero_of_intervalIntegral_eq_zero hsg_int hG_Icc0, Lp.coeFn_zero ℝ 2 μ,
    ae_restrict_mem measurableSet_Ioo] with r hr0 hz hrm
  rw [hz, Pi.zero_apply]; exact (mul_eq_zero.mp hr0).resolve_left (sqrt_pos.mpr hrm.1).ne'

/-- **Unified real `L²((0, 1), dr)` completeness of `Real.diniBesselEnvelope ν`** (`ν ≥ 0`). -/
theorem orthogonal_span_diniBesselEnvelope_real {ν : ℝ} (hν : 0 ≤ ν) :
    (Submodule.span ℝ (range fun k : ℕ ↦ (memLp_two_restrict_Ioo_of_continuous
      (continuous_diniBesselEnvelope hν k)).toLp (diniBesselEnvelope ν k)))ᗮ = ⊥ :=
  hν.eq_or_lt.elim (fun h ↦ h ▸ orthogonal_span_diniBesselEnvelope_zero_real)
    orthogonal_span_diniBesselEnvelope_pos_real

end Real

end
