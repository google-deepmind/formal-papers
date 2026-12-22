/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DeBrangesRovnyak.ExtremeSymbol
public import PaperLib.Analysis.Complex.DiskSpace.TaylorSobolev

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Smirnov Class $N^+(\mathbb{D})$ and the Smirnov Maximum Principle

Formalizes the Smirnov class $N^+(\mathbb{D})$ on `Metric.ball (0 : ℂ) 1` over
`Complex.HInftyBanachAlg` and `Complex.IsOuterElement`, its algebra closure, embeddings of
$H^\infty(\mathbb{D})$, $H^2(\mathbb{D})$, $(1 - z)^s$, and $\log(1 - z)$, radial boundary limits,
the Poisson--log pointwise upper bound and outer Poisson representation, the Smirnov Maximum
Principle $N^+ \cap L^p(\mathbb{T}) \subset H^p(\mathbb{D})$ ($0 < p \le \infty$) with Fatou's
isometric converse, and outer-quotient boundedness, all under standard Lean axioms.

## Main declarations

- Outer closure and Smirnov class $N^+$: `Complex.IsOuterElement.mul`,
  `Complex.IsOuterElement.smul_circle`, `Complex.IsOuterElement.evalHInftyDisc_ne_zero`,
  `Complex.isOuterElement_one_sub_smul_hInftyCoord`, `Complex.IsDiskSmirnov`,
  `Complex.IsDiskSmirnov.of_hInfty`, `Complex.IsDiskSmirnov.of_hardySpace`,
  `Complex.IsDiskSmirnov.memDiskHardySpace_two`, `Complex.isDiskSmirnov_one_sub_cpow`,
  `Complex.isDiskSmirnov_log_one_sub`.
- Radial limits, Poisson--log bounds, and Smirnov Maximum Principle:
  `Complex.smirnovBoundaryValue`, `Complex.IsDiskSmirnov.aestronglyMeasurable_smirnovBoundaryValue`,
  `Complex.IsDiskSmirnov.ae_tendsto_smirnovBoundaryValue`,
  `Complex.IsDiskSmirnov.smirnovBoundaryValue_eq_div`, `Complex.IsDiskSmirnov.ae_ne_zero`,
  `Complex.IsOuterElement.norm_evalHInftyDisc_eq_exp`,
  `Complex.IsDiskSmirnov.norm_apply_le_exp_integral_poissonKernel_log`,
  `Complex.IsDiskSmirnov.norm_apply_le_of_ae_norm_smirnovBoundaryValue_le`,
  `Complex.IsDiskSmirnov.isBoundedHolomorphicOn_of_ae_norm_le`,
  `Complex.IsOuterElement.div_of_ae_norm_le`,
  `Complex.IsDiskSmirnov.memDiskHardySpace_of_integrable_rpow`,
  `Complex.IsDiskSmirnov.memDiskHardySpace_one_of_integrable`,
  `Complex.IsDiskSmirnov.integrable_rpow_smirnovBoundaryValue_of_memDiskHardySpace`,
  `Complex.IsDiskSmirnov.memDiskHardySpace_iff_integrable_rpow`.

## References

* Thomas Ransford, *On the coefficient formula for de Branges-Rovnyak norms*, arXiv:2605.30114
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### Private circle, Poisson-kernel, and Herglotz helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private lemma continuous_toC : Continuous toC :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

private lemma continuous_integrable {E : Type*} [NormedAddCommGroup E] {f : UnitAddCircle → E}
    (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma mul_toCircle_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : UnitAddCircle) :
    (r : ℂ) * toC t ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0]
  exact hr1

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_nonneg (n : ℕ) : 0 ≤ radialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeq]; linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma tendsto_radialSeq_nhdsLT : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeq
    (Eventually.of_forall radialSeq_lt_one)

private lemma volume_singleton_unitAddCircle (t : UnitAddCircle) :
    volume ({t} : Set UnitAddCircle) = 0 := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [← AddCircle.volume_preimage_coe_eq_zero_iff]
  refine measure_mono_null (s := (((↑) : ℝ → UnitAddCircle) ⁻¹' {(x₀ : UnitAddCircle)}))
    (t := Set.range fun n : ℤ ↦ x₀ - (n : ℝ)) (fun x hx ↦ ?_)
    ((Set.countable_range _).measure_zero volume)
  rw [Set.mem_preimage, Set.mem_singleton_iff, QuotientAddGroup.eq,
    AddSubgroup.mem_zmultiples_iff] at hx
  rcases hx with ⟨n, hn⟩; refine ⟨n, ?_⟩
  have h1 : (n : ℝ) = -x + x₀ := by simpa [zsmul_eq_mul] using hn
  linarith

private lemma integral_poissonKernel_unit {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) = 1 := by
  rw [haar_vol]
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 w) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at h
  rw [h]; exact TauCeti.circleAverage_poissonKernel (by simpa using hw)

private lemma poissonKernel_unit_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) (s : UnitAddCircle) :
    0 ≤ poissonKernel 0 w (toC s) :=
  TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using hw)

private lemma continuous_poissonKernel_unit {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Continuous (fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s)) :=
  (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
    (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
    continuous_toC fun _ ↦ by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]

private lemma integrable_poissonKernel_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : UnitAddCircle → E} (hg : Integrable g volume) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Integrable (fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s) • g s) volume := by
  have hK := continuous_poissonKernel_unit hw
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact (hg.norm.const_mul MK).mono' (hK.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))

private lemma pk_symm_unit (r : ℝ) (t s : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * toC t) (toC s) = poissonKernel 0 ((r : ℂ) * toC s) (toC t) := by
  simp only [poissonKernel_def, sub_zero, norm_mul, Circle.norm_coe, mul_one]; congr 2
  have hfac (a b : Circle) :
      (a : ℂ) - (r : ℂ) * (b : ℂ) = (b : ℂ) * ((a : ℂ) * starRingEnd ℂ (b : ℂ) - (r : ℂ)) := by
    have hb : (b : ℂ) * starRingEnd ℂ (b : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]; norm_num
    linear_combination -(a : ℂ) * hb
  rw [hfac (AddCircle.toCircle s) (AddCircle.toCircle t),
    hfac (AddCircle.toCircle t) (AddCircle.toCircle s),
    norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul,
    ← Complex.norm_conj ((toC s) * starRingEnd ℂ (toC t) - (r : ℂ)), map_sub, map_mul,
    Complex.conj_ofReal, starRingEnd_self_apply, mul_comm]

private noncomputable def poissonIntegralUnit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : UnitAddCircle → E) (r : ℝ) (t : UnitAddCircle) : E :=
  ∫ s : UnitAddCircle, poissonKernel 0 ((r : ℂ) * toC t) (toC s) • g s

private lemma poissonKernel_unit_le {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (t s : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * toC t) (toC s) ≤ 2 * (1 - r) / ((1 - r) ^ 2 + dist s t ^ 2) := by
  set h : ℝ := 1 - r; have hh_pos : 0 < h := sub_pos.mpr hr1; have hr_pos : 0 < r := by linarith
  have hnum : ‖toC s - 0‖ ^ 2 - ‖(r : ℂ) * toC t - 0‖ ^ 2 = (1 + r) * h := by
    rw [sub_zero, sub_zero, Circle.norm_coe, one_pow, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg hr_pos.le]; dsimp [h]; ring
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (s - t); set v : ℝ := u - round u
  have hv_coe : (v : UnitAddCircle) = s - t := by
    rw [← hu]; change ((u - (round u : ℝ) : ℝ) : UnitAddCircle) = (u : UnitAddCircle)
    rw [QuotientAddGroup.mk_sub, show ((round u : ℝ) : UnitAddCircle) = 0 by
      rw [show (round u : ℝ) = round u • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, smul_zero], sub_zero]
  have hv_abs : |v| = dist s t := by rw [dist_eq_norm, ← hu, AddCircle.norm_eq]; simp [v]
  have hsin_ge : 2 * |v| ≤ |Real.sin (Real.pi * v)| := by
    have h1 := Real.mul_le_sin (x := Real.pi * |v|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_sub_round u])
    rw [show 2 / Real.pi * (Real.pi * |v|) = 2 * |v| by field_simp [Real.pi_ne_zero]] at h1
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at h1 ⊢; exact h1.trans (le_abs_self _)
    · rw [abs_of_neg hv0] at h1 ⊢
      rw [show Real.pi * -v = -(Real.pi * v) by ring, Real.sin_neg] at h1
      linarith [neg_le_abs (Real.sin (Real.pi * v))]
  have hden_eq : ‖toC s - 0 - ((r : ℂ) * toC t - 0)‖ ^ 2 =
      h ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2 := by
    rw [sub_zero, sub_zero, show toC s - (r : ℂ) * toC t = toC t * (toC (s - t) - (r : ℂ)) by
      rw [mul_sub, ← Circle.coe_mul, ← AddCircle.toCircle_add, add_sub_cancel, mul_comm (toC t)],
      norm_mul, Circle.norm_coe, one_mul, ← hv_coe]
    dsimp only [toC]
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have h2 := Real.cos_two_mul' (Real.pi * v)
    rw [show 2 * (Real.pi * v) = 2 * Real.pi * v by ring] at h2
    dsimp [h]; nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * v),
      Real.cos_sq_add_sin_sq (Real.pi * v), h2]
  have hsq : 4 * dist s t ^ 2 ≤ Real.sin (Real.pi * v) ^ 2 := by
    rw [← hv_abs, ← sq_abs (Real.sin (Real.pi * v))]; nlinarith [hsin_ge, abs_nonneg v]
  rw [poissonKernel_def, hnum, hden_eq]
  exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)

private lemma setIntegral_closedBall_dyadic_decomp {φ : UnitAddCircle → ℝ}
    (hφ : Integrable φ volume) (t : UnitAddCircle) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    ∫ s in closedBall t ((2 : ℝ) ^ (N + 1) * h), φ s = (∫ s in closedBall t h, φ s) +
      ∑ k ∈ Finset.range (N + 1),
        ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), φ s := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, one_mul, pow_one, ← setIntegral_union
      disjoint_sdiff_self_right (measurableSet_closedBall.diff measurableSet_closedBall)
      hφ.integrableOn hφ.integrableOn,
      union_sdiff_cancel (closedBall_subset_closedBall (by linarith))]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← setIntegral_union disjoint_sdiff_self_right
      (measurableSet_closedBall.diff measurableSet_closedBall) hφ.integrableOn hφ.integrableOn,
      union_sdiff_cancel (closedBall_subset_closedBall (by
        rw [pow_succ (2 : ℝ) (n + 1)]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1)]))]

private lemma tendsto_poissonIntegralUnit_of_lebesgue {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : UnitAddCircle → E} (hg : Integrable g volume)
    {t : UnitAddCircle}
    (hleb : Tendsto (fun δ : ℝ ↦ ⨍ s in closedBall t δ, ‖g s - g t‖ ∂volume) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ poissonIntegralUnit g r t) (𝓝[<] (1 : ℝ)) (𝓝 (g t)) := by
  let φ : UnitAddCircle → ℝ := fun s ↦ ‖g s - g t‖
  have hφ_int : Integrable φ volume := (hg.sub (integrable_const (g t))).norm
  have hφ_nn : ∀ s, 0 ≤ φ s := fun _ ↦ norm_nonneg _
  rw [Metric.tendsto_nhds]; intro ε₀ hε₀; set ε : ℝ := ε₀ / 22; have hε : 0 < ε := by positivity
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.mem_nhdsWithin_iff.mp (hleb.eventually (gt_mem_nhds hε))
  set η : ℝ := min (1 / 4) (η₀ / 3); have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hball_le : ∀ {δ : ℝ}, 0 < δ → δ ≤ 2 * η → ∫ s in closedBall t δ, φ s ≤ 2 * δ * ε := by
    intro δ hδ_pos hδ_le
    have havg : ⨍ s in closedBall t δ, φ s ∂volume < ε := hη₀ ⟨by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hδ_pos]
      linarith [min_le_right (1 / 4 : ℝ) (η₀ / 3)], hδ_pos⟩
    rw [setAverage_eq, smul_eq_mul, Measure.real, AddCircle.volume_closedBall,
      min_eq_right (by linarith [min_le_left (1 / 4 : ℝ) (η₀ / 3)] : 2 * δ ≤ 1),
      ENNReal.toReal_ofReal (by positivity), inv_mul_lt_iff₀ (by positivity)] at havg; linarith
  set Iφ : ℝ := ∫ s, φ s; have hIφ_nn : 0 ≤ Iφ := integral_nonneg hφ_nn
  set h_max : ℝ := min (1 / 2) (min η (ε * η ^ 2 / (2 * (Iφ + 1))))
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1
    (lt_min (by norm_num) (lt_min hη_pos (by positivity)) : 0 < h_max))] with r ⟨_, hr_hi⟩
  set h : ℝ := 1 - r; have hh_pos : 0 < h := sub_pos.mpr hr_hi
  have hh_lt : h < h_max := by dsimp [h]; linarith
  have hr_half : 1 / 2 ≤ r := by linarith [hh_lt.trans_le (min_le_left _ _)]
  have hh_lt_η : h < η := hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_tail : 2 * h / η ^ 2 * Iφ ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Iφ + 1))).mp
      (hh_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (mul_le_mul_of_nonneg_left (show Iφ ≤ Iφ + 1 by linarith) (by positivity)).trans
      (by rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hη_pos 2)]; linarith)
  let w : ℂ := (r : ℂ) * toC t
  have hw_ball : w ∈ ball (0 : ℂ) 1 := mul_toCircle_mem_ball (by linarith) hr_hi t
  let K : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 w (toC s)
  have hK_nn : ∀ s, 0 ≤ K s := poissonKernel_unit_nonneg (mem_ball_zero_iff.mp hw_ball).le
  have hK_le : ∀ s, K s ≤ 2 * h / (h ^ 2 + dist s t ^ 2) := poissonKernel_unit_le hr_half hr_hi t
  have hKφ_int : Integrable (fun s ↦ K s * φ s) volume :=
    integrable_poissonKernel_smul hφ_int hw_ball
  have hpart_le : ∀ (S : Set UnitAddCircle) (c : ℝ), MeasurableSet S → (∀ s ∈ S, K s ≤ c) →
      ∫ s in S, K s * φ s ≤ c * ∫ s in S, φ s := fun S c hS hKc ↦ by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hKφ_int.integrableOn (hφ_int.const_mul _).integrableOn hS
      fun s hs ↦ mul_le_mul_of_nonneg_right (hKc s hs) (hφ_nn s)
  have hdist_le : dist (poissonIntegralUnit g r t) (g t) ≤ ∫ s, K s * φ s := by
    rw [dist_eq_norm, poissonIntegralUnit]
    have hgt_eq : g t = ∫ s, K s • g t := by
      rw [integral_smul_const, integral_poissonKernel_unit hw_ball, one_smul]
    conv_lhs => rw [hgt_eq, ← integral_sub (integrable_poissonKernel_smul hg hw_ball)
      (integrable_poissonKernel_smul (integrable_const (g t)) hw_ball)]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall ?_))
    intro s; change ‖K s • g s - K s • g t‖ = K s * φ s
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hK_nn s)]
  have hex_nat : ∃ n : ℕ, η ≤ (2 : ℝ) ^ n * h := by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2)).eventually (eventually_ge_atTop (η / h))).exists
    exact ⟨n, (div_le_iff₀ hh_pos).mp hn⟩
  classical
  let m : ℕ := Nat.find hex_nat; have hm_ge : η ≤ (2 : ℝ) ^ m * h := Nat.find_spec hex_nat
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun hm0 ↦ by
    rw [hm0, pow_zero, one_mul] at hm_ge; linarith
  have hm_ge' : η ≤ (2 : ℝ) ^ (N + 1) * h := by simpa [hN] using hm_ge
  have hN1_le : (2 : ℝ) ^ (N + 1) * h ≤ 2 * η := by
    have := not_le.mp (Nat.find_min hex_nat (show N < m by rw [hN]; exact Nat.lt_succ_self N))
    rw [pow_succ']; linarith
  have hB0 : ∫ s in closedBall t h, K s * φ s ≤ 4 * ε :=
    (hpart_le _ (2 / h) measurableSet_closedBall fun s _ ↦ (hK_le s).trans (by
      rw [div_le_div_iff₀ (by positivity) hh_pos]; nlinarith [sq_nonneg (dist s t)])).trans <|
      (mul_le_mul_of_nonneg_left (hball_le hh_pos (by linarith)) (by positivity)).trans_eq
        (by field_simp [hh_pos.ne']; ring)
  have hAk : ∀ k ∈ Finset.range (N + 1),
      ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), K s * φ s ≤
        8 * (1 / 2 : ℝ) ^ k * ε := fun k hk ↦ by
    have hp : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num)
      (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have h1 := hpart_le (closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h))
      (2 * h / ((2 : ℝ) ^ k * h) ^ 2) (measurableSet_closedBall.diff measurableSet_closedBall)
      fun s hs ↦ (hK_le s).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have hgt : (2 : ℝ) ^ k * h < dist s t := not_le.mp (by simpa using hs.2)
        have : (0 : ℝ) < (2 : ℝ) ^ k * h := by positivity
        nlinarith [sq_nonneg h]))
    have h2 : ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), φ s ≤
        2 * ((2 : ℝ) ^ (k + 1) * h) * ε :=
      (setIntegral_mono_set hφ_int.integrableOn (Eventually.of_forall hφ_nn)
        sdiff_subset.eventuallySubset).trans (hball_le (by positivity) (by nlinarith))
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    rw [pow_succ', mul_pow, one_div, inv_pow]
    field_simp [hh_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']; ring
  have hsum_le : ∑ k ∈ Finset.range (N + 1),
      ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), K s * φ s ≤
      16 * ε := by
    refine (Finset.sum_le_sum hAk).trans ?_
    rw [show ∑ k ∈ Finset.range (N + 1), 8 * (1 / 2 : ℝ) ^ k * ε =
      (8 * ε) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hgeom : ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num), show ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) =
        2 * (1 - (1 / 2 : ℝ) ^ (N + 1)) by ring]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N + 1)]
    nlinarith
  have hTail : ∫ s in (closedBall t ((2 : ℝ) ^ (N + 1) * h))ᶜ, K s * φ s ≤ ε :=
    (hpart_le _ (2 * h / η ^ 2) measurableSet_closedBall.compl fun s hs ↦
      (hK_le s).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have hgt : η < dist s t := hm_ge'.trans_lt (not_le.mp (by simpa using hs))
        nlinarith [sq_nonneg h]))).trans <|
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral hφ_int (Eventually.of_forall hφ_nn))
        (by positivity)).trans hh_tail
  rw [← integral_add_compl measurableSet_closedBall hKφ_int,
    setIntegral_closedBall_dyadic_decomp hKφ_int t hh_pos.le N] at hdist_le
  dsimp [ε] at hB0 hsum_le hTail hdist_le; linarith

private theorem ae_tendsto_poissonIntegralUnit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : UnitAddCircle → E} (hg : Integrable g volume) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun r : ℝ ↦ poissonIntegralUnit g r t) (𝓝[<] (1 : ℝ)) (𝓝 (g t)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure UnitAddCircle)) hg.locallyIntegrable 1] with t ht
  exact tendsto_poissonIntegralUnit_of_lebesgue hg
    (ht (fun _ : ℝ ↦ t) id tendsto_id (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
      mem_closedBall_self (by simp only [id_eq, one_mul]; exact le_of_lt hδ)))

private noncomputable def herglotzIntegralUnit (u : UnitAddCircle → ℝ) (w : ℂ) : ℂ :=
  ∫ s : UnitAddCircle, ((toC s + w) / (toC s - w)) * (u s : ℂ)

private lemma toC_sub_ne_zero {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (s : UnitAddCircle) :
    toC s - w ≠ 0 := by
  intro h; have h1 : toC s = w := sub_eq_zero.mp h
  have hnorm := congrArg Norm.norm h1; rw [Circle.norm_coe] at hnorm
  linarith [mem_ball_zero_iff.mp hw]

private lemma integrable_herglotzIntegrand {u : UnitAddCircle → ℝ} (hu : Integrable u volume)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Integrable (fun s : UnitAddCircle ↦ ((toC s + w) / (toC s - w)) * (u s : ℂ)) volume := by
  have hc : Continuous (fun s : UnitAddCircle ↦ (toC s + w) / (toC s - w)) :=
    (continuous_toC.add continuous_const).div (continuous_toC.sub continuous_const)
      (toC_sub_ne_zero hw)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (hu.norm.const_mul M).mono'
    (hc.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable))
    (Eventually.of_forall fun s ↦ by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hM s (mem_univ s)) (norm_nonneg _))

private lemma herglotzIntegralUnit_zero (u : UnitAddCircle → ℝ) :
    herglotzIntegralUnit u 0 = ((∫ s : UnitAddCircle, u s : ℝ) : ℂ) := by
  dsimp only [herglotzIntegralUnit]
  simp_rw [add_zero, sub_zero, show ∀ s : UnitAddCircle, toC s / toC s = 1 from fun s ↦
    div_self (norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; exact one_ne_zero)), one_mul]
  exact integral_ofReal

private lemma herglotzIntegralUnit_neg (u : UnitAddCircle → ℝ) (w : ℂ) :
    herglotzIntegralUnit (-u) w = -herglotzIntegralUnit u w := by
  dsimp only [herglotzIntegralUnit]; rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Pi.neg_apply])

private lemma re_herglotzIntegralUnit {u : UnitAddCircle → ℝ} (hu : Integrable u volume)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (herglotzIntegralUnit u w).re =
      ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * u s := by
  dsimp only [herglotzIntegralUnit]
  rw [← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_herglotzIntegrand hu hw)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  change (((toC s + w) / (toC s - w)) * (u s : ℂ)).re = _
  rw [mul_comm, Complex.re_ofReal_mul, mul_comm, poissonKernel_eq_re_herglotzRieszKernel]
  simp [herglotzRieszKernel_def]

private lemma differentiableOn_herglotzIntegralUnit {u : UnitAddCircle → ℝ}
    (hu : Integrable u volume) :
    DifferentiableOn ℂ (herglotzIntegralUnit u) (ball (0 : ℂ) 1) := by
  intro w₀ hw₀; set ε : ℝ := (1 - ‖w₀‖) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith [mem_ball_zero_iff.mp hw₀]
  have hball : ball w₀ ε ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' w w₀, mem_ball_iff_norm.mp hw, hε_def]
  let F : ℂ → UnitAddCircle → ℂ := fun w s ↦ ((toC s + w) / (toC s - w)) * (u s : ℂ)
  let F' : ℂ → UnitAddCircle → ℂ := fun w s ↦ (2 * toC s / (toC s - w) ^ 2) * (u s : ℂ)
  have hF' : AEStronglyMeasurable (F' w₀) volume :=
    (((continuous_const.mul continuous_toC).div ((continuous_toC.sub continuous_const).pow 2)
      fun s ↦ pow_ne_zero 2 (toC_sub_ne_zero hw₀ s)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun s ↦ (2 / ε ^ 2) * ‖u s‖) (ball_mem_nhds w₀ hε)
    (by filter_upwards [ball_mem_nhds w₀ hε] with w hw
        exact (integrable_herglotzIntegrand hu (hball hw)).aestronglyMeasurable)
    (integrable_herglotzIntegrand hu hw₀) hF'
    (Eventually.of_forall fun s w hw ↦ by
      dsimp only [F']
      rw [norm_mul, norm_div, norm_mul, norm_pow, Circle.norm_coe, Complex.norm_ofNat, mul_one,
        Complex.norm_real]
      gcongr
      have h1 := mem_ball_iff_norm.mp hw; have h2 := norm_sub_norm_le (toC s) w
      have h3 := norm_le_norm_add_norm_sub' w w₀; rw [Circle.norm_coe] at h2; linarith [hε_def])
    (hu.norm.const_mul (2 / ε ^ 2))
    (Eventually.of_forall fun s w hw ↦
      ((((hasDerivAt_id' w).const_add (toC s)).div
        ((hasDerivAt_id' w).const_sub (toC s))
        (toC_sub_ne_zero (hball hw) s)).mul_const (u s : ℂ)).congr_deriv (by ring))
    ).2.differentiableAt.differentiableWithinAt

private lemma ae_tendsto_re_herglotzIntegralUnit {u : UnitAddCircle → ℝ}
    (hu : Integrable u volume) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun r : ℝ ↦ (herglotzIntegralUnit u ((r : ℂ) * toC t)).re)
        (𝓝[<] (1 : ℝ)) (𝓝 (u t)) := by
  filter_upwards [ae_tendsto_poissonIntegralUnit hu] with t ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  rw [re_herglotzIntegralUnit hu (mul_toCircle_mem_ball hr0.le hr1 t), poissonIntegralUnit]
  simp_rw [smul_eq_mul]

private lemma re_herglotzIntegralUnit_le {u : UnitAddCircle → ℝ} (hu : Integrable u volume)
    {M : ℝ} (hM : ∀ᵐ s : UnitAddCircle ∂volume, u s ≤ M) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (herglotzIntegralUnit u w).re ≤ M := by
  rw [re_herglotzIntegralUnit hu hw]
  refine (integral_mono_ae (integrable_poissonKernel_smul hu hw)
    ((continuous_integrable (continuous_poissonKernel_unit hw)).mul_const M)
    (hM.mono fun s hs ↦ mul_le_mul_of_nonneg_left hs
      (poissonKernel_unit_nonneg (mem_ball_zero_iff.mp hw).le s))).trans_eq ?_
  rw [integral_mul_const, integral_poissonKernel_unit hw, one_mul]

private lemma exists_expHerglotzHInfty {u : UnitAddCircle → ℝ} (hu : Integrable u volume)
    {M : ℝ} (hM : ∀ᵐ s : UnitAddCircle ∂volume, u s ≤ M) :
    ∃ v : HInftyBanachAlg (ball (0 : ℂ) 1),
      (∀ z : ball (0 : ℂ) 1, v.val z = Complex.exp (herglotzIntegralUnit u z.val)) ∧
      ‖v‖ ≤ Real.exp M ∧
      (∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue v t‖ = Real.exp (u t)) := by
  have hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖Complex.exp (herglotzIntegralUnit u w)‖ ≤ Real.exp M :=
    fun w hw ↦ by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (re_herglotzIntegralUnit_le hu hM hw)
  have hhol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
      (fun w ↦ Complex.exp (herglotzIntegralUnit u w)) := isBoundedHolomorphicOn_iff.mpr
    ⟨(differentiableOn_herglotzIntegralUnit hu).cexp, Real.exp M, (Real.exp_pos M).le, hbound⟩
  let v : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hhol
  have hv_eval : ∀ z : ball (0 : ℂ) 1, v.val z = Complex.exp (herglotzIntegralUnit u z.val) :=
    fun z ↦ coe_toHInftyBanachAlg_apply hhol z
  have hv_bd : ∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue v t‖ = Real.exp (u t) := by
    filter_upwards [fatouRadialLimitProperty v, ae_tendsto_re_herglotzIntegralUnit hu]
      with t ⟨_, hL⟩ hH
    have hlim1 : Tendsto (fun r : ℝ ↦
        ‖bcfZeroExtend v.val ((r : ℂ) * toC t)‖) (𝓝[<] (1 : ℝ)) (𝓝 ‖radialBoundaryValue v t‖) := by
      rw [hL.radialBoundaryValue_eq]; exact tendsto_norm.comp (hasRadialBoundaryLimitAt_iff.mp hL)
    refine tendsto_nhds_unique hlim1 ((Real.continuous_exp.continuousAt.tendsto.comp hH).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hw := mul_toCircle_mem_ball hr0.le hr1 t
    simp only [Function.comp_def, bcfZeroExtend_of_mem v.val hw, hv_eval ⟨_, hw⟩, Complex.norm_exp]
  exact ⟨v, hv_eval, (BoundedContinuousFunction.norm_le (Real.exp_pos M).le).mpr fun z ↦ by
    change ‖v.val z‖ ≤ Real.exp M; rw [hv_eval z]; exact hbound z.val z.property, hv_bd⟩

private lemma ae_ne_zero_and_integrable_log_of_ne_zero
    {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg : g ≠ 0) :
    (∀ᵐ t : UnitAddCircle ∂volume, radialBoundaryValue g t ≠ 0) ∧
      Integrable (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue g t‖) volume := by
  obtain ⟨C, v, hC_in, hv_out, hfac⟩ := exists_inner_outer_mul_eq hg
  have hae_norm : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖radialBoundaryValue g t‖ = ‖radialBoundaryValue v t‖ := by
    filter_upwards [hC_in.2, fatouRadialLimitProperty v] with t ⟨LC, hLC, hnC⟩ ⟨LV, hLV⟩
    have hmul := hLC.mul hLV; rw [← hfac] at hmul
    rw [hmul.radialBoundaryValue_eq, norm_mul, hnC, one_mul, hLV.radialBoundaryValue_eq]
  refine ⟨(hae_norm.and hv_out.2.2.1).mono fun t ⟨hn, hne⟩ ↦
    norm_ne_zero_iff.mp (hn.trans_ne (norm_ne_zero_iff.mpr hne)),
    hv_out.2.2.2.1.congr (hae_norm.mono fun _ ht ↦ (congrArg Real.log ht).symm)⟩

private lemma norm_le_exp_re_herglotzIntegralUnit {g : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hg : g ≠ 0) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖evalHInftyDisc g w‖ ≤
      Real.exp (herglotzIntegralUnit (fun t ↦ Real.log ‖radialBoundaryValue g t‖) w).re := by
  obtain ⟨hg_nz, hu⟩ := ae_ne_zero_and_integrable_log_of_ne_zero hg
  let u : UnitAddCircle → ℝ := fun t ↦ Real.log ‖radialBoundaryValue g t‖
  set M : ℝ := max 1 ‖g‖; have hM1 : 1 ≤ M := le_max_left _ _
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let un : ℕ → UnitAddCircle → ℝ := fun n t ↦ Real.log (max ‖radialBoundaryValue g t‖ (ε n))
  have hun_int : ∀ n, Integrable (un n) volume := fun n ↦ by
    have hε0 : 0 < ε n := inv_pos.mpr (by positivity)
    refine (integrable_const (max |Real.log (ε n)| |Real.log M|)).mono'
      ((Real.measurable_log.comp_aemeasurable
        ((integrable_radialBoundaryValue g).aestronglyMeasurable.norm.aemeasurable.max
          aemeasurable_const)).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
    have hhi : max ‖radialBoundaryValue g t‖ (ε n) ≤ M := max_le
      ((norm_radialBoundaryValue_le_norm g t).trans (le_max_right _ _))
      ((inv_le_one_of_one_le₀ (by linarith)).trans hM1)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans
        ((neg_abs_le _).trans (Real.log_le_log hε0 (le_max_right _ _))),
      (Real.log_le_log (hε0.trans_le (le_max_right _ _)) hhi).trans
        ((le_abs_self _).trans (le_max_right _ _))⟩
  have hstep : ∀ n,
      ‖evalHInftyDisc g w‖ ≤ Real.exp (herglotzIntegralUnit (un n) w).re := fun n ↦ by
    have hε0 : 0 < ε n := inv_pos.mpr (by positivity)
    obtain ⟨Fn, hFn_eval, _, hFn_bd⟩ := exists_expHerglotzHInfty (hun_int n).neg
      (M := -Real.log (ε n)) (Eventually.of_forall fun _ ↦
        neg_le_neg (Real.log_le_log hε0 (le_max_right _ _)))
    have hprod_le1 : ‖g * Fn‖ ≤ 1 := norm_hInfty_le_of_ae_norm_radialBoundaryValue_le zero_le_one <|
      by filter_upwards [fatouRadialLimitProperty g, fatouRadialLimitProperty Fn, hFn_bd]
          with t ⟨_, hLg⟩ ⟨_, hLF⟩ hF_eq
         rw [(hLg.mul hLF).radialBoundaryValue_eq, norm_mul, ← hLg.radialBoundaryValue_eq,
           ← hLF.radialBoundaryValue_eq, hF_eq, Pi.neg_apply, Real.exp_neg,
           Real.exp_log (hε0.trans_le (le_max_right _ _))]
         exact (mul_inv_le_iff₀ (hε0.trans_le (le_max_right _ _))).mpr
           (by rw [one_mul]; exact le_max_left _ _)
    have hval := (norm_evalHInftyDisc_le (g * Fn) w).trans hprod_le1
    rw [evalHInftyDisc_mul_of_mem g Fn hw, norm_mul, evalHInftyDisc_def Fn w,
      bcfZeroExtend_of_mem Fn.val hw, hFn_eval ⟨w, hw⟩, herglotzIntegralUnit_neg, Complex.norm_exp,
      Complex.neg_re, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul] at hval
    exact hval
  have hK_cont := continuous_poissonKernel_unit hw
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hdct : Tendsto (fun n ↦ (herglotzIntegralUnit (un n) w).re) atTop
      (𝓝 (herglotzIntegralUnit u w).re) := by
    have hun_re : (fun n ↦ (herglotzIntegralUnit (un n) w).re) =
        fun n ↦ ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * un n s :=
      funext fun n ↦ re_herglotzIntegralUnit (hun_int n) hw
    rw [hun_re, re_herglotzIntegralUnit hu hw]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ MK * (|u s| + |Real.log M|))
      (fun n ↦ hK_cont.aestronglyMeasurable.mul (hun_int n).aestronglyMeasurable)
      ((hu.norm.add (integrable_const |Real.log M|)).const_mul MK) (fun n ↦ ?_) ?_
    · filter_upwards [hg_nz] with s hs
      have h1 : u s ≤ un n s := Real.log_le_log (norm_pos_iff.mpr hs) (le_max_left _ _)
      have h2 : un n s ≤ Real.log M :=
        Real.log_le_log ((norm_pos_iff.mpr hs).trans_le (le_max_left _ _))
          (max_le ((norm_radialBoundaryValue_le_norm g s).trans (le_max_right _ _))
            ((inv_le_one_of_one_le₀ (by linarith)).trans hM1))
      rw [norm_mul, Real.norm_eq_abs (un n s)]
      exact mul_le_mul (hMK s (mem_univ s)) (abs_le.mpr
        ⟨by linarith [neg_abs_le (u s), abs_nonneg (Real.log M)],
          by linarith [le_abs_self (Real.log M), abs_nonneg (u s)]⟩) (abs_nonneg _)
        ((norm_nonneg _).trans (hMK 0 (mem_univ 0)))
    · filter_upwards [hg_nz] with s hs
      refine tendsto_const_nhds.mul ((Real.continuousAt_log (norm_pos_iff.mpr hs).ne').tendsto.comp
        (by conv_rhs => rw [← max_eq_left (norm_nonneg (radialBoundaryValue g s))]
            exact tendsto_const_nhds.max
              (by simpa [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
  exact ge_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp hdct)
    (Eventually.of_forall hstep)

/-! ### 1. Outer Closure, Smirnov Class $N^+(\mathbb{D})$, and Basic Embeddings -/

section SmirnovAlgebra

/-- Outer elements of $H^\infty_b(B(0, 1))$ are closed under multiplication. -/
theorem IsOuterElement.mul {v₁ v₂ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (h₁ : IsOuterElement v₁) (h₂ : IsOuterElement v₂) : IsOuterElement (v₁ * v₂) := by
  have hbd_ae : ∀ᵐ t : UnitAddCircle ∂volume,
      radialBoundaryValue (v₁ * v₂) t = radialBoundaryValue v₁ t * radialBoundaryValue v₂ t := by
    filter_upwards [h₁.2.1, h₂.2.1] with t ⟨_, hL₁⟩ ⟨_, hL₂⟩
    rw [(hL₁.mul hL₂).radialBoundaryValue_eq, hL₁.radialBoundaryValue_eq,
      hL₂.radialBoundaryValue_eq]
  have hne_ae : ∀ᵐ t : UnitAddCircle ∂volume, radialBoundaryValue (v₁ * v₂) t ≠ 0 := by
    filter_upwards [hbd_ae, h₁.2.2.1, h₂.2.2.1] with t hbd hn₁ hn₂
    rw [hbd]; exact mul_ne_zero hn₁ hn₂
  have hlog_ae : (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue (v₁ * v₂) t‖) =ᵐ[volume]
      fun t ↦ Real.log ‖radialBoundaryValue v₁ t‖ + Real.log ‖radialBoundaryValue v₂ t‖ := by
    filter_upwards [hbd_ae, h₁.2.2.1, h₂.2.2.1] with t hbd hn₁ hn₂
    rw [hbd, norm_mul, Real.log_mul (norm_pos_iff.mpr hn₁).ne' (norm_pos_iff.mpr hn₂).ne']
  refine ⟨fun z ↦ mul_ne_zero (h₁.apply_ne_zero z) (h₂.apply_ne_zero z),
    (h₁.2.1.and h₂.2.1).mono fun _ ⟨⟨_, hL₁⟩, ⟨_, hL₂⟩⟩ ↦ ⟨_, hL₁.mul hL₂⟩, hne_ae,
    (h₁.2.2.2.1.add h₂.2.2.2.1).congr hlog_ae.symm, ?_⟩
  have hz0 : (v₁ * v₂).val ⟨0, mem_ball_self zero_lt_one⟩ =
      v₁.val ⟨0, mem_ball_self zero_lt_one⟩ * v₂.val ⟨0, mem_ball_self zero_lt_one⟩ := rfl
  rw [hz0, norm_mul, Real.log_mul
      (norm_pos_iff.mpr (h₁.apply_ne_zero _)).ne' (norm_pos_iff.mpr (h₂.apply_ne_zero _)).ne',
    h₁.2.2.2.2, h₂.2.2.2.2, ← integral_add h₁.2.2.2.1 h₂.2.2.2.1]
  exact integral_congr_ae hlog_ae.symm

/-- Rotating an outer element by a unimodular complex scalar preserves outerness. -/
theorem IsOuterElement.smul_circle {c : ℂ} (hc : ‖c‖ = 1)
    {v : HInftyBanachAlg (ball (0 : ℂ) 1)} (hv : IsOuterElement v) : IsOuterElement (c • v) := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  rw [Algebra.smul_def]; exact (isOuterElement_algebraMap hc0).mul hv

/-- Every outer element of $H^\infty_b(B(0, 1))$ evaluates to a non-zero complex number at every
point of $B(0, 1)$. -/
theorem IsOuterElement.evalHInftyDisc_ne_zero {v : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hv : IsOuterElement v) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : evalHInftyDisc v w ≠ 0 := by
  rw [evalHInftyDisc_def, bcfZeroExtend_of_mem v.val hw]; exact hv.apply_ne_zero ⟨w, hw⟩

/-- For every unimodular $\zeta \in \mathbb{C}$ ($\|\zeta\| = 1$), the linear factor
$z \mapsto 1 - \zeta z$ is an outer element of $H^\infty_b(B(0, 1))$. -/
theorem isOuterElement_one_sub_smul_hInftyCoord {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    IsOuterElement (1 - ζ • hInftyCoord) := by
  let v : HInftyBanachAlg (ball (0 : ℂ) 1) := 1 - ζ • hInftyCoord
  let g : ℂ → ℂ := fun z ↦ 1 - ζ * z
  have hg_nz_ball : ∀ z : ball (0 : ℂ) 1, g z.val ≠ 0 := fun z h0 ↦ by
    have hz1 : ‖ζ * z.val‖ < 1 := by
        rw [norm_mul, hζ, one_mul]; exact mem_ball_zero_iff.mp z.property
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hz1; exact lt_irrefl 1 hz1
  have hrad : ∀ t : UnitAddCircle, HasRadialBoundaryLimitAt v t (g (toC t)) := fun t ↦ by
    simpa [v, g, sub_eq_add_neg, neg_one_smul] using
      (hasRadialBoundaryLimitAt_one t).add (((hasRadialBoundaryLimitAt_hInftyCoord t).smul ζ).smul
        (-1 : ℂ))
  have hrad_val : ∀ t : UnitAddCircle, radialBoundaryValue v t = g (toC t) :=
    fun t ↦ (hrad t).radialBoundaryValue_eq
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  let a : ℂ := ζ⁻¹; have ha_norm : ‖a‖ = 1 := by simp [a, hζ]
  have hnorm_eq : ∀ z : ℂ, ‖g z‖ = ‖z - a‖ := fun z ↦ by
    have hmul : g z = (-ζ) * (z - a) := by
      dsimp only [g, a]; rw [mul_sub, neg_mul, neg_mul, mul_inv_cancel₀ hζ_ne]; ring
    rw [hmul, norm_mul, norm_neg, hζ, one_mul]
  have hne_ae : ∀ᵐ t : UnitAddCircle ∂volume, radialBoundaryValue v t ≠ 0 := by
    rw [ae_iff]
    have hinj : Function.Injective toC :=
      Subtype.val_injective.comp (AddCircle.injective_toCircle one_ne_zero)
    have hsub : {t : UnitAddCircle | ¬ radialBoundaryValue v t ≠ 0} ⊆
        {t : UnitAddCircle | toC t = a} := fun t ht ↦ by
      change ¬ radialBoundaryValue v t ≠ 0 at ht
      rwa [not_not, hrad_val t, ← norm_eq_zero, hnorm_eq, norm_eq_zero, sub_eq_zero] at ht
    rcases Set.eq_empty_or_nonempty {t : UnitAddCircle | toC t = a} with he | ⟨t₀, ht₀⟩
    · rw [he, subset_empty_iff] at hsub; rw [hsub, measure_empty]
    · exact measure_mono_null (hsub.trans fun t ht ↦
        Set.mem_singleton_iff.mpr (hinj (ht.trans ht₀.symm))) (volume_singleton_unitAddCircle t₀)
  have hfun : (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue v t‖) =
      fun t ↦ Real.log ‖toC t - a‖ := funext fun t ↦ by rw [hrad_val, hnorm_eq]
  have hlog_int :
      Integrable (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue v t‖) volume := by
    have hint1 : IntervalIntegrable
        (fun x : ℝ ↦ Real.log ‖circleMap 0 1 (2 * Real.pi * x) - a‖) volume 0 1 := by
      simpa [div_self Real.two_pi_pos.ne'] using
        (by fun_prop : CircleIntegrable (fun x : ℂ ↦ Real.log ‖x - a‖) 0 1).comp_mul_left
          (c := 2 * Real.pi)
    rw [hfun, ← (AddCircle.measurePreserving_mk 1 0).map_eq]
    refine (integrable_map_measure (Real.measurable_log.comp
      ((continuous_toC.sub continuous_const).norm.measurable)).aestronglyMeasurable
      AddCircle.measurable_mk'.aemeasurable).mpr ?_
    change Integrable (fun x : ℝ ↦ Real.log ‖toC (x : UnitAddCircle) - a‖)
      (volume.restrict (Ioc 0 (0 + 1)))
    rw [zero_add, show (fun x : ℝ ↦ Real.log ‖toC (x : UnitAddCircle) - a‖) =
        fun x : ℝ ↦ Real.log ‖circleMap 0 1 (2 * Real.pi * x) - a‖ from funext fun x ↦ by
      simp [toC, circleMap, AddCircle.toCircle_apply_mk, Circle.coe_exp]]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint1
  have hint_zero : ∫ t : UnitAddCircle, Real.log ‖radialBoundaryValue v t‖ ∂volume = 0 := by
    rw [hfun, haar_vol]
    have htr := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun z : ℂ ↦ Real.log ‖z - a‖) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at htr
    rw [htr]; exact _root_.circleAverage_log_norm_sub_const₁ ha_norm
  refine ⟨fun z ↦ by simpa [g] using hg_nz_ball z,
    Eventually.of_forall fun t ↦ ⟨_, hrad t⟩, hne_ae, hlog_int, ?_⟩
  have hv0 : v.val ⟨0, mem_ball_self zero_lt_one⟩ = 1 := by simp [v]
  rw [hv0, norm_one, Real.log_one, hint_zero]

/-- Membership predicate for the **Smirnov class** $N^+(\mathbb{D})$ on `Metric.ball (0 : ℂ) 1`:
ratios $\varphi = \psi / \chi$ on $B(0, 1)$ with $\psi, \chi \in H^\infty_b(B(0, 1))$ and
$\chi$ outer. -/
def IsDiskSmirnov (φ : ℂ → ℂ) : Prop :=
  ∃ ψ χ : HInftyBanachAlg (ball (0 : ℂ) 1),
    IsOuterElement χ ∧ ∀ z ∈ ball (0 : ℂ) 1, φ z = evalHInftyDisc ψ z / evalHInftyDisc χ z

/-- Explicit propositional formula for `Complex.IsDiskSmirnov`. -/
theorem isDiskSmirnov_def (φ : ℂ → ℂ) :
    IsDiskSmirnov φ =
      (∃ ψ χ : HInftyBanachAlg (ball (0 : ℂ) 1),
        IsOuterElement χ ∧ ∀ z ∈ ball (0 : ℂ) 1, φ z = evalHInftyDisc ψ z / evalHInftyDisc χ z) :=
  by rfl

/-- Definitional characterization of `Complex.IsDiskSmirnov`. -/
@[simp, grind =]
theorem isDiskSmirnov_iff {φ : ℂ → ℂ} :
    IsDiskSmirnov φ ↔
      ∃ ψ χ : HInftyBanachAlg (ball (0 : ℂ) 1),
        IsOuterElement χ ∧ ∀ z ∈ ball (0 : ℂ) 1, φ z = evalHInftyDisc ψ z / evalHInftyDisc χ z :=
  by rfl

/-- Every function in the Smirnov class $N^+(\mathbb{D})$ is holomorphic on `ball (0 : ℂ) 1`. -/
theorem IsDiskSmirnov.differentiableOn {φ : ℂ → ℂ} (hφ : IsDiskSmirnov φ) :
    DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := by
  rcases hφ with ⟨ψ, χ, hχ, hEq⟩
  exact DifferentiableOn.congr ((differentiableOn_evalHInftyDisc ψ).div
    (differentiableOn_evalHInftyDisc χ) fun z hz ↦ hχ.evalHInftyDisc_ne_zero hz) hEq

/-- Congruence on `ball (0 : ℂ) 1` for `Complex.IsDiskSmirnov`. -/
theorem IsDiskSmirnov.congr {φ₁ φ₂ : ℂ → ℂ} (hφ : IsDiskSmirnov φ₁)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, φ₁ z = φ₂ z) : IsDiskSmirnov φ₂ := by
  rcases hφ with ⟨ψ, χ, hχ, h₁⟩
  exact ⟨ψ, χ, hχ, fun z hz ↦ (heq z hz).symm.trans (h₁ z hz)⟩

/-- Every bounded holomorphic function `evalHInftyDisc ψ` lies in $N^+(\mathbb{D})$. -/
theorem IsDiskSmirnov.of_hInfty (ψ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsDiskSmirnov (evalHInftyDisc ψ) :=
  ⟨ψ, 1, isOuterElement_one, fun z hz ↦ by rw [evalHInftyDisc_one_of_mem hz, div_one]⟩

/-- Every constant function lies in $N^+(\mathbb{D})$. -/
theorem isDiskSmirnov_const (c : ℂ) : IsDiskSmirnov (fun _ ↦ c) := by
  refine ⟨algebraMap ℂ _ c, 1, isOuterElement_one, fun z hz ↦ ?_⟩
  rw [evalHInftyDisc_one_of_mem hz, div_one, evalHInftyDisc_def, bcfZeroExtend_of_mem _ hz]
  simp [Algebra.algebraMap_eq_smul_one]

/-- The zero function lies in $N^+(\mathbb{D})$. -/
theorem isDiskSmirnov_zero : IsDiskSmirnov (0 : ℂ → ℂ) := isDiskSmirnov_const 0

/-- The constant function `1` lies in $N^+(\mathbb{D})$. -/
theorem isDiskSmirnov_one : IsDiskSmirnov (1 : ℂ → ℂ) := isDiskSmirnov_const 1

/-- $N^+(\mathbb{D})$ is closed under pointwise addition. -/
theorem IsDiskSmirnov.add {φ₁ φ₂ : ℂ → ℂ} (h₁ : IsDiskSmirnov φ₁) (h₂ : IsDiskSmirnov φ₂) :
    IsDiskSmirnov (φ₁ + φ₂) := by
  rcases h₁ with ⟨ψ₁, χ₁, hχ₁, heq₁⟩; rcases h₂ with ⟨ψ₂, χ₂, hχ₂, heq₂⟩
  refine ⟨ψ₁ * χ₂ + ψ₂ * χ₁, χ₁ * χ₂, hχ₁.mul hχ₂, fun z hz ↦ ?_⟩
  have hne₁ : evalHInftyDisc χ₁ z ≠ 0 := hχ₁.evalHInftyDisc_ne_zero hz
  have hne₂ : evalHInftyDisc χ₂ z ≠ 0 := hχ₂.evalHInftyDisc_ne_zero hz
  simp only [Pi.add_apply, heq₁ z hz, heq₂ z hz, evalHInftyDisc_add,
    evalHInftyDisc_mul_of_mem _ _ hz]
  field_simp [hne₁, hne₂]

/-- $N^+(\mathbb{D})$ is closed under pointwise negation. -/
theorem IsDiskSmirnov.neg {φ : ℂ → ℂ} (hφ : IsDiskSmirnov φ) : IsDiskSmirnov (-φ) := by
  rcases hφ with ⟨ψ, χ, hχ, heq⟩
  refine ⟨-ψ, χ, hχ, fun z hz ↦ ?_⟩
  have hev : evalHInftyDisc (-ψ) z = -evalHInftyDisc ψ z := by
    simpa [neg_one_smul] using evalHInftyDisc_smul (-1 : ℂ) ψ z
  simp only [Pi.neg_apply, heq z hz, hev, neg_div]

/-- $N^+(\mathbb{D})$ is closed under pointwise subtraction. -/
theorem IsDiskSmirnov.sub {φ₁ φ₂ : ℂ → ℂ} (h₁ : IsDiskSmirnov φ₁) (h₂ : IsDiskSmirnov φ₂) :
    IsDiskSmirnov (φ₁ - φ₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- $N^+(\mathbb{D})$ is closed under complex scalar multiplication. -/
theorem IsDiskSmirnov.smul (c : ℂ) {φ : ℂ → ℂ} (hφ : IsDiskSmirnov φ) :
    IsDiskSmirnov (c • φ) := by
  rcases hφ with ⟨ψ, χ, hχ, heq⟩
  refine ⟨c • ψ, χ, hχ, fun z hz ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, heq z hz, evalHInftyDisc_smul, mul_div_assoc']

/-- $N^+(\mathbb{D})$ is closed under pointwise multiplication. -/
theorem IsDiskSmirnov.mul {φ₁ φ₂ : ℂ → ℂ} (h₁ : IsDiskSmirnov φ₁) (h₂ : IsDiskSmirnov φ₂) :
    IsDiskSmirnov (φ₁ * φ₂) := by
  rcases h₁ with ⟨ψ₁, χ₁, hχ₁, heq₁⟩; rcases h₂ with ⟨ψ₂, χ₂, hχ₂, heq₂⟩
  refine ⟨ψ₁ * ψ₂, χ₁ * χ₂, hχ₁.mul hχ₂, fun z hz ↦ ?_⟩
  simp only [Pi.mul_apply, heq₁ z hz, heq₂ z hz, evalHInftyDisc_mul_of_mem _ _ hz, div_mul_div_comm]

/-- $N^+(\mathbb{D})$ is closed under division by any outer element of $H^\infty_b(B(0, 1))$. -/
theorem IsDiskSmirnov.div_outer {φ : ℂ → ℂ} (hφ : IsDiskSmirnov φ)
    {χ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hχ : IsOuterElement χ) :
    IsDiskSmirnov (fun z ↦ φ z / evalHInftyDisc χ z) := by
  rcases hφ with ⟨ψ₁, χ₁, hχ₁, heq₁⟩
  refine ⟨ψ₁, χ₁ * χ, hχ₁.mul hχ, fun z hz ↦ ?_⟩
  dsimp only; rw [heq₁ z hz, evalHInftyDisc_mul_of_mem _ _ hz, div_div]

/-- Every Hardy space disk function `x.diskFunction` (`x : TauCeti.HardySpace`) belongs to
$N^+(\mathbb{D})$. -/
theorem IsDiskSmirnov.of_hardySpace (x : TauCeti.HardySpace) :
    IsDiskSmirnov x.diskFunction := by
  let f : UnitAddCircle → ℂ := ((x : L2T) : UnitAddCircle → ℂ)
  have hf_int : Integrable f volume := by
    rw [haar_vol]; exact (Lp.memLp (x : L2T)).integrable one_le_two
  let u : UnitAddCircle → ℝ := fun t ↦ -Real.log (max 1 ‖f t‖)
  have hu_le0 : ∀ t, u t ≤ 0 := fun t ↦
    neg_nonpos.mpr (Real.log_nonneg (le_max_left 1 ‖f t‖))
  have hu_int : Integrable u volume := by
    refine ((integrable_const (1 : ℝ)).add hf_int.norm).mono'
      ((Real.measurable_log.comp_aemeasurable
        (aemeasurable_const.max hf_int.aestronglyMeasurable.norm.aemeasurable)).neg
        ).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    have h1 : 1 ≤ max 1 ‖f t‖ := le_max_left _ _
    have hpos : 0 < max 1 ‖f t‖ := zero_lt_one.trans_le h1
    rw [Real.norm_eq_abs, abs_of_nonpos (hu_le0 t), neg_neg]
    calc Real.log (max 1 ‖f t‖) ≤ max 1 ‖f t‖ - 1 := Real.log_le_sub_one_of_pos hpos
      _ ≤ max 1 ‖f t‖ := by linarith
      _ ≤ 1 + ‖f t‖ := max_le (by linarith [norm_nonneg (f t)]) (by linarith)
  obtain ⟨χ, _, hχ_bd, hχ_out⟩ := exists_outer_norm_le_and_ae_radialBoundaryValue_eq hu_int (M := 0)
    (Eventually.of_forall hu_le0)
  let y : TauCeti.HardySpace := DeBrangesRovnyak.analyticToeplitz χ x
  have hy_bd_ae : ∀ᵐ t ∂μT, ‖((y : L2T) : UnitAddCircle → ℂ) t‖ ≤ 1 := by
    dsimp only [y]
    rw [DeBrangesRovnyak.analyticToeplitz_def,
      TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (hInftyBoundaryEquiv χ).property]
    filter_upwards [Lp.multiplicationOperator_ae (hInftyBoundaryEquiv χ : Lp ℂ ∞ μT) (x : L2T),
      ae_hInftyBoundaryEquiv χ, haar_vol ▸ hχ_bd] with t ht hbd hχ_t
    rw [ht, smul_eq_mul, norm_mul, hbd, hχ_t]; dsimp only [u]
    rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans_le (le_max_left 1 ‖f t‖))]
    exact (inv_mul_le_iff₀ (zero_lt_one.trans_le (le_max_left 1 ‖f t‖))).mpr
      (by rw [mul_one]; exact le_max_right 1 ‖f t‖)
  have hy_bound : ∀ w ∈ ball (0 : ℂ) 1, ‖y.diskFunction w‖ ≤ 1 := fun w hw ↦ by
    have hy_eq : y.diskFunction w =
        ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) • ((y : L2T) s) ∂μT :=
      y.diskFunction_eq_integral_poissonKernel hw
    have hK_c := continuous_poissonKernel_unit hw
    have hK_nn (s : UnitAddCircle) : 0 ≤ poissonKernel 0 w (toC s) :=
      poissonKernel_unit_nonneg (mem_ball_zero_iff.mp hw).le s
    have hy_vol : Integrable (fun s : UnitAddCircle ↦ ((y : L2T) s)) volume := by
      rw [haar_vol]; exact (Lp.memLp (y : L2T)).integrable one_le_two
    have hint : Integrable (fun s : UnitAddCircle ↦
        ‖poissonKernel 0 w (toC s) • ((y : L2T) s)‖) μT :=
      haar_vol ▸ (integrable_poissonKernel_smul hy_vol hw).norm
    rw [hy_eq]
    refine (norm_integral_le_integral_norm _).trans <| (integral_mono_ae hint
      (haar_vol ▸ continuous_integrable hK_c) (hy_bd_ae.mono fun s hs ↦ ?_)).trans_eq
        (haar_vol ▸ integral_poissonKernel_unit hw)
    change ‖poissonKernel 0 w (toC s) • ((y : L2T) s)‖ ≤ poissonKernel 0 w (toC s)
    rw [norm_smul, Real.norm_of_nonneg (hK_nn s)]
    exact mul_le_of_le_one_right (hK_nn s) hs
  have hy_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) y.diskFunction :=
    isBoundedHolomorphicOn_iff.mpr ⟨y.differentiableOn_diskFunction, 1, zero_le_one, hy_bound⟩
  let ψ : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hy_hol
  refine ⟨ψ, χ, hχ_out, fun w hw ↦ ?_⟩
  have hev_ψ : evalHInftyDisc ψ w = y.diskFunction w := by
    rw [evalHInftyDisc_def, bcfZeroExtend_of_mem ψ.val hw, coe_toHInftyBanachAlg_apply]
  have hev_y : y.diskFunction w = evalHInftyDisc χ w * x.diskFunction w :=
    DeBrangesRovnyak.diskFunction_analyticToeplitz χ x (mem_ball_zero_iff.mp hw)
  rw [hev_ψ, hev_y, mul_div_cancel_left₀ _ (hχ_out.evalHInftyDisc_ne_zero hw)]

/-- Every analytic Hardy function in $H^2(\mathbb{D})$ (`MemDiskHardySpace φ 2`) belongs to
$N^+(\mathbb{D})$. -/
theorem IsDiskSmirnov.memDiskHardySpace_two {φ : ℂ → ℂ} (hφ : MemDiskHardySpace φ 2) :
    IsDiskSmirnov φ := by
  let c : ℕ → ℂ := diskTaylorCoeff φ
  have hc_sum : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2) := (parseval_diskTaylorCoeff_two hφ).summable
  have hc_lp : Memℓp c 2 := memℓp_gen (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hc_sum)
  let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm ⟨c, hc_lp⟩
  have hx_coeff : ∀ n : ℕ, AddCircle.fourierCoeff (x : L2T) n = c n := fun n ↦ by
    rw [← TauCeti.hardyBasis_repr]
    exact congrArg (fun f ↦ f n) (TauCeti.hardyBasis.repr.apply_symm_apply ⟨c, hc_lp⟩)
  refine (IsDiskSmirnov.of_hardySpace x).congr fun z hz ↦ ?_
  rw [TauCeti.HardySpace.diskFunction_def]
  simpa [hx_coeff, c, diskTaylorCoeff_def, div_eq_inv_mul, mul_comm, sub_zero] using
    Complex.taylorSeries_eq_on_ball' hz hφ.differentiableOn

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  left; simp [(Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)]

/-- For every complex exponent $s \in \mathbb{C}$, the branch $z \mapsto (1 - z)^s$ belongs to
$N^+(\mathbb{D})$. -/
theorem isDiskSmirnov_one_sub_cpow (s : ℂ) :
    IsDiskSmirnov (fun z : ℂ ↦ (1 - z) ^ s) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-s.re)
  have hre_pos : 0 ≤ (n : ℝ) + s.re := by linarith
  let α : ℂ := (n : ℂ) + s
  have hα_re : α.re = (n : ℝ) + s.re := by simp [α]
  let C : ℝ := 2 ^ ((n : ℝ) + s.re) * Real.exp (Real.pi * |s.im|)
  have hC_nn : 0 ≤ C := by positivity
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) ^ α) (ball (0 : ℂ) 1) :=
    ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).cpow_const
      fun _ hz ↦ one_sub_mem_slitPlane_of_mem_ball hz
  have hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖(1 - z) ^ α‖ ≤ C := fun z hz ↦ by
    have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
    have hnorm2 : ‖1 - z‖ ≤ 2 :=
      (norm_sub_le 1 z).trans (by rw [norm_one]; linarith [mem_ball_zero_iff.mp hz])
    rw [Complex.norm_cpow_of_ne_zero hne, hα_re,
      show α.im = s.im by simp [α], div_eq_mul_inv, ← Real.exp_neg]
    refine mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hnorm2 hre_pos)
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    exact (le_abs_self _).trans <| by
      rw [abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)
  let ψ : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    toHInftyBanachAlg (isBoundedHolomorphicOn_iff.mpr ⟨hdiff, C, hC_nn, hbd⟩)
  let χ₁ : HInftyBanachAlg (ball (0 : ℂ) 1) := 1 - (1 : ℂ) • hInftyCoord
  have hχ₁ : IsOuterElement χ₁ := isOuterElement_one_sub_smul_hInftyCoord norm_one
  have hpow_outer : ∀ k : ℕ, IsOuterElement (χ₁ ^ k) := fun k ↦ by
    induction k with
    | zero => simpa using isOuterElement_one
    | succ m ih => rw [pow_succ]; exact ih.mul hχ₁
  have hpow_eval : ∀ (k : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      evalHInftyDisc (χ₁ ^ k) z = (1 - z) ^ k := fun k z hz ↦ by
    induction k with
    | zero => simp [evalHInftyDisc_one_of_mem hz]
    | succ m ih =>
      rw [pow_succ, evalHInftyDisc_mul_of_mem _ _ hz, ih, pow_succ]
      congr 1; simp [χ₁, evalHInftyDisc_sub, evalHInftyDisc_one_of_mem hz,
        evalHInftyDisc_hInftyCoord_of_mem hz]
  refine ⟨ψ, χ₁ ^ n, hpow_outer n, fun z hz ↦ ?_⟩
  have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
  have hψz : evalHInftyDisc ψ z = (1 - z) ^ α := by
    rw [evalHInftyDisc_def, bcfZeroExtend_of_mem ψ.val hz, coe_toHInftyBanachAlg_apply]
  rw [hψz, hpow_eval n hz, show α = (n : ℂ) + s from rfl, Complex.cpow_add _ _ hne,
    Complex.cpow_natCast, mul_div_cancel_left₀ _ (pow_ne_zero n hne)]

/-- For every real exponent $r \in \mathbb{R}$, $z \mapsto (1 - z)^r$ belongs to
$N^+(\mathbb{D})$. -/
theorem isDiskSmirnov_one_sub_rpow (r : ℝ) :
    IsDiskSmirnov (fun z : ℂ ↦ (1 - z) ^ (r : ℂ)) :=
  isDiskSmirnov_one_sub_cpow (r : ℂ)

/-- The holomorphic logarithm branch $z \mapsto \log(1 - z)$ belongs to $N^+(\mathbb{D})$. -/
theorem isDiskSmirnov_log_one_sub :
    IsDiskSmirnov (fun z : ℂ ↦ Complex.log (1 - z)) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) * Complex.log (1 - z)) (ball (0 : ℂ) 1) :=
    ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).mul
      (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).clog
        fun _ hz ↦ one_sub_mem_slitPlane_of_mem_ball hz)
  have hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖(1 - z) * Complex.log (1 - z)‖ ≤ 2 + 2 * Real.pi :=
    fun z hz ↦ by
      have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
      have ht_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr hne
      have ht_le2 : ‖1 - z‖ ≤ 2 :=
        (norm_sub_le 1 z).trans (by rw [norm_one]; linarith [mem_ball_zero_iff.mp hz])
      have ht_log : ‖1 - z‖ * |Real.log ‖1 - z‖| ≤ 2 := by
        rcases le_or_gt ‖1 - z‖ 1 with hle1 | hgt1
        · rw [abs_of_nonpos (Real.log_nonpos ht_pos.le hle1)]
          have hs_pos : 0 < Real.sqrt ‖1 - z‖ := Real.sqrt_pos.mpr ht_pos
          have hlog_inv : Real.log (Real.sqrt ‖1 - z‖)⁻¹ ≤ (Real.sqrt ‖1 - z‖)⁻¹ :=
            (Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos)).trans (by linarith)
          have hlog_eq : -Real.log ‖1 - z‖ = 2 * Real.log (Real.sqrt ‖1 - z‖)⁻¹ := by
            rw [Real.log_inv, Real.log_sqrt ht_pos.le]; ring
          have hsq : ‖1 - z‖ * (Real.sqrt ‖1 - z‖)⁻¹ = Real.sqrt ‖1 - z‖ := by
            rw [← div_eq_mul_inv, div_eq_iff hs_pos.ne', Real.mul_self_sqrt ht_pos.le]
          calc ‖1 - z‖ * (-Real.log ‖1 - z‖)
              = 2 * (‖1 - z‖ * Real.log (Real.sqrt ‖1 - z‖)⁻¹) := by rw [hlog_eq]; ring
            _ ≤ 2 * (‖1 - z‖ * (Real.sqrt ‖1 - z‖)⁻¹) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_inv ht_pos.le) zero_le_two
            _ = 2 * Real.sqrt ‖1 - z‖ := by rw [hsq]
            _ ≤ 2 := by nlinarith [Real.sqrt_le_one.mpr hle1]
        · rw [abs_of_nonneg (Real.log_nonneg hgt1.le)]
          nlinarith [(Real.log_le_sub_one_of_pos ht_pos).trans (by linarith : ‖1 - z‖ - 1 ≤ 1)]
      have hnorm_log : ‖Complex.log (1 - z)‖ ≤ |Real.log ‖1 - z‖| + Real.pi := by
        rw [Complex.log]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          simp [Complex.norm_real, Complex.norm_I, Complex.abs_arg_le_pi]
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hnorm_log ht_pos.le).trans (by
        rw [mul_add]; exact add_le_add ht_log (mul_le_mul_of_nonneg_right ht_le2 Real.pi_pos.le))
  let ψ : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    toHInftyBanachAlg (isBoundedHolomorphicOn_iff.mpr ⟨hdiff, 2 + 2 * Real.pi, by positivity, hbd⟩)
  let χ : HInftyBanachAlg (ball (0 : ℂ) 1) := 1 - (1 : ℂ) • hInftyCoord
  refine ⟨ψ, χ, isOuterElement_one_sub_smul_hInftyCoord norm_one, fun z hz ↦ ?_⟩
  have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
  have hψz : evalHInftyDisc ψ z = (1 - z) * Complex.log (1 - z) := by
    rw [evalHInftyDisc_def, bcfZeroExtend_of_mem ψ.val hz, coe_toHInftyBanachAlg_apply]
  have hχz : evalHInftyDisc χ z = 1 - z := by
    simp [χ, evalHInftyDisc_sub, evalHInftyDisc_one_of_mem hz, evalHInftyDisc_hInftyCoord_of_mem hz]
  rw [hψz, hχz, mul_div_cancel_left₀ _ hne]

end SmirnovAlgebra

/-! ### 2. Boundary Limits, Poisson--Log Bounds, and the Smirnov Maximum Principle -/

section SmirnovMaximumPrinciple

/-- Canonical radial boundary limit $\varphi^*(t) := \lim_{r \to 1^-} \varphi(r e^{2\pi i t})$
at $t \in \mathbb{T}$ (`UnitAddCircle`), returning `0` if no radial limit exists. -/
noncomputable def smirnovBoundaryValue (φ : ℂ → ℂ) (t : UnitAddCircle) : ℂ := by
  classical
  exact if h : (∃ L : ℂ,
      Tendsto (fun r : ℝ ↦ φ ((r : ℂ) * (AddCircle.toCircle t : ℂ)))
        (𝓝[<] (1 : ℝ)) (𝓝 L))
    then Classical.choose h else 0

/-- Explicit formula for `Complex.smirnovBoundaryValue`. -/
theorem smirnovBoundaryValue_def (φ : ℂ → ℂ) (t : UnitAddCircle) :
    smirnovBoundaryValue φ t = by
      classical
      exact if h : (∃ L : ℂ,
          Tendsto (fun r : ℝ ↦ φ ((r : ℂ) * (AddCircle.toCircle t : ℂ)))
            (𝓝[<] (1 : ℝ)) (𝓝 L))
        then Classical.choose h else 0 := by rfl

/-- If $\varphi(r e^{2\pi i t}) \to L$ as $r \to 1^-$, then `smirnovBoundaryValue φ t = L`. -/
theorem smirnovBoundaryValue_eq_of_tendsto {φ : ℂ → ℂ} {t : UnitAddCircle} {L : ℂ}
    (h : Tendsto (fun r : ℝ ↦ φ ((r : ℂ) * (AddCircle.toCircle t : ℂ)))
      (𝓝[<] (1 : ℝ)) (𝓝 L)) :
    smirnovBoundaryValue φ t = L := by
  classical
  have hex : ∃ L' : ℂ,
      Tendsto (fun r : ℝ ↦ φ ((r : ℂ) * (AddCircle.toCircle t : ℂ)))
        (𝓝[<] (1 : ℝ)) (𝓝 L') := ⟨L, h⟩
  rw [smirnovBoundaryValue_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact tendsto_nhds_unique hex.choose_spec h

/-- For every $\psi \in H^\infty_b(B(0, 1))$, `smirnovBoundaryValue (evalHInftyDisc ψ)` agrees
pointwise with `radialBoundaryValue ψ`. -/
theorem smirnovBoundaryValue_evalHInftyDisc (ψ : HInftyBanachAlg (ball (0 : ℂ) 1))
    (t : UnitAddCircle) :
    smirnovBoundaryValue (evalHInftyDisc ψ) t = radialBoundaryValue ψ t := by
  by_cases hex : ∃ L : ℂ, HasRadialBoundaryLimitAt ψ t L
  · rcases hex with ⟨L, hL⟩
    rw [hL.radialBoundaryValue_eq]
    refine smirnovBoundaryValue_eq_of_tendsto ((hasRadialBoundaryLimitAt_iff.mp hL).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _; rw [evalHInftyDisc_def]
  · have hno : ¬ ∃ L : ℂ,
        Tendsto (fun r : ℝ ↦ evalHInftyDisc ψ ((r : ℂ) * (AddCircle.toCircle t : ℂ)))
          (𝓝[<] (1 : ℝ)) (𝓝 L) := by
      rintro ⟨L, hL⟩
      exact hex ⟨L, hasRadialBoundaryLimitAt_iff.mpr (hL.congr' (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _; rw [evalHInftyDisc_def]))⟩
    classical
    rw [radialBoundaryValue_of_not_exists hex, smirnovBoundaryValue_def,
      dite_eq_right_of_eq_false (eq_false hno)]

private lemma smirnov_tendsto_div {φ : ℂ → ℂ} {ψ χ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hχ : IsOuterElement χ)
    (hφ : ∀ z ∈ ball (0 : ℂ) 1, φ z = evalHInftyDisc ψ z / evalHInftyDisc χ z) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun r : ℝ ↦ φ ((r : ℂ) * (AddCircle.toCircle t : ℂ))) (𝓝[<] (1 : ℝ))
        (𝓝 (radialBoundaryValue ψ t / radialBoundaryValue χ t)) := by
  filter_upwards [fatouRadialLimitProperty ψ, fatouRadialLimitProperty χ, hχ.2.2.1]
    with t ⟨Lψ, hLψ⟩ ⟨Lχ, hLχ⟩ _
  have hLχ_nz : Lχ ≠ 0 := by rwa [← hLχ.radialBoundaryValue_eq]
  rw [hLψ.radialBoundaryValue_eq, hLχ.radialBoundaryValue_eq]
  refine ((hasRadialBoundaryLimitAt_iff.mp hLψ).div (hasRadialBoundaryLimitAt_iff.mp hLχ)
    hLχ_nz).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  rw [hφ _ (mul_toCircle_mem_ball hr0.le hr1 t), evalHInftyDisc_def, evalHInftyDisc_def]; rfl

/-- Whenever $\varphi = \psi / \chi$ on $B(0, 1)$ with $\chi$ outer,
`smirnovBoundaryValue φ t = radialBoundaryValue ψ t / radialBoundaryValue χ t` almost everywhere. -/
theorem IsDiskSmirnov.smirnovBoundaryValue_eq_div {φ : ℂ → ℂ}
    {ψ χ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hχ : IsOuterElement χ)
    (hφ : ∀ z ∈ ball (0 : ℂ) 1, φ z = evalHInftyDisc ψ z / evalHInftyDisc χ z) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      smirnovBoundaryValue φ t = radialBoundaryValue ψ t / radialBoundaryValue χ t :=
  (smirnov_tendsto_div hχ hφ).mono fun _ hlim ↦ smirnovBoundaryValue_eq_of_tendsto hlim

/-- Every function $\varphi \in N^+(\mathbb{D})$ admits a radial boundary limit equal to
`smirnovBoundaryValue φ t` at almost every $t \in \mathbb{T}$. -/
theorem IsDiskSmirnov.ae_tendsto_smirnovBoundaryValue {φ : ℂ → ℂ} (hφ : IsDiskSmirnov φ) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun r : ℝ ↦ φ ((r : ℂ) * (AddCircle.toCircle t : ℂ))) (𝓝[<] (1 : ℝ))
        (𝓝 (smirnovBoundaryValue φ t)) := by
  rcases hφ with ⟨ψ, χ, hχ, heq⟩
  exact (smirnov_tendsto_div hχ heq).mono fun _ hlim ↦ by
    rwa [smirnovBoundaryValue_eq_of_tendsto hlim]

/-- The radial boundary limit `smirnovBoundaryValue φ` of any $\varphi \in N^+(\mathbb{D})$ is
almost everywhere strongly measurable on $\mathbb{T}$. -/
theorem IsDiskSmirnov.aestronglyMeasurable_smirnovBoundaryValue {φ : ℂ → ℂ}
    (hφ : IsDiskSmirnov φ) :
    AEStronglyMeasurable (smirnovBoundaryValue φ) volume := by
  have hcont : ∀ n : ℕ, Continuous (fun t : UnitAddCircle ↦ φ ((radialSeq n : ℂ) * toC t)) :=
    fun n ↦ hφ.differentiableOn.continuousOn.comp_continuous (continuous_const.mul continuous_toC)
      fun t ↦ mul_toCircle_mem_ball (radialSeq_nonneg n) (radialSeq_lt_one n) t
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hcont n).aestronglyMeasurable) ?_
  filter_upwards [hφ.ae_tendsto_smirnovBoundaryValue] with t ht
  exact ht.comp tendsto_radialSeq_nhdsLT

/-- Every Smirnov function $\varphi \in N^+(\mathbb{D})$ that does not vanish identically on
$B(0, 1)$ satisfies `smirnovBoundaryValue φ t ≠ 0` almost everywhere on $\mathbb{T}$. -/
theorem IsDiskSmirnov.ae_ne_zero {φ : ℂ → ℂ} (hφ : IsDiskSmirnov φ)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, φ z ≠ 0) :
    ∀ᵐ t : UnitAddCircle ∂volume, smirnovBoundaryValue φ t ≠ 0 := by
  rcases hφ with ⟨ψ, χ, hχ, heq⟩
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    rcases hne with ⟨z, hz, hfz⟩
    exact hfz (by rw [heq z hz, h0, evalHInftyDisc_zero, zero_div])
  obtain ⟨hψ_nz, _⟩ := ae_ne_zero_and_integrable_log_of_ne_zero hψ_ne
  filter_upwards [IsDiskSmirnov.smirnovBoundaryValue_eq_div hχ heq, hψ_nz, hχ.2.2.1]
    with _ hdiv hψt hχt
  rw [hdiv]; exact div_ne_zero hψt hχt

/-- **Outer Poisson Log-Modulus Identity.** Every outer element $v \in H^\infty_b(B(0, 1))$
satisfies $\|v(w)\| = \exp\!\bigl(\int_{\mathbb{T}} P(w, \zeta) \log \|v^*(\zeta)\|\,dm\bigr)$
for every $w \in B(0, 1)$. -/
theorem IsOuterElement.norm_evalHInftyDisc_eq_exp {v : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hv : IsOuterElement v) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖evalHInftyDisc v w‖ =
      Real.exp (∫ s : UnitAddCircle,
        poissonKernel 0 w (AddCircle.toCircle s : ℂ) *
          Real.log ‖radialBoundaryValue v s‖ ∂volume) := by
  let u : UnitAddCircle → ℝ := fun t ↦ Real.log ‖radialBoundaryValue v t‖
  let CMap : ℂ → ℂ := fun z ↦ evalHInftyDisc v z / Complex.exp (herglotzIntegralUnit u z)
  have hv0 : v ≠ 0 := fun h0 ↦ hv.apply_ne_zero ⟨0, mem_ball_self zero_lt_one⟩ (by rw [h0]; rfl)
  have hC0 : ‖CMap 0‖ = 1 := by
    dsimp only [CMap]
    rw [norm_div, evalHInftyDisc_def, bcfZeroExtend_of_mem v.val (mem_ball_self zero_lt_one),
      herglotzIntegralUnit_zero, Complex.norm_exp, Complex.ofReal_re, ← hv.2.2.2.2,
      Real.exp_log (norm_pos_iff.mpr (hv.apply_ne_zero _)),
      div_self (norm_pos_iff.mpr (hv.apply_ne_zero _)).ne']
  have hC_diff : DifferentiableOn ℂ CMap (ball (0 : ℂ) 1) :=
    (differentiableOn_evalHInftyDisc v).div
      (differentiableOn_herglotzIntegralUnit hv.2.2.2.1).cexp fun _ _ ↦ Complex.exp_ne_zero _
  have hnorm_eq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hC_diff (mem_ball_self zero_lt_one)
    fun z hz ↦ by
      change ‖CMap z‖ ≤ ‖CMap 0‖; rw [hC0]
      dsimp only [CMap]; rw [norm_div, Complex.norm_exp, div_le_one (Real.exp_pos _)]
      exact norm_le_exp_re_herglotzIntegralUnit hv0 hz
  have hw1 : ‖CMap w‖ = 1 := (hnorm_eq hw).trans hC0
  dsimp only [CMap] at hw1
  rw [norm_div, Complex.norm_exp, div_eq_one_iff_eq (Real.exp_pos _).ne',
    re_herglotzIntegralUnit hv.2.2.2.1 hw] at hw1
  exact hw1

/-- For every $\varphi \in N^+(\mathbb{D})$ not identically zero on $B(0, 1)$,
$\log \|\varphi^*\|$ is integrable on $\mathbb{T}$. -/
theorem IsDiskSmirnov.integrable_log_norm_smirnovBoundaryValue {φ : ℂ → ℂ} (hφ : IsDiskSmirnov φ)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, φ z ≠ 0) :
    Integrable (fun t : UnitAddCircle ↦ Real.log ‖smirnovBoundaryValue φ t‖) volume := by
  rcases hφ with ⟨ψ, χ, hχ, heq⟩
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    rcases hne with ⟨z, hz, hfz⟩
    exact hfz (by rw [heq z hz, h0, evalHInftyDisc_zero, zero_div])
  obtain ⟨hψ_nz, hψ_log⟩ := ae_ne_zero_and_integrable_log_of_ne_zero hψ_ne
  refine (hψ_log.sub hχ.2.2.2.1).congr ?_
  filter_upwards [IsDiskSmirnov.smirnovBoundaryValue_eq_div hχ heq, hψ_nz, hχ.2.2.1]
    with t hdiv hψt hχt
  change Real.log ‖radialBoundaryValue ψ t‖ - Real.log ‖radialBoundaryValue χ t‖ =
    Real.log ‖smirnovBoundaryValue φ t‖
  rw [hdiv, norm_div, Real.log_div (norm_pos_iff.mpr hψt).ne' (norm_pos_iff.mpr hχt).ne']

/-- **Poisson--Log Pointwise Upper Bound for $N^+(\mathbb{D})$.** For every non-identically-zero
$\varphi \in N^+(\mathbb{D})$ and $w \in B(0, 1)$,
$\|\varphi(w)\| \le \exp\bigl(\int_{\mathbb{T}} P(w, \zeta)\,\log \|\varphi^*(\zeta)\|\,dm\bigr)$.
-/
theorem IsDiskSmirnov.norm_apply_le_exp_integral_poissonKernel_log {φ : ℂ → ℂ}
    (hφ : IsDiskSmirnov φ) (hne : ∃ z ∈ ball (0 : ℂ) 1, φ z ≠ 0)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖φ w‖ ≤
      Real.exp (∫ s : UnitAddCircle,
        poissonKernel 0 w (AddCircle.toCircle s : ℂ) *
          Real.log ‖smirnovBoundaryValue φ s‖ ∂volume) := by
  rcases hφ with ⟨ψ, χ, hχ, heq⟩
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    rcases hne with ⟨z, hz, hfz⟩
    exact hfz (by rw [heq z hz, h0, evalHInftyDisc_zero, zero_div])
  obtain ⟨hψ_nz, hψ_log⟩ := ae_ne_zero_and_integrable_log_of_ne_zero hψ_ne
  have hψ_bd := norm_le_exp_re_herglotzIntegralUnit hψ_ne hw
  rw [re_herglotzIntegralUnit hψ_log hw] at hψ_bd
  have hχ_bd := hχ.norm_evalHInftyDisc_eq_exp hw
  have hint_eq :
      (∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * Real.log ‖radialBoundaryValue ψ s‖) -
        (∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * Real.log ‖radialBoundaryValue χ s‖) =
      ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * Real.log ‖smirnovBoundaryValue φ s‖ := by
    have hsub := integral_sub (integrable_poissonKernel_smul hψ_log hw)
      (integrable_poissonKernel_smul hχ.2.2.2.1 hw)
    simp only [smul_eq_mul] at hsub
    rw [← hsub]
    refine integral_congr_ae ?_
    filter_upwards [IsDiskSmirnov.smirnovBoundaryValue_eq_div hχ heq, hψ_nz, hχ.2.2.1]
      with s hdiv hψs hχs
    change poissonKernel 0 w (toC s) * Real.log ‖radialBoundaryValue ψ s‖ -
      poissonKernel 0 w (toC s) * Real.log ‖radialBoundaryValue χ s‖ =
      poissonKernel 0 w (toC s) * Real.log ‖smirnovBoundaryValue φ s‖
    rw [hdiv, norm_div, Real.log_div (norm_pos_iff.mpr hψs).ne' (norm_pos_iff.mpr hχs).ne', mul_sub]
  rw [heq w hw, norm_div]
  calc ‖evalHInftyDisc ψ w‖ / ‖evalHInftyDisc χ w‖
      ≤ Real.exp (∫ s, poissonKernel 0 w (toC s) * Real.log ‖radialBoundaryValue ψ s‖) /
          Real.exp (∫ s, poissonKernel 0 w (toC s) * Real.log ‖radialBoundaryValue χ s‖) := by
        rw [← hχ_bd]; exact div_le_div_of_nonneg_right hψ_bd (norm_nonneg _)
    _ = Real.exp (∫ s, poissonKernel 0 w (toC s) * Real.log ‖smirnovBoundaryValue φ s‖) := by
        rw [← Real.exp_sub, hint_eq]

/-- **$L^\infty$ Smirnov Maximum Principle.** If $\varphi \in N^+(\mathbb{D})$ satisfies
$\|\varphi^*(t)\| \le M$ almost everywhere on $\mathbb{T}$ with $M \ge 0$, then
$\|\varphi(w)\| \le M$ for every $w \in B(0, 1)$. -/
theorem IsDiskSmirnov.norm_apply_le_of_ae_norm_smirnovBoundaryValue_le {φ : ℂ → ℂ}
    (hφ : IsDiskSmirnov φ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ᵐ t : UnitAddCircle ∂volume, ‖smirnovBoundaryValue φ t‖ ≤ M)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : ‖φ w‖ ≤ M := by
  by_cases hne : ∃ z ∈ ball (0 : ℂ) 1, φ z ≠ 0
  · have hlog := hφ.integrable_log_norm_smirnovBoundaryValue hne
    have hnz := hφ.ae_ne_zero hne
    have hM_pos : 0 < M := by
      have : NeZero (volume : Measure UnitAddCircle) :=
        ⟨by rw [haar_vol]; exact IsProbabilityMeasure.ne_zero _⟩
      obtain ⟨_, ht₀, hnt₀⟩ := (hbd.and hnz).exists
      exact (norm_pos_iff.mpr hnt₀).trans_le ht₀
    refine (hφ.norm_apply_le_exp_integral_poissonKernel_log hne hw).trans ?_
    rw [← Real.exp_log hM_pos]
    refine Real.exp_le_exp.mpr <| (integral_mono_ae (integrable_poissonKernel_smul hlog hw)
      ((continuous_integrable (continuous_poissonKernel_unit hw)).mul_const (Real.log M)) ?_
      ).trans_eq (by rw [integral_mul_const, integral_poissonKernel_unit hw, one_mul])
    filter_upwards [hbd, hnz] with s hs_le hs_nz
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (norm_pos_iff.mpr hs_nz) hs_le)
      (poissonKernel_unit_nonneg (mem_ball_zero_iff.mp hw).le s)
  · push Not at hne; rw [hne w hw, norm_zero]; exact hM

/-- Any Smirnov function $\varphi \in N^+(\mathbb{D})$ with essentially bounded boundary values
$\|\varphi^*\| \le M$ almost everywhere on $\mathbb{T}$ belongs to
$H^\infty_b(B(0, 1))$. -/
theorem IsDiskSmirnov.isBoundedHolomorphicOn_of_ae_norm_le {φ : ℂ → ℂ} (hφ : IsDiskSmirnov φ)
    {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ᵐ t : UnitAddCircle ∂volume, ‖smirnovBoundaryValue φ t‖ ≤ M) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1) φ :=
  isBoundedHolomorphicOn_iff.mpr ⟨hφ.differentiableOn, M, hM,
    fun _ hw ↦ hφ.norm_apply_le_of_ae_norm_smirnovBoundaryValue_le hM hbd hw⟩

/-- If $\psi, \chi \in H^\infty_b(B(0, 1))$ with $\chi$ outer satisfy
$\|\psi^*\| \le M \|\chi^*\|$ almost everywhere on $\mathbb{T}$, then $\psi / \chi$ belongs to
$H^\infty_b(B(0, 1))$ with norm at most $M$. -/
theorem IsOuterElement.div_of_ae_norm_le {ψ χ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hχ : IsOuterElement χ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖radialBoundaryValue ψ t‖ ≤ M * ‖radialBoundaryValue χ t‖) :
    ∃ q : HInftyBanachAlg (ball (0 : ℂ) 1), ‖q‖ ≤ M ∧ q * χ = ψ := by
  let φ : ℂ → ℂ := fun z ↦ evalHInftyDisc ψ z / evalHInftyDisc χ z
  have hφ : IsDiskSmirnov φ := ⟨ψ, χ, hχ, fun _ _ ↦ rfl⟩
  have hφ_bd : ∀ᵐ t : UnitAddCircle ∂volume, ‖smirnovBoundaryValue φ t‖ ≤ M := by
    filter_upwards [IsDiskSmirnov.smirnovBoundaryValue_eq_div hχ (fun _ _ ↦ rfl), hχ.2.2.1, hbd]
      with t hdiv hχt hle
    rw [hdiv, norm_div]; exact (div_le_iff₀ (norm_pos_iff.mpr hχt)).mpr hle
  have hnorm_le : ∀ w ∈ ball (0 : ℂ) 1, ‖φ w‖ ≤ M :=
    fun _ hw ↦ hφ.norm_apply_le_of_ae_norm_smirnovBoundaryValue_le hM hφ_bd hw
  let q : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    toHInftyBanachAlg (hφ.isBoundedHolomorphicOn_of_ae_norm_le hM hφ_bd)
  refine ⟨q, (BoundedContinuousFunction.norm_le hM).mpr fun z ↦ ?_,
    Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ ?_⟩
  · change ‖q.val z‖ ≤ M; rw [coe_toHInftyBanachAlg_apply]; exact hnorm_le z.val z.property
  · change q.val z * χ.val z = ψ.val z
    rw [coe_toHInftyBanachAlg_apply]; dsimp only [φ]
    rw [evalHInftyDisc_def, evalHInftyDisc_def, bcfZeroExtend_of_mem ψ.val z.property,
      bcfZeroExtend_of_mem χ.val z.property, div_mul_cancel₀ _ (hχ.apply_ne_zero z)]

private lemma diskIntegralMeanLp_rpow_eq_integral_unit {p r : ℝ} (hp : 0 < p) (f : ℂ → ℂ) :
    diskIntegralMeanLp p r f ^ p = ∫ t : UnitAddCircle, ‖f ((r : ℂ) * toC t)‖ ^ p ∂volume := by
  rw [diskIntegralMeanLp_def, ← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)),
    one_div_mul_cancel hp.ne', Real.rpow_one,
    ← UnitAddCircle.intervalIntegral_preimage 0
      (fun t : UnitAddCircle ↦ ‖f ((r : ℂ) * toC t)‖ ^ p), zero_add]
  have hcomp : ∀ x : ℝ, ‖f ((r : ℂ) * toC (x : UnitAddCircle))‖ ^ p =
      ‖f ((r : ℂ) * Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I))‖ ^ p := fun x ↦ by
    simp [toC, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  simp_rw [hcomp]
  rw [intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p)
      Real.two_pi_pos.ne',
    mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- **Smirnov Maximum Principle.** If $\varphi \in N^+(\mathbb{D})$ has boundary values
$\varphi^* \in L^p(\mathbb{T})$ for some $0 < p < \infty$, then $\varphi \in H^p(\mathbb{D})$ and
$\|\varphi\|_{H^p}^p \le \int_{\mathbb{T}} \|\varphi^*(t)\|^p\,dt$. -/
theorem IsDiskSmirnov.memDiskHardySpace_of_integrable_rpow {φ : ℂ → ℂ} (hφ : IsDiskSmirnov φ)
    {p : ℝ} (hp : 0 < p)
    (hint : Integrable (fun t : UnitAddCircle ↦ ‖smirnovBoundaryValue φ t‖ ^ p) volume) :
    MemDiskHardySpace φ p ∧
      ∀ hHp : MemDiskHardySpace φ p,
        ‖DiskHardySpace.ofMemDiskHardySpace hHp‖ ^ p ≤
          ∫ t : UnitAddCircle, ‖smirnovBoundaryValue φ t‖ ^ p ∂volume := by
  set I : ℝ := ∫ t : UnitAddCircle, ‖smirnovBoundaryValue φ t‖ ^ p ∂volume
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  by_cases hne : ∃ z ∈ ball (0 : ℂ) 1, φ z ≠ 0
  · have hlog := hφ.integrable_log_norm_smirnovBoundaryValue hne
    have hnz := hφ.ae_ne_zero hne
    have hjensen : ∀ w ∈ ball (0 : ℂ) 1, ‖φ w‖ ^ p ≤
        ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * ‖smirnovBoundaryValue φ s‖ ^ p := by
      intro w hw
      have hK_c := continuous_poissonKernel_unit hw
      let ρ : UnitAddCircle → ℝ≥0 := fun s ↦ ⟨poissonKernel 0 w (toC s),
        poissonKernel_unit_nonneg (mem_ball_zero_iff.mp hw).le s⟩
      have hρ_coe : ∀ s, (ρ s : ℝ) = poissonKernel 0 w (toC s) := fun _ ↦ rfl
      have hρ_aem : AEMeasurable ρ volume :=
        (continuous_real_toNNReal.comp hK_c).aemeasurable.congr <|
          Eventually.of_forall fun s ↦ NNReal.eq <|
            Real.coe_toNNReal _ (poissonKernel_unit_nonneg (mem_ball_zero_iff.mp hw).le s)
      let μw : Measure UnitAddCircle := volume.withDensity (fun s ↦ (ρ s : ℝ≥0∞))
      have hprob : IsProbabilityMeasure μw := ⟨by
        rw [withDensity_apply (fun s ↦ (ρ s : ℝ≥0∞)) MeasurableSet.univ, setLIntegral_univ,
          lintegral_coe_eq_integral ρ (continuous_integrable hK_c)]
        simp_rw [hρ_coe]; rw [integral_poissonKernel_unit hw, ENNReal.ofReal_one]⟩
      let f : UnitAddCircle → ℝ := fun s ↦ p * Real.log ‖smirnovBoundaryValue φ s‖
      have hf_int_μw : Integrable f μw := (integrable_withDensity_iff_integrable_smul₀ hρ_aem).mpr
        ((integrable_poissonKernel_smul (hlog.const_mul p) hw).congr
          (Eventually.of_forall fun s ↦ by
            dsimp only [f]; rw [smul_eq_mul, NNReal.smul_def, smul_eq_mul, hρ_coe]))
      have hexp_ae : (fun s ↦ Real.exp (f s)) =ᵐ[volume]
          fun s ↦ ‖smirnovBoundaryValue φ s‖ ^ p := hnz.mono fun s hs ↦ by
        dsimp only [f]; rw [mul_comm, Real.rpow_def_of_pos (norm_pos_iff.mpr hs)]
      have hexp_int_μw : Integrable (fun s ↦ Real.exp (f s)) μw :=
        (integrable_withDensity_iff_integrable_smul₀ hρ_aem).mpr <|
          (integrable_poissonKernel_smul hint hw).congr (hexp_ae.symm.mono fun s hs ↦ by
            dsimp only at hs ⊢; rw [smul_eq_mul, NNReal.smul_def, smul_eq_mul, hρ_coe, hs])
      have hj := convexOn_exp.map_integral_le (μ := μw) Real.continuous_exp.continuousOn
        isClosed_univ (Eventually.of_forall fun _ ↦ mem_univ _) hf_int_μw hexp_int_μw
      rw [integral_withDensity_eq_integral_smul₀ hρ_aem f,
        integral_withDensity_eq_integral_smul₀ hρ_aem (fun s ↦ Real.exp (f s))] at hj
      have hlhs_eq : Real.exp (∫ s : UnitAddCircle, ρ s • f s ∂volume) =
          Real.exp (∫ s : UnitAddCircle,
            poissonKernel 0 w (toC s) * Real.log ‖smirnovBoundaryValue φ s‖) ^ p := by
        rw [← Real.exp_mul, mul_comm _ p, ← integral_const_mul]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun s ↦ by
          dsimp only [f]; rw [NNReal.smul_def, smul_eq_mul, hρ_coe]; ring)
      have hrhs_eq : ∫ s : UnitAddCircle, ρ s • Real.exp (f s) ∂volume =
          ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * ‖smirnovBoundaryValue φ s‖ ^ p :=
        integral_congr_ae (hexp_ae.mono fun s hs ↦ by
          dsimp only at hs ⊢; rw [NNReal.smul_def, smul_eq_mul, hρ_coe, hs])
      calc ‖φ w‖ ^ p
          ≤ Real.exp (∫ s : UnitAddCircle,
              poissonKernel 0 w (toC s) * Real.log ‖smirnovBoundaryValue φ s‖) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _)
              (hφ.norm_apply_le_exp_integral_poissonKernel_log hne hw) hp.le
        _ ≤ ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * ‖smirnovBoundaryValue φ s‖ ^ p := by
            rwa [← hlhs_eq, ← hrhs_eq]
    have hmean_le : ∀ r ∈ Set.Ico (0 : ℝ) 1, diskIntegralMeanLp p r φ ≤ I ^ (1 / p) := fun r hr ↦ by
      have hslice_cont : Continuous (fun t : UnitAddCircle ↦ ‖φ ((r : ℂ) * toC t)‖ ^ p) :=
        ((hφ.differentiableOn.continuousOn.comp_continuous (continuous_const.mul continuous_toC)
          fun t ↦ mul_toCircle_mem_ball hr.1 hr.2 t).norm).rpow_const fun _ ↦ Or.inr hp.le
      let F : UnitAddCircle × UnitAddCircle → ℝ := fun q ↦
        poissonKernel 0 ((r : ℂ) * toC q.1) (toC q.2) * ‖smirnovBoundaryValue φ q.2‖ ^ p
      have hK_prod_cont : Continuous (fun q : UnitAddCircle × UnitAddCircle ↦
          poissonKernel 0 ((r : ℂ) * toC q.1) (toC q.2)) := by
        simp_rw [poissonKernel_def, sub_zero]
        refine Continuous.div ((continuous_norm.comp (continuous_toC.comp continuous_snd) |>.pow 2
          ).sub ((continuous_norm.comp (continuous_const.mul
            (continuous_toC.comp continuous_fst))).pow 2))
          (Continuous.pow (continuous_norm.comp ((continuous_toC.comp continuous_snd).sub
            (continuous_const.mul (continuous_toC.comp continuous_fst)))) 2) fun q ↦ ?_
        have htri := norm_sub_norm_le (toC q.2) ((r : ℂ) * toC q.1)
        rw [Circle.norm_coe, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg hr.1] at htri
        exact pow_ne_zero 2 (by linarith [hr.2])
      obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_prod_cont.continuousOn
      have hw_le : ∀ q : UnitAddCircle × UnitAddCircle, ‖(r : ℂ) * toC q.1‖ ≤ 1 := fun q ↦ by
        rw [norm_mul, Complex.norm_of_nonneg hr.1, Circle.norm_coe, mul_one]; exact hr.2.le
      have hF_int : Integrable F (volume.prod volume) :=
        ((hint.comp_snd volume).const_mul MK).mono'
          (hK_prod_cont.aestronglyMeasurable.mul hint.aestronglyMeasurable.comp_snd)
          (Eventually.of_forall fun q ↦ by
            have hK_nn' := poissonKernel_unit_nonneg (hw_le q) q.2
            have h1 := hMK q (mem_univ q); rw [Real.norm_of_nonneg hK_nn'] at h1
            dsimp only [F]
            rw [Real.norm_of_nonneg (mul_nonneg hK_nn' (Real.rpow_nonneg (norm_nonneg _) p))]
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) p))
      have hrhs_eval : ∫ s : UnitAddCircle, ∫ t : UnitAddCircle, F (t, s) = I := by
        simp_rw [show ∀ s : UnitAddCircle, (∫ t : UnitAddCircle, F (t, s)) =
            ‖smirnovBoundaryValue φ s‖ ^ p from fun s ↦ by
          have heq_t : (fun t : UnitAddCircle ↦ F (t, s)) = fun t ↦
              poissonKernel 0 ((r : ℂ) * toC s) (toC t) * ‖smirnovBoundaryValue φ s‖ ^ p :=
            funext fun t ↦ by dsimp [F]; rw [pk_symm_unit r t s]
          rw [heq_t, integral_mul_const,
            integral_poissonKernel_unit (mul_toCircle_mem_ball hr.1 hr.2 s), one_mul]]; rfl
      have hp_rpow : diskIntegralMeanLp p r φ ^ p ≤ I := by
        rw [diskIntegralMeanLp_rpow_eq_integral_unit hp]
        exact (integral_mono (continuous_integrable hslice_cont) hF_int.integral_prod_left
          fun t ↦ hjensen _ (mul_toCircle_mem_ball hr.1 hr.2 t)).trans_eq
          ((integral_integral_swap hF_int).trans hrhs_eval)
      exact (Real.rpow_le_rpow_iff (diskIntegralMeanLp_nonneg p r φ)
        (Real.rpow_nonneg hI_nn _) hp).mp (by
          rwa [← Real.rpow_mul hI_nn, one_div_mul_cancel hp.ne', Real.rpow_one])
    refine ⟨⟨hφ.differentiableOn, hp, I ^ (1 / p), Real.rpow_nonneg hI_nn _, hmean_le⟩,
      fun hHp ↦ (Real.rpow_le_rpow (DiskHardySpace.norm_nonneg_of_pos _)
        (DiskHardySpace.norm_ofMemDiskHardySpace_le_of_forall_le hHp
          (Real.rpow_nonneg hI_nn _) hmean_le)
        hp.le).trans_eq (by rw [← Real.rpow_mul hI_nn, one_div_mul_cancel hp.ne', Real.rpow_one])⟩
  · push Not at hne
    have hmean_zero : ∀ r ∈ Set.Ico (0 : ℝ) 1, diskIntegralMeanLp p r φ ≤ 0 := fun r hr ↦
      diskIntegralMeanLp_le_of_norm_le_const hp le_rfl fun θ _ ↦ by
        rw [hne _ (by rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2), norm_zero]
    refine ⟨⟨hφ.differentiableOn, hp, 0, le_rfl, hmean_zero⟩, fun hHp ↦ ?_⟩
    rw [le_antisymm (DiskHardySpace.norm_ofMemDiskHardySpace_le_of_forall_le hHp le_rfl hmean_zero)
      (DiskHardySpace.norm_nonneg_of_pos _), Real.zero_rpow hp.ne']; exact hI_nn

/-- Corollary of the Smirnov Maximum Principle at $p = 1$: if $\varphi \in N^+(\mathbb{D})$ has
integrable boundary values $\varphi^* \in L^1(\mathbb{T})$, then $\varphi \in H^1(\mathbb{D})$. -/
theorem IsDiskSmirnov.memDiskHardySpace_one_of_integrable {φ : ℂ → ℂ} (hφ : IsDiskSmirnov φ)
    (hint : Integrable (smirnovBoundaryValue φ) volume) : MemDiskHardySpace φ 1 :=
  (hφ.memDiskHardySpace_of_integrable_rpow zero_lt_one (by simpa using hint.norm)).1

/-- **Fatou Converse for $N^+(\mathbb{D}) \cap H^p(\mathbb{D})$.** If $\varphi \in N^+(\mathbb{D})$
belongs to $H^p(\mathbb{D})$, then $\|\varphi^*\|^p$ is integrable on $\mathbb{T}$ and
$\int_{\mathbb{T}} \|\varphi^*(t)\|^p\,dt \le \|\varphi\|_{H^p}^p$. -/
theorem IsDiskSmirnov.integrable_rpow_smirnovBoundaryValue_of_memDiskHardySpace {φ : ℂ → ℂ}
    (hφ : IsDiskSmirnov φ) {p : ℝ} (hHp : MemDiskHardySpace φ p) :
    Integrable (fun t : UnitAddCircle ↦ ‖smirnovBoundaryValue φ t‖ ^ p) volume ∧
      ∫ t : UnitAddCircle, ‖smirnovBoundaryValue φ t‖ ^ p ∂volume ≤
        ‖DiskHardySpace.ofMemDiskHardySpace hHp‖ ^ p := by
  have hp : 0 < p := hHp.pos
  have hmeas_rpow : AEStronglyMeasurable
      (fun t : UnitAddCircle ↦ ‖smirnovBoundaryValue φ t‖ ^ p) volume :=
    ((Real.continuous_rpow_const hp.le).comp continuous_norm).comp_aestronglyMeasurable
      hφ.aestronglyMeasurable_smirnovBoundaryValue
  have hcont : ∀ n : ℕ, Continuous (fun t : UnitAddCircle ↦ ‖φ ((radialSeq n : ℂ) * toC t)‖ ^ p) :=
    fun n ↦ ((hφ.differentiableOn.continuousOn.comp_continuous (continuous_const.mul continuous_toC)
      fun t ↦ mul_toCircle_mem_ball (radialSeq_nonneg n) (radialSeq_lt_one n) t).norm).rpow_const
      fun _ ↦ Or.inr hp.le
  have hslice_lint : ∀ n : ℕ,
      ∫⁻ t : UnitAddCircle, ENNReal.ofReal (‖φ ((radialSeq n : ℂ) * toC t)‖ ^ p) ≤
        ENNReal.ofReal (‖DiskHardySpace.ofMemDiskHardySpace hHp‖ ^ p) := fun n ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (continuous_integrable (hcont n))
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
      ← diskIntegralMeanLp_rpow_eq_integral_unit hp]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (diskIntegralMeanLp_nonneg p _ φ)
      (DiskHardySpace.diskIntegralMeanLp_le_norm_ofMemDiskHardySpace hHp
        ⟨radialSeq_nonneg n, radialSeq_lt_one n⟩) hp.le)
  have hlim_ae : ∀ᵐ t : UnitAddCircle ∂volume,
      ENNReal.ofReal (‖smirnovBoundaryValue φ t‖ ^ p) =
        liminf (fun n : ℕ ↦ ENNReal.ofReal (‖φ ((radialSeq n : ℂ) * toC t)‖ ^ p)) atTop := by
    filter_upwards [hφ.ae_tendsto_smirnovBoundaryValue] with t ht
    have hnt := ((Real.continuous_rpow_const hp.le).tendsto _).comp
      (tendsto_norm.comp (ht.comp tendsto_radialSeq_nhdsLT))
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnt).liminf_eq.symm
  have hlint_le :
      ∫⁻ t : UnitAddCircle, ENNReal.ofReal (‖smirnovBoundaryValue φ t‖ ^ p) ≤
        ENNReal.ofReal (‖DiskHardySpace.ofMemDiskHardySpace hHp‖ ^ p) :=
    calc ∫⁻ t : UnitAddCircle, ENNReal.ofReal (‖smirnovBoundaryValue φ t‖ ^ p)
        = ∫⁻ t : UnitAddCircle,
            liminf (fun n : ℕ ↦ ENNReal.ofReal (‖φ ((radialSeq n : ℂ) * toC t)‖ ^ p)) atTop :=
          lintegral_congr_ae hlim_ae
      _ ≤ liminf (fun n : ℕ ↦
            ∫⁻ t : UnitAddCircle, ENNReal.ofReal (‖φ ((radialSeq n : ℂ) * toC t)‖ ^ p)) atTop :=
          lintegral_liminf_le' fun n ↦
            ENNReal.measurable_ofReal.comp_aemeasurable (hcont n).aemeasurable
      _ ≤ ENNReal.ofReal (‖DiskHardySpace.ofMemDiskHardySpace hHp‖ ^ p) :=
          liminf_le_of_le (by isBoundedDefault) fun _ hb ↦ by
            obtain ⟨n, hn⟩ := hb.exists; exact hn.trans (hslice_lint n)
  have hint : Integrable (fun t : UnitAddCircle ↦ ‖smirnovBoundaryValue φ t‖ ^ p) volume :=
    ⟨hmeas_rpow, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) p)).mpr (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (DiskHardySpace.norm_nonneg_of_pos _) p),
    ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  exact hlint_le

/-- For $\varphi \in N^+(\mathbb{D})$ and $0 < p < \infty$, $\varphi \in H^p(\mathbb{D})$ if and
only if $\|\varphi^*\|^p \in L^1(\mathbb{T})$. -/
theorem IsDiskSmirnov.memDiskHardySpace_iff_integrable_rpow {φ : ℂ → ℂ} (hφ : IsDiskSmirnov φ)
    {p : ℝ} (hp : 0 < p) :
    MemDiskHardySpace φ p ↔
      Integrable (fun t : UnitAddCircle ↦ ‖smirnovBoundaryValue φ t‖ ^ p) volume :=
  ⟨fun hHp ↦ (hφ.integrable_rpow_smirnovBoundaryValue_of_memDiskHardySpace hHp).1,
   fun hint ↦ (hφ.memDiskHardySpace_of_integrable_rpow hp hint).1⟩

end SmirnovMaximumPrinciple
end Complex
