/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.OrthogonalPolynomials.CircleMeasure

import TauCeti.Analysis.Complex.Poisson.Basic

/-!
# Interior-Disc Hardy Space `H¹(𝔻; E)` and Poisson Majorization

Banach-space-valued Hardy space $\mathcal{H}_1(\mathbb{D}; E)$ on the open unit disc
$\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$, its vector-space and `H²`-product closure, and
Poisson integral representation and pointwise norm majorization (with doubling arc measures and
layer-cake maximal bounds in `PaperLib.Analysis.Complex.HardySpace.ArcMaximal`).

## Main declarations

* `Complex.IsInUnitDiskHardyOne`, `Complex.isInUnitDiskHardyOne_def`: interior-disc Hardy space
  $\mathcal{H}_1(\mathbb{D}; E)$, circle and `unitCircleMeasure` integrability, linear and
  continuous-linear-map closure, continuous-on-closed-disc criterion,
  `IsInUnitDiskHardy.toHardyOne`, `IsInUnitDiskHardy.mul`, and `IsInUnitDiskHardy.sq`.
* `Complex.IsInUnitDiskHardyOne.integral_poissonKernel_smul_unitCircleMeasure`,
  `Complex.IsInUnitDiskHardyOne.circleAverage_poissonKernel_smul`,
  `Complex.IsInUnitDiskHardyOne.norm_le_integral_poissonKernel_mul_unitCircleMeasure`,
  `Complex.IsInUnitDiskHardyOne.norm_le_circleAverage_poissonKernel_mul`,
  `Complex.integral_unitCircleMeasure_eq_circleLebesgueMeasure`,
  `Complex.IsInUnitDiskHardyOne.norm_le_integral_poissonKernel_mul_circleLebesgueMeasure`:
  Poisson integral representation and pointwise norm majorization for
  $\mathcal{H}_1(\mathbb{D}; E)$.

## References

* Roman Bessonov, *On rate of convergence for universality limits*, arXiv:2306.13722 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal NNReal

namespace Complex

/-! ### 1. Interior-Disc Hardy Space $\mathcal{H}_1(\mathbb{D}; E)$ -/

section HardyOneDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Membership in $\mathcal{H}_1(\mathbb{D}; E)$: holomorphic on `openUnitDisk`, uniformly bounded
concentric $L^1$ means, measurable integrable boundary trace on `unitCircleSet`, and $L^1$ radial
boundary convergence as `r → 1⁻`. -/
structure IsInUnitDiskHardyOne (F : ℂ → E) : Prop where
  differentiableOn : DifferentiableOn ℂ F openUnitDisk
  exists_norm_bound : ∃ M : ℝ, ∀ r : ℝ, 0 < r → r < 1 →
    (∫ θ in (0 : ℝ)..(2 * π), ‖F ((r : ℂ) * unitCircleParam θ)‖) ≤ M
  aestronglyMeasurable :
    AEStronglyMeasurable (fun θ : ℝ ↦ F (unitCircleParam θ)) (volume.restrict (Ioc 0 (2 * π)))
  integrableOn_norm :
    IntegrableOn (fun θ : ℝ ↦ ‖F (unitCircleParam θ)‖) (Ioc 0 (2 * π)) volume
  tendsto_radial_L1 : Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π),
      ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖) (𝓝[<] 1) (𝓝 0)

/-- Definitional characterization of `IsInUnitDiskHardyOne`. -/
theorem isInUnitDiskHardyOne_def (F : ℂ → E) : IsInUnitDiskHardyOne F ↔
    DifferentiableOn ℂ F openUnitDisk ∧
    (∃ M : ℝ, ∀ r : ℝ, 0 < r → r < 1 →
      (∫ θ in (0 : ℝ)..(2 * π), ‖F ((r : ℂ) * unitCircleParam θ)‖) ≤ M) ∧
    AEStronglyMeasurable (fun θ : ℝ ↦ F (unitCircleParam θ)) (volume.restrict (Ioc 0 (2 * π))) ∧
    IntegrableOn (fun θ : ℝ ↦ ‖F (unitCircleParam θ)‖) (Ioc 0 (2 * π)) volume ∧
    Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π),
        ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖) (𝓝[<] 1) (𝓝 0) :=
  ⟨fun h ↦ ⟨h.differentiableOn, h.exists_norm_bound, h.aestronglyMeasurable, h.integrableOn_norm,
      h.tendsto_radial_L1⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

private lemma vol_Ioc_ne_top : volume (Ioc (0 : ℝ) (2 * π)) ≠ ⊤ := by
  rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top

private lemma radial_cont_h1 {F : ℂ → E} (hd : DifferentiableOn ℂ F openUnitDisk)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : ℝ ↦ F ((r : ℂ) * unitCircleParam θ)) :=
  hd.continuousOn.comp_continuous (continuous_const.mul continuous_unitCircleParam) fun θ ↦ by
    rw [mem_openUnitDisk_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
      norm_unitCircleParam, mul_one]; exact hr1

private lemma integrableOn_radial_sub_h1 {F : ℂ → E} (hF : IsInUnitDiskHardyOne F)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntegrableOn (fun θ : ℝ ↦ ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖)
      (Ioc 0 (2 * π)) volume := by
  have hFr := radial_cont_h1 hF.differentiableOn hr0 hr1
  have hFi : IntegrableOn (fun θ ↦ F (unitCircleParam θ)) (Ioc 0 (2 * π)) volume :=
    (integrable_norm_iff hF.aestronglyMeasurable).mp hF.integrableOn_norm
  exact (hFr.integrableOn_Ioc.sub hFi).norm

private lemma tendsto_radial_l1_le {f : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hb : Tendsto b (𝓝[<] 1) (𝓝 0)) (hf0 : ∀ r θ, 0 ≤ f r θ)
    (hfg : ∀ r, 0 < r → r < 1 → ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 0 (2 * π)) volume ∧
      AEStronglyMeasurable (f r) (volume.restrict (Ioc 0 (2 * π))) ∧
      (∀ θ, f r θ ≤ g θ) ∧ (∫ θ in Ioc 0 (2 * π), g θ) = b r) :
    Tendsto (fun r ↦ ∫ θ in (0 : ℝ)..(2 * π), f r θ) (𝓝[<] 1) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun r ↦
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ hf0 r θ) ?_ hb
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
  obtain ⟨g, hgi, hfm, hle, heq⟩ := hfg r hr.1 hr.2
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← heq]
  exact setIntegral_mono_on (hgi.mono' hfm (ae_of_all _ fun θ ↦ by
    rw [Real.norm_of_nonneg (hf0 r θ)]; exact hle θ)) hgi measurableSet_Ioc fun θ _ ↦ hle θ

/-- Circle integrability of the boundary trace of an `IsInUnitDiskHardyOne` function. -/
theorem IsInUnitDiskHardyOne.integrableOn_circle {F : ℂ → E} (hF : IsInUnitDiskHardyOne F) :
    IntegrableOn (fun θ : ℝ ↦ F (unitCircleParam θ)) (Ioc 0 (2 * π)) volume :=
  (integrable_norm_iff hF.aestronglyMeasurable).mp hF.integrableOn_norm

/-- Bochner integrability of an `IsInUnitDiskHardyOne` function with respect to `unitCircleMeasure`.
-/
theorem IsInUnitDiskHardyOne.integrable_unitCircleMeasure {F : ℂ → E}
    (hF : IsInUnitDiskHardyOne F) : Integrable F unitCircleMeasure :=
  integrable_unitCircleMeasure_iff.mpr hF.integrableOn_circle

/-- Integrability of `z ↦ k z • F z` against `unitCircleMeasure` for continuous `k` on
`unitCircleSet`. -/
theorem IsInUnitDiskHardyOne.integrable_smul_unitCircleMeasure {F : ℂ → E}
    (hF : IsInUnitDiskHardyOne F) {k : ℂ → ℂ} (hk : ContinuousOn k unitCircleSet) :
    Integrable (fun z ↦ k z • F z) unitCircleMeasure := by
  obtain ⟨C, hC⟩ := isCompact_unitCircleSet.exists_bound_of_continuousOn hk
  have hcont := hk.comp_continuous continuous_unitCircleParam unitCircleParam_mem_unitCircleSet
  refine integrable_unitCircleMeasure_iff.mpr
    ((hF.integrableOn_circle.norm.const_mul (max C 0)).mono'
      (hcont.aestronglyMeasurable.smul hF.aestronglyMeasurable) (ae_of_all _ fun θ ↦ ?_))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right
    ((hC _ (unitCircleParam_mem_unitCircleSet θ)).trans (le_max_left _ _)) (norm_nonneg _)

/-- Integrability of `z ↦ k z • F z` against `unitCircleMeasure` for real continuous `k` on
`unitCircleSet`. -/
theorem IsInUnitDiskHardyOne.integrable_real_smul_unitCircleMeasure {F : ℂ → E}
    (hF : IsInUnitDiskHardyOne F) {k : ℂ → ℝ} (hk : ContinuousOn k unitCircleSet) :
    Integrable (fun z ↦ k z • F z) unitCircleMeasure := by
  have hkC : ContinuousOn (fun z ↦ (k z : ℂ)) unitCircleSet :=
    continuous_ofReal.continuousOn.comp hk fun _ hz ↦ mem_univ _
  simpa only [coe_smul] using hF.integrable_smul_unitCircleMeasure hkC

/-- The zero function belongs to `IsInUnitDiskHardyOne`. -/
theorem isInUnitDiskHardyOne_zero : IsInUnitDiskHardyOne (fun _ : ℂ ↦ (0 : E)) :=
  ⟨differentiableOn_const 0, ⟨0, fun _ _ _ ↦ by simp⟩, aestronglyMeasurable_const, by simp, by simp⟩

/-- Constant functions belong to `IsInUnitDiskHardyOne`. -/
theorem isInUnitDiskHardyOne_const (c : E) : IsInUnitDiskHardyOne (fun _ : ℂ ↦ c) :=
  ⟨differentiableOn_const c,
    ⟨2 * π * ‖c‖, fun _ _ _ ↦ by simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]⟩,
    aestronglyMeasurable_const, integrableOn_const vol_Ioc_ne_top, by simp⟩

/-- Sum closure of `IsInUnitDiskHardyOne`. -/
theorem IsInUnitDiskHardyOne.add {F G : ℂ → E} (hF : IsInUnitDiskHardyOne F)
    (hG : IsInUnitDiskHardyOne G) : IsInUnitDiskHardyOne (fun z ↦ F z + G z) := by
  obtain ⟨MF, hMF⟩ := hF.exists_norm_bound
  obtain ⟨MG, hMG⟩ := hG.exists_norm_bound
  refine ⟨hF.differentiableOn.add hG.differentiableOn, ⟨MF + MG, fun r hr0 hr1 ↦ ?_⟩,
    hF.aestronglyMeasurable.add hG.aestronglyMeasurable,
    (hF.integrableOn_norm.add hG.integrableOn_norm).mono'
      (hF.aestronglyMeasurable.add hG.aestronglyMeasurable).norm
      (ae_of_all _ fun θ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_add_le _ _),
    ?_⟩
  · have hFr := radial_cont_h1 hF.differentiableOn hr0.le hr1
    have hGr := radial_cont_h1 hG.differentiableOn hr0.le hr1
    have hFi := hFr.norm.intervalIntegrable (μ := volume) 0 (2 * π)
    have hGi := hGr.norm.intervalIntegrable (μ := volume) 0 (2 * π)
    have hle := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((hFr.add hGr).norm.intervalIntegrable _ _) (hFi.add hGi) fun θ _ ↦
        norm_add_le (F ((r : ℂ) * unitCircleParam θ)) (G ((r : ℂ) * unitCircleParam θ))
    rw [intervalIntegral.integral_add hFi hGi] at hle
    exact hle.trans (add_le_add (hMF r hr0 hr1) (hMG r hr0 hr1))
  · refine tendsto_radial_l1_le
      (by simpa using hF.tendsto_radial_L1.add hG.tendsto_radial_L1)
      (fun _ _ ↦ norm_nonneg _) fun r hr0 hr1 ↦ ?_
    have hFi := integrableOn_radial_sub_h1 hF hr0.le hr1
    have hGi := integrableOn_radial_sub_h1 hG hr0.le hr1
    refine ⟨_, hFi.add hGi, (((radial_cont_h1 hF.differentiableOn hr0.le hr1).add
      (radial_cont_h1 hG.differentiableOn hr0.le hr1)).aestronglyMeasurable.sub
      (hF.aestronglyMeasurable.add hG.aestronglyMeasurable)).norm,
      fun θ ↦ by rw [add_sub_add_comm]; exact norm_add_le _ _, by
        simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
        exact integral_add hFi hGi⟩

/-- Post-composition with a continuous `ℂ`-linear map preserves `IsInUnitDiskHardyOne`. -/
theorem IsInUnitDiskHardyOne.comp_continuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] (L : E →L[ℂ] E') {F : ℂ → E} (hF : IsInUnitDiskHardyOne F) :
    IsInUnitDiskHardyOne (L ∘ F) := by
  obtain ⟨M, hM⟩ := hF.exists_norm_bound
  refine ⟨L.differentiable.comp_differentiableOn hF.differentiableOn,
    ⟨‖L‖ * M, fun r hr0 hr1 ↦ ?_⟩,
    L.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable,
    (hF.integrableOn_norm.const_mul ‖L‖).mono'
      (L.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable).norm
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact L.le_opNorm _), ?_⟩
  · have hFr := radial_cont_h1 hF.differentiableOn hr0.le hr1
    refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((L.continuous.comp hFr).norm.intervalIntegrable _ _)
      ((hFr.norm.const_mul ‖L‖).intervalIntegrable _ _) fun θ _ ↦ L.le_opNorm _).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hM r hr0 hr1) (norm_nonneg _)
  · refine tendsto_radial_l1_le (by simpa using hF.tendsto_radial_L1.const_mul ‖L‖)
      (fun _ _ ↦ norm_nonneg _) fun r hr0 hr1 ↦ ?_
    refine ⟨_, (integrableOn_radial_sub_h1 hF hr0.le hr1).const_mul ‖L‖,
      (((L.continuous.comp (radial_cont_h1 hF.differentiableOn hr0.le hr1)).aestronglyMeasurable.sub
        (L.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable)).norm),
      fun θ ↦ by rw [Function.comp_apply, Function.comp_apply, ← map_sub]; exact L.le_opNorm _, by
        simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]; rw [integral_const_mul]⟩

/-- Complex scalar multiplication closure of `IsInUnitDiskHardyOne`. -/
theorem IsInUnitDiskHardyOne.smul {F : ℂ → E} (hF : IsInUnitDiskHardyOne F) (a : ℂ) :
    IsInUnitDiskHardyOne (fun z ↦ a • F z) :=
  hF.comp_continuousLinearMap (a • ContinuousLinearMap.id ℂ E)

/-- Negation closure of `IsInUnitDiskHardyOne`. -/
theorem IsInUnitDiskHardyOne.neg {F : ℂ → E} (hF : IsInUnitDiskHardyOne F) :
    IsInUnitDiskHardyOne (fun z ↦ -F z) := by simpa using hF.smul (-1 : ℂ)

/-- Difference closure of `IsInUnitDiskHardyOne`. -/
theorem IsInUnitDiskHardyOne.sub {F G : ℂ → E} (hF : IsInUnitDiskHardyOne F)
    (hG : IsInUnitDiskHardyOne G) : IsInUnitDiskHardyOne (fun z ↦ F z - G z) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

private lemma integral_norm_le_sqrt_two_pi_h1 {g : ℝ → ℝ} {B : ℝ}
    (hg1 : IntegrableOn (fun θ ↦ |g θ|) (Ioc 0 (2 * π)) volume)
    (hg2 : IntegrableOn (fun θ ↦ g θ ^ 2) (Ioc 0 (2 * π)) volume)
    (hB : ∫ θ in Ioc 0 (2 * π), g θ ^ 2 ≤ B) :
    ∫ θ in Ioc 0 (2 * π), |g θ| ≤ Real.sqrt (2 * π * B) := by
  set I₁ : ℝ := ∫ θ in Ioc 0 (2 * π), |g θ|
  set I₂ : ℝ := ∫ θ in Ioc 0 (2 * π), g θ ^ 2
  set c : ℝ := I₁ / (2 * π)
  have h0 : 0 ≤ ∫ θ in Ioc 0 (2 * π), (|g θ| - c) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : IntegrableOn (fun θ : ℝ ↦ g θ ^ 2 - 2 * c * |g θ|) (Ioc 0 (2 * π)) volume :=
    hg2.sub (hg1.const_mul (2 * c))
  rw [show (fun θ : ℝ ↦ (|g θ| - c) ^ 2) = fun θ ↦ (g θ ^ 2 - 2 * c * |g θ|) + c ^ 2 by
      ext θ; rw [sub_sq, sq_abs]; ring,
    integral_add hsub (integrableOn_const vol_Ioc_ne_top),
    integral_sub hg2 (hg1.const_mul (2 * c)), integral_const_mul, setIntegral_const, smul_eq_mul,
    Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal Real.two_pi_pos.le] at h0
  change 0 ≤ I₂ - 2 * c * I₁ + 2 * π * c ^ 2 at h0
  rw [show I₂ - 2 * c * I₁ + 2 * π * c ^ 2 = I₂ - I₁ ^ 2 / (2 * π) by
    dsimp only [c]; field_simp [Real.two_pi_pos.ne']; ring,
    sub_nonneg, div_le_iff₀ Real.two_pi_pos] at h0
  rw [← Real.sqrt_sq (show 0 ≤ I₁ from integral_nonneg fun _ ↦ abs_nonneg _)]
  exact Real.sqrt_le_sqrt ((by linarith : I₁ ^ 2 ≤ 2 * π * I₂).trans
    (mul_le_mul_of_nonneg_left hB Real.two_pi_pos.le))

private lemma integral_mul_le_sqrt_mul_sqrt_h1 {u v : ℝ → ℝ}
    (hum : AEStronglyMeasurable u (volume.restrict (Ioc 0 (2 * π))))
    (hvm : AEStronglyMeasurable v (volume.restrict (Ioc 0 (2 * π))))
    (hu : IntegrableOn (fun θ ↦ u θ ^ 2) (Ioc 0 (2 * π)) volume)
    (hv : IntegrableOn (fun θ ↦ v θ ^ 2) (Ioc 0 (2 * π)) volume) :
    IntegrableOn (fun θ ↦ |u θ * v θ|) (Ioc 0 (2 * π)) volume ∧
    ∫ θ in Ioc 0 (2 * π), |u θ * v θ| ≤
      Real.sqrt (∫ θ in Ioc 0 (2 * π), u θ ^ 2) * Real.sqrt (∫ θ in Ioc 0 (2 * π), v θ ^ 2) := by
  have hint : IntegrableOn (fun θ ↦ |u θ * v θ|) (Ioc 0 (2 * π)) volume := by
    refine ((hu.add hv).div_const 2).mono' ((hum.mul hvm).norm) (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
    change |u θ| * |v θ| ≤ (u θ ^ 2 + v θ ^ 2) / 2
    nlinarith [sq_nonneg (|u θ| - |v θ|), sq_abs (u θ), sq_abs (v θ)]
  refine ⟨hint, ?_⟩
  set A : ℝ := ∫ θ in Ioc 0 (2 * π), u θ ^ 2
  set B : ℝ := ∫ θ in Ioc 0 (2 * π), v θ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hApos
  · have hae : (fun θ ↦ u θ ^ 2) =ᵐ[volume.restrict (Ioc 0 (2 * π))] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hu).mp hA0.symm
    have h0 : ∫ θ in Ioc 0 (2 * π), |u θ * v θ| = 0 :=
      integral_eq_zero_of_ae (hae.mono fun θ hθ ↦ by
        have hθ' : u θ ^ 2 = 0 := hθ
        simp [sq_eq_zero_iff.mp hθ'])
    rw [h0]; positivity
  rcases hB.eq_or_lt with hB0 | hBpos
  · have hae : (fun θ ↦ v θ ^ 2) =ᵐ[volume.restrict (Ioc 0 (2 * π))] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hv).mp hB0.symm
    have h0 : ∫ θ in Ioc 0 (2 * π), |u θ * v θ| = 0 :=
      integral_eq_zero_of_ae (hae.mono fun θ hθ ↦ by
        have hθ' : v θ ^ 2 = 0 := hθ
        simp [sq_eq_zero_iff.mp hθ'])
    rw [h0]; positivity
  set α : ℝ := Real.sqrt B
  set β : ℝ := Real.sqrt A
  have hα : 0 < α := Real.sqrt_pos.mpr hBpos
  have hβ : 0 < β := Real.sqrt_pos.mpr hApos
  have hsq : 0 ≤ ∫ θ in Ioc 0 (2 * π), (α * |u θ| - β * |v θ|) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsplit : (fun θ ↦ (α * |u θ| - β * |v θ|) ^ 2) =
      (fun θ ↦ α ^ 2 * u θ ^ 2 + β ^ 2 * v θ ^ 2) - fun θ ↦ 2 * α * β * |u θ * v θ| := by
    ext θ; simp only [Pi.sub_apply, abs_mul]; ring_nf; rw [sq_abs, sq_abs]
  have hsum_int : IntegrableOn (fun θ ↦ α ^ 2 * u θ ^ 2 + β ^ 2 * v θ ^ 2)
      (Ioc 0 (2 * π)) volume := (hu.const_mul (α ^ 2)).add (hv.const_mul (β ^ 2))
  have hsub_int : ∫ θ in Ioc 0 (2 * π), (α * |u θ| - β * |v θ|) ^ 2 =
      (α ^ 2 * A + β ^ 2 * B) - 2 * α * β * ∫ θ in Ioc 0 (2 * π), |u θ * v θ| := by
    rw [hsplit]
    change ∫ θ in Ioc 0 (2 * π),
        ((fun θ ↦ α ^ 2 * u θ ^ 2 + β ^ 2 * v θ ^ 2) θ -
          (fun θ ↦ 2 * α * β * |u θ * v θ|) θ) = _
    rw [integral_sub hsum_int (hint.const_mul (2 * α * β))]
    change (∫ θ in Ioc 0 (2 * π), (fun θ ↦ α ^ 2 * u θ ^ 2) θ + (fun θ ↦ β ^ 2 * v θ ^ 2) θ) -
        ∫ θ in Ioc 0 (2 * π), (2 * α * β) * |u θ * v θ| = _
    rw [integral_add (hu.const_mul (α ^ 2)) (hv.const_mul (β ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hsq' : 0 ≤ α ^ 2 * A + β ^ 2 * B - 2 * α * β * ∫ θ in Ioc 0 (2 * π), |u θ * v θ| :=
    hsub_int ▸ hsq
  rw [Real.sq_sqrt hB, Real.sq_sqrt hA] at hsq'
  have hmul : 2 * α * β * ∫ θ in Ioc 0 (2 * π), |u θ * v θ| ≤ 2 * α * β * (β * α) := by
    calc 2 * α * β * ∫ θ in Ioc 0 (2 * π), |u θ * v θ|
      _ ≤ B * A + A * B := by linarith
      _ = 2 * (α ^ 2 * β ^ 2) := by rw [Real.sq_sqrt hB, Real.sq_sqrt hA]; ring
      _ = 2 * α * β * (β * α) := by ring
  exact le_of_mul_le_mul_left hmul (by positivity)

private lemma integrableOn_radial_sub_sq_h1 {F : ℂ → E} (hF : IsInUnitDiskHardy F)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntegrableOn (fun θ : ℝ ↦ ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2)
      (Ioc 0 (2 * π)) volume := by
  have hFr := radial_cont_h1 hF.differentiableOn hr0 hr1
  refine (((hFr.norm.pow 2).integrableOn_Ioc.add hF.integrableOn_norm_sq).const_mul 2).mono'
    ((hFr.aestronglyMeasurable.sub hF.aestronglyMeasurable).norm.pow 2) (ae_of_all _ fun θ ↦ ?_)
  change ‖‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2‖ ≤
    2 * (‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2 + ‖F (unitCircleParam θ)‖ ^ 2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle := norm_sub_le (F ((r : ℂ) * unitCircleParam θ)) (F (unitCircleParam θ))
  nlinarith [sq_nonneg (‖F ((r : ℂ) * unitCircleParam θ)‖ - ‖F (unitCircleParam θ)‖),
    norm_nonneg (F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ))]

private lemma integral_norm_sq_le_bound_h1 {F : ℂ → E} (hF : IsInUnitDiskHardy F)
    {M : ℝ} (hM : ∀ r : ℝ, 0 < r → r < 1 →
      (∫ θ in (0 : ℝ)..(2 * π), ‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2) ≤ M) :
    ∫ θ in Ioc 0 (2 * π), ‖F (unitCircleParam θ)‖ ^ 2 ≤ max M 0 := by
  set L : ℝ := ∫ θ in Ioc 0 (2 * π), ‖F (unitCircleParam θ)‖ ^ 2
  have hL0 : 0 ≤ L := integral_nonneg fun _ ↦ sq_nonneg _
  have hL_le : ∀ ε : ℝ, 0 < ε → L ≤ (Real.sqrt (max M 0) + ε) ^ 2 := by
    intro ε hε
    have hlim := hF.tendsto_radial_L2.eventually (gt_mem_nhds (sq_pos_of_pos hε))
    have hmem : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
    obtain ⟨r, ⟨hr0, hr1⟩, hr_lt⟩ := (hmem.and hlim).exists
    have hFr := radial_cont_h1 hF.differentiableOn hr0.le hr1
    have hFi : IntegrableOn (fun θ ↦ ‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2)
        (Ioc 0 (2 * π)) volume := (hFr.norm.pow 2).integrableOn_Ioc
    have hsub := integrableOn_radial_sub_sq_h1 hF hr0.le hr1
    obtain ⟨hcs_int, hcs⟩ := integral_mul_le_sqrt_mul_sqrt_h1
      hFr.norm.aestronglyMeasurable
      (hFr.aestronglyMeasurable.sub hF.aestronglyMeasurable).norm hFi hsub
    have hbd1 : ∫ θ in Ioc 0 (2 * π), ‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2 ≤ max M 0 := by
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact (hM r hr0 hr1).trans (le_max_left _ _)
    have hbd2 : ∫ θ in Ioc 0 (2 * π),
        ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2 ≤ ε ^ 2 := by
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact hr_lt.le
    have hmaj : IntegrableOn (fun θ ↦ (‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2 +
        2 * |‖F ((r : ℂ) * unitCircleParam θ)‖ *
          ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖|) +
        ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2) (Ioc 0 (2 * π)) volume :=
      (hFi.add (hcs_int.const_mul 2)).add hsub
    have hmono : L ≤ ∫ θ in Ioc 0 (2 * π), ((‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2 +
        2 * |‖F ((r : ℂ) * unitCircleParam θ)‖ *
          ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖|) +
        ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2) := by
      refine setIntegral_mono_on hF.integrableOn_norm_sq hmaj measurableSet_Ioc fun θ _ ↦ ?_
      have hnt : ‖F (unitCircleParam θ)‖ ≤
          ‖F ((r : ℂ) * unitCircleParam θ)‖ +
            ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ := by
        simpa [sub_sub_cancel, norm_sub_rev] using
          norm_add_le (F ((r : ℂ) * unitCircleParam θ))
            (F (unitCircleParam θ) - F ((r : ℂ) * unitCircleParam θ))
      have hab : |‖F ((r : ℂ) * unitCircleParam θ)‖ *
          ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖| =
          ‖F ((r : ℂ) * unitCircleParam θ)‖ *
            ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ :=
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [hab]
      nlinarith [norm_nonneg (F (unitCircleParam θ)),
        norm_nonneg (F ((r : ℂ) * unitCircleParam θ)),
        norm_nonneg (F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ))]
    have hsplit_int : ∫ θ in Ioc 0 (2 * π), ((‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2 +
        2 * |‖F ((r : ℂ) * unitCircleParam θ)‖ *
          ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖|) +
        ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2) =
        ((∫ θ in Ioc 0 (2 * π), ‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2) +
          2 * ∫ θ in Ioc 0 (2 * π), |‖F ((r : ℂ) * unitCircleParam θ)‖ *
            ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖|) +
        ∫ θ in Ioc 0 (2 * π), ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2 := by
      have h12' : IntegrableOn (fun θ ↦ 2 * |‖F ((r : ℂ) * unitCircleParam θ)‖ *
          ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖|)
          (Ioc 0 (2 * π)) volume := hcs_int.const_mul 2
      have h12 : IntegrableOn (fun θ ↦ ‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2 +
          2 * |‖F ((r : ℂ) * unitCircleParam θ)‖ *
            ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖|)
          (Ioc 0 (2 * π)) volume := hFi.add h12'
      have ha : ∫ θ in Ioc 0 (2 * π), ((fun θ ↦ ‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2 +
            2 * |‖F ((r : ℂ) * unitCircleParam θ)‖ *
              ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖|) θ +
            (fun θ ↦ ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2) θ) =
          (∫ θ in Ioc 0 (2 * π), ‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2 +
            2 * |‖F ((r : ℂ) * unitCircleParam θ)‖ *
              ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖|) +
          ∫ θ in Ioc 0 (2 * π), ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2 :=
        integral_add h12 hsub
      have hb : ∫ θ in Ioc 0 (2 * π), ((fun θ ↦ ‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2) θ +
            (fun θ ↦ 2 * |‖F ((r : ℂ) * unitCircleParam θ)‖ *
              ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖|) θ) =
          (∫ θ in Ioc 0 (2 * π), ‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2) +
          ∫ θ in Ioc 0 (2 * π), 2 * |‖F ((r : ℂ) * unitCircleParam θ)‖ *
            ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖| :=
        integral_add hFi h12'
      rw [ha, hb, integral_const_mul]
    rw [hsplit_int] at hmono
    have hcs' : ∫ θ in Ioc 0 (2 * π), |‖F ((r : ℂ) * unitCircleParam θ)‖ *
        ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖| ≤
        Real.sqrt (max M 0) * ε :=
      hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hbd1)
        ((Real.sqrt_le_sqrt hbd2).trans_eq (Real.sqrt_sq hε.le)) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))
    have hsq_m : Real.sqrt (max M 0) ^ 2 = max M 0 := Real.sq_sqrt (le_max_right _ _)
    calc L ≤ ((∫ θ in Ioc 0 (2 * π), ‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2) +
          2 * ∫ θ in Ioc 0 (2 * π), |‖F ((r : ℂ) * unitCircleParam θ)‖ *
            ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖|) +
        ∫ θ in Ioc 0 (2 * π), ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2 :=
          hmono
      _ ≤ (max M 0 + 2 * (Real.sqrt (max M 0) * ε)) + ε ^ 2 := by gcongr
      _ = (Real.sqrt (max M 0) + ε) ^ 2 := by rw [add_sq, hsq_m]; ring
  have hle_sqrt : Real.sqrt L ≤ Real.sqrt (max M 0) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact (Real.sqrt_le_sqrt (hL_le ε hε)).trans_eq (Real.sqrt_sq (by positivity))
  calc L = (Real.sqrt L) ^ 2 := (Real.sq_sqrt hL0).symm
    _ ≤ (Real.sqrt (max M 0)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_sqrt 2
    _ = max M 0 := Real.sq_sqrt (le_max_right _ _)

/-- **Embedding $\mathcal{H}_2(\mathbb{D}; E) \subseteq \mathcal{H}_1(\mathbb{D}; E)$**: every
function in `IsInUnitDiskHardy` belongs to `IsInUnitDiskHardyOne`. -/
theorem IsInUnitDiskHardy.toHardyOne {F : ℂ → E} (hF : IsInUnitDiskHardy F) :
    IsInUnitDiskHardyOne F := by
  obtain ⟨M, hM⟩ := hF.exists_norm_sq_bound
  refine ⟨hF.differentiableOn, ⟨Real.sqrt (2 * π * max M 0), fun r hr0 hr1 ↦ ?_⟩,
    hF.aestronglyMeasurable, hF.integrableOn_circle.norm, ?_⟩
  · have hFr := radial_cont_h1 hF.differentiableOn hr0.le hr1
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine (integral_congr_ae (ae_of_all _ fun θ ↦ (abs_of_nonneg (norm_nonneg _)).symm)).trans_le
      (integral_norm_le_sqrt_two_pi_h1 hFr.norm.abs.integrableOn_Ioc
        (hFr.norm.pow 2).integrableOn_Ioc ?_)
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact (hM r hr0 hr1).trans (le_max_left _ _)
  · have hlim_top : Tendsto (fun r : ℝ ↦ Real.sqrt (2 * π * ∫ θ in (0 : ℝ)..(2 * π),
        ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2)) (𝓝[<] 1) (𝓝 0) := by
      simpa using (hF.tendsto_radial_L2.const_mul (2 * π)).sqrt
    refine squeeze_zero' (Eventually.of_forall fun r ↦
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _) ?_ hlim_top
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    have hFr := radial_cont_h1 hF.differentiableOn hr.1.le hr.2
    have hdiff_sq := integrableOn_radial_sub_sq_h1 hF hr.1.le hr.2
    have hdiff_l1 : IntegrableOn (fun θ ↦
        |‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖|) (Ioc 0 (2 * π)) volume :=
      ((hFr.integrableOn_Ioc.sub hF.integrableOn_circle).norm).abs
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine (integral_congr_ae (ae_of_all _ fun θ ↦ (abs_of_nonneg (norm_nonneg _)).symm)).trans_le
      (integral_norm_le_sqrt_two_pi_h1 hdiff_l1 hdiff_sq le_rfl)

/-- **Sufficient criterion for $\mathcal{H}_1(\mathbb{D}; E)$**: continuous on `closedUnitDisk` and
holomorphic on `openUnitDisk`. -/
theorem isInUnitDiskHardyOne_of_continuousOn_closedBall {F : ℂ → E}
    (hc : ContinuousOn F closedUnitDisk) (hd : DifferentiableOn ℂ F openUnitDisk) :
    IsInUnitDiskHardyOne F :=
  (isInUnitDiskHardy_of_continuousOn_closedBall hc hd).toHardyOne

/-- **Product closure $\mathcal{H}_2(\mathbb{D}; \mathbb{C}) \cdot
\mathcal{H}_2(\mathbb{D}; \mathbb{C}) \subseteq \mathcal{H}_1(\mathbb{D}; \mathbb{C})$**:
the pointwise product of two scalar `H²` functions lies in `H¹`. -/
theorem IsInUnitDiskHardy.mul {F G : ℂ → ℂ} (hF : IsInUnitDiskHardy F)
    (hG : IsInUnitDiskHardy G) : IsInUnitDiskHardyOne (fun z ↦ F z * G z) := by
  obtain ⟨MF, hMF⟩ := hF.exists_norm_sq_bound
  obtain ⟨MG, hMG⟩ := hG.exists_norm_sq_bound
  have hF_bd : ∫ θ in Ioc 0 (2 * π), ‖F (unitCircleParam θ)‖ ^ 2 ≤ max MF 0 :=
    integral_norm_sq_le_bound_h1 hF hMF
  refine ⟨hF.differentiableOn.mul hG.differentiableOn, ⟨(MF + MG) / 2, fun r hr0 hr1 ↦ ?_⟩,
    hF.aestronglyMeasurable.mul hG.aestronglyMeasurable, ?_, ?_⟩
  · have hFr := radial_cont_h1 hF.differentiableOn hr0.le hr1
    have hGr := radial_cont_h1 hG.differentiableOn hr0.le hr1
    have hFi := (hFr.norm.pow 2).intervalIntegrable (μ := volume) 0 (2 * π)
    have hGi := (hGr.norm.pow 2).intervalIntegrable (μ := volume) 0 (2 * π)
    have hle := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((hFr.mul hGr).norm.intervalIntegrable _ _) ((hFi.add hGi).div_const 2) fun θ _ ↦ by
        change ‖F ((r : ℂ) * unitCircleParam θ) * G ((r : ℂ) * unitCircleParam θ)‖ ≤
          (‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2 + ‖G ((r : ℂ) * unitCircleParam θ)‖ ^ 2) / 2
        rw [norm_mul]
        nlinarith [sq_nonneg (‖F ((r : ℂ) * unitCircleParam θ)‖ -
          ‖G ((r : ℂ) * unitCircleParam θ)‖)]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hFi hGi] at hle
    exact hle.trans (div_le_div_of_nonneg_right (add_le_add (hMF r hr0 hr1) (hMG r hr0 hr1))
      two_pos.le)
  · refine ((hF.integrableOn_norm_sq.add hG.integrableOn_norm_sq).div_const 2).mono'
      (hF.aestronglyMeasurable.mul hG.aestronglyMeasurable).norm (ae_of_all _ fun θ ↦ ?_)
    change ‖‖F (unitCircleParam θ) * G (unitCircleParam θ)‖‖ ≤
      (‖F (unitCircleParam θ)‖ ^ 2 + ‖G (unitCircleParam θ)‖ ^ 2) / 2
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
    nlinarith [sq_nonneg (‖F (unitCircleParam θ)‖ - ‖G (unitCircleParam θ)‖)]
  · set b : ℝ → ℝ := fun r ↦
      Real.sqrt (∫ θ in (0 : ℝ)..(2 * π),
        ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2) *
        Real.sqrt (max MG 0) +
      Real.sqrt (max MF 0) * Real.sqrt (∫ θ in (0 : ℝ)..(2 * π),
        ‖G ((r : ℂ) * unitCircleParam θ) - G (unitCircleParam θ)‖ ^ 2)
    have hb : Tendsto b (𝓝[<] 1) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ Real.sqrt (∫ θ in (0 : ℝ)..(2 * π),
          ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2) * Real.sqrt (max MG 0))
          (𝓝[<] 1) (𝓝 0) := by
        simpa using hF.tendsto_radial_L2.sqrt.mul_const _
      have h2 : Tendsto (fun r : ℝ ↦ Real.sqrt (max MF 0) * Real.sqrt (∫ θ in (0 : ℝ)..(2 * π),
          ‖G ((r : ℂ) * unitCircleParam θ) - G (unitCircleParam θ)‖ ^ 2))
          (𝓝[<] 1) (𝓝 0) := by
        simpa using hG.tendsto_radial_L2.sqrt.const_mul _
      simpa [b] using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun r ↦
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _) ?_ hb
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    have hFr := radial_cont_h1 hF.differentiableOn hr.1.le hr.2
    have hGr := radial_cont_h1 hG.differentiableOn hr.1.le hr.2
    have hFsub_sq := integrableOn_radial_sub_sq_h1 hF hr.1.le hr.2
    have hGsub_sq := integrableOn_radial_sub_sq_h1 hG hr.1.le hr.2
    obtain ⟨hi1, hcs1⟩ := integral_mul_le_sqrt_mul_sqrt_h1
      (hFr.aestronglyMeasurable.sub hF.aestronglyMeasurable).norm
      hGr.norm.aestronglyMeasurable hFsub_sq (hGr.norm.pow 2).integrableOn_Ioc
    obtain ⟨hi2, hcs2⟩ := integral_mul_le_sqrt_mul_sqrt_h1
      hF.aestronglyMeasurable.norm
      (hGr.aestronglyMeasurable.sub hG.aestronglyMeasurable).norm
      hF.integrableOn_norm_sq hGsub_sq
    have hprod_le : ∀ θ,
        ‖F ((r : ℂ) * unitCircleParam θ) * G ((r : ℂ) * unitCircleParam θ) -
          F (unitCircleParam θ) * G (unitCircleParam θ)‖ ≤
        |‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ *
          ‖G ((r : ℂ) * unitCircleParam θ)‖| +
        |‖F (unitCircleParam θ)‖ *
          ‖G ((r : ℂ) * unitCircleParam θ) - G (unitCircleParam θ)‖| := fun θ ↦ by
      have hid : F ((r : ℂ) * unitCircleParam θ) * G ((r : ℂ) * unitCircleParam θ) -
          F (unitCircleParam θ) * G (unitCircleParam θ) =
          (F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)) *
            G ((r : ℂ) * unitCircleParam θ) +
          F (unitCircleParam θ) *
            (G ((r : ℂ) * unitCircleParam θ) - G (unitCircleParam θ)) := by ring
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hint_lhs : IntegrableOn (fun θ ↦
        ‖F ((r : ℂ) * unitCircleParam θ) * G ((r : ℂ) * unitCircleParam θ) -
          F (unitCircleParam θ) * G (unitCircleParam θ)‖) (Ioc 0 (2 * π)) volume := by
      refine (hi1.add hi2).mono' (((hFr.mul hGr).aestronglyMeasurable.sub
        (hF.aestronglyMeasurable.mul hG.aestronglyMeasurable)).norm) (ae_of_all _ fun θ ↦ ?_)
      change ‖‖F ((r : ℂ) * unitCircleParam θ) * G ((r : ℂ) * unitCircleParam θ) -
        F (unitCircleParam θ) * G (unitCircleParam θ)‖‖ ≤ _
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hprod_le θ
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hmono := setIntegral_mono_on hint_lhs (hi1.add hi2) measurableSet_Ioc fun θ _ ↦
      hprod_le θ
    have hsum_eq :
        ∫ θ in Ioc 0 (2 * π),
          (|‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ *
              ‖G ((r : ℂ) * unitCircleParam θ)‖| +
            |‖F (unitCircleParam θ)‖ *
              ‖G ((r : ℂ) * unitCircleParam θ) - G (unitCircleParam θ)‖|) =
          (∫ θ in Ioc 0 (2 * π),
            |‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ *
              ‖G ((r : ℂ) * unitCircleParam θ)‖|) +
          ∫ θ in Ioc 0 (2 * π),
            |‖F (unitCircleParam θ)‖ *
              ‖G ((r : ℂ) * unitCircleParam θ) - G (unitCircleParam θ)‖| :=
      integral_add hi1 hi2
    have hGr_bd : ∫ θ in Ioc 0 (2 * π), ‖G ((r : ℂ) * unitCircleParam θ)‖ ^ 2 ≤ max MG 0 := by
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact (hMG r hr.1 hr.2).trans (le_max_left _ _)
    have hterm1 : ∫ θ in Ioc 0 (2 * π),
        |‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ *
          ‖G ((r : ℂ) * unitCircleParam θ)‖| ≤
        Real.sqrt (∫ θ in (0 : ℝ)..(2 * π),
          ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2) *
          Real.sqrt (max MG 0) := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact hcs1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hGr_bd) (Real.sqrt_nonneg _))
    have hterm2 : ∫ θ in Ioc 0 (2 * π),
        |‖F (unitCircleParam θ)‖ *
          ‖G ((r : ℂ) * unitCircleParam θ) - G (unitCircleParam θ)‖| ≤
        Real.sqrt (max MF 0) * Real.sqrt (∫ θ in (0 : ℝ)..(2 * π),
          ‖G ((r : ℂ) * unitCircleParam θ) - G (unitCircleParam θ)‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact hcs2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hF_bd) (Real.sqrt_nonneg _))
    calc ∫ θ in Ioc 0 (2 * π),
          ‖F ((r : ℂ) * unitCircleParam θ) * G ((r : ℂ) * unitCircleParam θ) -
            F (unitCircleParam θ) * G (unitCircleParam θ)‖
      _ ≤ ∫ θ in Ioc 0 (2 * π),
            (|‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ *
                ‖G ((r : ℂ) * unitCircleParam θ)‖| +
              |‖F (unitCircleParam θ)‖ *
                ‖G ((r : ℂ) * unitCircleParam θ) - G (unitCircleParam θ)‖|) := hmono
      _ = (∫ θ in Ioc 0 (2 * π),
            |‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ *
              ‖G ((r : ℂ) * unitCircleParam θ)‖|) +
          ∫ θ in Ioc 0 (2 * π),
            |‖F (unitCircleParam θ)‖ *
              ‖G ((r : ℂ) * unitCircleParam θ) - G (unitCircleParam θ)‖| := hsum_eq
      _ ≤ b r := add_le_add hterm1 hterm2

/-- **Square closure**: if `F ∈ IsInUnitDiskHardy`, then `z ↦ F z ^ 2` lies in
`IsInUnitDiskHardyOne`. -/
theorem IsInUnitDiskHardy.sq {F : ℂ → ℂ} (hF : IsInUnitDiskHardy F) :
    IsInUnitDiskHardyOne (fun z ↦ F z ^ 2) := by
  have h := hF.mul hF
  have heq : (fun z ↦ F z * F z) = (fun z ↦ F z ^ 2) := funext fun z ↦ (pow_two (F z)).symm
  exact heq ▸ h

end HardyOneDefs

/-! ### 2. Poisson Integral Representation and Majorization for $\mathcal{H}_1(\mathbb{D}; E)$ -/

section PoissonMajorization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma norm_integral_real_smul_le {a : ℝ → ℝ} {b : ℝ → E} {B : ℝ}
    (hint : IntegrableOn (fun θ ↦ a θ • b θ) (Ioc 0 (2 * π)) volume)
    (hb : IntegrableOn (fun θ ↦ ‖b θ‖) (Ioc 0 (2 * π)) volume)
    (hB : ∀ θ ∈ Ioc 0 (2 * π), |a θ| ≤ B) :
    ‖∫ θ in Ioc 0 (2 * π), a θ • b θ‖ ≤ B * ∫ θ in Ioc 0 (2 * π), ‖b θ‖ :=
  (norm_integral_le_integral_norm _).trans <|
    (setIntegral_mono_on hint.norm (hb.const_mul B) measurableSet_Ioc fun θ hθ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB θ hθ) (norm_nonneg _)).trans_eq
      (integral_const_mul _ _)

private lemma tendsto_radial_real_kernel_integral_h1 {F : ℂ → E} (hF : IsInUnitDiskHardyOne F)
    {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) {k : ℝ → ℂ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc r₀ 1 ×ˢ unitCircleSet)) :
    Tendsto (fun r : ℝ ↦ (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
        k r (unitCircleParam θ) • F ((r : ℂ) * unitCircleParam θ))
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ z, k 1 z • F z ∂unitCircleMeasure)) := by
  have hk1 : ContinuousOn (k 1) unitCircleSet :=
    hk.comp (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨⟨hr₀1.le, le_rfl⟩, hz⟩
  obtain ⟨B₁, hB₁⟩ := isCompact_unitCircleSet.exists_bound_of_continuousOn hk1
  set K₁ : ℝ := max B₁ 1
  have hK₁ : 0 < K₁ := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨M, hM⟩ := hF.exists_norm_bound
  set M₀ : ℝ := max M 1
  have hM₀ : 0 < M₀ := zero_lt_one.trans_le (le_max_right _ _)
  rw [integral_unitCircleMeasure_eq, Metric.tendsto_nhds]
  intro ε hε
  have hε1 : 0 < ε * π / M₀ := div_pos (mul_pos hε Real.pi_pos) hM₀
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_unitCircleSet).uniformContinuousOn_of_continuous hk)
    (ε * π / M₀) hε1
  have hL1 := hF.tendsto_radial_L1.eventually <|
    gt_mem_nhds (div_pos (mul_pos hε Real.pi_pos) (mul_pos (by norm_num : (0 : ℝ) < 2) hK₁))
  filter_upwards [Ioo_mem_nhdsLT (max_lt hr₀1 (sub_lt_self 1 hδ0)), hL1] with r hr hrL1
  have hrr₀ : r₀ < r := (le_max_left _ _).trans_lt hr.1
  have hr0 : 0 < r := hr₀0.trans hrr₀
  have hrδ : 1 - r < δ := by linarith [(le_max_right r₀ (1 - δ)).trans_lt hr.1]
  let fr : ℝ → E := fun θ ↦ F ((r : ℂ) * unitCircleParam θ)
  let f1 : ℝ → E := fun θ ↦ F (unitCircleParam θ)
  let kr : ℝ → ℝ := fun θ ↦ k r (unitCircleParam θ)
  let k1 : ℝ → ℝ := fun θ ↦ k 1 (unitCircleParam θ)
  have hkr_c : Continuous kr := (hk.comp (continuousOn_const.prodMk continuousOn_id)
    fun z hz ↦ ⟨⟨hrr₀.le, hr.2.le⟩, hz⟩).comp_continuous
    continuous_unitCircleParam unitCircleParam_mem_unitCircleSet
  have hk1_c : Continuous k1 :=
    hk1.comp_continuous continuous_unitCircleParam unitCircleParam_mem_unitCircleSet
  have hFr : Continuous fr := radial_cont_h1 hF.differentiableOn hr0.le hr.2
  have hint1 : IntegrableOn (fun θ ↦ kr θ • fr θ) (Ioc 0 (2 * π)) volume :=
    (hkr_c.smul hFr).integrableOn_Ioc
  have hint2 : IntegrableOn (fun θ ↦ k1 θ • f1 θ) (Ioc 0 (2 * π)) volume :=
    integrable_unitCircleMeasure_iff.mp (hF.integrable_real_smul_unitCircleMeasure hk1)
  have hp1 : IntegrableOn (fun θ ↦ (kr θ - k1 θ) • fr θ) (Ioc 0 (2 * π)) volume :=
    ((hkr_c.sub hk1_c).smul hFr).integrableOn_Ioc
  have hp2 : IntegrableOn (fun θ ↦ k1 θ • (fr θ - f1 θ)) (Ioc 0 (2 * π)) volume :=
    ((hk1_c.smul hFr).integrableOn_Ioc.sub hint2).congr (ae_of_all _ fun θ ↦ (smul_sub _ _ _).symm)
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr Real.two_pi_pos).le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  change (2 * π)⁻¹ * ‖(∫ θ in Ioc 0 (2 * π), kr θ • fr θ) - ∫ θ in Ioc 0 (2 * π), k1 θ • f1 θ‖ < ε
  rw [← integral_sub hint1 hint2,
    show (fun θ ↦ kr θ • fr θ - k1 θ • f1 θ) =
      fun θ ↦ (kr θ - k1 θ) • fr θ + k1 θ • (fr θ - f1 θ) by
      ext θ; simp only [sub_smul, smul_sub]; abel, integral_add hp1 hp2]
  have hM1 : ∫ θ in Ioc 0 (2 * π), ‖fr θ‖ ≤ M₀ := by
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact (hM r hr0 hr.2).trans (le_max_left _ _)
  have hnorm1 : ‖∫ θ in Ioc 0 (2 * π), (kr θ - k1 θ) • fr θ‖ ≤ ε * π := by
    refine (norm_integral_real_smul_le hp1 hFr.norm.integrableOn_Ioc fun θ _ ↦ ?_).trans <|
      (mul_le_mul_of_nonneg_left hM1 hε1.le).trans_eq (by field_simp [hM₀.ne'])
    have hlt := hδ (r, unitCircleParam θ) ⟨⟨hrr₀.le, hr.2.le⟩, unitCircleParam_mem_unitCircleSet θ⟩
      (1, unitCircleParam θ) ⟨⟨hr₀1.le, le_rfl⟩, unitCircleParam_mem_unitCircleSet θ⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          abs_of_neg (sub_neg.mpr hr.2)]; linarith)
    rw [Real.dist_eq] at hlt; exact hlt.le
  have hdiff1 : IntegrableOn (fun θ ↦ ‖fr θ - f1 θ‖) (Ioc 0 (2 * π)) volume :=
    (hFr.integrableOn_Ioc.sub hF.integrableOn_circle).norm
  have hM2 : ∫ θ in Ioc 0 (2 * π), ‖fr θ - f1 θ‖ ≤ ε * π / (2 * K₁) := by
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact hrL1.le
  have hnorm2 : ‖∫ θ in Ioc 0 (2 * π), k1 θ • (fr θ - f1 θ)‖ ≤ ε * π / 2 := by
    have hleB : ‖∫ θ in Ioc 0 (2 * π), k1 θ • (fr θ - f1 θ)‖ ≤
        K₁ * ∫ θ in Ioc 0 (2 * π), ‖fr θ - f1 θ‖ :=
      norm_integral_real_smul_le hp2 hdiff1 fun θ _ ↦ by
        rw [← Real.norm_eq_abs]
        exact (hB₁ _ (unitCircleParam_mem_unitCircleSet θ)).trans (le_max_left _ _)
    exact hleB.trans ((mul_le_mul_of_nonneg_left hM2 hK₁.le).trans_eq (by field_simp [hK₁.ne']))
  have hsum : ‖(∫ θ in Ioc 0 (2 * π), (kr θ - k1 θ) • fr θ) +
      ∫ θ in Ioc 0 (2 * π), k1 θ • (fr θ - f1 θ)‖ < 2 * π * ε :=
    (norm_add_le _ _).trans_lt (by linarith [mul_pos hε Real.pi_pos])
  exact (mul_lt_mul_of_pos_left hsum (inv_pos.mpr Real.two_pi_pos)).trans_eq
    (by field_simp [Real.two_pi_pos.ne'])

/-- **Poisson integral representation on $\mathcal{H}_1(\mathbb{D}; E)$**: for every
`F ∈ IsInUnitDiskHardyOne` (with `[CompleteSpace E]`) and every `w ∈ openUnitDisk`,
`F w = ∫ z, poissonKernel 0 w z • F z ∂unitCircleMeasure`. -/
theorem IsInUnitDiskHardyOne.integral_poissonKernel_smul_unitCircleMeasure [CompleteSpace E]
    {F : ℂ → E} (hF : IsInUnitDiskHardyOne F) {w : ℂ} (hw : w ∈ openUnitDisk) :
    ∫ z, poissonKernel 0 w z • F z ∂unitCircleMeasure = F w := by
  have hwn : ‖w‖ < 1 := mem_openUnitDisk_iff.mp hw
  let r₀ : ℝ := (‖w‖ + 1) / 2
  have hr₀0 : 0 < r₀ := by dsimp [r₀]; linarith [norm_nonneg w]
  have hr₀_gt : ‖w‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀1 : r₀ < 1 := by dsimp [r₀]; linarith
  let k : ℝ → ℂ → ℝ := fun r z ↦ poissonKernel 0 (w / (r : ℂ)) z
  have hk_cont : ContinuousOn (Function.uncurry k) (Icc r₀ 1 ×ˢ unitCircleSet) := by
    have hden : ∀ p ∈ Icc r₀ 1 ×ˢ unitCircleSet,
        ‖p.2 - (w / (p.1 : ℂ))‖ ^ 2 ≠ 0 := by
      rintro ⟨r, z⟩ ⟨⟨hrr₀, _⟩, hz⟩
      have hrpos : 0 < r := hr₀0.trans_le hrr₀
      have hlt : ‖w / (r : ℂ)‖ < 1 := by
        rw [norm_div, norm_real, Real.norm_of_nonneg hrpos.le, div_lt_one hrpos]
        exact hr₀_gt.trans_le hrr₀
      have hzn : ‖z‖ = 1 := mem_unitCircleSet_iff.mp hz
      refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_))
      change z = w / (r : ℂ) at heq
      rw [heq] at hzn
      linarith
    have hcast : ∀ p ∈ Icc r₀ 1 ×ˢ unitCircleSet, (p.1 : ℂ) ≠ 0 :=
      fun _ hp ↦ ofReal_ne_zero.mpr (hr₀0.trans_le hp.1.1).ne'
    have hdiv : ContinuousOn (fun p : ℝ × ℂ ↦ w / (p.1 : ℂ)) (Icc r₀ 1 ×ˢ unitCircleSet) :=
      continuousOn_const.div (continuous_ofReal.comp continuous_fst).continuousOn hcast
    have hnum : ContinuousOn (fun p : ℝ × ℂ ↦ ‖p.2‖ ^ 2 - ‖w / (p.1 : ℂ)‖ ^ 2)
        (Icc r₀ 1 ×ˢ unitCircleSet) :=
      (continuous_norm.comp continuous_snd).continuousOn.pow 2 |>.sub (hdiv.norm.pow 2)
    have hbot : ContinuousOn (fun p : ℝ × ℂ ↦ ‖p.2 - w / (p.1 : ℂ)‖ ^ 2)
        (Icc r₀ 1 ×ˢ unitCircleSet) :=
      ((continuous_snd.continuousOn.sub hdiv).norm).pow 2
    have hdivCont : ContinuousOn (fun p : ℝ × ℂ ↦
        (‖p.2‖ ^ 2 - ‖w / (p.1 : ℂ)‖ ^ 2) / ‖p.2 - w / (p.1 : ℂ)‖ ^ 2)
        (Icc r₀ 1 ×ˢ unitCircleSet) :=
      hnum.div hbot hden
    simpa only [Function.uncurry_def, k, poissonKernel_def, sub_zero] using hdivCont
  have hlim := tendsto_radial_real_kernel_integral_h1 hF hr₀0 hr₀1 hk_cont
  rw [show (fun z : ℂ ↦ k 1 z • F z) = fun z ↦ poissonKernel 0 w z • F z by
    ext z; simp [k]] at hlim
  have hconst : ∀ᶠ r in 𝓝[<] 1, (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
      k r (unitCircleParam θ) • F ((r : ℂ) * unitCircleParam θ) = F w := by
    filter_upwards [Ioo_mem_nhdsLT hr₀1] with r hr
    have hr0 : 0 < r := hr₀0.trans hr.1
    have hdiff : DiffContOnCl ℂ F (ball 0 r) := by
      refine hF.differentiableOn.mono (fun z hz ↦ ?_) |>.diffContOnCl
      rw [closure_ball 0 hr0.ne'] at hz
      exact mem_openUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr.2)
    have hp := hdiff.circleAverage_poissonKernel_smul
      (show w ∈ ball 0 r by rw [mem_ball, dist_zero_right]; exact hr₀_gt.trans hr.1)
    rw [← hp, Real.circleAverage_def]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcm : circleMap 0 r θ = (r : ℂ) * unitCircleParam θ := by
      simp [circleMap, unitCircleParam_def, mul_comm]
    have hpk : poissonKernel 0 w (circleMap 0 r θ) = k r (unitCircleParam θ) := by
      have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
      dsimp only [k]
      rw [hcm, ← TauCeti.poissonKernel_inv_mul_sub (c := 0) (q := (r : ℂ)) hrC]
      simp only [sub_zero, ← div_eq_inv_mul]
      have hmul : ((r : ℂ) * unitCircleParam θ) / (r : ℂ) = unitCircleParam θ := by
        field_simp [hrC]
      rw [hmul]
    change k r (unitCircleParam θ) • F ((r : ℂ) * unitCircleParam θ) =
      poissonKernel 0 w (circleMap 0 r θ) • F (circleMap 0 r θ)
    rw [hpk, hcm]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))

/-- **Circle-average Poisson representation on $\mathcal{H}_1(\mathbb{D}; E)$**: for every
`F ∈ IsInUnitDiskHardyOne` (with `[CompleteSpace E]`) and `w ∈ openUnitDisk`,
`Real.circleAverage (poissonKernel 0 w • F) 0 1 = F w`. -/
theorem IsInUnitDiskHardyOne.circleAverage_poissonKernel_smul [CompleteSpace E]
    {F : ℂ → E} (hF : IsInUnitDiskHardyOne F) {w : ℂ} (hw : w ∈ openUnitDisk) :
    Real.circleAverage (poissonKernel 0 w • F) 0 1 = F w := by
  rw [← hF.integral_poissonKernel_smul_unitCircleMeasure hw, integral_unitCircleMeasure_eq,
    Real.circleAverage_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [unitCircleParam_eq_circleMap]
  rfl

/-- **Pointwise Poisson majorization (`unitCircleMeasure` form) on $\mathcal{H}_1(\mathbb{D}; E)$**:
for `F ∈ IsInUnitDiskHardyOne` (`[CompleteSpace E]`) and `w ∈ openUnitDisk`,
`‖F w‖ ≤ ∫ z, poissonKernel 0 w z * ‖F z‖ ∂unitCircleMeasure`. -/
theorem IsInUnitDiskHardyOne.norm_le_integral_poissonKernel_mul_unitCircleMeasure [CompleteSpace E]
    {F : ℂ → E} (hF : IsInUnitDiskHardyOne F) {w : ℂ} (hw : w ∈ openUnitDisk) :
    ‖F w‖ ≤ ∫ z, poissonKernel 0 w z * ‖F z‖ ∂unitCircleMeasure := by
  have hwn : ‖w‖ < 1 := mem_openUnitDisk_iff.mp hw
  have hK_cont : ContinuousOn (poissonKernel 0 w) unitCircleSet :=
    TauCeti.continuousOn_poissonKernel (fun hz ↦ by
      rw [mem_unitCircleSet_iff] at hz; linarith)
  have hint : Integrable (fun z ↦ poissonKernel 0 w z • F z) unitCircleMeasure :=
    hF.integrable_real_smul_unitCircleMeasure hK_cont
  rw [← hF.integral_poissonKernel_smul_unitCircleMeasure hw]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  filter_upwards [ae_mem_unitCircleSet] with z hz
  have hnn : 0 ≤ poissonKernel 0 w z := TauCeti.poissonKernel_nonneg (by
    rw [sub_zero, sub_zero, mem_unitCircleSet_iff.mp hz]; exact hwn.le)
  rw [norm_smul, Real.norm_of_nonneg hnn]

/-- **Pointwise Poisson majorization (`circleAverage` form) on $\mathcal{H}_1(\mathbb{D}; E)$**:
`‖F w‖ ≤ Real.circleAverage (fun z ↦ poissonKernel 0 w z * ‖F z‖) 0 1`. -/
theorem IsInUnitDiskHardyOne.norm_le_circleAverage_poissonKernel_mul [CompleteSpace E]
    {F : ℂ → E} (hF : IsInUnitDiskHardyOne F) {w : ℂ} (hw : w ∈ openUnitDisk) :
    ‖F w‖ ≤ Real.circleAverage (fun z ↦ poissonKernel 0 w z * ‖F z‖) 0 1 := by
  refine (hF.norm_le_integral_poissonKernel_mul_unitCircleMeasure hw).trans_eq ?_
  rw [integral_unitCircleMeasure_eq, Real.circleAverage_def, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [unitCircleParam_eq_circleMap]

/-- Bridge between integration against `unitCircleMeasure` on `ℂ` and `circleLebesgueMeasure` on
`Circle`. -/
theorem integral_unitCircleMeasure_eq_circleLebesgueMeasure {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (g : ℂ → G) :
    ∫ z, g z ∂unitCircleMeasure =
      ∫ z : Circle, g (z : ℂ) ∂circleLebesgueMeasure := by
  rw [integral_circleLebesgueMeasure_eq_circleAverage, integral_unitCircleMeasure_eq,
    Real.circleAverage_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [unitCircleParam_eq_circleMap]

/-- **Pointwise Poisson majorization (`Circle`-measure form) on $\mathcal{H}_1(\mathbb{D}; E)$**:
`‖F w‖ ≤ ∫ z : Circle, poissonKernel 0 w (z : ℂ) * ‖F (z : ℂ)‖ ∂circleLebesgueMeasure`. -/
theorem IsInUnitDiskHardyOne.norm_le_integral_poissonKernel_mul_circleLebesgueMeasure
    [CompleteSpace E] {F : ℂ → E} (hF : IsInUnitDiskHardyOne F) {w : ℂ} (hw : w ∈ openUnitDisk) :
    ‖F w‖ ≤ ∫ z : Circle, poissonKernel 0 w (z : ℂ) * ‖F (z : ℂ)‖ ∂circleLebesgueMeasure := by
  rw [← integral_unitCircleMeasure_eq_circleLebesgueMeasure (fun z ↦ poissonKernel 0 w z * ‖F z‖)]
  exact hF.norm_le_integral_poissonKernel_mul_unitCircleMeasure hw

end PoissonMajorization

end Complex

