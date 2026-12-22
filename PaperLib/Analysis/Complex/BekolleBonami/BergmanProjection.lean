/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BekolleBonami.PositiveBergman
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperLib.Analysis.Complex.BekolleBonami.DyadicMaximal
import PaperLib.Analysis.Complex.DiskSpace.Bergman
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted $L^2$ Theory of the Analytic and Harmonic Bergman Projections

This module establishes the Békollé–Bonami weighted $L^2(w)$ theory on the open unit disc
$\mathbb{D} = \mathrm{ball}(0, 1) \subset \mathbb{C}$ for the unweighted analytic Bergman integral
operator $P$ (`Complex.analyticBergmanIntegral`) and harmonic Bergman integral operator
$P_{\mathrm{h}}$ (`Complex.harmonicBergmanIntegral`).

Building on the three-grid dyadic domination and weighted $L^2(w)$ bound for the positive Bergman
operator in `PaperLib.Analysis.Complex.BekolleBonami.PositiveBergman`, we prove dual-weight
integrability and the $L^2(w) \hookrightarrow L^1(\mathrm{d}A)$ embedding for $w \in
B_2(\mathbb{D})$, establish holomorphicity of $P f$, harmonicity of $P_{\mathrm{h}} f$, weighted
$L^2(w)$ boundedness, and Fubini pairing symmetry across dual spaces $(L^2(w), L^2(w^{-1}))$, and
prove constant-function reproduction together with critical radial power sharpness at
$w_1(z) = 1 - |z|^2$.

## Main declarations

* `Complex.analyticBergmanIntegral`, `Complex.harmonicBergmanIntegral`: unweighted analytic and
  harmonic Bergman integral operators on `ball (0 : ℂ) 1` extended by zero outside.
* `Complex.lintegral_inv_lt_top_of_isBekolleBonamiBp_two`,
  `Complex.integrable_diskArea_of_memLp_two_withDensity`,
  `Complex.integrable_analyticBergmanKernel_mul`, `Complex.integrable_harmonicBergmanKernel_mul`,
  `Complex.harmonicBergmanIntegral_eq_add_star_sub`,
  `Complex.differentiableOn_analyticBergmanIntegral`,
  `Complex.harmonicOnNhd_harmonicBergmanIntegral`: $L^1(\mathrm{d}A)$ embedding, kernel
  integrability, analytic-plus-conjugate decomposition, holomorphicity, and harmonicity.
* `Complex.exists_analyticBergmanIntegral_memLp_and_eLpNorm_le`,
  `Complex.exists_harmonicBergmanIntegral_memLp_and_eLpNorm_le`,
  `Complex.integral_analyticBergmanIntegral_mul_star`,
  `Complex.integral_harmonicBergmanIntegral_mul_star`: Békollé–Bonami weighted $L^2(w)$ boundedness
  and Fubini pairing symmetry.
* `Complex.analyticBergmanIntegral_const`, `Complex.harmonicBergmanIntegral_const`,
  `Complex.lintegral_inv_one_sub_norm_sq_eq_top`, `Complex.not_isBekolleBonamiBp_one_sub_norm_sq`,
  `Complex.not_exists_analyticBergmanIntegral_eLpNorm_le_one_sub_norm_sq`: constant reproduction
  and critical radial sharpness witnesses at $w_1(z) = 1 - |z|^2$.

## References

* Zipeng Wang, Xianfeng Zhao, *Toeplitz operators on the weighted harmonic Bergman spaces*,
  arXiv:1603.06085 (2016) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

private lemma diskArea_eq_measure : diskArea = diskAreaMeasure := by
  rw [diskArea_def, diskAreaMeasure_def]

private lemma lintegral_mul_le_weighted_l2' {μ : Measure ℂ} {w a b : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) (hw_ae : ∀ᵐ z ∂μ, 0 < w z ∧ w z < ∞)
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    ∫⁻ z, a z * b z ∂μ ≤
      (∫⁻ z, a z ^ (2 : ℝ) * w z ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ z, b z ^ (2 : ℝ) * (w z)⁻¹ ∂μ) ^ (1 / 2 : ℝ) := by
  have hsplit : ∀ᵐ z ∂μ, a z * b z =
      (a z * w z ^ (1 / 2 : ℝ)) * (b z * (w z)⁻¹ ^ (1 / 2 : ℝ)) := by
    filter_upwards [hw_ae] with z hz
    have h1 : w z ^ (1 / 2 : ℝ) * (w z)⁻¹ ^ (1 / 2 : ℝ) = 1 := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_inv_cancel hz.1.ne' hz.2.ne, ENNReal.one_rpow]
    calc a z * b z = a z * b z * (w z ^ (1 / 2 : ℝ) * (w z)⁻¹ ^ (1 / 2 : ℝ)) := by
          rw [h1, mul_one]
      _ = _ := by ring
  rw [lintegral_congr_ae hsplit]
  have hsq : ∀ x y : ℝ≥0∞, (x * y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x ^ (2 : ℝ) * y := fun x y ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  simpa only [Pi.mul_apply, Pi.inv_apply, hsq] using ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    Real.HolderConjugate.two_two (ha.mul (hw_meas.pow_const (1 / 2 : ℝ)))
    (hb.mul (hw_meas.inv.pow_const (1 / 2 : ℝ)))

private lemma lintegral_enorm_rpow_two_mul_lt_top {w : ℂ → ℝ≥0∞} {f : ℂ → ℂ}
    (hw_meas : AEMeasurable w diskArea) (hf : MemLp f 2 (diskArea.withDensity w))
    (hf_meas : AEStronglyMeasurable f diskArea) :
    ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) * w z ∂diskArea < ∞ := by
  have hlt := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat,
    lintegral_withDensity_eq_lintegral_mul₀ hw_meas (hf_meas.eNorm.pow_const _)] at hlt
  rw [show (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) * w z ∂diskArea) =
    ∫⁻ z, (w * fun z ↦ ‖f z‖ₑ ^ (2 : ℝ)) z ∂diskArea from lintegral_congr fun z ↦ mul_comm _ _]
  by_contra htop; push Not at htop
  rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
  exact lt_irrefl _ hlt

/-! ### 1. Analytic and harmonic Bergman integral operators and regularity -/

/-- The unweighted analytic Bergman integral on `ball (0 : ℂ) 1`, extended by `0` outside. -/
noncomputable def analyticBergmanIntegral (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (ball (0 : ℂ) 1).indicator (fun w ↦ ∫ ζ, f ζ * (1 - star ζ * w)⁻¹ ^ 2 ∂diskArea) z

theorem analyticBergmanIntegral_def (f : ℂ → ℂ) :
    analyticBergmanIntegral f =
      (ball (0 : ℂ) 1).indicator (fun w ↦ ∫ ζ, f ζ * (1 - star ζ * w)⁻¹ ^ 2 ∂diskArea) := by rfl

theorem analyticBergmanIntegral_apply (f : ℂ → ℂ) (z : ℂ) :
    analyticBergmanIntegral f z =
      (ball (0 : ℂ) 1).indicator (fun w ↦ ∫ ζ, f ζ * (1 - star ζ * w)⁻¹ ^ 2 ∂diskArea) z := by rfl

/-- Evaluation of `analyticBergmanIntegral f z` for `z ∈ ball (0 : ℂ) 1`. -/
theorem analyticBergmanIntegral_apply_of_mem {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    analyticBergmanIntegral f z = ∫ ζ, f ζ * (1 - star ζ * z)⁻¹ ^ 2 ∂diskArea := by
  rw [analyticBergmanIntegral_apply, Set.indicator_of_mem hz]

/-- Off `ball (0 : ℂ) 1`, `analyticBergmanIntegral f` vanishes. -/
@[simp]
theorem analyticBergmanIntegral_apply_of_notMem {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    analyticBergmanIntegral f z = 0 := by
  rw [analyticBergmanIntegral_apply, Set.indicator_of_notMem hz]

/-- The unweighted harmonic Bergman integral on `ball (0 : ℂ) 1`, extended by `0` outside. -/
noncomputable def harmonicBergmanIntegral (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (ball (0 : ℂ) 1).indicator
    (fun w ↦ ∫ ζ, f ζ * ((1 - star ζ * w)⁻¹ ^ 2 + (1 - ζ * star w)⁻¹ ^ 2 - 1) ∂diskArea) z

theorem harmonicBergmanIntegral_def (f : ℂ → ℂ) :
    harmonicBergmanIntegral f = (ball (0 : ℂ) 1).indicator
      (fun w ↦ ∫ ζ, f ζ * ((1 - star ζ * w)⁻¹ ^ 2 + (1 - ζ * star w)⁻¹ ^ 2 - 1) ∂diskArea) := by
  rfl

theorem harmonicBergmanIntegral_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicBergmanIntegral f z = (ball (0 : ℂ) 1).indicator
      (fun w ↦ ∫ ζ, f ζ * ((1 - star ζ * w)⁻¹ ^ 2 + (1 - ζ * star w)⁻¹ ^ 2 - 1) ∂diskArea) z := by
  rfl

/-- Evaluation of `harmonicBergmanIntegral f z` for `z ∈ ball (0 : ℂ) 1`. -/
theorem harmonicBergmanIntegral_apply_of_mem {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBergmanIntegral f z =
      ∫ ζ, f ζ * ((1 - star ζ * z)⁻¹ ^ 2 + (1 - ζ * star z)⁻¹ ^ 2 - 1) ∂diskArea := by
  rw [harmonicBergmanIntegral_apply, Set.indicator_of_mem hz]

/-- Off `ball (0 : ℂ) 1`, `harmonicBergmanIntegral f` vanishes. -/
@[simp]
theorem harmonicBergmanIntegral_apply_of_notMem {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    harmonicBergmanIntegral f z = 0 := by
  rw [harmonicBergmanIntegral_apply, Set.indicator_of_notMem hz]

/-- For any $B_2(\mathbb{D})$ weight `w`, the dual weight `w⁻¹` is integrable on `diskArea`. -/
theorem lintegral_inv_lt_top_of_isBekolleBonamiBp_two {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) 2 w) :
    ∫⁻ z, (w z)⁻¹ ∂diskArea < ∞ := by
  obtain ⟨_, hw_ae_ball, _, hchar⟩ := isBekolleBonamiBp_iff.mp hw
  have hw_ae : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞ := by rwa [diskArea_restrict_ball] at hw_ae_ball
  have hW_pos : 0 < ∫⁻ z, w z ∂diskArea := by
    by_contra! hle
    have h0 := (lintegral_eq_zero_iff' hw_meas).mp (nonpos_iff_eq_zero.mp hle)
    have hf : ∀ᵐ _ ∂diskArea, False := by
      filter_upwards [hw_ae, h0] with z hz hz0; simp [hz0] at hz
    have : IsProbabilityMeasure diskArea := diskArea_eq_measure ▸ inferInstance
    exact one_ne_zero ((measure_univ (μ := diskArea)).symm.trans (by simpa using ae_iff.mp hf))
  have hsq : carlesonSquare 0 1 = ball (0 : ℂ) 1 := by
    simpa [dyadicSquare_def] using dyadicSquare_zero_zero 0
  have hle : (∫⁻ z, w z ∂diskArea) * (∫⁻ z, (w z)⁻¹ ∂diskArea) ≤
      bekolleBonamiChar (ball (0 : ℂ) 1) 2 w := by
    rw [bekolleBonamiChar_def]
    refine le_iSup₂_of_le 0 1 (le_iSup₂_of_le zero_lt_one le_rfl ?_)
    have hexp1 : (2 : ℝ) - 1 = 1 := by norm_num
    simp [hsq, diskArea_ball, diskArea_restrict_ball, hexp1, ENNReal.rpow_neg_one]
  have hlt := hle.trans_lt hchar
  by_contra htop; push Not at htop
  rw [top_le_iff.mp htop, ENNReal.mul_top hW_pos.ne'] at hlt
  exact lt_irrefl _ hlt

private lemma diskArea_ac_withDensity_of_ae_pos {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw_pos : ∀ᵐ z ∂diskArea, 0 < w z) :
    diskArea ≪ diskArea.withDensity w := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [withDensity_apply _ hs] at h0
  have hae0 : ∀ᵐ z ∂diskArea.restrict s, w z = 0 :=
    (lintegral_eq_zero_iff' (hw_meas.mono_measure Measure.restrict_le_self)).mp h0
  have hf : ∀ᵐ _ ∂diskArea.restrict s, False := by
    filter_upwards [ae_mono Measure.restrict_le_self hw_pos, hae0] with z hz h0'; simp [h0'] at hz
  simpa using ae_iff.mp hf

/-- Every function in $L^2(\mathbb{D}, w\,\mathrm{d}A)$ for $w \in B_2(\mathbb{D})$ is integrable
with respect to `diskArea`. -/
theorem integrable_diskArea_of_memLp_two_withDensity {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) 2 w)
    {f : ℂ → ℂ} (hf : MemLp f 2 (diskArea.withDensity w)) :
    Integrable f diskArea := by
  obtain ⟨_, hw_ae_ball, _, _⟩ := isBekolleBonamiBp_iff.mp hw
  have hw_ae : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞ := by rwa [diskArea_restrict_ball] at hw_ae_ball
  have hf_meas : AEStronglyMeasurable f diskArea := hf.aestronglyMeasurable.mono_ac
    (diskArea_ac_withDensity_of_ae_pos hw_meas (hw_ae.mono fun _ h ↦ h.1))
  refine ⟨hf_meas, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have hcs := lintegral_mul_le_weighted_l2' (b := fun _ ↦ (1 : ℝ≥0∞)) hw_meas hw_ae
    hf_meas.eNorm aemeasurable_const
  have hle : ∫⁻ z, ‖f z‖ₑ ∂diskArea ≤
      (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) * w z ∂diskArea) ^ (1 / 2 : ℝ) *
        (∫⁻ z, (w z)⁻¹ ∂diskArea) ^ (1 / 2 : ℝ) := by
    simpa only [mul_one, ENNReal.one_rpow, one_mul] using hcs
  exact hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (lintegral_enorm_rpow_two_mul_lt_top hw_meas hf hf_meas).ne)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (lintegral_inv_lt_top_of_isBekolleBonamiBp_two hw_meas hw).ne))

private lemma one_sub_norm_le_norm_one_sub_star_mul {z ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    1 - ‖z‖ ≤ ‖1 - star ζ * z‖ := by
  have htri : 1 - ‖star ζ * z‖ ≤ ‖1 - star ζ * z‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (star ζ * z)
  have hprod : ‖star ζ * z‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_star]; exact mul_le_of_le_one_left (norm_nonneg z) hζ.le
  exact (by linarith : 1 - ‖z‖ ≤ 1 - ‖star ζ * z‖).trans htri

private lemma norm_one_sub_mul_star (z ζ : ℂ) : ‖1 - ζ * star z‖ = ‖1 - star ζ * z‖ := by
  have : 1 - ζ * star z = star (1 - star ζ * z) := by simp [mul_comm]
  rw [this, norm_star]

/-- Integrability of the analytic Bergman kernel against any `f ∈ L¹(diskArea)` for
`z ∈ ball (0 : ℂ) 1`. -/
theorem integrable_analyticBergmanKernel_mul {f : ℂ → ℂ} (hf : Integrable f diskArea)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun ζ ↦ f ζ * (1 - star ζ * z)⁻¹ ^ 2) diskArea := by
  have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hker_meas : Measurable (fun ζ : ℂ ↦ (1 - star ζ * z)⁻¹ ^ 2) :=
    ((measurable_const.sub (continuous_star.measurable.mul measurable_const)).inv).pow_const 2
  refine Integrable.mono' (hf.norm.const_mul ((1 - ‖z‖)⁻¹ ^ 2))
    (hf.aestronglyMeasurable.mul hker_meas.aestronglyMeasurable) ?_
  filter_upwards [diskArea_eq_measure ▸ ae_norm_lt_one_diskAreaMeasure] with ζ hζ
  have hlow : 1 - ‖z‖ ≤ ‖1 - star ζ * z‖ := one_sub_norm_le_norm_one_sub_star_mul hζ
  rw [norm_mul, norm_pow, norm_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (hpos.trans_le hlow) hpos).mpr hlow) 2)
    (norm_nonneg _)

private lemma integrable_antiAnalyticBergmanKernel_mul {f : ℂ → ℂ} (hf : Integrable f diskArea)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun ζ ↦ f ζ * (1 - ζ * star z)⁻¹ ^ 2) diskArea := by
  have hstar : Integrable (fun ζ ↦ star (f ζ) * (1 - star ζ * z)⁻¹ ^ 2) diskArea :=
    integrable_analyticBergmanKernel_mul
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp hf) hz
  refine (Complex.conjCLE.toContinuousLinearMap.integrable_comp hstar).congr
    (ae_of_all _ fun ζ ↦ ?_)
  change star (star (f ζ) * (1 - star ζ * z)⁻¹ ^ 2) = f ζ * (1 - ζ * star z)⁻¹ ^ 2
  simp [mul_comm]

/-- Integrability of the harmonic Bergman kernel against any `f ∈ L¹(diskArea)` for
`z ∈ ball (0 : ℂ) 1`. -/
theorem integrable_harmonicBergmanKernel_mul {f : ℂ → ℂ} (hf : Integrable f diskArea)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun ζ ↦ f ζ * ((1 - star ζ * z)⁻¹ ^ 2 + (1 - ζ * star z)⁻¹ ^ 2 - 1)) diskArea := by
  refine (((integrable_analyticBergmanKernel_mul hf hz).add
    (integrable_antiAnalyticBergmanKernel_mul hf hz)).sub hf).congr (ae_of_all _ fun ζ ↦ ?_)
  dsimp [Pi.add_apply, Pi.sub_apply]; ring

/-- Decomposition of the harmonic Bergman integral into analytic, conjugate-analytic, and constant
parts. -/
theorem harmonicBergmanIntegral_eq_add_star_sub {f : ℂ → ℂ} (hf : Integrable f diskArea)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBergmanIntegral f z =
      analyticBergmanIntegral f z + star (analyticBergmanIntegral (fun ζ ↦ star (f ζ)) z) -
        ∫ ζ, f ζ ∂diskArea := by
  rw [harmonicBergmanIntegral_apply_of_mem hz, analyticBergmanIntegral_apply_of_mem hz,
    analyticBergmanIntegral_apply_of_mem hz]
  have h1 := integrable_analyticBergmanKernel_mul hf hz
  have h2 := integrable_antiAnalyticBergmanKernel_mul hf hz
  have hsub := integral_sub (h1.add h2) hf
  have hadd := integral_add h1 h2
  rw [show (fun ζ ↦ f ζ * ((1 - star ζ * z)⁻¹ ^ 2 + (1 - ζ * star z)⁻¹ ^ 2 - 1)) =
      fun ζ ↦ (f ζ * (1 - star ζ * z)⁻¹ ^ 2 + f ζ * (1 - ζ * star z)⁻¹ ^ 2) - f ζ by ext ζ; ring]
  dsimp only [Pi.add_apply] at hsub
  rw [hsub, hadd]
  congr 2
  rw [Complex.star_def, ← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun ζ ↦ by
    simp only [map_mul, map_pow, map_inv₀, map_sub, map_one, starRingEnd_self_apply])

/-- Holomorphicity of `analyticBergmanIntegral f` on `ball (0 : ℂ) 1` for every
`f ∈ L¹(diskArea)`. -/
theorem differentiableOn_analyticBergmanIntegral {f : ℂ → ℂ} (hf : Integrable f diskArea) :
    DifferentiableOn ℂ (analyticBergmanIntegral f) (ball (0 : ℂ) 1) := by
  intro z₀ hz₀
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  set r : ℝ := (‖z₀‖ + 1) / 2
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hs : ball (0 : ℂ) r ∈ 𝓝 z₀ :=
    isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; dsimp [r]; linarith)
  let F : ℂ → ℂ → ℂ := fun w ζ ↦ f ζ * (1 - star ζ * w)⁻¹ ^ 2
  let F' : ℂ → ℂ → ℂ := fun w ζ ↦ 2 * star ζ * f ζ * (1 - star ζ * w)⁻¹ ^ 3
  have hF_meas : ∀ᶠ w in 𝓝 z₀, AEStronglyMeasurable (F w) diskArea := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with w _
    exact hf.aestronglyMeasurable.mul
      (((measurable_const.sub (continuous_star.measurable.mul measurable_const)).inv).pow_const
        2).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) diskArea :=
    (((measurable_const.mul continuous_star.measurable).aestronglyMeasurable.mul
      hf.aestronglyMeasurable).mul
      (((measurable_const.sub (continuous_star.measurable.mul measurable_const)).inv).pow_const
        3).aestronglyMeasurable)
  have hbound : ∀ᵐ ζ ∂diskArea, ∀ w ∈ ball (0 : ℂ) r, ‖F' w ζ‖ ≤ 2 * (1 - r)⁻¹ ^ 3 * ‖f ζ‖ := by
    filter_upwards [diskArea_eq_measure ▸ ae_norm_lt_one_diskAreaMeasure] with ζ hζ w hw
    have hwn : ‖w‖ < r := mem_ball_zero_iff.mp hw
    have hlow : 1 - r ≤ ‖1 - star ζ * w‖ :=
      (by linarith : 1 - r ≤ 1 - ‖w‖).trans (one_sub_norm_le_norm_one_sub_star_mul hζ)
    have hpos : 0 < 1 - r := sub_pos.mpr hr_lt
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_star, norm_pow, norm_inv]
    have hinv : ‖1 - star ζ * w‖⁻¹ ^ 3 ≤ (1 - r)⁻¹ ^ 3 :=
      pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (hpos.trans_le hlow) hpos).mpr hlow) 3
    have h1 := mul_le_mul (by nlinarith [norm_nonneg (f ζ), hζ.le] : 2 * ‖ζ‖ * ‖f ζ‖ ≤ 2 * ‖f ζ‖)
      hinv (by positivity) (by positivity)
    linarith
  have hdiff : ∀ᵐ ζ ∂diskArea, ∀ w ∈ ball (0 : ℂ) r, HasDerivAt (F · ζ) (F' w ζ) w := by
    filter_upwards [diskArea_eq_measure ▸ ae_norm_lt_one_diskAreaMeasure] with ζ hζ w hw
    have hwn : ‖w‖ < r := mem_ball_zero_iff.mp hw
    have hne : 1 - star ζ * w ≠ 0 := by
      have hlow : 1 - r ≤ ‖1 - star ζ * w‖ :=
        (by linarith : 1 - r ≤ 1 - ‖w‖).trans (one_sub_norm_le_norm_one_sub_star_mul hζ)
      exact norm_ne_zero_iff.mp (by linarith)
    have hd1 : HasDerivAt (fun u : ℂ ↦ 1 - star ζ * u) (0 - star ζ * 1) w :=
      (hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul (star ζ))
    refine (((hd1.inv hne).pow 2).const_mul (f ζ)).congr_deriv ?_
    dsimp [F']; field_simp [hne]; ring
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (integrable_analyticBergmanKernel_mul hf hz₀) hF'_meas hbound (hf.norm.const_mul _) hdiff).2
  have heq : analyticBergmanIntegral f =ᶠ[𝓝 z₀] fun w ↦ ∫ ζ, F w ζ ∂diskArea := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with w hw
    exact analyticBergmanIntegral_apply_of_mem hw
  exact (hderiv.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt

/-- Harmonicity of `harmonicBergmanIntegral f` on `ball (0 : ℂ) 1` for every
`f ∈ L¹(diskArea)`. -/
theorem harmonicOnNhd_harmonicBergmanIntegral {f : ℂ → ℂ} (hf : Integrable f diskArea) :
    HarmonicOnNhd (harmonicBergmanIntegral f) (ball (0 : ℂ) 1) := by
  intro z hz
  have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have h1 : HarmonicAt (analyticBergmanIntegral f) z :=
    ((differentiableOn_analyticBergmanIntegral hf).analyticAt hnhds).harmonicAt
  have h2 : HarmonicAt (fun w ↦ star (analyticBergmanIntegral (fun ζ ↦ star (f ζ)) w)) z :=
    ((differentiableOn_analyticBergmanIntegral
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp hf)).analyticAt hnhds).harmonicAt_conj
  refine (harmonicAt_congr_nhds ?_).mpr
    ((h1.add h2).sub (harmonicAt_const (∫ ζ, f ζ ∂diskArea)))
  filter_upwards [hnhds] with w hw
  exact harmonicBergmanIntegral_eq_add_star_sub hf hw

/-! ### 2. Weighted $L^2(w)$ boundedness and Fubini pairing symmetry -/

private lemma enorm_harmonicBergmanKernel_le {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖(1 - star ζ * z)⁻¹ ^ 2 + (1 - ζ * star z)⁻¹ ^ 2 - 1‖ₑ ≤
      6 * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; have hζn : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have hpos : 0 < ‖1 - star ζ * z‖ :=
    (sub_pos.mpr hzn).trans_le (one_sub_norm_le_norm_one_sub_star_mul hζn)
  have hlt2 : ‖1 - star ζ * z‖ ≤ 2 := by
    calc ‖1 - star ζ * z‖ ≤ ‖(1 : ℂ)‖ + ‖star ζ * z‖ := norm_sub_le _ _
      _ = 1 + ‖ζ‖ * ‖z‖ := by simp
      _ ≤ 2 := by nlinarith [norm_nonneg z, norm_nonneg ζ]
  have hreal : ‖(1 - star ζ * z)⁻¹ ^ 2 + (1 - ζ * star z)⁻¹ ^ 2 - 1‖ ≤
      6 * ‖1 - star ζ * z‖⁻¹ ^ 2 := by
    have htri : ‖(1 - star ζ * z)⁻¹ ^ 2 + (1 - ζ * star z)⁻¹ ^ 2 - 1‖ ≤
        ‖(1 - star ζ * z)⁻¹ ^ 2‖ + ‖(1 - ζ * star z)⁻¹ ^ 2‖ + ‖(1 : ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have h1le : (1 : ℝ) ≤ 4 * ‖1 - star ζ * z‖⁻¹ ^ 2 := by
      rw [inv_pow]
      simpa [div_eq_mul_inv] using (div_le_div_iff₀ (by positivity : (0 : ℝ) < 1)
        (sq_pos_of_pos hpos)).mpr (by nlinarith : 1 * ‖1 - star ζ * z‖ ^ 2 ≤ 4 * 1)
    have hrew : ‖(1 - star ζ * z)⁻¹ ^ 2‖ + ‖(1 - ζ * star z)⁻¹ ^ 2‖ + ‖(1 : ℂ)‖ =
        2 * ‖1 - star ζ * z‖⁻¹ ^ 2 + 1 := by
      rw [norm_pow, norm_inv, norm_pow, norm_inv, norm_one_sub_mul_star, norm_one]; ring
    linarith
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hpos, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (inv_pos.mpr hpos).le,
    show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma eLpNorm_two_withDensity_le_of_pointwise_positiveBergman {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) 2 w)
    {C : ℝ≥0}
    (hC : ∀ ⦃g : ℂ → ℝ≥0∞⦄, Measurable g →
      ∫⁻ z in ball (0 : ℂ) 1,
          (∫⁻ ζ in ball (0 : ℂ) 1, g ζ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ∂diskArea) ^ (2 : ℝ) *
            w z ∂diskArea ≤
        (C : ℝ≥0∞) * ∫⁻ z in ball (0 : ℂ) 1, g z ^ (2 : ℝ) * w z ∂diskArea)
    {M : ℝ≥0} {T : (ℂ → ℂ) → (ℂ → ℂ)} {f : ℂ → ℂ}
    (hf : MemLp f 2 (diskArea.withDensity w))
    (hT_meas : AEStronglyMeasurable (T f) (diskArea.withDensity w))
    (hT_bound : ∀ z ∈ ball (0 : ℂ) 1,
      ‖T f z‖ₑ ≤ (M : ℝ≥0∞) * ∫⁻ ζ in ball (0 : ℂ) 1,
        ‖f ζ‖ₑ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ∂diskArea) :
    MemLp (T f) 2 (diskArea.withDensity w) ∧
      eLpNorm (T f) 2 (diskArea.withDensity w) ≤
        ((M * NNReal.sqrt C : ℝ≥0) : ℝ≥0∞) * eLpNorm f 2 (diskArea.withDensity w) := by
  obtain ⟨_, hw_ae_ball, _, _⟩ := isBekolleBonamiBp_iff.mp hw
  have hw_ae : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞ := by rwa [diskArea_restrict_ball] at hw_ae_ball
  have hf_meas : AEStronglyMeasurable f diskArea := hf.aestronglyMeasurable.mono_ac
    (diskArea_ac_withDensity_of_ae_pos hw_meas (hw_ae.mono fun _ h ↦ h.1))
  let g₀ : ℂ → ℝ≥0∞ := hf_meas.eNorm.mk (fun ζ ↦ ‖f ζ‖ₑ)
  have hg₀_meas : Measurable g₀ := hf_meas.eNorm.measurable_mk
  have hg₀_ae : (fun ζ ↦ ‖f ζ‖ₑ) =ᵐ[diskArea] g₀ := hf_meas.eNorm.ae_eq_mk
  have hpoint : ∀ z ∈ ball (0 : ℂ) 1,
      ‖T f z‖ₑ ≤ (M : ℝ≥0∞) * ∫⁻ ζ in ball (0 : ℂ) 1,
        g₀ ζ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ∂diskArea := fun z hz ↦
    (hT_bound z hz).trans (le_of_eq (congrArg ((M : ℝ≥0∞) * ·) <| by
      rw [diskArea_restrict_ball]
      exact lintegral_congr_ae (hg₀_ae.mono fun ζ hζ ↦ by dsimp at hζ ⊢; rw [hζ])))
  have hlint : ∫⁻ z, ‖T f z‖ₑ ^ (2 : ℝ) ∂diskArea.withDensity w ≤
      ((M : ℝ≥0∞) ^ (2 : ℝ) * (C : ℝ≥0∞)) * ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂diskArea.withDensity w := by
    rw [lintegral_withDensity_eq_lintegral_mul₀' hw_meas (hT_meas.eNorm.pow_const _),
      lintegral_withDensity_eq_lintegral_mul₀' hw_meas (hf.aestronglyMeasurable.eNorm.pow_const _)]
    have hcomm1 : ∫⁻ z, (w * fun z ↦ ‖T f z‖ₑ ^ (2 : ℝ)) z ∂diskArea =
        ∫⁻ z in ball (0 : ℂ) 1, ‖T f z‖ₑ ^ (2 : ℝ) * w z ∂diskArea := by
      rw [diskArea_restrict_ball]; exact lintegral_congr fun z ↦ mul_comm _ _
    have hcomm2 : ∫⁻ z, (w * fun z ↦ ‖f z‖ₑ ^ (2 : ℝ)) z ∂diskArea =
        ∫⁻ z in ball (0 : ℂ) 1, g₀ z ^ (2 : ℝ) * w z ∂diskArea := by
      rw [diskArea_restrict_ball]
      exact lintegral_congr_ae (hg₀_ae.mono fun z hz ↦ by
        dsimp [Pi.mul_apply] at hz ⊢; rw [hz, mul_comm])
    rw [hcomm1, hcomm2]
    have hae_le : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1),
        ‖T f z‖ₑ ^ (2 : ℝ) * w z ≤ (M : ℝ≥0∞) ^ (2 : ℝ) *
          ((∫⁻ ζ in ball (0 : ℂ) 1, g₀ ζ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ∂diskArea) ^ (2 : ℝ) *
            w z) := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      have hsq := ENNReal.rpow_le_rpow (hpoint z hz) zero_le_two
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two] at hsq
      calc _ ≤ ((M : ℝ≥0∞) ^ (2 : ℝ) *
              (∫⁻ ζ in ball (0 : ℂ) 1, g₀ ζ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ∂diskArea) ^ (2 : ℝ)) *
                w z := mul_le_mul_left hsq (w z)
        _ = _ := by ring
    calc _ ≤ ∫⁻ z in ball (0 : ℂ) 1, (M : ℝ≥0∞) ^ (2 : ℝ) *
          ((∫⁻ ζ in ball (0 : ℂ) 1, g₀ ζ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ∂diskArea) ^ (2 : ℝ) *
            w z) ∂diskArea := lintegral_mono_ae hae_le
      _ = (M : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ z in ball (0 : ℂ) 1,
          (∫⁻ ζ in ball (0 : ℂ) 1, g₀ ζ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ∂diskArea) ^ (2 : ℝ) *
            w z ∂diskArea :=
          lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg zero_le_two ENNReal.coe_ne_top).ne
      _ ≤ (M : ℝ≥0∞) ^ (2 : ℝ) * ((C : ℝ≥0∞) *
            ∫⁻ z in ball (0 : ℂ) 1, g₀ z ^ (2 : ℝ) * w z ∂diskArea) :=
          mul_le_mul_right (hC hg₀_meas) _
      _ = _ := by ring
  have help : eLpNorm (T f) 2 (diskArea.withDensity w) ≤
      ((M * NNReal.sqrt C : ℝ≥0) : ℝ≥0∞) * eLpNorm f 2 (diskArea.withDensity w) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hT_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
    have hrpow := ENNReal.rpow_le_rpow hlint (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hrpow
    have hsqrt : (C : ℝ≥0∞) ^ (1 / 2 : ℝ) = (NNReal.sqrt C : ℝ≥0∞) := by
      rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity), NNReal.sqrt_eq_rpow]
    rwa [hsqrt, ← ENNReal.coe_mul] at hrpow
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
    (help.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)), help⟩

private lemma enorm_inv_sq_eq {u : ℂ} (hu : 0 < ‖u‖) :
    ‖u⁻¹ ^ 2‖ₑ = ‖u‖ₑ⁻¹ ^ (2 : ℝ) := by
  rw [eNorm_pow, ← ofReal_norm, norm_inv, ENNReal.ofReal_inv_of_pos hu, ofReal_norm,
    ENNReal.rpow_two]

/-- Békollé–Bonami weighted $L^2(w)$ boundedness of the analytic Bergman integral operator. -/
theorem exists_analyticBergmanIntegral_memLp_and_eLpNorm_le {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) 2 w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ ⦃f : ℂ → ℂ⦄, MemLp f 2 (diskArea.withDensity w) →
      MemLp (analyticBergmanIntegral f) 2 (diskArea.withDensity w) ∧
        eLpNorm (analyticBergmanIntegral f) 2 (diskArea.withDensity w) ≤
          (C : ℝ≥0∞) * eLpNorm f 2 (diskArea.withDensity w) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_positiveBergman_l2_bound_of_isBekolleBonamiBp hw_meas hw
  refine ⟨1 * NNReal.sqrt C₀, by positivity, fun f hf ↦ ?_⟩
  have hf_int : Integrable f diskArea := integrable_diskArea_of_memLp_two_withDensity hw_meas hw hf
  have hT_meas : AEStronglyMeasurable (analyticBergmanIntegral f) (diskArea.withDensity w) :=
    (diskArea_eq_measure.symm ▸ aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (differentiableOn_analyticBergmanIntegral hf_int).continuousOn).mono_ac
      (withDensity_absolutelyContinuous diskArea w)
  refine eLpNorm_two_withDensity_le_of_pointwise_positiveBergman hw_meas hw hC₀ (M := 1) hf hT_meas
    fun z hz ↦ ?_
  rw [analyticBergmanIntegral_apply_of_mem hz, ENNReal.coe_one, one_mul]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [diskArea_restrict_ball]
  refine lintegral_mono_ae ((diskArea_eq_measure ▸ ae_mem_ball_diskAreaMeasure).mono fun ζ hζ ↦ ?_)
  have hpos : 0 < ‖1 - star ζ * z‖ :=
    (sub_pos.mpr (mem_ball_zero_iff.mp hz)).trans_le
      (one_sub_norm_le_norm_one_sub_star_mul (mem_ball_zero_iff.mp hζ))
  rw [eNorm_mul, enorm_inv_sq_eq hpos]

/-- Békollé–Bonami weighted $L^2(w)$ boundedness of the harmonic Bergman integral operator. -/
theorem exists_harmonicBergmanIntegral_memLp_and_eLpNorm_le {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) 2 w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ ⦃f : ℂ → ℂ⦄, MemLp f 2 (diskArea.withDensity w) →
      MemLp (harmonicBergmanIntegral f) 2 (diskArea.withDensity w) ∧
        eLpNorm (harmonicBergmanIntegral f) 2 (diskArea.withDensity w) ≤
          (C : ℝ≥0∞) * eLpNorm f 2 (diskArea.withDensity w) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_positiveBergman_l2_bound_of_isBekolleBonamiBp hw_meas hw
  refine ⟨6 * NNReal.sqrt C₀, by positivity, fun f hf ↦ ?_⟩
  have hf_int : Integrable f diskArea := integrable_diskArea_of_memLp_two_withDensity hw_meas hw hf
  have hT_meas : AEStronglyMeasurable (harmonicBergmanIntegral f) (diskArea.withDensity w) :=
    (diskArea_eq_measure.symm ▸ aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (harmonicOnNhd_harmonicBergmanIntegral hf_int).continuousOn).mono_ac
      (withDensity_absolutelyContinuous diskArea w)
  refine eLpNorm_two_withDensity_le_of_pointwise_positiveBergman hw_meas hw hC₀ (M := 6) hf hT_meas
    fun z hz ↦ ?_
  rw [harmonicBergmanIntegral_apply_of_mem hz]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [diskArea_restrict_ball, ← lintegral_const_mul' _ _ (by norm_num : ((6 : ℝ≥0) : ℝ≥0∞) ≠ ∞)]
  refine lintegral_mono_ae ((diskArea_eq_measure ▸ ae_mem_ball_diskAreaMeasure).mono fun ζ hζ ↦ ?_)
  rw [eNorm_mul]
  calc ‖f ζ‖ₑ * ‖(1 - star ζ * z)⁻¹ ^ 2 + (1 - ζ * star z)⁻¹ ^ 2 - 1‖ₑ
      ≤ ‖f ζ‖ₑ * (6 * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ)) :=
        mul_le_mul_right (enorm_harmonicBergmanKernel_le hz hζ) _
    _ = ((6 : ℝ≥0) : ℝ≥0∞) * (‖f ζ‖ₑ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ)) := by norm_num; ring

private lemma isBekolleBonamiBp_two_inv {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) 2 w) :
    IsBekolleBonamiBp (ball (0 : ℂ) 1) 2 (fun z ↦ (w z)⁻¹) := by
  obtain ⟨hp, hw_ae, _, hchar⟩ := isBekolleBonamiBp_iff.mp hw
  refine isBekolleBonamiBp_iff.mpr ⟨hp,
    hw_ae.mono fun _ hz ↦ ⟨ENNReal.inv_pos.mpr hz.2.ne, ENNReal.inv_lt_top.mpr hz.1⟩,
    by rw [diskArea_restrict_ball]; exact lintegral_inv_lt_top_of_isBekolleBonamiBp_two hw_meas hw,
    ?_⟩
  have hchar_eq : bekolleBonamiChar (ball (0 : ℂ) 1) 2 (fun z ↦ (w z)⁻¹) =
      bekolleBonamiChar (ball (0 : ℂ) 1) 2 w := by
    rw [bekolleBonamiChar_def, bekolleBonamiChar_def]
    refine iSup_congr fun a ↦ iSup_congr fun len ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
    have hexp1 : (2 : ℝ) - 1 = 1 := by norm_num
    have hexp2 : (-1 : ℝ) / ((2 : ℝ) - 1) = -1 := by norm_num
    simp_rw [hexp2, hexp1, ENNReal.rpow_one, ENNReal.rpow_neg_one, inv_inv]
    ring
  rwa [hchar_eq]

private lemma integrable_prod_bergman_kernel {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) 2 w)
    {f g : ℂ → ℂ} (hf : MemLp f 2 (diskArea.withDensity w))
    (hg : MemLp g 2 (diskArea.withDensity fun z ↦ (w z)⁻¹))
    {K : ℂ → ℂ → ℂ} (hK_meas : Measurable (Function.uncurry K)) {M : ℝ≥0}
    (hK_bound : ∀ z ∈ ball (0 : ℂ) 1, ∀ ζ ∈ ball (0 : ℂ) 1,
      ‖K z ζ‖ₑ ≤ (M : ℝ≥0∞) * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ)) :
    Integrable (fun p : ℂ × ℂ ↦ f p.2 * K p.1 p.2 * star (g p.1)) (diskArea.prod diskArea) := by
  have : IsProbabilityMeasure diskArea := diskArea_eq_measure ▸ inferInstance
  obtain ⟨_, hw_ae_ball, _, _⟩ := isBekolleBonamiBp_iff.mp hw
  have hw_ae : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞ := by rwa [diskArea_restrict_ball] at hw_ae_ball
  have hf_meas : AEStronglyMeasurable f diskArea :=
    (integrable_diskArea_of_memLp_two_withDensity hw_meas hw hf).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g diskArea :=
    (integrable_diskArea_of_memLp_two_withDensity hw_meas.inv
      (isBekolleBonamiBp_two_inv hw_meas hw) hg).aestronglyMeasurable
  have hprod_meas : AEStronglyMeasurable (fun p : ℂ × ℂ ↦ f p.2 * K p.1 p.2 * star (g p.1))
      (diskArea.prod diskArea) :=
    ((hf_meas.comp_snd.mul hK_meas.aestronglyMeasurable).mul
      (continuous_star.comp_aestronglyMeasurable hg_meas).comp_fst)
  refine ⟨hprod_meas, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [lintegral_prod _ hprod_meas.eNorm]
  obtain ⟨C₀, _, hC₀⟩ := exists_positiveBergman_l2_bound_of_isBekolleBonamiBp hw_meas hw
  let f₀ : ℂ → ℝ≥0∞ := hf_meas.eNorm.mk (fun ζ ↦ ‖f ζ‖ₑ)
  have hf₀_meas : Measurable f₀ := hf_meas.eNorm.measurable_mk
  have hf₀_ae : (fun ζ ↦ ‖f ζ‖ₑ) =ᵐ[diskArea] f₀ := hf_meas.eNorm.ae_eq_mk
  set Pf : ℂ → ℝ≥0∞ :=
    fun z ↦ ∫⁻ ζ in ball (0 : ℂ) 1, f₀ ζ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ∂diskArea
  have hP_meas : Measurable Pf := by
    have hk_meas : Measurable (fun p : ℂ × ℂ ↦ f₀ p.2 * ‖1 - star p.2 * p.1‖ₑ⁻¹ ^ (2 : ℝ)) :=
      (hf₀_meas.comp measurable_snd).mul
        ((((measurable_const.sub ((continuous_star.measurable.comp measurable_snd).mul
          measurable_fst)).eNorm).inv).pow_const 2)
    simpa [Pf, diskArea_restrict_ball] using hk_meas.lintegral_prod_right'
  have hinner : ∀ᵐ z ∂diskArea,
      ∫⁻ ζ, ‖f ζ * K z ζ * star (g z)‖ₑ ∂diskArea ≤ (M : ℝ≥0∞) * (Pf z * ‖g z‖ₑ) := by
    filter_upwards [diskArea_eq_measure ▸ ae_mem_ball_diskAreaMeasure] with z hz
    calc _ = ∫⁻ ζ, (‖f ζ‖ₑ * ‖K z ζ‖ₑ) * ‖g z‖ₑ ∂diskArea :=
            lintegral_congr fun ζ ↦ by simp [eNorm_mul]
      _ = (∫⁻ ζ, ‖f ζ‖ₑ * ‖K z ζ‖ₑ ∂diskArea) * ‖g z‖ₑ := lintegral_mul_const'' _
            (hf_meas.eNorm.mul
              ((hK_meas.comp (measurable_const.prodMk measurable_id)).eNorm).aemeasurable)
      _ ≤ ((M : ℝ≥0∞) * Pf z) * ‖g z‖ₑ := by
          refine mul_le_mul_left ?_ _; dsimp [Pf]
          rw [diskArea_restrict_ball,
            ← lintegral_const_mul' _ _ (ENNReal.coe_ne_top : (M : ℝ≥0∞) ≠ ∞)]
          refine lintegral_mono_ae ?_
          filter_upwards [diskArea_eq_measure ▸ ae_mem_ball_diskAreaMeasure, hf₀_ae] with ζ hζ hfζ
          rw [show ‖f ζ‖ₑ = f₀ ζ from hfζ]
          calc f₀ ζ * ‖K z ζ‖ₑ
              ≤ f₀ ζ * ((M : ℝ≥0∞) * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ)) :=
                mul_le_mul_right (hK_bound z hz ζ hζ) _
            _ = (M : ℝ≥0∞) * (f₀ ζ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ)) := by ring
      _ = _ := by ring
  have hfin_f : ∫⁻ z in ball (0 : ℂ) 1, f₀ z ^ (2 : ℝ) * w z ∂diskArea < ∞ := by
    rw [diskArea_restrict_ball,
      lintegral_congr_ae (hf₀_ae.symm.mono fun z hz ↦ congrArg (· ^ (2 : ℝ) * w z) hz)]
    exact lintegral_enorm_rpow_two_mul_lt_top hw_meas hf hf_meas
  have hfin_Pf : ∫⁻ z, Pf z ^ (2 : ℝ) * w z ∂diskArea < ∞ := by
    rw [← diskArea_restrict_ball]
    exact (hC₀ hf₀_meas).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin_f)
  calc _ ≤ ∫⁻ z, (M : ℝ≥0∞) * (Pf z * ‖g z‖ₑ) ∂diskArea := lintegral_mono_ae hinner
    _ = (M : ℝ≥0∞) * ∫⁻ z, Pf z * ‖g z‖ₑ ∂diskArea := lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ (M : ℝ≥0∞) * ((∫⁻ z, Pf z ^ (2 : ℝ) * w z ∂diskArea) ^ (1 / 2 : ℝ) *
          (∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) * (w z)⁻¹ ∂diskArea) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_right (lintegral_mul_le_weighted_l2' hw_meas hw_ae hP_meas.aemeasurable
          hg_meas.eNorm) _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin_Pf.ne)
          (ENNReal.rpow_lt_top_of_nonneg (by positivity)
            (lintegral_enorm_rpow_two_mul_lt_top hw_meas.inv hg hg_meas).ne))

private lemma integral_bergman_mul_star_of_kernel {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) 2 w)
    {f g : ℂ → ℂ} (hf : MemLp f 2 (diskArea.withDensity w))
    (hg : MemLp g 2 (diskArea.withDensity fun z ↦ (w z)⁻¹))
    {T : (ℂ → ℂ) → (ℂ → ℂ)} {K : ℂ → ℂ → ℂ}
    (hT : ∀ (u : ℂ → ℂ) (z : ℂ), z ∈ ball (0 : ℂ) 1 → T u z = ∫ ζ, u ζ * K z ζ ∂diskArea)
    (hK_meas : Measurable (Function.uncurry K)) {M : ℝ≥0}
    (hK_bound : ∀ z ∈ ball (0 : ℂ) 1, ∀ ζ ∈ ball (0 : ℂ) 1,
      ‖K z ζ‖ₑ ≤ (M : ℝ≥0∞) * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ))
    (hK_symm : ∀ z ζ, star (K ζ z) = K z ζ) :
    ∫ z, T f z * star (g z) ∂diskArea = ∫ z, f z * star (T g z) ∂diskArea := by
  have : IsProbabilityMeasure diskArea := diskArea_eq_measure ▸ inferInstance
  have hint := integrable_prod_bergman_kernel hw_meas hw hf hg hK_meas hK_bound
  have hlhs : ∫ z, T f z * star (g z) ∂diskArea =
      ∫ z, ∫ ζ, f ζ * K z ζ * star (g z) ∂diskArea ∂diskArea :=
    integral_congr_ae ((diskArea_eq_measure ▸ ae_mem_ball_diskAreaMeasure).mono fun z hz ↦ by
      dsimp; rw [hT f z hz, ← integral_mul_const])
  have hrhs : ∫ ζ, f ζ * star (T g ζ) ∂diskArea =
      ∫ ζ, ∫ z, f ζ * K z ζ * star (g z) ∂diskArea ∂diskArea :=
    integral_congr_ae ((diskArea_eq_measure ▸ ae_mem_ball_diskAreaMeasure).mono fun ζ hζ ↦ by
      dsimp; rw [hT g ζ hζ, ← integral_conj, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only
        have hk : (starRingEnd ℂ) (K ζ z) = K z ζ := hK_symm z ζ
        rw [map_mul, hk]; ring))
  rw [hlhs, hrhs, ← integral_prod _ hint, integral_prod_symm _ hint]

/-- Fubini pairing symmetry of the analytic Bergman integral on dual Békollé–Bonami spaces
$L^2(w)$ and $L^2(w^{-1})$. -/
theorem integral_analyticBergmanIntegral_mul_star {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) 2 w)
    {f g : ℂ → ℂ} (hf : MemLp f 2 (diskArea.withDensity w))
    (hg : MemLp g 2 (diskArea.withDensity fun z ↦ (w z)⁻¹)) :
    ∫ z, analyticBergmanIntegral f z * star (g z) ∂diskArea =
      ∫ z, f z * star (analyticBergmanIntegral g z) ∂diskArea := by
  refine integral_bergman_mul_star_of_kernel hw_meas hw hf hg
    (K := fun z ζ ↦ (1 - star ζ * z)⁻¹ ^ 2)
    (fun _ _ hz ↦ analyticBergmanIntegral_apply_of_mem hz)
    (((measurable_const.sub ((continuous_star.measurable.comp measurable_snd).mul
      measurable_fst)).inv).pow_const 2) (M := 1)
    (fun z hz ζ hζ ↦ ?_) (fun z ζ ↦ by simp [mul_comm])
  have hpos : 0 < ‖1 - star ζ * z‖ := (sub_pos.mpr (mem_ball_zero_iff.mp hz)).trans_le
    (one_sub_norm_le_norm_one_sub_star_mul (mem_ball_zero_iff.mp hζ))
  rw [ENNReal.coe_one, one_mul, enorm_inv_sq_eq hpos]

/-- Fubini pairing symmetry of the harmonic Bergman integral on dual Békollé–Bonami spaces
$L^2(w)$ and $L^2(w^{-1})$. -/
theorem integral_harmonicBergmanIntegral_mul_star {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) 2 w)
    {f g : ℂ → ℂ} (hf : MemLp f 2 (diskArea.withDensity w))
    (hg : MemLp g 2 (diskArea.withDensity fun z ↦ (w z)⁻¹)) :
    ∫ z, harmonicBergmanIntegral f z * star (g z) ∂diskArea =
      ∫ z, f z * star (harmonicBergmanIntegral g z) ∂diskArea := by
  have hm1 : Measurable (fun p : ℂ × ℂ ↦ (1 - star p.2 * p.1)⁻¹ ^ 2) :=
    ((measurable_const.sub ((continuous_star.measurable.comp measurable_snd).mul
      measurable_fst)).inv).pow_const 2
  have hm2 : Measurable (fun p : ℂ × ℂ ↦ (1 - p.2 * star p.1)⁻¹ ^ 2) :=
    ((measurable_const.sub (measurable_snd.mul
      (continuous_star.measurable.comp measurable_fst))).inv).pow_const 2
  exact integral_bergman_mul_star_of_kernel hw_meas hw hf hg
    (K := fun z ζ ↦ (1 - star ζ * z)⁻¹ ^ 2 + (1 - ζ * star z)⁻¹ ^ 2 - 1)
    (fun _ _ hz ↦ harmonicBergmanIntegral_apply_of_mem hz)
    ((hm1.add hm2).sub measurable_const)
    (M := 6) (fun _ hz _ hζ ↦ enorm_harmonicBergmanKernel_le hz hζ)
    (fun z ζ ↦ by simp [mul_comm])

/-! ### 3. Constant reproduction and critical radial power sharpness -/

private lemma circleAverage_analyticBergmanKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.circleAverage (fun ζ ↦ (1 - star ζ * z)⁻¹ ^ 2) 0 r = 1 := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set R : ℝ := (1 + r) / 2
  have hsub : closedBall (0 : ℂ) |r| ⊆ ball (0 : ℂ) R := fun ζ hζ ↦ by
    rw [mem_closedBall_zero_iff, abs_of_nonneg hr0] at hζ
    rw [mem_ball_zero_iff]; dsimp [R]; linarith
  have hdiff : DifferentiableOn ℂ (fun ζ : ℂ ↦ (1 - star z * ζ)⁻¹ ^ 2) (ball (0 : ℂ) R) := by
    intro ζ hζ
    have hζn : ‖ζ‖ < R := mem_ball_zero_iff.mp hζ
    have hne : 1 - star z * ζ ≠ 0 := by
      have hprod : ‖star z * ζ‖ < 1 := by
        rw [norm_mul, norm_star]; dsimp [R] at hζn; nlinarith [norm_nonneg z, norm_nonneg ζ]
      have htri : 1 - ‖star z * ζ‖ ≤ ‖1 - star z * ζ‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (star z * ζ)
      exact norm_ne_zero_iff.mp (by linarith)
    exact ((((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const (star z)).mul differentiableAt_id)).inv hne).pow
      2).differentiableWithinAt
  have hharm : HarmonicOnNhd (fun ζ : ℂ ↦ (1 - star ζ * z)⁻¹ ^ 2) (closedBall (0 : ℂ) |r|) := by
    intro ζ hζ
    have ha : AnalyticAt ℂ (fun u : ℂ ↦ (1 - star z * u)⁻¹ ^ 2) ζ :=
      hdiff.analyticAt (isOpen_ball.mem_nhds (hsub hζ))
    refine (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun u ↦ ?_)).mpr ha.harmonicAt_conj
    simp [mul_comm]
  simpa using hharm.circleAverage_eq

/-- Constant functions are fixed by `analyticBergmanIntegral` on `ball (0 : ℂ) 1`. -/
theorem analyticBergmanIntegral_const (c : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    analyticBergmanIntegral (fun _ ↦ c) z = c := by
  have : IsProbabilityMeasure diskArea := diskArea_eq_measure ▸ inferInstance
  rw [analyticBergmanIntegral_apply_of_mem hz, integral_const_mul, diskArea_eq_measure]
  have hint : Integrable (fun ζ ↦ (1 - star ζ * z)⁻¹ ^ 2) diskAreaMeasure := by
    simpa [diskArea_eq_measure] using
      integrable_analyticBergmanKernel_mul (integrable_const (1 : ℂ)) hz
  rw [integral_diskAreaMeasure_eq_integral_circleAverage hint]
  have hcongr : ∫ r in Ioo (0 : ℝ) 1,
      (2 * r) • Real.circleAverage (fun ζ ↦ (1 - star ζ * z)⁻¹ ^ 2) 0 r =
      Complex.ofReal (∫ r in Ioo (0 : ℝ) 1, 2 * r) :=
    (setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [circleAverage_analyticBergmanKernel hz hr.1.le hr.2, Complex.real_smul,
        mul_one]).trans (by simpa using integral_ofReal (𝕜 := ℂ) (f := fun r : ℝ ↦ 2 * r))
  have hint2 : ∫ r in (0 : ℝ)..1, 2 * r = 1 ^ 2 - 0 ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ by simpa using hasDerivAt_pow 2 r)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hint2]
  norm_num

/-- Constant functions are fixed by `harmonicBergmanIntegral` on `ball (0 : ℂ) 1`. -/
theorem harmonicBergmanIntegral_const (c : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBergmanIntegral (fun _ ↦ c) z = c := by
  have : IsProbabilityMeasure diskArea := diskArea_eq_measure ▸ inferInstance
  rw [harmonicBergmanIntegral_eq_add_star_sub (integrable_const c) hz,
    analyticBergmanIntegral_const c hz, analyticBergmanIntegral_const (star c) hz,
    star_star, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- Critical radial sharpness: `(1 - ‖z‖ ^ 2)⁻¹` has infinite integral over `diskArea`. -/
theorem lintegral_inv_one_sub_norm_sq_eq_top :
    ∫⁻ z, (ENNReal.ofReal (1 - ‖z‖ ^ 2))⁻¹ ∂diskArea = ∞ := by
  rw [diskArea_eq_measure]
  have hmeas : Measurable (fun z : ℂ ↦ (ENNReal.ofReal (1 - ‖z‖ ^ 2))⁻¹) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_norm.pow_const 2))).inv
  rw [lintegral_diskAreaMeasure_eq_polar _ hmeas]
  have hinner : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        (ENNReal.ofReal (1 - ‖circleMap 0 r θ‖ ^ 2))⁻¹ =
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (r / (1 - r ^ 2)) := fun r hr ↦ by
    have hnorm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [circleMap, abs_of_pos hr.1]
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    simp_rw [hnorm]
    rw [setLIntegral_const, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
      ← ENNReal.ofReal_inv_of_pos h1r, ← ENNReal.ofReal_mul (inv_pos.mpr h1r).le,
      ← ENNReal.ofReal_mul hr.1.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
    congr 1; ring
  have hpol : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, (ENNReal.ofReal (1 - ‖circleMap 0 r θ‖ ^ 2))⁻¹ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r / (1 - r ^ 2)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
    exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
      (measurable_id.div (measurable_const.sub (measurable_id.pow_const 2))))
  rw [hpol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show Real.pi⁻¹ * (2 * Real.pi) = 2 by field_simp [Real.pi_ne_zero],
    show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
  suffices hdiv : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r / (1 - r ^ 2)) = ∞ by
    rw [hdiv, ENNReal.mul_top (by norm_num)]
  let J : ℕ → Set ℝ := fun m ↦ Ico (1 - (2 : ℝ)⁻¹ ^ (m + 1)) (1 - (2 : ℝ)⁻¹ ^ (m + 2))
  have hpow_half : ∀ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 / 2 := fun m ↦
    (pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.succ_le_succ (Nat.zero_le m))).trans_eq (by norm_num)
  have hJ_disj : Pairwise fun m₁ m₂ ↦ Disjoint (J m₁) (J m₂) := by
    intro m₁ m₂ hne
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rw [Set.disjoint_left]; intro r hr₁ hr₂
    have hpow : (2 : ℝ)⁻¹ ^ (m₂ + 1) ≤ (2 : ℝ)⁻¹ ^ (m₁ + 2) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [hr₁.2, hr₂.1]
  have hJ_sub : (⋃ m : ℕ, J m) ⊆ Ioo (0 : ℝ) 1 := by
    rintro r ⟨_, ⟨m, rfl⟩, hr⟩
    exact ⟨by linarith [hr.1, hpow_half m],
      by linarith [hr.2, (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 2))]⟩
  have hJ_term : ∀ m : ℕ,
      ENNReal.ofReal (1 / 8) ≤ ∫⁻ r in J m, ENNReal.ofReal (r / (1 - r ^ 2)) := by
    intro m
    have hpt : ∀ r ∈ J m, ENNReal.ofReal ((2 : ℝ) ^ (m - 1 : ℤ)) ≤
        ENNReal.ofReal (r / (1 - r ^ 2)) := fun r hr ↦ ENNReal.ofReal_le_ofReal <| by
      have hhalf : (1 / 2 : ℝ) ≤ r := by linarith [hr.1, hpow_half m]
      have hlt1 : r < 1 := by linarith [hr.2, (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 2))]
      have hden_pos : 0 < 1 - r ^ 2 := by nlinarith
      have hden_le : 1 - r ^ 2 ≤ (2 : ℝ)⁻¹ ^ m := by
        have hmul : (1 - r) * (1 + r) ≤ (2 : ℝ)⁻¹ ^ (m + 1) * 2 :=
          mul_le_mul (by linarith [hr.1]) (by linarith) (by linarith) (by positivity)
        have hpow : (2 : ℝ)⁻¹ ^ (m + 1) * 2 = (2 : ℝ)⁻¹ ^ m := by rw [pow_succ]; ring
        linarith [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
      rw [le_div_iff₀ hden_pos]
      have h2m : (2 : ℝ) ^ (m - 1 : ℤ) * (2 : ℝ)⁻¹ ^ m = 1 / 2 := by
        rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one, inv_pow]; field_simp
      calc (2 : ℝ) ^ (m - 1 : ℤ) * (1 - r ^ 2)
          ≤ (2 : ℝ) ^ (m - 1 : ℤ) * (2 : ℝ)⁻¹ ^ m :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = 1 / 2 := h2m
        _ ≤ r := hhalf
    have hvol : volume (J m) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 2)) := by
      dsimp [J]; rw [Real.volume_Ico]; congr 1; rw [pow_succ]; ring
    calc ENNReal.ofReal (1 / 8)
        = ENNReal.ofReal ((2 : ℝ) ^ (m - 1 : ℤ)) * volume (J m) := by
            rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one, inv_pow, pow_add]
            field_simp; norm_num
      _ = ∫⁻ _ in J m, ENNReal.ofReal ((2 : ℝ) ^ (m - 1 : ℤ)) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ r in J m, ENNReal.ofReal (r / (1 - r ^ 2)) :=
          setLIntegral_mono (ENNReal.measurable_ofReal.comp
            (measurable_id.div (measurable_const.sub (measurable_id.pow_const 2)))) hpt
  rw [eq_top_iff]
  calc ∞ = ∑' _ : ℕ, ENNReal.ofReal (1 / 8) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne').symm
    _ ≤ ∑' m : ℕ, ∫⁻ r in J m, ENNReal.ofReal (r / (1 - r ^ 2)) := tsum_le_tsum hJ_term
    _ = ∫⁻ r in ⋃ m : ℕ, J m, ENNReal.ofReal (r / (1 - r ^ 2)) :=
        (lintegral_iUnion (fun _ ↦ measurableSet_Ico) hJ_disj _).symm
    _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r / (1 - r ^ 2)) := lintegral_mono_set hJ_sub

/-- Sharpness witness: the critical radial weight `w(z) = 1 - ‖z‖ ^ 2` does not belong to
`IsBekolleBonamiBp (ball 0 1) 2`. -/
theorem not_isBekolleBonamiBp_one_sub_norm_sq :
    ¬ IsBekolleBonamiBp (ball (0 : ℂ) 1) 2 (fun z ↦ ENNReal.ofReal (1 - ‖z‖ ^ 2)) := by
  intro hw
  have hm : Measurable (fun z : ℂ ↦ ENNReal.ofReal (1 - ‖z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_norm.pow_const 2))
  have hlt := lintegral_inv_lt_top_of_isBekolleBonamiBp_two hm.aemeasurable hw
  rw [lintegral_inv_one_sub_norm_sq_eq_top] at hlt
  exact lt_irrefl _ hlt

/-- Sharpness witness: the analytic Bergman integral is unbounded on
`L²(ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) dA)`. -/
theorem not_exists_analyticBergmanIntegral_eLpNorm_le_one_sub_norm_sq :
    ¬ ∃ C : ℝ≥0, ∀ ⦃f : ℂ → ℂ⦄,
      MemLp f 2 (diskArea.withDensity fun z ↦ ENNReal.ofReal (1 - ‖z‖ ^ 2)) →
        eLpNorm (analyticBergmanIntegral f) 2
            (diskArea.withDensity fun z ↦ ENNReal.ofReal (1 - ‖z‖ ^ 2)) ≤
          (C : ℝ≥0∞) * eLpNorm f 2
            (diskArea.withDensity fun z ↦ ENNReal.ofReal (1 - ‖z‖ ^ 2)) := by
  rintro ⟨C, hC⟩
  have : IsProbabilityMeasure diskArea := diskArea_eq_measure ▸ inferInstance
  let w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (1 - ‖z‖ ^ 2)
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_norm.pow_const 2))
  have hW_pos : 0 < ∫⁻ z, w z ∂diskArea := by
    have hsub : carlesonTopHalf (1 / 2) 0 1 ⊆ ball (0 : ℂ) (1 / 2) := fun z hz ↦ by
      have h := (mem_carlesonTopHalf_iff.mp hz).2.2.1; rw [mem_ball_zero_iff]; linarith
    have hball_pos : 0 < diskArea (ball (0 : ℂ) (1 / 2)) :=
      (by rw [diskArea_carlesonTopHalf (by norm_num) (by norm_num) zero_le_one le_rfl,
        ENNReal.ofReal_pos]; norm_num : 0 < diskArea (carlesonTopHalf (1 / 2) 0 1)).trans_le
        (measure_mono hsub)
    have hlow : ENNReal.ofReal (3 / 4) * diskArea (ball (0 : ℂ) (1 / 2)) ≤ ∫⁻ z, w z ∂diskArea :=
      calc _ = ∫⁻ _ in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (3 / 4) ∂diskArea :=
              (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in ball (0 : ℂ) (1 / 2), w z ∂diskArea := setLIntegral_mono hw_meas fun z hz ↦ by
              rw [mem_ball_zero_iff] at hz
              exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg z])
        _ ≤ ∫⁻ z, w z ∂diskArea := setLIntegral_le_lintegral _ _
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hball_pos.ne').trans_le hlow
  have hW_lt : ∫⁻ z, w z ∂diskArea < ∞ :=
    (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun z ↦ by
      dsimp [w]; rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg z])).trans_lt (by simp)
  have hsup_top : (⨆ m : ℕ, ∫⁻ z in ball (0 : ℂ) (1 - (m + 2 : ℝ)⁻¹),
      (w z)⁻¹ ∂diskArea) = ∞ := by
    have hmono : Monotone fun m : ℕ ↦
        (ball (0 : ℂ) (1 - (m + 2 : ℝ)⁻¹)).indicator (fun z ↦ (w z)⁻¹) := fun m₁ m₂ hle z ↦
      Set.indicator_le_indicator_of_subset (ball_subset_ball <| by
        have : (m₂ + 2 : ℝ)⁻¹ ≤ (m₁ + 2 : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 2)
        linarith) (fun _ ↦ zero_le) z
    have hsup_pt : ∀ z ∈ ball (0 : ℂ) 1,
        (⨆ m : ℕ, (ball (0 : ℂ) (1 - (m + 2 : ℝ)⁻¹)).indicator (fun ζ ↦ (w ζ)⁻¹) z) =
          (w z)⁻¹ := fun z hz ↦ by
      refine le_antisymm (iSup_le fun m ↦ Set.indicator_le_self _ _ z) ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (mem_ball_zero_iff.mp hz))
      refine le_iSup_of_le m ?_
      have hz_m : z ∈ ball (0 : ℂ) (1 - (m + 2 : ℝ)⁻¹) := by
        rw [mem_ball_zero_iff]
        have hlt : (m + 2 : ℝ)⁻¹ < (m + 1 : ℝ)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
        rw [one_div] at hm; linarith
      rw [Set.indicator_of_mem hz_m]
    calc _ = ⨆ m : ℕ, ∫⁻ z, (ball (0 : ℂ) (1 - (m + 2 : ℝ)⁻¹)).indicator (fun z ↦ (w z)⁻¹) z
            ∂diskArea := iSup_congr fun m ↦ (lintegral_indicator isOpen_ball.measurableSet _).symm
      _ = ∫⁻ z, (⨆ m : ℕ, (ball (0 : ℂ) (1 - (m + 2 : ℝ)⁻¹)).indicator (fun z ↦ (w z)⁻¹) z)
            ∂diskArea := (lintegral_iSup (fun _ ↦ hw_meas.inv.indicator isOpen_ball.measurableSet)
              hmono).symm
      _ = ∫⁻ z, (w z)⁻¹ ∂diskArea :=
            lintegral_congr_ae ((diskArea_eq_measure ▸ ae_mem_ball_diskAreaMeasure).mono hsup_pt)
      _ = ∞ := lintegral_inv_one_sub_norm_sq_eq_top
  have hex_m : ∃ m : ℕ, (C : ℝ≥0∞) ^ (2 : ℝ) / (∫⁻ z, w z ∂diskArea) <
      ∫⁻ z in ball (0 : ℂ) (1 - (m + 2 : ℝ)⁻¹), (w z)⁻¹ ∂diskArea := by
    by_contra! hle
    have htop := (iSup_le hle).trans_lt (ENNReal.div_lt_top
      (ENNReal.rpow_lt_top_of_nonneg zero_le_two ENNReal.coe_ne_top).ne hW_pos.ne')
    rw [hsup_top] at htop; exact lt_irrefl _ htop
  obtain ⟨m, hm_gt⟩ := hex_m; set R : ℝ := 1 - (m + 2 : ℝ)⁻¹
  have hR0 : 0 < R := by
    dsimp [R]; have : (m + 2 : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  have hR1 : R < 1 := by dsimp [R]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (m + 2 : ℝ))]
  let gR : ℂ → ℝ := (ball (0 : ℂ) R).indicator (fun ζ ↦ (1 - ‖ζ‖ ^ 2)⁻¹)
  have hgR_meas : Measurable gR :=
    ((measurable_const.sub (measurable_norm.pow_const 2)).inv).indicator isOpen_ball.measurableSet
  have hgR_nn : ∀ ζ, 0 ≤ gR ζ := fun ζ ↦ by
    dsimp [gR]; by_cases hζ : ζ ∈ ball (0 : ℂ) R
    · rw [Set.indicator_of_mem hζ]
      exact inv_nonneg.mpr (by nlinarith [mem_ball_zero_iff.mp hζ, norm_nonneg ζ])
    · simp [hζ]
  let f : ℂ → ℂ := fun ζ ↦ (gR ζ : ℂ)
  have hf_meas : Measurable f := Complex.measurable_ofReal.comp hgR_meas
  set I_R : ℝ≥0∞ := ∫⁻ ζ in ball (0 : ℂ) R, (w ζ)⁻¹ ∂diskArea
  have hIR_pos : 0 < I_R := lt_of_le_of_lt zero_le hm_gt
  have hIR_lt : I_R < ∞ := by
    have hbdd : ∀ ζ ∈ ball (0 : ℂ) R, (w ζ)⁻¹ ≤ ENNReal.ofReal ((1 - R ^ 2)⁻¹) := fun ζ hζ ↦ by
      rw [mem_ball_zero_iff] at hζ
      have hpos1 : 0 < 1 - R ^ 2 := by nlinarith
      have hle1 : 1 - R ^ 2 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
      dsimp [w]; rw [← ENNReal.ofReal_inv_of_pos (hpos1.trans_le hle1)]
      exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ (hpos1.trans_le hle1) hpos1).mpr hle1)
    calc I_R ≤ ∫⁻ _ in ball (0 : ℂ) R, ENNReal.ofReal ((1 - R ^ 2)⁻¹) ∂diskArea :=
            setLIntegral_mono measurable_const hbdd
      _ = ENNReal.ofReal ((1 - R ^ 2)⁻¹) * diskArea (ball (0 : ℂ) R) := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hgR_enorm : ∀ ζ, ENNReal.ofReal (gR ζ) =
      (ball (0 : ℂ) R).indicator (fun ζ ↦ (w ζ)⁻¹) ζ := fun ζ ↦ by
    dsimp [gR]; by_cases hζ : ζ ∈ ball (0 : ℂ) R
    · rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ]
      exact ENNReal.ofReal_inv_of_pos (by nlinarith [mem_ball_zero_iff.mp hζ, norm_nonneg ζ])
    · simp [hζ]
  have hf_enorm : ∀ ζ, ‖f ζ‖ₑ = (ball (0 : ℂ) R).indicator (fun ζ ↦ (w ζ)⁻¹) ζ := fun ζ ↦ by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hgR_nn ζ), hgR_enorm]
  have hf_l2 : ∫⁻ ζ, ‖f ζ‖ₑ ^ (2 : ℝ) ∂diskArea.withDensity w = I_R := by
    rw [lintegral_withDensity_eq_lintegral_mul diskArea hw_meas (hf_meas.eNorm.pow_const 2),
      show I_R = ∫⁻ ζ, (ball (0 : ℂ) R).indicator (fun ζ ↦ (w ζ)⁻¹) ζ ∂diskArea from
        (lintegral_indicator isOpen_ball.measurableSet _).symm]
    refine lintegral_congr fun ζ ↦ ?_
    dsimp [Pi.mul_apply]; rw [hf_enorm]
    by_cases hζ : ζ ∈ ball (0 : ℂ) R
    · rw [Set.indicator_of_mem hζ]
      have hpos : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hζ, norm_nonneg ζ]
      rw [ENNReal.rpow_two, sq, ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]
    · simp [hζ]
  have hf_memLp : MemLp f 2 (diskArea.withDensity w) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
      hf_meas.aestronglyMeasurable, ENNReal.toReal_ofNat, hf_l2]
    exact hIR_lt
  have hf_int_dA : Integrable f diskArea := ⟨hf_meas.aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr <| by
      simpa only [hf_enorm, lintegral_indicator isOpen_ball.measurableSet] using hIR_lt⟩
  have hPf_val : ∀ z ∈ ball (0 : ℂ) 1, analyticBergmanIntegral f z = (I_R.toReal : ℂ) := by
    intro z hz
    rw [analyticBergmanIntegral_apply_of_mem hz, diskArea_eq_measure,
      integral_diskAreaMeasure_eq_integral_circleAverage
        (diskArea_eq_measure ▸ integrable_analyticBergmanKernel_mul hf_int_dA hz)]
    have hcirc : ∀ r ∈ Ioo (0 : ℝ) 1,
        (2 * r) • Real.circleAverage (fun ζ ↦ f ζ * (1 - star ζ * z)⁻¹ ^ 2) 0 r =
          (2 * r) • Real.circleAverage f 0 r := fun r hr ↦ by
      congr 1; rw [Real.circleAverage_def, Real.circleAverage_def]
      by_cases hrR : r < R
      · have hf_eq : ∀ θ : ℝ, f (circleMap 0 r θ) = (((1 - r ^ 2)⁻¹ : ℝ) : ℂ) := fun θ ↦ by
          have hmem : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
            rw [mem_ball_zero_iff]; simp [circleMap, abs_of_pos hr.1, hrR]
          have hnorm : ‖circleMap 0 r θ‖ = r := by simp [circleMap, abs_of_pos hr.1]
          dsimp [f, gR]; rw [Set.indicator_of_mem hmem, hnorm]
        have hk := circleAverage_analyticBergmanKernel hz hr.1.le hr.2
        rw [Real.circleAverage_def] at hk
        simp_rw [hf_eq]
        rw [intervalIntegral.integral_const_mul, ← mul_smul_comm, hk, mul_one,
          intervalIntegral.integral_const, sub_zero, smul_smul,
          inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
      · have hzero : ∀ θ : ℝ, f (circleMap 0 r θ) = 0 := fun θ ↦ by
          have hnot : circleMap 0 r θ ∉ ball (0 : ℂ) R := by
            rw [mem_ball_zero_iff]; simp [circleMap, abs_of_pos hr.1, hrR]
          dsimp [f, gR]; rw [Set.indicator_of_notMem hnot, Complex.ofReal_zero]
        simp_rw [hzero, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hcirc,
      ← integral_diskAreaMeasure_eq_integral_circleAverage (diskArea_eq_measure ▸ hf_int_dA)]
    have hgR_int : Integrable gR diskAreaMeasure :=
      (funext fun ζ ↦ Complex.ofReal_re (gR ζ)) ▸
        Complex.reCLM.integrable_comp (diskArea_eq_measure ▸ hf_int_dA)
    have hf_real : (∫ ζ, f ζ ∂diskAreaMeasure) = Complex.ofReal (∫ ζ, gR ζ ∂diskAreaMeasure) := by
      simpa [f] using (integral_ofReal (𝕜 := ℂ) (μ := diskAreaMeasure) (f := gR))
    rw [hf_real]; congr 1
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hgR_nn) hgR_int.aestronglyMeasurable,
      ← diskArea_eq_measure, lintegral_congr hgR_enorm,
      lintegral_indicator isOpen_ball.measurableSet]
  have hPf_meas : AEStronglyMeasurable (analyticBergmanIntegral f) (diskArea.withDensity w) :=
    (diskArea_eq_measure.symm ▸ aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (differentiableOn_analyticBergmanIntegral hf_int_dA).continuousOn).mono_ac
      (withDensity_absolutelyContinuous diskArea w)
  have hPf_l2 : ∫⁻ z, ‖analyticBergmanIntegral f z‖ₑ ^ (2 : ℝ) ∂diskArea.withDensity w =
      I_R ^ (2 : ℝ) * ∫⁻ z, w z ∂diskArea := by
    rw [lintegral_withDensity_eq_lintegral_mul₀' hw_meas.aemeasurable (hPf_meas.eNorm.pow_const _)]
    have hae : ∀ᵐ z ∂diskArea, (w * fun z ↦ ‖analyticBergmanIntegral f z‖ₑ ^ (2 : ℝ)) z =
        I_R ^ (2 : ℝ) * w z := by
      filter_upwards [diskArea_eq_measure ▸ ae_mem_ball_diskAreaMeasure] with z hz
      dsimp [Pi.mul_apply]
      rw [hPf_val z hz, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hIR_lt.ne, mul_comm]
    rw [lintegral_congr_ae hae, lintegral_const_mul _ hw_meas]
  have hbd := hC hf_memLp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hPf_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hf_meas.aestronglyMeasurable, ENNReal.toReal_ofNat, hPf_l2, hf_l2] at hbd
  have hsq := ENNReal.rpow_le_rpow hbd zero_le_two
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two, sq] at hsq
  have hcancel : I_R * ∫⁻ z, w z ∂diskArea ≤ (C : ℝ≥0∞) ^ (2 : ℝ) :=
    (ENNReal.mul_le_mul_iff_right hIR_pos.ne' hIR_lt.ne).mp (by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hsq)
  exact not_lt_of_ge ((ENNReal.le_div_iff_mul_le (Or.inl hW_pos.ne') (Or.inl hW_lt.ne)).mpr hcancel)
    hm_gt

end Complex
