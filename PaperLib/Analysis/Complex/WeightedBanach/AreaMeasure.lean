/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedBanach.MoebiusKernels
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Normalized Weighted Disc Area Measure and Radial/Angular Integrals

This module develops the normalized weighted disc area measure
`Complex.normalizedWeightedDiskAreaMeasure α` on `Metric.ball (0 : ℂ) 1`
($dA_\alpha(z) = \frac{\alpha + 1}{\pi} (1 - |z|^2)^\alpha \, dA(z)$ for $\alpha > -1$),
polar-coordinate integration `Complex.lintegral_normalizedWeightedDiskAreaMeasure`,
`IsProbabilityMeasure`, exact radial Beta-moment identities
`Complex.lintegral_radial_pow_mul_one_sub_sq_rpow`, Parseval's identity on `AddCircle (1 : ℝ)`
(`Complex.hasSum_norm_sq_unitCircle`), and the guarded $p$-th power `Complex.guardedEnormRpow`.

## Main declarations

* `Complex.normalizedWeightedDiskAreaDensity`,
  `Complex.measurable_normalizedWeightedDiskAreaDensity`.
* `Complex.normalizedWeightedDiskAreaMeasure`,
  `Complex.lintegral_normalizedWeightedDiskAreaMeasure`,
  `Complex.lintegral_radial_pow_mul_one_sub_sq_rpow`,
  `Complex.instIsProbabilityMeasureNormalizedWeightedDiskAreaMeasure`,
  `Complex.normalizedWeightedDiskAreaMeasure_univ`.
* `Complex.hasSum_norm_sq_unitCircle`.
* `Complex.guardedEnormRpow`, `Complex.measurable_guardedEnormRpow`.

## References

* Aakriti Sharma, Ajay K. Sharma, *Compact and order bounded sum of weighted differentiation
  composition operators*, arXiv:2211.08845 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real Uniformity

namespace Complex

/-! ### Section 1: Normalized Weighted Disc Area Measure and Radial/Angular Integrals -/

section WeightedAreaMeasure

private lemma one_sub_norm_sq_pos_bh {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

/-- The density function `z ↦ ENNReal.ofReal ((α + 1) / π * (1 - ‖z‖ ^ 2) ^ α)` supported on
`Metric.ball (0 : ℂ) 1`. -/
def normalizedWeightedDiskAreaDensity (α : ℝ) (z : ℂ) : ℝ≥0∞ :=
  by classical exact
    if z ∈ ball (0 : ℂ) 1 then ENNReal.ofReal ((α + 1) / Real.pi * (1 - ‖z‖ ^ 2) ^ α) else 0

/-- Definitional formula for `Complex.normalizedWeightedDiskAreaDensity`. -/
theorem normalizedWeightedDiskAreaDensity_def (α : ℝ) (z : ℂ) :
    normalizedWeightedDiskAreaDensity α z =
      by classical exact
        if z ∈ ball (0 : ℂ) 1 then ENNReal.ofReal ((α + 1) / Real.pi * (1 - ‖z‖ ^ 2) ^ α) else 0 :=
  rfl

@[simp]
theorem normalizedWeightedDiskAreaDensity_of_mem (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    normalizedWeightedDiskAreaDensity α z =
      ENNReal.ofReal ((α + 1) / Real.pi * (1 - ‖z‖ ^ 2) ^ α) := by
  classical
  simp [normalizedWeightedDiskAreaDensity_def, hz]

@[simp]
theorem normalizedWeightedDiskAreaDensity_of_notMem (α : ℝ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    normalizedWeightedDiskAreaDensity α z = 0 := by
  classical
  simp [normalizedWeightedDiskAreaDensity_def, hz]

/-- Measurability of `Complex.normalizedWeightedDiskAreaDensity α`. -/
theorem measurable_normalizedWeightedDiskAreaDensity (α : ℝ) :
    Measurable (normalizedWeightedDiskAreaDensity α) := by
  have hind : normalizedWeightedDiskAreaDensity α = (ball (0 : ℂ) 1).indicator
      (fun z : ℂ ↦ ENNReal.ofReal ((α + 1) / Real.pi * (1 - ‖z‖ ^ 2) ^ α)) := by
    ext z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [normalizedWeightedDiskAreaDensity_of_mem α hz, indicator_of_mem hz]
    · rw [normalizedWeightedDiskAreaDensity_of_notMem α hz, indicator_of_notMem hz]
  rw [hind]
  refine Measurable.indicator ?_ isOpen_ball.measurableSet
  exact ENNReal.continuous_ofReal.measurable.comp
    (measurable_const.mul ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const α))

/-- The normalized weighted disc area measure
`dA_α(z) = ((α + 1) / π) * (1 - |z| ^ 2) ^ α dA(z)` on `ℂ`, supported on
`Metric.ball (0 : ℂ) 1`. -/
def normalizedWeightedDiskAreaMeasure (α : ℝ) : Measure ℂ :=
  volume.withDensity (normalizedWeightedDiskAreaDensity α)

/-- Definitional formula for `Complex.normalizedWeightedDiskAreaMeasure`. -/
theorem normalizedWeightedDiskAreaMeasure_def (α : ℝ) :
    normalizedWeightedDiskAreaMeasure α =
      volume.withDensity (normalizedWeightedDiskAreaDensity α) := rfl

theorem polarCoord_symm_eq_mul_circleChar (r θ : ℝ) :
    (Complex.polarCoord).symm (r, θ) =
      (r : ℂ) * PolydiscHardyCore.circleChar ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [Complex.polarCoord_symm_apply, PolydiscHardyCore.circleChar_coe_real]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : (2 * Real.pi * Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ)) =
      (θ : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  rw [harg, Complex.exp_mul_I]
  push_cast
  ring

theorem setLIntegral_Ioo_neg_pi_pi_eq_unitCircle (G : AddCircle (1 : ℝ) → ℝ≥0∞) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        G ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ ψ : AddCircle (1 : ℝ), G ψ ∂PolydiscHardyCore.unitCircleMeasure := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hscale :
      ∫⁻ t in Ioo (-1 / 2 : ℝ) (1 / 2),
          G (((2 * Real.pi * t) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
        ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi, G ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
    have hind : ∀ t : ℝ,
        (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator
          (fun x ↦ G (((2 * Real.pi * x) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) t =
        (Ioo (-Real.pi) Real.pi).indicator
          (fun θ ↦ G ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) (2 * Real.pi * t) := by
      intro t
      have hmem : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ↔ 2 * Real.pi * t ∈ Ioo (-Real.pi) Real.pi := by
        simp only [mem_Ioo]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith [Real.pi_pos]
      by_cases ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
      · rw [indicator_of_mem ht, indicator_of_mem (hmem.mp ht)]
      · rw [indicator_of_notMem ht, indicator_of_notMem (mt hmem.mpr ht)]
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    simp_rw [hind]
    let F : ℝ → ℝ≥0∞ := (Ioo (-Real.pi) Real.pi).indicator
      (fun x ↦ G ((x / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)))
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (2 * Real.pi) h2pi_pos.ne').toMeasurableEquiv
    have he_map : Measure.map e volume = ENNReal.ofReal (2 * Real.pi)⁻¹ • volume := by
      simpa [e, abs_of_pos h2pi_pos] using Real.map_volume_mul_left h2pi_pos.ne'
    calc ∫⁻ t, F (2 * Real.pi * t)
        = ∫⁻ t, F (e t) := rfl
      _ = ∫⁻ θ, F θ ∂(Measure.map e volume) := (e.measurableEmbedding.lintegral_map F).symm
      _ = ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ θ, F θ := by
          rw [he_map, lintegral_smul_measure, smul_eq_mul]
  have hsimp :
      (∫⁻ t in Ioo (-1 / 2 : ℝ) (1 / 2),
          G (((2 * Real.pi * t) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) =
        ∫⁻ ψ : AddCircle (1 : ℝ), G ψ ∂PolydiscHardyCore.unitCircleMeasure := by
    have hcongr : ∀ t : ℝ,
        G (((2 * Real.pi * t) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
          G (t : AddCircle (1 : ℝ)) := fun t ↦ by
      congr 2
      field_simp [Real.pi_ne_zero]
    simp_rw [hcongr]
    rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    have htop : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    have hpre := @AddCircle.lintegral_preimage 1 ⟨zero_lt_one⟩ (-1 / 2)
      (fun ψ : AddCircle (1 : ℝ) ↦ G ψ)
    rw [htop] at hpre
    have hvol : (∫⁻ b : AddCircle (1 : ℝ), G b) =
        ∫⁻ ψ : AddCircle (1 : ℝ), G ψ ∂PolydiscHardyCore.unitCircleMeasure := by
      rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.volume_eq_smul_haarAddCircle,
        lintegral_smul_measure, ENNReal.ofReal_one, one_smul]
    exact hpre.trans hvol
  rw [hsimp] at hscale
  have hmul := congrArg (fun x : ℝ≥0∞ ↦ ENNReal.ofReal (2 * Real.pi) * x) hscale
  rw [← mul_assoc, ← ENNReal.ofReal_mul h2pi_pos.le, mul_inv_cancel₀ h2pi_pos.ne',
    ENNReal.ofReal_one, one_mul] at hmul
  exact hmul.symm

/-- Polar-coordinate decomposition for `Complex.normalizedWeightedDiskAreaMeasure α` (`-1 < α`):
`∫⁻ z, g z ∂normalizedWeightedDiskAreaMeasure α =
  ∫⁻ r in Ioo 0 1, ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α) *
    ∫⁻ ψ, g (r * circleChar ψ) ∂unitCircleMeasure`. -/
theorem lintegral_normalizedWeightedDiskAreaMeasure {α : ℝ} (hα : -1 < α)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂normalizedWeightedDiskAreaMeasure α =
      ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α) *
          (∫⁻ ψ : AddCircle (1 : ℝ),
            g ((r : ℂ) * PolydiscHardyCore.circleChar ψ)
              ∂PolydiscHardyCore.unitCircleMeasure) := by
  have hα1 : 0 < α + 1 := by linarith
  rw [normalizedWeightedDiskAreaMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_normalizedWeightedDiskAreaDensity α) hg]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  change (∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 •
        (normalizedWeightedDiskAreaDensity α * g) ((Complex.polarCoord).symm p)) = _
  have hsplit_target :
      (∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 •
            (normalizedWeightedDiskAreaDensity α ((Complex.polarCoord).symm p) *
              g ((Complex.polarCoord).symm p))) =
      ∫⁻ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (p.1 * ((α + 1) / Real.pi * (1 - p.1 ^ 2) ^ α)) *
          g ((Complex.polarCoord).symm p) := by
    rw [← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine lintegral_congr fun ⟨r, θ⟩ ↦ ?_
    by_cases hrt : (r, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem hrt]
      rcases hrt with ⟨hr0 : 0 < r, hθ⟩
      have hnorm : ‖(Complex.polarCoord).symm (r, θ)‖ = r := by
        rw [norm_polarCoord_symm, abs_of_pos hr0]
      rcases lt_or_ge r 1 with hr1 | hr1
      · have hmem_sub : (r, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi :=
          ⟨⟨hr0, hr1⟩, hθ⟩
        have hmem_ball : (Complex.polarCoord).symm (r, θ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, hnorm]; exact hr1
        rw [indicator_of_mem hmem_sub, normalizedWeightedDiskAreaDensity_of_mem α hmem_ball,
          smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hr0.le, hnorm]
      · have hnot_sub : (r, θ) ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi :=
          fun h ↦ not_le_of_gt h.1.2 hr1
        have hnot_ball : (Complex.polarCoord).symm (r, θ) ∉ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, hnorm]; exact not_lt_of_ge hr1
        rw [indicator_of_notMem hnot_sub, normalizedWeightedDiskAreaDensity_of_notMem α hnot_ball,
          zero_mul, smul_zero]
    · have hnot_sub : (r, θ) ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi :=
        fun h ↦ hrt ⟨h.1.1, h.2⟩
      rw [indicator_of_notMem hrt, indicator_of_notMem hnot_sub]
  change (∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 •
        (normalizedWeightedDiskAreaDensity α ((Complex.polarCoord).symm p) *
          g ((Complex.polarCoord).symm p))) = _
  rw [hsplit_target]
  have hcont_pc : Continuous (fun p : ℝ × ℝ ↦ (Complex.polarCoord).symm p) := by
    simp_rw [Complex.polarCoord_symm_apply]
    exact Complex.continuous_ofReal.comp continuous_fst |>.mul
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).add
        ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul
          continuous_const))
  have hmeas_integrand :
      Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.1 * ((α + 1) / Real.pi * (1 - p.1 ^ 2) ^ α)) *
          g ((Complex.polarCoord).symm p)) := by
    refine Measurable.mul ?_ (hg.comp hcont_pc.measurable)
    exact ENNReal.continuous_ofReal.measurable.comp
      (measurable_fst.mul (measurable_const.mul
        ((measurable_const.sub (measurable_fst.pow_const 2)).pow_const α)))
  change (∫⁻ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (p.1 * ((α + 1) / Real.pi * (1 - p.1 ^ 2) ^ α)) *
        g ((Complex.polarCoord).symm p) ∂(volume.prod volume)) = _
  rw [MeasureTheory.setLIntegral_prod _ hmeas_integrand.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hinner :
      (∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (r * ((α + 1) / Real.pi * (1 - r ^ 2) ^ α)) *
            g ((Complex.polarCoord).symm (r, θ))) =
        ENNReal.ofReal (r * ((α + 1) / Real.pi * (1 - r ^ 2) ^ α)) *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            g ((r : ℂ) * PolydiscHardyCore.circleChar
              ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) := by
    have hmeas_θ : Measurable (fun θ : ℝ ↦ g ((Complex.polarCoord).symm (r, θ))) :=
      hg.comp (hcont_pc.comp (continuous_const.prodMk continuous_id)).measurable
    rw [lintegral_const_mul _ hmeas_θ]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [polarCoord_symm_eq_mul_circleChar]
  rw [hinner,
    setLIntegral_Ioo_neg_pi_pi_eq_unitCircle
      (fun ψ ↦ g ((r : ℂ) * PolydiscHardyCore.circleChar ψ)),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi0]

private lemma radial_deriv_aux {α : ℝ} (m : ℕ) {r : ℝ} (_hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun x : ℝ ↦ x ^ (2 * m + 2) * (1 - x ^ 2) ^ (α + 1))
      (2 * (m + 1 : ℝ) * r ^ (2 * m + 1) * (1 - r ^ 2) ^ α -
        2 * ((m : ℝ) + α + 2) * r ^ (2 * m + 3) * (1 - r ^ 2) ^ α) r := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg r]
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (2 * m + 2))
      (((2 * m + 2 : ℕ) : ℝ) * r ^ (2 * m + 1)) r := by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * m + 2) r
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
    have h := (hasDerivAt_pow 2 r).const_sub 1
    convert h using 1
    ring
  have hrpow : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ (α + 1))
      ((α + 1) * (1 - r ^ 2) ^ α * (-2 * r)) r := by
    convert hbase.rpow_const (p := α + 1) (Or.inl h1r2.ne') using 1
    rw [show (α + 1 - 1 : ℝ) = α by ring]
    ring
  have hprod := hpow.mul hrpow
  convert hprod using 1
  have hexp1 : (1 - r ^ 2) ^ (α + 1) = (1 - r ^ 2) ^ α * (1 - r ^ 2) := by
    rw [← Real.rpow_add_one h1r2.ne']
  have hr_pow1 : r ^ (2 * m + 2) = r ^ (2 * m + 1) * r := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, pow_succ]
  have hr_pow3 : r ^ (2 * m + 3) = r ^ (2 * m + 1) * r ^ 2 := by
    rw [show 2 * m + 3 = (2 * m + 1) + 2 by ring, pow_add]
  rw [hexp1, hr_pow1, hr_pow3]
  push_cast
  ring

private lemma tendsto_radial_pow_mul_one_sub_sq_rpow_Ioc {α : ℝ} (hα : -1 < α)
    (b : ℕ → ℝ) (hb0 : ∀ n, 0 < b n) (hb1 : ∀ n, b n < 1)
    (htend_b : Tendsto b atTop (𝓝 1)) (m : ℕ) :
    Tendsto
      (fun n : ℕ ↦ ∫ r in (0 : ℝ)..b n, 2 * (α + 1) * r ^ (2 * m + 1) * (1 - r ^ 2) ^ α)
      atTop (𝓝 ((risingCoeff (α + 2) m)⁻¹)) := by
  have hα1 : 0 < α + 1 := by linarith
  have hint_all : ∀ (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ),
      IntervalIntegrable
        (fun r : ℝ ↦ 2 * (α + 1) * r ^ (2 * k + 1) * (1 - r ^ 2) ^ α) volume 0 c := by
    intro c hc0 hc1 k
    refine ContinuousOn.intervalIntegrable_of_Icc hc0.le ?_
    refine ((continuous_const.mul (continuous_pow (2 * k + 1))).continuousOn).mul ?_
    exact ((continuous_const.sub (continuous_pow 2)).continuousOn).rpow_const fun x hx ↦ by
      left
      dsimp
      have hx0 : 0 ≤ x := hx.1
      have hxc : x ≤ c := hx.2
      nlinarith
  have hrec : ∀ (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ),
      ∫ r in (0 : ℝ)..c, 2 * (α + 1) * r ^ (2 * (k + 1) + 1) * (1 - r ^ 2) ^ α =
        ((k + 1 : ℝ) / ((k : ℝ) + α + 2)) *
          (∫ r in (0 : ℝ)..c, 2 * (α + 1) * r ^ (2 * k + 1) * (1 - r ^ 2) ^ α) -
        ((α + 1) / ((k : ℝ) + α + 2)) * (c ^ (2 * k + 2) * (1 - c ^ 2) ^ (α + 1)) := by
    intro c hc0 hc1 k
    have hk_den : (k : ℝ) + α + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hcont : ContinuousOn
        (fun x : ℝ ↦ x ^ (2 * k + 2) * (1 - x ^ 2) ^ (α + 1)) (Icc (0 : ℝ) c) := by
      refine (continuous_pow (2 * k + 2)).continuousOn.mul ?_
      exact ((continuous_const.sub (continuous_pow 2)).continuousOn).rpow_const
        fun _ _ ↦ Or.inr hα1.le
    have hderiv : ∀ r ∈ Ioo (0 : ℝ) c,
        HasDerivAt (fun x : ℝ ↦ x ^ (2 * k + 2) * (1 - x ^ 2) ^ (α + 1))
          (2 * (k + 1 : ℝ) * r ^ (2 * k + 1) * (1 - r ^ 2) ^ α -
            2 * ((k : ℝ) + α + 2) * r ^ (2 * k + 3) * (1 - r ^ 2) ^ α) r := fun r hr ↦
      radial_deriv_aux k hr.1 (hr.2.trans hc1)
    have hint1 : IntervalIntegrable
        (fun r : ℝ ↦ 2 * (k + 1 : ℝ) * r ^ (2 * k + 1) * (1 - r ^ 2) ^ α) volume 0 c := by
      have hcongr : (fun r : ℝ ↦ 2 * (k + 1 : ℝ) * r ^ (2 * k + 1) * (1 - r ^ 2) ^ α) =
          fun r ↦ ((k + 1 : ℝ) / (α + 1)) * (2 * (α + 1) * r ^ (2 * k + 1) * (1 - r ^ 2) ^ α) := by
        ext r; field_simp [hα1.ne']
      rw [hcongr]
      exact (hint_all c hc0 hc1 k).const_mul _
    have hint2 : IntervalIntegrable
        (fun r : ℝ ↦ 2 * ((k : ℝ) + α + 2) * r ^ (2 * k + 3) * (1 - r ^ 2) ^ α) volume 0 c := by
      have hcongr :
          (fun r : ℝ ↦ 2 * ((k : ℝ) + α + 2) * r ^ (2 * k + 3) * (1 - r ^ 2) ^ α) =
          fun r ↦ (((k : ℝ) + α + 2) / (α + 1)) *
            (2 * (α + 1) * r ^ (2 * (k + 1) + 1) * (1 - r ^ 2) ^ α) := by
        ext r
        rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
        field_simp [hα1.ne']
      rw [hcongr]
      exact (hint_all c hc0 hc1 (k + 1)).const_mul _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc0.le hcont hderiv
      (hint1.sub hint2)
    have hzero : (0 : ℝ) ^ (2 * k + 2) * (1 - (0 : ℝ) ^ 2) ^ (α + 1) = 0 := by simp
    rw [hzero, sub_zero, intervalIntegral.integral_sub hint1 hint2] at hftc
    have hi1 : (∫ r in (0 : ℝ)..c, 2 * (k + 1 : ℝ) * r ^ (2 * k + 1) * (1 - r ^ 2) ^ α) =
        ((k + 1 : ℝ) / (α + 1)) *
          ∫ r in (0 : ℝ)..c, 2 * (α + 1) * r ^ (2 * k + 1) * (1 - r ^ 2) ^ α := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      field_simp [hα1.ne']
    have hi2 : (∫ r in (0 : ℝ)..c, 2 * ((k : ℝ) + α + 2) * r ^ (2 * k + 3) * (1 - r ^ 2) ^ α) =
        (((k : ℝ) + α + 2) / (α + 1)) *
          ∫ r in (0 : ℝ)..c, 2 * (α + 1) * r ^ (2 * (k + 1) + 1) * (1 - r ^ 2) ^ α := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
      field_simp [hα1.ne']
    rw [hi1, hi2] at hftc
    field_simp [hα1.ne', hk_den] at hftc ⊢
    linarith
  have hbase0 : ∀ (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1),
      ∫ r in (0 : ℝ)..c, 2 * (α + 1) * r ^ (2 * 0 + 1) * (1 - r ^ 2) ^ α =
        1 - (1 - c ^ 2) ^ (α + 1) := by
    intro c hc0 hc1
    have hderiv0 : ∀ r ∈ Ioo (0 : ℝ) c,
        HasDerivAt (fun x : ℝ ↦ -(1 - x ^ 2) ^ (α + 1))
          (2 * (α + 1) * r ^ (2 * 0 + 1) * (1 - r ^ 2) ^ α) r := fun r hr ↦ by
      have h1r2 : 0 < 1 - r ^ 2 := by
        have hr1 : r < 1 := hr.2.trans hc1
        have hr0 : 0 < r := hr.1
        nlinarith
      have hb_d : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
        have h := (hasDerivAt_pow 2 r).const_sub 1
        convert h using 1
        ring
      have hrp := (hb_d.rpow_const (p := α + 1) (Or.inl h1r2.ne')).neg
      convert hrp using 1
      have hexp : (1 - r ^ 2) ^ ((α + 1) - 1) = (1 - r ^ 2) ^ α := by congr 1; ring
      rw [hexp, pow_one]
      ring
    have hcont0 : ContinuousOn (fun x : ℝ ↦ -(1 - x ^ 2) ^ (α + 1)) (Icc (0 : ℝ) c) :=
      (((continuous_const.sub (continuous_pow 2)).continuousOn).rpow_const
        fun _ _ ↦ Or.inr hα1.le).neg
    have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc0.le hcont0
      hderiv0 (hint_all c hc0 hc1 0)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.one_rpow] at hftc0
    linarith
  have htend_pow : Tendsto (fun n : ℕ ↦ (1 - (b n) ^ 2) ^ (α + 1)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ 1 - (b n) ^ 2) atTop (𝓝 (1 - (1 : ℝ) ^ 2)) :=
      tendsto_const_nhds.sub (htend_b.pow 2)
    rw [one_pow, sub_self] at h2
    have h3 : Tendsto (fun n : ℕ ↦ (1 - (b n) ^ 2) ^ (α + 1)) atTop (𝓝 ((0 : ℝ) ^ (α + 1))) :=
      ((continuous_id.rpow_const (p := α + 1) fun _ ↦ Or.inr hα1.le).tendsto 0).comp h2
    rwa [Real.zero_rpow hα1.ne'] at h3
  have htend_rem : ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦ (b n) ^ (2 * k + 2) * (1 - (b n) ^ 2) ^ (α + 1)) atTop (𝓝 0) :=
    fun k ↦ by
      simpa using (htend_b.pow (2 * k + 2)).mul htend_pow
  induction m with
  | zero =>
    have hcongr :
        (fun n : ℕ ↦ ∫ r in (0 : ℝ)..b n, 2 * (α + 1) * r ^ (2 * 0 + 1) * (1 - r ^ 2) ^ α) =
        fun n : ℕ ↦ 1 - (1 - (b n) ^ 2) ^ (α + 1) :=
      funext fun n ↦ hbase0 (b n) (hb0 n) (hb1 n)
    rw [hcongr, risingCoeff_zero, inv_one]
    simpa using tendsto_const_nhds.sub htend_pow
  | succ k ih =>
    have hcongr :
        (fun n : ℕ ↦ ∫ r in (0 : ℝ)..b n, 2 * (α + 1) * r ^ (2 * (k + 1) + 1) * (1 - r ^ 2) ^ α) =
        fun n : ℕ ↦
          ((k + 1 : ℝ) / ((k : ℝ) + α + 2)) *
            (∫ r in (0 : ℝ)..b n, 2 * (α + 1) * r ^ (2 * k + 1) * (1 - r ^ 2) ^ α) -
          ((α + 1) / ((k : ℝ) + α + 2)) * ((b n) ^ (2 * k + 2) * (1 - (b n) ^ 2) ^ (α + 1)) :=
      funext fun n ↦ hrec (b n) (hb0 n) (hb1 n) k
    rw [hcongr]
    have hrc : (risingCoeff (α + 2) (k + 1))⁻¹ =
        ((k + 1 : ℝ) / ((k : ℝ) + α + 2)) * (risingCoeff (α + 2) k)⁻¹ -
          ((α + 1) / ((k : ℝ) + α + 2)) * 0 := by
      rw [risingCoeff_succ, mul_zero, sub_zero]
      have hk_den : (k : ℝ) + α + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk1_den : (k : ℝ) + 1 ≠ 0 := by positivity
      have hrc0 : risingCoeff (α + 2) k ≠ 0 := by
        rw [risingCoeff_def]
        refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
        linarith [Nat.cast_nonneg (α := ℝ) i]
      have hadd : α + 2 + (k : ℝ) = (k : ℝ) + α + 2 := by ring
      rw [hadd]
      field_simp [hk_den, hk1_den, hrc0]
    rw [hrc]
    exact (tendsto_const_nhds.mul ih).sub (tendsto_const_nhds.mul (htend_rem k))

/-- Radial Beta-moment identity for `-1 < α` and `m : ℕ`:
`∫⁻ r in Ioo 0 1, ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α * (r ^ 2) ^ m) =
  ENNReal.ofReal ((risingCoeff (α + 2) m)⁻¹)`. -/
theorem lintegral_radial_pow_mul_one_sub_sq_rpow {α : ℝ} (hα : -1 < α) (m : ℕ) :
    ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α * (r ^ 2) ^ m) =
      ENNReal.ofReal ((risingCoeff (α + 2) m)⁻¹) := by
  have hα1 : 0 < α + 1 := by linarith
  let b : ℕ → ℝ := fun n ↦ 1 - (n + 2 : ℝ)⁻¹
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n ↦ by
    dsimp only [b]
    have hle : (n + 2 : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ zero_lt_two (by linarith)
    linarith
  have hb_lt1 : ∀ n : ℕ, b n < 1 := fun n ↦ by
    dsimp only [b]
    linarith [show (0 : ℝ) < (n + 2 : ℝ)⁻¹ by positivity]
  have hb_mono : Monotone b := fun p q hpq ↦ by
    dsimp only [b]
    have hle : (q + 2 : ℝ)⁻¹ ≤ (p + 2 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hpq 2)
    linarith
  have hIoo_eq : Ioo (0 : ℝ) 1 = ⋃ n : ℕ, Ioo (0 : ℝ) (b n) := by
    ext r
    simp only [mem_iUnion, mem_Ioo]
    refine ⟨fun ⟨hr0, hr1⟩ ↦ ?_, fun ⟨n, hr0, hrb⟩ ↦ ⟨hr0, hrb.trans (hb_lt1 n)⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr1)
    refine ⟨n, hr0, ?_⟩
    dsimp only [b]
    have hle : (n + 2 : ℝ)⁻¹ ≤ 1 / ((n : ℝ) + 1) := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    linarith
  have hmono_set : Monotone (fun n : ℕ ↦ Ioo (0 : ℝ) (b n)) := fun p q hpq ↦
    Ioo_subset_Ioo_right (hb_mono hpq)
  rw [hIoo_eq, MeasureTheory.setLIntegral_iUnion_of_directed _ hmono_set.directed_le]
  have hval_n : ∀ n : ℕ,
      (∫⁻ r in Ioo (0 : ℝ) (b n),
          ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α * (r ^ 2) ^ m)) =
        ENNReal.ofReal
          (∫ r in (0 : ℝ)..b n, 2 * (α + 1) * r ^ (2 * m + 1) * (1 - r ^ 2) ^ α) := by
    intro n
    have hcont : ContinuousOn
        (fun r : ℝ ↦ 2 * (α + 1) * r ^ (2 * m + 1) * (1 - r ^ 2) ^ α) (Icc (0 : ℝ) (b n)) := by
      refine ((continuous_const.mul (continuous_pow (2 * m + 1))).continuousOn).mul ?_
      exact ((continuous_const.sub (continuous_pow 2)).continuousOn).rpow_const fun x hx ↦ by
        left
        dsimp
        have hx0 : 0 ≤ x := hx.1
        have hxb : x ≤ b n := hx.2
        have hbn1 : b n < 1 := hb_lt1 n
        nlinarith
    have hint : IntervalIntegrable
        (fun r : ℝ ↦ 2 * (α + 1) * r ^ (2 * m + 1) * (1 - r ^ 2) ^ α) volume 0 (b n) :=
      hcont.intervalIntegrable_of_Icc (hb_pos n).le
    have hnn : ∀ r ∈ Ioc (0 : ℝ) (b n),
        0 ≤ 2 * (α + 1) * r ^ (2 * m + 1) * (1 - r ^ 2) ^ α := fun r hr ↦ by
      have hr0 : 0 ≤ r := hr.1.le
      have hr1 : r < 1 := hr.2.trans_lt (hb_lt1 n)
      have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
      positivity
    have hofReal := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      hint.1 ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hnn))
    rw [← intervalIntegral.integral_of_le (hb_pos n).le] at hofReal
    rw [hofReal, setLIntegral_congr Ioo_ae_eq_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    congr 1
    rw [← pow_mul, show 2 * m + 1 = 1 + 2 * m by ring, pow_add, pow_one]
    ring
  simp_rw [hval_n]
  have htend_b : Tendsto b atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [sub_zero] at htend_b
  have htend_enn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_radial_pow_mul_one_sub_sq_rpow_Ioc hα b hb_pos hb_lt1 htend_b m)
  refine tendsto_nhds_unique ?_ htend_enn
  refine tendsto_atTop_iSup fun p q hpq ↦ ?_
  dsimp only [Function.comp_def]
  rw [← hval_n p, ← hval_n q]
  exact lintegral_mono_set (hmono_set hpq)

/-- For `-1 < α`, `Complex.normalizedWeightedDiskAreaMeasure α` is a probability measure on `ℂ`. -/
instance instIsProbabilityMeasureNormalizedWeightedDiskAreaMeasure (α : ℝ) [Fact (-1 < α)] :
    IsProbabilityMeasure (normalizedWeightedDiskAreaMeasure α) where
  measure_univ := by
    have hα : -1 < α := Fact.out
    rw [← lintegral_one, lintegral_normalizedWeightedDiskAreaMeasure hα measurable_const]
    have : Fact (-1 < α) := ⟨hα⟩
    have hinner :
        (∫⁻ _ : AddCircle (1 : ℝ), (1 : ℝ≥0∞) ∂PolydiscHardyCore.unitCircleMeasure) = 1 := by
      rw [lintegral_one, measure_univ]
    simp_rw [hinner, mul_one]
    have h0 := lintegral_radial_pow_mul_one_sub_sq_rpow hα 0
    simp only [pow_zero, mul_one, risingCoeff_zero, inv_one, ENNReal.ofReal_one] at h0
    exact h0

/-- For `-1 < α`, the total mass of `Complex.normalizedWeightedDiskAreaMeasure α` is `1`. -/
theorem normalizedWeightedDiskAreaMeasure_univ {α : ℝ} (hα : -1 < α) :
    normalizedWeightedDiskAreaMeasure α univ = 1 := by
  have : Fact (-1 < α) := ⟨hα⟩
  exact measure_univ

private lemma integral_fourier_eq_zero_bh {n : ℤ} (hn : n ≠ 0) :
    ∫ ψ : AddCircle (1 : ℝ), AddCircle.fourier (T :=
        1) n ψ ∂PolydiscHardyCore.unitCircleMeasure = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hfc := congrFun (AddCircle.fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-n)
  simp only [AddCircle.fourierCoeff, Pi.single_apply, neg_eq_zero, hn, ↓reduceIte, neg_neg,
    smul_eq_mul, mul_one] at hfc
  rwa [PolydiscHardyCore.unitCircleMeasure_def]

/-- Parseval identity on `AddCircle (1 : ℝ)` for analytic power series `f(θ) = ∑' m, b_m e^{2πimθ}`
with `Summable (fun m ↦ ‖b m‖)`. -/
theorem hasSum_norm_sq_unitCircle {b : ℕ → ℂ} (hb : Summable fun m : ℕ ↦ ‖b m‖)
    {f : AddCircle (1 : ℝ) → ℂ}
    (hf : ∀ θ : AddCircle (1 : ℝ),
      HasSum (fun m : ℕ ↦ b m * PolydiscHardyCore.circleChar θ ^ m) (f θ)) :
    HasSum (fun m : ℕ ↦ ‖b m‖ ^ 2)
      (∫ θ : AddCircle (1 : ℝ), ‖f θ‖ ^ 2 ∂PolydiscHardyCore.unitCircleMeasure) := by
  have hf_tsum : ∀ θ : AddCircle (1 : ℝ),
      f θ = ∑' m : ℕ, b m * PolydiscHardyCore.circleChar θ ^ m := fun θ ↦ (hf θ).tsum_eq.symm
  have hbound_f : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : AddCircle (1 : ℝ), ‖f θ‖ ≤ M := by
    refine ⟨∑' m : ℕ, ‖b m‖, tsum_nonneg fun _ ↦ norm_nonneg _, fun θ ↦ ?_⟩
    rw [hf_tsum θ]
    calc ‖∑' m : ℕ, b m * PolydiscHardyCore.circleChar θ ^ m‖
        ≤ ∑' m : ℕ, ‖b m * PolydiscHardyCore.circleChar θ ^ m‖ := norm_tsum_le_tsum_norm (by
          simpa [norm_mul, norm_pow, PolydiscHardyCore.norm_circleChar] using hb)
      _ = ∑' m : ℕ, ‖b m‖ := by
          congr 1; ext m; simp [PolydiscHardyCore.norm_circleChar]
  obtain ⟨M, _hM0, hMf⟩ := hbound_f
  have hrow : ∀ m : ℕ,
      ∫ θ : AddCircle (1 : ℝ),
        (b m * PolydiscHardyCore.circleChar θ ^ m) * star (f θ)
          ∂PolydiscHardyCore.unitCircleMeasure = ((‖b m‖ ^ 2 : ℝ) : ℂ) := by
    intro m
    have hsum_m :
        HasSum (fun n : ℕ ↦ ∫ θ : AddCircle (1 : ℝ),
          (b m * PolydiscHardyCore.circleChar θ ^ m) *
            (star (b n) * PolydiscHardyCore.circleChar (-θ) ^ n)
            ∂PolydiscHardyCore.unitCircleMeasure)
          (∫ θ : AddCircle (1 : ℝ),
            (b m * PolydiscHardyCore.circleChar θ ^ m) * star (f θ)
              ∂PolydiscHardyCore.unitCircleMeasure) := by
      have hsum_fn : HasSum
          (fun n : ℕ ↦ ∫ θ : AddCircle (1 : ℝ),
            (b m * PolydiscHardyCore.circleChar θ ^ m) *
              (star (b n) * PolydiscHardyCore.circleChar (-θ) ^ n)
              ∂PolydiscHardyCore.unitCircleMeasure)
          (∫ θ : AddCircle (1 : ℝ),
            (∑' n : ℕ, (b m * PolydiscHardyCore.circleChar θ ^ m) *
              (star (b n) * PolydiscHardyCore.circleChar (-θ) ^ n))
              ∂PolydiscHardyCore.unitCircleMeasure) := by
        refine MeasureTheory.hasSum_integral_of_summable_integral_norm ?_ ?_
        · intro n
          exact ((continuous_const.mul (PolydiscHardyCore.continuous_circleChar.pow m)).mul
            (continuous_const.mul ((PolydiscHardyCore.continuous_circleChar.comp
              continuous_neg).pow n))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · have hconst_int : ∀ n : ℕ,
              (∫ θ : AddCircle (1 : ℝ),
                ‖(b m * PolydiscHardyCore.circleChar θ ^ m) *
                  (star (b n) * PolydiscHardyCore.circleChar (-θ) ^ n)‖
                  ∂PolydiscHardyCore.unitCircleMeasure) = ‖b m‖ * ‖b n‖ := fun n ↦ by
            have hpt : ∀ θ : AddCircle (1 : ℝ),
                ‖(b m * PolydiscHardyCore.circleChar θ ^ m) *
                  (star (b n) * PolydiscHardyCore.circleChar (-θ) ^ n)‖ =
                  ‖b m‖ * ‖b n‖ := fun θ ↦ by
              simp [norm_pow, PolydiscHardyCore.norm_circleChar]
            simp_rw [hpt]
            rw [integral_const, MeasureTheory.probReal_univ, one_smul]
          simp_rw [hconst_int]
          exact hb.mul_left ‖b m‖
      have hrhs : (∫ θ : AddCircle (1 : ℝ),
            (∑' n : ℕ, (b m * PolydiscHardyCore.circleChar θ ^ m) *
              (star (b n) * PolydiscHardyCore.circleChar (-θ) ^ n))
              ∂PolydiscHardyCore.unitCircleMeasure) =
          ∫ θ : AddCircle (1 : ℝ),
            (b m * PolydiscHardyCore.circleChar θ ^ m) * star (f θ)
              ∂PolydiscHardyCore.unitCircleMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
        have hconj_sum : HasSum
            (fun n : ℕ ↦ star (b n) * PolydiscHardyCore.circleChar (-θ) ^ n) (star (f θ)) := by
          have hstar := (hf θ).star
          refine hstar.congr_fun fun n ↦ ?_
          simp [PolydiscHardyCore.circleChar_neg]
        exact (hconj_sum.mul_left _).tsum_eq
      exact hrhs ▸ hsum_fn
    have hterm_n : ∀ n : ℕ,
        (∫ θ : AddCircle (1 : ℝ),
          (b m * PolydiscHardyCore.circleChar θ ^ m) *
            (star (b n) * PolydiscHardyCore.circleChar (-θ) ^ n)
            ∂PolydiscHardyCore.unitCircleMeasure) =
          if n = m then ((‖b m‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro n
      have hrew : ∀ θ : AddCircle (1 : ℝ),
          (b m * PolydiscHardyCore.circleChar θ ^ m) *
            (star (b n) * PolydiscHardyCore.circleChar (-θ) ^ n) =
          (b m * star (b n)) * AddCircle.fourier (T := 1) ((m : ℤ) - n) θ := fun θ ↦ by
        calc (b m * PolydiscHardyCore.circleChar θ ^ m) *
              (star (b n) * PolydiscHardyCore.circleChar (-θ) ^ n)
            = (b m * star (b n)) *
                (PolydiscHardyCore.circleChar θ ^ (m : ℤ) /
                  PolydiscHardyCore.circleChar θ ^ (n : ℤ)) := by
              rw [PolydiscHardyCore.circleChar_neg, ← PolydiscHardyCore.circleChar_inv, inv_pow]
              simp only [zpow_natCast]
              ring
          _ = (b m * star (b n)) * AddCircle.fourier (T := 1) ((m : ℤ) - n) θ := by
              rw [← zpow_sub₀ (PolydiscHardyCore.circleChar_ne_zero θ),
                PolydiscHardyCore.circleChar_zpow]
      simp_rw [hrew, integral_const_mul]
      by_cases hnm : n = m
      · subst hnm
        have hbn2 : b n * star (b n) = ((‖b n‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hbn2]
        simp only [sub_self, AddCircle.fourier_zero, integral_const,
          MeasureTheory.probReal_univ, one_smul, mul_one, ↓reduceIte]
      · have hne : (m : ℤ) - n ≠ 0 := by omega
        rw [integral_fourier_eq_zero_bh hne, mul_zero]
        exact (ite_eq_right hnm).symm
    simp_rw [hterm_n] at hsum_m
    exact hsum_m.unique (hasSum_ite_eq m ((‖b m‖ ^ 2 : ℝ) : ℂ))
  have hf_cont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun θ₀ ↦ ?_
    have hunif : TendstoUniformlyOn
        (fun (s : Finset ℕ) (θ : AddCircle (1 : ℝ)) ↦
          ∑ m ∈ s, b m * PolydiscHardyCore.circleChar θ ^ m) f atTop univ := by
      have hu := tendstoUniformlyOn_tsum
        (f := fun (m : ℕ) (θ : AddCircle (1 : ℝ)) ↦ b m * PolydiscHardyCore.circleChar θ ^ m)
        (s := (univ : Set (AddCircle (1 : ℝ)))) hb
        (fun m θ _ ↦ by
          rw [norm_mul, norm_pow, PolydiscHardyCore.norm_circleChar, one_pow, mul_one])
      refine hu.congr_right fun θ _ ↦ (hf θ).tsum_eq
    have hcont_s : ∀ s : Finset ℕ,
        ContinuousOn (fun θ : AddCircle (1 : ℝ) ↦
          ∑ m ∈ s, b m * PolydiscHardyCore.circleChar θ ^ m) univ := by
      intro s
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuousOn_const
      | insert a s ha ih =>
        have hterm : ContinuousOn (fun θ : AddCircle (1 : ℝ) ↦
            b a * PolydiscHardyCore.circleChar θ ^ a) univ :=
          (continuous_const.mul (PolydiscHardyCore.continuous_circleChar.pow a)).continuousOn
        simp only [Finset.sum_insert ha]
        exact hterm.add ih
    exact (hunif.continuousOn (Eventually.of_forall hcont_s).frequently
      θ₀ (mem_univ θ₀)).continuousAt Filter.univ_mem
  have hcol :
      HasSum (fun m : ℕ ↦ ∫ θ : AddCircle (1 : ℝ),
        (b m * PolydiscHardyCore.circleChar θ ^ m) * star (f θ)
          ∂PolydiscHardyCore.unitCircleMeasure)
        (∫ θ : AddCircle (1 : ℝ), f θ * star (f θ) ∂PolydiscHardyCore.unitCircleMeasure) := by
    have hcol_fn : HasSum
        (fun m : ℕ ↦ ∫ θ : AddCircle (1 : ℝ),
          (b m * PolydiscHardyCore.circleChar θ ^ m) * star (f θ)
            ∂PolydiscHardyCore.unitCircleMeasure)
        (∫ θ : AddCircle (1 : ℝ),
          (∑' m : ℕ, (b m * PolydiscHardyCore.circleChar θ ^ m) * star (f θ))
            ∂PolydiscHardyCore.unitCircleMeasure) := by
      refine MeasureTheory.hasSum_integral_of_summable_integral_norm ?_ ?_
      · intro m
        exact ((continuous_const.mul (PolydiscHardyCore.continuous_circleChar.pow m)).mul
          hf_cont.star).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · have hle : ∀ m : ℕ,
            (∫ θ : AddCircle (1 : ℝ),
              ‖(b m * PolydiscHardyCore.circleChar θ ^ m) * star (f θ)‖
                ∂PolydiscHardyCore.unitCircleMeasure) ≤ M * ‖b m‖ := fun m ↦ by
          have hint_lhs : Integrable (fun θ : AddCircle (1 : ℝ) ↦
              ‖(b m * PolydiscHardyCore.circleChar θ ^ m) * star (f θ)‖)
                PolydiscHardyCore.unitCircleMeasure :=
            (((continuous_const.mul (PolydiscHardyCore.continuous_circleChar.pow m)).mul
              hf_cont.star).norm).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          calc (∫ θ : AddCircle (1 : ℝ),
                ‖(b m * PolydiscHardyCore.circleChar θ ^ m) * star (f θ)‖
                  ∂PolydiscHardyCore.unitCircleMeasure)
              ≤ ∫ _ : AddCircle (1 : ℝ), M * ‖b m‖ ∂PolydiscHardyCore.unitCircleMeasure := by
                refine integral_mono hint_lhs (integrable_const (M * ‖b m‖)) fun θ ↦ ?_
                rw [norm_mul, norm_mul, norm_pow, PolydiscHardyCore.norm_circleChar, one_pow,
                  mul_one, norm_star, mul_comm]
                exact mul_le_mul_of_nonneg_right (hMf θ) (norm_nonneg _)
            _ = M * ‖b m‖ := by rw [integral_const, MeasureTheory.probReal_univ, one_smul]
        exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle
          (hb.mul_left M)
    have hrhs_col : (∫ θ : AddCircle (1 : ℝ),
          (∑' m : ℕ, (b m * PolydiscHardyCore.circleChar θ ^ m) * star (f θ))
            ∂PolydiscHardyCore.unitCircleMeasure) =
        ∫ θ : AddCircle (1 : ℝ), f θ * star (f θ) ∂PolydiscHardyCore.unitCircleMeasure := by
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      exact ((hf θ).mul_right (star (f θ))).tsum_eq
    exact hrhs_col ▸ hcol_fn
  simp_rw [hrow] at hcol
  have hre := Complex.reCLM.hasSum hcol
  have hint_sq :
      (∫ θ : AddCircle (1 : ℝ), f θ * star (f θ) ∂PolydiscHardyCore.unitCircleMeasure).re =
        ∫ θ : AddCircle (1 : ℝ), ‖f θ‖ ^ 2 ∂PolydiscHardyCore.unitCircleMeasure := by
    have hint_f2 : Integrable (fun θ : AddCircle (1 : ℝ) ↦ f θ * star (f θ))
        PolydiscHardyCore.unitCircleMeasure :=
      (hf_cont.mul hf_cont.star).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomp := Complex.reCLM.integral_comp_comm hint_f2
    change ∫ θ : AddCircle (1 : ℝ), (f θ * star (f θ)).re ∂PolydiscHardyCore.unitCircleMeasure =
      (∫ θ : AddCircle (1 : ℝ), f θ * star (f θ) ∂PolydiscHardyCore.unitCircleMeasure).re at hcomp
    rw [← hcomp]
    congr 1
    ext θ
    have hmc : f θ * star (f θ) = ((‖f θ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmc, Complex.ofReal_re]
  change HasSum (fun m : ℕ ↦ ‖b m‖ ^ 2)
    (∫ θ : AddCircle (1 : ℝ), f θ * star (f θ) ∂PolydiscHardyCore.unitCircleMeasure).re at hre
  rwa [hint_sq] at hre

end WeightedAreaMeasure

/-! ### Section 2: Weighted Bergman Spaces $A_\alpha^p(\mathbb{D})$ -/

section BergmanSpace

/-- Guarded extended-nonnegative $p$-th power `if 0 < p then ‖w‖ₑ ^ p else 0` used for
unconditional quasi-normed vector space operations on Bergman and Hardy spaces. -/
def guardedEnormRpow (p : ℝ) (w : ℂ) : ℝ≥0∞ :=
  by classical exact if 0 < p then ‖w‖ₑ ^ p else 0

/-- Definitional formula for `Complex.guardedEnormRpow`. -/
theorem guardedEnormRpow_def (p : ℝ) (w : ℂ) :
    guardedEnormRpow p w = by classical exact if 0 < p then ‖w‖ₑ ^ p else 0 := rfl

@[simp, grind =]
theorem guardedEnormRpow_of_pos {p : ℝ} (hp : 0 < p) (w : ℂ) :
    guardedEnormRpow p w = ‖w‖ₑ ^ p := by
  classical
  exact ite_eq_left hp

@[simp, grind =]
theorem guardedEnormRpow_of_nonpos {p : ℝ} (hp : p ≤ 0) (w : ℂ) :
    guardedEnormRpow p w = 0 := by
  classical
  exact ite_eq_right (not_lt.mpr hp)

@[simp, grind =]
theorem guardedEnormRpow_zero (p : ℝ) : guardedEnormRpow p 0 = 0 := by
  classical
  rw [guardedEnormRpow_def]
  split_ifs with hp
  · simp [ENNReal.zero_rpow_of_pos hp]
  · rfl

@[simp]
theorem guardedEnormRpow_neg (p : ℝ) (w : ℂ) :
    guardedEnormRpow p (-w) = guardedEnormRpow p w := by
  classical
  simp [guardedEnormRpow_def]

theorem guardedEnormRpow_smul (p : ℝ) (c w : ℂ) :
    guardedEnormRpow p (c * w) = ‖c‖ₑ ^ p * guardedEnormRpow p w := by
  classical
  rw [guardedEnormRpow_def, guardedEnormRpow_def]
  split_ifs with hp
  · rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  · simp

theorem guardedEnormRpow_add_le (p : ℝ) (u v : ℂ) :
    guardedEnormRpow p (u + v) ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ (p - 1))) *
        (guardedEnormRpow p u + guardedEnormRpow p v) := by
  classical
  rw [guardedEnormRpow_def, guardedEnormRpow_def, guardedEnormRpow_def]
  split_ifs with hp
  · have htri : ‖u + v‖ₑ ≤ ‖u‖ₑ + ‖v‖ₑ := eNorm_add_le u v
    rcases le_total p 1 with hp1 | hp1
    · have h1 : (‖u‖ₑ + ‖v‖ₑ) ^ p ≤ ‖u‖ₑ ^ p + ‖v‖ₑ ^ p :=
        ENNReal.rpow_add_le_add_rpow ‖u‖ₑ ‖v‖ₑ hp.le hp1
      have hmax : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 ((2 : ℝ) ^ (p - 1))) :=
        ENNReal.one_le_ofReal.mpr (le_max_left (1 : ℝ) ((2 : ℝ) ^ (p - 1)))
      calc ‖u + v‖ₑ ^ p ≤ (‖u‖ₑ + ‖v‖ₑ) ^ p := ENNReal.rpow_le_rpow htri hp.le
        _ ≤ ‖u‖ₑ ^ p + ‖v‖ₑ ^ p := h1
        _ = 1 * (‖u‖ₑ ^ p + ‖v‖ₑ ^ p) := (one_mul _).symm
        _ ≤ ENNReal.ofReal (max 1 ((2 : ℝ) ^ (p - 1))) * (‖u‖ₑ ^ p + ‖v‖ₑ ^ p) :=
            mul_le_mul_of_nonneg_right hmax zero_le
    · have h1 : (‖u‖ₑ + ‖v‖ₑ) ^ p ≤
          ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (‖u‖ₑ ^ p + ‖v‖ₑ ^ p) := by
        have h := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖u‖ₑ ‖v‖ₑ hp1
        rwa [← ENNReal.ofReal_ofNat (n := 2), ENNReal.ofReal_rpow_of_pos zero_lt_two] at h
      have hmax : ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) ≤
          ENNReal.ofReal (max 1 ((2 : ℝ) ^ (p - 1))) :=
        ENNReal.ofReal_le_ofReal (le_max_right (1 : ℝ) ((2 : ℝ) ^ (p - 1)))
      calc ‖u + v‖ₑ ^ p ≤ (‖u‖ₑ + ‖v‖ₑ) ^ p := ENNReal.rpow_le_rpow htri hp.le
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (‖u‖ₑ ^ p + ‖v‖ₑ ^ p) := h1
        _ ≤ ENNReal.ofReal (max 1 ((2 : ℝ) ^ (p - 1))) * (‖u‖ₑ ^ p + ‖v‖ₑ ^ p) :=
            mul_le_mul_of_nonneg_right hmax zero_le
  · simp

theorem guardedEnormRpow_add_le_of_le_one {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (u v : ℂ) :
    guardedEnormRpow p (u + v) ≤ guardedEnormRpow p u + guardedEnormRpow p v := by
  rw [guardedEnormRpow_of_pos hp, guardedEnormRpow_of_pos hp, guardedEnormRpow_of_pos hp]
  exact (ENNReal.rpow_le_rpow (eNorm_add_le u v) hp.le).trans
    (ENNReal.rpow_add_le_add_rpow ‖u‖ₑ ‖v‖ₑ hp.le hp1)

theorem guardedEnormRpow_add_le_of_one_le {p : ℝ} (hp1 : 1 ≤ p) (u v : ℂ) :
    guardedEnormRpow p (u + v) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (guardedEnormRpow p u + guardedEnormRpow p v) := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  rw [guardedEnormRpow_of_pos hp, guardedEnormRpow_of_pos hp, guardedEnormRpow_of_pos hp]
  have h1 : (‖u‖ₑ + ‖v‖ₑ) ^ p ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (‖u‖ₑ ^ p + ‖v‖ₑ ^ p) := by
    have h := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖u‖ₑ ‖v‖ₑ hp1
    rwa [← ENNReal.ofReal_ofNat (n := 2), ENNReal.ofReal_rpow_of_pos zero_lt_two] at h
  exact (ENNReal.rpow_le_rpow (eNorm_add_le u v) hp.le).trans h1


/-- Measurability of `z ↦ guardedEnormRpow p (f z)` for any measurable `f : α → ℂ`. -/
theorem measurable_guardedEnormRpow {α : Type*} [MeasurableSpace α] (p : ℝ) {f : α → ℂ}
    (hf : Measurable f) : Measurable (fun x ↦ guardedEnormRpow p (f x)) := by
  classical
  simp_rw [guardedEnormRpow_def]
  by_cases hp : 0 < p
  · simp_rw [ite_eq_left hp]
    exact hf.eNorm.pow_const p
  · simp_rw [ite_eq_right hp]
    exact measurable_const

end BergmanSpace

end Complex
