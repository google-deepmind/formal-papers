/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import PaperLib.Probability.Distributions.GammaConvolution
public import TauCeti.Probability.Distributions.Gamma.Cdf

import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Cdf

/-!
# Small-Argument Convolution Asymptotics Near the Origin

This module establishes small-argument (`z → 0⁺`) cumulative distribution asymptotics for
additive convolutions of nonnegative probability laws with power-law behavior at the origin,
together with iterated `MeasureTheory.seqConv`, finite `ProbabilityTheory.iIndepFun` sums,
and shape--scale Gamma convolutions `ProbabilityTheory.finiteGammaConv`.

## Main declarations

* `ProbabilityTheory.cdf_conv_isEquivalent_nhdsGT_zero`: if `μ, ν` are probability measures on
  `[0, ∞)` with `cdf μ ~ c₁ * x ^ α` and `cdf ν ~ c₂ * x ^ β` as `x → 0⁺` (`c₁, c₂, α, β > 0`),
  then `cdf (μ ∗ ν) ~ (c₁ * c₂ * Γ(α + 1) * Γ(β + 1) / Γ(α + β + 1)) * z ^ (α + β)` as `z → 0⁺`.
* `ProbabilityTheory.seqConv_cdf_isEquivalent_nhdsGT_zero`: iterated `N`-fold `seqConv` version
  for `1 ≤ N`.
* `ProbabilityTheory.iIndepFun.cdf_sum_isEquivalent_nhdsGT_zero`: finite independent sum version
  for `iIndepFun` random variables over any nonempty `s : Finset ι` on an arbitrary measurable
  space `Ω : Type*`.
* `ProbabilityTheory.cdf_gammaScaleMeasure_eq_regularizedGamma`,
  `ProbabilityTheory.cdf_gammaScaleMeasure_isEquivalent_nhdsGT_zero`: exact CDF and origin
  asymptotic for `gammaScaleMeasure b c`.
* `ProbabilityTheory.cdf_finiteGammaConv_isEquivalent_nhdsGT_zero`,
  `ProbabilityTheory.cdf_finiteGammaConv_isEquivalent_gammaScaleMeasure`: origin asymptotic
  matching between a finite independent Gamma convolution `finiteGammaConv N b c` and its
  asymptotically matched `gammaScaleMeasure B C` (`B = ∑ bᵢ`, `C^B = ∏ cᵢ^{bᵢ}`).

## References

* José David Vega-Sánchez, Arianna Estefanía López-Ramírez, Luis Urquiza-Aguiar, Diana Pamela
  Moya Osorio, *Novel Expressions for the Outage Probability and Diversity Gains in Fluid
  Antenna System*, arXiv:2309.08441 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology Interval ENNReal BigOperators Asymptotics

namespace ProbabilityTheory

/-! ### Private Tonelli, Beta-integral, and CDF-sandwich helpers -/

private lemma conv_Iio_zero_eq_zero_of_sfinite {μ ν : Measure ℝ} [SFinite ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) : (μ ∗ ν) (Iio 0) = 0 := by
  have haeμ : ∀ᵐ x ∂μ, 0 ≤ x :=
    ae_iff.mpr (measure_mono_null (fun x hx ↦ not_le.mp hx) hμ)
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iio,
    Measure.prod_apply (measurable_add measurableSet_Iio)]
  refine (lintegral_eq_zero_iff
    (measurable_measure_prodMk_left (measurable_add measurableSet_Iio))).mpr ?_
  filter_upwards [haeμ] with x hx
  exact measure_mono_null (fun y hy ↦ show y < 0 by change x + y < 0 at hy; linarith) hν

private lemma measure_Iic_zero_eq_zero_of_cdf_isEquivalent {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ0 : μ (Iio 0) = 0) {c α : ℝ} (hα : 0 < α)
    (hcdf : cdf μ ~[𝓝[>] 0] fun x : ℝ ↦ c * x ^ α) : μ (Iic 0) = 0 := by
  have hpow : Tendsto (fun x : ℝ ↦ c * x ^ α) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ α) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα.ne'] using
        (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).continuousWithinAt.tendsto
    simpa using tendsto_const_nhds.mul h0
  have hcdf_lim : Tendsto (cdf μ) (𝓝[>] 0) (𝓝 0) :=
    hcdf.symm.tendsto_nhds hpow
  have hle : ∀ x ∈ Ioi (0 : ℝ), μ.real {0} ≤ cdf μ x := fun x hx ↦ by
    rw [cdf_eq_real]
    exact measureReal_mono (singleton_subset_iff.mpr (le_of_lt hx))
  have hreal0 : μ.real {0} = 0 := by
    have hle0 : μ.real {0} ≤ 0 :=
      ge_of_tendsto hcdf_lim (eventually_mem_nhdsWithin.mono fun x hx ↦ hle x hx)
    exact le_antisymm hle0 measureReal_nonneg
  have hsing : μ {0} = 0 := (measureReal_eq_zero_iff (measure_ne_top μ {0})).mp hreal0
  have hsplit : (Iic (0 : ℝ)) = Iio 0 ∪ {0} := Iio_union_right.symm
  rw [hsplit, measure_union_null hμ0 hsing]

private lemma cdf_eq_zero_of_nonpos_of_measure_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iic 0) = 0) {x : ℝ} (hx : x ≤ 0) : cdf μ x = 0 := by
  rw [cdf_eq_real, measureReal_def, measure_mono_null (Iic_subset_Iic.mpr hx) hμ,
    ENNReal.toReal_zero]

private lemma cdf_conv_eq_setIntegral_Icc {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ (Iic 0) = 0) (hν : ν (Iic 0) = 0) {z : ℝ} :
    cdf (μ ∗ ν) z = ∫ y in Icc 0 z, cdf ν (z - y) ∂μ := by
  rw [Measure.cdf_conv μ ν z]
  have hae : (fun y ↦ cdf ν (z - y)) =ᵐ[μ] (Icc 0 z).indicator (fun y ↦ cdf ν (z - y)) := by
    have hnonneg : ∀ᵐ y ∂μ, 0 ≤ y :=
      ae_iff.mpr (measure_mono_null (fun y (hy : ¬ 0 ≤ y) ↦ le_of_lt (not_le.mp hy)) hμ)
    filter_upwards [hnonneg] with y hy
    by_cases hyz : y ≤ z
    · simp [indicator_of_mem (mem_Icc.mpr ⟨hy, hyz⟩)]
    · have hlt : z - y ≤ 0 := by linarith
      rw [indicator_of_notMem (by simp [hyz]), cdf_eq_zero_of_nonpos_of_measure_Iic hν hlt]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Icc]

private lemma setIntegral_rpow_sub_eq_intervalIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Iio 0) = 0) {β z : ℝ} (hβ : 0 < β) (hz : 0 < z) :
    ∫ y in Icc 0 z, (z - y) ^ β ∂μ =
      β * ∫ s in (0 : ℝ)..z, s ^ (β - 1) * cdf μ (z - s) := by
  have hmeas_y : Measurable fun y : ℝ ↦ (z - y) ^ β :=
    (measurable_const.sub measurable_id).pow_const β
  have hInt_y : IntegrableOn (fun y : ℝ ↦ (z - y) ^ β) (Icc 0 z) μ := by
    refine Integrable.of_bound hmeas_y.aestronglyMeasurable (z ^ β) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hy.2]) _)]
    exact Real.rpow_le_rpow (by linarith [hy.2]) (by linarith [hy.1]) hβ.le
  have hInt_s : IntegrableOn (fun s : ℝ ↦ β * s ^ (β - 1) * cdf μ (z - s)) (Ioc 0 z) := by
    have hpow : IntegrableOn (fun s : ℝ ↦ β * s ^ (β - 1)) (Ioc 0 z) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < β - 1)).const_mul β).1
    refine hpow.mono' ?_ ?_
    · exact ((measurable_const.mul (measurable_id.pow_const _)).mul
        ((monotone_cdf μ).measurable.comp
          (measurable_const.sub measurable_id))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 ≤ β * s ^ (β - 1) := mul_nonneg hβ.le (Real.rpow_nonneg hs.1.le _)
      rw [Real.norm_of_nonneg (mul_nonneg hs0 (cdf_nonneg _ _))]
      exact mul_le_of_le_one_right hs0 (cdf_le_one _ _)
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.2 ≤ z - p.1 then ENNReal.ofReal (β * p.2 ^ (β - 1)) else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
      ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_snd.pow_const (β - 1)))
  have hLHS : ENNReal.ofReal (∫ y in Icc 0 z, (z - y) ^ β ∂μ) =
      ∫⁻ y in Icc 0 z, (∫⁻ s in Ioc 0 z, F (y, s)) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt_y]
    · refine setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
      rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
      · simp only [sub_self, Real.zero_rpow hβ.ne', ENNReal.ofReal_zero]
        refine (setLIntegral_eq_zero measurableSet_Ioc fun s hs ↦ ?_).symm
        simp [F, not_le.mpr hs.1]
      · have hzy : 0 < z - y := sub_pos.mpr hy_lt
        have hint_zy : IntegrableOn (fun s : ℝ ↦ β * s ^ (β - 1)) (Ioc 0 (z - y)) :=
          ((intervalIntegral.intervalIntegrable_rpow'
            (by linarith : (-1 : ℝ) < β - 1)).const_mul β).1
        have heval : ∫ s in (0 : ℝ)..(z - y), β * s ^ (β - 1) = (z - y) ^ β := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith : (-1 : ℝ) < β - 1)), sub_add_cancel,
            Real.zero_rpow hβ.ne', sub_zero]
          field_simp [hβ.ne']
        rw [← heval, intervalIntegral.integral_of_le hzy.le,
          ofReal_integral_eq_lintegral_ofReal hint_zy]
        · have hsub : Ioc 0 (z - y) ⊆ Ioc 0 z := Ioc_subset_Ioc_right (by linarith [hy.1])
          rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_congr fun s ↦ ?_
          by_cases hs1 : s ∈ Ioc 0 z
          · by_cases hs2 : s ≤ z - y
            · simp [F, hs1, hs2, hs1.1]
            · simp [F, hs1, hs2]
          · have hs_not : s ∉ Ioc 0 (z - y) := fun h ↦ hs1 (hsub h)
            simp [hs1, hs_not]
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact mul_nonneg hβ.le (Real.rpow_nonneg hs.1.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact Real.rpow_nonneg (by linarith [hy.2]) _
  have hswap := lintegral_lintegral_swap (μ := μ.restrict (Icc 0 z))
    (ν := volume.restrict (Ioc 0 z)) (f := fun y s ↦ F (y, s)) hF_meas.aemeasurable
  have hRHS : (∫⁻ s in Ioc 0 z, (∫⁻ y in Icc 0 z, F (y, s) ∂μ)) =
      ENNReal.ofReal (β * ∫ s in (0 : ℝ)..z, s ^ (β - 1) * cdf μ (z - s)) := by
    have hinner : ∫⁻ s in Ioc 0 z, (∫⁻ y in Icc 0 z, F (y, s) ∂μ) =
        ∫⁻ s in Ioc 0 z, ENNReal.ofReal (β * s ^ (β - 1) * cdf μ (z - s)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hset : (Icc 0 z ∩ {y : ℝ | s ≤ z - y}) = Icc 0 (z - s) := by
        ext y
        simp only [mem_inter_iff, mem_Icc, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hy0, _⟩, hsy⟩; exact ⟨hy0, by linarith⟩
        · rintro ⟨hy0, hys⟩; exact ⟨⟨hy0, by linarith [hs.1]⟩, by linarith⟩
      have hconst : (fun y : ℝ ↦ F (y, s)) =
          ({y : ℝ | s ≤ z - y}).indicator (fun _ ↦ ENNReal.ofReal (β * s ^ (β - 1))) := by
        ext y
        simp [F, indicator_apply]
      have hm_set : MeasurableSet {y : ℝ | s ≤ z - y} :=
        measurableSet_le measurable_const (measurable_const.sub measurable_id)
      rw [hconst, lintegral_indicator hm_set, lintegral_const,
        Measure.restrict_apply_univ, Measure.restrict_apply hm_set,
        Set.inter_comm, hset]
      have hμ_eq : μ (Icc 0 (z - s)) = ENNReal.ofReal (cdf μ (z - s)) := by
        have hsub : Iic (z - s) = Iio 0 ∪ Icc 0 (z - s) := by
          ext y
          simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
          constructor
          · intro hy
            rcases lt_or_ge y 0 with h | h
            · exact Or.inl h
            · exact Or.inr ⟨h, hy⟩
          · rintro (hy | ⟨_, hy⟩)
            · exact le_trans hy.le (by linarith [hs.2])
            · exact hy
        have hdisj : Disjoint (Iio (0 : ℝ)) (Icc 0 (z - s)) := by
          rw [Set.disjoint_left]; intro y hy1 hy2; linarith [mem_Iio.mp hy1, (mem_Icc.mp hy2).1]
        have hmeas_eq : μ (Iic (z - s)) = μ (Icc 0 (z - s)) := by
          rw [hsub, measure_union hdisj measurableSet_Icc, hμ0, zero_add]
        rw [← hmeas_eq, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hμ_eq, ENNReal.ofReal_mul (mul_nonneg hβ.le (Real.rpow_nonneg hs.1.le _))]
    rw [hinner, ← ofReal_integral_eq_lintegral_ofReal hInt_s]
    · rw [← intervalIntegral.integral_of_le hz.le, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg hs.1.le _)) (cdf_nonneg _ _)
  have hfin : ENNReal.ofReal (∫ y in Icc 0 z, (z - y) ^ β ∂μ) =
      ENNReal.ofReal (β * ∫ s in (0 : ℝ)..z, s ^ (β - 1) * cdf μ (z - s)) :=
    hLHS.trans (hswap.trans hRHS)
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Icc fun y hy ↦ Real.rpow_nonneg (by linarith [hy.2]) _)
    (mul_nonneg hβ.le (intervalIntegral.integral_nonneg hz.le fun s hs ↦
      mul_nonneg (Real.rpow_nonneg hs.1 _) (cdf_nonneg _ _)))).mp hfin

private lemma intervalIntegral_rpow_mul_sub_rpow {α β z : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hz : 0 < z) :
    β * ∫ s in (0 : ℝ)..z, s ^ (β - 1) * (z - s) ^ α =
      (Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 1)) * z ^ (α + β) := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ s ^ (β - 1) * (z - s) ^ α) hz.ne' (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hcomp' : ∫ s in (0 : ℝ)..z, s ^ (β - 1) * (z - s) ^ α =
      z * ∫ t in (0 : ℝ)..1, (z * t) ^ (β - 1) * (z - z * t) ^ α := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]
  have hscaled : ∫ t in (0 : ℝ)..1, (z * t) ^ (β - 1) * (z - z * t) ^ α =
      z ^ (α + β - 1) * ∫ t in (0 : ℝ)..1, t ^ (β - 1) * (1 - t) ^ ((α + 1) - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [Real.mul_rpow hz.le ht0,
      show z - z * t = z * (1 - t) by ring, Real.mul_rpow hz.le h1t,
      show (α + 1) - 1 = α by ring]
    have hzpow : z ^ (β - 1) * z ^ α = z ^ (α + β - 1) := by
      rw [← Real.rpow_add hz]
      congr 1; ring
    calc (z ^ (β - 1) * t ^ (β - 1)) * (z ^ α * (1 - t) ^ α)
        = (z ^ (β - 1) * z ^ α) * (t ^ (β - 1) * (1 - t) ^ α) := by ring
      _ = z ^ (α + β - 1) * (t ^ (β - 1) * (1 - t) ^ α) := by rw [hzpow]
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow hβ (by positivity : 0 < α + 1)
  have hbeta_eq : beta β (α + 1) =
      Real.Gamma β * Real.Gamma (α + 1) / Real.Gamma (α + β + 1) := by
    rw [beta, show β + (α + 1) = α + β + 1 by ring]
  have hzpow2 : z * z ^ (α + β - 1) = z ^ (α + β) := by
    conv_lhs => lhs; rw [← Real.rpow_one z]
    rw [← Real.rpow_add hz]
    congr 1; ring
  have hGβ : β * Real.Gamma β = Real.Gamma (β + 1) := (Real.Gamma_add_one hβ.ne').symm
  calc β * ∫ s in (0 : ℝ)..z, s ^ (β - 1) * (z - s) ^ α
      = β * (z * ∫ t in (0 : ℝ)..1, (z * t) ^ (β - 1) * (z - z * t) ^ α) := by
        rw [hcomp']
    _ = β * (z * (z ^ (α + β - 1) * beta β (α + 1))) := by rw [hscaled, hbeta]
    _ = (β * Real.Gamma β * Real.Gamma (α + 1) / Real.Gamma (α + β + 1)) *
          (z * z ^ (α + β - 1)) := by rw [hbeta_eq]; ring
    _ = (Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 1)) * z ^ (α + β) := by
        rw [hGβ, hzpow2]; ring

/-! ### Pairwise, sequential, and finite independent sum origin asymptotics -/

/-- **Pairwise origin convolution asymptotic**: if `μ` and `ν` are probability measures supported
on `[0, ∞)` with `cdf μ ~ c₁ * x ^ α` and `cdf ν ~ c₂ * x ^ β` as `x → 0⁺` (`c₁, c₂, α, β > 0`),
then `cdf (μ ∗ ν) ~ (c₁ * c₂ * Γ(α + 1) * Γ(β + 1) / Γ(α + β + 1)) * z ^ (α + β)` as
`z → 0⁺`. -/
theorem cdf_conv_isEquivalent_nhdsGT_zero {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Iio 0) = 0) (hν0 : ν (Iio 0) = 0)
    {c₁ c₂ α β : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : 0 < α) (hβ : 0 < β)
    (hμ : cdf μ ~[𝓝[>] 0] fun x : ℝ ↦ c₁ * x ^ α)
    (hν : cdf ν ~[𝓝[>] 0] fun x : ℝ ↦ c₂ * x ^ β) :
    cdf (μ ∗ ν) ~[𝓝[>] 0] fun z : ℝ ↦
      (c₁ * c₂ * Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 1)) *
        z ^ (α + β) := by
  have hμ_iic := measure_Iic_zero_eq_zero_of_cdf_isEquivalent hμ0 hα hμ
  have hν_iic := measure_Iic_zero_eq_zero_of_cdf_isEquivalent hν0 hβ hν
  let K : ℝ := c₁ * c₂ * Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 1)
  have hK_pos : 0 < K := by
    dsimp only [K]
    exact div_pos (mul_pos (mul_pos (mul_pos hc₁ hc₂)
      (Real.Gamma_pos_of_pos (by positivity))) (Real.Gamma_pos_of_pos (by positivity)))
      (Real.Gamma_pos_of_pos (by positivity))
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let η : ℝ := min (1 / 2) (ε / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hμ_lim : Tendsto (fun x : ℝ ↦ cdf μ x / (c₁ * x ^ α)) (𝓝[>] 0) (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (eventually_mem_nhdsWithin.mono fun x hx ↦
      (mul_pos hc₁ (Real.rpow_pos_of_pos hx _)).ne')).mp hμ
  have hν_lim : Tendsto (fun x : ℝ ↦ cdf ν x / (c₂ * x ^ β)) (𝓝[>] 0) (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (eventually_mem_nhdsWithin.mono fun x hx ↦
      (mul_pos hc₂ (Real.rpow_pos_of_pos hx _)).ne')).mp hν
  obtain ⟨δ₁, hδ₁, hμ_bnd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hμ_lim η hη_pos
  obtain ⟨δ₂, hδ₂, hν_bnd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hν_lim η hη_pos
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz_mem hz_dist ↦ ?_⟩
  have hz : 0 < z := hz_mem
  have hz_lt₁ : z < δ₁ := by
    have := hz_dist
    rw [Real.dist_eq, sub_zero, abs_of_pos hz] at this
    exact this.trans_le (min_le_left _ _)
  have hz_lt₂ : z < δ₂ := by
    have := hz_dist
    rw [Real.dist_eq, sub_zero, abs_of_pos hz] at this
    exact this.trans_le (min_le_right _ _)
  have hμ_sand : ∀ x ∈ Icc 0 z,
      (1 - η) * (c₁ * x ^ α) ≤ cdf μ x ∧ cdf μ x ≤ (1 + η) * (c₁ * x ^ α) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx_pos
    · simp [cdf_eq_zero_of_nonpos_of_measure_Iic hμ_iic le_rfl, Real.zero_rpow hα.ne']
    · have hxd : dist x 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
        exact hx.2.trans_lt hz_lt₁
      have hdist := hμ_bnd hx_pos hxd
      rw [Real.dist_eq, abs_lt] at hdist
      have hden : 0 < c₁ * x ^ α := mul_pos hc₁ (Real.rpow_pos_of_pos hx_pos _)
      have h1 : 1 - η < cdf μ x / (c₁ * x ^ α) := by linarith [hdist.1]
      have h2 : cdf μ x / (c₁ * x ^ α) < 1 + η := by linarith [hdist.2]
      exact ⟨((lt_div_iff₀ hden).mp h1).le, ((div_lt_iff₀ hden).mp h2).le⟩
  have hν_sand : ∀ x ∈ Icc 0 z,
      (1 - η) * (c₂ * x ^ β) ≤ cdf ν x ∧ cdf ν x ≤ (1 + η) * (c₂ * x ^ β) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx_pos
    · simp [cdf_eq_zero_of_nonpos_of_measure_Iic hν_iic le_rfl, Real.zero_rpow hβ.ne']
    · have hxd : dist x 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
        exact hx.2.trans_lt hz_lt₂
      have hdist := hν_bnd hx_pos hxd
      rw [Real.dist_eq, abs_lt] at hdist
      have hden : 0 < c₂ * x ^ β := mul_pos hc₂ (Real.rpow_pos_of_pos hx_pos _)
      have h1 : 1 - η < cdf ν x / (c₂ * x ^ β) := by linarith [hdist.1]
      have h2 : cdf ν x / (c₂ * x ^ β) < 1 + η := by linarith [hdist.2]
      exact ⟨((lt_div_iff₀ hden).mp h1).le, ((div_lt_iff₀ hden).mp h2).le⟩
  have hInt_cdf : IntegrableOn (fun y : ℝ ↦ cdf ν (z - y)) (Icc 0 z) μ := by
    refine Integrable.of_bound
      ((monotone_cdf ν).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      1 (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  have hInt_pow : IntegrableOn (fun y : ℝ ↦ (z - y) ^ β) (Icc 0 z) μ := by
    refine Integrable.of_bound
      ((measurable_const.sub measurable_id).pow_const β).aestronglyMeasurable
      (z ^ β) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hy.2]) _)]
    exact Real.rpow_le_rpow (by linarith [hy.2]) (by linarith [hy.1]) hβ.le
  have hconv_low : (1 - η) * c₂ * ∫ y in Icc 0 z, (z - y) ^ β ∂μ ≤ cdf (μ ∗ ν) z := by
    rw [cdf_conv_eq_setIntegral_Icc hμ_iic hν_iic, ← integral_const_mul]
    refine setIntegral_mono_on (hInt_pow.const_mul _) hInt_cdf measurableSet_Icc fun y hy ↦ ?_
    have hzy : z - y ∈ Icc 0 z := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    calc (1 - η) * c₂ * (z - y) ^ β = (1 - η) * (c₂ * (z - y) ^ β) := by ring
      _ ≤ cdf ν (z - y) := (hν_sand (z - y) hzy).1
  have hconv_up : cdf (μ ∗ ν) z ≤ (1 + η) * c₂ * ∫ y in Icc 0 z, (z - y) ^ β ∂μ := by
    rw [cdf_conv_eq_setIntegral_Icc hμ_iic hν_iic, ← integral_const_mul]
    refine setIntegral_mono_on hInt_cdf (hInt_pow.const_mul _) measurableSet_Icc fun y hy ↦ ?_
    have hzy : z - y ∈ Icc 0 z := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    calc cdf ν (z - y) ≤ (1 + η) * (c₂ * (z - y) ^ β) := (hν_sand (z - y) hzy).2
      _ = (1 + η) * c₂ * (z - y) ^ β := by ring
  have hInt_s_cdf : IntervalIntegrable (fun s : ℝ ↦ s ^ (β - 1) * cdf μ (z - s)) volume 0 z := by
    have hpow := intervalIntegral.intervalIntegrable_rpow'
      (by linarith : (-1 : ℝ) < β - 1) (a := 0) (b := z)
    refine hpow.mono_fun ?_ ?_
    · exact ((measurable_id.pow_const _).mul
        ((monotone_cdf μ).measurable.comp
          (measurable_const.sub measurable_id))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [uIoc_of_le hz.le] at hs
      have hs0 : 0 ≤ s ^ (β - 1) := Real.rpow_nonneg hs.1.le _
      rw [Real.norm_of_nonneg (mul_nonneg hs0 (cdf_nonneg _ _)), Real.norm_of_nonneg hs0]
      exact mul_le_of_le_one_right hs0 (cdf_le_one _ _)
  have hInt_s_pow : IntervalIntegrable (fun s : ℝ ↦ s ^ (β - 1) * (z - s) ^ α) volume 0 z := by
    have hpow := intervalIntegral.intervalIntegrable_rpow'
      (by linarith : (-1 : ℝ) < β - 1) (a := 0) (b := z)
    refine hpow.mul_continuousOn ?_
    exact ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hα.le).continuousOn
  have hs_low : (1 - η) * c₁ * (β * ∫ s in (0 : ℝ)..z, s ^ (β - 1) * (z - s) ^ α) ≤
      ∫ y in Icc 0 z, (z - y) ^ β ∂μ := by
    rw [setIntegral_rpow_sub_eq_intervalIntegral hμ0 hβ hz,
      show (1 - η) * c₁ * (β * ∫ s in (0 : ℝ)..z, s ^ (β - 1) * (z - s) ^ α) =
        β * ∫ s in (0 : ℝ)..z, (1 - η) * c₁ * (s ^ (β - 1) * (z - s) ^ α) by
        rw [intervalIntegral.integral_const_mul]; ring]
    gcongr
    refine intervalIntegral.integral_mono_on hz.le (hInt_s_pow.const_mul _) hInt_s_cdf fun s hs ↦ ?_
    have hzs : z - s ∈ Icc 0 z := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hs0 : 0 ≤ s ^ (β - 1) := Real.rpow_nonneg hs.1 _
    calc (1 - η) * c₁ * (s ^ (β - 1) * (z - s) ^ α)
        = s ^ (β - 1) * ((1 - η) * (c₁ * (z - s) ^ α)) := by ring
      _ ≤ s ^ (β - 1) * cdf μ (z - s) := mul_le_mul_of_nonneg_left (hμ_sand (z - s) hzs).1 hs0
  have hs_up : ∫ y in Icc 0 z, (z - y) ^ β ∂μ ≤
      (1 + η) * c₁ * (β * ∫ s in (0 : ℝ)..z, s ^ (β - 1) * (z - s) ^ α) := by
    rw [setIntegral_rpow_sub_eq_intervalIntegral hμ0 hβ hz,
      show (1 + η) * c₁ * (β * ∫ s in (0 : ℝ)..z, s ^ (β - 1) * (z - s) ^ α) =
        β * ∫ s in (0 : ℝ)..z, (1 + η) * c₁ * (s ^ (β - 1) * (z - s) ^ α) by
        rw [intervalIntegral.integral_const_mul]; ring]
    gcongr
    refine intervalIntegral.integral_mono_on hz.le hInt_s_cdf (hInt_s_pow.const_mul _) fun s hs ↦ ?_
    have hzs : z - s ∈ Icc 0 z := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hs0 : 0 ≤ s ^ (β - 1) := Real.rpow_nonneg hs.1 _
    calc s ^ (β - 1) * cdf μ (z - s)
        ≤ s ^ (β - 1) * ((1 + η) * (c₁ * (z - s) ^ α)) :=
          mul_le_mul_of_nonneg_left (hμ_sand (z - s) hzs).2 hs0
      _ = (1 + η) * c₁ * (s ^ (β - 1) * (z - s) ^ α) := by ring
  have heval := intervalIntegral_rpow_mul_sub_rpow hα hβ hz
  have hden_pos : 0 < K * z ^ (α + β) := mul_pos hK_pos (Real.rpow_pos_of_pos hz _)
  have hlow_full : (1 - η) ^ 2 * (K * z ^ (α + β)) ≤ cdf (μ ∗ ν) z := by
    have h1 : (1 - η) * c₂ * ((1 - η) * c₁ *
        (β * ∫ s in (0 : ℝ)..z, s ^ (β - 1) * (z - s) ^ α)) ≤ cdf (μ ∗ ν) z := by
      have hη_le : 0 ≤ 1 - η := by linarith [min_le_left (1 / 2) (ε / 4)]
      calc (1 - η) * c₂ * ((1 - η) * c₁ *
            (β * ∫ s in (0 : ℝ)..z, s ^ (β - 1) * (z - s) ^ α))
          ≤ (1 - η) * c₂ * ∫ y in Icc 0 z, (z - y) ^ β ∂μ :=
            mul_le_mul_of_nonneg_left hs_low (mul_nonneg hη_le hc₂.le)
        _ ≤ cdf (μ ∗ ν) z := hconv_low
    rw [heval] at h1
    calc (1 - η) ^ 2 * (K * z ^ (α + β))
        = (1 - η) * c₂ * ((1 - η) * c₁ *
            ((Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 1)) *
              z ^ (α + β))) := by
          dsimp only [K]; ring
      _ ≤ cdf (μ ∗ ν) z := h1
  have hup_full : cdf (μ ∗ ν) z ≤ (1 + η) ^ 2 * (K * z ^ (α + β)) := by
    have h2 : cdf (μ ∗ ν) z ≤ (1 + η) * c₂ * ((1 + η) * c₁ *
        (β * ∫ s in (0 : ℝ)..z, s ^ (β - 1) * (z - s) ^ α)) := by
      calc cdf (μ ∗ ν) z ≤ (1 + η) * c₂ * ∫ y in Icc 0 z, (z - y) ^ β ∂μ := hconv_up
        _ ≤ (1 + η) * c₂ * ((1 + η) * c₁ *
            (β * ∫ s in (0 : ℝ)..z, s ^ (β - 1) * (z - s) ^ α)) :=
            mul_le_mul_of_nonneg_left hs_up (mul_nonneg (by linarith) hc₂.le)
    rw [heval] at h2
    calc cdf (μ ∗ ν) z
        ≤ (1 + η) * c₂ * ((1 + η) * c₁ *
            ((Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 1)) *
              z ^ (α + β))) := h2
      _ = (1 + η) ^ 2 * (K * z ^ (α + β)) := by dsimp only [K]; ring
  have hq_low : (1 - η) ^ 2 ≤ cdf (μ ∗ ν) z / (K * z ^ (α + β)) :=
    (le_div_iff₀ hden_pos).mpr hlow_full
  have hq_up : cdf (μ ∗ ν) z / (K * z ^ (α + β)) ≤ (1 + η) ^ 2 :=
    (div_le_iff₀ hden_pos).mpr hup_full
  have h1_sub : 1 - ε < (1 - η) ^ 2 := by
    have hη_sq : 0 ≤ η ^ 2 := sq_nonneg η
    have hη_eps : 2 * η ≤ ε / 2 := by linarith [min_le_right (1 / 2) (ε / 4)]
    nlinarith
  have h1_add : (1 + η) ^ 2 < 1 + ε := by
    have hη_le : η ≤ 1 / 2 := min_le_left _ _
    have hη_sq : η ^ 2 ≤ η / 2 := by nlinarith
    have hη_eps : η ≤ ε / 4 := min_le_right _ _
    nlinarith
  change |cdf (μ ∗ ν) z / (K * z ^ (α + β)) - 1| < ε
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Sequential convolution origin asymptotic**: for `1 ≤ N` and probability measures `μ k`
supported on `[0, ∞)` with `cdf (μ k) ~ c k * x ^ (α k)` as `x → 0⁺` (`c k, α k > 0`),
the `N`-fold sequential convolution `seqConv μ N` satisfies
`cdf (seqConv μ N) ~ ((∏ k < N, c k * Γ(α k + 1)) / Γ((∑ k < N, α k) + 1)) * z ^ (∑ k < N, α k)`. -/
theorem seqConv_cdf_isEquivalent_nhdsGT_zero {N : ℕ} (hN : 1 ≤ N) (μ : ℕ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] (hμ0 : ∀ k < N, μ k (Iio 0) = 0)
    {c α : ℕ → ℝ} (hc : ∀ k < N, 0 < c k) (hα : ∀ k < N, 0 < α k)
    (hcdf : ∀ k < N, cdf (μ k) ~[𝓝[>] 0] fun x : ℝ ↦ c k * x ^ (α k)) :
    cdf (seqConv μ N) ~[𝓝[>] 0] fun z : ℝ ↦
      ((∏ k ∈ Finset.range N, c k * Real.Gamma (α k + 1)) /
        Real.Gamma ((∑ k ∈ Finset.range N, α k) + 1)) *
        z ^ (∑ k ∈ Finset.range N, α k) := by
  have hIio : ∀ m ≤ N, seqConv μ m (Iio 0) = 0 := by
    intro m hm
    induction m with
    | zero => simp [seqConv_zero]
    | succ k ih =>
      rw [seqConv_succ]
      exact conv_Iio_zero_eq_zero_of_sfinite (ih (by omega)) (hμ0 k (by omega))
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.zero_add, seqConv_one, Finset.range_one, Finset.prod_singleton,
        Finset.sum_singleton]
      have hG : Real.Gamma (α 0 + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [hα 0 (by omega)])).ne'
      refine (hcdf 0 (by omega)).congr_right (Eventually.of_forall fun z ↦ ?_)
      rw [mul_div_cancel_right₀ _ hG]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have ih_n := ih hn1 (fun k hk ↦ hμ0 k (by omega)) (fun k hk ↦ hc k (by omega))
        (fun k hk ↦ hα k (by omega)) (fun k hk ↦ hcdf k (by omega))
        (fun m hm ↦ hIio m (by omega))
      have : IsProbabilityMeasure (seqConv μ n) :=
        MeasureTheory.isProbabilityMeasure_seqConv inferInstance n
      have hseq0 : seqConv μ n (Iio 0) = 0 := hIio n (by omega)
      let S : ℝ := ∑ k ∈ Finset.range n, α k
      have hS : 0 < S := Finset.sum_pos
        (fun k hk ↦ hα k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
        ⟨0, Finset.mem_range.mpr hn1⟩
      let C : ℝ := (∏ k ∈ Finset.range n, c k * Real.Gamma (α k + 1)) / Real.Gamma (S + 1)
      have hC : 0 < C := by
        refine div_pos (Finset.prod_pos fun k hk ↦ ?_) (Real.Gamma_pos_of_pos (by positivity))
        have hkn : k < n + 1 := Nat.lt_succ_of_lt (Finset.mem_range.mp hk)
        exact mul_pos (hc k hkn) (Real.Gamma_pos_of_pos (by linarith [hα k hkn]))
      rw [seqConv_succ]
      have hconv := cdf_conv_isEquivalent_nhdsGT_zero hseq0 (hμ0 n (by omega))
        hC (hc n (by omega)) hS (hα n (by omega)) ih_n (hcdf n (by omega))
      refine hconv.congr_right (Eventually.of_forall fun z ↦ ?_)
      have hGS : Real.Gamma (S + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      dsimp only
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      congr 1
      dsimp only [C, S]
      rw [show (∏ k ∈ Finset.range n, c k * Real.Gamma (α k + 1)) /
          Real.Gamma ((∑ k ∈ Finset.range n, α k) + 1) * c n *
          Real.Gamma ((∑ k ∈ Finset.range n, α k) + 1) * Real.Gamma (α n + 1) =
          ((∏ k ∈ Finset.range n, c k * Real.Gamma (α k + 1)) /
            Real.Gamma ((∑ k ∈ Finset.range n, α k) + 1) *
            Real.Gamma ((∑ k ∈ Finset.range n, α k) + 1)) * c n * Real.Gamma (α n + 1) by ring,
        div_mul_cancel₀ _ hGS]
      ring

/-- **Finite independent sum origin asymptotic**: for any nonempty `s : Finset ι` and mutually
independent nonnegative `AEMeasurable` random variables `X : ι → Ω → ℝ` on a probability space
`Ω : Type*` satisfying `cdf (P.map (X i)) ~ c i * x ^ (α i)` as `x → 0⁺` (`c i, α i > 0`),
`cdf (P.map (fun ω ↦ ∑ i ∈ s, X i ω)) ~
((∏ i ∈ s, c i * Γ(α i + 1)) / Γ((∑ i ∈ s, α i) + 1)) * z ^ (∑ i ∈ s, α i)`
as `z → 0⁺`. -/
theorem iIndepFun.cdf_sum_isEquivalent_nhdsGT_zero {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (hnonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω)
    {s : Finset ι} (hs : s.Nonempty)
    {c α : ι → ℝ} (hc : ∀ i ∈ s, 0 < c i) (hα : ∀ i ∈ s, 0 < α i)
    (hcdf : ∀ i ∈ s, cdf (P.map (X i)) ~[𝓝[>] 0] fun x : ℝ ↦ c i * x ^ (α i)) :
    cdf (P.map fun ω ↦ ∑ i ∈ s, X i ω) ~[𝓝[>] 0] fun z : ℝ ↦
      ((∏ i ∈ s, c i * Real.Gamma (α i + 1)) /
        Real.Gamma ((∑ i ∈ s, α i) + 1)) *
        z ^ (∑ i ∈ s, α i) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd rfl hs.ne_empty
  | @insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · have ha_mem : a ∈ (insert a ∅ : Finset ι) := Finset.mem_insert_self a ∅
      have hG : Real.Gamma (α a + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [hα a ha_mem])).ne'
      have hfun : (fun ω ↦ ∑ i ∈ (insert a ∅ : Finset ι), X i ω) = X a :=
        funext fun ω ↦ by simp
      rw [hfun]
      refine (hcdf a ha_mem).congr_right (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      simp [mul_div_cancel_right₀ _ hG]
    · have ih_t := ih ht (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hα i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hcdf i (Finset.mem_insert_of_mem hi))
      have ha_mem : a ∈ insert a t := Finset.mem_insert_self a t
      have ha_meas : AEMeasurable (X a) P := hX a
      have ht_meas : AEMeasurable (fun ω ↦ ∑ i ∈ t, X i ω) P :=
        Finset.aemeasurable_fun_sum t fun i _ ↦ hX i
      have hind_pair : IndepFun (X a) (fun ω ↦ ∑ i ∈ t, X i ω) P :=
        (PaperLib.ProbabilityTheory.indepFun_finset_sum_of_notMem hind hX hat).symm
      have hmap : (P.map fun ω ↦ ∑ i ∈ insert a t, X i ω) =
          (P.map (X a)) ∗ (P.map fun ω ↦ ∑ i ∈ t, X i ω) := by
        rw [← hind_pair.map_add_eq_map_conv_map₀ ha_meas ht_meas]
        congr 1 with ω
        simpa [Pi.add_apply] using Finset.sum_insert hat
      have : IsProbabilityMeasure (P.map (X a)) :=
        (Measure.isProbabilityMeasure_map_iff ha_meas).mpr inferInstance
      have : IsProbabilityMeasure (P.map fun ω ↦ ∑ i ∈ t, X i ω) :=
        (Measure.isProbabilityMeasure_map_iff ht_meas).mpr inferInstance
      have ha0 : (P.map (X a)) (Iio 0) = 0 := by
        rw [Measure.map_apply_of_aemeasurable ha_meas measurableSet_Iio]
        exact measure_mono_null (fun ω hω ↦ not_le.mpr hω) (ae_iff.mp (hnonneg a))
      have ht0 : (P.map fun ω ↦ ∑ i ∈ t, X i ω) (Iio 0) = 0 := by
        rw [Measure.map_apply_of_aemeasurable ht_meas measurableSet_Iio]
        have hae_sum : ∀ᵐ ω ∂P, 0 ≤ ∑ i ∈ t, X i ω := by
          have hae_sub : ∀ᵐ ω ∂P, ∀ i : t, 0 ≤ X i.val ω :=
            ae_all_iff.mpr fun i : t ↦ hnonneg i.val
          filter_upwards [hae_sub] with ω hω
          exact Finset.sum_nonneg fun i hi ↦ hω ⟨i, hi⟩
        exact measure_mono_null (fun ω hω ↦ not_le.mpr hω) (ae_iff.mp hae_sum)
      let S : ℝ := ∑ i ∈ t, α i
      have hS : 0 < S := Finset.sum_pos (fun i hi ↦ hα i (Finset.mem_insert_of_mem hi)) ht
      let Ct : ℝ := (∏ i ∈ t, c i * Real.Gamma (α i + 1)) / Real.Gamma (S + 1)
      have hCt : 0 < Ct := by
        refine div_pos (Finset.prod_pos fun i hi ↦
          mul_pos (hc i (Finset.mem_insert_of_mem hi))
            (Real.Gamma_pos_of_pos (by linarith [hα i (Finset.mem_insert_of_mem hi)])))
          (Real.Gamma_pos_of_pos (by positivity))
      rw [hmap]
      have hconv := cdf_conv_isEquivalent_nhdsGT_zero ha0 ht0 (hc a ha_mem) hCt
        (hα a ha_mem) hS (hcdf a ha_mem) ih_t
      refine hconv.congr_right (Eventually.of_forall fun z ↦ ?_)
      have hGS : Real.Gamma (S + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      dsimp only
      rw [Finset.prod_insert hat, Finset.sum_insert hat]
      congr 1
      dsimp only [Ct, S]
      rw [show c a * ((∏ i ∈ t, c i * Real.Gamma (α i + 1)) /
            Real.Gamma ((∑ i ∈ t, α i) + 1)) *
          Real.Gamma (α a + 1) * Real.Gamma ((∑ i ∈ t, α i) + 1) =
          (((∏ i ∈ t, c i * Real.Gamma (α i + 1)) / Real.Gamma ((∑ i ∈ t, α i) + 1)) *
            Real.Gamma ((∑ i ∈ t, α i) + 1)) * (c a * Real.Gamma (α a + 1)) by ring,
        div_mul_cancel₀ _ hGS]
      ring

/-! ### Shape--scale Gamma and finite Gamma convolution asymptotics -/

private lemma lowerIncompleteGamma_isEquivalent_nhdsGT_zero {s : ℝ} (hs : 0 < s) :
    (fun x : ℝ ↦ TauCeti.lowerIncompleteGamma s x) ~[𝓝[>] 0] (fun x : ℝ ↦ x ^ s / s) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  change Tendsto (fun x : ℝ ↦ TauCeti.lowerIncompleteGamma s x / (x ^ s / s)) (𝓝[>] 0) (𝓝 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun x : ℝ ↦ Real.exp (-x))
    (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have hc : ContinuousAt (fun x : ℝ ↦ Real.exp (-x)) 0 :=
      (Real.continuous_exp.comp continuous_neg).continuousAt
    simpa using hc.continuousWithinAt.tendsto
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_pos : 0 < x := hx
    have hden_pos : 0 < x ^ s / s := div_pos (Real.rpow_pos_of_pos hx_pos s) hs
    rw [le_div_iff₀ hden_pos, TauCeti.lowerIncompleteGamma_eq_integral hx_pos.le]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-x) * t ^ (s - 1)) volume 0 x :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < s - 1)).const_mul _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) volume 0 x :=
      TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x
    have hmono := intervalIntegral.integral_mono_on hx_pos.le hint1 hint2 fun t ht ↦ by
      rw [mul_comm (Real.exp (-x))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ht.2))
        (Real.rpow_nonneg ht.1 _)
    have heval : ∫ t in (0 : ℝ)..x, Real.exp (-x) * t ^ (s - 1) =
        Real.exp (-x) * (x ^ s / s) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 1)),
        sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]
    linarith
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_pos : 0 < x := hx
    have hden_pos : 0 < x ^ s / s := div_pos (Real.rpow_pos_of_pos hx_pos s) hs
    rw [div_le_one hden_pos, TauCeti.lowerIncompleteGamma_eq_integral hx_pos.le]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) volume 0 x :=
      TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1)) volume 0 x :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < s - 1)
    have hmono := intervalIntegral.integral_mono_on hx_pos.le hint1 hint2 fun t ht ↦
      mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
    have heval : ∫ t in (0 : ℝ)..x, t ^ (s - 1) = x ^ s / s := by
      rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 1)),
        sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]
    linarith

/-- The CDF of `gammaScaleMeasure b c` (`0 < b`, `0 < c`) equals
`TauCeti.regularizedGamma b (x / c)`. -/
theorem cdf_gammaScaleMeasure_eq_regularizedGamma {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (x : ℝ) :
    cdf (gammaScaleMeasure b c) x = TauCeti.regularizedGamma b (x / c) := by
  rw [gammaScaleMeasure_def, TauCeti.Probability.cdf_gammaMeasure_eq hb (inv_pos.mpr hc),
    inv_mul_eq_div]

/-- Small-argument asymptotic equivalence for the CDF of `gammaScaleMeasure b c` (`0 < b`,
`0 < c`): `cdf (gammaScaleMeasure b c) ~ x ^ b / (Γ(b + 1) * c ^ b)` as `x → 0⁺`. -/
theorem cdf_gammaScaleMeasure_isEquivalent_nhdsGT_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    cdf (gammaScaleMeasure b c) ~[𝓝[>] 0] fun x : ℝ ↦ x ^ b / (Real.Gamma (b + 1) * c ^ b) := by
  have hcomp_tend : Tendsto (fun x : ℝ ↦ x / c) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun x hx ↦ div_pos hx hc⟩
    have hc_at : ContinuousAt (fun x : ℝ ↦ x / c) 0 := continuousAt_id.div_const c
    simpa using hc_at.continuousWithinAt.tendsto
  have hreg : (fun x : ℝ ↦ TauCeti.regularizedGamma b (x / c)) ~[𝓝[>] 0]
      (fun x : ℝ ↦ (x / c) ^ b / (b * Real.Gamma b)) := by
    have hlow := (lowerIncompleteGamma_isEquivalent_nhdsGT_zero hb).comp_tendsto hcomp_tend
    have hdiv := hlow.div (Asymptotics.IsEquivalent.refl (u := fun _ : ℝ ↦ Real.Gamma b)
      (l := 𝓝[>] 0))
    refine (hdiv.congr_left (Eventually.of_forall fun x ↦ ?_)).congr_right
      (Eventually.of_forall fun x ↦ ?_)
    · exact (TauCeti.regularizedGamma_eq_div b (x / c)).symm
    · simp [Function.comp_apply, div_div]
  refine (hreg.congr_left (Eventually.of_forall fun x ↦
      (cdf_gammaScaleMeasure_eq_regularizedGamma hb hc x).symm)).congr_right
    (eventually_mem_nhdsWithin.mono fun x hx ↦ ?_)
  have hx_pos : 0 < x := hx
  dsimp only
  rw [Real.div_rpow hx_pos.le hc.le, Real.Gamma_add_one hb.ne']
  ring

/-- **Finite Gamma convolution origin asymptotic**: for `1 ≤ N` and positive shape/scale
sequences `b, c : ℕ → ℝ`, `cdf (finiteGammaConv N b c) ~ x ^ B / (Γ(B + 1) * ∏ cᵢ^{bᵢ})` as
`x → 0⁺`, where `B = ∑ k < N, b k`. -/
theorem cdf_finiteGammaConv_isEquivalent_nhdsGT_zero {N : ℕ} (hN : 1 ≤ N) {b c : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) :
    cdf (finiteGammaConv N b c) ~[𝓝[>] 0] fun z : ℝ ↦
      z ^ (∑ k ∈ Finset.range N, b k) /
        (Real.Gamma ((∑ k ∈ Finset.range N, b k) + 1) *
          ∏ k ∈ Finset.range N, c k ^ b k) := by
  rw [finiteGammaConv_def]
  have : ∀ k, IsProbabilityMeasure (gammaScaleMeasure (b k) (c k)) := fun k ↦
    isProbabilityMeasure_gammaScaleMeasure (hb k) (hc k)
  have hIio : ∀ k < N, gammaScaleMeasure (b k) (c k) (Iio 0) = 0 := fun k _ ↦
    measure_mono_null Iio_subset_Iic_self (gammaScaleMeasure_Iic_zero (b k) (c k))
  let coeff : ℕ → ℝ := fun k ↦ (Real.Gamma (b k + 1) * c k ^ b k)⁻¹
  have hcoeff : ∀ k < N, 0 < coeff k := fun k _ ↦
    inv_pos.mpr (mul_pos (Real.Gamma_pos_of_pos (by linarith [hb k]))
      (Real.rpow_pos_of_pos (hc k) _))
  have hcdf : ∀ k < N, cdf (gammaScaleMeasure (b k) (c k)) ~[𝓝[>] 0]
      fun x : ℝ ↦ coeff k * x ^ b k := fun k _ ↦ by
    refine (cdf_gammaScaleMeasure_isEquivalent_nhdsGT_zero (hb k) (hc k)).congr_right
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [coeff]
    ring
  have hseq := seqConv_cdf_isEquivalent_nhdsGT_zero hN (fun k ↦ gammaScaleMeasure (b k) (c k))
    hIio hcoeff (fun k _ ↦ hb k) hcdf
  refine hseq.congr_right (Eventually.of_forall fun z ↦ ?_)
  have hprod : ∏ k ∈ Finset.range N, coeff k * Real.Gamma (b k + 1) =
      (∏ k ∈ Finset.range N, c k ^ b k)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hGk : Real.Gamma (b k + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hb k])).ne'
    dsimp only [coeff]
    field_simp [hGk]
  rw [hprod]
  ring

/-- **Two-stage asymptotic Gamma matching**: for `1 ≤ N` and positive shape/scale sequences
`b, c : ℕ → ℝ`, setting `B = ∑ k < N, b k` and `C = (∏ k < N, c k ^ b k) ^ (1 / B)`, the
finite Gamma convolution `finiteGammaConv N b c` and the single Gamma law
`gammaScaleMeasure B C` are asymptotically equivalent at `0⁺`. -/
theorem cdf_finiteGammaConv_isEquivalent_gammaScaleMeasure {N : ℕ} (hN : 1 ≤ N) {b c : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) :
    let B : ℝ := ∑ k ∈ Finset.range N, b k
    let C : ℝ := (∏ k ∈ Finset.range N, c k ^ b k) ^ (1 / B)
    cdf (finiteGammaConv N b c) ~[𝓝[>] 0] cdf (gammaScaleMeasure B C) := by
  intro B C
  have hB : 0 < B := Finset.sum_pos (fun k _ ↦ hb k) ⟨0, Finset.mem_range.mpr hN⟩
  have hprod : 0 < ∏ k ∈ Finset.range N, c k ^ b k :=
    Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hc k) _
  have hC : 0 < C := Real.rpow_pos_of_pos hprod _
  have hCB : C ^ B = ∏ k ∈ Finset.range N, c k ^ b k := by
    dsimp only [C]
    rw [← Real.rpow_mul hprod.le, one_div_mul_cancel hB.ne', Real.rpow_one]
  have h1 := cdf_finiteGammaConv_isEquivalent_nhdsGT_zero hN hb hc
  have h2 := (cdf_gammaScaleMeasure_isEquivalent_nhdsGT_zero hB hC).congr_right
    (Eventually.of_forall fun z ↦ by rw [hCB])
  exact h1.trans h2.symm

end ProbabilityTheory

end
