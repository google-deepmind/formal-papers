/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticGeometry.RandomConnectionModel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Radial Distance-Density Integration for Spatial Random Connection Models

Radial distance-density integration formulas for expectations under `(ν.prod ν).map dist`:

1. **Radial distance-density reduction**: `ProbabilityTheory.integral_comp_dist_eq_intervalIntegral`
   reduces `∫ p : X × X, h (Dist.dist p.1 p.2) ∂(ν.prod ν)` to the interval integral
   `∫ r in 0..D, f r * h r` whenever `(ν.prod ν).map dist` has Lebesgue density `f` supported
   on `[0, D]`, and `ProbabilityTheory.rcmAvgEdgeProb_eq_integral_density` expresses the expected
   edge probability `rcmAvgEdgeProb ν g` as `∫ r in 0..D, f r * (g r : ℝ)`.
2. **Continuous benchmark witness**: `ProbabilityTheory.rcmLaw_finTwo_unif_half_adj` computes the
   exact marginal edge probability `3 / 4` for `V = Fin 2` with `ν = volume.restrict (Set.Icc 0 1)`
   and threshold connection function `g r = 1_{r ≤ 1/2}` via the triangular pair-distance density
   `2 * (1 - r)` on `[0, 1]`.

## Main declarations

- `ProbabilityTheory.integral_comp_dist_eq_intervalIntegral`,
  `ProbabilityTheory.rcmAvgEdgeProb_eq_integral_density`,
  `ProbabilityTheory.map_dist_volume_restrict_Icc_zero_one`,
  `ProbabilityTheory.rcmLaw_finTwo_unif_half_adj`.

## References

* O. K. Kazemi, S. M. Taheri, *Entropy of spatial network with applications to non-extensive
  statistical mechanics*, arXiv:2502.13225 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory SimpleGraph
open scoped ENNReal unitInterval

section RadialDensity

private lemma integral_withDensity_indicator_nonneg {f u : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hf_meas : Measurable f) (hf_nonneg : ∀ r ∈ Set.Icc 0 D, 0 ≤ f r)
    (hu_meas : Measurable u) (hu_nonneg : ∀ r : ℝ, 0 ≤ u r) :
    ∫ r, u r ∂(volume.withDensity (fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 D) f r))) =
      ∫ r in (0 : ℝ)..D, f r * u r := by
  let w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 D) f r)
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp (hf_meas.indicator measurableSet_Icc)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu_nonneg) hu_meas.aestronglyMeasurable]
  have hlin : ∫⁻ r, ENNReal.ofReal (u r) ∂(volume.withDensity w) =
      ∫⁻ r, w r * ENNReal.ofReal (u r) ∂volume := by
    simpa [Pi.mul_apply] using
      lintegral_withDensity_eq_lintegral_mul volume hw_meas
        (ENNReal.measurable_ofReal.comp hu_meas)
  have hprod : (fun r ↦ w r * ENNReal.ofReal (u r)) =
      fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 D) (fun r ↦ f r * u r) r) := by
    ext r
    by_cases hr : r ∈ Set.Icc 0 D
    · simp only [w, Set.indicator_of_mem hr]
      exact (ENNReal.ofReal_mul (hf_nonneg r hr)).symm
    · simp [w, hr]
  have hind_nonneg : ∀ r : ℝ, 0 ≤ Set.indicator (Set.Icc 0 D) (fun r ↦ f r * u r) r :=
    Set.indicator_nonneg fun r hr ↦ mul_nonneg (hf_nonneg r hr) (hu_nonneg r)
  have hind_meas : Measurable (Set.indicator (Set.Icc 0 D) (fun r ↦ f r * u r)) :=
    (hf_meas.mul hu_meas).indicator measurableSet_Icc
  rw [hlin, hprod, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hind_nonneg)
    hind_meas.aestronglyMeasurable, integral_indicator measurableSet_Icc,
    intervalIntegral.integral_of_le hD, ← integral_Icc_eq_integral_Ioc]

/-- Radial integration identity: when the pairwise distance distribution `(ν.prod ν).map dist`
has Lebesgue density `f` supported on `Set.Icc 0 D`, expectations of measurable radial functions
`h (Dist.dist p.1 p.2)` reduce to `∫ r in (0 : ℝ)..D, f r * h r`. -/
theorem integral_comp_dist_eq_intervalIntegral {{X : Type*}} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {ν : Measure X} {f : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hf_meas : Measurable f)
    (hf_nonneg : ∀ r ∈ Set.Icc 0 D, 0 ≤ f r)
    (hmap : (ν.prod ν).map (fun p : X × X ↦ Dist.dist p.1 p.2) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 D) f r)))
    {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ p : X × X, h (Dist.dist p.1 p.2) ∂(ν.prod ν) = ∫ r in (0 : ℝ)..D, f r * h r := by
  have himg : ∫ p : X × X, h (Dist.dist p.1 p.2) ∂(ν.prod ν) =
      ∫ r, h r ∂((ν.prod ν).map (fun p : X × X ↦ Dist.dist p.1 p.2)) :=
    (integral_map (f := h) measurable_dist.aemeasurable
      (hmap ▸ hh.aestronglyMeasurable)).symm
  rw [himg, hmap]
  set w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 D) f r)
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp (hf_meas.indicator measurableSet_Icc)
  have hint_iff : ∀ u : ℝ → ℝ, Measurable u →
      (Integrable u (volume.withDensity w) ↔
        IntegrableOn (fun r ↦ f r * u r) (Set.Icc 0 D) volume) := by
    intro u hu
    have hfm : AEStronglyMeasurable (fun r ↦ f r * u r) (volume.restrict (Set.Icc 0 D)) :=
      (hf_meas.mul hu).aestronglyMeasurable.restrict
    simp only [IntegrableOn, Integrable, hu.aestronglyMeasurable, hfm, true_and, HasFiniteIntegral]
    have hlin : ∫⁻ r, ‖u r‖ₑ ∂(volume.withDensity w) = ∫⁻ r, w r * ‖u r‖ₑ ∂volume := by
      simpa [Pi.mul_apply] using
        lintegral_withDensity_eq_lintegral_mul volume hw_meas hu.eNorm
    rw [hlin, ← lintegral_indicator measurableSet_Icc]
    have heq : (fun r ↦ w r * ‖u r‖ₑ) =
        Set.indicator (Set.Icc 0 D) (fun r ↦ ‖f r * u r‖ₑ) := by
      ext r
      by_cases hr : r ∈ Set.Icc 0 D
      · simp only [w, Set.indicator_of_mem hr, ← ofReal_norm, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg (hf_nonneg r hr)]
        exact (ENNReal.ofReal_mul (hf_nonneg r hr)).symm
      · simp [w, hr]
    rw [heq]
  by_cases hint : Integrable h (volume.withDensity w)
  · let hPos : ℝ → ℝ := fun r ↦ (Real.toNNReal (h r) : ℝ)
    let hNeg : ℝ → ℝ := fun r ↦ (Real.toNNReal (-h r) : ℝ)
    have hhPos_meas : Measurable hPos := NNReal.continuous_coe.measurable.comp
      (continuous_real_toNNReal.measurable.comp hh)
    have hhNeg_meas : Measurable hNeg := NNReal.continuous_coe.measurable.comp
      (continuous_real_toNNReal.measurable.comp hh.neg)
    have hintPos : Integrable hPos (volume.withDensity w) := hint.real_toNNReal
    have hintNeg : Integrable hNeg (volume.withDensity w) := hint.neg.real_toNNReal
    have h_eq : h = hPos - hNeg := by
      ext r
      rcases le_total 0 (h r) with hr0 | hr0 <;> simp [hPos, hNeg, hr0]
    have hfh_eq : (fun r ↦ f r * h r) = (fun r ↦ f r * hPos r) - (fun r ↦ f r * hNeg r) := by
      ext r
      simp only [Pi.sub_apply, ← mul_sub]
      rw [← Pi.sub_apply, ← h_eq]
    have hint_on_pos : IntegrableOn (fun r ↦ f r * hPos r) (Set.Icc 0 D) volume :=
      (hint_iff hPos hhPos_meas).mp hintPos
    have hint_on_neg : IntegrableOn (fun r ↦ f r * hNeg r) (Set.Icc 0 D) volume :=
      (hint_iff hNeg hhNeg_meas).mp hintNeg
    conv_lhs => rw [h_eq]
    conv_rhs => rw [hfh_eq]
    simp_rw [Pi.sub_apply]
    rw [integral_sub hintPos hintNeg,
      integral_withDensity_indicator_nonneg hD hf_meas hf_nonneg hhPos_meas
        (fun r ↦ NNReal.coe_nonneg _),
      integral_withDensity_indicator_nonneg hD hf_meas hf_nonneg hhNeg_meas
        (fun r ↦ NNReal.coe_nonneg _),
      intervalIntegral.integral_of_le hD, intervalIntegral.integral_of_le hD,
      intervalIntegral.integral_of_le hD, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    exact (integral_sub hint_on_pos hint_on_neg).symm
  · have hnot_on : ¬ IntegrableOn (fun r ↦ f r * h r) (Set.Icc 0 D) volume :=
      fun h_on ↦ hint ((hint_iff h hh).mpr h_on)
    rw [integral_undef hint, intervalIntegral.integral_of_le hD,
      ← integral_Icc_eq_integral_Ioc, integral_undef hnot_on]

/-- Radial density formula for the expected edge probability `rcmAvgEdgeProb ν g`:
`(rcmAvgEdgeProb ν g : ℝ) = ∫ r in (0 : ℝ)..D, f r * (g r : ℝ)`. -/
theorem rcmAvgEdgeProb_eq_integral_density {{X : Type*}} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {ν : Measure X} [IsProbabilityMeasure ν] {g : ℝ → unitInterval} (hg : Measurable g)
    {f : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hf_meas : Measurable f)
    (hf_nonneg : ∀ r ∈ Set.Icc 0 D, 0 ≤ f r)
    (hmap : (ν.prod ν).map (fun p : X × X ↦ Dist.dist p.1 p.2) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 D) f r))) :
    (rcmAvgEdgeProb ν g : ℝ) = ∫ r in (0 : ℝ)..D, f r * (g r : ℝ) := by
  rw [coe_rcmAvgEdgeProb]
  exact integral_comp_dist_eq_intervalIntegral hD hf_meas hf_nonneg hmap
    (continuous_subtypeVal.measurable.comp hg)

end RadialDensity

/-! ### Continuous benchmark witness -/

section BenchmarkWitness

/-- Pairwise Euclidean distance law for two independent uniform points on `[0, 1]` has Lebesgue
density `2 * (1 - r)` supported on `[0, 1]`. -/
theorem map_dist_volume_restrict_Icc_zero_one :
    let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    (ν.prod ν).map (fun p : ℝ × ℝ ↦ Dist.dist p.1 p.2) =
      volume.withDensity
        (fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 1) (fun r ↦ 2 * (1 - r)) r)) := by
  intro ν
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  set w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 1) (fun r ↦ 2 * (1 - r)) r)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    ((measurable_const.mul (measurable_const.sub measurable_id)).indicator measurableSet_Icc)
  rw [lintegral_map hφ measurable_dist]
  have hrhs : ∫⁻ r, φ r ∂(volume.withDensity w) =
      ∫⁻ r in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (2 * (1 - r)) * φ r ∂volume := by
    rw [lintegral_withDensity_eq_lintegral_mul volume hw hφ,
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : r ∈ Set.Icc (0 : ℝ) 1
    · simp [w, hr]
    · simp [w, hr]
  rw [hrhs, lintegral_prod (fun p : ℝ × ℝ ↦ φ (Dist.dist p.1 p.2))
    (hφ.comp measurable_dist).aemeasurable]
  simp only [ν]
  have hslice : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∫⁻ y in Set.Icc (0 : ℝ) 1, φ (Dist.dist x y) ∂volume) =
        ∫⁻ r in Set.Icc (0 : ℝ) 1,
          ((if r ≤ x then (1 : ℝ≥0∞) else 0) + (if x ≤ 1 - r then 1 else 0)) * φ r ∂volume := by
    intro x hx
    conv_lhs =>
      rw [← Set.Icc_union_Ioc_eq_Icc hx.1 hx.2, lintegral_union measurableSet_Ioc
        ((Set.disjoint_left (s := Set.Icc 0 x) (t := Set.Ioc x 1)).mpr
          fun _ hz1 hz2 ↦ not_le.mpr hz2.1 hz1.2)]
    have hleft : ∫⁻ y in Set.Icc 0 x, φ (Dist.dist x y) ∂volume =
        ∫⁻ r in Set.Icc 0 x, φ r ∂volume := by
      have hcongr : ∫⁻ y in Set.Icc 0 x, φ (Dist.dist x y) ∂volume =
          ∫⁻ y in Set.Icc 0 x, φ (x - y) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.2)]
      rw [hcongr, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
      have hind : (fun y : ℝ ↦ (Set.Icc 0 x).indicator (fun z ↦ φ (x - z)) y) =
          fun y : ℝ ↦ (Set.Icc 0 x).indicator φ (x - y) := by
        ext y
        by_cases hy : y ∈ Set.Icc 0 x
        · have hy' : x - y ∈ Set.Icc 0 x := ⟨sub_nonneg.mpr hy.2, sub_le_self x hy.1⟩
          simp [hy, hy']
        · have hy' : x - y ∉ Set.Icc 0 x := fun h ↦ hy ⟨by linarith [h.2], by linarith [h.1]⟩
          simp [hy, hy']
      have hmp := (Measure.measurePreserving_sub_left (μ := volume) x).map_eq
      have hmap_eq : ∫⁻ y : ℝ, (Set.Icc 0 x).indicator φ (x - y) ∂volume =
          ∫⁻ r : ℝ, (Set.Icc 0 x).indicator φ r ∂volume := by
        conv_rhs => rw [← hmp]
        exact (lintegral_map (hφ.indicator measurableSet_Icc)
          (measurable_const.sub measurable_id)).symm
      rw [hind, hmap_eq]
    have hright : ∫⁻ y in Set.Ioc x 1, φ (Dist.dist x y) ∂volume =
        ∫⁻ r in Set.Icc 0 (1 - x), φ r ∂volume := by
      have hcongr : ∫⁻ y in Set.Ioc x 1, φ (Dist.dist x y) ∂volume =
          ∫⁻ y in Set.Ioc x 1, φ (y - x) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hy.1)]
      rw [hcongr, ← lintegral_indicator measurableSet_Ioc]
      have hind : (fun y : ℝ ↦ (Set.Ioc x 1).indicator (fun z ↦ φ (z - x)) y) =
          fun y : ℝ ↦ (Set.Ioc 0 (1 - x)).indicator φ (y - x) := by
        ext y
        by_cases hy : y ∈ Set.Ioc x 1
        · have hy' : y - x ∈ Set.Ioc 0 (1 - x) := ⟨sub_pos.mpr hy.1, sub_le_sub_right hy.2 x⟩
          simp [hy, hy']
        · have hy' : y - x ∉ Set.Ioc 0 (1 - x) :=
            fun h ↦ hy ⟨by linarith [h.1], by linarith [h.2]⟩
          simp [hy, hy']
      rw [hind]
      have hmp := (measurePreserving_sub_right volume x).map_eq
      have hmap_eq : ∫⁻ y : ℝ, (Set.Ioc 0 (1 - x)).indicator φ (y - x) ∂volume =
          ∫⁻ r : ℝ, (Set.Ioc 0 (1 - x)).indicator φ r ∂volume := by
        conv_rhs => rw [← hmp]
        exact (lintegral_map (hφ.indicator measurableSet_Ioc)
          (measurable_id.sub measurable_const)).symm
      rw [hmap_eq, lintegral_indicator measurableSet_Ioc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [hleft, hright]
    have h1 : ∫⁻ r in Set.Icc 0 x, φ r ∂volume =
        ∫⁻ r in Set.Icc (0 : ℝ) 1, (if r ≤ x then (1 : ℝ≥0∞) else 0) * φ r ∂volume := by
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr1 : r ∈ Set.Icc (0 : ℝ) 1 <;> by_cases hrx : r ≤ x
      · have hmem : r ∈ Set.Icc 0 x := ⟨hr1.1, hrx⟩
        simp [hr1, hrx, hmem]
      · have hmem : r ∉ Set.Icc 0 x := fun h ↦ hrx h.2
        simp [hr1, hrx, hmem]
      · have hmem : r ∉ Set.Icc 0 x := fun h ↦ hr1 ⟨h.1, h.2.trans hx.2⟩
        simp [hr1, hmem]
      · have hmem : r ∉ Set.Icc 0 x := fun h ↦ hr1 ⟨h.1, h.2.trans hx.2⟩
        simp [hr1, hmem]
    have h2 : ∫⁻ r in Set.Icc 0 (1 - x), φ r ∂volume =
        ∫⁻ r in Set.Icc (0 : ℝ) 1, (if x ≤ 1 - r then (1 : ℝ≥0∞) else 0) * φ r ∂volume := by
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr1 : r ∈ Set.Icc (0 : ℝ) 1 <;> by_cases hxr : x ≤ 1 - r
      · have hmem : r ∈ Set.Icc 0 (1 - x) := ⟨hr1.1, by linarith⟩
        simp [hr1, hxr, hmem]
      · have hmem : r ∉ Set.Icc 0 (1 - x) := fun h ↦ hxr (by linarith [h.2])
        simp [hr1, hxr, hmem]
      · have hmem : r ∉ Set.Icc 0 (1 - x) := fun h ↦ hr1 ⟨h.1, by linarith [h.2, hx.1]⟩
        simp [hr1, hmem]
      · have hmem : r ∉ Set.Icc 0 (1 - x) := fun h ↦ hr1 ⟨h.1, by linarith [h.2, hx.1]⟩
        simp [hr1, hmem]
    rw [h1, h2, ← lintegral_add_left]
    · refine setLIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
      ring
    · exact (measurable_const.ite measurableSet_Iic measurable_const).mul hφ
  rw [setLIntegral_congr_fun measurableSet_Icc hslice]
  let F : ℝ → ℝ → ℝ≥0∞ := fun x r ↦
    (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) r *
      ((if r ≤ x then (1 : ℝ≥0∞) else 0) + (if x ≤ 1 - r then 1 else 0)) * φ r
  have hF_meas : Measurable (Function.uncurry F) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) :=
      (measurable_const.indicator measurableSet_Icc).comp measurable_fst
    have hm2 : Measurable (fun p : ℝ × ℝ ↦
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) :=
      (measurable_const.indicator measurableSet_Icc).comp measurable_snd
    have hm3 : Measurable (fun p : ℝ × ℝ ↦
        if p.2 ≤ p.1 then (1 : ℝ≥0∞) else 0) :=
      measurable_const.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
    have hm4 : Measurable (fun p : ℝ × ℝ ↦
        if p.1 ≤ 1 - p.2 then (1 : ℝ≥0∞) else 0) :=
      measurable_const.ite
        (measurableSet_le measurable_fst (measurable_const.sub measurable_snd)) measurable_const
    exact ((hm1.mul hm2).mul (hm3.add hm4)).mul (hφ.comp measurable_snd)
  have hF_lhs : (∫⁻ x in Set.Icc (0 : ℝ) 1, ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ((if r ≤ x then (1 : ℝ≥0∞) else 0) + (if x ≤ 1 - r then 1 else 0)) * φ r ∂volume ∂volume) =
      ∫⁻ x, ∫⁻ r, F x r ∂volume ∂volume := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hx]
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : r ∈ Set.Icc (0 : ℝ) 1 <;> simp [F, hx, hr]
    · simp [F, hx]
  have hF_rhs : (∫⁻ r in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (2 * (1 - r)) * φ r ∂volume) =
      ∫⁻ r, ∫⁻ x, F x r ∂volume ∂volume := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : r ∈ Set.Icc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hr]
      have hinner : (∫⁻ x, F x r ∂volume) = ENNReal.ofReal (2 * (1 - r)) * φ r := by
        have hFx : (fun x ↦ F x r) = fun x ↦
            ((Set.Icc r 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x +
              (Set.Icc 0 (1 - r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) * φ r := by
          ext x
          by_cases hx1 : x ∈ Set.Icc (0 : ℝ) 1 <;>
            by_cases hrx : r ≤ x <;> by_cases hxr : x ≤ 1 - r
          · have h1 : x ∈ Set.Icc r 1 := ⟨hrx, hx1.2⟩
            have h2 : x ∈ Set.Icc 0 (1 - r) := ⟨hx1.1, hxr⟩
            simp [F, hr, hx1, hrx, hxr, h1, h2, add_mul]
          · have h1 : x ∈ Set.Icc r 1 := ⟨hrx, hx1.2⟩
            have h2 : x ∉ Set.Icc 0 (1 - r) := fun h ↦ hxr h.2
            simp [F, hr, hx1, hrx, hxr, h1, h2]
          · have h1 : x ∉ Set.Icc r 1 := fun h ↦ hrx h.1
            have h2 : x ∈ Set.Icc 0 (1 - r) := ⟨hx1.1, hxr⟩
            simp [F, hr, hx1, hrx, hxr, h1, h2]
          · have h1 : x ∉ Set.Icc r 1 := fun h ↦ hrx h.1
            have h2 : x ∉ Set.Icc 0 (1 - r) := fun h ↦ hxr h.2
            simp [F, hr, hx1, hrx, hxr, h1, h2]
          · have h1 : x ∉ Set.Icc r 1 := fun h ↦ hx1 ⟨hr.1.trans h.1, h.2⟩
            have h2 : x ∉ Set.Icc 0 (1 - r) := fun h ↦ hx1 ⟨h.1, by linarith [h.2, hr.1]⟩
            simp [F, hr, hx1, h1, h2]
          · have h1 : x ∉ Set.Icc r 1 := fun h ↦ hx1 ⟨hr.1.trans h.1, h.2⟩
            have h2 : x ∉ Set.Icc 0 (1 - r) := fun h ↦ hx1 ⟨h.1, by linarith [h.2, hr.1]⟩
            simp [F, hr, hx1, h1, h2]
          · have h1 : x ∉ Set.Icc r 1 := fun h ↦ hx1 ⟨hr.1.trans h.1, h.2⟩
            have h2 : x ∉ Set.Icc 0 (1 - r) := fun h ↦ hx1 ⟨h.1, by linarith [h.2, hr.1]⟩
            simp [F, hr, hx1, h1, h2]
          · have h1 : x ∉ Set.Icc r 1 := fun h ↦ hx1 ⟨hr.1.trans h.1, h.2⟩
            have h2 : x ∉ Set.Icc 0 (1 - r) := fun h ↦ hx1 ⟨h.1, by linarith [h.2, hr.1]⟩
            simp [F, hr, hx1, h1, h2]
        simp_rw [hFx, add_mul]
        rw [lintegral_add_left
            (f := fun x ↦ (Set.Icc r 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x * φ r)
            ((measurable_const.indicator measurableSet_Icc).mul measurable_const)
            (fun x ↦ (Set.Icc 0 (1 - r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x * φ r),
          lintegral_mul_const _ (measurable_const.indicator measurableSet_Icc),
          lintegral_mul_const _ (measurable_const.indicator measurableSet_Icc),
          lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Icc,
          setLIntegral_one, setLIntegral_one, Real.volume_Icc, Real.volume_Icc, sub_zero,
          ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hr.2)]
        congr 2
        ring
      exact hinner.symm
    · have hzero : (∫⁻ x, F x r ∂volume) = 0 := by
        simp [F, hr]
      simp [hr, hzero]
  rw [hF_lhs, hF_rhs, lintegral_lintegral_swap hF_meas.aemeasurable]

/-- Non-vacuity benchmark on `ℝ` with `ν = volume.restrict (Set.Icc 0 1)` and threshold
connection `g r = 1_{r ≤ 1/2}`: `rcmAvgEdgeProb ν g = 3 / 4` and
`(rcmLaw (Fin 2) ν g).real {G | G.Adj 0 1} = 3 / 4`. -/
theorem rcmLaw_finTwo_unif_half_adj :
    let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let g : ℝ → unitInterval := fun r ↦ ⟨if r ≤ 1 / 2 then 1 else 0, by split_ifs <;> norm_num⟩
    have : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
    (rcmLaw (Fin 2) ν g).real {G : SimpleGraph (Fin 2) | G.Adj 0 1} = 3 / 4 := by
  intro ν g _
  have hg_meas : Measurable g :=
    Measurable.subtype_mk (measurable_const.ite measurableSet_Iic measurable_const)
  have hf_meas : Measurable (fun r : ℝ ↦ 2 * (1 - r)) :=
    measurable_const.mul (measurable_const.sub measurable_id)
  have hf_nonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 2 * (1 - r) := fun r hr ↦ by linarith [hr.2]
  rw [rcmLaw_real_adj (Fin 2) hg_meas (by decide : (0 : Fin 2) ≠ 1),
    rcmAvgEdgeProb_eq_integral_density hg_meas zero_le_one hf_meas hf_nonneg
      map_dist_volume_restrict_Icc_zero_one]
  have hg_le : ∀ r : ℝ, r ≤ 1 / 2 → (g r : ℝ) = 1 := fun r hr ↦ by simp [g]; linarith
  have hg_gt : ∀ r : ℝ, 1 / 2 < r → (g r : ℝ) = 0 := fun r hr ↦ by simp [g]; linarith
  have hint1 : IntervalIntegrable (fun r : ℝ ↦ 2 * (1 - r) * (g r : ℝ)) volume 0 (1 / 2) := by
    have hcont : ContinuousOn (fun r : ℝ ↦ 2 * (1 - r)) (Set.uIcc 0 (1 / 2)) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    refine (hcont.intervalIntegrable).congr fun r hr ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hr
    rw [hg_le r hr.2, mul_one]
  have hint2 : IntervalIntegrable (fun r : ℝ ↦ 2 * (1 - r) * (g r : ℝ)) volume (1 / 2) 1 := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun r hr ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hr
    rw [hg_gt r hr.1, mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpart1 : ∫ r in (0 : ℝ)..(1 / 2), 2 * (1 - r) * (g r : ℝ) = 3 / 4 := by
    have hcongr : ∫ r in (0 : ℝ)..(1 / 2), 2 * (1 - r) * (g r : ℝ) =
        ∫ r in (0 : ℝ)..(1 / 2), 2 * (1 - r) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hr
      rw [hg_le r hr.2, mul_one]
    rw [hcongr]
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ ↦ 2 * t - t ^ 2) (2 * (1 - r)) r := fun r _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 r := by
        simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_id r).fun_pow 2
      convert hd1.sub hd2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.intervalIntegrable]
    norm_num
  have hpart2 : ∫ r in (1 / 2 : ℝ)..1, 2 * (1 - r) * (g r : ℝ) = 0 := by
    have hcongr : ∫ r in (1 / 2 : ℝ)..1, 2 * (1 - r) * (g r : ℝ) =
        ∫ _ in (1 / 2 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_uIoo fun r hr ↦ ?_
      rw [Set.uIoo_of_le (by norm_num)] at hr
      rw [hg_gt r hr.1, mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hpart1, hpart2, add_zero]

end BenchmarkWitness

end ProbabilityTheory
