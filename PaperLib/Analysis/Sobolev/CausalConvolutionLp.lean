/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.CausalConvolution
public import PaperLib.Analysis.Sobolev.RealLineOperators

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# `L²` Estimates and `H¹(ℝ)` Bridge for Causal Exponential Convolution

Tonelli `L¹ → L²` and `L² → L²` estimates for `MeasureTheory.realLineDampedIntegral`, together with
the identification of `(d/dx + I)⁻¹` on `L²(ℝ)` (`RealLineSobolev.realLineAddDerivEquiv.symm`)
with `realLineDampedIntegral`:

1. **`L¹ → L²` Tonelli bound**: `eLpNorm_realLineDampedIntegral_le_of_integrable` with sharp
   constant `1 / √2`, `memLp_realLineDampedIntegral_of_integrable`, and
   `norm_toLp_realLineDampedIntegral_le_of_integrable`.
2. **`L² → L²` contraction**: `eLpNorm_realLineDampedIntegral_le` and
   `memLp_realLineDampedIntegral_of_memLp`.
3. **`H¹(ℝ)` bridge and Gaussian witness**: `h1ValueL_realLineAddDerivEquiv_symm_ae`,
   `h1DerivL_realLineAddDerivEquiv_symm_ae`, `realLineAddDerivEquiv_gaussian_ae`, and
   `realLineAddDerivEquiv_gaussian_ne_zero`.

## Main declarations

* `MeasureTheory.eLpNorm_realLineDampedIntegral_le_of_integrable`,
  `MeasureTheory.memLp_realLineDampedIntegral_of_integrable`,
  `MeasureTheory.norm_toLp_realLineDampedIntegral_le_of_integrable`
* `MeasureTheory.eLpNorm_realLineDampedIntegral_le`,
  `MeasureTheory.memLp_realLineDampedIntegral_of_memLp`
* `RealLineSobolev.h1ValueL_realLineAddDerivEquiv_symm_ae`,
  `RealLineSobolev.h1DerivL_realLineAddDerivEquiv_symm_ae`,
  `RealLineSobolev.realLineAddDerivEquiv_gaussian_ae`,
  `RealLineSobolev.realLineAddDerivEquiv_gaussian_ne_zero`

## References

* Urs Frauenfelder, *V-shaped action functional with delay*, arXiv:2206.06735 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal NNReal Topology

namespace MeasureTheory

private def kKernel (s u : ℝ) : ℝ≥0∞ :=
  if u ≤ s then ENNReal.ofReal (Real.exp (u - s)) else 0

private def kHalf (s u : ℝ) : ℝ≥0∞ :=
  if u ≤ s then ENNReal.ofReal (Real.exp ((u - s) / 2)) else 0

private lemma measurable_kKernel : Measurable (Function.uncurry kKernel) :=
  Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_snd.sub continuous_fst)).measurable)
    measurable_const

private lemma measurable_kHalf : Measurable (Function.uncurry kHalf) :=
  Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp
        ((continuous_snd.sub continuous_fst).div_const 2)).measurable)
    measurable_const

private lemma measurable_kKernel_left (s : ℝ) : Measurable (kKernel s) :=
  measurable_kKernel.comp (measurable_const.prodMk measurable_id)

private lemma measurable_kKernel_right (u : ℝ) : Measurable (fun s ↦ kKernel s u) :=
  measurable_kKernel.comp (measurable_id.prodMk measurable_const)

private lemma measurable_kHalf_left (s : ℝ) : Measurable (kHalf s) :=
  measurable_kHalf.comp (measurable_const.prodMk measurable_id)

private lemma kHalf_mul_kHalf (s u : ℝ) : kHalf s u * kHalf s u = kKernel s u := by
  by_cases hu : u ≤ s
  · simp only [kHalf, kKernel, hu, ↓reduceIte, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    congr 2; ring
  · simp [kHalf, kKernel, hu]

private lemma image_subLeft_Ici_lp (s : ℝ) :
    (fun t : ℝ ↦ s - t) '' Set.Ici (0 : ℝ) = Set.Iic s := by
  ext u; simp only [mem_image, mem_Ici, mem_Iic]
  exact ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ sub_le_self s ht,
    fun hu ↦ ⟨s - u, sub_nonneg.mpr hu, sub_sub_cancel s u⟩⟩

private lemma image_addLeft_Ici_lp (u : ℝ) :
    (fun t : ℝ ↦ u + t) '' Set.Ici (0 : ℝ) = Set.Ici u := by
  ext s; simp only [mem_image, mem_Ici]
  exact ⟨fun ⟨t, ht, hts⟩ ↦ hts ▸ le_add_of_nonneg_right ht,
    fun hs ↦ ⟨s - u, sub_nonneg.mpr hs, add_sub_cancel u s⟩⟩

private lemma integrableOn_exp_sub_Iic_lp (s : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (u - s)) (Set.Iic s) (volume : Measure ℝ) := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) s
  have hemb := (MeasurableEquiv.subLeft s).measurableEmbedding
  rw [← image_subLeft_Ici_lp s, hmp.integrableOn_image hemb]
  have hi := (integrableOn_exp_neg_Ioi (0 : ℝ)).congr_set_ae
    (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := (0 : ℝ))).symm
  exact hi.congr_fun (fun t _ ↦ by simp) measurableSet_Ici

private lemma integral_exp_sub_Iic_lp (s : ℝ) :
    ∫ u in Set.Iic s, Real.exp (u - s) = 1 := by
  have h := realLineDampedIntegral_const (1 : ℝ) s
  simpa only [realLineDampedIntegral_def, mul_one] using h

private lemma lintegral_kKernel_left (s : ℝ) : ∫⁻ u, kKernel s u = 1 := by
  have heq : kKernel s = (Set.Iic s).indicator (fun u ↦ ENNReal.ofReal (Real.exp (u - s))) := by
    ext u; by_cases hu : u ≤ s <;> simp [kKernel, hu]
  rw [heq, lintegral_indicator measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_sub_Iic_lp s)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_sub_Iic_lp s, ENNReal.ofReal_one]

private lemma lintegral_kKernel_right (u : ℝ) : ∫⁻ s, kKernel s u = 1 := by
  have heq : (fun s ↦ kKernel s u) =
      (Set.Ici u).indicator (fun s ↦ ENNReal.ofReal (Real.exp (u - s))) := by
    ext s; by_cases hs : u ≤ s <;> simp [kKernel, hs]
  rw [heq, lintegral_indicator measurableSet_Ici, ← image_addLeft_Ici_lp u,
    ← (measurePreserving_add_left (volume : Measure ℝ) u).setLIntegral_comp_emb
      (MeasurableEquiv.addLeft u).measurableEmbedding _ (Set.Ici 0)]
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ici 0) volume :=
    (integrableOn_exp_neg_Ioi (0 : ℝ)).congr_set_ae
      (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := (0 : ℝ))).symm
  have hcongr : ∫⁻ t in Set.Ici 0, ENNReal.ofReal (Real.exp (u - (u + t))) =
      ∫⁻ t in Set.Ici 0, ENNReal.ofReal (Real.exp (-t)) :=
    setLIntegral_congr_fun measurableSet_Ici fun t _ ↦ by congr 2; ring
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_Ici_eq_integral_Ioi,
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

private lemma enorm_realLineDampedIntegral_le (f : ℝ → ℝ) (s : ℝ) :
    ‖realLineDampedIntegral f s‖ₑ ≤ ∫⁻ u, kKernel s u * ‖f u‖ₑ := by
  rw [realLineDampedIntegral_def]
  calc ‖∫ u in Set.Iic s, Real.exp (u - s) * f u‖ₑ
      ≤ ∫⁻ u in Set.Iic s, ‖Real.exp (u - s) * f u‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ u, (Set.Iic s).indicator
          (fun u ↦ ENNReal.ofReal (Real.exp (u - s)) * ‖f u‖ₑ) u := by
        rw [lintegral_indicator measurableSet_Iic]
        refine setLIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
        rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    _ = ∫⁻ u, kKernel s u * ‖f u‖ₑ :=
        lintegral_congr fun u ↦ by by_cases hu : u ≤ s <;> simp [kKernel, hu]

private lemma aestronglyMeasurable_realLineDampedIntegral {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume : Measure ℝ)) :
    AEStronglyMeasurable (realLineDampedIntegral f) (volume : Measure ℝ) := by
  let k : ℝ → ℝ := Set.indicator (Set.Ici (0 : ℝ)) (fun t ↦ Real.exp (-t))
  have hk : AEStronglyMeasurable k (volume : Measure ℝ) :=
    ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable).indicator measurableSet_Ici
  have hconv : realLineDampedIntegral f = k ⋆[mul ℝ ℝ, (volume : Measure ℝ)] f := by
    ext s
    rw [realLineDampedIntegral_eq_integral_Ici, convolution_def,
      ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ici (0 : ℝ) <;> simp [k, ht]
  rw [hconv]; exact hk.convolution (mul ℝ ℝ) hf

private lemma integrableOn_exp_neg_two_Ioi :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t)) (Set.Ioi 0) (volume : Measure ℝ) := by
  refine (integrableOn_exp_neg_Ioi (0 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  linarith

private lemma integral_exp_neg_two_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t) = 1 / 2 := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * x))
      (Real.exp (-2 * t)) t := by
    have h := (hasDerivAt_id' t).const_mul (-2 : ℝ) |>.exp |>.const_mul (-(1 / 2 : ℝ))
    convert h using 1; simp; ring
  have hbot : Tendsto (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -2 * x) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa only [mul_zero] using h2.const_mul (-(1 / 2 : ℝ))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t)
    integrableOn_exp_neg_two_Ioi hbot
  simpa using hftc

private lemma integrableOn_exp_two_mul_sub_Iic (s : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (2 * (u - s))) (Set.Iic s) (volume : Measure ℝ) := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) s
  have hemb := (MeasurableEquiv.subLeft s).measurableEmbedding
  rw [← image_subLeft_Ici_lp s, hmp.integrableOn_image hemb]
  refine (integrableOn_exp_neg_two_Ioi.congr_set_ae
    (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := (0 : ℝ))).symm).congr_fun
    (fun t _ ↦ by dsimp only; congr 1; ring) measurableSet_Ici

private lemma lintegral_kKernel_mul_le (u v : ℝ) :
    ∫⁻ s, kKernel s u * kKernel s v ≤ ENNReal.ofReal (1 / 2) := by
  let m := max u v
  have hsub (s : ℝ) : kKernel s u * kKernel s v =
      (Set.Ici m).indicator (fun s ↦ ENNReal.ofReal (Real.exp (u + v - 2 * s))) s := by
    by_cases hm : m ≤ s
    · have hu : u ≤ s := (le_max_left u v).trans hm
      have hv : v ≤ s := (le_max_right u v).trans hm
      simp only [kKernel, hu, hv, ↓reduceIte, indicator_of_mem (Set.mem_Ici.mpr hm),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    · have hm' : s ∉ Set.Ici m := fun h ↦ hm (Set.mem_Ici.mp h)
      rw [indicator_of_notMem hm']
      rcases lt_or_ge s u with hu | hu
      · simp [kKernel, hu.not_ge]
      · have hv : ¬ v ≤ s := fun hv ↦ hm (max_le hu hv)
        simp [kKernel, hv]
  simp_rw [hsub, lintegral_indicator measurableSet_Ici]
  rw [← image_addLeft_Ici_lp m,
    ← (measurePreserving_add_left (volume : Measure ℝ) m).setLIntegral_comp_emb
      (MeasurableEquiv.addLeft m).measurableEmbedding _ (Set.Ici 0)]
  have hsplit (t : ℝ) : ENNReal.ofReal (Real.exp (u + v - 2 * (m + t))) =
      ENNReal.ofReal (Real.exp (-|u - v|)) * ENNReal.ofReal (Real.exp (-2 * t)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    have habs : u + v - 2 * m = -|u - v| := by
      rcases le_total u v with huv | huv <;> simp [m, huv, abs_of_nonpos, abs_of_nonneg] <;> ring
    linarith
  simp_rw [hsplit]
  rw [lintegral_const_mul _ (by measurability)]
  have hhalf :
      ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * t)) = ENNReal.ofReal (1 / 2) := by
    have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t)) (Set.Ici 0) volume :=
      integrableOn_exp_neg_two_Ioi.congr_set_ae
        (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := (0 : ℝ))).symm
    rw [← ofReal_integral_eq_lintegral_ofReal hint2
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      integral_Ici_eq_integral_Ioi, integral_exp_neg_two_Ioi]
  rw [hhalf, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : Real.exp (-|u - v|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  nlinarith

/-- `L¹ → L²` Tonelli bound for `realLineDampedIntegral`: for any `g ∈ L¹(ℝ)`,
`eLpNorm (realLineDampedIntegral g) 2 volume ≤ ENNReal.ofReal (1 / √2) *
ENNReal.ofReal (∫ u, |g u|)`. -/
theorem eLpNorm_realLineDampedIntegral_le_of_integrable {g : ℝ → ℝ}
    (hg : Integrable g (volume : Measure ℝ)) :
    eLpNorm (realLineDampedIntegral g) 2 (volume : Measure ℝ) ≤
      ENNReal.ofReal (1 / Real.sqrt 2) * ENNReal.ofReal (∫ u, |g u|) := by
  let g0 := hg.aestronglyMeasurable.mk g
  have hgm : Measurable g0 := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgae : g =ᵐ[volume] g0 := hg.aestronglyMeasurable.ae_eq_mk
  have hdeq : ∀ s, realLineDampedIntegral g s = realLineDampedIntegral g0 s := fun s ↦ by
    rw [realLineDampedIntegral_def, realLineDampedIntegral_def]
    exact integral_congr_ae
      ((hgae.filter_mono (ae_mono Measure.restrict_le_self)).mono fun u hu ↦ by simp [hu])
  have hlhs : eLpNorm (realLineDampedIntegral g) 2 volume =
      (∫⁻ s, ‖realLineDampedIntegral g0 s‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_realLineDampedIntegral hg.aestronglyMeasurable)]
    simp only [ENNReal.toReal_ofNat, one_div]
    congr 1; exact lintegral_congr fun s ↦ by rw [hdeq s]
  have hmeas_triple : Measurable fun p : (ℝ × ℝ) × ℝ ↦
      kKernel p.1.1 p.1.2 * kKernel p.1.1 p.2 * (‖g0 p.1.2‖ₑ * ‖g0 p.2‖ₑ) :=
    ((measurable_kKernel.comp (measurable_fst.fst.prodMk measurable_fst.snd)).mul
      (measurable_kKernel.comp (measurable_fst.fst.prodMk measurable_snd))).mul
      ((hgm.eNorm.comp measurable_fst.snd).mul (hgm.eNorm.comp measurable_snd))
  have hsq : ∫⁻ s, ‖realLineDampedIntegral g0 s‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (1 / 2) * (∫⁻ u, ‖g0 u‖ₑ) ^ 2 := by
    have hpt (s : ℝ) : ‖realLineDampedIntegral g0 s‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ u, ∫⁻ v, kKernel s u * kKernel s v * (‖g0 u‖ₑ * ‖g0 v‖ₑ) := by
      have hsq1 : ‖realLineDampedIntegral g0 s‖ₑ ^ (2 : ℝ) ≤
          (∫⁻ u, kKernel s u * ‖g0 u‖ₑ) * (∫⁻ v, kKernel s v * ‖g0 v‖ₑ) := by
        rw [ENNReal.rpow_two, ← sq]
        exact pow_le_pow_left (enorm_realLineDampedIntegral_le g0 s) 2
      refine hsq1.trans_eq ?_
      rw [← lintegral_mul_const (f := fun u ↦ kKernel s u * ‖g0 u‖ₑ) _
        ((measurable_kKernel_left s).mul hgm.eNorm)]
      refine lintegral_congr fun u ↦ ?_
      rw [← lintegral_const_mul (f := fun v ↦ kKernel s v * ‖g0 v‖ₑ) _
        ((measurable_kKernel_left s).mul hgm.eNorm)]
      refine lintegral_congr fun v ↦ by ring
    refine (lintegral_mono hpt).trans ?_
    have hswap1 :
        ∫⁻ s, ∫⁻ u, ∫⁻ v, kKernel s u * kKernel s v * (‖g0 u‖ₑ * ‖g0 v‖ₑ) =
        ∫⁻ u, ∫⁻ s, ∫⁻ v, kKernel s u * kKernel s v * (‖g0 u‖ₑ * ‖g0 v‖ₑ) :=
      lintegral_lintegral_swap (Measurable.lintegral_prod_right' hmeas_triple).aemeasurable
    have hswap2 (u : ℝ) :
        ∫⁻ s, ∫⁻ v, kKernel s u * kKernel s v * (‖g0 u‖ₑ * ‖g0 v‖ₑ) =
        ∫⁻ v, ∫⁻ s, kKernel s u * kKernel s v * (‖g0 u‖ₑ * ‖g0 v‖ₑ) :=
      lintegral_lintegral_swap
        (hmeas_triple.comp ((measurable_fst.prodMk measurable_const).prodMk
          measurable_snd)).aemeasurable
    rw [hswap1]; simp_rw [hswap2]
    have hinner (u v : ℝ) :
        ∫⁻ s, kKernel s u * kKernel s v * (‖g0 u‖ₑ * ‖g0 v‖ₑ) ≤
        ENNReal.ofReal (1 / 2) * (‖g0 u‖ₑ * ‖g0 v‖ₑ) := by
      rw [lintegral_mul_const (f := fun s ↦ kKernel s u * kKernel s v) _
        ((measurable_kKernel_right u).mul (measurable_kKernel_right v))]
      gcongr; exact lintegral_kKernel_mul_le u v
    calc ∫⁻ u, ∫⁻ v, ∫⁻ s, kKernel s u * kKernel s v * (‖g0 u‖ₑ * ‖g0 v‖ₑ)
        ≤ ∫⁻ u, ∫⁻ v, ENNReal.ofReal (1 / 2) * (‖g0 u‖ₑ * ‖g0 v‖ₑ) :=
          lintegral_mono fun u ↦ lintegral_mono fun v ↦ hinner u v
      _ = ∫⁻ u, (ENNReal.ofReal (1 / 2) * ‖g0 u‖ₑ) * ∫⁻ v, ‖g0 v‖ₑ := by
          refine lintegral_congr fun u ↦ ?_
          rw [← lintegral_const_mul (f := fun v ↦ ‖g0 v‖ₑ) _ hgm.eNorm]
          exact lintegral_congr fun v ↦ by ring
      _ = ENNReal.ofReal (1 / 2) * (∫⁻ u, ‖g0 u‖ₑ) ^ 2 := by
          rw [lintegral_mul_const (f := fun u ↦ ENNReal.ofReal (1 / 2) * ‖g0 u‖ₑ) _
            (measurable_const.mul hgm.eNorm),
            lintegral_const_mul (f := fun u ↦ ‖g0 u‖ₑ) _ hgm.eNorm, mul_assoc, ← sq]
  have hnorm : ∫⁻ u, ‖g0 u‖ₑ = ENNReal.ofReal (∫ u, |g u|) := by
    have hae : ∫⁻ u, ‖g0 u‖ₑ = ∫⁻ u, ENNReal.ofReal |g u| :=
      lintegral_congr_ae (hgae.symm.mono fun u hu ↦ by simp [hu, Real.eNorm_eq_ofReal_abs])
    rw [hae, ← ofReal_integral_eq_lintegral_ofReal hg.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  have hrpow_half :
      (ENNReal.ofReal (1 / 2)) ^ ((1 : ℝ) / 2) = ENNReal.ofReal (1 / Real.sqrt 2) := by
    have h12 : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [← h12, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos (by norm_num)]
  rw [hlhs]
  calc (∫⁻ s, ‖realLineDampedIntegral g0 s‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
      ≤ (ENNReal.ofReal (1 / 2) * (∫⁻ u, ‖g0 u‖ₑ) ^ 2) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = (ENNReal.ofReal (1 / 2)) ^ ((1 : ℝ) / 2) *
          ((∫⁻ u, ‖g0 u‖ₑ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two]
    _ = ENNReal.ofReal (1 / Real.sqrt 2) * ENNReal.ofReal (∫ u, |g u|) := by
        rw [← ENNReal.rpow_mul, show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, ENNReal.rpow_one,
          hnorm, hrpow_half]

/-- Any `g ∈ L¹(ℝ)` is mapped by `realLineDampedIntegral` into `L²(ℝ)`. -/
theorem memLp_realLineDampedIntegral_of_integrable {g : ℝ → ℝ}
    (hg : Integrable g (volume : Measure ℝ)) :
    MemLp (realLineDampedIntegral g) 2 (volume : Measure ℝ) :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    ((eLpNorm_realLineDampedIntegral_le_of_integrable hg).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))

/-- Hilbert norm bound `‖realLineDampedIntegral g‖_{L²} ≤ (1 / √2) * ∫ |g|` for `g ∈ L¹(ℝ)`. -/
theorem norm_toLp_realLineDampedIntegral_le_of_integrable {g : ℝ → ℝ}
    (hg : Integrable g (volume : Measure ℝ)) :
    ‖(memLp_realLineDampedIntegral_of_integrable hg).toLp (realLineDampedIntegral g)‖ ≤
      (1 / Real.sqrt 2) * ∫ u, |g u| := by
  rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ abs_nonneg _))]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact eLpNorm_realLineDampedIntegral_le_of_integrable hg

/-- `L² → L²` contraction via Cauchy-Schwarz and Tonelli: for any `f ∈ L²(ℝ)`,
`eLpNorm (realLineDampedIntegral f) 2 volume ≤ eLpNorm f 2 volume`. -/
theorem eLpNorm_realLineDampedIntegral_le {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    eLpNorm (realLineDampedIntegral f) 2 (volume : Measure ℝ) ≤
      eLpNorm f 2 (volume : Measure ℝ) := by
  let f0 := hf.aestronglyMeasurable.mk f
  have hfm : Measurable f0 := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfae : f =ᵐ[volume] f0 := hf.aestronglyMeasurable.ae_eq_mk
  have hdeq : ∀ s, realLineDampedIntegral f s = realLineDampedIntegral f0 s := fun s ↦ by
    rw [realLineDampedIntegral_def, realLineDampedIntegral_def]
    exact integral_congr_ae ((hfae.filter_mono (ae_mono Measure.restrict_le_self)).mono fun u hu ↦
      by simp [hu])
  have hlhs : eLpNorm (realLineDampedIntegral f) 2 volume =
      (∫⁻ s, ‖realLineDampedIntegral f0 s‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_realLineDampedIntegral hf.aestronglyMeasurable)]
    simp only [ENNReal.toReal_ofNat, one_div]
    congr 1; exact lintegral_congr fun s ↦ by rw [hdeq s]
  have hpt (s : ℝ) : ‖realLineDampedIntegral f0 s‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ u, kKernel s u * ‖f0 u‖ₑ ^ (2 : ℝ) := by
    have h1 : ‖realLineDampedIntegral f0 s‖ₑ ≤
        ∫⁻ u, kHalf s u * (kHalf s u * ‖f0 u‖ₑ) := by
      refine (enorm_realLineDampedIntegral_le f0 s).trans_eq (lintegral_congr fun u ↦ ?_)
      rw [← mul_assoc, kHalf_mul_kHalf]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure ℝ)
      (Real.holderConjugate_iff.mpr (by norm_num : (1 : ℝ) < 2 ∧ (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1))
      (measurable_kHalf_left s).aemeasurable
      ((measurable_kHalf_left s).mul hfm.eNorm).aemeasurable
    dsimp only [Pi.mul_apply] at hcs
    have hnorm1 : (∫⁻ u, (kHalf s u) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = 1 := by
      have heq : (fun u ↦ (kHalf s u) ^ (2 : ℝ)) = kKernel s := by
        ext u; rw [ENNReal.rpow_two, sq, kHalf_mul_kHalf]
      rw [heq, lintegral_kKernel_left s, ENNReal.one_rpow]
    have hnorm2 : ∫⁻ u, (kHalf s u * ‖f0 u‖ₑ) ^ (2 : ℝ) =
        ∫⁻ u, kKernel s u * ‖f0 u‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr fun u ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two, sq, kHalf_mul_kHalf]
    rw [hnorm1, one_mul, hnorm2] at hcs
    calc ‖realLineDampedIntegral f0 s‖ₑ ^ (2 : ℝ)
        ≤ ((∫⁻ u, kKernel s u * ‖f0 u‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (h1.trans hcs) (by norm_num)
      _ = ∫⁻ u, kKernel s u * ‖f0 u‖ₑ ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hsq : ∫⁻ s, ‖realLineDampedIntegral f0 s‖ₑ ^ (2 : ℝ) ≤ ∫⁻ u, ‖f0 u‖ₑ ^ (2 : ℝ) := by
    refine (lintegral_mono hpt).trans ?_
    have hswap : Measurable fun p : ℝ × ℝ ↦ kKernel p.1 p.2 * ‖f0 p.2‖ₑ ^ (2 : ℝ) :=
      measurable_kKernel.mul ((hfm.eNorm.pow_const _).comp measurable_snd)
    rw [lintegral_lintegral_swap hswap.aemeasurable]
    refine lintegral_mono fun u ↦ ?_
    rw [lintegral_mul_const _ (measurable_kKernel_right u), lintegral_kKernel_right u, one_mul]
  rw [hlhs, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  refine ENNReal.rpow_le_rpow (hsq.trans_eq ?_) (by norm_num)
  exact lintegral_congr_ae (hfae.symm.mono fun u hu ↦ by simp [hu])

/-- `L² → L²` membership preservation for `realLineDampedIntegral`. -/
theorem memLp_realLineDampedIntegral_of_memLp {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    MemLp (realLineDampedIntegral f) 2 (volume : Measure ℝ) :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    ((eLpNorm_realLineDampedIntegral_le hf).trans_lt hf.eLpNorm_lt_top)

end MeasureTheory

namespace RealLineSobolev

open MeasureTheory TauCeti

local instance instFactOneLeTwoCausalConvLp : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma restrict_top_volume_eq_lp :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma integrableOn_exp_sub_mul_of_memLp' {F : ℝ → ℝ}
    (hF : MemLp F 2 (volume : Measure ℝ)) (s : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (u - s) * F u) (Set.Iic s) (volume : Measure ℝ) := by
  have hk : MemLp (fun u ↦ Real.exp (u - s)) 2 (volume.restrict (Set.Iic s)) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    change IntegrableOn (fun u ↦ (Real.exp (u - s)) ^ 2) (Set.Iic s) (volume : Measure ℝ)
    have heq : (fun u ↦ (Real.exp (u - s)) ^ 2) = fun u ↦ Real.exp (2 * (u - s)) := by
      ext u; rw [← Real.exp_natCast_mul]; push_cast; ring
    rw [heq]
    exact MeasureTheory.integrableOn_exp_two_mul_sub_Iic s
  exact hk.integrable_mul (hF.restrict (Set.Iic s))

private def dampedIntegralLpCLM :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ (memLp_realLineDampedIntegral_of_memLp (Lp.memLp F)).toLp
        (realLineDampedIntegral F)
      map_add' := fun F G ↦ by
        apply Lp.ext
        let aF := (memLp_realLineDampedIntegral_of_memLp (Lp.memLp F)).toLp
          (realLineDampedIntegral F)
        let aG := (memLp_realLineDampedIntegral_of_memLp (Lp.memLp G)).toLp
          (realLineDampedIntegral G)
        let aFG := (memLp_realLineDampedIntegral_of_memLp (Lp.memLp (F + G))).toLp
          (realLineDampedIntegral (F + G : Lp ℝ 2 (volume : Measure ℝ)))
        have haF : (aF : ℝ → ℝ) =ᵐ[volume] realLineDampedIntegral F := MemLp.coeFn_toLp _
        have haG : (aG : ℝ → ℝ) =ᵐ[volume] realLineDampedIntegral G := MemLp.coeFn_toLp _
        have haFG : (aFG : ℝ → ℝ) =ᵐ[volume]
            realLineDampedIntegral (F + G : Lp ℝ 2 (volume : Measure ℝ)) := MemLp.coeFn_toLp _
        have hsum : realLineDampedIntegral (F + G : Lp ℝ 2 (volume : Measure ℝ)) =
            realLineDampedIntegral F + realLineDampedIntegral G := by
          ext s
          rw [Pi.add_apply, realLineDampedIntegral_def, realLineDampedIntegral_def,
            realLineDampedIntegral_def]
          have hFG := Lp.coeFn_add F G
          have hcongr :
              ∫ u in Set.Iic s, Real.exp (u - s) * (F + G : Lp ℝ 2 (volume : Measure ℝ)) u =
              ∫ u in Set.Iic s, (Real.exp (u - s) * F u + Real.exp (u - s) * G u) :=
            integral_congr_ae ((hFG.filter_mono (ae_mono Measure.restrict_le_self)).mono fun u hu ↦
              by dsimp only; rw [hu, Pi.add_apply, mul_add])
          rw [hcongr, integral_add (integrableOn_exp_sub_mul_of_memLp' (Lp.memLp F) s)
            (integrableOn_exp_sub_mul_of_memLp' (Lp.memLp G) s)]
        exact (haFG.trans (by rw [hsum]; exact (haF.add haG).symm)).trans (Lp.coeFn_add aF aG).symm
      map_smul' := fun c F ↦ by
        apply Lp.ext
        let aF := (memLp_realLineDampedIntegral_of_memLp (Lp.memLp F)).toLp
          (realLineDampedIntegral F)
        let acF := (memLp_realLineDampedIntegral_of_memLp (Lp.memLp (c • F))).toLp
          (realLineDampedIntegral (c • F : Lp ℝ 2 (volume : Measure ℝ)))
        have haF : (aF : ℝ → ℝ) =ᵐ[volume] realLineDampedIntegral F := MemLp.coeFn_toLp _
        have hacF : (acF : ℝ → ℝ) =ᵐ[volume]
            realLineDampedIntegral (c • F : Lp ℝ 2 (volume : Measure ℝ)) := MemLp.coeFn_toLp _
        have hsmul : realLineDampedIntegral (c • F : Lp ℝ 2 (volume : Measure ℝ)) =
            c • realLineDampedIntegral F := by
          ext s
          rw [Pi.smul_apply, smul_eq_mul, ← realLineDampedIntegral_const_mul,
            realLineDampedIntegral_def, realLineDampedIntegral_def]
          exact integral_congr_ae (((Lp.coeFn_smul c F).filter_mono
            (ae_mono Measure.restrict_le_self)).mono fun u hu ↦ by simp [hu])
        have h1 : (acF : ℝ → ℝ) =ᵐ[volume] c • (aF : ℝ → ℝ) :=
          hacF.trans (hsmul ▸ (haF.const_smul c).symm)
        exact h1.trans (Lp.coeFn_smul c aF).symm }
    1 fun F ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp, Lp.norm_def F]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top F)
        (eLpNorm_realLineDampedIntegral_le (Lp.memLp F))

/-- `H¹(ℝ)` bridge: for any `f ∈ L²(ℝ)`, the value component of `(d/dx + I)⁻¹ f` in `H¹(ℝ)`
agrees almost everywhere with `realLineDampedIntegral f`. -/
theorem h1ValueL_realLineAddDerivEquiv_symm_ae {f : ℝ → ℝ}
    (hf0 : MemLp f 2 (volume : Measure ℝ)) :
    (h1ValueL (realLineAddDerivEquiv.symm (hf0.toLp f)) : ℝ → ℝ) =ᵐ[volume]
      realLineDampedIntegral f := by
  let T₁ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    h1ValueL.comp realLineAddDerivEquiv.symm.toLinearIsometry.toContinuousLinearMap
  have heq : T₁ = dampedIntegralLpCLM := by
    have hd : DenseRange (fun φ : 𝓓((⊤ : Opens ℝ), ℝ) ↦
        h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
      have hdense1 : DenseRange (h1ValueL : W1p (volume : Measure ℝ) ⊤ 2 →
          Lp ℝ 2 (volume : Measure ℝ)) := by
        intro y
        have hy : (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq_lp).symm y ∈
            closure (Set.range (W1p0.valueL (mu := (volume : Measure ℝ))
              (Omega := (⊤ : Opens ℝ)) (p := 2))) :=
          W1p0.denseRange_valueL_two (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ)) _
        have him := image_closure_subset_closure_image
          (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq_lp).continuous
          ⟨_, hy, (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_eq_lp).apply_symm_apply y⟩
        refine closure_mono ?_ him
        rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨u.val, by rw [h1ValueL_def, comp_apply, W1p0.valueL_apply]; rfl⟩
      exact hdense1.comp (W1p.denseRange_ofTestFunctionₗ_top ENNReal.ofNat_ne_top)
        h1ValueL.continuous
    refine ContinuousLinearMap.ext fun y ↦ ?_
    refine congrFun (T₁.continuous.ext_on hd dampedIntegralLpCLM.continuous ?_) y
    rintro _ ⟨φ, rfl⟩
    dsimp only
    obtain ⟨M, hbd⟩ := φ.continuous.norm.bddAbove_range_of_hasCompactSupport
      φ.hasCompactSupport.norm
    have hbd' : ∀ u, |(φ : ℝ → ℝ) u| ≤ M := fun u ↦ by
      simpa only [Real.norm_eq_abs] using hbd ⟨u, rfl⟩
    have hρ_cd : ContDiff ℝ 1 (realLineDampedIntegral (φ : ℝ → ℝ)) :=
      contDiff_realLineDampedIntegral (n := (1 : ℕ∞)) (φ.contDiff.of_le (by simp)) hbd'
    have hφ_mem : MemLp (φ : ℝ → ℝ) 2 (volume : Measure ℝ) :=
      φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    have hρ_mem : MemLp (realLineDampedIntegral (φ : ℝ → ℝ)) 2 (volume : Measure ℝ) :=
      memLp_realLineDampedIntegral_of_memLp hφ_mem
    have hderiv_eq : deriv (realLineDampedIntegral (φ : ℝ → ℝ)) =
        fun s ↦ (φ : ℝ → ℝ) s - realLineDampedIntegral (φ : ℝ → ℝ) s :=
      funext (deriv_realLineDampedIntegral φ.continuous hbd')
    have hρ'_mem : MemLp (deriv (realLineDampedIntegral (φ : ℝ → ℝ))) 2 (volume : Measure ℝ) := by
      rw [hderiv_eq]; exact hφ_mem.sub hρ_mem
    let w := h1OfContDiff hρ_cd hρ_mem hρ'_mem
    have hφ_val : (h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) : ℝ → ℝ) =ᵐ[volume] (φ : ℝ → ℝ) :=
      (W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ).mono
        fun x hx ↦ by rw [coeFn_h1ValueL, hx]
    have hw_add : realLineAddDerivEquiv w = h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) := by
      apply Lp.ext
      rw [realLineAddDerivEquiv_apply]
      filter_upwards [Lp.coeFn_add (h1DerivL w) (h1ValueL w),
        h1DerivL_h1OfContDiff_ae hρ_cd hρ_mem hρ'_mem,
        h1ValueL_h1OfContDiff_ae hρ_cd hρ_mem hρ'_mem, hφ_val] with x ha hd hv hf
      rw [ha, Pi.add_apply, hd, hv, hderiv_eq, sub_add_cancel, hf]
    have hw_symm :
        realLineAddDerivEquiv.symm (h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) = w := by
      rw [← hw_add, realLineAddDerivEquiv.symm_apply_apply]
    have hT1 : T₁ (h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) = h1ValueL w :=
      congrArg h1ValueL hw_symm
    rw [hT1]
    apply Lp.ext
    dsimp only [dampedIntegralLpCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    filter_upwards [h1ValueL_h1OfContDiff_ae hρ_cd hρ_mem hρ'_mem,
      (memLp_realLineDampedIntegral_of_memLp
        (Lp.memLp (h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ)))).coeFn_toLp] with s h1 h2
    rw [h1, h2, realLineDampedIntegral_def, realLineDampedIntegral_def]
    exact integral_congr_ae ((hφ_val.symm.filter_mono
      (ae_mono Measure.restrict_le_self)).mono fun u hu ↦ by simp [hu])
  have hT := congrArg (fun L : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) ↦
    (L (hf0.toLp f) : ℝ → ℝ)) heq
  have hae1 : (h1ValueL (realLineAddDerivEquiv.symm (hf0.toLp f)) : ℝ → ℝ) =ᵐ[volume]
      (dampedIntegralLpCLM (hf0.toLp f) : ℝ → ℝ) := by
    have hT1 : T₁ (hf0.toLp f) = h1ValueL (realLineAddDerivEquiv.symm (hf0.toLp f)) := rfl
    rw [← hT1, hT]
  filter_upwards [hae1, (memLp_realLineDampedIntegral_of_memLp
    (Lp.memLp (hf0.toLp f))).coeFn_toLp] with s h1 h2
  refine h1.trans (h2.trans ?_)
  rw [realLineDampedIntegral_def, realLineDampedIntegral_def]
  exact integral_congr_ae ((hf0.coeFn_toLp.filter_mono
    (ae_mono Measure.restrict_le_self)).mono fun u hu ↦ by simp [hu])

/-- `H¹(ℝ)` derivative bridge: for any `f ∈ L²(ℝ)`, the weak derivative of `(d/dx + I)⁻¹ f` in
`H¹(ℝ)` agrees almost everywhere with `f - realLineDampedIntegral f`. -/
theorem h1DerivL_realLineAddDerivEquiv_symm_ae {f : ℝ → ℝ}
    (hf0 : MemLp f 2 (volume : Measure ℝ)) :
    (h1DerivL (realLineAddDerivEquiv.symm (hf0.toLp f)) : ℝ → ℝ) =ᵐ[volume]
      fun s ↦ f s - realLineDampedIntegral f s := by
  let u := realLineAddDerivEquiv.symm (hf0.toLp f)
  have hsum : h1DerivL u = hf0.toLp f - h1ValueL u :=
    eq_sub_of_add_eq (h1DerivL_add_h1ValueL_realLineAddDerivEquiv_symm (hf0.toLp f))
  rw [hsum]
  filter_upwards [Lp.coeFn_sub (hf0.toLp f) (h1ValueL u), hf0.coeFn_toLp,
    h1ValueL_realLineAddDerivEquiv_symm_ae hf0] with s hs hf hv
  rw [hs, Pi.sub_apply, hf, hv]

/-- Explicit Gaussian action under `realLineAddDerivEquiv`: `u(x) = exp (-x²)` maps to
`x ↦ (1 - 2x) exp (-x²)`. -/
theorem realLineAddDerivEquiv_gaussian_ae :
    (realLineAddDerivEquiv (h2ToH1L realLineGaussianH2) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (1 - 2 * x) * Real.exp (-x ^ 2) := by
  rw [realLineAddDerivEquiv_apply]
  filter_upwards [Lp.coeFn_add (h1DerivL (h2ToH1L realLineGaussianH2))
      (h1ValueL (h2ToH1L realLineGaussianH2)),
    h2DerivL_realLineGaussianH2_ae, h2ValueL_realLineGaussianH2_ae] with x ha hd hv
  rw [ha, Pi.add_apply, ← h2DerivL_apply, ← h2ValueL_apply, hd, hv]
  ring

/-- The Gaussian witness `realLineGaussianH2` maps to a nonzero element under
`realLineAddDerivEquiv`. -/
theorem realLineAddDerivEquiv_gaussian_ne_zero :
    realLineAddDerivEquiv (h2ToH1L realLineGaussianH2) ≠ 0 := fun h ↦
  realLineGaussianH2_ne_zero
    (h2ToH1L_injective ((realLineAddDerivEquiv.map_eq_zero_iff.mp h).trans (map_zero _).symm))

end RealLineSobolev
