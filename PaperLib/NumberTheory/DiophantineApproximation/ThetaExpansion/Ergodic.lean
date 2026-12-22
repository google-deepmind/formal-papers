/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure
public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Metric

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Algebra.GeneralisedGaussKuzmin.Ergodicity

/-!
# Invariance, Ergodicity, and Mixing of the Generalized Gauss Map for $\theta$-Expansions

This module establishes the Borel measurability of `ThetaExpansion.gaussMap`, the exact linear
rescaling conjugacy $u \mapsto \theta u$ between the $m$-continued fraction Gauss map
`GenContFract.genGaussMap (m : ℝ)` on $[0, 1]$ and `ThetaExpansion.gaussMap θ` on $[0, \theta]$
when $\theta > 0$ and $\theta^2 = 1 / m$ ($m \ge 1$), and deduces that the $\theta$-Gauss
probability measure `ThetaExpansion.gaussMeasure θ` is preserved by `ThetaExpansion.gaussMap θ`
and that the dynamical system $(T_\theta, \gamma_\theta)$ is strongly mixing, weakly mixing, and
ergodic.

## Main results

* `ThetaExpansion.measurable_gaussMap`: Borel measurability of `ThetaExpansion.gaussMap θ`.
* `ThetaExpansion.measurePreserving_mul_left_gaussMeasure`: the linear scaling map `u ↦ θ * u` is
  measure-preserving from `GenContFract.genGaussMeasure (m : ℝ)` to
  `ThetaExpansion.gaussMeasure θ`.
* `ThetaExpansion.semiconj_mul_left_genGaussMap_ae`: almost-everywhere semiconjugacy between
  `GenContFract.genGaussMap (m : ℝ)` and `ThetaExpansion.gaussMap θ` via `u ↦ θ * u`.
* `ThetaExpansion.measurePreserving_gaussMap`,
  `ThetaExpansion.measurePreserving_iterate_gaussMap`: `ThetaExpansion.gaussMap θ` and its iterates
  preserve `ThetaExpansion.gaussMeasure θ`.
* `ThetaExpansion.isStronglyMixing_gaussMap`, `ThetaExpansion.isWeaklyMixing_gaussMap`,
  `ThetaExpansion.ergodic_gaussMap`: strong mixing, weak mixing, and ergodicity of
  `(ThetaExpansion.gaussMap θ, ThetaExpansion.gaussMeasure θ)`.

## References

* S. Chakraborty and B. V. Rao, *$\theta$-expansions and the generalized Gauss map*, in
  *Probability, Statistics and Their Applications*, IMS Lecture Notes Monogr. Ser.,
  Inst. Math. Statist. (2003), 49–64, `doi:10.1214/lnms/1215091657`.
* K. Dajani and C. Kraaikamp, *Ergodic Theory of Numbers*, Carus Mathematical Monographs,
  Mathematical Association of America (2002), `doi:10.5948/upo9781614440277`.
* M. Iosifescu and C. Kraaikamp, *Metrical Theory of Continued Fractions*, Mathematics and Its
  Applications, Kluwer Academic Publishers (2002), `doi:10.1007/978-94-015-9940-5`.
* G. I. Sebe and D. Lascu, *A Gauss–Kuzmin theorem and related questions for $\theta$-expansions*,
  J. Funct. Spaces **2014** (2014), Art. ID 980461, `doi:10.1155/2014/980461`.
* G. I. Sebe, *A near-optimal solution to the Gauss–Kuzmin–Lévy problem for $\theta$-expansions*,
  J. Number Theory **171** (2017), 43–55, `doi:10.1016/j.jnt.2016.07.003`.
* Andreas Rusu, Gabriela Ileana Sebe, *Hausdorff Dimension of Growth Rate Level Sets in
  $θ$-expansions*, arXiv:2604.00587 (2026) (source licensed under CC BY 4.0).

## Tags

theta-expansion, generalized Gauss map, Gauss measure, measure-preserving, strong mixing,
weak mixing, ergodicity
-/

public section

namespace ThetaExpansion

open MeasureTheory Set

/-- For every `θ : ℝ`, the generalized Gauss map `ThetaExpansion.gaussMap θ` is Borel measurable on
`ℝ`. -/
@[fun_prop]
theorem measurable_gaussMap (θ : ℝ) : Measurable (gaussMap θ) := by
  have heq : gaussMap θ =
      (Ioc 0 θ).indicator (fun x : ℝ ↦ 1 / x - θ * (⌊1 / (θ * x)⌋ : ℝ)) := by
    ext x
    by_cases hx : x ∈ Ioc 0 θ
    · rw [gaussMap_of_mem hx, indicator_of_mem hx]
    · rw [gaussMap_of_not_mem hx, indicator_of_notMem hx]
  rw [heq]
  refine Measurable.indicator ?_ measurableSet_Ioc
  have hcast : Measurable ((↑) : ℤ → ℝ) := measurable_of_countable _
  have hfl : Measurable (fun x : ℝ ↦ (⌊1 / (θ * x)⌋ : ℝ)) :=
    hcast.comp (measurable_const.div (measurable_const.mul measurable_id)).floor
  exact (measurable_const.div measurable_id).sub (measurable_const.mul hfl)

private lemma gaussMeasure_Iic_of_neg {θ x : ℝ} (hx : x < 0) :
    gaussMeasure θ (Iic x) = 0 := by
  rw [gaussMeasure_apply θ measurableSet_Iic]
  have hzero : ∀ y ∈ Iic x,
      ENNReal.ofReal (if y ∈ Icc 0 θ then gaussMeasureDensity θ y else 0) = 0 := by
    intro y hy
    have hnot : y ∉ Icc 0 θ := fun h ↦ not_lt_of_ge h.1 (lt_of_le_of_lt hy hx)
    simp only [hnot, ↓reduceIte, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun measurableSet_Iic hzero, lintegral_zero]

private lemma gaussMeasure_Iic_of_le {θ x : ℝ} (hθ : 0 < θ) (hx : θ ≤ x) :
    gaussMeasure θ (Iic x) = 1 := by
  have : IsProbabilityMeasure (gaussMeasure θ) := isProbabilityMeasure_gaussMeasure θ hθ
  have hcompl : gaussMeasure θ (Iic x)ᶜ = 0 := by
    rw [gaussMeasure_apply θ measurableSet_Iic.compl]
    have hzero : ∀ y ∈ (Iic x)ᶜ,
        ENNReal.ofReal (if y ∈ Icc 0 θ then gaussMeasureDensity θ y else 0) = 0 := by
      intro y hy
      rw [mem_compl_iff, mem_Iic, not_le] at hy
      have hnot : y ∉ Icc 0 θ := fun h ↦ not_lt_of_ge (h.2.trans hx) hy
      simp only [hnot, ↓reduceIte, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Iic.compl hzero, lintegral_zero]
  have huniv := measure_add_measure_compl (μ := gaussMeasure θ) (s := Iic x) measurableSet_Iic
  rwa [hcompl, add_zero, measure_univ] at huniv

private lemma gaussMeasure_Iic_of_mem_Icc {θ x : ℝ} (hθ : 0 < θ) (hx : x ∈ Icc 0 θ) :
    gaussMeasure θ (Iic x) =
      ENNReal.ofReal (Real.log (1 + θ * x) / Real.log (1 + θ ^ 2)) := by
  -- Step 1: Rewrite the restricted `lintegral` via the nonnegative truncated density `g`.
  rw [gaussMeasure_apply θ measurableSet_Iic, ← lintegral_indicator measurableSet_Iic]
  let g : ℝ → ℝ := (Icc 0 x).indicator (gaussMeasureDensity θ)
  have hg_eq : ∀ y : ℝ,
      (Iic x).indicator
          (fun z ↦ ENNReal.ofReal (if z ∈ Icc 0 θ then gaussMeasureDensity θ z else 0)) y =
        ENNReal.ofReal (g y) := fun y ↦ by
    by_cases hy0 : 0 ≤ y <;> by_cases hyx : y ≤ x
    · simp only [g, indicator_of_mem, mem_Iic.mpr hyx, mem_Icc, hy0, hyx, hyx.trans hx.2,
        and_self, ↓reduceIte]
    · simp only [g, indicator_of_notMem, mem_Iic, hyx, not_false_eq_true, mem_Icc, and_false,
        ENNReal.ofReal_zero]
    · have hnot_θ : ¬(0 ≤ y ∧ y ≤ θ) := fun h ↦ hy0 h.1
      have hnot_x : y ∉ Icc 0 x := fun h ↦ hy0 h.1
      simp only [g, indicator_of_mem (mem_Iic.mpr hyx), mem_Icc, hnot_θ, ↓reduceIte,
        indicator_of_notMem hnot_x, ENNReal.ofReal_zero]
    · simp only [g, indicator_of_notMem, mem_Iic, hyx, not_false_eq_true, mem_Icc, and_false,
        ENNReal.ofReal_zero]
  simp_rw [hg_eq]
  -- Step 2: Convert the `lintegral` to an interval integral on `[0, x]`.
  have hg_nonneg : ∀ y : ℝ, 0 ≤ g y := fun y ↦ by
    simp only [g, indicator_apply]
    split_ifs with hy
    · exact (gaussMeasureDensity_pos hθ hy.1).le
    · exact le_rfl
  have hg_cont : ContinuousOn (gaussMeasureDensity θ) (Icc 0 x) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.div continuousOn_const ?_ ?_)
    · exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    · intro y hy
      exact (by linarith [mul_nonneg hθ.le hy.1] : 0 < 1 + θ * y).ne'
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hg_cont.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nonneg),
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx.1]
  -- Step 3: Evaluate the interval integral by the fundamental theorem of calculus.
  let F : ℝ → ℝ := fun t ↦ Real.log (1 + θ * t) / Real.log (1 + θ ^ 2)
  have hint : IntervalIntegrable (gaussMeasureDensity θ) volume 0 x :=
    (hg_cont.mono (uIcc_of_le hx.1).le).intervalIntegrable
  have hderiv : ∀ t ∈ uIcc 0 x, HasDerivAt F (gaussMeasureDensity θ t) t := by
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    have hden : 0 < 1 + θ * t := by linarith [mul_nonneg hθ.le ht.1]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + θ * s) θ t := by
      simpa using ((hasDerivAt_id t).const_mul θ).const_add 1
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + θ * s)) (θ / (1 + θ * t)) t :=
      hlin.log hden.ne'
    convert hlog.div_const (Real.log (1 + θ ^ 2)) using 1
    rw [gaussMeasureDensity_def]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, add_zero, Real.log_one, zero_div, sub_zero]

/-- Linear scaling `u ↦ θ * u` pushes `GenContFract.genGaussMeasure (m : ℝ)` forward to
`ThetaExpansion.gaussMeasure θ` whenever `0 < θ`, `0 < m`, and `θ ^ 2 = 1 / (m : ℝ)`. -/
theorem measurePreserving_mul_left_gaussMeasure {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    MeasurePreserving (fun u : ℝ ↦ θ * u)
      (GenContFract.genGaussMeasure (m : ℝ)) (gaussMeasure θ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have : IsProbabilityMeasure (GenContFract.genGaussMeasure (m : ℝ)) :=
    GenContFract.isProbabilityMeasure_genGaussMeasure hm_pos
  have : IsProbabilityMeasure (gaussMeasure θ) := isProbabilityMeasure_gaussMeasure θ hθ0
  have hmeas : Measurable (fun u : ℝ ↦ θ * u) := measurable_const.mul measurable_id
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Iic]
  have hpre : (fun u : ℝ ↦ θ * u) ⁻¹' Iic x = Iic (x / θ) := by
    ext u
    simp only [mem_preimage, mem_Iic, le_div_iff₀' hθ0]
  rw [hpre]
  rcases lt_or_ge x 0 with hxneg | hx0
  · rw [gaussMeasure_Iic_of_neg hxneg,
      GenContFract.genGaussMeasure_Iic_of_neg (m : ℝ) (div_neg_of_neg_of_pos hxneg hθ0)]
  rcases le_or_gt θ x with hxge | hxlt
  · rw [gaussMeasure_Iic_of_le hθ0 hxge,
      GenContFract.genGaussMeasure_Iic_of_one_le hm_pos ((one_le_div hθ0).mpr hxge)]
  · have hx_icc : x ∈ Icc 0 θ := ⟨hx0, hxlt.le⟩
    have hu_icc : x / θ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hx0 hθ0.le, (div_le_one hθ0).mpr hxlt.le⟩
    rw [gaussMeasure_Iic_of_mem_Icc hθ0 hx_icc,
      GenContFract.genGaussMeasure_Iic hm_pos hu_icc, GenContFract.genGaussCDF_def]
    have hθ_ne : θ ≠ 0 := hθ0.ne'
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hsq : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm_ne]
    have h1 : (x / θ) / (m : ℝ) = θ * x := by
      calc (x / θ) / (m : ℝ) = x / (θ * (m : ℝ)) := div_div x θ (m : ℝ)
        _ = (x * θ) / ((m : ℝ) * θ ^ 2) := by field_simp
        _ = θ * x := by rw [hsq, div_one, mul_comm]
    rw [h1, ← hθm]

/-- The linear scaling `u ↦ θ * u` semiconjugates `GenContFract.genGaussMap (m : ℝ)` to
`ThetaExpansion.gaussMap θ` almost everywhere with respect to
`GenContFract.genGaussMeasure (m : ℝ)` whenever `0 < θ`, `0 < m`, and `θ ^ 2 = 1 / (m : ℝ)`. -/
theorem semiconj_mul_left_genGaussMap_ae {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    ((fun u : ℝ ↦ θ * u) ∘ GenContFract.genGaussMap (m : ℝ)) =ᵐ[
        GenContFract.genGaussMeasure (m : ℝ)]
      (gaussMap θ ∘ fun u : ℝ ↦ θ * u) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hcompl : GenContFract.genGaussMeasure (m : ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 :=
    GenContFract.genGaussMeasure_compl_Icc (m : ℝ)
  have hae_icc : ∀ᵐ u ∂GenContFract.genGaussMeasure (m : ℝ), u ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact hcompl
  filter_upwards [hae_icc] with u hu
  simp only [Function.comp_apply]
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp [GenContFract.genGaussMap_zero, gaussMap_zero]
  · have hθu_mem : θ * u ∈ Ioc 0 θ :=
      ⟨mul_pos hθ0 hu_pos, mul_le_of_le_one_right hθ0.le hu.2⟩
    rw [gaussMap_of_mem hθu_mem, GenContFract.genGaussMap_def, Int.fract]
    have hθ_ne : θ ≠ 0 := hθ0.ne'
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hsq : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm_ne]
    have hdiv : (m : ℝ) / u = 1 / (θ * (θ * u)) := by
      calc (m : ℝ) / u = (m : ℝ) * θ ^ 2 / (θ ^ 2 * u) := by field_simp
        _ = 1 / (θ * (θ * u)) := by rw [hsq]; ring
    rw [hdiv]
    field_simp

/-- The generalized Gauss map `ThetaExpansion.gaussMap θ` preserves the $\theta$-Gauss probability
measure `ThetaExpansion.gaussMeasure θ` whenever `0 < θ`, `0 < m`, and `θ ^ 2 = 1 / (m : ℝ)`. -/
theorem measurePreserving_gaussMap {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    MeasurePreserving (gaussMap θ) (gaussMeasure θ) (gaussMeasure θ) := by
  have hφ := measurePreserving_mul_left_gaussMeasure hθ0 hm0 hθm
  have hT := GenContFract.measurePreserving_genGaussMap (Nat.succ_le_of_lt hm0)
  have hsemi := semiconj_mul_left_genGaussMap_ae hθ0 hm0 hθm
  refine ⟨measurable_gaussMap θ, ?_⟩
  have hmap1 :
      Measure.map (gaussMap θ ∘ fun u : ℝ ↦ θ * u) (GenContFract.genGaussMeasure (m : ℝ)) =
        Measure.map (gaussMap θ) (gaussMeasure θ) := by
    rw [← Measure.map_map (measurable_gaussMap θ) hφ.measurable, hφ.map_eq]
  have hmap2 :
      Measure.map ((fun u : ℝ ↦ θ * u) ∘ GenContFract.genGaussMap (m : ℝ))
          (GenContFract.genGaussMeasure (m : ℝ)) =
        gaussMeasure θ := by
    rw [← Measure.map_map hφ.measurable hT.measurable, hT.map_eq, hφ.map_eq]
  rw [← hmap1, ← Measure.map_congr hsemi, hmap2]

/-- Every iterate `(ThetaExpansion.gaussMap θ)^[n]` preserves `ThetaExpansion.gaussMeasure θ`
whenever `0 < θ`, `0 < m`, and `θ ^ 2 = 1 / (m : ℝ)`. -/
theorem measurePreserving_iterate_gaussMap {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (n : ℕ) :
    MeasurePreserving ((gaussMap θ)^[n]) (gaussMeasure θ) (gaussMeasure θ) :=
  (measurePreserving_gaussMap hθ0 hm0 hθm).iterate n

private lemma ae_mul_left_iterate_genGaussMap {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (n : ℕ) :
    ∀ᵐ u ∂GenContFract.genGaussMeasure (m : ℝ),
      θ * (GenContFract.genGaussMap (m : ℝ))^[n] u = (gaussMap θ)^[n] (θ * u) := by
  have hT := GenContFract.measurePreserving_genGaussMap (Nat.succ_le_of_lt hm0)
  have hsemi := semiconj_mul_left_genGaussMap_ae hθ0 hm0 hθm
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ ↦ rfl
  | succ n ih =>
    have hstep : ∀ᵐ u ∂GenContFract.genGaussMeasure (m : ℝ),
        θ * GenContFract.genGaussMap (m : ℝ) ((GenContFract.genGaussMap (m : ℝ))^[n] u) =
          gaussMap θ (θ * (GenContFract.genGaussMap (m : ℝ))^[n] u) :=
      (hT.iterate n).quasiMeasurePreserving.ae hsemi
    filter_upwards [ih, hstep] with u hu hst
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hst, hu]

/-- The dynamical system `(ThetaExpansion.gaussMap θ, ThetaExpansion.gaussMeasure θ)` is strongly
mixing whenever `0 < θ`, `0 < m`, and `θ ^ 2 = 1 / (m : ℝ)`. -/
theorem isStronglyMixing_gaussMap {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    IsStronglyMixing (gaussMap θ) (gaussMeasure θ) := by
  have hφ := measurePreserving_mul_left_gaussMeasure hθ0 hm0 hθm
  have hmix := GenContFract.isStronglyMixing_genGaussMap (Nat.succ_le_of_lt hm0)
  have hS := measurePreserving_gaussMap hθ0 hm0 hθm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have : IsProbabilityMeasure (GenContFract.genGaussMeasure (m : ℝ)) :=
    GenContFract.isProbabilityMeasure_genGaussMeasure hm_pos
  have : IsProbabilityMeasure (gaussMeasure θ) := isProbabilityMeasure_gaussMeasure θ hθ0
  rw [isStronglyMixing_prob_iff]
  refine ⟨hS, fun A B hA hB ↦ ?_⟩
  have hlim := (isStronglyMixing_prob_iff.mp hmix).2 (hφ.measurable hA) (hφ.measurable hB)
  rw [hφ.measureReal_preimage hA.nullMeasurableSet,
    hφ.measureReal_preimage hB.nullMeasurableSet] at hlim
  refine hlim.congr fun n ↦ ?_
  have hpre :
      ((GenContFract.genGaussMap (m : ℝ))^[n] ⁻¹' ((fun u : ℝ ↦ θ * u) ⁻¹' A) ∩
          (fun u : ℝ ↦ θ * u) ⁻¹' B : Set ℝ) =ᵐ[GenContFract.genGaussMeasure (m : ℝ)]
        (fun u : ℝ ↦ θ * u) ⁻¹' ((gaussMap θ)^[n] ⁻¹' A ∩ B) := by
    filter_upwards [ae_mul_left_iterate_genGaussMap hθ0 hm0 hθm n] with u hu
    change (θ * (GenContFract.genGaussMap (m : ℝ))^[n] u ∈ A ∧ θ * u ∈ B) ↔
      ((gaussMap θ)^[n] (θ * u) ∈ A ∧ θ * u ∈ B)
    rw [hu]
  have hmeas_inter : MeasurableSet ((gaussMap θ)^[n] ⁻¹' A ∩ B) :=
    ((hS.iterate n).measurable hA).inter hB
  simp only [measureReal_def, measure_congr hpre,
    hφ.measure_preimage hmeas_inter.nullMeasurableSet]

/-- The dynamical system `(ThetaExpansion.gaussMap θ, ThetaExpansion.gaussMeasure θ)` is weakly
mixing whenever `0 < θ`, `0 < m`, and `θ ^ 2 = 1 / (m : ℝ)`. -/
theorem isWeaklyMixing_gaussMap {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    IsWeaklyMixing (gaussMap θ) (gaussMeasure θ) :=
  (isStronglyMixing_gaussMap hθ0 hm0 hθm).isWeaklyMixing

/-- The dynamical system `(ThetaExpansion.gaussMap θ, ThetaExpansion.gaussMeasure θ)` is ergodic
whenever `0 < θ`, `0 < m`, and `θ ^ 2 = 1 / (m : ℝ)`. -/
theorem ergodic_gaussMap {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    Ergodic (gaussMap θ) (gaussMeasure θ) :=
  (isStronglyMixing_gaussMap hθ0 hm0 hθm).ergodic

end ThetaExpansion

end
