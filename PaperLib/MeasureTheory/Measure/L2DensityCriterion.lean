/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import PaperLib.MeasureTheory.Measure.DensityEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# L² Density Criteria from Diagonal Energy and Additive Convolution

This module proves two general criteria for a probability measure on `ℝ` to be absolutely
continuous with respect to Lebesgue measure with a square-integrable Radon–Nikodym density:

1. **Diagonal energy criterion (`MeasureTheory.ac_and_memLp_two_of_liminf_diagonal_lt_top`)**:
   if a compactly supported Borel probability measure `μ` on `ℝ` satisfies
   `liminf_{n → ∞} (2 r_n)⁻¹ (μ × μ){(x, y) | |x - y| < 2 r_n} < ∞` along some sequence
   `r_n > 0` with `r_n → 0`, then `μ ≪ volume` and its Radon–Nikodym density belongs to
   `L²(volume)`. The proof smooths `μ` with boxcar kernels of radius `r_n`, bounds the
   `L²` energy of the smoothed densities via Tonelli's theorem, passes to the limit in the
   Legendre–Fenchel dual characterization of `Measure.sqDensityEnergy` on a compact interval
   containing the support of `μ`, and extends the resulting density by zero.
2. **Additive convolution preservation (`MeasureTheory.map_add_ac_and_memLp_two_of_left`)**:
   if `μ₁` and `μ₂` are Borel probability measures on `ℝ` such that `μ₁ ≪ volume` with
   `L²` density, then the additive convolution `(μ₁.prod μ₂).map (fun p ↦ p.1 + p.2)` is also
   absolutely continuous with respect to `volume` with an `L²` Radon–Nikodym density.

All results are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.ac_and_memLp_two_of_liminf_diagonal_lt_top`: diagonal-energy criterion for
  absolute continuity and $L^2(\mathbb{R})$ Radon--Nikodym density of a compactly supported
  probability measure on `ℝ`.
* `MeasureTheory.map_add_ac_and_memLp_two_of_left`: preservation of absolute continuity and
  $L^2(\mathbb{R})$ Radon--Nikodym density under additive convolution with any probability measure
  on `ℝ`.

## References

* Delia Coculescu, Médéric Motte, Huyên Pham, *Opinion dynamics in communities with major
  influencers and implicit social influence via mean-field approximation*, arXiv:2306.16553
  (2023) (source licensed under CC0 1.0).
-/

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

public section

noncomputable section

/-! ### Private helpers for the diagonal energy criterion -/

private def extendZero (K : Set ℝ) {α : Type*} [Zero α] (g : ↥K → α) (x : ℝ) : α :=
  @dite _ (x ∈ K) (Classical.propDecidable _) (fun hx ↦ g ⟨x, hx⟩) (fun _ ↦ 0)

private lemma extendZero_of_mem {K : Set ℝ} {α : Type*} [Zero α] {g : ↥K → α}
    {x : ℝ} (hx : x ∈ K) : extendZero K g x = g ⟨x, hx⟩ := by
  simp [extendZero, hx]

private lemma extendZero_of_notMem {K : Set ℝ} {α : Type*} [Zero α] {g : ↥K → α}
    {x : ℝ} (hx : x ∉ K) : extendZero K g x = 0 := by
  simp [extendZero, hx]

private lemma measurable_extendZero {K : Set ℝ} (hK : MeasurableSet K) {α : Type*}
    [MeasurableSpace α] [Zero α] {g : ↥K → α} (hg : Measurable g) :
    Measurable (extendZero K g) := by
  refine measurable_of_restrict_of_restrict_compl hK ?_ ?_
  · convert hg using 1
    ext ⟨x, hx⟩
    exact extendZero_of_mem hx
  · convert measurable_const (a := (0 : α)) using 1
    ext ⟨x, hx⟩
    exact extendZero_of_notMem hx

private lemma measurable_boxcarCount (μ : Measure ℝ) [IsFiniteMeasure μ] (δ : ℝ) :
    Measurable (fun x : ℝ ↦ μ {y : ℝ | |x - y| < δ}) := by
  have hs : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| < δ} :=
    (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      ({q : ℝ × ℝ | |q.1 - q.2| < δ}.indicator (1 : ℝ × ℝ → ℝ≥0∞)) p) :=
    measurable_const.indicator hs
  have heq : (fun x : ℝ ↦ μ {y : ℝ | |x - y| < δ}) =
      fun x : ℝ ↦ ∫⁻ y,
        ({q : ℝ × ℝ | |q.1 - q.2| < δ}.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (x, y) ∂μ := by
    ext x
    have hsx : MeasurableSet {y : ℝ | |x - y| < δ} :=
      (isOpen_lt (continuous_const.sub continuous_id).abs continuous_const).measurableSet
    rw [← lintegral_indicator_one hsx]
    refine lintegral_congr fun y ↦ ?_
    by_cases h : |x - y| < δ <;> simp [h]
  rw [heq]
  exact hmeas.lintegral_prod_right'

private lemma lintegral_boxcar_sq_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ x : ℝ, ((ENNReal.ofReal (2 * δ))⁻¹ * μ {y : ℝ | |x - y| < δ}) ^ 2 ∂volume ≤
      ENNReal.ofReal (1 / (2 * δ)) * (μ.prod μ) {p : ℝ × ℝ | |p.1 - p.2| < 2 * δ} := by
  set c : ℝ≥0∞ := (ENNReal.ofReal (2 * δ))⁻¹
  set E : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| < δ}
  have hE : MeasurableSet E :=
    (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet
  have h2δ : 0 < 2 * δ := by linarith
  have hc_pos : ENNReal.ofReal (2 * δ) ≠ 0 := (ENNReal.ofReal_pos.mpr h2δ).ne'
  have hc_top : ENNReal.ofReal (2 * δ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrew : ∀ x : ℝ, (c * μ {y : ℝ | |x - y| < δ}) ^ 2 =
      c ^ 2 * ∫⁻ p : ℝ × ℝ, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, p.1) *
        E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, p.2) ∂(μ.prod μ) := by
    intro x
    rw [mul_pow]
    congr 1
    have hslice : μ {y : ℝ | |x - y| < δ} =
        ∫⁻ y, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) ∂μ := by
      have hsx : MeasurableSet {y : ℝ | |x - y| < δ} :=
        (isOpen_lt (continuous_const.sub continuous_id).abs continuous_const).measurableSet
      rw [← lintegral_indicator_one hsx]
      refine lintegral_congr fun y ↦ ?_
      by_cases h : |x - y| < δ <;> simp [E, h]
    rw [sq, hslice]
    have h1 : Measurable (fun y : ℝ ↦ E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) :=
      (measurable_const.indicator hE).comp (measurable_const.prodMk measurable_id)
    have hprod : Measurable (fun p : ℝ × ℝ ↦
        E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, p.1) *
        E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, p.2)) :=
      (h1.comp measurable_fst).mul (h1.comp measurable_snd)
    rw [lintegral_prod _ hprod.aemeasurable]
    have hpull : ∀ y : ℝ, ∫⁻ z : ℝ, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) *
          E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, z) ∂μ =
        E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) *
          ∫⁻ z : ℝ, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, z) ∂μ := fun y ↦
      lintegral_const_mul _ h1
    simp_rw [hpull]
    rw [lintegral_mul_const _ h1]
  simp_rw [hrew]
  have hjoint : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
      E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1, q.2.1) *
      E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1, q.2.2)) := by
    have h1 : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ (q.1, q.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h2 : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ (q.1, q.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact ((measurable_const.indicator hE).comp h1).mul ((measurable_const.indicator hE).comp h2)
  rw [lintegral_const_mul _ hjoint.lintegral_prod_right',
    lintegral_lintegral_swap hjoint.aemeasurable]
  set D2 : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1 - q.2| < 2 * δ}
  have hinner : ∀ p : ℝ × ℝ,
      ∫⁻ x : ℝ, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, p.1) *
          E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, p.2) ∂volume ≤
        D2.indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) p := by
    intro p
    have hms : MeasurableSet {x : ℝ | |x - p.1| < δ ∧ |x - p.2| < δ} :=
      ((isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).inter
        (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const)).measurableSet
    have hset : ∫⁻ x : ℝ, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, p.1) *
          E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, p.2) ∂volume =
        volume {x : ℝ | |x - p.1| < δ ∧ |x - p.2| < δ} := by
      rw [← lintegral_indicator_one hms]
      refine lintegral_congr fun x ↦ ?_
      by_cases h1 : |x - p.1| < δ <;> by_cases h2 : |x - p.2| < δ <;> simp [E, h1, h2]
    rw [hset]
    by_cases hp : p ∈ D2
    · rw [Set.indicator_of_mem hp]
      have hsub : {x : ℝ | |x - p.1| < δ ∧ |x - p.2| < δ} ⊆ Set.Ioo (p.1 - δ) (p.1 + δ) := by
        intro x hx
        have h1 := abs_sub_lt_iff.mp hx.1
        exact ⟨by linarith, by linarith⟩
      calc volume {x : ℝ | |x - p.1| < δ ∧ |x - p.2| < δ}
          ≤ volume (Set.Ioo (p.1 - δ) (p.1 + δ)) := measure_mono hsub
        _ = ENNReal.ofReal ((p.1 + δ) - (p.1 - δ)) := Real.volume_Ioo
        _ = ENNReal.ofReal (2 * δ) := by ring_nf
    · rw [Set.indicator_of_notMem hp]
      have hge : 2 * δ ≤ |p.1 - p.2| := not_lt.mp hp
      have hempty : {x : ℝ | |x - p.1| < δ ∧ |x - p.2| < δ} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        have htri : |p.1 - p.2| ≤ |x - p.1| + |x - p.2| := by
          have := abs_sub_le p.1 x p.2
          rw [abs_sub_comm p.1 x] at this
          exact this
        linarith
      rw [hempty, measure_empty]
  have hdiag : MeasurableSet D2 :=
    (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet
  calc c ^ 2 * ∫⁻ p : ℝ × ℝ, ∫⁻ x : ℝ, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, p.1) *
          E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, p.2) ∂volume ∂(μ.prod μ)
      ≤ c ^ 2 * ∫⁻ p : ℝ × ℝ, D2.indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) p ∂(μ.prod μ) := by
        gcongr with p
        exact hinner p
    _ = c ^ 2 * (ENNReal.ofReal (2 * δ) * (μ.prod μ) D2) := by
        rw [lintegral_indicator_const hdiag]
    _ = (c ^ 2 * ENNReal.ofReal (2 * δ)) * (μ.prod μ) D2 := by
        rw [mul_assoc]
    _ = ENNReal.ofReal (1 / (2 * δ)) * (μ.prod μ) D2 := by
        congr 1
        rw [sq, mul_assoc, ENNReal.inv_mul_cancel hc_pos hc_top, mul_one, one_div,
          ENNReal.ofReal_inv_of_pos h2δ]

private lemma map_comap_subtype {K : Set ℝ} (hK : MeasurableSet K) (m : Measure ℝ) :
    (m.comap (Subtype.val : ↥K → ℝ)).map Subtype.val = m.restrict K := by
  have hme : MeasurableEmbedding (Subtype.val : ↥K → ℝ) :=
    MeasurableEmbedding.subtypeVal hK
  ext s hs
  rw [Measure.map_apply hme.measurable hs,
    Measure.comap_apply Subtype.val Subtype.val_injective hme.measurableSet_image' _
      (hme.measurable hs),
    Subtype.image_preimage_coe, Measure.restrict_apply hs, Set.inter_comm]

private lemma tendsto_integral_boxcar {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0)
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_tendsto : Tendsto r atTop (𝓝 0))
    (φ : C(↥(Set.Icc (-R - 1) (R + 1)), ℝ)) :
    let K : Set ℝ := Set.Icc (-R - 1) (R + 1)
    Tendsto (fun n ↦ ∫ x in K, extendZero K φ x *
        ((ENNReal.ofReal (2 * r n))⁻¹ * μ {y : ℝ | |x - y| < r n}).toReal ∂volume)
      atTop (𝓝 (∫ y, extendZero K φ y ∂μ)) := by
  intro K
  set φe : ℝ → ℝ := extendZero K φ
  have hK : MeasurableSet K := measurableSet_Icc
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp isCompact_Icc
  have hφe_meas : Measurable φe := measurable_extendZero hK φ.continuous.measurable
  have hK_nonempty : Nonempty ↥K := ⟨⟨0, by simp [K]; constructor <;> linarith⟩⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |φe x| ≤ M := by
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      φ.continuous.abs.continuousOn
    refine ⟨|φ x₀|, abs_nonneg _, fun x ↦ ?_⟩
    by_cases hx : x ∈ K
    · simp only [φe, extendZero_of_mem hx]
      exact hx₀ (mem_univ (⟨x, hx⟩ : ↥K))
    · simp only [φe, extendZero_of_notMem hx, abs_zero]
      exact abs_nonneg _
  have hφe_int_μ : Integrable φe μ :=
    Integrable.of_bound hφe_meas.aestronglyMeasurable M (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using hM.2 x)
  have huc : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous φ.continuous
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr_tendsto (min 1 η) (lt_min zero_lt_one hη)
  refine ⟨N, fun n hn ↦ ?_⟩
  set δ := r n
  have hδ : 0 < δ := hr_pos n
  have hδ_lt : δ < min 1 η := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos hδ] at this
  have hδ1 : δ < 1 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδη : δ < η := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  have h2δ : 0 < 2 * δ := by linarith
  set E : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| < δ}
  have hE : MeasurableSet E :=
    (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet
  have hf_eq : ∀ x : ℝ,
      ((ENNReal.ofReal (2 * δ))⁻¹ * μ {y : ℝ | |x - y| < δ}).toReal =
        (2 * δ)⁻¹ * ∫ y, E.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂μ := by
    intro x
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal h2δ.le]
    congr 1
    have hsx : MeasurableSet {y : ℝ | |x - y| < δ} :=
      (isOpen_lt (continuous_const.sub continuous_id).abs continuous_const).measurableSet
    rw [← Measure.real_def, ← integral_indicator_one hsx]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases h : |x - y| < δ <;> simp [E, h]
  have hvolK : volume K < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hvolK]⟩
  have hprod_int : Integrable (Function.uncurry fun x y : ℝ ↦
      φe x * E.indicator (1 : ℝ × ℝ → ℝ) (x, y)) ((volume.restrict K).prod μ) := by
    refine Integrable.of_bound ?_ M (ae_of_all _ fun p ↦ ?_)
    · exact ((hφe_meas.comp measurable_fst).mul
        (measurable_const.indicator hE)).aestronglyMeasurable
    · simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
      by_cases hp : p ∈ E
      · simp [hp, hM.2 p.1]
      · simp [hp, hM.1]
  have hfub : ∫ x in K, φe x *
        ((ENNReal.ofReal (2 * δ))⁻¹ * μ {y : ℝ | |x - y| < δ}).toReal ∂volume =
      ∫ y, (2 * δ)⁻¹ *
        ∫ x in K, φe x * E.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂volume ∂μ := by
    simp_rw [hf_eq]
    have h1 : (fun x ↦ φe x * ((2 * δ)⁻¹ * ∫ y, E.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂μ)) =
        fun x ↦ (2 * δ)⁻¹ * ∫ y, φe x * E.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂μ := by
      ext x; rw [integral_const_mul]; ring
    rw [h1, integral_const_mul, integral_integral_swap hprod_int, ← integral_const_mul]
  rw [hfub, Real.dist_eq]
  have hA_int : Integrable (fun y ↦ (2 * δ)⁻¹ *
      ∫ x in K, φe x * E.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂volume) μ :=
    (hprod_int.integral_prod_right).const_mul _
  rw [← integral_sub hA_int hφe_int_μ]
  have hae : ∀ᵐ y ∂μ, ‖(2 * δ)⁻¹ *
      (∫ x in K, φe x * E.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂volume) - φe y‖ ≤ ε / 2 := by
    have hmem : ∀ᵐ y ∂μ, y ∈ Set.Icc (-R) R := ae_iff.mpr hsupp
    filter_upwards [hmem] with y hy
    have hyK : y ∈ K := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsub : Set.Ioo (y - δ) (y + δ) ⊆ K := by
      intro x hx
      exact ⟨by linarith [hy.1, hx.1, hδ1], by linarith [hy.2, hx.2, hδ1]⟩
    have hset_eq : ∫ x in K, φe x * E.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂volume =
        ∫ x in Set.Ioo (y - δ) (y + δ), φe x ∂volume := by
      rw [← integral_indicator hK, ← integral_indicator measurableSet_Ioo]
      congr 1 with x
      by_cases hx : x ∈ Set.Ioo (y - δ) (y + δ)
      · have hxK : x ∈ K := hsub hx
        have hxy : (x, y) ∈ E := by
          change |x - y| < δ
          rw [abs_sub_lt_iff]
          exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
        simp [hx, hxK, hxy]
      · have hxy : (x, y) ∉ E := by
          intro h
          change |x - y| < δ at h
          have h' := abs_sub_lt_iff.mp h
          exact hx ⟨by linarith [h'.2], by linarith [h'.1]⟩
        by_cases hxK : x ∈ K <;> simp [hx, hxK, hxy]
    rw [hset_eq]
    have hvol_Ioo : (volume (Set.Ioo (y - δ) (y + δ))).toReal = 2 * δ := by
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    have hconst : (2 * δ)⁻¹ * ∫ _ in Set.Ioo (y - δ) (y + δ), φe y ∂volume = φe y := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_Ioo, ← mul_assoc,
        inv_mul_cancel₀ h2δ.ne', one_mul]
    have hφe_int_Ioo : IntegrableOn φe (Set.Ioo (y - δ) (y + δ)) volume := by
      refine Integrable.of_bound hφe_meas.aestronglyMeasurable M (ae_of_all _ fun x ↦ ?_)
      simpa [Real.norm_eq_abs] using hM.2 x
    have hconst_int_Ioo : IntegrableOn (fun _ ↦ φe y) (Set.Ioo (y - δ) (y + δ)) volume := by
      refine integrableOn_const ?_
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    rw [← hconst, ← mul_sub, ← integral_sub hφe_int_Ioo hconst_int_Ioo, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr h2δ)]
    have hbound : ‖∫ x in Set.Ioo (y - δ) (y + δ), (φe x - φe y) ∂volume‖ ≤
        (ε / 2) * (volume (Set.Ioo (y - δ) (y + δ))).toReal := by
      refine norm_setIntegral_le_of_norm_le_const
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) ?_
      intro x hx
      have hxK : x ∈ K := hsub hx
      simp only [φe, extendZero_of_mem hxK, extendZero_of_mem hyK, Real.norm_eq_abs]
      have hdist : dist (⟨x, hxK⟩ : ↥K) ⟨y, hyK⟩ < η := by
        change dist x y < η
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hx.2, hδη], by linarith [hx.1, hδη]⟩
      simpa [Real.dist_eq] using (hη_uc hdist).le
    rw [Real.norm_eq_abs] at hbound
    calc (2 * δ)⁻¹ * |∫ x in Set.Ioo (y - δ) (y + δ), (φe x - φe y) ∂volume|
        ≤ (2 * δ)⁻¹ * ((ε / 2) * (volume (Set.Ioo (y - δ) (y + δ))).toReal) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr h2δ.le)
      _ = ε / 2 := by rw [hvol_Ioo]; field_simp [h2δ.ne']
  have hle : ‖∫ y, ((2 * δ)⁻¹ *
      ∫ x in K, φe x * E.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂volume - φe y) ∂μ‖ ≤ ε / 2 := by
    calc ‖∫ y, ((2 * δ)⁻¹ *
            ∫ x in K, φe x * E.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂volume - φe y) ∂μ‖
        ≤ ∫ y, ‖(2 * δ)⁻¹ *
            ∫ x in K, φe x * E.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂volume - φe y‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, (ε / 2) ∂μ :=
          integral_mono_ae (hA_int.sub hφe_int_μ).norm (integrable_const _) hae
      _ = ε / 2 := by simp
  rw [Real.norm_eq_abs] at hle
  linarith

/-! ### Main Theorem 1: Diagonal energy criterion -/

/-- If a compactly supported Borel probability measure `μ` on `ℝ` has finite lower limit
`liminf_{n → ∞} (2 r_n)⁻¹ (μ × μ){(x, y) | |x - y| < 2 r_n} < ∞` along a sequence `r_n > 0`
tending to `0`, then `μ` is absolutely continuous with respect to Lebesgue measure and its
Radon–Nikodym density belongs to `L²(volume)`. -/
theorem ac_and_memLp_two_of_liminf_diagonal_lt_top
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0)
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_tendsto : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfin : Filter.liminf
      (fun n ↦ ENNReal.ofReal (1 / (2 * r n)) *
        (μ.prod μ) {p : ℝ × ℝ | |p.1 - p.2| < 2 * r n}) Filter.atTop < ⊤) :
    μ ≪ volume ∧ MemLp (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal) 2 volume := by
  set K : Set ℝ := Set.Icc (-R - 1) (R + 1)
  have hK : MeasurableSet K := measurableSet_Icc
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp isCompact_Icc
  set μK : Measure ↥K := Measure.comap Subtype.val μ
  set νK : Measure ↥K := Measure.comap Subtype.val volume
  have hme : MeasurableEmbedding (Subtype.val : ↥K → ℝ) :=
    MeasurableEmbedding.subtypeVal hK
  have hμK_map : μK.map Subtype.val = μ := by
    rw [map_comap_subtype hK]
    have hKc_sub : Kᶜ ⊆ (Set.Icc (-R) R)ᶜ := fun x hx hmem ↦
      hx ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hKc : μ Kᶜ = 0 := measure_mono_null hKc_sub hsupp
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hKc)
  have hνK_map : νK.map Subtype.val = volume.restrict K :=
    map_comap_subtype hK volume
  have hμK_univ : μK Set.univ = μ K := by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective hme.measurableSet_image' _
      MeasurableSet.univ, Subtype.coe_image_univ]
  have hνK_univ : νK Set.univ = volume K := by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective hme.measurableSet_image' _
      MeasurableSet.univ, Subtype.coe_image_univ]
  have : IsFiniteMeasure μK :=
    ⟨by rw [hμK_univ]; exact (measure_mono (subset_univ K)).trans_lt (by simp)⟩
  have : IsFiniteMeasure νK :=
    ⟨by rw [hνK_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simp [K, Real.volume_Icc]⟩
  have hE_le : μK.sqDensityEnergy νK ≤ Filter.liminf
      (fun n ↦ ENNReal.ofReal (1 / (2 * r n)) *
        (μ.prod μ) {p : ℝ × ℝ | |p.1 - p.2| < 2 * r n}) Filter.atTop := by
    rw [Measure.sqDensityEnergy_eq_iSup_continuousMap]
    refine iSup_le fun φ ↦ ?_
    set φe : ℝ → ℝ := extendZero K φ
    have hφe_meas : Measurable φe := measurable_extendZero hK φ.continuous.measurable
    have hInt_μ : ∫ x : ↥K, φ x ∂μK = ∫ y : ℝ, φe y ∂μ := by
      rw [← hμK_map, integral_map hme.measurable.aemeasurable hφe_meas.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun ⟨x, hx⟩ ↦ ?_)
      exact (extendZero_of_mem hx).symm
    have hInt_ν : ∫ x : ↥K, (φ x) ^ 2 ∂νK = ∫ x in K, (φe x) ^ 2 ∂volume := by
      rw [← hνK_map, integral_map hme.measurable.aemeasurable
        (hφe_meas.pow_const 2).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun ⟨x, hx⟩ ↦ ?_)
      simp only [φe, extendZero_of_mem hx]
    have hstep : ∀ n : ℕ,
        ENNReal.ofReal (2 * (∫ x in K, φe x *
            ((ENNReal.ofReal (2 * r n))⁻¹ * μ {y : ℝ | |x - y| < r n}).toReal ∂volume) -
          ∫ x in K, (φe x) ^ 2 ∂volume) ≤
        ENNReal.ofReal (1 / (2 * r n)) * (μ.prod μ) {p : ℝ × ℝ | |p.1 - p.2| < 2 * r n} := by
      intro n
      set δ := r n
      have hδ : 0 < δ := hr_pos n
      have h2δ : 0 < 2 * δ := by linarith
      set F : ℝ → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal (2 * δ))⁻¹ * μ {y : ℝ | |x - y| < δ}
      set f : ℝ → ℝ := fun x ↦ (F x).toReal
      have hF_meas : Measurable F := (measurable_boxcarCount μ δ).const_mul _
      have hf_meas : Measurable f := hF_meas.ennreal_toReal
      have hF_lt_top : ∀ x : ℝ, F x < ⊤ := fun x ↦
        ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr h2δ))
          (measure_lt_top μ _)
      have hf_bound : ∀ x : ℝ, ‖f x‖ ≤ (2 * δ)⁻¹ := by
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        calc (F x).toReal ≤ ((ENNReal.ofReal (2 * δ))⁻¹ * 1).toReal := by
              refine ENNReal.toReal_mono (ENNReal.mul_ne_top
                (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h2δ).ne')
                ENNReal.one_ne_top) ?_
              dsimp only [F]
              gcongr
              exact (measure_mono (subset_univ _)).trans_eq measure_univ
          _ = (2 * δ)⁻¹ := by
              rw [mul_one, ENNReal.toReal_inv, ENNReal.toReal_ofReal h2δ.le]
      have hK_nonempty : Nonempty ↥K := ⟨⟨0, by simp [K]; constructor <;> linarith⟩⟩
      obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |φe x| ≤ M := by
        obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
          φ.continuous.abs.continuousOn
        refine ⟨|φ x₀|, abs_nonneg _, fun x ↦ ?_⟩
        by_cases hx : x ∈ K
        · simp only [φe, extendZero_of_mem hx]
          exact hx₀ (mem_univ (⟨x, hx⟩ : ↥K))
        · simp only [φe, extendZero_of_notMem hx, abs_zero]
          exact abs_nonneg _
      have hInt_prod : Integrable (fun x ↦ φe x * f x) (volume.restrict K) := by
        refine Integrable.of_bound (hφe_meas.mul hf_meas).aestronglyMeasurable
          (M * (2 * δ)⁻¹) (ae_of_all _ fun x ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hM.2 x) (hf_bound x) (norm_nonneg _) hM.1
      have hInt_φ2 : Integrable (fun x ↦ (φe x) ^ 2) (volume.restrict K) := by
        refine Integrable.of_bound (hφe_meas.pow_const 2).aestronglyMeasurable
          (M ^ 2) (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM.2 x) 2
      have hInt_f2 : Integrable (fun x ↦ (f x) ^ 2) (volume.restrict K) := by
        refine Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable
          (((2 * δ)⁻¹) ^ 2) (ae_of_all _ fun x ↦ ?_)
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hf_bound x) 2
      have hpt : ∀ x : ℝ, 2 * (φe x * f x) - (φe x) ^ 2 ≤ (f x) ^ 2 := fun x ↦ by
        nlinarith [sq_nonneg (f x - φe x)]
      have hint_le : 2 * (∫ x in K, φe x * f x ∂volume) - ∫ x in K, (φe x) ^ 2 ∂volume ≤
          ∫ x in K, (f x) ^ 2 ∂volume := by
        rw [← integral_const_mul, ← integral_sub (hInt_prod.const_mul 2) hInt_φ2]
        exact integral_mono ((hInt_prod.const_mul 2).sub hInt_φ2) hInt_f2 hpt
      calc ENNReal.ofReal (2 * (∫ x in K, φe x * f x ∂volume) -
              ∫ x in K, (φe x) ^ 2 ∂volume)
          ≤ ENNReal.ofReal (∫ x in K, (f x) ^ 2 ∂volume) := ENNReal.ofReal_le_ofReal hint_le
        _ = ∫⁻ x in K, ENNReal.ofReal ((f x) ^ 2) ∂volume := by
            rw [ofReal_integral_eq_lintegral_ofReal hInt_f2 (ae_of_all _ fun x ↦ sq_nonneg _)]
        _ = ∫⁻ x in K, (F x) ^ 2 ∂volume := by
            refine setLIntegral_congr_fun hK fun x _ ↦ ?_
            rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (hF_lt_top x).ne]
        _ ≤ ∫⁻ x : ℝ, (F x) ^ 2 ∂volume := setLIntegral_le_lintegral K _
        _ ≤ ENNReal.ofReal (1 / (2 * δ)) * (μ.prod μ) {p : ℝ × ℝ | |p.1 - p.2| < 2 * δ} :=
            lintegral_boxcar_sq_le μ hδ
    have htend : Tendsto (fun n ↦ ENNReal.ofReal (2 * (∫ x in K, φe x *
            ((ENNReal.ofReal (2 * r n))⁻¹ * μ {y : ℝ | |x - y| < r n}).toReal ∂volume) -
          ∫ x in K, (φe x) ^ 2 ∂volume))
        atTop (𝓝 (ENNReal.ofReal (2 * ∫ x : ↥K, φ x ∂μK - ∫ x : ↥K, (φ x) ^ 2 ∂νK))) := by
      rw [hInt_μ, hInt_ν]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      exact ((tendsto_integral_boxcar hR hsupp hr_pos hr_tendsto φ).const_mul 2).sub_const _
    rw [← htend.liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall hstep)
  have hE_lt : μK.sqDensityEnergy νK < ⊤ := lt_of_le_of_lt hE_le hfin
  have hacK : μK ≪ νK := Measure.absolutelyContinuous_of_sqDensityEnergy_lt_top hE_lt
  have hLpK : MemLp (fun x : ↥K ↦ (μK.rnDeriv νK x).toReal) 2 νK :=
    Measure.memLp_toReal_rnDeriv_of_sqDensityEnergy_lt_top hE_lt
  set D : ℝ → ℝ≥0∞ := extendZero K (μK.rnDeriv νK)
  have hD_meas : Measurable D := measurable_extendZero hK (Measure.measurable_rnDeriv μK νK)
  have hμ_eq : μ = volume.withDensity D := by
    ext s hs
    rw [← hμK_map, Measure.map_apply hme.measurable hs,
      ← Measure.withDensity_rnDeriv_eq μK νK hacK,
      withDensity_apply _ (hme.measurable hs),
      ← lintegral_indicator (hme.measurable hs)]
    have hcomp : ∀ x : ↥K, (Subtype.val ⁻¹' s).indicator (μK.rnDeriv νK) x =
        (s.indicator D) (x : ℝ) := by
      intro ⟨x, hx⟩
      by_cases hxs : x ∈ s <;> simp [D, extendZero_of_mem hx, hxs]
    simp_rw [hcomp]
    rw [← lintegral_map (hD_meas.indicator hs) hme.measurable, hνK_map,
      ← lintegral_indicator hK]
    have hind : K.indicator (s.indicator D) = s.indicator D := by
      ext x
      by_cases hxK : x ∈ K
      · simp [hxK]
      · by_cases hxs : x ∈ s <;> simp [D, extendZero_of_notMem hxK, hxs]
    rw [hind, lintegral_indicator hs, withDensity_apply _ hs]
  have hac : μ ≪ volume := hμ_eq ▸ withDensity_absolutelyContinuous volume D
  have hrn : μ.rnDeriv volume =ᵐ[volume] D := by
    rw [hμ_eq]
    exact Measure.rnDeriv_withDensity volume hD_meas
  have hLpD : MemLp (fun x : ℝ ↦ (D x).toReal) 2 volume := by
    have heLp : eLpNorm (fun x : ℝ ↦ (D x).toReal) 2 volume =
        eLpNorm (fun x : ↥K ↦ (μK.rnDeriv νK x).toReal) 2 νK := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
            hD_meas.ennreal_toReal.aestronglyMeasurable,
        eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hLpK.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
      congr 1
      have hzero : ∫⁻ x : ℝ, ‖(D x).toReal‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume =
          ∫⁻ x in K, ‖(D x).toReal‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume := by
        rw [← lintegral_indicator hK]
        refine lintegral_congr fun x ↦ ?_
        by_cases hxK : x ∈ K
        · simp [hxK]
        · simp [D, extendZero_of_notMem hxK, hxK]
      rw [hzero, ← hνK_map, lintegral_map (by fun_prop) hme.measurable]
      refine lintegral_congr fun ⟨x, hx⟩ ↦ ?_
      simp [D, extendZero_of_mem hx]
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
    rw [heLp]
    exact hLpK.eLpNorm_lt_top
  refine ⟨hac, hLpD.ae_eq ?_⟩
  filter_upwards [hrn] with x hx
  exact congrArg ENNReal.toReal hx.symm

/-! ### Main Theorem 2: Additive convolution preserves L² density -/

/-- If `μ₁` and `μ₂` are Borel probability measures on `ℝ` and `μ₁` is absolutely continuous with
respect to Lebesgue measure with a square-integrable Radon–Nikodym density, then the additive
convolution `(μ₁.prod μ₂).map (fun p ↦ p.1 + p.2)` is also absolutely continuous with respect to
Lebesgue measure with a square-integrable Radon–Nikodym density. -/
theorem map_add_ac_and_memLp_two_of_left
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hac : μ₁ ≪ volume)
    (hLp : MemLp (fun x : ℝ ↦ (μ₁.rnDeriv volume x).toReal) 2 volume) :
    (μ₁.prod μ₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2) ≪ volume ∧
      MemLp (fun x : ℝ ↦
        (((μ₁.prod μ₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2)).rnDeriv volume x).toReal) 2 volume := by
  set f : ℝ → ℝ≥0∞ := μ₁.rnDeriv volume
  have hf_meas : Measurable f := Measure.measurable_rnDeriv μ₁ volume
  have hf_dens : volume.withDensity f = μ₁ := Measure.withDensity_rnDeriv_eq μ₁ volume hac
  set H : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y, f (x - y) ∂μ₂
  have hf_sub_meas : Measurable (fun p : ℝ × ℝ ↦ f (p.1 - p.2)) :=
    hf_meas.comp (measurable_fst.sub measurable_snd)
  have hH_meas : Measurable H := hf_sub_meas.lintegral_prod_right'
  have hconv : (μ₁.prod μ₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2) = volume.withDensity H := by
    ext s hs
    have hadd_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
    rw [Measure.map_apply hadd_meas hs, ← lintegral_indicator_one (hadd_meas hs)]
    have hind : ∫⁻ p : ℝ × ℝ, ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s).indicator 1 p ∂(μ₁.prod μ₂) =
        ∫⁻ p : ℝ × ℝ, s.indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2) ∂(μ₁.prod μ₂) := by
      refine lintegral_congr fun p ↦ ?_
      by_cases hp : p.1 + p.2 ∈ s <;> simp [hp]
    have hmeas_ind : Measurable (fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2)) :=
      (measurable_const.indicator hs).comp hadd_meas
    rw [hind, lintegral_prod_symm _ hmeas_ind.aemeasurable]
    have hinner : ∀ y : ℝ, ∫⁻ x, s.indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂μ₁ =
        ∫⁻ z, f (z - y) * s.indicator (1 : ℝ → ℝ≥0∞) z ∂volume := by
      intro y
      have hmeas_shift : Measurable (fun x : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (x + y)) :=
        (measurable_const.indicator hs).comp (measurable_id.add measurable_const)
      rw [← hf_dens, lintegral_withDensity_eq_lintegral_mul volume hf_meas hmeas_shift]
      have hshift := lintegral_sub_right_eq_self (μ := volume)
        (fun x ↦ f x * s.indicator (1 : ℝ → ℝ≥0∞) (x + y)) y
      simpa [sub_add_cancel] using hshift.symm
    simp_rw [hinner]
    have hswap_meas : Measurable (fun p : ℝ × ℝ ↦
        f (p.2 - p.1) * s.indicator (1 : ℝ → ℝ≥0∞) p.2) :=
      (hf_meas.comp (measurable_snd.sub measurable_fst)).mul
        ((measurable_const.indicator hs).comp measurable_snd)
    rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
    have hpull : ∀ z : ℝ, ∫⁻ y, f (z - y) * s.indicator (1 : ℝ → ℝ≥0∞) z ∂μ₂ =
        s.indicator H z := by
      intro z
      have hmeas_sub : Measurable (fun y : ℝ ↦ f (z - y)) :=
        hf_meas.comp (measurable_const.sub measurable_id)
      rw [lintegral_mul_const _ hmeas_sub]
      by_cases hz : z ∈ s <;> simp [H, hz]
    simp_rw [hpull]
    rw [lintegral_indicator hs, withDensity_apply _ hs]
  have hac_conv : (μ₁.prod μ₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2) ≪ volume :=
    hconv ▸ withDensity_absolutelyContinuous volume H
  have hrn_conv : ((μ₁.prod μ₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2)).rnDeriv volume =ᵐ[volume] H := by
    rw [hconv]
    exact Measure.rnDeriv_withDensity volume hH_meas
  have hf_sq_lt : ∫⁻ x, (f x) ^ 2 ∂volume < ⊤ := by
    have hLp_lt := hLp.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hLp.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm] at hLp_lt
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2] at hLp_lt
    have hpow_lt : ∫⁻ x, ‖(f x).toReal‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
      by_contra h
      rw [not_lt, top_le_iff] at h
      rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at hLp_lt
      exact lt_irrefl ⊤ hLp_lt
    have hae : (fun x ↦ (f x) ^ 2) =ᵐ[volume] fun x ↦ ‖(f x).toReal‖ₑ ^ (2 : ℝ) := by
      filter_upwards [Measure.rnDeriv_lt_top μ₁ volume] with x hx
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne,
        ← ENNReal.rpow_natCast]
      norm_cast
    rwa [lintegral_congr_ae hae]
  have hH_sq_le : ∫⁻ x, (H x) ^ 2 ∂volume ≤ ∫⁻ x, (f x) ^ 2 ∂volume := by
    have hpt : ∀ x : ℝ, (H x) ^ 2 ≤ ∫⁻ y, (f (x - y)) ^ 2 ∂μ₂ := by
      intro x
      have hmeas_sub : Measurable (fun y : ℝ ↦ f (x - y)) :=
        hf_meas.comp (measurable_const.sub measurable_id)
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ₂ Real.HolderConjugate.two_two
        hmeas_sub.aemeasurable
        (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hcs
      have hsq := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
        ENNReal.rpow_one] at hsq
      have h2 : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ (2 : ℕ) := fun a ↦ by
        rw [← ENNReal.rpow_natCast]; norm_cast
      simp_rw [h2] at hsq
      exact hsq
    calc ∫⁻ x, (H x) ^ 2 ∂volume
        ≤ ∫⁻ x, ∫⁻ y, (f (x - y)) ^ 2 ∂μ₂ ∂volume := lintegral_mono hpt
      _ = ∫⁻ y, ∫⁻ x, (f (x - y)) ^ 2 ∂volume ∂μ₂ :=
          lintegral_lintegral_swap (hf_sub_meas.pow_const 2).aemeasurable
      _ = ∫⁻ y, ∫⁻ x, (f x) ^ 2 ∂volume ∂μ₂ := by
          congr 1 with y
          exact lintegral_sub_right_eq_self (fun x ↦ (f x) ^ 2) y
      _ = ∫⁻ x, (f x) ^ 2 ∂volume := by simp
  have hH_sq_lt : ∫⁻ x, (H x) ^ 2 ∂volume < ⊤ := lt_of_le_of_lt hH_sq_le hf_sq_lt
  have hLpH : MemLp (fun x : ℝ ↦ (H x).toReal) 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hH_meas.ennreal_toReal.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have hle : ∫⁻ x, ‖(H x).toReal‖ₑ ^ (2 : ℝ) ∂volume ≤ ∫⁻ x, (H x) ^ 2 ∂volume := by
      refine lintegral_mono fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      have h2' : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ (2 : ℕ) := fun a ↦ by
        rw [← ENNReal.rpow_natCast]; norm_cast
      rw [h2']
      exact pow_le_pow_left ENNReal.ofReal_toReal_le 2
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt hle hH_sq_lt).ne
  refine ⟨hac_conv, hLpH.ae_eq ?_⟩
  filter_upwards [hrn_conv] with x hx
  exact congrArg ENNReal.toReal hx.symm

end

end

end MeasureTheory
