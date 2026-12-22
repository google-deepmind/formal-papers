module

public import PaperLib.Probability.Density.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Convolution Density Monotonicity

This module develops density formulas and essential-supremum monotonicity under additive
convolution of Borel measures on `ℝ` and independent summation of real-valued random variables.

## Main declarations

* `ProbabilityTheory.conv_withDensity_measure_eq`: explicit Lebesgue density
  `z ↦ ∫⁻ y, f (z - y) ∂ν` for the convolution `(volume.withDensity f) ∗ ν` against an `SFinite`
  Borel measure `ν`.
* `ProbabilityTheory.conv_absolutelyContinuous_left`: convolution preserves absolute continuity
  with respect to Lebesgue measure from the left factor.
* `ProbabilityTheory.densityEssSup_conv_le`, `ProbabilityTheory.densityEssSup_conv_ne_top`,
  `ProbabilityTheory.densityMax_conv_le`: convolution with a Borel probability measure cannot
  increase `ProbabilityTheory.densityEssSup` or `ProbabilityTheory.densityMax`.
* `ProbabilityTheory.IndepFun.hasPDF_add_left`, `ProbabilityTheory.IndepFun.hasPDF_add_right`:
  addition of an a.e. measurable independent random variable preserves `MeasureTheory.HasPDF`.
* `ProbabilityTheory.IndepFun.densityEssSup_add_le_left`,
  `ProbabilityTheory.IndepFun.densityEssSup_add_le_right`,
  `ProbabilityTheory.IndepFun.densityMax_add_le_left`,
  `ProbabilityTheory.IndepFun.densityMax_add_le_right`: density-supremum monotonicity for sums of
  independent real random variables.
* `ProbabilityTheory.continuous_eq_zero_on_Iic_of_withDensity_Iio_eq_zero`: vanishing of a
  continuous nonnegative density on `(-∞, 0]` when its weighted measure vanishes on `(-∞, 0)`.
* `ProbabilityTheory.ae_integrableOn_mul_of_integrable`,
  `ProbabilityTheory.conv_withDensity_ofReal_Ioi_eq`: half-line convolution density formula for
  nonnegative integrable densities supported on `(0, ∞)`.

## References

* Sergey G. Bobkov, Alexey A. Naumov, Vladimir V. Ulyanov, *Two-sided inequalities for the
  density function's maximum of weighted sum of chi-square variables*, arXiv:2012.10747 (2020)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Convolution density representation and monotonicity -/

/-- The additive convolution `(volume.withDensity f) ∗ ν` of Lebesgue measure weighted by an a.e.
measurable function `f : ℝ → ℝ≥0∞` with an `SFinite` Borel measure `ν` on `ℝ` is weighted by
`z ↦ ∫⁻ y, f (z - y) ∂ν`. -/
theorem conv_withDensity_measure_eq {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume)
    (ν : Measure ℝ) [SFinite ν] :
    (volume.withDensity f) ∗ ν = volume.withDensity fun z ↦ ∫⁻ y, f (z - y) ∂ν := by
  let g : ℝ → ℝ≥0∞ := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hg_conv : (volume.withDensity g) ∗ ν = volume.withDensity fun z ↦ ∫⁻ y, g (z - y) ∂ν := by
    ext s hs
    rw [Measure.conv, Measure.map_apply (by fun_prop) hs,
      Measure.prod_apply_symm (measurable_add hs), withDensity_apply _ hs]
    have hslice : ∀ y : ℝ,
        (volume.withDensity g) ((fun x ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) =
          ∫⁻ z in s, g (z - y) ∂volume := by
      intro y
      have hpre : ((fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) =
          (· + y) ⁻¹' s := rfl
      rw [hpre, withDensity_apply _ (hs.preimage (measurable_add_const y)),
        ← lintegral_indicator (hs.preimage (measurable_add_const y))]
      have hind : ((· + y) ⁻¹' s).indicator g =
          fun x ↦ s.indicator (fun z ↦ g (z - y)) (x + y) := by
        ext x
        by_cases hx : x + y ∈ s <;> simp [Set.indicator, hx]
      rw [hind, lintegral_add_right_eq_self (fun z ↦ s.indicator (fun w ↦ g (w - y)) z) y,
        lintegral_indicator hs]
    simp_rw [hslice]
    have hmeas : Measurable (Function.uncurry fun (y : ℝ) (z : ℝ) ↦ g (z - y)) :=
      hg.comp (measurable_snd.sub measurable_fst)
    exact lintegral_lintegral_swap hmeas.aemeasurable
  have hsub : ∀ᵐ p : ℝ × ℝ ∂(volume.prod ν), f (p.1 - p.2) = g (p.1 - p.2) :=
    (quasiMeasurePreserving_sub (μ := volume) (ν := ν)).ae hf.ae_eq_mk
  have hae : ∀ᵐ z ∂volume, ∀ᵐ y ∂ν, g (z - y) = f (z - y) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hsub] with z hz
    exact hz.mono fun y hy ↦ hy.symm
  have hdens : (fun z ↦ ∫⁻ y, g (z - y) ∂ν) =ᵐ[volume] fun z ↦ ∫⁻ y, f (z - y) ∂ν :=
    hae.mono fun _ hz ↦ lintegral_congr_ae hz
  rw [withDensity_congr_ae hf.ae_eq_mk, hg_conv, withDensity_congr_ae hdens]

/-- Convolving an `SFinite` Borel measure `μ` on `ℝ` that is absolutely continuous with respect to
Lebesgue measure on the left with any `SFinite` Borel measure `ν` preserves absolute continuity
with respect to Lebesgue measure. -/
theorem conv_absolutelyContinuous_left {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    (hμ : μ ≪ volume) :
    μ ∗ ν ≪ volume :=
  Measure.conv_comm μ ν ▸ Measure.conv_absolutelyContinuous hμ

/-- Convolving a finite, Lebesgue-absolutely-continuous Borel measure `μ` on `ℝ` with a Borel
probability measure `ν` cannot increase `ProbabilityTheory.densityEssSup`. -/
theorem densityEssSup_conv_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ volume) :
    densityEssSup (μ ∗ ν) ≤ densityEssSup μ := by
  let f : ℝ → ℝ≥0∞ := fun x ↦ min (μ.rnDeriv volume x) (densityEssSup μ)
  have hf_ae : μ.rnDeriv volume =ᵐ[volume] f := by
    filter_upwards [ae_rnDeriv_le_densityEssSup μ] with x hx
    exact (min_eq_left hx).symm
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv μ volume).min measurable_const
  have hμ_eq : μ = volume.withDensity f :=
    (Measure.withDensity_rnDeriv_eq μ volume hμ).symm.trans (withDensity_congr_ae hf_ae)
  have hle : (fun z : ℝ ↦ ∫⁻ y, f (z - y) ∂ν) ≤ fun _ ↦ densityEssSup μ := by
    intro z
    calc
      ∫⁻ y, f (z - y) ∂ν ≤ ∫⁻ _, densityEssSup μ ∂ν :=
          lintegral_mono fun y ↦ min_le_right _ _
      _ = densityEssSup μ := by simp
  have hconv_le : μ ∗ ν ≤ densityEssSup μ • volume := by
    conv_lhs => rw [hμ_eq, conv_withDensity_measure_eq hf_meas.aemeasurable ν]
    exact (withDensity_mono (Filter.Eventually.of_forall hle)).trans_eq
      (withDensity_const (densityEssSup μ))
  exact densityEssSup_le_of_le_smul hconv_le

/-- If a finite, Lebesgue-absolutely-continuous Borel measure `μ` on `ℝ` has finite essential
density supremum, then so does its convolution `μ ∗ ν` with any Borel probability measure `ν`. -/
theorem densityEssSup_conv_ne_top {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ volume) (hfin : densityEssSup μ ≠ ⊤) :
    densityEssSup (μ ∗ ν) ≠ ⊤ :=
  ne_top_of_le_ne_top hfin (densityEssSup_conv_le hμ)

/-- Convolving a finite, Lebesgue-absolutely-continuous Borel measure `μ` on `ℝ` having finite
essential density supremum with a Borel probability measure `ν` cannot increase
`ProbabilityTheory.densityMax`. -/
theorem densityMax_conv_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ volume) (hfin : densityEssSup μ ≠ ⊤) :
    densityMax (μ ∗ ν) ≤ densityMax μ := by
  rw [densityMax_def, densityMax_def]
  exact ENNReal.toReal_mono hfin (densityEssSup_conv_le hμ)

/-! ### Sums of independent random variables -/

/-- If `X` and `Y` are independent real-valued random variables on a probability space, `X` admits
a Lebesgue density, and `Y` is a.e. measurable, then `X + Y` admits a Lebesgue density. -/
theorem IndepFun.hasPDF_add_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} [HasPDF X P] (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) :
    HasPDF (X + Y) P := by
  have hX : AEMeasurable X P := HasPDF.aemeasurable X P volume
  rw [Real.hasPDF_iff_of_aemeasurable (hX.add hY), hXY.map_add_eq_map_conv_map₀ hX hY]
  exact conv_absolutelyContinuous_left HasPDF.absolutelyContinuous

/-- If `X` and `Y` are independent real-valued random variables on a probability space, `Y` admits
a Lebesgue density, and `X` is a.e. measurable, then `X + Y` admits a Lebesgue density. -/
theorem IndepFun.hasPDF_add_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} [HasPDF Y P] (hX : AEMeasurable X P)
    (hXY : IndepFun X Y P) :
    HasPDF (X + Y) P := by
  rw [add_comm X Y]
  exact hXY.symm.hasPDF_add_left hX

/-- If `X` and `Y` are independent real-valued random variables on a probability space, `X` admits
a Lebesgue density, and `Y` is a.e. measurable, then `densityEssSup (P.map (X + Y))` is bounded
above by `densityEssSup (P.map X)`. -/
theorem IndepFun.densityEssSup_add_le_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} [HasPDF X P] (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) :
    densityEssSup (P.map (X + Y)) ≤ densityEssSup (P.map X) := by
  have hX : AEMeasurable X P := HasPDF.aemeasurable X P volume
  rw [hXY.map_add_eq_map_conv_map₀ hX hY]
  exact densityEssSup_conv_le HasPDF.absolutelyContinuous

/-- If `X` and `Y` are independent real-valued random variables on a probability space, `Y` admits
a Lebesgue density, and `X` is a.e. measurable, then `densityEssSup (P.map (X + Y))` is bounded
above by `densityEssSup (P.map Y)`. -/
theorem IndepFun.densityEssSup_add_le_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} [HasPDF Y P] (hX : AEMeasurable X P)
    (hXY : IndepFun X Y P) :
    densityEssSup (P.map (X + Y)) ≤ densityEssSup (P.map Y) := by
  rw [add_comm X Y]
  exact hXY.symm.densityEssSup_add_le_left hX

/-- If `X` and `Y` are independent real-valued random variables on a probability space, `X` admits
a Lebesgue density with finite essential supremum, and `Y` is a.e. measurable, then
`densityMax (P.map (X + Y)) ≤ densityMax (P.map X)`. -/
theorem IndepFun.densityMax_add_le_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} [HasPDF X P] (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) (hfin : densityEssSup (P.map X) ≠ ⊤) :
    densityMax (P.map (X + Y)) ≤ densityMax (P.map X) := by
  rw [densityMax_def, densityMax_def]
  exact ENNReal.toReal_mono hfin (hXY.densityEssSup_add_le_left hY)

/-- If `X` and `Y` are independent real-valued random variables on a probability space, `Y` admits
a Lebesgue density with finite essential supremum, and `X` is a.e. measurable, then
`densityMax (P.map (X + Y)) ≤ densityMax (P.map Y)`. -/
theorem IndepFun.densityMax_add_le_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} [HasPDF Y P] (hX : AEMeasurable X P)
    (hXY : IndepFun X Y P) (hfin : densityEssSup (P.map Y) ≠ ⊤) :
    densityMax (P.map (X + Y)) ≤ densityMax (P.map Y) := by
  rw [add_comm X Y]
  exact hXY.symm.densityMax_add_le_left hX hfin

/-! ### Half-line support and convolution formula -/

/-- A continuous nonnegative density `p : ℝ → ℝ` whose Lebesgue-weighted measure vanishes on
`(-∞, 0)` vanishes pointwise on `(-∞, 0]`. -/
theorem continuous_eq_zero_on_Iic_of_withDensity_Iio_eq_zero {p : ℝ → ℝ}
    (hp_cont : Continuous p) (hp_nn : ∀ x, 0 ≤ p x)
    (hp_iio : (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (Set.Iio 0) = 0) :
    ∀ x ≤ 0, p x = 0 := by
  have hzero : volume ({x : ℝ | ENNReal.ofReal (p x) ≠ 0} ∩ Set.Iio 0) = 0 :=
    (withDensity_apply_eq_zero hp_cont.measurable.ennreal_ofReal).mp hp_iio
  have hlt : ∀ x < 0, p x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < p x := lt_of_le_of_ne (hp_nn x) (Ne.symm hne)
    have hopen : IsOpen (p ⁻¹' Set.Ioi 0 ∩ Set.Iio 0) :=
      (isOpen_Ioi.preimage hp_cont).inter isOpen_Iio
    have hsub : p ⁻¹' Set.Ioi 0 ∩ Set.Iio 0 ⊆
        {y : ℝ | ENNReal.ofReal (p y) ≠ 0} ∩ Set.Iio 0 := by
      intro y hy
      exact ⟨(ENNReal.ofReal_pos.mpr hy.1).ne', hy.2⟩
    exact hopen.measure_ne_zero volume ⟨x, hpos, hx⟩ (measure_mono_null hsub hzero)
  have hsub_closed : Set.Iic (0 : ℝ) ⊆ {x : ℝ | p x = 0} := by
    rw [← closure_Iio]
    exact (isClosed_eq hp_cont continuous_zero).closure_subset_iff.mpr hlt
  exact fun x hx ↦ hsub_closed hx

private lemma ae_integrable_mul_sub_of_integrable_measurable {p q : ℝ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_int : Integrable p volume) (hq_int : Integrable q volume) :
    ∀ᵐ x ∂volume, Integrable (fun y ↦ p (x - y) * q y) volume := by
  have hton : ∫⁻ x, ∫⁻ y, ‖p (x - y) * q y‖ₑ ∂volume ∂volume < ∞ := by
    have hmeas_prod : Measurable (Function.uncurry fun (x y : ℝ) ↦ ‖p (x - y) * q y‖ₑ) :=
      ((hp_meas.comp (measurable_fst.sub measurable_snd)).mul
        (hq_meas.comp measurable_snd)).eNorm
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    have hinner : ∀ y : ℝ, (∫⁻ x, ‖p (x - y) * q y‖ₑ ∂volume) =
        (∫⁻ z, ‖p z‖ₑ ∂volume) * ‖q y‖ₑ := by
      intro y
      simp_rw [eNorm_mul]
      have hmx : Measurable fun x : ℝ ↦ ‖p (x - y)‖ₑ := by fun_prop
      rw [lintegral_mul_const _ hmx,
        lintegral_sub_right_eq_self (fun z ↦ ‖p z‖ₑ) y]
    simp_rw [hinner]
    rw [lintegral_const_mul _ hq_meas.eNorm]
    exact ENNReal.mul_lt_top hp_int.2 hq_int.2
  have hae_fin : ∀ᵐ x ∂volume, ∫⁻ y, ‖p (x - y) * q y‖ₑ ∂volume < ∞ := by
    have hmeas_out : Measurable fun x : ℝ ↦ ∫⁻ y, ‖p (x - y) * q y‖ₑ ∂volume :=
      ((hp_meas.comp (measurable_fst.sub measurable_snd)).mul
        (hq_meas.comp measurable_snd)).eNorm.lintegral_prod_right
    exact ae_lt_top hmeas_out hton.ne
  filter_upwards [hae_fin] with x hx
  refine ⟨((hp_meas.comp (measurable_const.sub measurable_id)).mul hq_meas).aestronglyMeasurable,
    hx⟩

/-- For Lebesgue-integrable functions `p, q : ℝ → ℝ`, the convolution integrand
`y ↦ p (x - y) * q y` is integrable on `(0, x]` for Lebesgue-almost every `x : ℝ`. -/
theorem ae_integrableOn_mul_of_integrable {p q : ℝ → ℝ}
    (hp_int : Integrable p volume) (hq_int : Integrable q volume) :
    ∀ᵐ x ∂volume, IntegrableOn (fun y ↦ p (x - y) * q y) (Set.Ioc 0 x) volume := by
  let p₀ : ℝ → ℝ := hp_int.aestronglyMeasurable.mk p
  let q₀ : ℝ → ℝ := hq_int.aestronglyMeasurable.mk q
  have hp₀_meas : Measurable p₀ := hp_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hq₀_meas : Measurable q₀ := hq_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hp₀_int : Integrable p₀ volume := hp_int.congr hp_int.aestronglyMeasurable.ae_eq_mk
  have hq₀_int : Integrable q₀ volume := hq_int.congr hq_int.aestronglyMeasurable.ae_eq_mk
  have hae_zero : ∀ᵐ x ∂volume, Integrable (fun y ↦ p₀ (x - y) * q₀ y) volume :=
    ae_integrable_mul_sub_of_integrable_measurable hp₀_meas hq₀_meas hp₀_int hq₀_int
  filter_upwards [hae_zero] with x hx
  have hsub_ae : (fun y ↦ p₀ (x - y)) =ᵐ[volume] fun y ↦ p (x - y) :=
    (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure ℝ) x).ae
      hp_int.aestronglyMeasurable.ae_eq_mk.symm
  have hmul_ae : (fun y ↦ p₀ (x - y) * q₀ y) =ᵐ[volume] fun y ↦ p (x - y) * q y :=
    hsub_ae.mul hq_int.aestronglyMeasurable.ae_eq_mk.symm
  exact (hx.congr hmul_ae).integrableOn

private lemma ae_eq_indicator_nonneg_of_Iic_zero {p : ℝ → ℝ} (hp : AEMeasurable p volume)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_zero : ∀ᵐ x ∂volume.restrict (Set.Iic 0), p x = 0) :
    ∃ p₀ : ℝ → ℝ, Measurable p₀ ∧ (∀ x, 0 ≤ p₀ x) ∧ (∀ x ≤ 0, p₀ x = 0) ∧
      p =ᵐ[volume] p₀ := by
  let p₀ : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator fun x ↦ max (hp.mk p x) 0
  refine ⟨p₀, (hp.measurable_mk.max measurable_const).indicator measurableSet_Ioi,
    Set.indicator_nonneg fun _ _ ↦ le_max_right _ _,
    fun x hx ↦ Set.indicator_of_notMem (not_lt.mpr hx) _, ?_⟩
  have hzero_ae : ∀ᵐ x ∂volume, x ∈ Set.Iic (0 : ℝ) → p x = 0 :=
    (ae_restrict_iff' measurableSet_Iic).mp hp_zero
  filter_upwards [hp.ae_eq_mk, hzero_ae] with x hmk hx0
  by_cases hx : 0 < x
  · simp only [p₀, Set.indicator_of_mem (Set.mem_Ioi.mpr hx), ← hmk, max_eq_left (hp_nn x)]
  · simp only [p₀, Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx), hx0 (not_lt.mp hx)]

/-- Convolution of Lebesgue measures weighted by a.e. measurable, nonnegative,
Lebesgue-integrable densities `p, q : ℝ → ℝ` vanishing Lebesgue-a.e. on `(-∞, 0]` admits the
half-line convolution density `x ↦ if 0 < x then ∫ y in (0 : ℝ)..x, p (x - y) * q y else 0`. -/
theorem conv_withDensity_ofReal_Ioi_eq {p q : ℝ → ℝ}
    (hp : AEMeasurable p volume) (hq : AEMeasurable q volume)
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    (hp_int : Integrable p volume) (hq_int : Integrable q volume)
    (hp_zero : ∀ᵐ x ∂volume.restrict (Set.Iic 0), p x = 0)
    (hq_zero : ∀ᵐ x ∂volume.restrict (Set.Iic 0), q x = 0) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ∗
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) =
      volume.withDensity fun x ↦
        ENNReal.ofReal (if 0 < x then ∫ y in (0 : ℝ)..x, p (x - y) * q y else 0) := by
  obtain ⟨p₀, hp₀_meas, hp₀_nn, hp₀_zero, hp_ae⟩ :=
    ae_eq_indicator_nonneg_of_Iic_zero hp hp_nn hp_zero
  obtain ⟨q₀, hq₀_meas, hq₀_nn, hq₀_zero, hq_ae⟩ :=
    ae_eq_indicator_nonneg_of_Iic_zero hq hq_nn hq_zero
  have hp₀_int : Integrable p₀ volume := hp_int.congr hp_ae
  have hq₀_int : Integrable q₀ volume := hq_int.congr hq_ae
  let f₀ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (p₀ x)
  let g₀ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (q₀ x)
  have hf₀_meas : Measurable f₀ := hp₀_meas.ennreal_ofReal
  have hg₀_meas : Measurable g₀ := hq₀_meas.ennreal_ofReal
  have hcongr_p : volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) = volume.withDensity f₀ :=
    withDensity_congr_ae (hp_ae.fun_comp ENNReal.ofReal)
  have hcongr_q : volume.withDensity (fun x ↦ ENNReal.ofReal (q x)) = volume.withDensity g₀ :=
    withDensity_congr_ae (hq_ae.fun_comp ENNReal.ofReal)
  rw [hcongr_p, hcongr_q, conv_withDensity_measure_eq hf₀_meas.aemeasurable (volume.withDensity g₀)]
  have hdens_eq : ∀ x : ℝ,
      (∫⁻ y, f₀ (x - y) ∂(volume.withDensity g₀)) =
        ∫⁻ y, ENNReal.ofReal (p₀ (x - y) * q₀ y) ∂volume := by
    intro x
    have hfx : Measurable fun y : ℝ ↦ f₀ (x - y) := by fun_prop
    rw [lintegral_withDensity_eq_lintegral_mul volume hg₀_meas hfx]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply, g₀, f₀]
    rw [mul_comm, ← ENNReal.ofReal_mul (hp₀_nn (x - y))]
  have hcongr_dens : (fun x ↦ ∫⁻ y, f₀ (x - y) ∂(volume.withDensity g₀)) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (if 0 < x then ∫ y in (0 : ℝ)..x, p (x - y) * q y else 0) := by
    have hae_int : ∀ᵐ x ∂volume, Integrable (fun y ↦ p₀ (x - y) * q₀ y) volume :=
      ae_integrable_mul_sub_of_integrable_measurable hp₀_meas hq₀_meas hp₀_int hq₀_int
    filter_upwards [hae_int] with x hx_int
    rw [hdens_eq x]
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte]
      rw [intervalIntegral.integral_of_le hx.le]
      have hmul_ae : (fun y ↦ p₀ (x - y) * q₀ y) =ᵐ[volume.restrict (Set.Ioc 0 x)]
          fun y ↦ p (x - y) * q y := by
        have hsub_ae : (fun y ↦ p₀ (x - y)) =ᵐ[volume] fun y ↦ p (x - y) :=
          (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure ℝ) x).ae
            hp_ae.symm
        exact ae_restrict_of_ae (hsub_ae.mul hq_ae.symm)
      rw [← integral_congr_ae hmul_ae,
        ofReal_integral_eq_lintegral_ofReal hx_int.integrableOn
          (Filter.Eventually.of_forall fun y ↦ mul_nonneg (hp₀_nn _) (hq₀_nn _))]
      refine (setLIntegral_eq_of_support_subset ?_).symm
      intro y hy
      rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hy
      have hy0 : 0 < y := by
        by_contra hle
        have hq0 : q₀ y = 0 := hq₀_zero y (not_lt.mp hle)
        simp [hq0] at hy
      have hyx : y ≤ x := by
        by_contra hgt
        have hp0 : p₀ (x - y) = 0 := hp₀_zero (x - y) (sub_nonpos.mpr (not_le.mp hgt).le)
        simp [hp0] at hy
      exact ⟨hy0, hyx⟩
    · simp only [hx, ↓reduceIte, ENNReal.ofReal_zero]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y ↦ ?_)
      rcases le_or_gt y 0 with hy0 | hy0
      · simp [hq₀_zero y hy0]
      · have hxy : x - y ≤ 0 := by linarith
        simp [hp₀_zero (x - y) hxy]
  exact withDensity_congr_ae hcongr_dens

end ProbabilityTheory
