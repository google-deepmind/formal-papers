module

public import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Probability.Distributions.LogLogistic.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Affine

/-!
# The Burr Type XII Distribution

This module develops the three-parameter Burr Type XII probability distribution
`ProbabilityTheory.burrMeasure α τ s` on `ℝ` with shape parameters `α > 0`, `τ > 0` and scale
`s > 0`, together with its Lebesgue density, normalization, closed-form cumulative distribution
function, quantile function, positive scaling equivariance, and identification with the
log-logistic distribution at `α = 1`.

Outside the positive parameter octant (`α ≤ 0`, `τ ≤ 0`, or `s ≤ 0`), the density and measure
vanish, matching `TauCeti.Probability.weibullMeasure` and `ProbabilityTheory.frechetScaleMeasure`.

## Main declarations

* `ProbabilityTheory.burrPDFReal`, `ProbabilityTheory.burrPDF`,
  `ProbabilityTheory.burrMeasure`: real and `ℝ≥0∞` densities and measure of the Burr Type XII law,
  with `burrMeasure_def`, `burrPDF_eq_ofReal`, `burrPDFReal_of_pos`, `burrPDFReal_of_nonpos`,
  `burrPDFReal_of_not_pos`, `burrPDFReal_nonneg`, `burrPDFReal_pos_iff`, `measurable_burrPDFReal`,
  `measurable_burrPDF`, `integrable_burrMeasure_iff`, and `integral_burrMeasure_eq`.
* `ProbabilityTheory.integrable_burrPDFReal`, `ProbabilityTheory.integral_burrPDFReal_Ioc_zero`,
  `ProbabilityTheory.integral_burrPDFReal`, `ProbabilityTheory.lintegral_burrPDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_burrMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_burrMeasure_iff`,
  `ProbabilityTheory.burrMeasure_Iic_zero`, `ProbabilityTheory.ae_pos_burrMeasure`,
  `ProbabilityTheory.nullSingletonClass_burrMeasure`: normalization, positivity, and atomlessness.
* `ProbabilityTheory.cdf_burrMeasure_of_pos`, `ProbabilityTheory.cdf_burrMeasure_of_nonpos`,
  `ProbabilityTheory.cdf_burrMeasure_eq`, `ProbabilityTheory.one_sub_cdf_burrMeasure`,
  `ProbabilityTheory.continuous_cdf_burrMeasure`, `ProbabilityTheory.strictMonoOn_cdf_burrMeasure`,
  `ProbabilityTheory.quantile_burrMeasure`: CDF, survival function, regularity, and closed-form
  quantiles.
* `ProbabilityTheory.map_mul_burrMeasure`,
  `ProbabilityTheory.burrMeasure_one_eq_logLogisticMeasure`:
  positive scale equivariance and log-logistic specialization at `α = 1`.
* `ProbabilityTheory.exists_isProbabilityMeasure_burrMeasure`,
  `ProbabilityTheory.not_isProbabilityMeasure_burrMeasure_zero`: non-vacuity and sharpness
  witnesses.

## References

* Pavlina Jordanova, *Tails and probabilities for $p$-outside values*, arXiv:1902.03810 (2019)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {α τ s x : ℝ}

/-! ### Density and measure -/

/-- The real-valued Burr Type XII density with shape parameters `α, τ` and scale `s`.

It vanishes unless `α`, `τ`, `s`, and `x` are all strictly positive. -/
def burrPDFReal (α τ s x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < τ ∧ 0 < s ∧ 0 < x then
    (α * τ / s) * (x / s) ^ (τ - 1) * (1 + (x / s) ^ τ) ^ (-(α + 1))
  else 0

/-- The Burr Type XII density valued in `ℝ≥0∞`. -/
def burrPDF (α τ s x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (burrPDFReal α τ s x)

/-- The Burr Type XII distribution on `ℝ` with shapes `α, τ` and scale `s`.

Outside the positive parameter octant this equals the zero measure. -/
def burrMeasure (α τ s : ℝ) : Measure ℝ :=
  volume.withDensity (burrPDF α τ s)

/-- Unfolding identity expressing `burrMeasure α τ s` as Lebesgue measure weighted by
`burrPDF α τ s`. -/
theorem burrMeasure_def (α τ s : ℝ) :
    burrMeasure α τ s = volume.withDensity (burrPDF α τ s) := by rfl

/-- The `ℝ≥0∞`-valued Burr density is `ENNReal.ofReal` of `burrPDFReal`. -/
theorem burrPDF_eq_ofReal (α τ s x : ℝ) :
    burrPDF α τ s x = ENNReal.ofReal (burrPDFReal α τ s x) := by rfl

/-- Explicit formula for `burrPDFReal` at positive parameters and a positive point. -/
@[simp, grind =]
theorem burrPDFReal_of_pos (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) (hx : 0 < x) :
    burrPDFReal α τ s x =
      (α * τ / s) * (x / s) ^ (τ - 1) * (1 + (x / s) ^ τ) ^ (-(α + 1)) := by
  simp [burrPDFReal, hα, hτ, hs, hx]

/-- The real Burr density vanishes on the nonpositive half-line. -/
@[simp, grind =]
theorem burrPDFReal_of_nonpos (hx : x ≤ 0) (α τ s : ℝ) : burrPDFReal α τ s x = 0 := by
  simp [burrPDFReal, not_lt.mpr hx]

/-- The real Burr density vanishes outside the positive parameter octant. -/
@[simp, grind =]
theorem burrPDFReal_of_not_pos (h : ¬ (0 < α ∧ 0 < τ ∧ 0 < s)) (x : ℝ) :
    burrPDFReal α τ s x = 0 := by
  rw [burrPDFReal, ite_eq_right]
  exact fun hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.1⟩

/-- The `ℝ≥0∞`-valued Burr density vanishes on the nonpositive half-line. -/
@[simp, grind =]
theorem burrPDF_of_nonpos (hx : x ≤ 0) (α τ s : ℝ) : burrPDF α τ s x = 0 := by
  rw [burrPDF_eq_ofReal, burrPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- The `ℝ≥0∞`-valued Burr density vanishes outside the positive parameter octant. -/
@[simp, grind =]
theorem burrPDF_of_not_pos (h : ¬ (0 < α ∧ 0 < τ ∧ 0 < s)) (x : ℝ) :
    burrPDF α τ s x = 0 := by
  rw [burrPDF_eq_ofReal, burrPDFReal_of_not_pos h, ENNReal.ofReal_zero]

/-- At positive parameters and a positive point, `burrPDF` equals `ENNReal.ofReal` of the explicit
Burr density formula. -/
@[simp, grind =]
theorem burrPDF_of_pos (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) (hx : 0 < x) :
    burrPDF α τ s x =
      ENNReal.ofReal ((α * τ / s) * (x / s) ^ (τ - 1) * (1 + (x / s) ^ τ) ^ (-(α + 1))) := by
  rw [burrPDF_eq_ofReal, burrPDFReal_of_pos hα hτ hs hx]

/-- The real Burr density is everywhere nonnegative. -/
theorem burrPDFReal_nonneg (α τ s x : ℝ) : 0 ≤ burrPDFReal α τ s x := by
  rw [burrPDFReal]
  split_ifs with h
  · have hxs : 0 < x / s := div_pos h.2.2.2 h.2.2.1
    exact mul_nonneg
      (mul_nonneg (div_nonneg (mul_nonneg h.1.le h.2.1.le) h.2.2.1.le)
        (Real.rpow_nonneg hxs.le _))
      (Real.rpow_nonneg (by positivity) _)
  · exact le_rfl

/-- At positive parameters, `burrPDFReal α τ s x` is strictly positive iff `0 < x`. -/
theorem burrPDFReal_pos_iff (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) :
    0 < burrPDFReal α τ s x ↔ 0 < x := by
  constructor
  · contrapose!
    intro hx
    rw [burrPDFReal_of_nonpos hx]
  · intro hx
    rw [burrPDFReal_of_pos hα hτ hs hx]
    have hxs : 0 < x / s := div_pos hx hs
    positivity

/-- Converting `burrPDF` back to `ℝ` recovers `burrPDFReal`. -/
@[simp]
theorem toReal_burrPDF (α τ s x : ℝ) : (burrPDF α τ s x).toReal = burrPDFReal α τ s x :=
  ENNReal.toReal_ofReal (burrPDFReal_nonneg α τ s x)

/-- The real Burr density is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_burrPDFReal (α τ s : ℝ) : Measurable (burrPDFReal α τ s) := by
  unfold burrPDFReal
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- The `ℝ≥0∞`-valued Burr density is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_burrPDF (α τ s : ℝ) : Measurable (burrPDF α τ s) :=
  (measurable_burrPDFReal α τ s).ennreal_ofReal

/-- Outside the positive parameter octant, `burrMeasure α τ s` is the zero measure. -/
@[simp]
theorem burrMeasure_of_not_pos (h : ¬ (0 < α ∧ 0 < τ ∧ 0 < s)) : burrMeasure α τ s = 0 := by
  have hpdf : burrPDF α τ s = 0 := funext fun y ↦ burrPDF_of_not_pos h y
  rw [burrMeasure_def, hpdf, withDensity_zero]

/-- Every Burr measure assigns zero mass to `(-∞, 0]`. -/
@[simp, grind =]
theorem burrMeasure_Iic_zero (α τ s : ℝ) : burrMeasure α τ s (Iic 0) = 0 := by
  rw [burrMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  simpa only [Pi.zero_apply] using burrPDF_of_nonpos hy α τ s

/-- Every Burr measure is concentrated on the open positive half-line `(0, ∞)`. -/
theorem ae_pos_burrMeasure (α τ s : ℝ) : ∀ᵐ x ∂burrMeasure α τ s, 0 < x := by
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using burrMeasure_Iic_zero α τ s

/-- Every Burr measure has null singletons (is atomless). -/
instance nullSingletonClass_burrMeasure (α τ s : ℝ) :
    NullSingletonClass (burrMeasure α τ s) := by
  rw [burrMeasure_def]
  infer_instance

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is integrable against `burrMeasure α τ s` iff its
density-weighted version is Lebesgue integrable. -/
theorem integrable_burrMeasure_iff (α τ s : ℝ) {g : ℝ → E} :
    Integrable g (burrMeasure α τ s) ↔ Integrable (fun y ↦ burrPDFReal α τ s y • g y) := by
  rw [burrMeasure_def, funext (burrPDF_eq_ofReal α τ s)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_burrPDFReal α τ s).aemeasurable (ae_of_all _ (burrPDFReal_nonneg α τ s))

/-- **Integral transfer.** An integral against `burrMeasure α τ s` equals the density-weighted
Lebesgue integral. -/
theorem integral_burrMeasure_eq (α τ s : ℝ) (g : ℝ → E) :
    ∫ y, g y ∂burrMeasure α τ s = ∫ y, burrPDFReal α τ s y • g y := by
  rw [burrMeasure_def, funext (burrPDF_eq_ofReal α τ s)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_burrPDFReal α τ s).aemeasurable (ae_of_all _ (burrPDFReal_nonneg α τ s)) g

end Transfer

/-! ### Antiderivative, normalization, probability measure, CDF, and quantiles -/

private def burrAuxCDF (α τ s t : ℝ) : ℝ :=
  if 0 < t then 1 - (1 + (t / s) ^ τ) ^ (-α) else 0

private lemma hasDerivAt_burrAuxCDF (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (burrAuxCDF α τ s) (burrPDFReal α τ s t) t := by
  have hts : 0 < t / s := div_pos ht hs
  have hbase : 0 < 1 + (t / s) ^ τ := by positivity
  have hpow1 : HasDerivAt (fun z : ℝ ↦ 1 + (z / s) ^ τ)
      (1 / s * τ * (t / s) ^ (τ - 1)) t := by
    simpa only [id_eq] using
      (((hasDerivAt_id t).div_const s).rpow_const (p := τ) (Or.inl hts.ne')).const_add 1
  have hpow2 : HasDerivAt (fun z : ℝ ↦ (1 + (z / s) ^ τ) ^ (-α))
      (1 / s * τ * (t / s) ^ (τ - 1) * (-α) * (1 + (t / s) ^ τ) ^ (-α - 1)) t :=
    hpow1.rpow_const (p := -α) (Or.inl hbase.ne')
  have hraw : HasDerivAt (fun z : ℝ ↦ 1 - (1 + (z / s) ^ τ) ^ (-α)) (burrPDFReal α τ s t) t := by
    rw [burrPDFReal_of_pos hα hτ hs ht]
    refine (hpow2.const_sub 1).congr_deriv ?_
    rw [show -α - 1 = -(α + 1) by ring]
    ring
  refine hraw.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with z hz
  exact ite_eq_left hz

private lemma tendsto_burrAuxCDF_nhdsGT_zero (α : ℝ) (hτ : 0 < τ) (s : ℝ) :
    Tendsto (burrAuxCDF α τ s) (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ t / s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_id.div_const s).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun t : ℝ ↦ (t / s) ^ τ) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hτ.ne'] using
      (Real.continuousAt_rpow_const 0 τ (Or.inr hτ.le)).tendsto.comp hdiv
  have hbase : Tendsto (fun t : ℝ ↦ 1 + (t / s) ^ τ) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hpow
  have hlim : Tendsto (fun t : ℝ ↦ 1 - (1 + (t / s) ^ τ) ^ (-α)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 + (t / s) ^ τ) ^ (-α)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp hbase
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (ite_eq_left ht).symm

private lemma continuousWithinAt_burrAuxCDF_zero (α : ℝ) (hτ : 0 < τ) (s : ℝ) :
    ContinuousWithinAt (burrAuxCDF α τ s) (Ici 0) 0 := by
  have h0 : burrAuxCDF α τ s 0 = 0 := by simp [burrAuxCDF]
  have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
    ext t
    simp [le_iff_eq_or_lt, eq_comm]
  rw [ContinuousWithinAt, h0, hIci, nhdsWithin_insert, tendsto_sup]
  exact ⟨by simpa [h0] using tendsto_pure_nhds (burrAuxCDF α τ s) 0,
    tendsto_burrAuxCDF_nhdsGT_zero α hτ s⟩

private lemma tendsto_burrAuxCDF_atTop (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) :
    Tendsto (burrAuxCDF α τ s) atTop (𝓝 1) := by
  have hbase : Tendsto (fun t : ℝ ↦ 1 + (t / s) ^ τ) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1
      ((tendsto_rpow_atTop hτ).comp (tendsto_id.atTop_div_const hs))
  have hlim : Tendsto (fun t : ℝ ↦ 1 - (1 + (t / s) ^ τ) ^ (-α)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop hα).comp hbase)
  refine hlim.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  exact (ite_eq_left ht).symm

/-- The real Burr density is Lebesgue integrable for all parameters `α, τ, s : ℝ`. -/
theorem integrable_burrPDFReal (α τ s : ℝ) : Integrable (burrPDFReal α τ s) := by
  by_cases hvalid : 0 < α ∧ 0 < τ ∧ 0 < s
  · rcases hvalid with ⟨hα, hτ, hs⟩
    have hIoi : IntegrableOn (burrPDFReal α τ s) (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_burrAuxCDF_zero α hτ s)
        (fun t ht ↦ hasDerivAt_burrAuxCDF hα hτ hs ht)
        (fun t _ ↦ burrPDFReal_nonneg α τ s t)
        (tendsto_burrAuxCDF_atTop hα hτ hs)
    refine (integrableOn_iff_integrable_of_support_subset fun y hy ↦ ?_).mp hIoi
    by_contra hy'
    exact hy (burrPDFReal_of_nonpos (not_lt.mp hy') α τ s)
  · have hzero : burrPDFReal α τ s = fun _ ↦ 0 := funext fun z ↦ burrPDFReal_of_not_pos hvalid z
    rw [hzero]
    exact integrable_zero ℝ ℝ volume

/-- For `0 < α`, `0 < τ`, `0 < s`, and `0 < x`, the integral of `burrPDFReal α τ s` on `(0, x]`
equals `1 - (1 + (x / s) ^ τ) ^ (-α)`. -/
theorem integral_burrPDFReal_Ioc_zero (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioc 0 x, burrPDFReal α τ s t = 1 - (1 + (x / s) ^ τ) ^ (-α) := by
  have hcont : ContinuousOn (burrAuxCDF α τ s) (Icc 0 x) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact (continuousWithinAt_burrAuxCDF_zero α hτ s).mono Icc_subset_Ici_self
    · exact (hasDerivAt_burrAuxCDF hα hτ hs ht0).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Ioo 0 x, HasDerivAt (burrAuxCDF α τ s) (burrPDFReal α τ s t) t :=
    fun t ht ↦ hasDerivAt_burrAuxCDF hα hτ hs ht.1
  have hint : IntervalIntegrable (burrPDFReal α τ s) volume 0 x :=
    (integrable_burrPDFReal α τ s).intervalIntegrable
  rw [← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hcont hderiv hint]
  simp [burrAuxCDF, hx]

/-- For positive parameters, `burrPDFReal α τ s` integrates to `1` over `ℝ`. -/
theorem integral_burrPDFReal (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) :
    ∫ t, burrPDFReal α τ s t = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
      (fun t ht ↦ burrPDFReal_of_nonpos (not_lt.mp ht) α τ s),
    integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_burrAuxCDF_zero α hτ s)
      (fun t ht ↦ hasDerivAt_burrAuxCDF hα hτ hs ht)
      (fun t _ ↦ burrPDFReal_nonneg α τ s t)
      (tendsto_burrAuxCDF_atTop hα hτ hs)]
  simp [burrAuxCDF]

/-- For positive parameters, `burrPDF α τ s` has Lebesgue integral `1`. -/
theorem lintegral_burrPDF_eq_one (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) :
    ∫⁻ t, burrPDF α τ s t = 1 := by
  simp_rw [burrPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_burrPDFReal α τ s)
      (ae_of_all _ fun t ↦ burrPDFReal_nonneg α τ s t),
    integral_burrPDFReal hα hτ hs, ENNReal.ofReal_one]

/-- For positive parameters, `burrMeasure α τ s` is a probability measure. -/
theorem isProbabilityMeasure_burrMeasure (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) :
    IsProbabilityMeasure (burrMeasure α τ s) := by
  constructor
  rw [burrMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_burrPDF_eq_one hα hτ hs]

/-- `burrMeasure α τ s` is a probability measure iff all three parameters are positive. -/
@[simp]
theorem isProbabilityMeasure_burrMeasure_iff :
    IsProbabilityMeasure (burrMeasure α τ s) ↔ 0 < α ∧ 0 < τ ∧ 0 < s := by
  constructor
  · intro hp
    by_contra h
    rw [burrMeasure_of_not_pos h] at hp
    have hone : (0 : Measure ℝ) Set.univ = 1 :=
      @IsProbabilityMeasure.measure_univ ℝ _ (0 : Measure ℝ) hp
    have hzero_eq_one : (0 : ℝ≥0∞) = 1 := hone
    exact zero_ne_one hzero_eq_one
  · rintro ⟨hα, hτ, hs⟩
    exact isProbabilityMeasure_burrMeasure hα hτ hs

/-- Every Burr measure is finite, including the zero measure at invalid parameters. -/
instance instIsFiniteMeasureBurrMeasure (α τ s : ℝ) :
    IsFiniteMeasure (burrMeasure α τ s) := by
  by_cases h : 0 < α ∧ 0 < τ ∧ 0 < s
  · let _ : IsProbabilityMeasure (burrMeasure α τ s) :=
      isProbabilityMeasure_burrMeasure h.1 h.2.1 h.2.2
    infer_instance
  · rw [burrMeasure_of_not_pos h]
    infer_instance

private lemma measureReal_burrMeasure {S : Set ℝ} (hS : MeasurableSet S) :
    (burrMeasure α τ s).real S = ∫ y in S, burrPDFReal α τ s y := by
  rw [burrMeasure_def, funext (burrPDF_eq_ofReal α τ s)]
  exact TauCeti.MeasureTheory.measureReal_withDensity_ofReal
    (ae_of_all _ (burrPDFReal_nonneg α τ s)) hS.nullMeasurableSet
    (integrable_burrPDFReal α τ s).aemeasurable.restrict

/-- On `(0, ∞)`, the CDF of `burrMeasure α τ s` equals `1 - (1 + (x / s) ^ τ) ^ (-α)`. -/
theorem cdf_burrMeasure_of_pos (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) {x : ℝ} (hx : 0 < x) :
    cdf (burrMeasure α τ s) x = 1 - (1 + (x / s) ^ τ) ^ (-α) := by
  let _ : IsProbabilityMeasure (burrMeasure α τ s) :=
    isProbabilityMeasure_burrMeasure hα hτ hs
  rw [cdf_eq_real, measureReal_burrMeasure measurableSet_Iic,
    (Iic_union_Ioc_eq_Iic hx.le).symm,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (integrable_burrPDFReal α τ s).integrableOn (integrable_burrPDFReal α τ s).integrableOn]
  have hzero : ∫ y in Iic (0 : ℝ), burrPDFReal α τ s y = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun y hy ↦
      burrPDFReal_of_nonpos hy α τ s)
  rw [hzero, zero_add, integral_burrPDFReal_Ioc_zero hα hτ hs hx]

/-- On `(-∞, 0]`, the CDF of `burrMeasure α τ s` vanishes. -/
theorem cdf_burrMeasure_of_nonpos (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) {x : ℝ} (hx : x ≤ 0) :
    cdf (burrMeasure α τ s) x = 0 := by
  let _ : IsProbabilityMeasure (burrMeasure α τ s) :=
    isProbabilityMeasure_burrMeasure hα hτ hs
  rw [cdf_eq_real, measureReal_burrMeasure measurableSet_Iic]
  exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun y hy ↦
    burrPDFReal_of_nonpos (hy.trans hx) α τ s)

/-- Closed-form CDF of `burrMeasure α τ s` on all of `ℝ`. -/
theorem cdf_burrMeasure_eq (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) (x : ℝ) :
    cdf (burrMeasure α τ s) x =
      if x ≤ 0 then 0 else 1 - (1 + (x / s) ^ τ) ^ (-α) := by
  split_ifs with hx
  · exact cdf_burrMeasure_of_nonpos hα hτ hs hx
  · exact cdf_burrMeasure_of_pos hα hτ hs (not_le.mp hx)

/-- On `[0, ∞)`, the survival function of `burrMeasure α τ s` is `(1 + (x / s) ^ τ) ^ (-α)`. -/
theorem one_sub_cdf_burrMeasure (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) :
    1 - cdf (burrMeasure α τ s) x = (1 + (x / s) ^ τ) ^ (-α) := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [cdf_burrMeasure_of_nonpos hα hτ hs le_rfl, zero_div, Real.zero_rpow hτ.ne', add_zero,
      Real.one_rpow, sub_zero]
  · rw [cdf_burrMeasure_of_pos hα hτ hs hpos, sub_sub_cancel]

/-- For positive parameters, the CDF of `burrMeasure α τ s` is continuous on `ℝ`. -/
theorem continuous_cdf_burrMeasure (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) :
    Continuous (cdf (burrMeasure α τ s)) := by
  let _ : IsProbabilityMeasure (burrMeasure α τ s) :=
    isProbabilityMeasure_burrMeasure hα hτ hs
  exact Measure.continuous_cdf_of_noAtoms (burrMeasure α τ s)

/-- For positive parameters, the CDF of `burrMeasure α τ s` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_cdf_burrMeasure (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) :
    StrictMonoOn (cdf (burrMeasure α τ s)) (Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
  have h1 : (a / s) ^ τ < (b / s) ^ τ :=
    Real.rpow_lt_rpow (div_nonneg ha0 hs.le) (div_lt_div_of_pos_right hab hs) hτ
  have h2 : (1 + (b / s) ^ τ) ^ (-α) < (1 + (a / s) ^ τ) ^ (-α) :=
    Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (neg_lt_zero.mpr hα)
  have hca : cdf (burrMeasure α τ s) a = 1 - (1 + (a / s) ^ τ) ^ (-α) := by
    linarith [one_sub_cdf_burrMeasure hα hτ hs ha0]
  rw [hca, cdf_burrMeasure_of_pos hα hτ hs hb0]
  linarith

/-- Closed-form lower quantile of `burrMeasure α τ s` at every interior level `u ∈ (0, 1)`. -/
theorem quantile_burrMeasure (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (burrMeasure α τ s).quantile u = s * ((1 - u) ^ (-1 / α) - 1) ^ (1 / τ) := by
  let _ : IsProbabilityMeasure (burrMeasure α τ s) :=
    isProbabilityMeasure_burrMeasure hα hτ hs
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hbase_gt1 : 1 < (1 - u) ^ (-1 / α) := by
    have hlt1 : 1 - u < 1 := by linarith [hu.1]
    have hexp : -1 / α < 0 := div_neg_of_neg_of_pos (by norm_num) hα
    rw [Real.one_lt_rpow_iff_of_pos h1u]
    exact Or.inr ⟨hlt1, hexp⟩
  have hsub_pos : 0 < (1 - u) ^ (-1 / α) - 1 := sub_pos.mpr hbase_gt1
  set q : ℝ := s * ((1 - u) ^ (-1 / α) - 1) ^ (1 / τ)
  have hq_pos : 0 < q := mul_pos hs (Real.rpow_pos_of_pos hsub_pos _)
  have hcdf_q : cdf (burrMeasure α τ s) q = u := by
    rw [cdf_burrMeasure_of_pos hα hτ hs hq_pos]
    have hqs : q / s = ((1 - u) ^ (-1 / α) - 1) ^ (1 / τ) := mul_div_cancel_left₀ _ hs.ne'
    rw [hqs, ← Real.rpow_mul hsub_pos.le, one_div_mul_cancel hτ.ne', Real.rpow_one,
      add_sub_cancel, ← Real.rpow_mul h1u.le,
      show (-1 / α) * (-α) = 1 by field_simp [hα.ne'], Real.rpow_one]
    ring
  refine (Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn (burrMeasure α τ s)
    ordConnected_Ici ?_ (continuous_cdf_burrMeasure hα hτ hs)
    (strictMonoOn_cdf_burrMeasure hα hτ hs) hu).mpr ⟨hq_pos.le, hcdf_q⟩
  filter_upwards [ae_pos_burrMeasure α τ s] with y hy
  exact hy.le

/-! ### Scaling and log-logistic specialization -/

/-- **Scaling of the Burr Type XII law.** Multiplying by `c > 0` multiplies the scale by `c`. -/
theorem map_mul_burrMeasure {c : ℝ} (hc : 0 < c) (α τ s : ℝ) :
    (burrMeasure α τ s).map (c * ·) = burrMeasure α τ (c * s) := by
  by_cases h : 0 < α ∧ 0 < τ ∧ 0 < s
  · rcases h with ⟨hα, hτ, hs⟩
    let _ : IsProbabilityMeasure (burrMeasure α τ s) :=
      isProbabilityMeasure_burrMeasure hα hτ hs
    let _ : IsProbabilityMeasure (burrMeasure α τ (c * s)) :=
      isProbabilityMeasure_burrMeasure hα hτ (mul_pos hc hs)
    have haff : (c * · : ℝ → ℝ) = fun y ↦ 0 + c * y := funext fun y ↦ (zero_add _).symm
    let _ : IsProbabilityMeasure ((burrMeasure α τ s).map (c * ·)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_const_mul c).aemeasurable).mpr inferInstance
    apply Measure.eq_of_cdf
    ext y
    rw [haff, TauCeti.Probability.cdf_map_affine_of_pos hc y, sub_zero,
      cdf_burrMeasure_eq hα hτ hs, cdf_burrMeasure_eq hα hτ (mul_pos hc hs)]
    by_cases hy : y ≤ 0
    · rw [ite_eq_left (div_nonpos_of_nonpos_of_nonneg hy hc.le), ite_eq_left hy]
    · have hy_pos : 0 < y := not_le.mp hy
      rw [ite_eq_right (not_le.mpr (div_pos hy_pos hc)), ite_eq_right hy, div_div, mul_comm c s]
  · have h' : ¬ (0 < α ∧ 0 < τ ∧ 0 < c * s) := fun h1 ↦
      h ⟨h1.1, h1.2.1, pos_of_mul_pos_right h1.2.2 hc.le⟩
    rw [burrMeasure_of_not_pos h, burrMeasure_of_not_pos h', Measure.map_zero]

/-- **Log-logistic specialization.** At shape `α = 1`, `burrMeasure 1 τ s` coincides with
`TauCeti.Probability.logLogisticMeasure s τ`. -/
theorem burrMeasure_one_eq_logLogisticMeasure (τ s : ℝ) :
    burrMeasure 1 τ s = TauCeti.Probability.logLogisticMeasure s τ := by
  by_cases h : 0 < τ ∧ 0 < s
  · rcases h with ⟨hτ, hs⟩
    let _ : IsProbabilityMeasure (burrMeasure 1 τ s) :=
      isProbabilityMeasure_burrMeasure one_pos hτ hs
    let _ : IsProbabilityMeasure (TauCeti.Probability.logLogisticMeasure s τ) :=
      TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hs hτ
    apply Measure.eq_of_cdf
    ext y
    rw [cdf_burrMeasure_eq one_pos hτ hs,
      TauCeti.Probability.cdf_logLogisticMeasure_eq hs hτ]
    split_ifs with hy
    · rfl
    · have hy_pos : 0 < y := not_le.mp hy
      have hys : 0 < y / s := div_pos hy_pos hs
      have hp : 0 < (y / s) ^ τ := Real.rpow_pos_of_pos hys τ
      rw [Real.rpow_neg_one, Real.rpow_neg hys.le]
      field_simp [hp.ne']
      ring
  · have h1 : ¬ (0 < (1 : ℝ) ∧ 0 < τ ∧ 0 < s) := fun h' ↦ h ⟨h'.2.1, h'.2.2⟩
    have h2 : ¬ (0 < s ∧ 0 < τ) := fun h' ↦ h ⟨h'.2, h'.1⟩
    rw [burrMeasure_of_not_pos h1, TauCeti.Probability.logLogisticMeasure_of_not_pos h2]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: `burrMeasure 2 3 1` is a Borel probability measure. -/
theorem exists_isProbabilityMeasure_burrMeasure :
    ∃ α τ s : ℝ, IsProbabilityMeasure (burrMeasure α τ s) :=
  ⟨2, 3, 1, isProbabilityMeasure_burrMeasure two_pos (by norm_num) one_pos⟩

/-- Sharpness witness: nonpositive shape or scale does not yield a probability measure. -/
theorem not_isProbabilityMeasure_burrMeasure_zero :
    ¬ IsProbabilityMeasure (burrMeasure 0 1 1) ∧
      ¬ IsProbabilityMeasure (burrMeasure 1 0 1) ∧
      ¬ IsProbabilityMeasure (burrMeasure 1 1 0) := by
  simp

end ProbabilityTheory
