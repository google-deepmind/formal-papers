module

public import Mathlib.Probability.CDF
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Bounded Pareto Distributions over ℝ

Defines the bounded Pareto probability density function, cumulative distribution function, and
probability measure on $[l, r] \subset (0, \infty)$ with shape parameter $\alpha \in \mathbb{R}$,
together with normalization, CDF evaluation, first and second moments, and truncated interval
integral formulas used in heavy-tailed queueing and size-based routing models.

## Main definitions
* `ProbabilityTheory.boundedParetoPDFReal`: real-valued density
  $f(x) = \frac{\alpha l^\alpha x^{-\alpha - 1}}{1 - (l/r)^\alpha}$ on $[l, r]$ and $0$ otherwise.
* `ProbabilityTheory.boundedParetoPDF`: `ℝ≥0∞`-valued density
  `ENNReal.ofReal ∘ boundedParetoPDFReal`.
* `ProbabilityTheory.boundedParetoMeasure`: probability measure on `ℝ` with density
  `boundedParetoPDF l r α` with respect to Lebesgue measure.
* `ProbabilityTheory.boundedParetoCDFReal`: closed-form cumulative distribution function
  $F(x) = \frac{1 - (l/x)^\alpha}{1 - (l/r)^\alpha}$ on $[l, r]$ ($0$ below $l$, $1$ above $r$).

## References

* E. Bachmat, J. Doncel, *Non-Asymptotic Performance Analysis of Size-Based Routing Policies*,
  arXiv:2012.03695 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory Real Set Filter

namespace ProbabilityTheory

section Definitions

/-- Real-valued probability density function of the bounded Pareto distribution on $[l, r]$ with
shape parameter $\alpha \in \mathbb{R}$. -/
noncomputable def boundedParetoPDFReal (l r α x : ℝ) : ℝ :=
  if l ≤ x ∧ x ≤ r then α * l ^ α * x ^ (-(α + 1)) / (1 - (l / r) ^ α) else 0

/-- Definitional unfolding of `ProbabilityTheory.boundedParetoPDFReal`. -/
lemma boundedParetoPDFReal_def (l r α x : ℝ) :
    boundedParetoPDFReal l r α x =
      if l ≤ x ∧ x ≤ r then α * l ^ α * x ^ (-(α + 1)) / (1 - (l / r) ^ α) else 0 := rfl

/-- `ℝ≥0∞`-valued probability density function of the bounded Pareto distribution on $[l, r]$. -/
noncomputable def boundedParetoPDF (l r α x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (boundedParetoPDFReal l r α x)

/-- Definitional unfolding of `ProbabilityTheory.boundedParetoPDF`. -/
lemma boundedParetoPDF_def (l r α x : ℝ) :
    boundedParetoPDF l r α x = ENNReal.ofReal (boundedParetoPDFReal l r α x) := rfl

/-- The bounded Pareto probability measure on `ℝ` supported on $[l, r]$ with shape $\alpha$. -/
noncomputable def boundedParetoMeasure (l r α : ℝ) : Measure ℝ :=
  volume.withDensity (boundedParetoPDF l r α)

/-- Definitional unfolding of `ProbabilityTheory.boundedParetoMeasure`. -/
lemma boundedParetoMeasure_def (l r α : ℝ) :
    boundedParetoMeasure l r α = volume.withDensity (boundedParetoPDF l r α) := rfl

/-- Closed-form cumulative distribution function of the bounded Pareto distribution on $[l, r]$. -/
noncomputable def boundedParetoCDFReal (l r α x : ℝ) : ℝ :=
  if x < l then 0 else if x ≤ r then (1 - (l / x) ^ α) / (1 - (l / r) ^ α) else 1

/-- Definitional unfolding of `ProbabilityTheory.boundedParetoCDFReal`. -/
lemma boundedParetoCDFReal_def (l r α x : ℝ) :
    boundedParetoCDFReal l r α x =
      if x < l then 0 else if x ≤ r then (1 - (l / x) ^ α) / (1 - (l / r) ^ α) else 1 := rfl

end Definitions

section BasicProperties

@[simp, grind =]
lemma boundedParetoPDFReal_of_mem_Icc {l r α x : ℝ} (hx : x ∈ Icc l r) :
    boundedParetoPDFReal l r α x = α * l ^ α * x ^ (-(α + 1)) / (1 - (l / r) ^ α) :=
  ite_eq_left hx

@[simp, grind =]
lemma boundedParetoPDFReal_of_lt {l r α x : ℝ} (hx : x < l) :
    boundedParetoPDFReal l r α x = 0 :=
  ite_eq_right fun h ↦ not_lt.mpr h.1 hx

@[simp, grind =]
lemma boundedParetoPDFReal_of_gt {l r α x : ℝ} (hx : r < x) :
    boundedParetoPDFReal l r α x = 0 :=
  ite_eq_right fun h ↦ not_lt.mpr h.2 hx

@[simp, grind =]
lemma boundedParetoPDF_of_lt {l r α x : ℝ} (hx : x < l) :
    boundedParetoPDF l r α x = 0 := by
  simp [boundedParetoPDF_def, boundedParetoPDFReal_of_lt hx]

@[simp, grind =]
lemma boundedParetoPDF_of_gt {l r α x : ℝ} (hx : r < x) :
    boundedParetoPDF l r α x = 0 := by
  simp [boundedParetoPDF_def, boundedParetoPDFReal_of_gt hx]

@[fun_prop]
lemma measurable_boundedParetoPDFReal (l r α : ℝ) : Measurable (boundedParetoPDFReal l r α) := by
  unfold boundedParetoPDFReal
  refine Measurable.ite measurableSet_Icc ?_ measurable_const
  exact ((measurable_id.pow_const _).const_mul _).div_const _

@[fun_prop]
lemma stronglyMeasurable_boundedParetoPDFReal (l r α : ℝ) :
    StronglyMeasurable (boundedParetoPDFReal l r α) :=
  (measurable_boundedParetoPDFReal l r α).stronglyMeasurable

@[fun_prop]
lemma measurable_boundedParetoPDF (l r α : ℝ) : Measurable (boundedParetoPDF l r α) :=
  (measurable_boundedParetoPDFReal l r α).ennreal_ofReal

private lemma one_sub_div_rpow_ne_zero {l r α : ℝ} (hl : 0 < l) (hlr : l < r) (hα : α ≠ 0) :
    1 - (l / r) ^ α ≠ 0 := by
  have hlr_pos : 0 < l / r := div_pos hl (hl.trans hlr)
  have hlr_lt_one : l / r < 1 := (div_lt_one (hl.trans hlr)).mpr hlr
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · exact sub_ne_zero.mpr
      (one_lt_rpow_of_pos_of_lt_one_of_neg hlr_pos hlr_lt_one hneg).ne
  · exact sub_ne_zero.mpr (rpow_lt_one hlr_pos.le hlr_lt_one hpos).ne'

private lemma div_pos_of_pos_of_lt_of_ne_zero {l r α : ℝ} (hl : 0 < l) (hlr : l < r)
    (hα : α ≠ 0) : 0 < α / (1 - (l / r) ^ α) := by
  have hlr_pos : 0 < l / r := div_pos hl (hl.trans hlr)
  have hlr_lt_one : l / r < 1 := (div_lt_one (hl.trans hlr)).mpr hlr
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hpow : 1 < (l / r) ^ α := one_lt_rpow_of_pos_of_lt_one_of_neg hlr_pos hlr_lt_one hneg
    exact div_pos_of_neg_of_neg hneg (sub_neg.mpr hpow)
  · have hpow : (l / r) ^ α < 1 := rpow_lt_one hlr_pos.le hlr_lt_one hpos
    exact div_pos hpos (sub_pos.mpr hpow)

/-- For `0 < l < r` and `α ≠ 0`, `boundedParetoPDFReal l r α x` is everywhere nonnegative. -/
lemma boundedParetoPDFReal_nonneg {l r α : ℝ} (hl : 0 < l) (hlr : l < r) (hα : α ≠ 0) (x : ℝ) :
    0 ≤ boundedParetoPDFReal l r α x := by
  rw [boundedParetoPDFReal_def]
  split_ifs with hx
  · have hx_pos : 0 < x := hl.trans_le hx.1
    have hq := div_pos_of_pos_of_lt_of_ne_zero hl hlr hα
    have hrew : α * l ^ α * x ^ (-(α + 1)) / (1 - (l / r) ^ α) =
        (α / (1 - (l / r) ^ α)) * (l ^ α * x ^ (-(α + 1))) := by ring
    rw [hrew]
    positivity
  · exact le_rfl

/-- For `0 < l < r`, `α ≠ 0`, and `x ∈ [l, r]`, `boundedParetoPDFReal l r α x` is strictly
positive. -/
lemma boundedParetoPDFReal_pos {l r α x : ℝ} (hl : 0 < l) (hlr : l < r) (hα : α ≠ 0)
    (hx : x ∈ Icc l r) : 0 < boundedParetoPDFReal l r α x := by
  rw [boundedParetoPDFReal_of_mem_Icc hx]
  have hx_pos : 0 < x := hl.trans_le hx.1
  have hq := div_pos_of_pos_of_lt_of_ne_zero hl hlr hα
  have hrew : α * l ^ α * x ^ (-(α + 1)) / (1 - (l / r) ^ α) =
      (α / (1 - (l / r) ^ α)) * (l ^ α * x ^ (-(α + 1))) := by ring
  rw [hrew]
  positivity

end BasicProperties

section NormalizationAndCDF

private lemma integral_rpow_Ioc {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : p ≠ -1) :
    ∫ x in Ioc a b, x ^ p = (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
  rw [← intervalIntegral.integral_of_le hab]
  exact integral_rpow (Or.inr ⟨hp, notMem_uIcc_of_lt ha (ha.trans_le hab)⟩)

private lemma integral_boundedParetoPDFReal_Ioc {l r α a b : ℝ} (hl : 0 < l)
    (hα : α ≠ 0) (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    ∫ x in Ioc a b, boundedParetoPDFReal l r α x =
      ((l / a) ^ α - (l / b) ^ α) / (1 - (l / r) ^ α) := by
  have hcongr : EqOn (boundedParetoPDFReal l r α)
      (fun x ↦ (α * l ^ α / (1 - (l / r) ^ α)) * x ^ (-(α + 1))) (Ioc a b) := by
    intro x hx
    rw [boundedParetoPDFReal_of_mem_Icc ⟨ha.trans hx.1.le, hx.2.trans hb⟩]
    ring
  have hp_ne : -(α + 1) ≠ -1 := by intro h; apply hα; linarith
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
    integral_rpow_Ioc (hl.trans_le ha) hab hp_ne]
  have hp1 : -(α + 1) + 1 = -α := by ring
  rw [hp1]
  have ha_pos : 0 < a := hl.trans_le ha
  have hb_pos : 0 < b := ha_pos.trans_le hab
  have ha_div : (l / a) ^ α = l ^ α * a ^ (-α) := by
    rw [div_rpow hl.le ha_pos.le, div_eq_mul_inv, rpow_neg ha_pos.le]
  have hb_div : (l / b) ^ α = l ^ α * b ^ (-α) := by
    rw [div_rpow hl.le hb_pos.le, div_eq_mul_inv, rpow_neg hb_pos.le]
  rw [ha_div, hb_div]
  field_simp [hα]
  ring

private lemma integrableOn_boundedParetoPDFReal_Ioc {l r α : ℝ} (hl : 0 < l) :
    IntegrableOn (boundedParetoPDFReal l r α) (Ioc l r) := by
  have hcont : ContinuousOn (fun x ↦ α * l ^ α * x ^ (-(α + 1)) / (1 - (l / r) ^ α)) (Icc l r) :=
    ((continuousOn_id.rpow_const fun _ (hx : _ ∈ Icc l r) ↦ Or.inl (hl.trans_le hx.1).ne').const_mul
      _).div_const _
  exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
    (fun _ hx ↦ (boundedParetoPDFReal_of_mem_Icc (Ioc_subset_Icc_self hx)).symm)
    measurableSet_Ioc

/-- The bounded Pareto PDF integrates to `1` over `ℝ` when `0 < l < r` and `α ≠ 0`. -/
@[simp]
theorem lintegral_boundedParetoPDF_eq_one {l r α : ℝ} (hl : 0 < l) (hlr : l < r) (hα : α ≠ 0) :
    ∫⁻ x, boundedParetoPDF l r α x = 1 := by
  have hnonneg : ∀ x, 0 ≤ boundedParetoPDFReal l r α x := boundedParetoPDFReal_nonneg hl hlr hα
  have hint_eq : ∫⁻ x, boundedParetoPDF l r α x =
      ENNReal.ofReal (∫ x in Ioc l r, boundedParetoPDFReal l r α x) := by
    have hcompl : ∫⁻ x in (Ioc l r)ᶜ, boundedParetoPDF l r α x = 0 := by
      rw [setLIntegral_eq_zero_iff measurableSet_Ioc.compl (measurable_boundedParetoPDF l r α)]
      have hae : ∀ᵐ x : ℝ ∂volume, x ≠ l := ae_iff.mpr (by simp)
      filter_upwards [hae] with x hx1 hx
      rw [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hle | hgt
      · exact boundedParetoPDF_of_lt (lt_of_le_of_ne hle hx1)
      · exact boundedParetoPDF_of_gt hgt
    rw [← lintegral_add_compl _ measurableSet_Ioc, hcompl, add_zero]
    change ∫⁻ x in Ioc l r, ENNReal.ofReal (boundedParetoPDFReal l r α x) =
      ENNReal.ofReal (∫ x in Ioc l r, boundedParetoPDFReal l r α x)
    exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_boundedParetoPDFReal_Ioc hl)
      (Filter.Eventually.of_forall fun x ↦ hnonneg x)).symm
  rw [hint_eq, integral_boundedParetoPDFReal_Ioc hl hα le_rfl hlr.le le_rfl,
    div_self hl.ne', one_rpow, div_self (one_sub_div_rpow_ne_zero hl hlr hα), ENNReal.ofReal_one]

/-- For `0 < l < r` and `α ≠ 0`, `boundedParetoMeasure l r α` is a probability measure. -/
theorem isProbabilityMeasure_boundedParetoMeasure {l r α : ℝ} (hl : 0 < l) (hlr : l < r)
    (hα : α ≠ 0) : IsProbabilityMeasure (boundedParetoMeasure l r α) where
  measure_univ := by
    rw [boundedParetoMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact lintegral_boundedParetoPDF_eq_one hl hlr hα

/-- The bounded Pareto measure assigns zero mass to `(-∞, l)`. -/
@[simp]
theorem boundedParetoMeasure_Iio_left (l r α : ℝ) :
    boundedParetoMeasure l r α (Iio l) = 0 := by
  rw [boundedParetoMeasure_def, withDensity_apply _ measurableSet_Iio,
    setLIntegral_eq_zero_iff measurableSet_Iio (measurable_boundedParetoPDF l r α)]
  exact Filter.Eventually.of_forall fun _ hx ↦ boundedParetoPDF_of_lt hx

/-- The bounded Pareto measure assigns zero mass to `(r, ∞)`. -/
@[simp]
theorem boundedParetoMeasure_Ioi_right (l r α : ℝ) :
    boundedParetoMeasure l r α (Ioi r) = 0 := by
  rw [boundedParetoMeasure_def, withDensity_apply _ measurableSet_Ioi,
    setLIntegral_eq_zero_iff measurableSet_Ioi (measurable_boundedParetoPDF l r α)]
  exact Filter.Eventually.of_forall fun _ hx ↦ boundedParetoPDF_of_gt hx

/-- The bounded Pareto measure is atomless (`μ {x} = 0` for all `x : ℝ`). -/
@[simp]
theorem boundedParetoMeasure_singleton (l r α x : ℝ) :
    boundedParetoMeasure l r α {x} = 0 := by
  rw [boundedParetoMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    setLIntegral_measure_zero {x} _ Real.volume_singleton]

/-- Closed-form evaluation of `cdf (boundedParetoMeasure l r α) x` for `0 < l < r` and `α ≠ 0`. -/
theorem cdf_boundedParetoMeasure {l r α : ℝ} (hl : 0 < l) (hlr : l < r) (hα : α ≠ 0) (x : ℝ) :
    cdf (boundedParetoMeasure l r α) x = boundedParetoCDFReal l r α x := by
  have : IsProbabilityMeasure (boundedParetoMeasure l r α) :=
    isProbabilityMeasure_boundedParetoMeasure hl hlr hα
  rw [boundedParetoCDFReal_def]
  split_ifs with hlt hle
  · rw [cdf_eq_real, measureReal_def]
    have hsub : Iic x ⊆ Iio l := Iic_subset_Iio.mpr hlt
    rw [measure_mono_null hsub (boundedParetoMeasure_Iio_left l r α)]
    simp
  · have hlx : l ≤ x := not_lt.mp hlt
    rw [cdf_eq_real, measureReal_def, boundedParetoMeasure_def,
      withDensity_apply _ measurableSet_Iic]
    have hsplit : Iic x = Iic l ∪ Ioc l x := (Iic_union_Ioc_eq_Iic hlx).symm
    have hdisj : Disjoint (Iic l) (Ioc l x) := Iic_disjoint_Ioc le_rfl
    rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
    have hleft : ∫⁻ y in Iic l, boundedParetoPDF l r α y = 0 := by
      rw [← Iio_union_right, lintegral_union (measurableSet_singleton l)
        (disjoint_singleton_right.mpr (lt_irrefl l)),
        setLIntegral_measure_zero {l} _ Real.volume_singleton]
      have h1 : ∫⁻ y in Iio l, boundedParetoPDF l r α y = 0 := by
        rw [setLIntegral_eq_zero_iff measurableSet_Iio (measurable_boundedParetoPDF l r α)]
        exact Filter.Eventually.of_forall fun _ hy ↦ boundedParetoPDF_of_lt hy
      simp [h1]
    rw [hleft, zero_add]
    change (∫⁻ y in Ioc l x, ENNReal.ofReal (boundedParetoPDFReal l r α y)).toReal =
      (1 - (l / x) ^ α) / (1 - (l / r) ^ α)
    rw [← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ boundedParetoPDFReal_nonneg hl hlr hα _)
      (stronglyMeasurable_boundedParetoPDFReal l r α).aestronglyMeasurable,
      integral_boundedParetoPDFReal_Ioc hl hα le_rfl hlx hle, div_self hl.ne', one_rpow]
  · push Not at hlt hle
    rw [cdf_eq_real, measureReal_def]
    have hcompl : (Iic x)ᶜ ⊆ Ioi r := by
      intro y hy
      rw [mem_compl_iff, mem_Iic, not_le] at hy
      exact hle.trans hy
    have huniv : boundedParetoMeasure l r α (Iic x) = 1 := by
      have hadd := measure_add_measure_compl (s := Iic x) (μ := boundedParetoMeasure l r α)
        measurableSet_Iic
      rw [measure_univ, measure_mono_null hcompl (boundedParetoMeasure_Ioi_right l r α),
        add_zero] at hadd
      exact hadd
    rw [huniv]
    simp

end NormalizationAndCDF

section MomentsAndAlphaOne

/-- Integral of `boundedParetoPDFReal 1 r 1` over `(a, b]` for `1 ≤ a ≤ b ≤ r`. -/
theorem setIntegral_boundedParetoPDFReal_one {r a b : ℝ} (hr : 1 < r) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ r) :
    ∫ x in Ioc a b, boundedParetoPDFReal 1 r 1 x = (1 / a - 1 / b) / (1 - 1 / r) := by
  have _ := hr
  have h := integral_boundedParetoPDFReal_Ioc zero_lt_one one_ne_zero ha hab hb
  simpa only [rpow_one] using h

/-- First-moment integral $\int_a^b x f(x)\,dx = \frac{\ln b - \ln a}{1 - 1/r}$ for the bounded
Pareto density with `l = 1` and `α = 1`. -/
theorem setIntegral_mul_id_boundedParetoPDFReal_one {r a b : ℝ} (hr : 1 < r) (ha : 1 ≤ a)
    (hab : a ≤ b) (hb : b ≤ r) :
    ∫ x in Ioc a b, x * boundedParetoPDFReal 1 r 1 x = (Real.log b - Real.log a) / (1 - 1 / r) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have congr_fn : EqOn (fun x ↦ x * boundedParetoPDFReal 1 r 1 x)
      (fun x ↦ (1 - 1 / r)⁻¹ * x⁻¹) (Ioc a b) := by
    intro x hx
    dsimp only
    have hx_pos : 0 < x := ha_pos.trans hx.1
    rw [boundedParetoPDFReal_of_mem_Icc ⟨ha.trans hx.1.le, hx.2.trans hb⟩]
    have hpow : x ^ (-(1 + 1 : ℝ)) = (x ^ (2 : ℕ))⁻¹ := by
      norm_num [rpow_neg hx_pos.le, rpow_two]
    rw [one_mul, one_rpow, rpow_one, hpow, div_eq_mul_inv]
    field_simp [hx_pos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioc congr_fn, integral_const_mul,
    ← intervalIntegral.integral_of_le hab,
    integral_inv (notMem_uIcc_of_lt ha_pos (ha_pos.trans_le hab)),
    Real.log_div (ha_pos.trans_le hab).ne' ha_pos.ne']
  ring

/-- Second-moment integral $\int_a^b x^2 f(x)\,dx = \frac{b - a}{1 - 1/r}$ for the bounded Pareto
density with `l = 1` and `α = 1`. -/
theorem setIntegral_mul_sq_boundedParetoPDFReal_one {r a b : ℝ} (hr : 1 < r) (ha : 1 ≤ a)
    (hab : a ≤ b) (hb : b ≤ r) :
    ∫ x in Ioc a b, x ^ 2 * boundedParetoPDFReal 1 r 1 x = (b - a) / (1 - 1 / r) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have congr_fn : EqOn (fun x ↦ x ^ 2 * boundedParetoPDFReal 1 r 1 x)
      (fun _ ↦ (1 - 1 / r)⁻¹) (Ioc a b) := by
    intro x hx
    dsimp only
    have hx_pos : 0 < x := ha_pos.trans hx.1
    rw [boundedParetoPDFReal_of_mem_Icc ⟨ha.trans hx.1.le, hx.2.trans hb⟩]
    have hpow : x ^ (-(1 + 1 : ℝ)) = (x ^ (2 : ℕ))⁻¹ := by
      norm_num [rpow_neg hx_pos.le, rpow_two]
    rw [one_mul, one_rpow, rpow_one, hpow, div_eq_mul_inv]
    field_simp [hx_pos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioc congr_fn, setIntegral_const,
    Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
  ring

/-- Mean $\int x\,d(\mathrm{boundedParetoMeasure}\ 1\ r\ 1) = \frac{\ln r}{1 - 1/r}$ for `r > 1`. -/
theorem integral_id_boundedParetoMeasure_one {r : ℝ} (hr : 1 < r) :
    ∫ x, x ∂(boundedParetoMeasure 1 r 1) = Real.log r / (1 - 1 / r) := by
  rw [boundedParetoMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_boundedParetoPDF 1 r 1)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun x ↦ (boundedParetoPDF 1 r 1 x).toReal • x) =ᵐ[volume]
      (Ioc 1 r).indicator (fun x ↦ x * boundedParetoPDFReal 1 r 1 x) := by
    have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hae] with x hx1
    rw [boundedParetoPDF_def, ENNReal.toReal_ofReal
      (boundedParetoPDFReal_nonneg zero_lt_one hr one_ne_zero x)]
    by_cases hx : x ∈ Ioc 1 r
    · simp [hx, smul_eq_mul, mul_comm]
    · simp only [hx, not_false_eq_true, indicator_of_notMem, smul_eq_mul, mul_eq_zero]
      left
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hle | hgt
      · exact boundedParetoPDFReal_of_lt (lt_of_le_of_ne hle hx1)
      · exact boundedParetoPDFReal_of_gt hgt
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioc,
    setIntegral_mul_id_boundedParetoPDFReal_one hr le_rfl hr.le le_rfl, Real.log_one, sub_zero]

/-- Mean $\int x\,d(\mathrm{boundedParetoMeasure}\ 1\ r\ \alpha) =
\frac{\alpha}{\alpha - 1}\frac{1 - (1/r)^{\alpha - 1}}{1 - (1/r)^\alpha}$ for `r > 1`, `α ≠ 0`,
and `α ≠ 1`. -/
theorem integral_id_boundedParetoMeasure {r α : ℝ} (hr : 1 < r) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ∫ x, x ∂(boundedParetoMeasure 1 r α) =
      (α / (α - 1)) * ((1 - (1 / r) ^ (α - 1)) / (1 - (1 / r) ^ α)) := by
  rw [boundedParetoMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_boundedParetoPDF 1 r α)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun x ↦ (boundedParetoPDF 1 r α x).toReal • x) =ᵐ[volume]
      (Ioc 1 r).indicator (fun x ↦ (α / (1 - (1 / r) ^ α)) * x ^ (-α)) := by
    have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hae] with x hx1
    rw [boundedParetoPDF_def, ENNReal.toReal_ofReal
      (boundedParetoPDFReal_nonneg zero_lt_one hr hα0 x)]
    by_cases hx : x ∈ Ioc 1 r
    · have hx_pos : 0 < x := zero_lt_one.trans hx.1
      simp only [hx, indicator_of_mem, smul_eq_mul]
      rw [boundedParetoPDFReal_of_mem_Icc ⟨hx.1.le, hx.2⟩, one_rpow, mul_one]
      have hpow : x ^ (-(α + 1)) * x = x ^ (-α) := by
        have h1 : x ^ (-(α + 1)) * x ^ (1 : ℝ) = x ^ (-(α + 1) + 1) :=
          (rpow_add hx_pos _ _).symm
        simpa using h1
      calc (α * x ^ (-(α + 1)) / (1 - (1 / r) ^ α)) * x
          = (α / (1 - (1 / r) ^ α)) * (x ^ (-(α + 1)) * x) := by ring
        _ = (α / (1 - (1 / r) ^ α)) * x ^ (-α) := by rw [hpow]
    · simp only [hx, not_false_eq_true, indicator_of_notMem, smul_eq_mul, mul_eq_zero]
      left
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hle | hgt
      · exact boundedParetoPDFReal_of_lt (lt_of_le_of_ne hle hx1)
      · exact boundedParetoPDFReal_of_gt hgt
  have hp_ne : -α ≠ -1 := by intro h; apply hα1; linarith
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioc, integral_const_mul,
    integral_rpow_Ioc zero_lt_one hr.le hp_ne]
  have hp1 : -α + 1 = -(α - 1) := by ring
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  rw [hp1, one_rpow, div_rpow zero_le_one hr0, one_rpow, rpow_neg hr0]
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  field_simp [hsub]
  have hrpow : r ^ (α - 1) * (1 - (1 / r) ^ (α - 1)) = r ^ (α - 1) - 1 := by
    rw [mul_sub, mul_one, ← mul_rpow hr0 (div_nonneg zero_le_one hr0),
      mul_one_div_cancel (zero_lt_one.trans hr).ne', one_rpow]
  rw [hrpow]
  ring

/-- `id` belongs to `Lp id 2 (boundedParetoMeasure 1 r 1)` for `r > 1`. -/
theorem memLp_id_two_boundedParetoMeasure_one {r : ℝ} (hr : 1 < r) :
    MemLp id 2 (boundedParetoMeasure 1 r 1) := by
  have : IsProbabilityMeasure (boundedParetoMeasure 1 r 1) :=
    isProbabilityMeasure_boundedParetoMeasure zero_lt_one hr one_ne_zero
  refine MemLp.of_bound aestronglyMeasurable_id r ?_
  have hsupp : boundedParetoMeasure 1 r 1 (Icc 1 r)ᶜ = 0 := by
    have hunion : (Icc (1 : ℝ) r)ᶜ = Iio 1 ∪ Ioi r := by
      ext x
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
    rw [hunion, measure_union_null (boundedParetoMeasure_Iio_left 1 r 1)
      (boundedParetoMeasure_Ioi_right 1 r 1)]
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hsupp
  simp only [mem_ofPred_eq, not_le, id_eq, Real.norm_eq_abs] at hx
  simp only [mem_compl_iff, mem_Icc, not_and_or, not_le]
  by_cases hx1 : x < 1
  · exact Or.inl hx1
  · right
    rwa [abs_of_nonneg (zero_le_one.trans (not_lt.mp hx1))] at hx

/-- Second moment $\int x^2\,d(\mathrm{boundedParetoMeasure}\ 1\ r\ 1) = \frac{r - 1}{1 - 1/r} = r$
for `r > 1`. -/
theorem integral_sq_boundedParetoMeasure_one {r : ℝ} (hr : 1 < r) :
    ∫ x, x ^ 2 ∂(boundedParetoMeasure 1 r 1) = r := by
  rw [boundedParetoMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_boundedParetoPDF 1 r 1)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun x ↦ (boundedParetoPDF 1 r 1 x).toReal • x ^ 2) =ᵐ[volume]
      (Ioc 1 r).indicator (fun x ↦ x ^ 2 * boundedParetoPDFReal 1 r 1 x) := by
    have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hae] with x hx1
    rw [boundedParetoPDF_def, ENNReal.toReal_ofReal
      (boundedParetoPDFReal_nonneg zero_lt_one hr one_ne_zero x)]
    by_cases hx : x ∈ Ioc 1 r
    · simp [hx, smul_eq_mul, mul_comm]
    · simp only [hx, not_false_eq_true, indicator_of_notMem, smul_eq_mul, mul_eq_zero]
      left
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hle | hgt
      · exact boundedParetoPDFReal_of_lt (lt_of_le_of_ne hle hx1)
      · exact boundedParetoPDFReal_of_gt hgt
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioc,
    setIntegral_mul_sq_boundedParetoPDFReal_one hr le_rfl hr.le le_rfl]
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne'
  field_simp [hr_pos.ne', hr1]

end MomentsAndAlphaOne

end ProbabilityTheory
