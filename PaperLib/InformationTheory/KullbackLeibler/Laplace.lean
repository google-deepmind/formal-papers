module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Kullback–Leibler Divergence of Univariate Laplace Distributions

This module establishes closed-form formulas and parameter sensitivity for the Kullback–Leibler
divergence (`InformationTheory.klDiv`) between univariate real Laplace Borel probability measures
`TauCeti.Probability.laplaceMeasure m b` with location `m : ℝ` and positive scale `b > 0`, verified
under standard Lean axioms.

## Main declarations

* `InformationTheory.laplaceMeasure_absolutelyContinuous_laplaceMeasure`: absolute continuity
  of any Laplace measure with respect to any nondegenerate univariate Laplace measure.
* `InformationTheory.llr_laplaceMeasure_ae_volume`, `InformationTheory.llr_laplaceMeasure_ae`:
  piecewise-linear log-likelihood ratio formula
  `x ↦ Real.log (b₂ / b₁) - |x - m₁| / b₁ + |x - m₂| / b₂` holding Lebesgue-almost everywhere and
  `laplaceMeasure m₁ b₁`-almost everywhere.
* `InformationTheory.integrable_abs_sub_laplaceMeasure`,
  `InformationTheory.integral_abs_sub_laplaceMeasure`: integrability and exact first absolute
  moment `∫ x, |x - c| ∂laplaceMeasure m b = |m - c| + b * Real.exp (-|m - c| / b)` around an
  arbitrary center `c : ℝ`.
* `InformationTheory.integrable_llr_laplaceMeasure`,
  `InformationTheory.klDiv_laplaceMeasure_ne_top`,
  `InformationTheory.toReal_klDiv_laplaceMeasure`,
  `InformationTheory.klDiv_laplaceMeasure`: integrability of the log-likelihood ratio, finiteness
  of `klDiv (laplaceMeasure m₁ b₁) (laplaceMeasure m₂ b₂)`, and closed-form real and
  extended-nonnegative evaluations.
* `InformationTheory.toReal_klDiv_laplaceMeasure_same_scale`,
  `InformationTheory.klDiv_laplaceMeasure_same_scale`: equal-scale specialization
  `|m₁ - m₂| / b + Real.exp (-|m₁ - m₂| / b) - 1`.
* `InformationTheory.klDiv_laplaceMeasure_shift`: translation invariance in the location parameters.
* `InformationTheory.klDiv_laplaceMeasure_strictAnti_scale`: strict monotonicity in the common
  scale parameter when `m₁ ≠ m₂`.
* `InformationTheory.exists_klDiv_laplaceMeasure_pos_and_zero`: non-vacuity witness exhibiting
  both strictly positive finite divergence (`m₁ ≠ m₂`) and zero divergence (`m₁ = m₂`).

## References

* Qihong Wu, Jinchuan Tang, Shuping Dang, Gaojie Chen, *Data Privacy and Utility Trade-Off Based
  on Mutual Information Neural Estimator*, arXiv:2112.09651 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Real Set TauCeti.Probability
open scoped ENNReal Topology

namespace InformationTheory

/-! ### Mutual absolute continuity and log-likelihood ratio -/

section Llr

private lemma laplaceMeasure_absolutelyContinuous (m b : ℝ) :
    laplaceMeasure m b ≪ volume := by
  rw [laplaceMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous volume (laplacePDF m b)

private lemma volume_absolutelyContinuous_laplaceMeasure (m : ℝ) {b : ℝ} (hb : 0 < b) :
    volume ≪ laplaceMeasure m b := by
  rw [laplaceMeasure_eq_withDensity]
  refine withDensity_absolutelyContinuous' (measurable_laplacePDF m b).aemeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [laplacePDF_of_pos hb]
  positivity

/-- For any location `m₁, m₂ : ℝ`, any scale `b₁ : ℝ`, and any positive scale `0 < b₂`,
`laplaceMeasure m₁ b₁` is absolutely continuous with respect to `laplaceMeasure m₂ b₂` (in
particular, when both `b₁` and `b₂` are positive, the two Laplace measures are mutually
absolutely continuous). -/
theorem laplaceMeasure_absolutelyContinuous_laplaceMeasure (m₁ m₂ b₁ : ℝ) {b₂ : ℝ}
    (hb₂ : 0 < b₂) :
    laplaceMeasure m₁ b₁ ≪ laplaceMeasure m₂ b₂ :=
  (laplaceMeasure_absolutelyContinuous m₁ b₁).trans
    (volume_absolutelyContinuous_laplaceMeasure m₂ hb₂)

/-- For positive scales `b₁` and `b₂`, the log-likelihood ratio between `laplaceMeasure m₁ b₁` and
`laplaceMeasure m₂ b₂` agrees Lebesgue-almost everywhere with
`x ↦ Real.log (b₂ / b₁) - |x - m₁| / b₁ + |x - m₂| / b₂`. -/
theorem llr_laplaceMeasure_ae_volume (m₁ m₂ : ℝ) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    llr (laplaceMeasure m₁ b₁) (laplaceMeasure m₂ b₂) =ᵐ[volume]
      fun x ↦ Real.log (b₂ / b₁) - |x - m₁| / b₁ + |x - m₂| / b₂ := by
  have := isProbabilityMeasure_laplaceMeasure hb₁ m₁
  have := isProbabilityMeasure_laplaceMeasure hb₂ m₂
  have hac₂ : volume ≪ laplaceMeasure m₂ b₂ :=
    volume_absolutelyContinuous_laplaceMeasure m₂ hb₂
  have hdiv : (laplaceMeasure m₁ b₁).rnDeriv (laplaceMeasure m₂ b₂) =ᵐ[volume]
      fun x ↦ (laplaceMeasure m₁ b₁).rnDeriv volume x /
        (laplaceMeasure m₂ b₂).rnDeriv volume x :=
    hac₂.ae_le (Measure.rnDeriv_eq_div (laplaceMeasure_absolutelyContinuous m₁ b₁)
      (laplaceMeasure_absolutelyContinuous m₂ b₂))
  filter_upwards [hdiv, rnDeriv_laplaceMeasure m₁ b₁, rnDeriv_laplaceMeasure m₂ b₂] with x hx h₁ h₂
  have hp₁ : 0 < laplacePDFReal m₁ b₁ x := laplacePDFReal_pos hb₁ m₁ x
  have hp₂ : 0 < laplacePDFReal m₂ b₂ x := laplacePDFReal_pos hb₂ m₂ x
  rw [llr, hx, h₁, h₂, ENNReal.toReal_div, toReal_laplacePDF, toReal_laplacePDF,
    Real.log_div hp₁.ne' hp₂.ne', laplacePDFReal_of_pos hb₁, laplacePDFReal_of_pos hb₂,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_inv, Real.log_inv,
    Real.log_mul (by positivity) hb₁.ne', Real.log_mul (by positivity) hb₂.ne',
    Real.log_div hb₂.ne' hb₁.ne']
  ring

/-- For positive scales `b₁` and `b₂`, the log-likelihood ratio between `laplaceMeasure m₁ b₁` and
`laplaceMeasure m₂ b₂` agrees `laplaceMeasure m₁ b₁`-almost everywhere with
`x ↦ Real.log (b₂ / b₁) - |x - m₁| / b₁ + |x - m₂| / b₂`. -/
theorem llr_laplaceMeasure_ae (m₁ m₂ : ℝ) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    llr (laplaceMeasure m₁ b₁) (laplaceMeasure m₂ b₂) =ᵐ[laplaceMeasure m₁ b₁]
      fun x ↦ Real.log (b₂ / b₁) - |x - m₁| / b₁ + |x - m₂| / b₂ :=
  (laplaceMeasure_absolutelyContinuous m₁ b₁).ae_le
    (llr_laplaceMeasure_ae_volume m₁ m₂ hb₁ hb₂)

end Llr

/-! ### Shifted first absolute moment -/

section AbsMoment

/-- For `b > 0` and any center `c : ℝ`, the shifted absolute value `x ↦ |x - c|` is integrable
under `laplaceMeasure m b`. -/
theorem integrable_abs_sub_laplaceMeasure (m : ℝ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (fun x ↦ |x - c|) (laplaceMeasure m b) := by
  have := isProbabilityMeasure_laplaceMeasure hb m
  have h1 : Integrable (fun x ↦ |x - m|) (laplaceMeasure m b) := by
    simpa only [pow_one] using integrable_pow_abs_sub_laplaceMeasure (b := b) m 1
  refine (h1.add (integrable_const |m - c|)).mono'
    (continuous_id.sub continuous_const).abs.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_sub_le x m c

private lemma integral_Ioi_laplace_tail {m c b : ℝ} (hb : 0 < b) (hmc : m ≤ c) :
    ∫ x in Ioi c, laplacePDFReal m b x * (2 * (x - c)) =
      b * Real.exp (-(c - m) / b) := by
  let F : ℝ → ℝ := fun x ↦ -(x - c + b) * Real.exp (-(x - m) / b)
  let F' : ℝ → ℝ := fun x ↦ b⁻¹ * (x - c) * Real.exp (-(x - m) / b)
  have hcont : ContinuousAt F c := by
    unfold F
    fun_prop
  have hderiv : ∀ x ∈ Ioi c, HasDerivAt F (F' x) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(t - c + b)) (-1) x :=
      (((hasDerivAt_id x).sub_const c).add_const b).neg
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t - m) / b))
        (Real.exp (-(x - m) / b) * (-b⁻¹)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -(t - m) / b) (-b⁻¹) x := by
        have hsub : HasDerivAt (fun t : ℝ ↦ t - m) 1 x := (hasDerivAt_id x).sub_const m
        simpa [div_eq_mul_inv] using hsub.neg.div_const b
      simpa using hlin.exp
    convert hd1.mul hd2 using 1
    dsimp [F']
    have hbne : b ≠ 0 := hb.ne'
    field_simp [hbne]
    ring
  have hnonneg : ∀ x ∈ Ioi c, 0 ≤ F' x := by
    intro x hx
    have hxc : 0 ≤ x - c := sub_nonneg.mpr (le_of_lt hx)
    dsimp [F']
    positivity
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ ↦ (x - m) / b) atTop atTop :=
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -m))).atTop_div_const hb
    have h1 : Tendsto (fun x : ℝ ↦ ((x - m) / b) * Real.exp (-((x - m) / b))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, pow_one] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-((x - m) / b))) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).comp hlin
    have h3 : Tendsto (fun x : ℝ ↦
        (-b) * (((x - m) / b) * Real.exp (-((x - m) / b))) +
          (c - m - b) * Real.exp (-((x - m) / b))) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds (x := -b)).mul h1).add
          ((tendsto_const_nhds (x := c - m - b)).mul h2)
    refine h3.congr fun x ↦ ?_
    dsimp [F]
    have hbne : b ≠ 0 := hb.ne'
    have hexp : -((x - m) / b) = -(x - m) / b := by ring
    rw [hexp]
    field_simp [hbne]
    ring
  have hint_eq : ∫ x in Ioi c, F' x = 0 - F c :=
    integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt hderiv hnonneg htend
  have hcongr : Set.EqOn (fun x ↦ laplacePDFReal m b x * (2 * (x - c))) F' (Ioi c) := by
    intro x hx
    dsimp only
    have hxm : 0 < x - m := lt_of_le_of_lt (sub_nonneg.mpr hmc) (sub_lt_sub_right hx m)
    rw [laplacePDFReal_of_pos hb, abs_of_pos hxm]
    dsimp [F']
    have hbne : b ≠ 0 := hb.ne'
    field_simp [hbne]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hint_eq]
  dsimp [F]
  ring

private lemma integral_abs_sub_laplaceMeasure_of_le {m c b : ℝ} (hb : 0 < b) (hmc : m ≤ c) :
    ∫ x, |x - c| ∂laplaceMeasure m b = |m - c| + b * Real.exp (-|m - c| / b) := by
  have := isProbabilityMeasure_laplaceMeasure hb m
  let tail : ℝ → ℝ := Set.indicator (Ioi c) (fun x ↦ 2 * (x - c))
  have hdecomp : ∀ x : ℝ, |x - c| = (c - x) + tail x := by
    intro x
    dsimp [tail]
    by_cases hx : c < x
    · rw [Set.indicator_of_mem hx, abs_of_pos (sub_pos.mpr hx)]
      ring
    · rw [Set.indicator_of_notMem hx, abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hx))]
      ring
  have hint_lin : Integrable (fun x : ℝ ↦ c - x) (laplaceMeasure m b) :=
    (integrable_const c).sub (integrable_id_laplaceMeasure m)
  have hint_tail : Integrable tail (laplaceMeasure m b) := by
    have heq : tail = fun x ↦ |x - c| - (c - x) := by
      ext x
      linarith [hdecomp x]
    rw [heq]
    exact (integrable_abs_sub_laplaceMeasure m hb c).sub hint_lin
  have hval_lin : ∫ x, (c - x) ∂laplaceMeasure m b = c - m := by
    rw [integral_sub (f := fun _ ↦ c) (g := fun x ↦ x)
        (integrable_const c) (integrable_id_laplaceMeasure m),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_id_laplaceMeasure hb m]
  have hval_tail : ∫ x, tail x ∂laplaceMeasure m b = b * Real.exp (-(c - m) / b) := by
    rw [integral_laplaceMeasure_eq]
    have hmul : (fun y ↦ laplacePDFReal m b y • tail y) =
        Set.indicator (Ioi c) (fun y ↦ laplacePDFReal m b y * (2 * (y - c))) := by
      ext y
      dsimp [tail]
      by_cases hy : y ∈ Ioi c
      · simp [hy]
      · simp [hy]
    rw [hmul, integral_indicator measurableSet_Ioi]
    exact integral_Ioi_laplace_tail hb hmc
  have habs_mc : |m - c| = c - m := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmc)]
  calc
    ∫ x, |x - c| ∂laplaceMeasure m b
      = ∫ x, ((c - x) + tail x) ∂laplaceMeasure m b := by simp_rw [hdecomp]
    _ = |m - c| + b * Real.exp (-|m - c| / b) := by
      rw [integral_add hint_lin hint_tail, hval_lin, hval_tail, habs_mc]

/-- **Shifted first absolute moment of a Laplace measure**: for `b > 0` and any center `c : ℝ`,
`∫ x, |x - c| ∂laplaceMeasure m b = |m - c| + b * Real.exp (-|m - c| / b)`. -/
theorem integral_abs_sub_laplaceMeasure (m : ℝ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫ x, |x - c| ∂laplaceMeasure m b = |m - c| + b * Real.exp (-|m - c| / b) := by
  rcases le_total m c with hmc | hcm
  · exact integral_abs_sub_laplaceMeasure_of_le hb hmc
  · have hmc' : m ≤ 2 * m - c := by linarith
    have hrefl : ∫ x, |x - c| ∂laplaceMeasure m b =
        ∫ x, |x - (2 * m - c)| ∂laplaceMeasure m b := by
      rw [integral_laplaceMeasure_eq, integral_laplaceMeasure_eq,
        ← integral_sub_left_eq_self
          (fun x ↦ laplacePDFReal m b x • |x - c|) volume (2 * m)]
      congr 1
      ext x
      have hpdf : laplacePDFReal m b (2 * m - x) = laplacePDFReal m b x := by
        rw [laplacePDFReal_of_pos hb, laplacePDFReal_of_pos hb]
        have habs : |(2 * m - x) - m| = |x - m| := by
          rw [show (2 * m - x) - m = -(x - m) by ring, abs_neg]
        rw [habs]
      have habs2 : |(2 * m - x) - c| = |x - (2 * m - c)| := by
        rw [show (2 * m - x) - c = -(x - (2 * m - c)) by ring, abs_neg]
      simp only [smul_eq_mul, hpdf, habs2]
    have habs_eq : |m - (2 * m - c)| = |m - c| := by
      rw [show m - (2 * m - c) = -(m - c) by ring, abs_neg]
    rw [hrefl, integral_abs_sub_laplaceMeasure_of_le hb hmc', habs_eq]

end AbsMoment

/-! ### Closed-form relative entropy, equal-scale formula, and parameter sensitivity -/

section ClosedForm

private lemma integrable_laplace_llr_rhs (m₁ m₂ : ℝ) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) :
    Integrable (fun x ↦ Real.log (b₂ / b₁) - |x - m₁| / b₁ + |x - m₂| / b₂)
      (laplaceMeasure m₁ b₁) := by
  have := isProbabilityMeasure_laplaceMeasure hb₁ m₁
  exact ((integrable_const _).sub ((integrable_abs_sub_laplaceMeasure m₁ hb₁ m₁).div_const b₁)).add
    ((integrable_abs_sub_laplaceMeasure m₁ hb₁ m₂).div_const b₂)

/-- For positive scales `b₁` and `b₂`, the log-likelihood ratio
`llr (laplaceMeasure m₁ b₁) (laplaceMeasure m₂ b₂)` is integrable under `laplaceMeasure m₁ b₁`. -/
theorem integrable_llr_laplaceMeasure (m₁ m₂ : ℝ) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    Integrable (llr (laplaceMeasure m₁ b₁) (laplaceMeasure m₂ b₂)) (laplaceMeasure m₁ b₁) :=
  (integrable_congr (llr_laplaceMeasure_ae m₁ m₂ hb₁ hb₂)).mpr
    (integrable_laplace_llr_rhs m₁ m₂ hb₁)

/-- Relative entropy between two nondegenerate univariate Laplace measures on `ℝ` is finite. -/
theorem klDiv_laplaceMeasure_ne_top (m₁ m₂ : ℝ) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    klDiv (laplaceMeasure m₁ b₁) (laplaceMeasure m₂ b₂) ≠ ∞ :=
  klDiv_ne_top (laplaceMeasure_absolutelyContinuous_laplaceMeasure m₁ m₂ b₁ hb₂)
    (integrable_llr_laplaceMeasure m₁ m₂ hb₁ hb₂)

/-- Real-valued closed form for the Kullback–Leibler divergence between two nondegenerate
univariate Laplace measures on `ℝ`:
`(klDiv (laplaceMeasure m₁ b₁) (laplaceMeasure m₂ b₂)).toReal =
  Real.log (b₂ / b₁) + (|m₁ - m₂| + b₁ * Real.exp (-|m₁ - m₂| / b₁)) / b₂ - 1`. -/
theorem toReal_klDiv_laplaceMeasure (m₁ m₂ : ℝ) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (klDiv (laplaceMeasure m₁ b₁) (laplaceMeasure m₂ b₂)).toReal =
      Real.log (b₂ / b₁) + (|m₁ - m₂| + b₁ * Real.exp (-|m₁ - m₂| / b₁)) / b₂ - 1 := by
  have := isProbabilityMeasure_laplaceMeasure hb₁ m₁
  have := isProbabilityMeasure_laplaceMeasure hb₂ m₂
  have hac := laplaceMeasure_absolutelyContinuous_laplaceMeasure m₁ m₂ b₁ hb₂
  have h1 := integrable_abs_sub_laplaceMeasure m₁ hb₁ m₁
  have h2 := integrable_abs_sub_laplaceMeasure m₁ hb₁ m₂
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_congr_ae (llr_laplaceMeasure_ae m₁ m₂ hb₁ hb₂),
    integral_add (f := fun x ↦ Real.log (b₂ / b₁) - |x - m₁| / b₁)
      (g := fun x ↦ |x - m₂| / b₂)
      ((integrable_const _).sub (h1.div_const b₁)) (h2.div_const b₂),
    integral_sub (integrable_const _) (h1.div_const b₁),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_div, integral_div,
    integral_abs_sub_laplaceMeasure m₁ hb₁ m₁,
    integral_abs_sub_laplaceMeasure m₁ hb₁ m₂]
  simp only [sub_self, abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one, zero_add,
    div_self hb₁.ne']
  ring

/-- Extended-nonnegative closed form for the Kullback–Leibler divergence between two nondegenerate
univariate Laplace measures on `ℝ`. -/
theorem klDiv_laplaceMeasure (m₁ m₂ : ℝ) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    klDiv (laplaceMeasure m₁ b₁) (laplaceMeasure m₂ b₂) =
      ENNReal.ofReal
        (Real.log (b₂ / b₁) + (|m₁ - m₂| + b₁ * Real.exp (-|m₁ - m₂| / b₁)) / b₂ - 1) := by
  rw [← ENNReal.ofReal_toReal (klDiv_laplaceMeasure_ne_top m₁ m₂ hb₁ hb₂),
    toReal_klDiv_laplaceMeasure m₁ m₂ hb₁ hb₂]

/-- Real-valued equal-scale specialization: for common scale `b > 0`,
`(klDiv (laplaceMeasure m₁ b) (laplaceMeasure m₂ b)).toReal =
  |m₁ - m₂| / b + Real.exp (-|m₁ - m₂| / b) - 1`. -/
theorem toReal_klDiv_laplaceMeasure_same_scale (m₁ m₂ : ℝ) {b : ℝ} (hb : 0 < b) :
    (klDiv (laplaceMeasure m₁ b) (laplaceMeasure m₂ b)).toReal =
      |m₁ - m₂| / b + Real.exp (-|m₁ - m₂| / b) - 1 := by
  rw [toReal_klDiv_laplaceMeasure m₁ m₂ hb hb, div_self hb.ne', Real.log_one, zero_add]
  have hbne : b ≠ 0 := hb.ne'
  field_simp [hbne]

/-- Extended-nonnegative equal-scale specialization: for common scale `b > 0`,
`klDiv (laplaceMeasure m₁ b) (laplaceMeasure m₂ b) =
  ENNReal.ofReal (|m₁ - m₂| / b + Real.exp (-|m₁ - m₂| / b) - 1)`. -/
theorem klDiv_laplaceMeasure_same_scale (m₁ m₂ : ℝ) {b : ℝ} (hb : 0 < b) :
    klDiv (laplaceMeasure m₁ b) (laplaceMeasure m₂ b) =
      ENNReal.ofReal (|m₁ - m₂| / b + Real.exp (-|m₁ - m₂| / b) - 1) := by
  rw [← ENNReal.ofReal_toReal (klDiv_laplaceMeasure_ne_top m₁ m₂ hb hb),
    toReal_klDiv_laplaceMeasure_same_scale m₁ m₂ hb]

/-- Translation invariance of Kullback–Leibler divergence for univariate Laplace measures:
shifting both locations by `c : ℝ` preserves `klDiv`. -/
theorem klDiv_laplaceMeasure_shift (m₁ m₂ c : ℝ) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    klDiv (laplaceMeasure (m₁ + c) b₁) (laplaceMeasure (m₂ + c) b₂) =
      klDiv (laplaceMeasure m₁ b₁) (laplaceMeasure m₂ b₂) := by
  rw [klDiv_laplaceMeasure (m₁ + c) (m₂ + c) hb₁ hb₂,
    klDiv_laplaceMeasure m₁ m₂ hb₁ hb₂, add_sub_add_right_eq_sub]

/-- Strict scale anti-monotonicity for distinct locations: when `m₁ ≠ m₂` and `0 < b₁ < b₂`,
`klDiv (laplaceMeasure m₁ b₂) (laplaceMeasure m₂ b₂) <
  klDiv (laplaceMeasure m₁ b₁) (laplaceMeasure m₂ b₁)`. -/
theorem klDiv_laplaceMeasure_strictAnti_scale {m₁ m₂ : ℝ} (hm : m₁ ≠ m₂) {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb : b₁ < b₂) :
    klDiv (laplaceMeasure m₁ b₂) (laplaceMeasure m₂ b₂) <
      klDiv (laplaceMeasure m₁ b₁) (laplaceMeasure m₂ b₁) := by
  have hb₂ : 0 < b₂ := hb₁.trans hb
  rw [← ENNReal.toReal_lt_toReal (klDiv_laplaceMeasure_ne_top m₁ m₂ hb₂ hb₂)
    (klDiv_laplaceMeasure_ne_top m₁ m₂ hb₁ hb₁),
    toReal_klDiv_laplaceMeasure_same_scale m₁ m₂ hb₂,
    toReal_klDiv_laplaceMeasure_same_scale m₁ m₂ hb₁]
  set δ : ℝ := |m₁ - m₂|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hm)
  set u : ℝ := δ / b₂
  set v : ℝ := δ / b₁
  have hu : 0 < u := div_pos hδ hb₂
  have huv : u < v := div_lt_div_of_pos_left hδ hb₁ hb
  have hexp_u : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have hexp_diff : 1 - Real.exp (-(v - u)) < v - u := by
    have h1 := Real.add_one_lt_exp (neg_ne_zero.mpr (sub_ne_zero.mpr huv.ne'))
    linarith
  have hnonneg : 0 ≤ 1 - Real.exp (-(v - u)) := by
    have h1 : Real.exp (-(v - u)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr huv.le))
    linarith
  have hprod : Real.exp (-u) * (1 - Real.exp (-(v - u))) < 1 * (v - u) :=
    mul_lt_mul'' hexp_u hexp_diff (Real.exp_pos _).le hnonneg
  have hexp_split : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hu_eq : -δ / b₂ = -u := neg_div b₂ δ
  have hv_eq : -δ / b₁ = -v := neg_div b₁ δ
  rw [hu_eq, hv_eq]
  linarith

/-- Non-vacuity witness: there exist univariate Laplace distributions with strictly positive finite
Kullback–Leibler divergence (`m₁ ≠ m₂`) as well as identical Laplace distributions with zero
divergence. -/
theorem exists_klDiv_laplaceMeasure_pos_and_zero :
    (∃ m₁ m₂ b : ℝ, 0 < b ∧ 0 < klDiv (laplaceMeasure m₁ b) (laplaceMeasure m₂ b) ∧
      klDiv (laplaceMeasure m₁ b) (laplaceMeasure m₂ b) ≠ ∞) ∧
    (∃ m b : ℝ, 0 < b ∧ klDiv (laplaceMeasure m b) (laplaceMeasure m b) = 0) := by
  have := isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  exact ⟨⟨0, 1, 1, zero_lt_one,
      lt_of_le_of_lt zero_le
        (klDiv_laplaceMeasure_strictAnti_scale zero_ne_one zero_lt_one one_lt_two),
      klDiv_laplaceMeasure_ne_top 0 1 zero_lt_one zero_lt_one⟩,
    ⟨0, 1, zero_lt_one, klDiv_self _⟩⟩

end ClosedForm

end InformationTheory
