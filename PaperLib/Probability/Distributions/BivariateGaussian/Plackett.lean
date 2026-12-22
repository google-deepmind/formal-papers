module

public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import PaperLib.Probability.Distributions.BivariateGaussian.Limits
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Order.IntermediateValue

/-!
# Plackett's Correlation Derivative Identity and Sheppard's Median Formula

This module extends `PaperLib.Probability.Distributions.BivariateGaussian.Basic` and
`PaperLib.Probability.Distributions.BivariateGaussian.Limits` with the differential and global
monotonicity theory of the standard bivariate normal cumulative distribution function `Φ₂(x, y; ρ)`
with respect to the correlation parameter `ρ`:

1. **Plackett's correlation derivative identity**: for all `x, y : ℝ` and `|ρ| < 1`, differentiating
   under the integral sign and applying the Fundamental Theorem of Calculus yields
   `∂_ρ Φ₂(x, y; ρ) = φ₂(x, y; ρ)`.
2. **Global continuity, strict monotonicity, and inverse solvability**: `ρ ↦ Φ₂(x, y; ρ)` is
   continuous and strictly increasing on `[-1, 1]`, establishing unique correlation recovery on
   `(-1, 1)` and `[-1, 1]` for every target probability between the Fréchet–Hoeffding bounds
   `max (Φ(x) + Φ(y) - 1) 0` and `Φ(min x y)`.
3. **Sheppard's median dichotomy formula**: for all `|ρ| ≤ 1`,
   `Φ₂(0, 0; ρ) = 1 / 4 + Real.arcsin ρ / (2 * π)`.

## Main declarations

* `ProbabilityTheory.hasDerivAt_bivariateStdGaussianCDF_corr`: Plackett's identity
  `∂_ρ Φ₂(x, y; ρ) = φ₂(x, y; ρ)` for `|ρ| < 1`.
* `ProbabilityTheory.strictMonoOn_bivariateStdGaussianCDF_corr_Ioo`: strict monotonicity of
  `ρ ↦ Φ₂(x, y; ρ)` on `(-1, 1)`.
* `ProbabilityTheory.continuousOn_bivariateStdGaussianCDF_corr`: continuity of `ρ ↦ Φ₂(x, y; ρ)`
  on `[-1, 1]`.
* `ProbabilityTheory.strictMonoOn_bivariateStdGaussianCDF_corr`: strict monotonicity of
  `ρ ↦ Φ₂(x, y; ρ)` on `[-1, 1]`.
* `ProbabilityTheory.existsUnique_bivariateStdGaussianCDF_eq`: unique correlation `ρ ∈ (-1, 1)`
  matching any strictly interior target probability `q`.
* `ProbabilityTheory.existsUnique_bivariateStdGaussianCDF_eq_Icc`: unique correlation `ρ ∈ [-1, 1]`
  matching any target probability `q` between the Fréchet–Hoeffding bounds.
* `ProbabilityTheory.bivariateStdGaussianCDF_zero_zero`: Sheppard's quadrant probability formula
  `Φ₂(0, 0; ρ) = 1 / 4 + Real.arcsin ρ / (2 * π)` for `|ρ| ≤ 1`.

## References

* Christian Meyer, *Estimation of inter-sector asset correlations*, arXiv:2111.15204 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Plackett's Correlation Derivative Identity -/

section PlackettIdentity

private lemma tendsto_bivariateStdGaussianPDF_atBot (y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    Tendsto (fun u : ℝ ↦ bivariateStdGaussianPDF u y ρ) atBot (𝓝 0) := by
  have hs2 : 0 < 1 - ρ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  have hs_pos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr hs2
  let C : ℝ := (√(2 * π))⁻¹ / √(1 - ρ ^ 2)
  have hbound : ∀ u : ℝ,
      ‖bivariateStdGaussianPDF u y ρ‖ ≤ gaussianPDFReal 0 1 u * C := by
    intro u
    rw [Real.norm_of_nonneg (bivariateStdGaussianPDF_nonneg u y ρ),
      bivariateStdGaussianPDF_eq_std_conditional_mul u y hρ]
    refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg 0 1 u)
    refine div_le_div_of_nonneg_right ?_ hs_pos.le
    rw [gaussianPDFReal_zero_one]
    have hexp : Real.exp (-(((y - ρ * u) / √(1 - ρ ^ 2)) ^ 2 / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (by positivity)
    exact mul_le_of_le_one_right (by positivity) hexp
  have hpdf_lim : Tendsto (fun u : ℝ ↦ gaussianPDFReal 0 1 u * C) atBot (𝓝 0) := by
    have hsq : Tendsto (fun u : ℝ ↦ -(u ^ 2 / 2)) atBot atBot := by
      have h1 : Tendsto (fun u : ℝ ↦ u ^ 2) atBot atTop := by
        have hneg : Tendsto (fun u : ℝ ↦ (-u) ^ 2) atBot atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
        simpa using hneg
      exact tendsto_neg_atTop_atBot.comp (h1.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have hexp_lim : Tendsto (fun u : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-(u ^ 2 / 2))) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (√(2 * π))⁻¹
    have hmul : Tendsto (fun u : ℝ ↦ gaussianPDFReal 0 1 u * C) atBot (𝓝 (0 * C)) := by
      simp_rw [gaussianPDFReal_zero_one]
      exact hexp_lim.mul_const C
    simpa using hmul
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hpdf_lim (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall hbound))

private lemma hasDerivAt_integrand_corr (u y : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasDerivAt
      (fun t : ℝ ↦ gaussianPDFReal 0 1 u *
        cdf (gaussianReal 0 1) ((y - t * u) / √(1 - t ^ 2)))
      (-(u - r * y) / (1 - r ^ 2) * bivariateStdGaussianPDF u y r) r := by
  have hs2 : 0 < 1 - r ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg r]
  have hs_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr hs2
  have hs_ne : √(1 - r ^ 2) ≠ 0 := hs_pos.ne'
  have hs2_ne : 1 - r ^ 2 ≠ 0 := hs2.ne'
  have h_sub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * r) r := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    convert (hasDerivAt_const r (1 : ℝ)).sub hpow using 1
    ring
  have h_sqrt : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) (-r / √(1 - r ^ 2)) r := by
    convert h_sub.sqrt hs2_ne using 1
    field_simp
  have h_num : HasDerivAt (fun t : ℝ ↦ y - t * u) (-u) r := by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * u) u r := by
      simpa using (hasDerivAt_id r).mul_const u
    convert (hasDerivAt_const r y).sub hmul using 1
    ring
  have h_arg : HasDerivAt (fun t : ℝ ↦ (y - t * u) / √(1 - t ^ 2))
      (-(u - r * y) / ((1 - r ^ 2) * √(1 - r ^ 2))) r := by
    refine (h_num.div h_sqrt hs_ne).congr_deriv ?_
    field_simp
    rw [Real.sq_sqrt hs2.le]
    ring
  have h_cdf : HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) ((y - t * u) / √(1 - t ^ 2)))
      (gaussianPDFReal 0 1 ((y - r * u) / √(1 - r ^ 2)) *
        (-(u - r * y) / ((1 - r ^ 2) * √(1 - r ^ 2)))) r :=
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero ((y - r * u) / √(1 - r ^ 2))).comp r h_arg
  refine (h_cdf.const_mul (gaussianPDFReal 0 1 u)).congr_deriv ?_
  rw [bivariateStdGaussianPDF_eq_std_conditional_mul u y hr]
  field_simp

private lemma integrable_abs_mul_gaussianPDFReal :
    Integrable (fun u : ℝ ↦ |u| * gaussianPDFReal 0 1 u) volume := by
  have hmem : MemLp (fun u : ℝ ↦ u) 2 (gaussianReal 0 1) :=
    (inferInstance : IsGaussian (gaussianReal 0 1)).memLp_two_id
  have hint : Integrable (fun u : ℝ ↦ |u|) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs] using (hmem.integrable one_le_two).norm
  have hint' := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero).mp hint
  refine hint'.congr (ae_of_all _ fun u ↦ ?_)
  simp [smul_eq_mul, mul_comm]

private def plackettIntegrand (y r u : ℝ) : ℝ :=
  gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((y - r * u) / √(1 - r ^ 2))

private def plackettIntegrandDeriv (y r u : ℝ) : ℝ :=
  -(u - r * y) / (1 - r ^ 2) * bivariateStdGaussianPDF u y r

/-- **Plackett's correlation derivative identity**: for any `x, y : ℝ` and correlation `|ρ| < 1`,
`∂_ρ Φ₂(x, y; ρ) = φ₂(x, y; ρ)`. -/
theorem hasDerivAt_bivariateStdGaussianCDF_corr (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    HasDerivAt (fun r ↦ bivariateStdGaussianCDF x y r) (bivariateStdGaussianPDF x y ρ) ρ := by
  obtain ⟨hρ_gt, hρ_lt⟩ := abs_lt.mp hρ
  let a : ℝ := (ρ - 1) / 2
  let b : ℝ := (ρ + 1) / 2
  have ha_gt : -1 < a := by dsimp [a]; linarith
  have ha_lt : a < ρ := by dsimp [a]; linarith
  have hb_gt : ρ < b := by dsimp [b]; linarith
  have hb_lt : b < 1 := by dsimp [b]; linarith
  have hs_nhds : Ioo a b ∈ 𝓝 ρ := Ioo_mem_nhds ha_lt hb_gt
  have hs_abs : ∀ r ∈ Ioo a b, |r| < 1 := fun r hr ↦
    abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let c : ℝ := (1 - b) * (1 + a)
  have hc_pos : 0 < c := mul_pos (by linarith) (by linarith)
  have hc_le : ∀ r ∈ Ioo a b, c ≤ 1 - r ^ 2 := by
    intro r hr
    have h1 : 0 ≤ 1 - b := by linarith
    have h2 : 0 ≤ 1 + a := by linarith
    have h3 : 1 - b ≤ 1 - r := by linarith [hr.2]
    have h4 : 1 + a ≤ 1 + r := by linarith [hr.1]
    have hmul : c ≤ (1 - r) * (1 + r) := mul_le_mul h3 h4 h2 (by linarith)
    linarith [show (1 - r) * (1 + r) = 1 - r ^ 2 by ring]
  let C : ℝ := (√(2 * π))⁻¹ / (c * √c)
  let bound : ℝ → ℝ := fun u ↦ C * ((|u| + |y|) * gaussianPDFReal 0 1 u)
  have hF_meas_all : ∀ r : ℝ,
      AEStronglyMeasurable (plackettIntegrand y r) (volume.restrict (Iic x)) := by
    intro r
    have harg : Measurable fun u : ℝ ↦ (y - r * u) / √(1 - r ^ 2) :=
      (measurable_const.sub (measurable_const.mul measurable_id)).div_const _
    exact ((measurable_gaussianPDFReal 0 1).mul
      ((monotone_cdf _).measurable.comp harg)).aestronglyMeasurable
  have hF_meas : ∀ᶠ r in 𝓝 ρ,
      AEStronglyMeasurable (plackettIntegrand y r) (volume.restrict (Iic x)) :=
    Filter.Eventually.of_forall hF_meas_all
  have hF_int : Integrable (plackettIntegrand y ρ) (volume.restrict (Iic x)) := by
    refine (integrable_gaussianPDFReal 0 1).integrableOn.mono' (hF_meas_all ρ)
      (ae_of_all _ fun u ↦ ?_)
    dsimp only [plackettIntegrand]
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 u) (cdf_nonneg _ _))]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 u) (cdf_le_one _ _)
  have hF'_meas : AEStronglyMeasurable (plackettIntegrandDeriv y ρ) (volume.restrict (Iic x)) := by
    change AEStronglyMeasurable
      (fun u ↦ -(u - ρ * y) / (1 - ρ ^ 2) * bivariateStdGaussianPDF u y ρ) _
    simp_rw [bivariateStdGaussianPDF_eq_std_conditional_mul _ y hρ]
    have hlin : Measurable fun u : ℝ ↦ -(u - ρ * y) / (1 - ρ ^ 2) :=
      (measurable_id.sub measurable_const).neg.div_const _
    have harg : Measurable fun u : ℝ ↦ (y - ρ * u) / √(1 - ρ ^ 2) :=
      (measurable_const.sub (measurable_const.mul measurable_id)).div_const _
    have hcond : Measurable fun u : ℝ ↦
        gaussianPDFReal 0 1 ((y - ρ * u) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) :=
      ((measurable_gaussianPDFReal 0 1).comp harg).div_const _
    exact (hlin.mul ((measurable_gaussianPDFReal 0 1).mul hcond)).aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂(volume.restrict (Iic x)), ∀ r ∈ Ioo a b,
      ‖plackettIntegrandDeriv y r u‖ ≤ bound u := by
    refine ae_of_all _ fun u r hr ↦ ?_
    have hr_abs : |r| < 1 := hs_abs r hr
    have hs2_r : 0 < 1 - r ^ 2 := lt_of_lt_of_le hc_pos (hc_le r hr)
    have hden_le : c * √c ≤ (1 - r ^ 2) * √(1 - r ^ 2) :=
      mul_le_mul (hc_le r hr) (Real.sqrt_le_sqrt (hc_le r hr)) (Real.sqrt_nonneg c) hs2_r.le
    have hden_pos : 0 < c * √c := mul_pos hc_pos (Real.sqrt_pos.mpr hc_pos)
    have hnum_le : |-(u - r * y)| ≤ |u| + |y| := by
      rw [abs_neg]
      calc
        |u - r * y| ≤ |u| + |r * y| := abs_sub u (r * y)
        _ = |u| + |r| * |y| := by rw [abs_mul]
        _ ≤ |u| + 1 * |y| := by gcongr
        _ = |u| + |y| := by ring
    have hphi_le : gaussianPDFReal 0 1 ((y - r * u) / √(1 - r ^ 2)) ≤ (√(2 * π))⁻¹ := by
      rw [gaussianPDFReal_zero_one]
      have hexp : Real.exp (-(((y - r * u) / √(1 - r ^ 2)) ^ 2 / 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (by positivity)
      exact mul_le_of_le_one_right (by positivity) hexp
    dsimp only [plackettIntegrandDeriv, bound, C]
    rw [bivariateStdGaussianPDF_eq_std_conditional_mul u y hr_abs, Real.norm_eq_abs, abs_mul,
      abs_div, abs_of_pos hs2_r,
      abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 u)
        (div_nonneg (gaussianPDFReal_nonneg 0 1 _) (Real.sqrt_nonneg _)))]
    have hrearr : |-(u - r * y)| / (1 - r ^ 2) *
        (gaussianPDFReal 0 1 u *
          (gaussianPDFReal 0 1 ((y - r * u) / √(1 - r ^ 2)) / √(1 - r ^ 2))) =
        (gaussianPDFReal 0 1 ((y - r * u) / √(1 - r ^ 2)) /
          ((1 - r ^ 2) * √(1 - r ^ 2))) *
        (|-(u - r * y)| * gaussianPDFReal 0 1 u) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hrearr]
    refine mul_le_mul ?_ ?_ (mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg 0 1 u))
      (div_nonneg (by positivity) hden_pos.le)
    · exact div_le_div₀ (by positivity) hphi_le hden_pos hden_le
    · exact mul_le_mul_of_nonneg_right hnum_le (gaussianPDFReal_nonneg 0 1 u)
  have bound_int : Integrable bound (volume.restrict (Iic x)) := by
    have h1 : Integrable (fun u : ℝ ↦ |u| * gaussianPDFReal 0 1 u) volume :=
      integrable_abs_mul_gaussianPDFReal
    have h2 : Integrable (fun u : ℝ ↦ |y| * gaussianPDFReal 0 1 u) volume :=
      (integrable_gaussianPDFReal 0 1).const_mul |y|
    have h12 : Integrable (fun u : ℝ ↦ (|u| + |y|) * gaussianPDFReal 0 1 u) volume := by
      refine (h1.add h2).congr (ae_of_all _ fun u ↦ ?_)
      change |u| * gaussianPDFReal 0 1 u + |y| * gaussianPDFReal 0 1 u =
        (|u| + |y|) * gaussianPDFReal 0 1 u
      ring
    exact (h12.const_mul C).integrableOn
  have h_diff : ∀ᵐ u ∂(volume.restrict (Iic x)), ∀ r ∈ Ioo a b,
      HasDerivAt (fun t ↦ plackettIntegrand y t u) (plackettIntegrandDeriv y r u) r :=
    ae_of_all _ fun u r hr ↦ hasDerivAt_integrand_corr u y (hs_abs r hr)
  obtain ⟨hF'_int, hderiv_int⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
      h_bound bound_int h_diff
  have hftc : ∫ u in Iic x, plackettIntegrandDeriv y ρ u = bivariateStdGaussianPDF x y ρ := by
    have hval := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
      (fun u _ ↦ hasDerivAt_bivariateStdGaussianPDF_left u y hρ)
      hF'_int (tendsto_bivariateStdGaussianPDF_atBot y hρ)
    simpa [plackettIntegrandDeriv] using hval
  rw [hftc] at hderiv_int
  refine hderiv_int.congr_of_eventuallyEq ?_
  filter_upwards [hs_nhds] with r hr
  exact bivariateStdGaussianCDF_eq_integral_cdf x y (hs_abs r hr)

end PlackettIdentity

/-! ### 2. Continuity, Strict Monotonicity, and Unique Correlation Recovery -/

section MonotonicityAndInversion

/-- For fixed `x, y : ℝ`, the correlation map `ρ ↦ Φ₂(x, y; ρ)` is strictly increasing on
`(-1, 1)`. -/
theorem strictMonoOn_bivariateStdGaussianCDF_corr_Ioo (x y : ℝ) :
    StrictMonoOn (fun ρ ↦ bivariateStdGaussianCDF x y ρ) (Ioo (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1) ?_ ?_
  · intro ρ hρ
    exact (hasDerivAt_bivariateStdGaussianCDF_corr x y
      (abs_lt.mpr hρ)).continuousAt.continuousWithinAt
  · intro ρ hρ
    rw [interior_Ioo] at hρ
    have hρ_abs : |ρ| < 1 := abs_lt.mpr hρ
    rw [(hasDerivAt_bivariateStdGaussianCDF_corr x y hρ_abs).deriv]
    exact bivariateStdGaussianPDF_pos x y hρ_abs

/-- For fixed `x, y : ℝ`, the correlation map `ρ ↦ Φ₂(x, y; ρ)` is continuous on `[-1, 1]`. -/
theorem continuousOn_bivariateStdGaussianCDF_corr (x y : ℝ) :
    ContinuousOn (fun ρ ↦ bivariateStdGaussianCDF x y ρ) (Icc (-1) 1) := by
  intro ρ hρ
  rcases eq_or_lt_of_le hρ.1 with rfl | hgt
  · have hnhds : 𝓝[Icc (-1 : ℝ) 1] (-1) = 𝓝[≥] (-1) :=
      nhdsWithin_Icc_eq_nhdsGE (by norm_num : (-1 : ℝ) < 1)
    have hunion : Ici (-1 : ℝ) = {-1} ∪ Ioi (-1) := by
      ext t
      simp [le_iff_eq_or_lt, eq_comm]
    rw [ContinuousWithinAt, hnhds, hunion, nhdsWithin_union, nhdsWithin_singleton,
      bivariateStdGaussianCDF_neg_one]
    refine Tendsto.sup ?_ (tendsto_bivariateStdGaussianCDF_neg_one x y)
    rw [← bivariateStdGaussianCDF_neg_one]
    exact tendsto_pure_nhds _ _
  · rcases eq_or_lt_of_le hρ.2 with rfl | hlt
    · have hnhds : 𝓝[Icc (-1 : ℝ) 1] (1 : ℝ) = 𝓝[≤] 1 :=
        nhdsWithin_Icc_eq_nhdsLE (by norm_num : (-1 : ℝ) < 1)
      have hunion : Iic (1 : ℝ) = {1} ∪ Iio 1 := by
        ext t
        simp [le_iff_eq_or_lt]
      rw [ContinuousWithinAt, hnhds, hunion, nhdsWithin_union, nhdsWithin_singleton,
        bivariateStdGaussianCDF_one]
      refine Tendsto.sup ?_ (tendsto_bivariateStdGaussianCDF_one x y)
      rw [← bivariateStdGaussianCDF_one]
      exact tendsto_pure_nhds _ _
    · exact (hasDerivAt_bivariateStdGaussianCDF_corr x y
        (abs_lt.mpr ⟨hgt, hlt⟩)).continuousAt.continuousWithinAt

/-- For fixed `x, y : ℝ`, the correlation map `ρ ↦ Φ₂(x, y; ρ)` is strictly increasing on
`[-1, 1]`. -/
theorem strictMonoOn_bivariateStdGaussianCDF_corr (x y : ℝ) :
    StrictMonoOn (fun ρ ↦ bivariateStdGaussianCDF x y ρ) (Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1)
    (continuousOn_bivariateStdGaussianCDF_corr x y) ?_
  intro ρ hρ
  rw [interior_Icc] at hρ
  have hρ_abs : |ρ| < 1 := abs_lt.mpr hρ
  rw [(hasDerivAt_bivariateStdGaussianCDF_corr x y hρ_abs).deriv]
  exact bivariateStdGaussianPDF_pos x y hρ_abs

/-- For any `x, y : ℝ` and any target probability `q` strictly between the Fréchet–Hoeffding
bounds `max (Φ(x) + Φ(y) - 1) 0` and `Φ(min x y)`, there exists a unique correlation
`ρ ∈ (-1, 1)` such that `Φ₂(x, y; ρ) = q`. -/
theorem existsUnique_bivariateStdGaussianCDF_eq (x y q : ℝ)
    (hlow : max (cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y - 1) 0 < q)
    (hhigh : q < cdf (gaussianReal 0 1) (min x y)) :
    ∃! ρ : ℝ, ρ ∈ Ioo (-1) 1 ∧ bivariateStdGaussianCDF x y ρ = q := by
  have hivt := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
    (continuousOn_bivariateStdGaussianCDF_corr x y)
  rw [bivariateStdGaussianCDF_neg_one, bivariateStdGaussianCDF_one] at hivt
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := hivt ⟨hlow, hhigh⟩
  refine ⟨ρ, ⟨hρ_mem, hρ_eq⟩, ?_⟩
  rintro ρ' ⟨hρ'_mem, hρ'_eq⟩
  exact (strictMonoOn_bivariateStdGaussianCDF_corr_Ioo x y).injOn hρ'_mem hρ_mem
    (hρ'_eq.trans hρ_eq.symm)

/-- For any `x, y : ℝ` and any target probability `q` between the Fréchet–Hoeffding bounds
`max (Φ(x) + Φ(y) - 1) 0` and `Φ(min x y)` (inclusive), there exists a unique correlation
`ρ ∈ [-1, 1]` such that `Φ₂(x, y; ρ) = q`. -/
theorem existsUnique_bivariateStdGaussianCDF_eq_Icc (x y q : ℝ)
    (hlow : max (cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y - 1) 0 ≤ q)
    (hhigh : q ≤ cdf (gaussianReal 0 1) (min x y)) :
    ∃! ρ : ℝ, ρ ∈ Icc (-1) 1 ∧ bivariateStdGaussianCDF x y ρ = q := by
  have hivt := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    (continuousOn_bivariateStdGaussianCDF_corr x y)
  rw [bivariateStdGaussianCDF_neg_one, bivariateStdGaussianCDF_one] at hivt
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := hivt ⟨hlow, hhigh⟩
  refine ⟨ρ, ⟨hρ_mem, hρ_eq⟩, ?_⟩
  rintro ρ' ⟨hρ'_mem, hρ'_eq⟩
  exact (strictMonoOn_bivariateStdGaussianCDF_corr x y).injOn hρ'_mem hρ_mem
    (hρ'_eq.trans hρ_eq.symm)

end MonotonicityAndInversion

/-! ### 3. Sheppard's Median Dichotomy Formula -/

section SheppardFormula

/-- **Sheppard's median dichotomy formula**: for every correlation `|ρ| ≤ 1`, the standard
bivariate normal orthant probability at `(0, 0)` is `1 / 4 + Real.arcsin ρ / (2 * π)`. -/
theorem bivariateStdGaussianCDF_zero_zero {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivariateStdGaussianCDF 0 0 ρ = 1 / 4 + Real.arcsin ρ / (2 * π) := by
  let f : ℝ → ℝ := fun r ↦ bivariateStdGaussianCDF 0 0 r
  let g : ℝ → ℝ := fun r ↦ 1 / 4 + Real.arcsin r / (2 * π)
  have hf_ioo : EqOn f g (Ioo (-1) 1) := by
    have h0 : f 0 - g 0 = 0 := by
      simp [f, g, bivariateStdGaussianCDF_zero, cdf_gaussianReal_self 0 one_ne_zero]
      ring
    have hdiff_zero : ∀ r ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun t ↦ f t - g t) 0 r := by
      intro r hr
      have hr_abs : |r| < 1 := abs_lt.mpr hr
      have hf' := hasDerivAt_bivariateStdGaussianCDF_corr 0 0 hr_abs
      rw [bivariateStdGaussianPDF_of_abs_lt_one hr_abs] at hf'
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self,
        add_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at hf'
      have hg' : HasDerivAt g ((1 / √(1 - r ^ 2)) / (2 * π)) r :=
        ((Real.hasDerivAt_arcsin hr.1.ne' hr.2.ne).div_const (2 * π)).const_add (1 / 4 : ℝ)
      refine (hf'.sub hg').congr_deriv ?_
      ring
    intro r hr
    have h0_mem : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
    have heq := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1 : ℝ) 1).isPreconnected
      (fun r hr ↦ (hdiff_zero r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hdiff_zero r hr).deriv) hr h0_mem
    linarith [heq, h0]
  have hf_icc : EqOn f g (Icc (-1) 1) := by
    have hcl : (Icc (-1 : ℝ) 1) ⊆ closure (Ioo (-1) 1) := by
      rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    have hg_cont : ContinuousOn g (Icc (-1) 1) := by
      dsimp [g]
      fun_prop
    exact hf_ioo.of_subset_closure (continuousOn_bivariateStdGaussianCDF_corr 0 0) hg_cont
      Ioo_subset_Icc_self hcl
  exact hf_icc (abs_le.mp hρ)

end SheppardFormula

end ProbabilityTheory
