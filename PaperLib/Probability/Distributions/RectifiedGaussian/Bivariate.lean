module

public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import PaperLib.Probability.Distributions.BivariateGaussian.Limits
public import PaperLib.Probability.Distributions.RectifiedGaussian.Univariate
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Bivariate Rectified Normal Cross-Moments and Degenerate Cases

This module establishes closed-form formulas for the bivariate rectified normal cross-moment
`𝔼[max(Wᵢ, 0) * max(Wⱼ, 0)]` and covariance `Cov[max(Wᵢ, 0), max(Wⱼ, 0)]` of any pair of
coordinates `(Wᵢ, Wⱼ)` of a multivariate Gaussian vector `W ~ N(μ, S)` (`S.PosSemidef`):

1. **Nondegenerate correlation (`0 < S i i`, `0 < S j j`, `|ρ| < 1`)**:
   - exact cross-moment formula in terms of `φ`, `Φ`, `φ₂`, `Φ₂`, and thresholds `ωᵢⱼ, ωⱼᵢ`;
   - conditional cross-moment `𝔼[max(Wᵢ, 0) * max(Wⱼ, 0) | Wᵢ > 0 ∧ Wⱼ > 0]`;
   - factorization `𝔼[max(Wᵢ, 0) * max(Wⱼ, 0)] = 𝔼[max(Wᵢ, 0)] * 𝔼[max(Wⱼ, 0)]` when `ρ = 0`.
2. **Degenerate variances (`S i i = 0` or `S j j = 0`)**:
   - exact formulas when one or both coordinate variances vanish.
3. **Perfect correlation (`|ρ| = 1`) and Gaussian perturbation asymptotics**:
   - almost-sure affine dependence `Wⱼ = (ρ * σⱼ / σᵢ) * (Wᵢ - μᵢ) + μⱼ`;
   - Gaussian perturbation `Wⱼ(ε) = (ρ * σⱼ / σᵢ) * (Wᵢ - μᵢ) + μⱼ + ε Z`, its mean,
     variance, covariance, `O(ε)` expansion of `ω̂ᵢⱼ(ε)`, and limit `Φ(ω̂ᵢⱼ(ε)) → H(...)`
     (with symmetric Heaviside convention `H(0) = 1 / 2`);
   - exact closed-form cross-moments for `ρ = 1` (including the equal-parameter diagonal
     specialization) and `ρ = -1`, plus a unified formula covering all `0 < S i i, 0 < S j j`.

## References

* Andrew Thompson, Miles McCrory, *Uncertainty propagation through trained multi-layer
  perceptrons: Exact analytical results*, arXiv:2601.16830 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Iterated Gaussian-CDF Integrals for `|ρ| < 1` -/

section IteratedIntegrals

private lemma one_sub_sq_pos {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg ρ]

private lemma integral_Iic_comp_sub_div {f : ℝ → ℝ}
    (m : ℝ) {s : ℝ} (hs : 0 < s) (b : ℝ) :
    ∫ v in Iic b, f ((v - m) / s) = s * ∫ w in Iic ((b - m) / s), f w := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  let g : ℝ → ℝ := fun v ↦ (Iic b).indicator (fun x ↦ f ((x - m) / s)) v
  change ∫ v : ℝ, g v = _
  have hscale := Measure.integral_comp_mul_left (fun t : ℝ ↦ g (m + t)) s
  rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul,
    integral_add_left_eq_self (μ := volume) g m] at hscale
  have hscale' : ∫ v : ℝ, g v = s * ∫ w : ℝ, g (m + s * w) := by
    calc
      ∫ v : ℝ, g v = s * (s⁻¹ * ∫ v : ℝ, g v) := by rw [mul_inv_cancel_left₀ hs.ne']
      _ = s * ∫ w : ℝ, g (m + s * w) := by rw [← hscale]
  rw [hscale']
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have hmem : m + s * w ∈ Iic b ↔ w ∈ Iic ((b - m) / s) := by
    simp only [mem_Iic, le_div_iff₀' hs]
    constructor <;> intro h <;> linarith
  by_cases hw : w ∈ Iic ((b - m) / s)
  · have hm : m + s * w ∈ Iic b := hmem.mpr hw
    simp [g, hm, hw, mul_div_cancel_left₀ w hs.ne']
  · have hm : m + s * w ∉ Iic b := fun h ↦ hw (hmem.mp h)
    simp [g, hm, hw]

private lemma integrable_comp_sub_div {f : ℝ → ℝ} (hf : Integrable f)
    (m : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun v : ℝ ↦ f ((v - m) / s)) := by
  have h1 : Integrable (fun t : ℝ ↦ f (s⁻¹ * t)) :=
    (integrable_comp_mul_left_iff f (inv_ne_zero hs.ne')).mpr hf
  refine (h1.comp_sub_right m).congr (ae_of_all _ fun v ↦ ?_)
  exact congrArg f (by ring)

private lemma integrable_mul_comp_sub_div {f : ℝ → ℝ} (hf : Integrable f)
    (hxf : Integrable (fun w : ℝ ↦ w * f w)) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun v : ℝ ↦ v * f ((v - m) / s)) := by
  have h1 := (integrable_comp_sub_div hf m hs).const_mul m
  have h2 := (integrable_comp_sub_div hxf m hs).const_mul s
  refine (h1.add h2).congr (ae_of_all _ fun v ↦ ?_)
  change m * f ((v - m) / s) + s * ((v - m) / s * f ((v - m) / s)) = v * f ((v - m) / s)
  have hcancel : s * ((v - m) / s) = v - m := mul_div_cancel₀ _ hs.ne'
  calc
    m * f ((v - m) / s) + s * ((v - m) / s * f ((v - m) / s))
        = (m + s * ((v - m) / s)) * f ((v - m) / s) := by ring
    _ = v * f ((v - m) / s) := by rw [hcancel]; ring

private lemma integral_Iic_bivariateStdGaussianPDF_right (u b : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ v in Iic b, bivariateStdGaussianPDF u v ρ =
      gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((b - ρ * u) / √(1 - ρ ^ 2)) := by
  let s : ℝ := √(1 - ρ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (one_sub_sq_pos hρ)
  have hfn : (fun v : ℝ ↦ bivariateStdGaussianPDF u v ρ) =
      fun v : ℝ ↦ (gaussianPDFReal 0 1 u / s) * gaussianPDFReal 0 1 ((v - ρ * u) / s) := by
    ext v
    rw [bivariateStdGaussianPDF_eq_std_conditional_mul u v hρ]
    ring
  rw [hfn, integral_const_mul, integral_Iic_comp_sub_div (ρ * u) hs b,
    integral_Iic_gaussianPDFReal 0 one_ne_zero ((b - ρ * u) / s),
    ← cdf_gaussianReal_eq 0 one_ne_zero ((b - ρ * u) / s),
    ← mul_assoc, div_mul_cancel₀ _ hs.ne']

private lemma integral_Iic_bivariateStdGaussianPDF_left (a b : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ u in Iic a, bivariateStdGaussianPDF u b ρ =
      gaussianPDFReal 0 1 b * cdf (gaussianReal 0 1) ((a - ρ * b) / √(1 - ρ ^ 2)) := by
  simp_rw [bivariateStdGaussianPDF_symm _ b ρ]
  exact integral_Iic_bivariateStdGaussianPDF_right b a hρ

private lemma integral_Iic_mul_bivariateStdGaussianPDF_right (u b : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ v in Iic b, v * bivariateStdGaussianPDF u v ρ =
      ρ * u * gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((b - ρ * u) / √(1 - ρ ^ 2)) -
        (1 - ρ ^ 2) * bivariateStdGaussianPDF u b ρ := by
  let s : ℝ := √(1 - ρ ^ 2)
  have hs2 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hs : 0 < s := Real.sqrt_pos.mpr hs2
  have hfn : (fun v : ℝ ↦ v * bivariateStdGaussianPDF u v ρ) =
      fun v : ℝ ↦ (gaussianPDFReal 0 1 u / s) *
        ((ρ * u + s * ((v - ρ * u) / s)) * gaussianPDFReal 0 1 ((v - ρ * u) / s)) := by
    ext v
    rw [bivariateStdGaussianPDF_eq_std_conditional_mul u v hρ]
    have hv : ρ * u + s * ((v - ρ * u) / s) = v := by
      rw [mul_div_cancel₀ _ hs.ne']
      ring
    rw [hv]
    ring
  let g : ℝ → ℝ := fun w ↦ (ρ * u + s * w) * gaussianPDFReal 0 1 w
  rw [hfn, integral_const_mul, integral_Iic_comp_sub_div (f := g) (ρ * u) hs b]
  have hsplit : (∫ w in Iic ((b - ρ * u) / s), g w) =
      ρ * u * cdf (gaussianReal 0 1) ((b - ρ * u) / s) -
        s * gaussianPDFReal 0 1 ((b - ρ * u) / s) := by
    have hcongr : (∫ w in Iic ((b - ρ * u) / s), g w) =
        ∫ w in Iic ((b - ρ * u) / s),
          ρ * u * gaussianPDFReal 0 1 w + s * (w * gaussianPDFReal 0 1 w) :=
      setIntegral_congr_fun measurableSet_Iic fun w _ ↦ by dsimp only [g]; ring
    rw [hcongr, integral_add ((integrable_gaussianPDFReal 0 1).const_mul (ρ * u)).integrableOn
      (integrable_mul_gaussianPDFReal_zero_one.const_mul s).integrableOn,
      integral_const_mul, integral_const_mul,
      integral_Iic_gaussianPDFReal 0 one_ne_zero ((b - ρ * u) / s),
      ← cdf_gaussianReal_eq 0 one_ne_zero ((b - ρ * u) / s),
      integral_Iic_mul_gaussianPDFReal_zero_one ((b - ρ * u) / s)]
    ring
  rw [hsplit, bivariateStdGaussianPDF_eq_std_conditional_mul u b hρ]
  have hss : s * s = 1 - ρ ^ 2 := Real.mul_self_sqrt hs2.le
  have hterm : (1 - ρ ^ 2) * (gaussianPDFReal 0 1 u *
      (gaussianPDFReal 0 1 ((b - ρ * u) / s) / s)) =
      s * gaussianPDFReal 0 1 u * gaussianPDFReal 0 1 ((b - ρ * u) / s) := by
    calc
      (1 - ρ ^ 2) * (gaussianPDFReal 0 1 u * (gaussianPDFReal 0 1 ((b - ρ * u) / s) / s))
          = (s * s) * (gaussianPDFReal 0 1 u *
              (gaussianPDFReal 0 1 ((b - ρ * u) / s) / s)) := by rw [hss]
      _ = s * gaussianPDFReal 0 1 u *
            (s * (gaussianPDFReal 0 1 ((b - ρ * u) / s) / s)) := by ring
      _ = s * gaussianPDFReal 0 1 u *
            gaussianPDFReal 0 1 ((b - ρ * u) / s) := by rw [mul_div_cancel₀ _ hs.ne']
  change gaussianPDFReal 0 1 u / s *
      (s * (ρ * u * cdf (gaussianReal 0 1) ((b - ρ * u) / s) -
        s * gaussianPDFReal 0 1 ((b - ρ * u) / s))) =
    ρ * u * gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((b - ρ * u) / s) -
      (1 - ρ ^ 2) * (gaussianPDFReal 0 1 u * (gaussianPDFReal 0 1 ((b - ρ * u) / s) / s))
  rw [← mul_assoc (gaussianPDFReal 0 1 u / s), div_mul_cancel₀ _ hs.ne', hterm]
  ring

private lemma integral_Iic_mul_bivariateStdGaussianPDF_left (a b : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ u in Iic a, u * bivariateStdGaussianPDF u b ρ =
      ρ * b * gaussianPDFReal 0 1 b * cdf (gaussianReal 0 1) ((a - ρ * b) / √(1 - ρ ^ 2)) -
        (1 - ρ ^ 2) * bivariateStdGaussianPDF a b ρ := by
  simp_rw [bivariateStdGaussianPDF_symm _ b ρ]
  exact integral_Iic_mul_bivariateStdGaussianPDF_right b a hρ

private lemma integrable_bivariateStdGaussianPDF_slice (b : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    Integrable (fun u : ℝ ↦ bivariateStdGaussianPDF u b ρ) := by
  let s : ℝ := √(1 - ρ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (one_sub_sq_pos hρ)
  have hfn : (fun u : ℝ ↦ bivariateStdGaussianPDF u b ρ) =
      fun u : ℝ ↦ (gaussianPDFReal 0 1 b / s) * gaussianPDFReal 0 1 ((u - ρ * b) / s) := by
    ext u
    rw [bivariateStdGaussianPDF_symm u b ρ, bivariateStdGaussianPDF_eq_std_conditional_mul b u hρ]
    ring
  rw [hfn]
  exact (integrable_comp_sub_div (integrable_gaussianPDFReal 0 1) (ρ * b) hs).const_mul _

private lemma integrable_mul_bivariateStdGaussianPDF_slice (b : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    Integrable (fun u : ℝ ↦ u * bivariateStdGaussianPDF u b ρ) := by
  let s : ℝ := √(1 - ρ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (one_sub_sq_pos hρ)
  have hfn : (fun u : ℝ ↦ u * bivariateStdGaussianPDF u b ρ) =
      fun u : ℝ ↦ (gaussianPDFReal 0 1 b / s) * (u * gaussianPDFReal 0 1 ((u - ρ * b) / s)) := by
    ext u
    rw [bivariateStdGaussianPDF_symm u b ρ, bivariateStdGaussianPDF_eq_std_conditional_mul b u hρ]
    ring
  rw [hfn]
  exact (integrable_mul_comp_sub_div (integrable_gaussianPDFReal 0 1)
    integrable_mul_gaussianPDFReal_zero_one (ρ * b) hs).const_mul _

private lemma hasDerivAt_cdf_linear (b ρ s u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (cdf (gaussianReal 0 1) ((b - ρ * t) / s) : ℝ))
      ((-ρ / s) * gaussianPDFReal 0 1 ((b - ρ * u) / s)) u := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (b - ρ * t) / s) (-ρ / s) u := by
    have h0 := ((hasDerivAt_const u b).sub ((hasDerivAt_id u).const_mul ρ)).div_const s
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    ring
  have hcdf := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero ((b - ρ * u) / s)).comp u hlin
  refine hcdf.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  ring

private lemma integrable_pow_mul_gaussianPDFReal_mul_cdf (n : ℕ)
    (hn : Integrable (fun u : ℝ ↦ u ^ n * gaussianPDFReal 0 1 u)) (b ρ s : ℝ) :
    Integrable (fun u : ℝ ↦
      u ^ n * gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((b - ρ * u) / s)) := by
  refine hn.norm.mono' ?_ (ae_of_all _ fun u ↦ ?_)
  · exact ((by fun_prop : Measurable fun u : ℝ ↦ u ^ n * gaussianPDFReal 0 1 u).mul
      ((monotone_cdf _).measurable.comp (by fun_prop))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (cdf_nonneg _ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (cdf_le_one _ _)

private lemma integral_Iic_mul_gaussianPDFReal_mul_cdf (a b : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ u in Iic a, u * gaussianPDFReal 0 1 u *
        cdf (gaussianReal 0 1) ((b - ρ * u) / √(1 - ρ ^ 2)) =
      -(gaussianPDFReal 0 1 a * cdf (gaussianReal 0 1) ((b - ρ * a) / √(1 - ρ ^ 2)) +
        ρ * gaussianPDFReal 0 1 b * cdf (gaussianReal 0 1) ((a - ρ * b) / √(1 - ρ ^ 2))) := by
  let s : ℝ := √(1 - ρ ^ 2)
  let g : ℝ → ℝ := fun u ↦ cdf (gaussianReal 0 1) ((b - ρ * u) / s)
  have hderiv : ∀ u ∈ Iic a,
      HasDerivAt (fun t ↦ -gaussianPDFReal 0 1 t * g t)
        (u * gaussianPDFReal 0 1 u * g u + ρ * bivariateStdGaussianPDF u b ρ) u := by
    intro u _
    have hp := (hasDerivAt_gaussianPDFReal 0 1 u).neg.mul (hasDerivAt_cdf_linear b ρ s u)
    have hcoe : (↑(1 : ℝ≥0) : ℝ) = 1 := rfl
    rw [hcoe] at hp
    refine hp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    rw [bivariateStdGaussianPDF_eq_std_conditional_mul u b hρ]
    simp only [Pi.neg_apply, g, s]
    ring
  have hbot : Tendsto (fun t ↦ -gaussianPDFReal 0 1 t * g t) atBot (𝓝 0) := by
    have hbound : ∀ t : ℝ, ‖-gaussianPDFReal 0 1 t * g t‖ ≤ gaussianPDFReal 0 1 t := fun t ↦ by
      rw [norm_mul, norm_neg, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t),
        Real.norm_of_nonneg (cdf_nonneg _ _)]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 t) (cdf_le_one _ _)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_gaussianPDFReal_zero_one_atBot
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hbound))
  have hint1 : Integrable (fun u : ℝ ↦ u * gaussianPDFReal 0 1 u * g u) := by
    simpa [pow_one] using integrable_pow_mul_gaussianPDFReal_mul_cdf 1
      (by simpa [pow_one] using integrable_mul_gaussianPDFReal_zero_one) b ρ s
  have hint2 : Integrable (fun u : ℝ ↦ ρ * bivariateStdGaussianPDF u b ρ) :=
    (integrable_bivariateStdGaussianPDF_slice b hρ).const_mul ρ
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv (hint1.add hint2).integrableOn hbot
  have hadd := integral_add hint1.integrableOn hint2.integrableOn (μ := volume.restrict (Iic a))
  rw [hadd, integral_const_mul, integral_Iic_bivariateStdGaussianPDF_left a b hρ, sub_zero] at hftc
  dsimp only [g, s] at hftc ⊢
  linarith

private lemma integral_Iic_sq_mul_gaussianPDFReal_mul_cdf (a b : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ u in Iic a, u ^ 2 * gaussianPDFReal 0 1 u *
        cdf (gaussianReal 0 1) ((b - ρ * u) / √(1 - ρ ^ 2)) =
      -a * gaussianPDFReal 0 1 a * cdf (gaussianReal 0 1) ((b - ρ * a) / √(1 - ρ ^ 2)) +
        bivariateStdGaussianCDF a b ρ -
        ρ * (ρ * b * gaussianPDFReal 0 1 b *
          cdf (gaussianReal 0 1) ((a - ρ * b) / √(1 - ρ ^ 2)) -
          (1 - ρ ^ 2) * bivariateStdGaussianPDF a b ρ) := by
  let s : ℝ := √(1 - ρ ^ 2)
  let g : ℝ → ℝ := fun u ↦ cdf (gaussianReal 0 1) ((b - ρ * u) / s)
  have hderiv : ∀ u ∈ Iic a,
      HasDerivAt (fun t ↦ -(t * gaussianPDFReal 0 1 t) * g t)
        ((u ^ 2 * gaussianPDFReal 0 1 u * g u - gaussianPDFReal 0 1 u * g u) +
          ρ * (u * bivariateStdGaussianPDF u b ρ)) u := by
    intro u _
    have h1 := ((hasDerivAt_id u).mul (hasDerivAt_gaussianPDFReal 0 1 u)).neg
    have hp := h1.mul (hasDerivAt_cdf_linear b ρ s u)
    have hcoe : (↑(1 : ℝ≥0) : ℝ) = 1 := rfl
    rw [hcoe] at hp
    refine hp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    rw [bivariateStdGaussianPDF_eq_std_conditional_mul u b hρ]
    simp only [Pi.neg_apply, Pi.mul_apply, id_eq, g, s]
    ring
  have hbot : Tendsto (fun t ↦ -(t * gaussianPDFReal 0 1 t) * g t) atBot (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ ‖t * gaussianPDFReal 0 1 t‖) atBot (𝓝 0) :=
      tendsto_norm_zero.comp
        ((tendsto_mul_gaussianPDFReal_cocompact 0 1).mono_left atBot_le_cocompact)
    have hbound : ∀ t : ℝ,
        ‖-(t * gaussianPDFReal 0 1 t) * g t‖ ≤ ‖t * gaussianPDFReal 0 1 t‖ := fun t ↦ by
      rw [norm_mul, norm_neg, Real.norm_of_nonneg (cdf_nonneg _ _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (cdf_le_one _ _)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hbound))
  have hint1 : Integrable (fun u : ℝ ↦ u ^ 2 * gaussianPDFReal 0 1 u * g u) :=
    integrable_pow_mul_gaussianPDFReal_mul_cdf 2 integrable_sq_mul_gaussianPDFReal_zero_one b ρ s
  have hint2 : Integrable (fun u : ℝ ↦ gaussianPDFReal 0 1 u * g u) := by
    simpa [pow_zero] using integrable_pow_mul_gaussianPDFReal_mul_cdf 0
      (by simpa [pow_zero] using integrable_gaussianPDFReal 0 1) b ρ s
  have hint3 : Integrable (fun u : ℝ ↦ ρ * (u * bivariateStdGaussianPDF u b ρ)) :=
    (integrable_mul_bivariateStdGaussianPDF_slice b hρ).const_mul ρ
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv
    ((hint1.sub hint2).add hint3).integrableOn hbot
  have hadd := integral_add (hint1.sub hint2).integrableOn hint3.integrableOn
    (μ := volume.restrict (Iic a))
  dsimp only [Pi.sub_apply] at hadd
  have hsub := integral_sub hint1.integrableOn hint2.integrableOn (μ := volume.restrict (Iic a))
  rw [hadd, hsub, integral_const_mul, ← bivariateStdGaussianCDF_eq_integral_cdf a b hρ,
    integral_Iic_mul_bivariateStdGaussianPDF_left a b hρ, sub_zero] at hftc
  dsimp only [g, s] at hftc ⊢
  linarith

/-- Core 2D rectified normal expectation under `bivariateStdNormal ρ` for `|ρ| < 1`. -/
theorem integral_max_zero_mul_max_zero_bivariateStdGaussian (a b : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ z : ℝ × ℝ, max (a + z.1) 0 * max (b + z.2) 0 ∂bivariateStdNormal ρ =
      b * gaussianPDFReal 0 1 a *
          cdf (gaussianReal 0 1) ((b - ρ * a) / √(1 - ρ ^ 2)) +
        a * gaussianPDFReal 0 1 b *
          cdf (gaussianReal 0 1) ((a - ρ * b) / √(1 - ρ ^ 2)) +
        (1 - ρ ^ 2) * bivariateStdGaussianPDF a b ρ +
        (a * b + ρ) * bivariateStdGaussianCDF a b ρ := by
  let s : ℝ := √(1 - ρ ^ 2)
  have hrefl : (∫ z : ℝ × ℝ, max (a + z.1) 0 * max (b + z.2) 0 ∂bivariateStdNormal ρ) =
      ∫ z : ℝ × ℝ, max (a - z.1) 0 * max (b - z.2) 0 ∂bivariateStdNormal ρ := by
    conv_lhs =>
      rw [← bivariateStdGaussian_map_neg ρ,
        integral_map (by fun_prop) (by fun_prop :
          Continuous fun z : ℝ × ℝ ↦ max (a + z.1) 0 * max (b + z.2) 0).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [sub_eq_add_neg]
  rw [hrefl, bivariateStdGaussian_eq_withDensity hρ,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_bivariateStdGaussianPDF ρ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (bivariateStdGaussianPDF_nonneg _ _ ρ), smul_eq_mul]
  let F : ℝ × ℝ → ℝ := (Iic a ×ˢ Iic b).indicator
    (fun p : ℝ × ℝ ↦ (a - p.1) * (b - p.2) * bivariateStdGaussianPDF p.1 p.2 ρ)
  have hF_eq : (fun p : ℝ × ℝ ↦
      bivariateStdGaussianPDF p.1 p.2 ρ * (max (a - p.1) 0 * max (b - p.2) 0)) = F := by
    ext p
    dsimp only [F]
    by_cases hp : p ∈ Iic a ×ˢ Iic b
    · rw [indicator_of_mem hp, max_eq_left (sub_nonneg.mpr hp.1), max_eq_left (sub_nonneg.mpr hp.2)]
      ring
    · rw [indicator_of_notMem hp]
      rcases not_and_or.mp hp with hp1 | hp2
      · rw [max_eq_right (sub_nonpos.mpr (not_le.mp hp1).le), zero_mul, mul_zero]
      · rw [max_eq_right (sub_nonpos.mpr (not_le.mp hp2).le), mul_zero, mul_zero]
  have hF_meas : Measurable F :=
    Measurable.indicator (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      (a - p.1) * (b - p.2) * bivariateStdGaussianPDF p.1 p.2 ρ)
      (measurableSet_Iic.prod measurableSet_Iic)
  let innerFn : ℝ → ℝ := fun u ↦
    ((a * b) * (gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((b - ρ * u) / s)) -
      (b + ρ * a) * (u * gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((b - ρ * u) / s)) +
      ρ * (u ^ 2 * gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((b - ρ * u) / s))) +
      ((1 - ρ ^ 2) * a * bivariateStdGaussianPDF u b ρ -
        (1 - ρ ^ 2) * (u * bivariateStdGaussianPDF u b ρ))
  have h0 : Integrable (fun u : ℝ ↦
      gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((b - ρ * u) / s)) := by
    simpa [pow_zero] using integrable_pow_mul_gaussianPDFReal_mul_cdf 0
      (by simpa [pow_zero] using integrable_gaussianPDFReal 0 1) b ρ s
  have h1 : Integrable (fun u : ℝ ↦
      u * gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((b - ρ * u) / s)) := by
    simpa [pow_one] using integrable_pow_mul_gaussianPDFReal_mul_cdf 1
      (by simpa [pow_one] using integrable_mul_gaussianPDFReal_zero_one) b ρ s
  have h2 : Integrable (fun u : ℝ ↦
      u ^ 2 * gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((b - ρ * u) / s)) :=
    integrable_pow_mul_gaussianPDFReal_mul_cdf 2 integrable_sq_mul_gaussianPDFReal_zero_one b ρ s
  have h3 : Integrable (fun u : ℝ ↦ bivariateStdGaussianPDF u b ρ) :=
    integrable_bivariateStdGaussianPDF_slice b hρ
  have h4 : Integrable (fun u : ℝ ↦ u * bivariateStdGaussianPDF u b ρ) :=
    integrable_mul_bivariateStdGaussianPDF_slice b hρ
  have hinner_int : Integrable innerFn :=
    (((h0.const_mul (a * b)).sub (h1.const_mul (b + ρ * a))).add (h2.const_mul ρ)).add
      ((h3.const_mul ((1 - ρ ^ 2) * a)).sub (h4.const_mul (1 - ρ ^ 2)))
  have hslice_eval : ∀ u : ℝ,
      ∫ v : ℝ, (Iic b).indicator (fun v ↦ (a - u) * (b - v) * bivariateStdGaussianPDF u v ρ) v =
        innerFn u := by
    intro u
    rw [integral_indicator measurableSet_Iic]
    have hv_eq : (fun v : ℝ ↦ (a - u) * (b - v) * bivariateStdGaussianPDF u v ρ) =
        fun v : ℝ ↦ ((a - u) * b) * bivariateStdGaussianPDF u v ρ -
          (a - u) * (v * bivariateStdGaussianPDF u v ρ) := by ext v; ring
    have hv1 : Integrable (fun v : ℝ ↦ bivariateStdGaussianPDF u v ρ) := by
      simpa only [bivariateStdGaussianPDF_symm u _ ρ] using
        integrable_bivariateStdGaussianPDF_slice u hρ
    have hv2 : Integrable (fun v : ℝ ↦ v * bivariateStdGaussianPDF u v ρ) := by
      simpa only [bivariateStdGaussianPDF_symm u _ ρ] using
        integrable_mul_bivariateStdGaussianPDF_slice u hρ
    rw [hv_eq, integral_sub (hv1.const_mul ((a - u) * b)).integrableOn
      (hv2.const_mul (a - u)).integrableOn, integral_const_mul, integral_const_mul,
      integral_Iic_bivariateStdGaussianPDF_right u b hρ,
      integral_Iic_mul_bivariateStdGaussianPDF_right u b hρ]
    dsimp only [innerFn, s]
    ring
  have hslice_int : ∀ u : ℝ, Integrable (fun v : ℝ ↦ F (u, v)) := by
    intro u
    by_cases hu : u ≤ a
    · have hFu : (fun v : ℝ ↦ F (u, v)) =
          (Iic b).indicator (fun v ↦ (a - u) * (b - v) * bivariateStdGaussianPDF u v ρ) := by
        ext v; by_cases hv : v ≤ b <;> simp [F, hu, hv]
      rw [hFu, integrable_indicator_iff measurableSet_Iic]
      have hv1 : Integrable (fun v : ℝ ↦ bivariateStdGaussianPDF u v ρ) := by
        simpa only [bivariateStdGaussianPDF_symm u _ ρ] using
          integrable_bivariateStdGaussianPDF_slice u hρ
      have hv2 : Integrable (fun v : ℝ ↦ v * bivariateStdGaussianPDF u v ρ) := by
        simpa only [bivariateStdGaussianPDF_symm u _ ρ] using
          integrable_mul_bivariateStdGaussianPDF_slice u hρ
      exact ((hv1.const_mul ((a - u) * b)).sub (hv2.const_mul (a - u))).congr
        (ae_of_all _ fun v ↦ by dsimp only [Pi.sub_apply]; ring) |>.integrableOn
    · have hFu : (fun v : ℝ ↦ F (u, v)) = 0 := by ext v; simp [F, hu]
      rw [hFu]
      exact integrable_zero _ _ _
  have hF_int : Integrable F := by
    rw [Measure.volume_eq_prod, integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ hslice_int, ?_⟩
    have hnorm : (fun u : ℝ ↦ ∫ v : ℝ, ‖F (u, v)‖) = (Iic a).indicator innerFn := by
      ext u
      by_cases hu : u ≤ a
      · have hu_mem : u ∈ Iic a := hu
        rw [indicator_of_mem hu_mem, ← hslice_eval u]
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        dsimp only
        by_cases hv : v ≤ b
        · have hmem : (u, v) ∈ Iic a ×ˢ Iic b := ⟨hu, hv⟩
          have hv_mem : v ∈ Iic b := hv
          have hnn : 0 ≤ (a - u) * (b - v) * bivariateStdGaussianPDF u v ρ :=
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))
              (bivariateStdGaussianPDF_nonneg u v ρ)
          have hF_val : F (u, v) = (a - u) * (b - v) * bivariateStdGaussianPDF u v ρ := by
            dsimp only [F]
            exact indicator_of_mem hmem _
          have hI_val : (Iic b).indicator
              (fun v ↦ (a - u) * (b - v) * bivariateStdGaussianPDF u v ρ) v =
              (a - u) * (b - v) * bivariateStdGaussianPDF u v ρ :=
            indicator_of_mem hv_mem _
          rw [hF_val, hI_val, Real.norm_of_nonneg hnn]
        · have hmem : (u, v) ∉ Iic a ×ˢ Iic b := fun h ↦ hv h.2
          have hv_not : v ∉ Iic b := hv
          have hF_val : F (u, v) = 0 := by
            dsimp only [F]
            exact indicator_of_notMem hmem _
          have hI_val : (Iic b).indicator
              (fun v ↦ (a - u) * (b - v) * bivariateStdGaussianPDF u v ρ) v = 0 :=
            indicator_of_notMem hv_not _
          rw [hF_val, hI_val, norm_zero]
      · have hu_not : u ∉ Iic a := hu
        rw [indicator_of_notMem hu_not]
        simp [F, hu]
    rw [hnorm, integrable_indicator_iff measurableSet_Iic]
    exact hinner_int.integrableOn
  rw [hF_eq, Measure.volume_eq_prod, integral_prod F hF_int]
  have houter : (fun u : ℝ ↦ ∫ v : ℝ, F (u, v)) = (Iic a).indicator innerFn := by
    ext u
    by_cases hu : u ≤ a
    · have hu_mem : u ∈ Iic a := hu
      rw [indicator_of_mem hu_mem, ← hslice_eval u]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      by_cases hv : v ≤ b <;> simp [F, hu, hv]
    · have hu_not : u ∉ Iic a := hu
      rw [indicator_of_notMem hu_not]
      simp [F, hu]
  rw [houter, integral_indicator measurableSet_Iic]
  have ha1 := integral_add
    (((h0.const_mul (a * b)).sub (h1.const_mul (b + ρ * a))).add (h2.const_mul ρ)).integrableOn
    ((h3.const_mul ((1 - ρ ^ 2) * a)).sub (h4.const_mul (1 - ρ ^ 2))).integrableOn
    (μ := volume.restrict (Iic a))
  have ha2 := integral_add ((h0.const_mul (a * b)).sub (h1.const_mul (b + ρ * a))).integrableOn
    (h2.const_mul ρ).integrableOn (μ := volume.restrict (Iic a))
  have hs1 := integral_sub (h0.const_mul (a * b)).integrableOn
    (h1.const_mul (b + ρ * a)).integrableOn (μ := volume.restrict (Iic a))
  have hs2 := integral_sub (h3.const_mul ((1 - ρ ^ 2) * a)).integrableOn
    (h4.const_mul (1 - ρ ^ 2)).integrableOn (μ := volume.restrict (Iic a))
  dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 hs1 hs2
  change ∫ u in Iic a, innerFn u = _
  dsimp only [innerFn]
  rw [ha1, ha2, hs1, hs2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]
  dsimp only [s]
  rw [← bivariateStdGaussianCDF_eq_integral_cdf a b hρ,
    integral_Iic_mul_gaussianPDFReal_mul_cdf a b hρ,
    integral_Iic_sq_mul_gaussianPDFReal_mul_cdf a b hρ,
    integral_Iic_bivariateStdGaussianPDF_left a b hρ,
    integral_Iic_mul_bivariateStdGaussianPDF_left a b hρ]
  ring

end IteratedIntegrals

/-! ### 2. Nondegenerate Bivariate Rectified Normal Cross-Moments -/

section NondegenerateBivariate

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]

/-- Product of two rectified Gaussian coordinates is `P`-integrable whenever
`HasLaw W (multivariateGaussian μ S) P` (`S.PosSemidef`). -/
theorem integrable_max_zero_mul_max_zero_of_hasLaw_multivariateGaussian
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) (i j : ι) :
    Integrable (fun ω ↦ max (W ω i) 0 * max (W ω j) 0) P := by
  have hi := memLp_two_max_zero_coord_of_hasLaw_multivariateGaussian hW hS i
  have hj := memLp_two_max_zero_coord_of_hasLaw_multivariateGaussian hW hS j
  exact hi.integrable_mul hj

/-- Exact bivariate rectified normal cross-moment when `0 < S i i`, `0 < S j j`, and `|ρ| < 1`. -/
theorem integral_max_zero_mul_max_zero_of_abs_lt_one
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : ι}
    (hi : 0 < S i i) (hj : 0 < S j j)
    (hρ : |S i j / (√(S i i) * √(S j j))| < 1) :
    let σᵢ := √(S i i)
    let σⱼ := √(S j j)
    let ρ := S i j / (σᵢ * σⱼ)
    let ωᵢⱼ := (μ i * σⱼ - ρ * μ j * σᵢ) / (σᵢ * σⱼ * √(1 - ρ ^ 2))
    let ωⱼᵢ := (μ j * σᵢ - ρ * μ i * σⱼ) / (σᵢ * σⱼ * √(1 - ρ ^ 2))
    ∫ ω, max (W ω i) 0 * max (W ω j) 0 ∂P =
      μ j * σᵢ * gaussianPDFReal 0 1 (μ i / σᵢ) * cdf (gaussianReal 0 1) ωⱼᵢ +
        μ i * σⱼ * gaussianPDFReal 0 1 (μ j / σⱼ) * cdf (gaussianReal 0 1) ωᵢⱼ +
        σᵢ * σⱼ * (1 - ρ ^ 2) * bivariateStdGaussianPDF (μ i / σᵢ) (μ j / σⱼ) ρ +
        (μ i * μ j + ρ * σᵢ * σⱼ) * bivariateStdGaussianCDF (μ i / σᵢ) (μ j / σⱼ) ρ := by
  dsimp only
  set σᵢ : ℝ := √(S i i)
  set σⱼ : ℝ := √(S j j)
  have hσᵢ : 0 < σᵢ := Real.sqrt_pos.mpr hi
  have hσⱼ : 0 < σⱼ := Real.sqrt_pos.mpr hj
  set ρ : ℝ := S i j / (σᵢ * σⱼ)
  have hpair := hasLaw_standardized_pair_of_hasLaw_multivariateGaussian hW hS i j hi hj
  have hcongr : (fun ω ↦ max (W ω i) 0 * max (W ω j) 0) =
      fun ω ↦ (σᵢ * σⱼ) *
        (max (μ i / σᵢ + (W ω i - μ i) / σᵢ) 0 * max (μ j / σⱼ + (W ω j - μ j) / σⱼ) 0) := by
    ext ω
    have hwi : W ω i = σᵢ * (μ i / σᵢ + (W ω i - μ i) / σᵢ) := by
      field_simp [hσᵢ.ne']
      ring
    have hwj : W ω j = σⱼ * (μ j / σⱼ + (W ω j - μ j) / σⱼ) := by
      field_simp [hσⱼ.ne']
      ring
    have hmax1 : max (W ω i) 0 =
        σᵢ * max (μ i / σᵢ + (W ω i - μ i) / σᵢ) 0 := by
      have h0 := (mul_max_of_nonneg (μ i / σᵢ + (W ω i - μ i) / σᵢ) 0 hσᵢ.le).symm
      rw [mul_zero, ← hwi] at h0
      exact h0
    have hmax2 : max (W ω j) 0 =
        σⱼ * max (μ j / σⱼ + (W ω j - μ j) / σⱼ) 0 := by
      have h0 := (mul_max_of_nonneg (μ j / σⱼ + (W ω j - μ j) / σⱼ) 0 hσⱼ.le).symm
      rw [mul_zero, ← hwj] at h0
      exact h0
    rw [hmax1, hmax2]
    ring
  rw [hcongr, integral_const_mul]
  have hmap : (∫ ω, max (μ i / σᵢ + (W ω i - μ i) / σᵢ) 0 *
        max (μ j / σⱼ + (W ω j - μ j) / σⱼ) 0 ∂P) =
      ∫ z : ℝ × ℝ, max (μ i / σᵢ + z.1) 0 * max (μ j / σⱼ + z.2) 0
        ∂bivariateStdNormal ρ := by
    rw [← integral_map (f := fun z : ℝ × ℝ ↦ max (μ i / σᵢ + z.1) 0 * max (μ j / σⱼ + z.2) 0)
      hpair.aemeasurable (by fun_prop), hpair.map_eq]
  rw [hmap, integral_max_zero_mul_max_zero_bivariateStdGaussian (μ i / σᵢ) (μ j / σⱼ) hρ]
  have hω1 : (μ j / σⱼ - ρ * (μ i / σᵢ)) / √(1 - ρ ^ 2) =
      (μ j * σᵢ - ρ * μ i * σⱼ) / (σᵢ * σⱼ * √(1 - ρ ^ 2)) := by
    field_simp [hσᵢ.ne', hσⱼ.ne']
  have hω2 : (μ i / σᵢ - ρ * (μ j / σⱼ)) / √(1 - ρ ^ 2) =
      (μ i * σⱼ - ρ * μ j * σᵢ) / (σᵢ * σⱼ * √(1 - ρ ^ 2)) := by
    field_simp [hσᵢ.ne', hσⱼ.ne']
  rw [hω1, hω2]
  have hcancel1 : σᵢ * σⱼ * (μ j / σⱼ) = μ j * σᵢ := by field_simp [hσⱼ.ne']
  have hcancel2 : σᵢ * σⱼ * (μ i / σᵢ) = μ i * σⱼ := by field_simp [hσᵢ.ne']
  have hcancel3 : σᵢ * σⱼ * (μ i / σᵢ * (μ j / σⱼ) + ρ) = μ i * μ j + ρ * σᵢ * σⱼ := by
    field_simp [hσᵢ.ne', hσⱼ.ne']
  linear_combination
    (gaussianPDFReal 0 1 (μ i / σᵢ) *
      cdf (gaussianReal 0 1) ((μ j * σᵢ - ρ * μ i * σⱼ) / (σᵢ * σⱼ * √(1 - ρ ^ 2)))) * hcancel1 +
    (gaussianPDFReal 0 1 (μ j / σⱼ) *
      cdf (gaussianReal 0 1) ((μ i * σⱼ - ρ * μ j * σᵢ) / (σᵢ * σⱼ * √(1 - ρ ^ 2)))) * hcancel2 +
    bivariateStdGaussianCDF (μ i / σᵢ) (μ j / σⱼ) ρ * hcancel3

/-- Conditional bivariate rectified normal cross-moment given `{ω | 0 < max (W ω i) 0 ∧
0 < max (W ω j) 0}` when `0 < S i i`, `0 < S j j`, and `|ρ| < 1`. -/
theorem condIntegral_max_zero_mul_max_zero_of_abs_lt_one
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : ι}
    (hi : 0 < S i i) (hj : 0 < S j j)
    (hρ : |S i j / (√(S i i) * √(S j j))| < 1) :
    let σᵢ := √(S i i)
    let σⱼ := √(S j j)
    let ρ := S i j / (σᵢ * σⱼ)
    let ωᵢⱼ := (μ i * σⱼ - ρ * μ j * σᵢ) / (σᵢ * σⱼ * √(1 - ρ ^ 2))
    let ωⱼᵢ := (μ j * σᵢ - ρ * μ i * σⱼ) / (σᵢ * σⱼ * √(1 - ρ ^ 2))
    ∫ ω, max (W ω i) 0 * max (W ω j) 0
        ∂(P[|{ω | 0 < max (W ω i) 0 ∧ 0 < max (W ω j) 0}]) =
      μ i * μ j + ρ * σᵢ * σⱼ +
        (μ j * σᵢ * gaussianPDFReal 0 1 (μ i / σᵢ) * cdf (gaussianReal 0 1) ωⱼᵢ +
          μ i * σⱼ * gaussianPDFReal 0 1 (μ j / σⱼ) * cdf (gaussianReal 0 1) ωᵢⱼ +
          σᵢ * σⱼ * (1 - ρ ^ 2) * bivariateStdGaussianPDF (μ i / σᵢ) (μ j / σⱼ) ρ) /
          bivariateStdGaussianCDF (μ i / σᵢ) (μ j / σⱼ) ρ := by
  dsimp only
  set σᵢ : ℝ := √(S i i)
  set σⱼ : ℝ := √(S j j)
  set ρ : ℝ := S i j / (σᵢ * σⱼ)
  set A : Set Ω := {ω | 0 < max (W ω i) 0 ∧ 0 < max (W ω j) 0}
  have hA_eq : A = {ω | 0 < W ω i ∧ 0 < W ω j} := by
    ext ω
    simp [A]
  have hmeas_i : AEMeasurable (fun ω ↦ W ω i) P :=
    (hasLaw_coord_of_hasLaw_multivariateGaussian hW hS i).aemeasurable
  have hmeas_j : AEMeasurable (fun ω ↦ W ω j) P :=
    (hasLaw_coord_of_hasLaw_multivariateGaussian hW hS j).aemeasurable
  have hA_null : NullMeasurableSet A P := by
    rw [hA_eq]
    exact (hmeas_i.nullMeasurable measurableSet_Ioi).inter
      (hmeas_j.nullMeasurable measurableSet_Ioi)
  have hcond_eq : (∫ ω, max (W ω i) 0 * max (W ω j) 0 ∂(P[|A])) =
      (P.real A)⁻¹ * ∫ ω in A, max (W ω i) 0 * max (W ω j) 0 ∂P := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def,
      smul_eq_mul]
  have hint_A : (∫ ω in A, max (W ω i) 0 * max (W ω j) 0 ∂P) =
      ∫ ω, max (W ω i) 0 * max (W ω j) 0 ∂P := by
    rw [← integral_indicator₀ hA_null]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ A
    · simp [hω]
    · rw [indicator_of_notMem hω]
      dsimp only
      rcases not_and_or.mp hω with h1 | h2
      · have hle : max (W ω i) 0 ≤ 0 := not_lt.mp h1
        rw [le_antisymm hle (le_max_right _ _), zero_mul]
      · have hle : max (W ω j) 0 ≤ 0 := not_lt.mp h2
        rw [le_antisymm hle (le_max_right _ _), mul_zero]
  have hprob : P.real A = bivariateStdGaussianCDF (μ i / σᵢ) (μ j / σⱼ) ρ := by
    rw [hA_eq, measureReal_gt_and_gt_of_hasLaw_multivariateGaussian hW hS i j hi hj 0 0]
    simp [σᵢ, σⱼ, ρ]
  have hprob_pos : 0 < bivariateStdGaussianCDF (μ i / σᵢ) (μ j / σⱼ) ρ :=
    bivariateStdGaussianCDF_pos (μ i / σᵢ) (μ j / σⱼ) hρ
  have halg : ∀ (x y c : ℝ), c ≠ 0 → c⁻¹ * (x + y * c) = y + x / c := fun x y c hc ↦ by
    field_simp
    ring
  rw [hcond_eq, hint_A, hprob, integral_max_zero_mul_max_zero_of_abs_lt_one hW hS hi hj hρ]
  dsimp only
  exact halg _ _ _ hprob_pos.ne'

/-- When `S i j = 0` (`ρ = 0`) and `0 < S i i`, `0 < S j j`, rectified coordinates are
uncorrelated: `𝔼[max(Wᵢ, 0) * max(Wⱼ, 0)] = 𝔼[max(Wᵢ, 0)] * 𝔼[max(Wⱼ, 0)]`. -/
theorem integral_max_zero_mul_max_zero_eq_mul_of_corr_zero
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : ι}
    (hi : 0 < S i i) (hj : 0 < S j j) (hij : S i j = 0) :
    ∫ ω, max (W ω i) 0 * max (W ω j) 0 ∂P =
      (∫ ω, max (W ω i) 0 ∂P) * (∫ ω, max (W ω j) 0 ∂P) := by
  have hσᵢ : √(S i i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
  have hσⱼ : √(S j j) ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
  have hρ0 : S i j / (√(S i i) * √(S j j)) = 0 := by simp [hij]
  have hρ : |S i j / (√(S i i) * √(S j j))| < 1 := by
    rw [hρ0, abs_zero]
    exact zero_lt_one
  have hcross := integral_max_zero_mul_max_zero_of_abs_lt_one hW hS hi hj hρ
  dsimp only at hcross
  rw [hρ0] at hcross
  simp only [zero_mul, sub_zero, sq, Real.sqrt_one, mul_one,
    bivariateStdGaussianPDF_zero, bivariateStdGaussianCDF_zero, add_zero] at hcross
  have hω1 : μ j * √(S i i) / (√(S i i) * √(S j j)) = μ j / √(S j j) := by
    rw [mul_comm (√(S i i)) (√(S j j)), mul_div_mul_right _ _ hσᵢ]
  have hω2 : μ i * √(S j j) / (√(S i i) * √(S j j)) = μ i / √(S i i) :=
    mul_div_mul_right _ _ hσⱼ
  rw [hω1, hω2] at hcross
  rw [hcross, integral_max_zero_coord_of_hasLaw_multivariateGaussian hW hS hi,
    integral_max_zero_coord_of_hasLaw_multivariateGaussian hW hS hj]
  ring

end NondegenerateBivariate

/-! ### 3. Degenerate Variance Cases (`S i i = 0` or `S j j = 0`) -/

section DegenerateVariance

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]

private lemma ae_eq_const_of_var_zero
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i : ι} (hi : S i i = 0) :
    (fun ω ↦ W ω i) =ᵐ[P] fun _ ↦ μ i := by
  have hcoord := hasLaw_coord_of_hasLaw_multivariateGaussian hW hS i
  have hv : (⟨S i i, hS.diag_nonneg⟩ : ℝ≥0) = 0 := by ext; exact hi
  have hcoord0 : HasLaw (fun ω ↦ W ω i) (Measure.dirac (μ i)) P := by
    rw [← gaussianReal_zero_var]
    exact hv ▸ hcoord
  exact hcoord0.ae_eq_of_dirac

/-- Degenerate variance cross-moment when `S i i = 0` and `S j j = 0`. -/
theorem integral_max_zero_mul_max_zero_of_var_zero_zero
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : ι}
    (hi : S i i = 0) (hj : S j j = 0) :
    ∫ ω, max (W ω i) 0 * max (W ω j) 0 ∂P = max (μ i) 0 * max (μ j) 0 := by
  have hwi := ae_eq_const_of_var_zero hW hS hi
  have hwj := ae_eq_const_of_var_zero hW hS hj
  have hae : (fun ω ↦ max (W ω i) 0 * max (W ω j) 0) =ᵐ[P]
      fun _ ↦ max (μ i) 0 * max (μ j) 0 := by
    filter_upwards [hwi, hwj] with ω h1 h2
    rw [h1, h2]
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Degenerate variance cross-moment when `S i i = 0` and `0 < S j j`. -/
theorem integral_max_zero_mul_max_zero_of_var_zero_left
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : ι}
    (hi : S i i = 0) (hj : 0 < S j j) :
    ∫ ω, max (W ω i) 0 * max (W ω j) 0 ∂P =
      max (μ i) 0 * (√(S j j) * gaussianPDFReal 0 1 (μ j / √(S j j)) +
        μ j * cdf (gaussianReal 0 1) (μ j / √(S j j))) := by
  have hwi := ae_eq_const_of_var_zero hW hS hi
  have hae : (fun ω ↦ max (W ω i) 0 * max (W ω j) 0) =ᵐ[P]
      fun ω ↦ max (μ i) 0 * max (W ω j) 0 :=
    hwi.mono fun ω h ↦ by dsimp only at h ⊢; rw [h]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_max_zero_coord_of_hasLaw_multivariateGaussian hW hS hj]

/-- Degenerate variance cross-moment when `0 < S i i` and `S j j = 0`. -/
theorem integral_max_zero_mul_max_zero_of_var_zero_right
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : ι}
    (hi : 0 < S i i) (hj : S j j = 0) :
    ∫ ω, max (W ω i) 0 * max (W ω j) 0 ∂P =
      (√(S i i) * gaussianPDFReal 0 1 (μ i / √(S i i)) +
        μ i * cdf (gaussianReal 0 1) (μ i / √(S i i))) * max (μ j) 0 := by
  simp_rw [mul_comm (max (W _ i) 0) (max (W _ j) 0)]
  rw [integral_max_zero_mul_max_zero_of_var_zero_left hW hS hj hi, mul_comm]

end DegenerateVariance

/-! ### 4. Perfect Correlation (`|ρ| = 1`) and Perturbation Asymptotics -/

section PerfectCorrelation

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]

/-- When `|ρ| = 1`, `W j` is almost surely an exact affine function of `W i`:
`W j = (ρ * √(S j j) / √(S i i)) * (W i - μ i) + μ j`. -/
theorem ae_eq_of_abs_corr_eq_one
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : ι}
    (hi : 0 < S i i) (hj : 0 < S j j)
    (hρ : |S i j / (√(S i i) * √(S j j))| = 1) :
    let σᵢ := √(S i i)
    let σⱼ := √(S j j)
    let ρ := S i j / (σᵢ * σⱼ)
    (fun ω ↦ W ω j) =ᵐ[P] fun ω ↦ (ρ * σⱼ / σᵢ) * (W ω i - μ i) + μ j := by
  dsimp only
  set σᵢ : ℝ := √(S i i)
  set σⱼ : ℝ := √(S j j)
  have hσᵢ : 0 < σᵢ := Real.sqrt_pos.mpr hi
  have hσⱼ : 0 < σⱼ := Real.sqrt_pos.mpr hj
  set ρ : ℝ := S i j / (σᵢ * σⱼ)
  have hpair := hasLaw_standardized_pair_of_hasLaw_multivariateGaussian hW hS i j hi hj
  have h1m : 1 - ρ ^ 2 = 0 := by
    rw [← sq_abs, hρ]
    norm_num
  have hsqrt0 : √(1 - ρ ^ 2) = 0 := by rw [h1m, Real.sqrt_zero]
  have hstd := bivariateStdGaussian_eq_map_prod_gaussianReal hρ.le
  simp_rw [hsqrt0, zero_mul, add_zero] at hstd
  let f : ℝ × ℝ → ℝ := fun z ↦ z.2 - ρ * z.1
  have hlaw_diff : HasLaw
      (f ∘ fun ω ↦ ((W ω i - μ i) / σᵢ, (W ω j - μ j) / σⱼ))
      (Measure.dirac (0 : ℝ)) P := by
    have hcomp : HasLaw (f ∘ fun ω ↦ ((W ω i - μ i) / σᵢ, (W ω j - μ j) / σⱼ))
        ((bivariateStdNormal ρ).map f) P :=
      (hasLaw_map (by fun_prop : Measurable f).aemeasurable).comp hpair
    have hdir : (bivariateStdNormal ρ).map f = Measure.dirac (0 : ℝ) := by
      rw [hstd, Measure.map_map (by fun_prop) (by fun_prop)]
      have hconst : (f ∘ fun p : ℝ × ℝ ↦ (p.1, ρ * p.1)) = fun _ ↦ (0 : ℝ) := by
        ext p
        simp [f]
      rw [hconst, Measure.map_const, measure_univ, one_smul]
    rwa [hdir] at hcomp
  filter_upwards [hlaw_diff.ae_eq_of_dirac] with ω hω
  have h0 : (W ω j - μ j) / σⱼ - ρ * ((W ω i - μ i) / σᵢ) = 0 := hω
  field_simp [hσᵢ.ne', hσⱼ.ne'] at h0 ⊢
  linarith

/-- Moments and covariance of the Gaussian perturbation
`Wⱼ(ε) = (ρ * σⱼ / σᵢ) * (Wᵢ - μᵢ) + μⱼ + ε * Z`. -/
theorem hasLaw_perturbedGaussian_and_covariance
    {Wᵢ Z : Ω → ℝ} {μᵢ μⱼ σᵢ σⱼ ρ ε : ℝ}
    (hWi : HasLaw Wᵢ (gaussianReal μᵢ ⟨σᵢ ^ 2, sq_nonneg σᵢ⟩) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P) (hIndep : IndepFun Wᵢ Z P)
    (hσᵢ : 0 < σᵢ) (hσⱼ : 0 < σⱼ) (hρ : |ρ| = 1) (hε : 0 < ε) :
    let Wⱼε : Ω → ℝ := fun ω ↦ (ρ * σⱼ / σᵢ) * (Wᵢ ω - μᵢ) + μⱼ + ε * Z ω
    HasLaw Wⱼε (gaussianReal μⱼ ⟨σⱼ ^ 2 + ε ^ 2, by positivity⟩) P ∧
      (∫ ω, Wⱼε ω ∂P = μⱼ) ∧
      (Var[Wⱼε; P] = σⱼ ^ 2 + ε ^ 2) ∧
      (cov[Wᵢ, Wⱼε; P] = ρ * σᵢ * σⱼ) := by
  dsimp only
  let c : ℝ := ρ * σⱼ / σᵢ
  let vᵢ : ℝ≥0 := ⟨σᵢ ^ 2, sq_nonneg σᵢ⟩
  let vⱼ : ℝ≥0 := ⟨σⱼ ^ 2, sq_nonneg σⱼ⟩
  let vε : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  let vⱼε : ℝ≥0 := ⟨σⱼ ^ 2 + ε ^ 2, by positivity⟩
  let X₁ : Ω → ℝ := fun ω ↦ -(c * μᵢ) + c * Wᵢ ω
  let X₂ : Ω → ℝ := fun ω ↦ 0 + ε * Z ω
  have hWi_law' : HasLaw Wᵢ (gaussianReal μᵢ vᵢ) P := hWi
  have hX₁_law : HasLaw X₁ (gaussianReal 0 vⱼ) P := by
    have hcomp : HasLaw X₁ ((gaussianReal μᵢ vᵢ).map (fun x : ℝ ↦ -(c * μᵢ) + c * x)) P :=
      (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ -(c * μᵢ) + c * x).aemeasurable).fun_comp
        hWi_law'
    rw [gaussianReal_map_const_add_const_mul] at hcomp
    have hρ2 : ρ ^ 2 = 1 := by
      rw [← sq_abs, hρ]
      norm_num
    convert hcomp using 2
    · ring
    · ext
      change σⱼ ^ 2 = (ρ * σⱼ / σᵢ) ^ 2 * σᵢ ^ 2
      calc
        σⱼ ^ 2 = ρ ^ 2 * σⱼ ^ 2 := by rw [hρ2, one_mul]
        _ = (ρ * σⱼ / σᵢ) ^ 2 * σᵢ ^ 2 := by field_simp [hσᵢ.ne']
  have hX₂_law : HasLaw X₂ (gaussianReal 0 vε) P := by
    have hcomp : HasLaw X₂ ((gaussianReal 0 1).map (fun z : ℝ ↦ 0 + ε * z)) P :=
      (hasLaw_map (by fun_prop : Measurable fun z : ℝ ↦ 0 + ε * z).aemeasurable).fun_comp hZ
    rw [gaussianReal_map_const_add_const_mul] at hcomp
    convert hcomp using 2
    · ring
    · exact (mul_one _).symm
  have hIndep12 : IndepFun X₁ X₂ P :=
    hIndep.comp (by fun_prop : Measurable fun x : ℝ ↦ -(c * μᵢ) + c * x)
      (by fun_prop : Measurable fun z : ℝ ↦ 0 + ε * z)
  have hsum_map := gaussianReal_add_gaussianReal_of_indepFun hIndep12 hX₁_law hX₂_law
  have hsum_law : HasLaw (X₁ + X₂) (gaussianReal 0 vⱼε) P := by
    refine ⟨hX₁_law.aemeasurable.add hX₂_law.aemeasurable, ?_⟩
    have hv_sum : vⱼ + vε = vⱼε := by ext; rfl
    rw [hsum_map, zero_add, hv_sum]
  let Wⱼε : Ω → ℝ := fun ω ↦ c * (Wᵢ ω - μᵢ) + μⱼ + ε * Z ω
  have hWj_law : HasLaw Wⱼε (gaussianReal μⱼ vⱼε) P := by
    have hcomp : HasLaw (fun ω ↦ μⱼ + (X₁ + X₂) ω)
        ((gaussianReal 0 vⱼε).map (fun y : ℝ ↦ μⱼ + y)) P :=
      (hasLaw_map (by fun_prop : Measurable fun y : ℝ ↦ μⱼ + y).aemeasurable).fun_comp hsum_law
    rw [gaussianReal_map_const_add, zero_add] at hcomp
    refine hcomp.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, X₁, X₂, Wⱼε]
    ring
  have hmean : ∫ ω, Wⱼε ω ∂P = μⱼ := by
    rw [hWj_law.integral_eq, integral_id_gaussianReal]
  have hvar : Var[Wⱼε; P] = σⱼ ^ 2 + ε ^ 2 := by
    rw [hWj_law.variance_eq, variance_id_gaussianReal]
    rfl
  have hcov : cov[Wᵢ, Wⱼε; P] = ρ * σᵢ * σⱼ := by
    have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
    have hWi_mean : ∫ ω, Wᵢ ω ∂P = μᵢ := by
      rw [hWi_law'.integral_eq, integral_id_gaussianReal]
    have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
      rw [hZ.integral_eq, integral_id_gaussianReal]
    have hWi_var : Var[Wᵢ; P] = σᵢ ^ 2 := by
      rw [hWi_law'.variance_eq, variance_id_gaussianReal]
      rfl
    have hsub_law : HasLaw (fun ω ↦ Wᵢ ω - μᵢ) (gaussianReal 0 vᵢ) P := by
      have hc : HasLaw (fun ω ↦ Wᵢ ω - μᵢ)
          ((gaussianReal μᵢ vᵢ).map (fun x : ℝ ↦ x - μᵢ)) P :=
        (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ x - μᵢ).aemeasurable).fun_comp hWi_law'
      simpa [gaussianReal_map_sub_const, sub_self] using hc
    have hWi_mem2 : MemLp (fun ω ↦ Wᵢ ω - μᵢ) 2 P :=
      hsub_law.memLp (memLp_id_gaussianReal' 2 (by simp))
    have hZ_mem2 : MemLp Z 2 P :=
      hZ.memLp (memLp_id_gaussianReal' 2 (by simp))
    have hsq_int : Integrable (fun ω ↦ (Wᵢ ω - μᵢ) ^ 2) P := hWi_mem2.integrable_sq
    have hWZ_int : Integrable (fun ω ↦ (Wᵢ ω - μᵢ) * Z ω) P := hWi_mem2.integrable_mul hZ_mem2
    rw [covariance, hWi_mean, hmean]
    have hexpand : (fun ω ↦ (Wᵢ ω - μᵢ) * (Wⱼε ω - μⱼ)) =
        fun ω ↦ c * (Wᵢ ω - μᵢ) ^ 2 + ε * ((Wᵢ ω - μᵢ) * Z ω) := by
      ext ω
      dsimp only [Wⱼε]
      ring
    rw [hexpand, integral_add (hsq_int.const_mul c) (hWZ_int.const_mul ε),
      integral_const_mul, integral_const_mul]
    have hvar_eq : ∫ ω, (Wᵢ ω - μᵢ) ^ 2 ∂P = σᵢ ^ 2 := by
      rw [← hWi_mean, ← variance_eq_integral hWi.aemeasurable, hWi_var]
    have hind_WZ : IndepFun (fun ω ↦ Wᵢ ω - μᵢ) Z P :=
      hIndep.comp (by fun_prop : Measurable fun x : ℝ ↦ x - μᵢ) measurable_id
    have hWi_int : Integrable Wᵢ P := by
      have hadd := (hWi_mem2.integrable one_le_two).add (integrable_const μᵢ)
      exact hadd.congr (ae_of_all _ fun ω ↦ by dsimp only [Pi.add_apply]; ring)
    have hprod_eq : ∫ ω, (Wᵢ ω - μᵢ) * Z ω ∂P = 0 := by
      rw [hind_WZ.integral_fun_mul_eq_mul_integral
          hWi_mem2.aestronglyMeasurable hZ_mem2.aestronglyMeasurable,
        integral_sub hWi_int (integrable_const μᵢ)]
      simp [hWi_mean, hZ_mean]
    rw [hvar_eq, hprod_eq, mul_zero, add_zero]
    dsimp only [c]
    field_simp [hσᵢ.ne']
  exact ⟨hWj_law, hmean, hvar, hcov⟩

/-- Algebraic simplification of the perturbed threshold `ω̂ᵢⱼ(ε)`. -/
theorem perturbedThreshold_eq {μᵢ μⱼ σᵢ σⱼ ρ ε : ℝ}
    (hσᵢ : 0 < σᵢ) (hσⱼ : 0 < σⱼ) (hρ : |ρ| = 1) (hε : 0 < ε) :
    let σⱼhat := √(σⱼ ^ 2 + ε ^ 2)
    let ρhat := (ρ * σᵢ * σⱼ) / (σᵢ * σⱼhat)
    (μᵢ * σⱼhat - ρhat * μⱼ * σᵢ) / (σᵢ * σⱼhat * √(1 - ρhat ^ 2)) =
      (1 / (σᵢ * ε)) *
        (μᵢ * √(σⱼ ^ 2 + ε ^ 2) - ρ * μⱼ * σᵢ * σⱼ / √(σⱼ ^ 2 + ε ^ 2)) := by
  dsimp only
  set s : ℝ := √(σⱼ ^ 2 + ε ^ 2)
  have hs2 : σⱼ ^ 2 + ε ^ 2 = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hρ2 : ρ ^ 2 = 1 := by
    rw [← sq_abs, hρ]
    norm_num
  have h1m : 1 - ((ρ * σᵢ * σⱼ) / (σᵢ * s)) ^ 2 = (ε / s) ^ 2 := by
    have h1 : ((ρ * σᵢ * σⱼ) / (σᵢ * s)) ^ 2 = σⱼ ^ 2 / s ^ 2 := by
      calc
        ((ρ * σᵢ * σⱼ) / (σᵢ * s)) ^ 2 = ρ ^ 2 * (σⱼ ^ 2 / s ^ 2) := by
          field_simp [hσᵢ.ne', hs.ne']
        _ = σⱼ ^ 2 / s ^ 2 := by rw [hρ2, one_mul]
    rw [h1, div_pow, one_sub_div (pow_ne_zero 2 hs.ne'), ← hs2]
    ring
  rw [h1m, Real.sqrt_sq (div_pos hε hs).le]
  field_simp [hσᵢ.ne', hε.ne', hs.ne']

/-- First-order `O(ε)` expansion of the perturbed threshold `ω̂ᵢⱼ(ε)`. -/
theorem perturbedThreshold_sub_isBigO (μᵢ μⱼ σᵢ σⱼ ρ : ℝ)
    (hσᵢ : 0 < σᵢ) (hσⱼ : 0 < σⱼ) (hρ : |ρ| = 1) :
    (fun ε : ℝ ↦
      (1 / (σᵢ * ε)) *
        (μᵢ * √(σⱼ ^ 2 + ε ^ 2) - ρ * μⱼ * σᵢ * σⱼ / √(σⱼ ^ 2 + ε ^ 2)) -
      (1 / (σᵢ * ε)) * (μᵢ * σⱼ - ρ * μⱼ * σᵢ)) =O[𝓝[>] 0] id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(|μᵢ| * σⱼ + |μⱼ| * σᵢ) / (σᵢ * σⱼ ^ 2), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  set s : ℝ := √(σⱼ ^ 2 + ε ^ 2)
  have hs_ge : σⱼ ≤ s := by
    rw [← Real.sqrt_sq hσⱼ.le]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hs_pos : 0 < s := lt_of_lt_of_le hσⱼ hs_ge
  have hs_sum : σⱼ ≤ s + σⱼ := by linarith
  have hdiff_s : s - σⱼ = ε ^ 2 / (s + σⱼ) := by
    have hs2 : s ^ 2 - σⱼ ^ 2 = ε ^ 2 := by
      dsimp only [s]
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hne : s + σⱼ ≠ 0 := (lt_of_lt_of_le hσⱼ hs_sum).ne'
    field_simp
    linarith [show (s - σⱼ) * (s + σⱼ) = s ^ 2 - σⱼ ^ 2 by ring]
  have hdiff_inv : σⱼ / s - 1 = -ε ^ 2 / (s * (s + σⱼ)) := by
    have hne : s * (s + σⱼ) ≠ 0 := mul_ne_zero hs_pos.ne' (lt_of_lt_of_le hσⱼ hs_sum).ne'
    calc
      σⱼ / s - 1 = -(s - σⱼ) / s := by
        field_simp [hs_pos.ne']
        ring
      _ = -(ε ^ 2 / (s + σⱼ)) / s := by rw [hdiff_s]
      _ = -ε ^ 2 / (s * (s + σⱼ)) := by
        field_simp [hs_pos.ne', (lt_of_lt_of_le hσⱼ hs_sum).ne']
  have herr :
      (1 / (σᵢ * ε)) * (μᵢ * s - ρ * μⱼ * σᵢ * σⱼ / s) -
        (1 / (σᵢ * ε)) * (μᵢ * σⱼ - ρ * μⱼ * σᵢ) =
      (μᵢ / (σᵢ * (s + σⱼ)) + ρ * μⱼ / (s * (s + σⱼ))) * ε := by
    have h1 : (1 / (σᵢ * ε)) * (μᵢ * s - ρ * μⱼ * σᵢ * σⱼ / s) -
        (1 / (σᵢ * ε)) * (μᵢ * σⱼ - ρ * μⱼ * σᵢ) =
        (μᵢ * (s - σⱼ) - ρ * μⱼ * σᵢ * (σⱼ / s - 1)) / (σᵢ * ε) := by
      field_simp [hσᵢ.ne', hε.ne', hs_pos.ne']
      ring
    rw [h1, hdiff_s, hdiff_inv]
    field_simp [hσᵢ.ne', hε.ne', hs_pos.ne', (lt_of_lt_of_le hσⱼ hs_sum).ne']
    ring
  rw [herr, Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_mul, abs_of_pos hε]
  have hbound : |μᵢ / (σᵢ * (s + σⱼ)) + ρ * μⱼ / (s * (s + σⱼ))| ≤
      (|μᵢ| * σⱼ + |μⱼ| * σᵢ) / (σᵢ * σⱼ ^ 2) := by
    have hb1 : |μᵢ / (σᵢ * (s + σⱼ))| ≤ (|μᵢ| * σⱼ) / (σᵢ * σⱼ ^ 2) := by
      rw [abs_div, abs_of_pos (mul_pos hσᵢ (lt_of_lt_of_le hσⱼ hs_sum))]
      calc
        |μᵢ| / (σᵢ * (s + σⱼ)) ≤ |μᵢ| / (σᵢ * σⱼ) := by gcongr
        _ = (|μᵢ| * σⱼ) / (σᵢ * σⱼ ^ 2) := by field_simp [hσᵢ.ne', hσⱼ.ne']
    have hb2 : |ρ * μⱼ / (s * (s + σⱼ))| ≤ (|μⱼ| * σᵢ) / (σᵢ * σⱼ ^ 2) := by
      rw [abs_div, abs_mul, hρ, one_mul,
        abs_of_pos (mul_pos hs_pos (lt_of_lt_of_le hσⱼ hs_sum))]
      have hle_prod : σⱼ ^ 2 ≤ s * (s + σⱼ) := by
        rw [sq]
        exact mul_le_mul hs_ge hs_sum hσⱼ.le hs_pos.le
      calc
        |μⱼ| / (s * (s + σⱼ)) ≤ |μⱼ| / σⱼ ^ 2 := by gcongr
        _ = (|μⱼ| * σᵢ) / (σᵢ * σⱼ ^ 2) := by field_simp [hσᵢ.ne', hσⱼ.ne']
    calc
      |μᵢ / (σᵢ * (s + σⱼ)) + ρ * μⱼ / (s * (s + σⱼ))|
          ≤ |μᵢ / (σᵢ * (s + σⱼ))| + |ρ * μⱼ / (s * (s + σⱼ))| := abs_add_le _ _
      _ ≤ (|μᵢ| * σⱼ) / (σᵢ * σⱼ ^ 2) + (|μⱼ| * σᵢ) / (σᵢ * σⱼ ^ 2) := add_le_add hb1 hb2
      _ = (|μᵢ| * σⱼ + |μⱼ| * σᵢ) / (σᵢ * σⱼ ^ 2) := by ring
  exact mul_le_mul_of_nonneg_right hbound hε.le

/-- Limit of `Φ(ω̂ᵢⱼ(ε))` as `ε → 0⁺`: converges to `symmHeaviside (μᵢ * σⱼ - ρ * μⱼ * σᵢ)`,
using the symmetric Heaviside convention `symmHeaviside 0 = 1 / 2`. -/
theorem tendsto_cdf_perturbedThreshold (μᵢ μⱼ σᵢ σⱼ ρ : ℝ)
    (hσᵢ : 0 < σᵢ) (hσⱼ : 0 < σⱼ) (hρ : |ρ| = 1) :
    Tendsto (fun ε : ℝ ↦ (cdf (gaussianReal 0 1)
      ((1 / (σᵢ * ε)) *
        (μᵢ * √(σⱼ ^ 2 + ε ^ 2) - ρ * μⱼ * σᵢ * σⱼ / √(σⱼ ^ 2 + ε ^ 2))) : ℝ))
      (𝓝[>] 0) (𝓝 (symmHeaviside (μᵢ * σⱼ - ρ * μⱼ * σᵢ))) := by
  let ωhat : ℝ → ℝ := fun ε ↦ (1 / (σᵢ * ε)) *
    (μᵢ * √(σⱼ ^ 2 + ε ^ 2) - ρ * μⱼ * σᵢ * σⱼ / √(σⱼ ^ 2 + ε ^ 2))
  let δ : ℝ := μᵢ * σⱼ - ρ * μⱼ * σᵢ
  let rem : ℝ → ℝ := fun ε ↦ ωhat ε - (1 / (σᵢ * ε)) * δ
  have hrem0 : Tendsto rem (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
      (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact (perturbedThreshold_sub_isBigO μᵢ μⱼ σᵢ σⱼ ρ hσᵢ hσⱼ hρ).trans_tendsto hid
  rcases lt_trichotomy δ 0 with hδ | hδ | hδ
  · have hlead : Tendsto (fun ε : ℝ ↦ (1 / (σᵢ * ε)) * δ) (𝓝[>] 0) atBot := by
      have hpos : Tendsto (fun ε : ℝ ↦ (-δ / σᵢ) * ε⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos (neg_pos.mpr hδ) hσᵢ)
      refine tendsto_atBot.mpr fun B ↦ ?_
      filter_upwards [tendsto_atTop.mp hpos (-B)] with ε hε
      linarith [show (1 / (σᵢ * ε)) * δ = -((-δ / σᵢ) * ε⁻¹) by ring]
    have hω : Tendsto ωhat (𝓝[>] 0) atBot := by
      refine tendsto_atBot.mpr fun B ↦ ?_
      have h1 := tendsto_atBot.mp hlead (B - 1)
      have h2 := (tendsto_order.1 hrem0).2 1 (by norm_num)
      filter_upwards [h1, h2] with ε hε1 hε2
      have heq : ωhat ε = (1 / (σᵢ * ε)) * δ + rem ε := by
        dsimp only [rem]
        ring
      linarith
    rw [symmHeaviside_neg hδ]
    exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp hω
  · have hω : Tendsto ωhat (𝓝[>] 0) (𝓝 0) := by
      refine hrem0.congr fun ε ↦ ?_
      simp [rem, hδ]
    have hcont : ContinuousAt (fun x : ℝ ↦ (cdf (gaussianReal 0 1) x : ℝ)) 0 :=
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0).continuousAt
    have h0 : (cdf (gaussianReal 0 1) 0 : ℝ) = 1 / 2 := by
      simp [cdf_gaussianReal_self]
    change Tendsto (fun ε : ℝ ↦ (cdf (gaussianReal 0 1) (ωhat ε) : ℝ)) (𝓝[>] 0)
      (𝓝 (symmHeaviside δ))
    rw [hδ, symmHeaviside_zero, ← h0]
    exact hcont.tendsto.comp hω
  · have hlead : Tendsto (fun ε : ℝ ↦ (1 / (σᵢ * ε)) * δ) (𝓝[>] 0) atTop := by
      have hpos : Tendsto (fun ε : ℝ ↦ (δ / σᵢ) * ε⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos hδ hσᵢ)
      refine hpos.congr fun ε ↦ ?_
      ring
    have hω : Tendsto ωhat (𝓝[>] 0) atTop := by
      refine tendsto_atTop.mpr fun B ↦ ?_
      have h1 := tendsto_atTop.mp hlead (B + 1)
      have h2 := (tendsto_order.1 hrem0).1 (-1) (by norm_num)
      filter_upwards [h1, h2] with ε hε1 hε2
      have heq : ωhat ε = (1 / (σᵢ * ε)) * δ + rem ε := by
        dsimp only [rem]
        ring
      linarith
    rw [symmHeaviside_pos hδ]
    exact (tendsto_cdf_atTop (gaussianReal 0 1)).comp hω

private lemma integral_max_zero_mul_max_zero_of_abs_corr_eq_one_aux
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : ι}
    (hi : 0 < S i i) (hj : 0 < S j j)
    (hρ : |S i j / (√(S i i) * √(S j j))| = 1) :
    let σᵢ := √(S i i)
    let σⱼ := √(S j j)
    let ρ := S i j / (σᵢ * σⱼ)
    ∫ ω, max (W ω i) 0 * max (W ω j) 0 ∂P =
      ∫ u : ℝ, max (μ i + σᵢ * u) 0 * max (μ j + ρ * σⱼ * u) 0 ∂(gaussianReal 0 1) := by
  dsimp only
  let σᵢ : ℝ := √(S i i)
  let σⱼ : ℝ := √(S j j)
  let ρ : ℝ := S i j / (σᵢ * σⱼ)
  have hσᵢ : 0 < σᵢ := Real.sqrt_pos.mpr hi
  have hσⱼ : 0 < σⱼ := Real.sqrt_pos.mpr hj
  have hpair := hasLaw_standardized_pair_of_hasLaw_multivariateGaussian hW hS i j hi hj
  have hZ₁ : HasLaw (fun ω ↦ (W ω i - μ i) / σᵢ) (gaussianReal 0 1) P := by
    have hfst : HasLaw (Prod.fst ∘ fun ω ↦ ((W ω i - μ i) / σᵢ, (W ω j - μ j) / σⱼ))
        ((bivariateStdNormal ρ).map Prod.fst) P :=
      (⟨measurable_fst.aemeasurable, rfl⟩ :
        HasLaw Prod.fst ((bivariateStdNormal ρ).map Prod.fst) (bivariateStdNormal ρ)).comp
        hpair
    have hmap1 : (bivariateStdNormal ρ).map Prod.fst = gaussianReal 0 1 := by
      rw [bivariateStdGaussian_eq_map_prod_gaussianReal hρ.le,
        Measure.map_map measurable_fst (by fun_prop)]
      simp [Function.comp_def]
    rwa [hmap1] at hfst
  have hae := ae_eq_of_abs_corr_eq_one hW hS hi hj hρ
  dsimp only at hae
  have hcongr : (fun ω ↦ max (W ω i) 0 * max (W ω j) 0) =ᵐ[P]
      fun ω ↦ max (μ i + σᵢ * ((W ω i - μ i) / σᵢ)) 0 *
        max (μ j + ρ * σⱼ * ((W ω i - μ i) / σᵢ)) 0 := by
    filter_upwards [hae] with ω hω
    have h1 : W ω i = μ i + σᵢ * ((W ω i - μ i) / σᵢ) := by
      field_simp [hσᵢ.ne']
      ring
    have h2 : W ω j = μ j + ρ * σⱼ * ((W ω i - μ i) / σᵢ) := by
      rw [hω]
      dsimp only [ρ, σᵢ, σⱼ]
      field_simp [hσᵢ.ne', hσⱼ.ne']
      ring
    conv_lhs => rw [h1, h2]
  rw [integral_congr_ae hcongr, ← integral_map
    (f := fun u : ℝ ↦ max (μ i + σᵢ * u) 0 * max (μ j + ρ * σⱼ * u) 0)
    hZ₁.aemeasurable (by fun_prop), hZ₁.map_eq]

/-- Exact bivariate rectified normal cross-moment when `ρ = 1`. -/
theorem integral_max_zero_mul_max_zero_of_corr_one
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : ι}
    (hi : 0 < S i i) (hj : 0 < S j j)
    (hρ : S i j / (√(S i i) * √(S j j)) = 1) :
    let σᵢ := √(S i i)
    let σⱼ := √(S j j)
    ∫ ω, max (W ω i) 0 * max (W ω j) 0 ∂P =
      symmHeaviside (μ i * σⱼ - μ j * σᵢ) * μ i * σⱼ * gaussianPDFReal 0 1 (μ j / σⱼ) +
        (1 - symmHeaviside (μ i * σⱼ - μ j * σᵢ)) *
          μ j * σᵢ * gaussianPDFReal 0 1 (μ i / σᵢ) +
        (μ i * μ j + σᵢ * σⱼ) * cdf (gaussianReal 0 1) (min (μ i / σᵢ) (μ j / σⱼ)) := by
  dsimp only
  set σᵢ : ℝ := √(S i i)
  set σⱼ : ℝ := √(S j j)
  have hσᵢ : 0 < σᵢ := Real.sqrt_pos.mpr hi
  have hσⱼ : 0 < σⱼ := Real.sqrt_pos.mpr hj
  have habs : |S i j / (σᵢ * σⱼ)| = 1 := by rw [hρ, abs_one]
  rw [integral_max_zero_mul_max_zero_of_abs_corr_eq_one_aux hW hS hi hj habs, hρ, one_mul,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  set a : ℝ := μ i / σᵢ
  set b : ℝ := μ j / σⱼ
  set c : ℝ := max (-a) (-b)
  have hind : (fun u : ℝ ↦ gaussianPDFReal 0 1 u * (max (μ i + σᵢ * u) 0 * max (μ j + σⱼ * u) 0)) =
      (Ioi c).indicator (fun u : ℝ ↦
        (μ i * μ j * gaussianPDFReal 0 1 u +
          (μ i * σⱼ + μ j * σᵢ) * (u * gaussianPDFReal 0 1 u)) +
          σᵢ * σⱼ * (u ^ 2 * gaussianPDFReal 0 1 u)) := by
    ext u
    have h1 : -a < u ↔ 0 < μ i + σᵢ * u := by
      have h : μ i + σᵢ * u = σᵢ * (u - -a) := by dsimp only [a]; field_simp [hσᵢ.ne']; ring
      rw [h, mul_pos_iff_of_pos_left hσᵢ, sub_pos]
    have h2 : -b < u ↔ 0 < μ j + σⱼ * u := by
      have h : μ j + σⱼ * u = σⱼ * (u - -b) := by dsimp only [b]; field_simp [hσⱼ.ne']; ring
      rw [h, mul_pos_iff_of_pos_left hσⱼ, sub_pos]
    by_cases hu : c < u
    · have hu1 : 0 ≤ μ i + σᵢ * u := (h1.mp (lt_of_le_of_lt (le_max_left _ _) hu)).le
      have hu2 : 0 ≤ μ j + σⱼ * u := (h2.mp (lt_of_le_of_lt (le_max_right _ _) hu)).le
      rw [indicator_of_mem hu, max_eq_left hu1, max_eq_left hu2]
      ring
    · rw [indicator_of_notMem hu]
      by_cases hu1 : -a < u
      · have hu2 : ¬ (-b < u) := fun h ↦ hu (max_lt hu1 h)
        rw [max_eq_right (not_lt.mp fun h ↦ hu2 (h2.mpr h)), mul_zero, mul_zero]
      · rw [max_eq_right (not_lt.mp fun h ↦ hu1 (h1.mpr h)), zero_mul, mul_zero]
  have h12 : IntegrableOn (fun u : ℝ ↦ μ i * μ j * gaussianPDFReal 0 1 u +
      (μ i * σⱼ + μ j * σᵢ) * (u * gaussianPDFReal 0 1 u)) (Ioi c) :=
    ((integrable_gaussianPDFReal 0 1).const_mul (μ i * μ j)).add
      (integrable_mul_gaussianPDFReal_zero_one.const_mul (μ i * σⱼ + μ j * σᵢ)) |>.integrableOn
  rw [hind, integral_indicator measurableSet_Ioi,
    integral_add h12 (integrable_sq_mul_gaussianPDFReal_zero_one.const_mul (σᵢ * σⱼ)).integrableOn,
    integral_add ((integrable_gaussianPDFReal 0 1).const_mul (μ i * μ j)).integrableOn
      (integrable_mul_gaussianPDFReal_zero_one.const_mul (μ i * σⱼ + μ j * σᵢ)).integrableOn,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioi_gaussianPDFReal_zero_one c,
    integral_Ioi_mul_gaussianPDFReal_zero_one c,
    integral_Ioi_sq_mul_gaussianPDFReal_zero_one c]
  have hneg_c : -c = min a b := by
    dsimp only [c]
    rw [← min_neg_neg, neg_neg, neg_neg]
  rw [hneg_c]
  have hσᵢa : σᵢ * a = μ i := mul_div_cancel₀ _ hσᵢ.ne'
  have hσⱼb : σⱼ * b = μ j := mul_div_cancel₀ _ hσⱼ.ne'
  rcases lt_trichotomy (μ i * σⱼ - μ j * σᵢ) 0 with hδ | hδ | hδ
  · have hab : a < b := by
      dsimp only [a, b]
      rw [div_lt_div_iff₀ hσᵢ hσⱼ]
      linarith
    have hc : c = -a := max_eq_left (neg_le_neg hab.le)
    rw [symmHeaviside_neg hδ, hc, gaussianPDFReal_zero_neg 1 a]
    linear_combination -(σⱼ * gaussianPDFReal 0 1 a) * hσᵢa
  · have heq_m : μ i * σⱼ = μ j * σᵢ := sub_eq_zero.mp hδ
    have hab : a = b := by
      dsimp only [a, b]
      rw [div_eq_div_iff hσᵢ.ne' hσⱼ.ne']
      exact heq_m
    have hc : c = -a := by simp [c, ← hab]
    rw [hδ, symmHeaviside_zero, hc, gaussianPDFReal_zero_neg 1 a, ← hab]
    linear_combination
      -(σⱼ * gaussianPDFReal 0 1 a) * hσᵢa - ((1 / 2 : ℝ) * gaussianPDFReal 0 1 a) * heq_m
  · have hab : b < a := by
      dsimp only [a, b]
      rw [div_lt_div_iff₀ hσⱼ hσᵢ]
      linarith
    have hc : c = -b := max_eq_right (neg_le_neg hab.le)
    rw [symmHeaviside_pos hδ, hc, gaussianPDFReal_zero_neg 1 b]
    linear_combination -(σᵢ * gaussianPDFReal 0 1 b) * hσⱼb

/-- Diagonal specialization of `integral_max_zero_mul_max_zero_of_corr_one` when `μ i = μ j` and
`S i i = S j j`, recovering the univariate second moment. -/
theorem integral_max_zero_mul_max_zero_of_corr_one_diag
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : ι}
    (hi : 0 < S i i) (hj : 0 < S j j)
    (hρ : S i j / (√(S i i) * √(S j j)) = 1)
    (hμ : μ i = μ j) (hσ : S i i = S j j) :
    ∫ ω, max (W ω i) 0 * max (W ω j) 0 ∂P =
      μ i * √(S i i) * gaussianPDFReal 0 1 (μ i / √(S i i)) +
        (μ i ^ 2 + S i i) * cdf (gaussianReal 0 1) (μ i / √(S i i)) := by
  have h1 := integral_max_zero_mul_max_zero_of_corr_one hW hS hi hj hρ
  dsimp only at h1
  rw [h1, hμ, hσ]
  simp only [sub_self, symmHeaviside_zero, min_self]
  have hsq : √(S j j) * √(S j j) = S j j := Real.mul_self_sqrt hj.le
  linear_combination (cdf (gaussianReal 0 1) (μ j / √(S j j))) * hsq

private lemma integral_Ioo_eq_integral_Ioi_sub_integral_Ioi {g : ℝ → ℝ} (hg : Integrable g)
    {a b : ℝ} (hab : a < b) :
    ∫ x in Ioo a b, g x = (∫ x in Ioi a, g x) - (∫ x in Ioi b, g x) := by
  have hunion : Ioi a = Ioo a b ∪ Ici b := (Ioo_union_Ici_eq_Ioi hab).symm
  have hdisj : Disjoint (Ioo a b) (Ici b) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2 hx1.2
  have hset := setIntegral_union hdisj measurableSet_Ici hg.integrableOn hg.integrableOn
  rw [← hunion, integral_Ici_eq_integral_Ioi] at hset
  linarith

/-- Exact bivariate rectified normal cross-moment when `ρ = -1`. -/
theorem integral_max_zero_mul_max_zero_of_corr_neg_one
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : ι}
    (hi : 0 < S i i) (hj : 0 < S j j)
    (hρ : S i j / (√(S i i) * √(S j j)) = -1) :
    let σᵢ := √(S i i)
    let σⱼ := √(S j j)
    ∫ ω, max (W ω i) 0 * max (W ω j) 0 ∂P =
      symmHeaviside (μ i * σⱼ + μ j * σᵢ) *
          (μ i * σⱼ * gaussianPDFReal 0 1 (μ j / σⱼ) +
            μ j * σᵢ * gaussianPDFReal 0 1 (μ i / σᵢ)) +
        (μ i * μ j - σᵢ * σⱼ) *
          max (cdf (gaussianReal 0 1) (μ i / σᵢ) + cdf (gaussianReal 0 1) (μ j / σⱼ) - 1) 0 := by
  dsimp only
  set σᵢ : ℝ := √(S i i)
  set σⱼ : ℝ := √(S j j)
  have hσᵢ : 0 < σᵢ := Real.sqrt_pos.mpr hi
  have hσⱼ : 0 < σⱼ := Real.sqrt_pos.mpr hj
  have habs : |S i j / (σᵢ * σⱼ)| = 1 := by rw [hρ]; norm_num
  rw [integral_max_zero_mul_max_zero_of_abs_corr_eq_one_aux hW hS hi hj habs, hρ,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  set a : ℝ := μ i / σᵢ
  set b : ℝ := μ j / σⱼ
  have h1_iff : ∀ u : ℝ, -a < u ↔ 0 < μ i + σᵢ * u := fun u ↦ by
    have h : μ i + σᵢ * u = σᵢ * (u - -a) := by dsimp only [a]; field_simp [hσᵢ.ne']; ring
    rw [h, mul_pos_iff_of_pos_left hσᵢ, sub_pos]
  have h2_iff : ∀ u : ℝ, u < b ↔ 0 < μ j + -1 * σⱼ * u := fun u ↦ by
    have h : μ j + -1 * σⱼ * u = σⱼ * (b - u) := by dsimp only [b]; field_simp [hσⱼ.ne']; ring
    rw [h, mul_pos_iff_of_pos_left hσⱼ, sub_pos]
  rcases le_or_gt (μ i * σⱼ + μ j * σᵢ) 0 with hle | hpos
  · have hab_le : b ≤ -a := by
      have hsum_le : a + b ≤ 0 := by
        dsimp only [a, b]
        rw [div_add_div _ _ hσᵢ.ne' hσⱼ.ne']
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hσᵢ hσⱼ).le
      linarith
    have hzero : (fun u : ℝ ↦
        gaussianPDFReal 0 1 u * (max (μ i + σᵢ * u) 0 * max (μ j + -1 * σⱼ * u) 0)) =
        fun _ ↦ 0 := by
      ext u
      rcases le_total u (-a) with hu | hu
      · have hu1 : μ i + σᵢ * u ≤ 0 := not_lt.mp fun h ↦ not_le.mpr ((h1_iff u).mpr h) hu
        rw [max_eq_right hu1, zero_mul, mul_zero]
      · have hu2 : μ j + -1 * σⱼ * u ≤ 0 :=
          not_lt.mp fun h ↦ not_le.mpr ((h2_iff u).mpr h) (le_trans hab_le hu)
        rw [max_eq_right hu2, mul_zero, mul_zero]
    rw [hzero, integral_zero]
    have hcdf_le : cdf (gaussianReal 0 1) a + cdf (gaussianReal 0 1) b - 1 ≤ 0 := by
      have hmono : cdf (gaussianReal 0 1) b ≤ cdf (gaussianReal 0 1) (-a) :=
        (monotone_cdf (gaussianReal 0 1)) hab_le
      rw [cdf_gaussianReal_zero_one_neg] at hmono
      linarith
    rw [max_eq_right hcdf_le, mul_zero, add_zero]
    rcases lt_or_eq_of_le hle with hlt | heq0
    · rw [symmHeaviside_neg hlt, zero_mul]
    · have hb_eq : b = -a := by
        have hsum_ge : 0 ≤ a + b := by
          dsimp only [a, b]
          rw [div_add_div _ _ hσᵢ.ne' hσⱼ.ne']
          exact div_nonneg (by linarith) (mul_pos hσᵢ hσⱼ).le
        linarith
      have hpdf_eq : gaussianPDFReal 0 1 b = gaussianPDFReal 0 1 a := by
        rw [hb_eq, gaussianPDFReal_zero_neg 1 a]
      have hcoef0 : μ i * σⱼ * gaussianPDFReal 0 1 b + μ j * σᵢ * gaussianPDFReal 0 1 a = 0 := by
        rw [hpdf_eq]
        linear_combination heq0 * gaussianPDFReal 0 1 a
      rw [hcoef0, mul_zero]
  · have hab_lt : -a < b := by
      have hsum_pos : 0 < a + b := by
        dsimp only [a, b]
        rw [div_add_div _ _ hσᵢ.ne' hσⱼ.ne']
        exact div_pos (by linarith) (mul_pos hσᵢ hσⱼ)
      linarith
    have hind : (fun u : ℝ ↦
        gaussianPDFReal 0 1 u * (max (μ i + σᵢ * u) 0 * max (μ j + -1 * σⱼ * u) 0)) =
        (Ioo (-a) b).indicator (fun u : ℝ ↦
          (μ i * μ j * gaussianPDFReal 0 1 u +
            (μ j * σᵢ - μ i * σⱼ) * (u * gaussianPDFReal 0 1 u)) -
            σᵢ * σⱼ * (u ^ 2 * gaussianPDFReal 0 1 u)) := by
      ext u
      by_cases hu : u ∈ Ioo (-a) b
      · rw [indicator_of_mem hu, max_eq_left ((h1_iff u).mp hu.1).le,
          max_eq_left ((h2_iff u).mp hu.2).le]
        ring
      · rw [indicator_of_notMem hu]
        rcases not_and_or.mp hu with h1 | h2
        · rw [max_eq_right (not_lt.mp fun h ↦ h1 ((h1_iff u).mpr h)), zero_mul, mul_zero]
        · rw [max_eq_right (not_lt.mp fun h ↦ h2 ((h2_iff u).mpr h)), mul_zero, mul_zero]
    have h12 : Integrable (fun u : ℝ ↦ μ i * μ j * gaussianPDFReal 0 1 u +
        (μ j * σᵢ - μ i * σⱼ) * (u * gaussianPDFReal 0 1 u)) :=
      ((integrable_gaussianPDFReal 0 1).const_mul (μ i * μ j)).add
        (integrable_mul_gaussianPDFReal_zero_one.const_mul (μ j * σᵢ - μ i * σⱼ))
    rw [hind, integral_indicator measurableSet_Ioo,
      integral_sub h12.integrableOn
        (integrable_sq_mul_gaussianPDFReal_zero_one.const_mul (σᵢ * σⱼ)).integrableOn,
      integral_add ((integrable_gaussianPDFReal 0 1).const_mul (μ i * μ j)).integrableOn
        (integrable_mul_gaussianPDFReal_zero_one.const_mul (μ j * σᵢ - μ i * σⱼ)).integrableOn,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_Ioo_eq_integral_Ioi_sub_integral_Ioi (integrable_gaussianPDFReal 0 1) hab_lt,
      integral_Ioo_eq_integral_Ioi_sub_integral_Ioi integrable_mul_gaussianPDFReal_zero_one hab_lt,
      integral_Ioo_eq_integral_Ioi_sub_integral_Ioi integrable_sq_mul_gaussianPDFReal_zero_one
        hab_lt,
      integral_Ioi_gaussianPDFReal_zero_one (-a), integral_Ioi_gaussianPDFReal_zero_one b,
      integral_Ioi_mul_gaussianPDFReal_zero_one (-a),
      integral_Ioi_mul_gaussianPDFReal_zero_one b,
      integral_Ioi_sq_mul_gaussianPDFReal_zero_one (-a),
      integral_Ioi_sq_mul_gaussianPDFReal_zero_one b,
      neg_neg, gaussianPDFReal_zero_neg 1 a, cdf_gaussianReal_zero_one_neg b]
    have hcdf_pos : 0 ≤ cdf (gaussianReal 0 1) a + cdf (gaussianReal 0 1) b - 1 := by
      have hmono : cdf (gaussianReal 0 1) (-a) ≤ cdf (gaussianReal 0 1) b :=
        (monotone_cdf (gaussianReal 0 1)) hab_lt.le
      rw [cdf_gaussianReal_zero_one_neg] at hmono
      linarith
    rw [symmHeaviside_pos hpos, one_mul, max_eq_left hcdf_pos]
    have hσᵢa : σᵢ * a = μ i := mul_div_cancel₀ _ hσᵢ.ne'
    have hσⱼb : σⱼ * b = μ j := mul_div_cancel₀ _ hσⱼ.ne'
    linear_combination
      (σⱼ * gaussianPDFReal 0 1 a) * hσᵢa + (σᵢ * gaussianPDFReal 0 1 b) * hσⱼb

/-- Covariance identity `Cov[max(Wᵢ, 0), max(Wⱼ, 0)] = 𝔼[max(Wᵢ, 0) * max(Wⱼ, 0)] -
𝔼[max(Wᵢ, 0)] * 𝔼[max(Wⱼ, 0)]` for any multivariate Gaussian vector `W ~ N(μ, S)`. -/
theorem covariance_max_zero_of_hasLaw_multivariateGaussian
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) (i j : ι) :
    cov[fun ω ↦ max (W ω i) 0, fun ω ↦ max (W ω j) 0; P] =
      ∫ ω, max (W ω i) 0 * max (W ω j) 0 ∂P -
        (∫ ω, max (W ω i) 0 ∂P) * (∫ ω, max (W ω j) 0 ∂P) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  exact covariance_eq_sub
    (memLp_two_max_zero_coord_of_hasLaw_multivariateGaussian hW hS i)
    (memLp_two_max_zero_coord_of_hasLaw_multivariateGaussian hW hS j)

end PerfectCorrelation

/-! ### 5. Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness: on the correlated `2 × 2` Gaussian distribution with mean `(2, -3)`,
variances `(4, 9)`, and covariance `3` (`ρ = 1 / 2`), all hypotheses of
`integral_max_zero_mul_max_zero_of_abs_lt_one` hold jointly and the cross-moment equals the
explicit closed-form expression. -/
theorem exists_rectified_bivariateGaussian_witness :
    ∃ (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
      S.PosDef ∧ 0 < S 0 0 ∧ 0 < S 1 1 ∧
      |S 0 1 / (√(S 0 0) * √(S 1 1))| < 1 ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), max (x 0) 0 * max (x 1) 0 ∂multivariateGaussian μ S =
        (-3) * 2 * gaussianPDFReal 0 1 1 * cdf (gaussianReal 0 1) (-3 / √3) +
          2 * 3 * gaussianPDFReal 0 1 (-1) * cdf (gaussianReal 0 1) (3 / √3) +
          2 * 3 * (3 / 4) * bivariateStdGaussianPDF 1 (-1) (1 / 2) +
          (-3) * bivariateStdGaussianCDF 1 (-1) (1 / 2) := by
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -3]
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![4, 3; 3, 9]
  have hS_psd : S.PosSemidef :=
    (Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℝ) 4 3 9).mpr (by norm_num)
  have hS_pd : S.PosDef := by
    refine hS_psd.posDef_iff_det_ne_zero.mpr ?_
    rw [Matrix.det_fin_two]
    norm_num [S]
  have h00 : 0 < S 0 0 := by norm_num [S]
  have h11 : 0 < S 1 1 := by norm_num [S]
  have h4 : √(S 0 0) = 2 := by
    rw [show S 0 0 = 2 ^ 2 by norm_num [S], Real.sqrt_sq (by norm_num)]
  have h9 : √(S 1 1) = 3 := by
    rw [show S 1 1 = 3 ^ 2 by norm_num [S], Real.sqrt_sq (by norm_num)]
  have h01 : S 0 1 = 3 := by norm_num [S]
  have hρ_eq : S 0 1 / (√(S 0 0) * √(S 1 1)) = 1 / 2 := by
    rw [h01, h4, h9]
    norm_num
  have hρ_lt : |S 0 1 / (√(S 0 0) * √(S 1 1))| < 1 := by
    rw [hρ_eq]
    norm_num
  refine ⟨μ, S, hS_pd, h00, h11, hρ_lt, ?_⟩
  have hlaw : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian μ S) (multivariateGaussian μ S) := HasLaw.id
  have hmain := integral_max_zero_mul_max_zero_of_abs_lt_one hlaw hS_psd h00 h11 hρ_lt
  dsimp only [id] at hmain
  have hμ0 : μ 0 = 2 := rfl
  have hμ1 : μ 1 = -3 := rfl
  rw [hmain, hμ0, hμ1, hρ_eq, h4, h9]
  have hs : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
    rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hs]
  have hω1 : (-3 * 2 - 1 / 2 * 2 * 3) / (2 * 3 * (√3 / 2)) = -3 / √3 := by field_simp; ring
  have hω2 : (2 * 3 - 1 / 2 * -3 * 2) / (2 * 3 * (√3 / 2)) = 3 / √3 := by field_simp; ring
  rw [hω1, hω2]
  norm_num

end Witness

end ProbabilityTheory
