module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.SkewNormal.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic
public import TauCeti.Probability.HasLaw

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Mixture.Basic
import TauCeti.Probability.Distributions.StudentT.ChiSquared

/-!
# Scale Mixtures of Skew-Normal Distributions, Skew-$t$ Law, and Skew-Normal MLR

This module develops three families and monotonicity properties in univariate probability:

1. **Scale mixtures of skew-normal (SMSN) distributions** (Branco and Dey, 2001; Azzalini and
   Capitanio, 2014): densities `ProbabilityTheory.smsnPDFReal` and `ProbabilityTheory.smsnPDF`,
   law `ProbabilityTheory.smsnMeasure`, `withDensity` presentation, integrability, positivity,
   mixture CDF formula, strict CDF monotonicity, atomlessness, continuity and CDF derivative
   under `√u` integrability, stochastic representation `ξ + W / √U`, Dirac-`1` skew-normal
   reduction, and `α = 0` symmetric scale-mixture-of-normals reduction.
2. **Azzalini–Capitanio skew-$t$ distribution** (Azzalini and Capitanio, 2003): mixing measure
   `ProbabilityTheory.skewTMixingMeasure`, densities and law `ProbabilityTheory.skewTPDFReal`,
   `ProbabilityTheory.skewTPDF`, and `ProbabilityTheory.skewTMeasure`, `√u` integrability,
   positivity, continuity, CDF derivative, strict CDF monotonicity, atomlessness, stochastic
   representation `ξ + W / √(V / ν)`, and Student-$t$ reduction at `(ξ, ω, α) = (0, 1, 0)`.
3. **Gaussian inverse Mills' ratio and skew-normal location-shift monotone likelihood ratio**:
   positivity `0 < t * Φ(t) + φ(t)`, strict decrease of `t ↦ φ(t) / Φ(t)`, and positive lower
   bound `(ξ₁ - ξ₀) / ω ^ 2` on the log-likelihood-ratio derivative yielding strict MLR.

## Main declarations

* `ProbabilityTheory.smsnPDFReal`, `ProbabilityTheory.smsnPDF`, `ProbabilityTheory.smsnMeasure`,
  `ProbabilityTheory.smsnMeasure_eq_withDensity`, `ProbabilityTheory.hasLaw_smsnMeasure`.
* `ProbabilityTheory.skewTMixingMeasure`, `ProbabilityTheory.skewTPDFReal`,
  `ProbabilityTheory.skewTPDF`, `ProbabilityTheory.skewTMeasure`,
  `ProbabilityTheory.hasLaw_skewTMeasure`, `ProbabilityTheory.skewTMeasure_zero_one_zero`.
* `ProbabilityTheory.pos_mul_cdf_gaussianReal_add_pdf`,
  `ProbabilityTheory.strictAnti_gaussianPDFReal_div_cdf`,
  `ProbabilityTheory.le_deriv_log_skewNormalPDFReal_div`,
  `ProbabilityTheory.strictMono_skewNormalPDFReal_div_of_lt`.

## References

* Renato de Paula, Helena Mouriño, Tiago Dias Domingues, *Parametric ROC Analysis and Optimal
  Cutoff Selection under Scale Mixtures of Skew-Normal Distributions: A Decision-Theoretic
  Framework with Asymptotic Inference*, arXiv:2605.07829 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Scale Mixtures of Skew-Normal (SMSN) Distributions -/

section SMSN

/-- The real-valued probability density function of a scale mixture of skew-normal (SMSN)
distribution with location `ξ`, scale `ω`, shape `α`, and mixing measure `H` on `(0, ∞)`,
extended by `0` when `ω ≤ 0`. -/
def smsnPDFReal (ξ ω α : ℝ) (H : Measure ℝ) (x : ℝ) : ℝ :=
  if 0 < ω then ∫ u in Set.Ioi 0, skewNormalPDFReal ξ (ω / √u) α x ∂H else 0

/-- The `ℝ≥0∞`-valued density of a scale mixture of skew-normal distribution. -/
def smsnPDF (ξ ω α : ℝ) (H : Measure ℝ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (smsnPDFReal ξ ω α H x)

/-- The scale mixture of skew-normal (SMSN) measure with location `ξ`, scale `ω`, shape `α`,
and mixing measure `H` on `(0, ∞)`, extended by `0` when `ω ≤ 0`. -/
def smsnMeasure (ξ ω α : ℝ) (H : Measure ℝ) : Measure ℝ :=
  if 0 < ω then (H.restrict (Set.Ioi 0)).bind (fun u ↦ skewNormalMeasure ξ (ω / √u) α) else 0

/-- Definitional unfolding of `smsnPDFReal`. -/
theorem smsnPDFReal_def (ξ ω α : ℝ) (H : Measure ℝ) (x : ℝ) :
    smsnPDFReal ξ ω α H x =
      if 0 < ω then ∫ u in Set.Ioi 0, skewNormalPDFReal ξ (ω / √u) α x ∂H else 0 := by rfl

/-- Definitional unfolding of `smsnPDF`. -/
theorem smsnPDF_def (ξ ω α : ℝ) (H : Measure ℝ) (x : ℝ) :
    smsnPDF ξ ω α H x = ENNReal.ofReal (smsnPDFReal ξ ω α H x) := by rfl

/-- Definitional unfolding of `smsnMeasure`. -/
theorem smsnMeasure_def (ξ ω α : ℝ) (H : Measure ℝ) :
    smsnMeasure ξ ω α H =
      if 0 < ω then (H.restrict (Set.Ioi 0)).bind (fun u ↦ skewNormalMeasure ξ (ω / √u) α)
      else 0 := by rfl

@[simp, grind =] theorem smsnPDFReal_of_pos {ω : ℝ} (hω : 0 < ω) (ξ α : ℝ) (H : Measure ℝ) (x : ℝ) :
    smsnPDFReal ξ ω α H x = ∫ u in Set.Ioi 0, skewNormalPDFReal ξ (ω / √u) α x ∂H := by
  rw [smsnPDFReal_def, ite_eq_left hω]

@[simp, grind =] theorem smsnPDFReal_of_nonpos {ω : ℝ} (hω : ω ≤ 0) (ξ α : ℝ) (H : Measure ℝ)
    (x : ℝ) : smsnPDFReal ξ ω α H x = 0 := by rw [smsnPDFReal_def, ite_eq_right (not_lt.mpr hω)]

@[simp, grind =] theorem smsnPDF_of_pos {ω : ℝ} (hω : 0 < ω) (ξ α : ℝ) (H : Measure ℝ) (x : ℝ) :
    smsnPDF ξ ω α H x =
      ENNReal.ofReal (∫ u in Set.Ioi 0, skewNormalPDFReal ξ (ω / √u) α x ∂H) := by
  rw [smsnPDF_def, smsnPDFReal_of_pos hω]

@[simp, grind =] theorem smsnPDF_of_nonpos {ω : ℝ} (hω : ω ≤ 0) (ξ α : ℝ) (H : Measure ℝ) (x : ℝ) :
    smsnPDF ξ ω α H x = 0 := by rw [smsnPDF_def, smsnPDFReal_of_nonpos hω, ENNReal.ofReal_zero]

@[simp, grind =] theorem smsnMeasure_of_pos {ω : ℝ} (hω : 0 < ω) (ξ α : ℝ) (H : Measure ℝ) :
    smsnMeasure ξ ω α H =
      (H.restrict (Set.Ioi 0)).bind (fun u ↦ skewNormalMeasure ξ (ω / √u) α) := by
  rw [smsnMeasure_def, ite_eq_left hω]

@[simp, grind =] theorem smsnMeasure_of_nonpos {ω : ℝ} (hω : ω ≤ 0) (ξ α : ℝ) (H : Measure ℝ) :
    smsnMeasure ξ ω α H = 0 := by rw [smsnMeasure_def, ite_eq_right (not_lt.mpr hω)]

/-- The SMSN density `smsnPDFReal` is nonnegative everywhere. -/
theorem smsnPDFReal_nonneg (ξ ω α : ℝ) (H : Measure ℝ) (x : ℝ) : 0 ≤ smsnPDFReal ξ ω α H x := by
  rcases le_or_gt ω 0 with hω | hω
  · rw [smsnPDFReal_of_nonpos hω]
  · rw [smsnPDFReal_of_pos hω]; exact integral_nonneg fun u ↦ skewNormalPDFReal_nonneg _ _ _ _

@[simp, grind =] theorem toReal_smsnPDF (ξ ω α : ℝ) (H : Measure ℝ) (x : ℝ) :
    (smsnPDF ξ ω α H x).toReal = smsnPDFReal ξ ω α H x :=
  ENNReal.toReal_ofReal (smsnPDFReal_nonneg ξ ω α H x)

private lemma measurable_uncurry_smsnKernelReal (ξ ω α : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ skewNormalPDFReal ξ (ω / √p.1) α p.2 :=
  measurable_uncurry_skewNormalPDFReal.comp
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ((ξ, ω / √p.1, α), p.2))

private lemma measurable_uncurry_smsnKernel (ξ ω α : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ skewNormalPDF ξ (ω / √p.1) α p.2 :=
  measurable_uncurry_skewNormalPDF.comp
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ((ξ, ω / √p.1, α), p.2))

private lemma measurable_smsnKernel (ξ ω α : ℝ) :
    Measurable fun u : ℝ ↦ skewNormalMeasure ξ (ω / √u) α :=
  measurable_skewNormalMeasure.comp (by fun_prop : Measurable fun u : ℝ ↦ (ξ, ω / √u, α))

/-- The real-valued SMSN density is measurable whenever `H` is `SFinite`. -/
@[fun_prop] theorem measurable_smsnPDFReal (ξ ω α : ℝ) (H : Measure ℝ) [SFinite H] :
    Measurable (smsnPDFReal ξ ω α H) := by
  rcases le_or_gt ω 0 with hω | hω
  · rw [funext (smsnPDFReal_of_nonpos hω ξ α H)]; exact measurable_const
  · rw [funext (smsnPDFReal_of_pos hω ξ α H)]
    exact (measurable_uncurry_smsnKernelReal ξ ω α).stronglyMeasurable.integral_prod_left.measurable

/-- The `ℝ≥0∞`-valued SMSN density is measurable whenever `H` is `SFinite`. -/
@[fun_prop] theorem measurable_smsnPDF (ξ ω α : ℝ) (H : Measure ℝ) [SFinite H] :
    Measurable (smsnPDF ξ ω α H) := (measurable_smsnPDFReal ξ ω α H).ennreal_ofReal

private lemma inv_sqrt_two_pi_le_one : (√(2 * π))⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ ((Real.le_sqrt zero_le_one (by positivity)).mpr
    (by linarith [Real.pi_gt_three]))

private lemma gaussianPDFReal_zero_one_le_one (y : ℝ) : gaussianPDFReal 0 1 y ≤ 1 := by
  rw [gaussianPDFReal_zero_one]
  simpa using mul_le_mul inv_sqrt_two_pi_le_one
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (Real.exp_nonneg _) zero_le_one

private lemma skewNormalPDFReal_div_sqrt_le_mul_sqrt {ω u : ℝ} (hω : 0 < ω) (hu : 0 < u)
    (ξ α x : ℝ) : skewNormalPDFReal ξ (ω / √u) α x ≤ (2 / ω) * √u := by
  have hs : 0 < ω / √u := div_pos hω (Real.sqrt_pos.mpr hu)
  rw [skewNormalPDFReal_of_pos hs, div_div_eq_mul_div, mul_div_right_comm]
  set y := (x - ξ) / (ω / √u)
  have hc : 0 ≤ (2 / ω) * √u := by positivity
  calc
    (2 / ω) * √u * gaussianPDFReal 0 1 y * cdf (gaussianReal 0 1) (α * y)
      ≤ (2 / ω) * √u * gaussianPDFReal 0 1 y * 1 :=
        mul_le_mul_of_nonneg_left (cdf_le_one _ _) (mul_nonneg hc (gaussianPDFReal_nonneg 0 1 y))
    _ ≤ (2 / ω) * √u * 1 * 1 := by
        rw [mul_one, mul_one]
        exact mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le_one y) hc
    _ = (2 / ω) * √u := by ring

private lemma skewNormalPDFReal_div_sqrt_le_of_ne {ω u ξ x : ℝ} (hω : 0 < ω) (hu : 0 < u)
    (hx : x ≠ ξ) (α : ℝ) : skewNormalPDFReal ξ (ω / √u) α x ≤ 2 / |x - ξ| := by
  have hsu : 0 < √u := Real.sqrt_pos.mpr hu
  have hs : 0 < ω / √u := div_pos hω hsu
  have hdx : 0 < |x - ξ| := abs_pos.mpr (sub_ne_zero.mpr hx)
  rw [skewNormalPDFReal_of_pos hs, gaussianPDFReal_zero_one]
  set y := (x - ξ) / (ω / √u)
  have hy_abs : |y| = (|x - ξ| / ω) * √u := by
    dsimp only [y]
    rw [div_div_eq_mul_div, mul_div_right_comm, abs_mul, abs_div, abs_of_pos hω, abs_of_pos hsu]
  have hbound : |y| * Real.exp (-(y ^ 2 / 2)) ≤ 1 := by
    have hpoly : |y| ≤ 1 + y ^ 2 / 2 := by linarith [sq_nonneg (|y| - 1), sq_abs y]
    have hexp : 1 + y ^ 2 / 2 ≤ Real.exp (y ^ 2 / 2) := by
      simpa [add_comm] using Real.add_one_le_exp (y ^ 2 / 2)
    have hmul := mul_le_mul_of_nonneg_right (hpoly.trans hexp) (Real.exp_nonneg (-(y ^ 2 / 2)))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hrew : (2 / (ω / √u)) * Real.exp (-(y ^ 2 / 2)) =
      (2 / |x - ξ|) * (|y| * Real.exp (-(y ^ 2 / 2))) := by
    rw [hy_abs]; field_simp [hω.ne', hdx.ne', hsu.ne']
  calc
    2 / (ω / √u) * ((√(2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2))) * cdf (gaussianReal 0 1) (α * y)
      ≤ 2 / (ω / √u) * (1 * Real.exp (-(y ^ 2 / 2))) * 1 := by
        refine mul_le_mul ?_ (cdf_le_one _ _) (cdf_nonneg _ _) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le_one (Real.exp_nonneg _)
    _ = (2 / |x - ξ|) * (|y| * Real.exp (-(y ^ 2 / 2))) := by rw [← hrew]; ring
    _ ≤ 2 / |x - ξ| := mul_le_of_le_one_right (by positivity) hbound

private lemma integrableOn_skewNormalPDFReal_of_ne {ω ξ x : ℝ} (hω : 0 < ω) (hx : x ≠ ξ) (α : ℝ)
    (H : Measure ℝ) [IsFiniteMeasure H] :
    IntegrableOn (fun u ↦ skewNormalPDFReal ξ (ω / √u) α x) (Set.Ioi 0) H := by
  have hm : Measurable (fun u : ℝ ↦ skewNormalPDFReal ξ (ω / √u) α x) :=
    (measurable_uncurry_smsnKernelReal ξ ω α).comp
      (Measurable.prodMk measurable_id measurable_const)
  refine Integrable.of_bound hm.aestronglyMeasurable (2 / |x - ξ|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (skewNormalPDFReal_nonneg _ _ _ _)]
  exact skewNormalPDFReal_div_sqrt_le_of_ne hω hu hx α

private lemma integrableOn_skewNormalPDFReal_of_sqrt {ω : ℝ} (hω : 0 < ω) (ξ α x : ℝ)
    {H : Measure ℝ} (hsqrt : IntegrableOn (fun u ↦ √u) (Set.Ioi 0) H) :
    IntegrableOn (fun u ↦ skewNormalPDFReal ξ (ω / √u) α x) (Set.Ioi 0) H := by
  have hm : Measurable (fun u : ℝ ↦ skewNormalPDFReal ξ (ω / √u) α x) :=
    (measurable_uncurry_smsnKernelReal ξ ω α).comp
      (Measurable.prodMk measurable_id measurable_const)
  refine (hsqrt.const_mul (2 / ω)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (skewNormalPDFReal_nonneg _ _ _ _)]
  exact skewNormalPDFReal_div_sqrt_le_mul_sqrt hω hu ξ α x

private lemma pos_smsnPDFReal_of_integrableOn {ω : ℝ} (hω : 0 < ω) {H : Measure ℝ}
    (hH : H (Set.Ioi 0) ≠ 0) {ξ α x : ℝ}
    (hint : IntegrableOn (fun u ↦ skewNormalPDFReal ξ (ω / √u) α x) (Set.Ioi 0) H) :
    0 < smsnPDFReal ξ ω α H x := by
  rw [smsnPDFReal_of_pos hω, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun u ↦ skewNormalPDFReal_nonneg _ _ _ _) hint]
  have hsup : Function.support (fun u : ℝ ↦ skewNormalPDFReal ξ (ω / √u) α x) ∩ Set.Ioi 0 =
      Set.Ioi 0 := by
    ext u; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi, and_iff_right_iff_imp]
    exact fun hu ↦ (skewNormalPDFReal_pos (div_pos hω (Real.sqrt_pos.mpr hu)) ξ α x).ne'
  rw [hsup]; exact pos_iff_ne_zero.mpr hH

/-- When `0 < ω` and `H (Set.Ioi 0) ≠ 0`, `smsnPDFReal ξ ω α H x > 0` for every `x ≠ ξ`. -/
theorem smsnPDFReal_pos_of_ne {ω : ℝ} (hω : 0 < ω) {H : Measure ℝ} [IsFiniteMeasure H]
    (hH : H (Set.Ioi 0) ≠ 0) {ξ x : ℝ} (hx : x ≠ ξ) (α : ℝ) : 0 < smsnPDFReal ξ ω α H x :=
  pos_smsnPDFReal_of_integrableOn hω hH (integrableOn_skewNormalPDFReal_of_ne hω hx α H)

/-- Under `0 < ω`, `H (Set.Ioi 0) ≠ 0`, and `√u` integrability, `smsnPDFReal ξ ω α H x > 0`. -/
theorem smsnPDFReal_pos {ω : ℝ} (hω : 0 < ω) {H : Measure ℝ} (hH : H (Set.Ioi 0) ≠ 0)
    (hsqrt : IntegrableOn (fun u ↦ √u) (Set.Ioi 0) H) (ξ α x : ℝ) : 0 < smsnPDFReal ξ ω α H x :=
  pos_smsnPDFReal_of_integrableOn hω hH (integrableOn_skewNormalPDFReal_of_sqrt hω ξ α x hsqrt)

private lemma lintegral_smsnKernel_univ {ω : ℝ} (hω : 0 < ω) (ξ α : ℝ) (H : Measure ℝ) :
    ∫⁻ u in Set.Ioi 0, skewNormalMeasure ξ (ω / √u) α Set.univ ∂H = H (Set.Ioi 0) := by
  have h1 : ∀ᵐ u ∂H.restrict (Set.Ioi 0), skewNormalMeasure ξ (ω / √u) α Set.univ = 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    let _ := isProbabilityMeasure_skewNormalMeasure (div_pos hω (Real.sqrt_pos.mpr hu)) ξ α
    exact measure_univ
  rw [lintegral_congr_ae h1, lintegral_const, one_mul, Measure.restrict_apply_univ]

/-- `smsnMeasure ξ ω α H` is a finite measure whenever `H` is a finite measure. -/
instance instIsFiniteMeasureSmsnMeasure (ξ ω α : ℝ) (H : Measure ℝ) [IsFiniteMeasure H] :
    IsFiniteMeasure (smsnMeasure ξ ω α H) := by
  refine ⟨?_⟩; rcases le_or_gt ω 0 with hω | hω
  · simp [smsnMeasure_of_nonpos hω]
  · rw [smsnMeasure_of_pos hω, Measure.bind_apply MeasurableSet.univ
      (measurable_smsnKernel ξ ω α).aemeasurable, lintegral_smsnKernel_univ hω]
    exact measure_lt_top H (Set.Ioi 0)

private lemma restrict_Ioi_eq_self_of_Iic_zero {H : Measure ℝ} (hH : H (Set.Iic 0) = 0) :
    H.restrict (Set.Ioi 0) = H := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff, show {a : ℝ | a ∉ Set.Ioi (0 : ℝ)} = Set.Iic 0 by ext a; simp]; exact hH

private lemma measure_Ioi_zero_ne_zero_of_Iic_zero {H : Measure ℝ} [IsProbabilityMeasure H]
    (hH : H (Set.Iic 0) = 0) : H (Set.Ioi 0) ≠ 0 := by
  have hu : (H.restrict (Set.Ioi 0)) Set.univ = 1 := by
    rw [restrict_Ioi_eq_self_of_Iic_zero hH, measure_univ]
  rw [Measure.restrict_apply_univ] at hu; simp [hu]

private lemma ae_volume_ne (ξ : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ ξ := by rw [ae_iff]; simp

/-- `smsnMeasure ξ ω α H` is a probability measure when `0 < ω` and `H (Set.Iic 0) = 0`. -/
theorem isProbabilityMeasure_smsnMeasure {ω : ℝ} (hω : 0 < ω) (ξ α : ℝ) (H : Measure ℝ)
    [IsProbabilityMeasure H] (hH : H (Set.Iic 0) = 0) :
    IsProbabilityMeasure (smsnMeasure ξ ω α H) := by
  refine ⟨?_⟩
  rw [smsnMeasure_of_pos hω, Measure.bind_apply MeasurableSet.univ
    (measurable_smsnKernel ξ ω α).aemeasurable, lintegral_smsnKernel_univ hω,
    ← Measure.restrict_apply_univ, restrict_Ioi_eq_self_of_Iic_zero hH, measure_univ]

/-- For finite `H`, `smsnMeasure ξ ω α H` has Lebesgue density `smsnPDF ξ ω α H`. -/
theorem smsnMeasure_eq_withDensity (ξ ω α : ℝ) (H : Measure ℝ) [IsFiniteMeasure H] :
    smsnMeasure ξ ω α H = volume.withDensity (smsnPDF ξ ω α H) := by
  rcases le_or_gt ω 0 with hω | hω
  · have hp : smsnPDF ξ ω α H = 0 := funext (smsnPDF_of_nonpos hω ξ α H)
    rw [smsnMeasure_of_nonpos hω, hp, withDensity_zero]
  · rw [smsnMeasure_of_pos hω]
    have hbind : (H.restrict (Set.Ioi 0)).bind (fun u ↦ skewNormalMeasure ξ (ω / √u) α) =
        volume.withDensity (fun x ↦ ∫⁻ u in Set.Ioi 0, skewNormalPDF ξ (ω / √u) α x ∂H) := by
      simp_rw [skewNormalMeasure_eq_withDensity]
      exact Measure.bind_withDensity (H.restrict (Set.Ioi 0)) volume
        (measurable_uncurry_smsnKernel ξ ω α).aemeasurable
    rw [hbind]; refine withDensity_congr_ae ?_
    filter_upwards [ae_volume_ne ξ] with x hx
    rw [smsnPDF_of_pos hω, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_skewNormalPDFReal_of_ne hω hx α H)
      (ae_of_all _ fun u ↦ skewNormalPDFReal_nonneg _ _ _ _)]
    exact lintegral_congr fun u ↦ skewNormalPDF_eq_ofReal _ _ _ _

/-- For any finite mixing measure `H`, `smsnPDFReal ξ ω α H` is Lebesgue integrable on `ℝ`. -/
theorem integrable_smsnPDFReal (ξ ω α : ℝ) (H : Measure ℝ) [IsFiniteMeasure H] :
    Integrable (smsnPDFReal ξ ω α H) :=
  TauCeti.MeasureTheory.integrable_of_eq_withDensity (smsnMeasure_eq_withDensity ξ ω α H)
    (measurable_smsnPDFReal ξ ω α H).aemeasurable (ae_of_all _ (smsnPDFReal_nonneg ξ ω α H))

/-- Mixture integral representation of the cumulative distribution function of `smsnMeasure`. -/
theorem cdf_smsnMeasure_eq_integral {ω : ℝ} (hω : 0 < ω) (ξ α : ℝ) (H : Measure ℝ)
    [IsProbabilityMeasure H] (hH : H (Set.Iic 0) = 0) (x : ℝ) :
    cdf (smsnMeasure ξ ω α H) x =
      ∫ u in Set.Ioi 0, cdf (skewNormalMeasure ξ (ω / √u) α) x ∂H := by
  have hrest : H.restrict (Set.Ioi 0) = H := restrict_Ioi_eq_self_of_Iic_zero hH
  rw [smsnMeasure_of_pos hω, hrest]
  have hprob : ∀ᵐ u ∂H, IsProbabilityMeasure (skewNormalMeasure ξ (ω / √u) α) := by
    rw [← hrest]; filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact isProbabilityMeasure_skewNormalMeasure (div_pos hω (Real.sqrt_pos.mpr hu)) ξ α
  exact Measure.cdf_bind H (fun u ↦ skewNormalMeasure ξ (ω / √u) α)
    (measurable_smsnKernel ξ ω α).aemeasurable hprob x

/-- The CDF of `smsnMeasure ξ ω α H` is strictly increasing when `0 < ω` and `H (Iic 0) = 0`. -/
theorem strictMono_cdf_smsnMeasure {ω : ℝ} (hω : 0 < ω) (ξ α : ℝ) (H : Measure ℝ)
    [IsProbabilityMeasure H] (hH : H (Set.Iic 0) = 0) :
    StrictMono (cdf (smsnMeasure ξ ω α H)) := by
  let _ := isProbabilityMeasure_smsnMeasure hω ξ α H hH
  let g : ℝ → ℝ := fun t ↦ if t = ξ then 1 else smsnPDFReal ξ ω α H t
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_singleton ξ) measurable_const (measurable_smsnPDFReal ξ ω α H)
  have hgae : (fun t ↦ smsnPDF ξ ω α H t) =ᵐ[volume] fun t ↦ ENNReal.ofReal (g t) := by
    filter_upwards [ae_volume_ne ξ] with t ht; simp [g, ht, smsnPDF_def]
  have hμg : smsnMeasure ξ ω α H = volume.withDensity (fun t ↦ ENNReal.ofReal (g t)) :=
    (smsnMeasure_eq_withDensity ξ ω α H).trans (withDensity_congr_ae hgae)
  refine strictMono_cdf_of_eq_withDensity hμg hgm.aemeasurable fun t ↦ ?_
  by_cases ht : t = ξ
  · simp [g, ht]
  · simpa [g, ht] using smsnPDFReal_pos_of_ne hω (measure_Ioi_zero_ne_zero_of_Iic_zero hH) ht α

/-- Every SMSN measure assigns zero mass to singletons. -/
instance instNullSingletonClassSmsnMeasure (ξ ω α : ℝ) (H : Measure ℝ) :
    NullSingletonClass (smsnMeasure ξ ω α H) := by
  refine ⟨fun x ↦ ?_⟩; rcases le_or_gt ω 0 with hω | hω
  · simp [smsnMeasure_of_nonpos hω]
  · rw [smsnMeasure_of_pos hω, Measure.bind_apply (measurableSet_singleton x)
      (measurable_smsnKernel ξ ω α).aemeasurable]
    have h0 : ∀ u : ℝ, skewNormalMeasure ξ (ω / √u) α {x} = 0 := fun u ↦ by
      rw [skewNormalMeasure_eq_withDensity, withDensity_apply _ (measurableSet_singleton x),
        Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
    simp [h0]

/-- Atomlessness of `smsnMeasure ξ ω α H`. -/
theorem nullSingletonClass_smsnMeasure (ξ ω α : ℝ) (H : Measure ℝ) :
    NullSingletonClass (smsnMeasure ξ ω α H) := inferInstance

/-- Under `0 < ω` and `√u` integrability, `smsnPDFReal ξ ω α H` is continuous on `ℝ`. -/
theorem continuous_smsnPDFReal {ω : ℝ} (hω : 0 < ω) (ξ α : ℝ) {H : Measure ℝ}
    (hsqrt : IntegrableOn (fun u ↦ √u) (Set.Ioi 0) H) :
    Continuous (smsnPDFReal ξ ω α H) := by
  rw [funext (smsnPDFReal_of_pos hω ξ α H), continuous_iff_continuousAt]; intro x₀
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ (2 / ω) * √u) ?_ ?_ (hsqrt.const_mul (2 / ω)) ?_
  · exact Eventually.of_forall fun x ↦ ((measurable_uncurry_smsnKernelReal ξ ω α).comp
      (Measurable.prodMk measurable_id measurable_const)).aestronglyMeasurable
  · refine Eventually.of_forall fun x ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (skewNormalPDFReal_nonneg _ _ _ _)]
    exact skewNormalPDFReal_div_sqrt_le_mul_sqrt hω hu ξ α x
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hs : 0 < ω / √u := div_pos hω (Real.sqrt_pos.mpr hu)
    have hcont : Continuous (skewNormalPDFReal ξ (ω / √u) α) := by
      rw [funext (skewNormalPDFReal_of_pos hs ξ α)]
      have hcΦ : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun z ↦
        (hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).continuousAt
      have hcφ : Continuous (gaussianPDFReal 0 1) := by
        rw [funext gaussianPDFReal_zero_one]; fun_prop
      exact (continuous_const.mul (hcφ.comp (by fun_prop))).mul (hcΦ.comp (by fun_prop))
    exact hcont.continuousAt

/-- Under `0 < ω`, `H (Set.Iic 0) = 0`, and `√u` integrability, `cdf (smsnMeasure ξ ω α H)`
has derivative `smsnPDFReal ξ ω α H x` at every `x : ℝ`. -/
theorem hasDerivAt_cdf_smsnMeasure {ω : ℝ} (hω : 0 < ω) (ξ α : ℝ) {H : Measure ℝ}
    [IsProbabilityMeasure H] (hH : H (Set.Iic 0) = 0)
    (hsqrt : IntegrableOn (fun u ↦ √u) (Set.Ioi 0) H) (x : ℝ) :
    HasDerivAt (cdf (smsnMeasure ξ ω α H)) (smsnPDFReal ξ ω α H x) x := by
  let _ := isProbabilityMeasure_smsnMeasure hω ξ α H hH
  exact hasDerivAt_cdf_of_eq_withDensity (smsnMeasure_eq_withDensity ξ ω α H)
    (measurable_smsnPDFReal ξ ω α H).aemeasurable (ae_of_all _ (smsnPDFReal_nonneg ξ ω α H))
    (continuous_smsnPDFReal hω ξ α hsqrt).continuousAt

/-- Pushforward representation of `smsnMeasure ξ ω α H` along `(w, u) ↦ ξ + w / √u`. -/
theorem map_prod_smsnMeasure {ω : ℝ} (hω : 0 < ω) (ξ α : ℝ) (H : Measure ℝ)
    [IsProbabilityMeasure H] (hH : H (Set.Iic 0) = 0) :
    ((skewNormalMeasure 0 ω α).prod H).map (fun p : ℝ × ℝ ↦ ξ + p.1 / √p.2) =
      smsnMeasure ξ ω α H := by
  let _ := isProbabilityMeasure_skewNormalMeasure hω 0 α
  have hrest : H.restrict (Set.Ioi 0) = H := restrict_Ioi_eq_self_of_Iic_zero hH
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply (by fun_prop) hS, Measure.prod_apply_symm (hS.preimage (by fun_prop)),
    smsnMeasure_of_pos hω, Measure.bind_apply hS (measurable_smsnKernel ξ ω α).aemeasurable]
  conv_lhs => rw [← hrest]
  refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) fun u hu ↦ ?_
  have hsu : 0 < √u := Real.sqrt_pos.mpr hu
  have haff := map_affine_skewNormalMeasure 0 ω α (a := ξ) (b := (√u)⁻¹) (inv_ne_zero hsu.ne')
  rw [mul_zero, add_zero, abs_of_pos (inv_pos.mpr hsu), inv_mul_eq_div,
    sign_pos (inv_pos.mpr hsu), SignType.coe_one, one_mul] at haff
  rw [← haff, Measure.map_apply (by fun_prop) hS]; congr 1; ext w; simp [div_eq_inv_mul]

/-- Stochastic representation `ξ + W / √U ~ smsnMeasure ξ ω α H` for independent `W, U`. -/
theorem hasLaw_smsnMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W U : Ω → ℝ}
    {ω : ℝ} (hω : 0 < ω) (ξ α : ℝ) {H : Measure ℝ} [IsProbabilityMeasure H]
    (hH : H (Set.Iic 0) = 0) (hWU : IndepFun W U P)
    (hW : HasLaw W (skewNormalMeasure 0 ω α) P) (hU : HasLaw U H P) :
    HasLaw (fun ω₀ ↦ ξ + W ω₀ / √(U ω₀)) (smsnMeasure ξ ω α H) P := by
  let _ := isProbabilityMeasure_skewNormalMeasure hω 0 α
  let _ := hU.isProbabilityMeasure
  have hmap : HasLaw (fun p : ℝ × ℝ ↦ ξ + p.1 / √p.2) (smsnMeasure ξ ω α H)
      ((skewNormalMeasure 0 ω α).prod H) := ⟨by fun_prop, map_prod_smsnMeasure hω ξ α H hH⟩
  exact hmap.fun_comp (hWU.hasLaw_prod hW hU)

/-- Mixing against `Measure.dirac 1` recovers `skewNormalPDFReal`. -/
@[simp, grind =] theorem smsnPDFReal_dirac_one (ξ ω α x : ℝ) :
    smsnPDFReal ξ ω α (Measure.dirac 1) x = skewNormalPDFReal ξ ω α x := by
  rcases le_or_gt ω 0 with hω | hω
  · rw [smsnPDFReal_of_nonpos hω, skewNormalPDFReal_of_nonpos hω]
  · rw [smsnPDFReal_of_pos hω, ← integral_indicator measurableSet_Ioi, integral_dirac,
      indicator_of_mem (by norm_num : (1 : ℝ) ∈ Set.Ioi 0), Real.sqrt_one, div_one]

/-- Mixing against `Measure.dirac 1` recovers `skewNormalMeasure`. -/
@[simp, grind =] theorem smsnMeasure_dirac_one (ξ ω α : ℝ) :
    smsnMeasure ξ ω α (Measure.dirac 1) = skewNormalMeasure ξ ω α := by
  rcases le_or_gt ω 0 with hω | hω
  · rw [smsnMeasure_of_nonpos hω, skewNormalMeasure_of_nonpos hω]
  · rw [smsnMeasure_of_pos hω]; refine Measure.ext fun S hS ↦ ?_
    rw [Measure.bind_apply hS (measurable_smsnKernel ξ ω α).aemeasurable,
      ← lintegral_indicator measurableSet_Ioi, lintegral_dirac,
      indicator_of_mem (by norm_num : (1 : ℝ) ∈ Set.Ioi 0), Real.sqrt_one, div_one]

/-- At `α = 0` (`0 < ω`), `smsnPDFReal` is the symmetric scale mixture of normal densities. -/
theorem smsnPDFReal_zero_shape {ω : ℝ} (hω : 0 < ω) (ξ : ℝ) (H : Measure ℝ) (x : ℝ) :
    smsnPDFReal ξ ω 0 H x =
      ∫ u in Set.Ioi 0, gaussianPDFReal ξ ((ω / √u) ^ 2).toNNReal x ∂H := by
  rw [smsnPDFReal_of_pos hω]; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hs : 0 < ω / √u := div_pos hω (Real.sqrt_pos.mpr hu)
  rw [skewNormalPDFReal_of_pos hs, zero_mul, cdf_gaussianReal_self 0 one_ne_zero,
    gaussianPDFReal_eq_gaussianPDFReal_zero_one ξ ((ω / √u) ^ 2).toNNReal x]
  have hsqrt_sq : √(((ω / √u) ^ 2).toNNReal : ℝ) = ω / √u := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hs.le]
  rw [hsqrt_sq]; ring

/-- At `α = 0` (`0 < ω`), `smsnMeasure` is the symmetric scale mixture of normal measures. -/
theorem smsnMeasure_zero_shape {ω : ℝ} (hω : 0 < ω) (ξ : ℝ) (H : Measure ℝ) :
    smsnMeasure ξ ω 0 H =
      (H.restrict (Set.Ioi 0)).bind (fun u ↦ gaussianReal ξ ((ω / √u) ^ 2).toNNReal) := by
  rw [smsnMeasure_of_pos hω]; refine Measure.bind_congr_right ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact skewNormalMeasure_zero_shape (div_pos hω (Real.sqrt_pos.mpr hu)) ξ

end SMSN

/-! ### 2. Azzalini–Capitanio Skew-$t$ Distribution -/

section SkewT

/-- Scaled chi-squared mixing measure `(chiSquaredMeasure ν).map (· / ν)` for the skew-$t$ law. -/
def skewTMixingMeasure (ν : ℝ) : Measure ℝ :=
  if 0 < ν then (chiSquaredMeasure ν).map (fun v ↦ v / ν) else 0

/-- Real-valued density of the Azzalini–Capitanio skew-$t$ distribution. -/
def skewTPDFReal (ξ ω α ν x : ℝ) : ℝ := smsnPDFReal ξ ω α (skewTMixingMeasure ν) x

/-- `ℝ≥0∞`-valued density of the Azzalini–Capitanio skew-$t$ distribution. -/
def skewTPDF (ξ ω α ν x : ℝ) : ℝ≥0∞ := smsnPDF ξ ω α (skewTMixingMeasure ν) x

/-- The Azzalini–Capitanio skew-$t$ probability measure on `ℝ`. -/
def skewTMeasure (ξ ω α ν : ℝ) : Measure ℝ := smsnMeasure ξ ω α (skewTMixingMeasure ν)

/-- Definitional unfolding of `skewTMixingMeasure`. -/
theorem skewTMixingMeasure_def (ν : ℝ) :
    skewTMixingMeasure ν =
      if 0 < ν then (chiSquaredMeasure ν).map (fun v ↦ v / ν) else 0 := by rfl

/-- Definitional unfolding of `skewTPDFReal`. -/
theorem skewTPDFReal_def (ξ ω α ν x : ℝ) :
    skewTPDFReal ξ ω α ν x = smsnPDFReal ξ ω α (skewTMixingMeasure ν) x := by rfl

/-- Definitional unfolding of `skewTPDF`. -/
theorem skewTPDF_def (ξ ω α ν x : ℝ) :
    skewTPDF ξ ω α ν x = smsnPDF ξ ω α (skewTMixingMeasure ν) x := by rfl

/-- Definitional unfolding of `skewTMeasure`. -/
theorem skewTMeasure_def (ξ ω α ν : ℝ) :
    skewTMeasure ξ ω α ν = smsnMeasure ξ ω α (skewTMixingMeasure ν) := by rfl

@[simp, grind =] theorem skewTMixingMeasure_of_pos {ν : ℝ} (hν : 0 < ν) :
    skewTMixingMeasure ν = (chiSquaredMeasure ν).map (fun v ↦ v / ν) := by
  rw [skewTMixingMeasure_def, ite_eq_left hν]

@[simp, grind =] theorem skewTMixingMeasure_of_nonpos {ν : ℝ} (hν : ν ≤ 0) :
    skewTMixingMeasure ν = 0 := by rw [skewTMixingMeasure_def, ite_eq_right (not_lt.mpr hν)]

/-- For `ν > 0`, `skewTMixingMeasure ν` is a probability measure. -/
theorem isProbabilityMeasure_skewTMixingMeasure {ν : ℝ} (hν : 0 < ν) :
    IsProbabilityMeasure (skewTMixingMeasure ν) := by
  let _ := isProbabilityMeasure_chiSquaredMeasure hν.le
  exact ⟨by rw [skewTMixingMeasure_of_pos hν, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- `skewTMixingMeasure ν` is a finite measure for every `ν : ℝ`. -/
instance instIsFiniteMeasureSkewTMixingMeasure (ν : ℝ) :
    IsFiniteMeasure (skewTMixingMeasure ν) := by
  rcases le_or_gt ν 0 with hν | hν
  · rw [skewTMixingMeasure_of_nonpos hν]; infer_instance
  · let _ := isProbabilityMeasure_skewTMixingMeasure hν; infer_instance

/-- For `ν > 0`, `skewTMixingMeasure ν` assigns zero mass to `(-∞, 0]`. -/
theorem skewTMixingMeasure_Iic_zero {ν : ℝ} (hν : 0 < ν) :
    skewTMixingMeasure ν (Set.Iic 0) = 0 := by
  rw [skewTMixingMeasure_of_pos hν, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hsub : (fun v : ℝ ↦ v / ν) ⁻¹' Set.Iic 0 ⊆ {v : ℝ | ¬ 0 < v} :=
    fun v hv hpos ↦ not_lt_of_ge hv (div_pos hpos hν)
  exact measure_mono_null hsub (ae_iff.mp (ae_pos_chiSquaredMeasure hν))

/-- For `ν > 0`, `u ↦ √u` is integrable on `(0, ∞)` with respect to `skewTMixingMeasure ν`. -/
theorem integrableOn_sqrt_skewTMixingMeasure {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun u ↦ √u) (Set.Ioi 0) (skewTMixingMeasure ν) := by
  have hint_chi : Integrable (fun v : ℝ ↦ √(v / ν)) (chiSquaredMeasure ν) := by
    have hrpow : Integrable (fun v : ℝ ↦ (√ν)⁻¹ * v ^ (1 / 2 : ℝ)) (chiSquaredMeasure ν) :=
      ((integrable_rpow_chiSquaredMeasure_iff hν (1 / 2)).mpr (by linarith)).const_mul (√ν)⁻¹
    refine hrpow.congr ?_
    filter_upwards [ae_nonneg_chiSquaredMeasure ν] with v hv
    rw [Real.sqrt_div hv, Real.sqrt_eq_rpow v]
    ring
  have hint_all : Integrable (fun u : ℝ ↦ √u) (skewTMixingMeasure ν) := by
    rw [skewTMixingMeasure_of_pos hν, integrable_map_measure
      (by fun_prop : Continuous fun u : ℝ ↦ √u).aestronglyMeasurable (by fun_prop)]
    exact hint_chi
  exact hint_all.integrableOn

/-- When `0 < ω` and `0 < ν`, `skewTMeasure ξ ω α ν` is a probability measure. -/
theorem isProbabilityMeasure_skewTMeasure {ω ν : ℝ} (hω : 0 < ω) (hν : 0 < ν) (ξ α : ℝ) :
    IsProbabilityMeasure (skewTMeasure ξ ω α ν) := by
  let _ := isProbabilityMeasure_skewTMixingMeasure hν
  exact isProbabilityMeasure_smsnMeasure hω ξ α _ (skewTMixingMeasure_Iic_zero hν)

/-- When `0 < ω` and `0 < ν`, `skewTPDFReal ξ ω α ν x` is strictly positive for all `x : ℝ`. -/
theorem skewTPDFReal_pos {ω ν : ℝ} (hω : 0 < ω) (hν : 0 < ν) (ξ α x : ℝ) :
    0 < skewTPDFReal ξ ω α ν x := by
  let _ := isProbabilityMeasure_skewTMixingMeasure hν
  exact smsnPDFReal_pos hω (measure_Ioi_zero_ne_zero_of_Iic_zero (skewTMixingMeasure_Iic_zero hν))
    (integrableOn_sqrt_skewTMixingMeasure hν) ξ α x

/-- When `0 < ω` and `0 < ν`, `skewTPDFReal ξ ω α ν` is continuous on `ℝ`. -/
theorem continuous_skewTPDFReal {ω ν : ℝ} (hω : 0 < ω) (hν : 0 < ν) (ξ α : ℝ) :
    Continuous (skewTPDFReal ξ ω α ν) :=
  continuous_smsnPDFReal hω ξ α (integrableOn_sqrt_skewTMixingMeasure hν)

/-- When `0 < ω` and `0 < ν`, the CDF of `skewTMeasure ξ ω α ν` has derivative
`skewTPDFReal ξ ω α ν x` at every `x : ℝ`. -/
theorem hasDerivAt_cdf_skewTMeasure {ω ν : ℝ} (hω : 0 < ω) (hν : 0 < ν) (ξ α x : ℝ) :
    HasDerivAt (cdf (skewTMeasure ξ ω α ν)) (skewTPDFReal ξ ω α ν x) x := by
  let _ := isProbabilityMeasure_skewTMixingMeasure hν
  exact hasDerivAt_cdf_smsnMeasure hω ξ α (skewTMixingMeasure_Iic_zero hν)
    (integrableOn_sqrt_skewTMixingMeasure hν) x

/-- When `0 < ω` and `0 < ν`, the CDF of `skewTMeasure ξ ω α ν` is strictly increasing. -/
theorem strictMono_cdf_skewTMeasure {ω ν : ℝ} (hω : 0 < ω) (hν : 0 < ν) (ξ α : ℝ) :
    StrictMono (cdf (skewTMeasure ξ ω α ν)) := by
  let _ := isProbabilityMeasure_skewTMixingMeasure hν
  exact strictMono_cdf_smsnMeasure hω ξ α _ (skewTMixingMeasure_Iic_zero hν)

/-- Every skew-$t$ measure assigns zero mass to singletons. -/
instance instNullSingletonClassSkewTMeasure (ξ ω α ν : ℝ) :
    NullSingletonClass (skewTMeasure ξ ω α ν) := by rw [skewTMeasure_def]; infer_instance

/-- Atomlessness of `skewTMeasure ξ ω α ν`. -/
theorem nullSingletonClass_skewTMeasure (ξ ω α ν : ℝ) :
    NullSingletonClass (skewTMeasure ξ ω α ν) := inferInstance

/-- Stochastic representation of `skewTMeasure`: if `W ~ skewNormalMeasure 0 ω α` and
`V ~ chiSquaredMeasure ν` are independent with `0 < ω` and `0 < ν`, then `ξ + W / √(V / ν)`
has law `skewTMeasure ξ ω α ν`. -/
theorem hasLaw_skewTMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W V : Ω → ℝ}
    {ω ν : ℝ} (hω : 0 < ω) (hν : 0 < ν) (ξ α : ℝ) (hWV : IndepFun W V P)
    (hW : HasLaw W (skewNormalMeasure 0 ω α) P) (hV : HasLaw V (chiSquaredMeasure ν) P) :
    HasLaw (fun ω₀ ↦ ξ + W ω₀ / √(V ω₀ / ν)) (skewTMeasure ξ ω α ν) P := by
  let _ := isProbabilityMeasure_skewTMixingMeasure hν
  have hU : HasLaw (fun ω₀ ↦ V ω₀ / ν) (skewTMixingMeasure ν) P := by
    rw [skewTMixingMeasure_of_pos hν]
    exact (hasLaw_map (by fun_prop : Measurable fun v : ℝ ↦ v / ν).aemeasurable).comp hV
  have hWU : IndepFun W (fun ω₀ ↦ V ω₀ / ν) P :=
    hWV.comp measurable_id (by fun_prop : Measurable fun v : ℝ ↦ v / ν)
  exact hasLaw_smsnMeasure hω ξ α (skewTMixingMeasure_Iic_zero hν) hWU hW hU

/-- At `(ξ, ω, α) = (0, 1, 0)` and `ν > 0`, `skewTMeasure 0 1 0 ν` coincides with the standard
Student-$t$ distribution `studentTMeasure ν`. -/
theorem skewTMeasure_zero_one_zero {ν : ℝ} (hν : 0 < ν) :
    skewTMeasure 0 1 0 ν = studentTMeasure ν := by
  let _ := isProbabilityMeasure_skewTMixingMeasure hν
  let _ := isProbabilityMeasure_chiSquaredMeasure hν.le
  rw [skewTMeasure_def, ← map_prod_smsnMeasure zero_lt_one 0 0 (skewTMixingMeasure ν)
    (skewTMixingMeasure_Iic_zero hν), skewNormalMeasure_zero_shape zero_lt_one 0,
    skewTMixingMeasure_of_pos hν, show ((1 : ℝ) ^ 2).toNNReal = 1 by norm_num]
  have hprod : (gaussianReal 0 1).prod ((chiSquaredMeasure ν).map (fun v ↦ v / ν)) =
      ((gaussianReal 0 1).prod (chiSquaredMeasure ν)).map (fun z : ℝ × ℝ ↦ (z.1, z.2 / ν)) := by
    have hm := Measure.map_prod_map (gaussianReal 0 1) (chiSquaredMeasure ν)
      measurable_id (by fun_prop : Measurable fun v : ℝ ↦ v / ν)
    rwa [Measure.map_id] at hm
  rw [hprod, Measure.map_map (by fun_prop) (by fun_prop), ← map_div_sqrt_chiSquaredMeasure hν]
  refine congrArg (Measure.map · _) ?_
  ext z; simp

end SkewT

/-! ### 3. Gaussian Inverse Mills' Ratio & Skew-Normal Location-Shift MLR -/

section SkewNormalMLR

/-- For every `t : ℝ`, `0 < t * Φ(t) + φ(t)`, where `Φ = cdf (gaussianReal 0 1)` and
`φ = gaussianPDFReal 0 1`. -/
theorem pos_mul_cdf_gaussianReal_add_pdf (t : ℝ) :
    0 < t * cdf (gaussianReal 0 1) t + gaussianPDFReal 0 1 t := by
  have h := mul_gaussianQ_lt_gaussianPDFReal (-t)
  rw [gaussianQ_eq_cdf_neg, neg_neg, gaussianPDFReal_zero_neg] at h
  linarith

/-- Derivative of the Gaussian inverse Mills' ratio `t ↦ φ(t) / Φ(t)` at any `t : ℝ`. -/
theorem hasDerivAt_gaussianPDFReal_div_cdf (t : ℝ) :
    HasDerivAt (fun s ↦ gaussianPDFReal 0 1 s / cdf (gaussianReal 0 1) s)
      (-(gaussianPDFReal 0 1 t *
        (t * cdf (gaussianReal 0 1) t + gaussianPDFReal 0 1 t)) /
        cdf (gaussianReal 0 1) t ^ 2) t := by
  have hφ : HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t := by
    simpa using hasDerivAt_gaussianPDFReal 0 1 t
  have hΦ := hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
  exact (hφ.div hΦ (cdf_gaussianReal_pos 0 one_ne_zero t).ne').congr_deriv (by ring)

/-- The Gaussian inverse Mills' ratio `t ↦ φ(t) / Φ(t)` is strictly decreasing on `ℝ`. -/
theorem strictAnti_gaussianPDFReal_div_cdf :
    StrictAnti (fun t : ℝ ↦ gaussianPDFReal 0 1 t / cdf (gaussianReal 0 1) t) := by
  have hmono : StrictMono (fun t : ℝ ↦ -(gaussianPDFReal 0 1 t / cdf (gaussianReal 0 1) t)) := by
    refine strictMono_of_hasDerivAt_pos (fun t ↦ (hasDerivAt_gaussianPDFReal_div_cdf t).neg) ?_
    intro t; rw [neg_div, neg_neg]
    have hφ := gaussianPDFReal_pos 0 1 t one_ne_zero
    have hΦ := cdf_gaussianReal_pos 0 one_ne_zero t
    have hsum := pos_mul_cdf_gaussianReal_add_pdf t
    positivity
  exact fun _ _ hab ↦ neg_lt_neg_iff.mp (hmono hab)

private lemma hasDerivAt_log_cdf_affine (ω ξ α x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.log (cdf (gaussianReal 0 1) (α * ((y - ξ) / ω))))
      ((α / ω) * (gaussianPDFReal 0 1 (α * ((x - ξ) / ω)) /
        cdf (gaussianReal 0 1) (α * ((x - ξ) / ω)))) x := by
  set z := α * ((x - ξ) / ω)
  have hlin : HasDerivAt (fun y : ℝ ↦ α * ((y - ξ) / ω)) (α / ω) x :=
    (((hasDerivAt_id x).sub_const ξ).div_const ω).const_mul α |>.congr_deriv (by ring)
  have hcomp : HasDerivAt (fun y : ℝ ↦ cdf (gaussianReal 0 1) (α * ((y - ξ) / ω)))
      (gaussianPDFReal 0 1 z * (α / ω)) x :=
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).comp x hlin
  exact (hcomp.log (cdf_gaussianReal_pos 0 one_ne_zero z).ne').congr_deriv (by ring)

private lemma log_skewNormalPDFReal {ω : ℝ} (hω : 0 < ω) (ξ α y : ℝ) :
    Real.log (skewNormalPDFReal ξ ω α y) =
      Real.log (2 / ω * (√(2 * π))⁻¹) - ((y - ξ) / ω) ^ 2 / 2 +
        Real.log (cdf (gaussianReal 0 1) (α * ((y - ξ) / ω))) := by
  have hc : 0 < 2 / ω * (√(2 * π))⁻¹ := by positivity
  have hΦ := cdf_gaussianReal_pos 0 one_ne_zero (α * ((y - ξ) / ω))
  rw [skewNormalPDFReal_of_pos hω, gaussianPDFReal_zero_one, ← mul_assoc,
    Real.log_mul (mul_pos hc (Real.exp_pos _)).ne' hΦ.ne',
    Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Exact derivative of the log-likelihood ratio of `skewNormalPDFReal` for `0 < ω`. -/
theorem hasDerivAt_log_skewNormalPDFReal_div {ω : ℝ} (hω : 0 < ω) (ξ₀ ξ₁ α x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.log (skewNormalPDFReal ξ₁ ω α y / skewNormalPDFReal ξ₀ ω α y))
      ((ξ₁ - ξ₀) / ω ^ 2 + (α / ω) *
        (gaussianPDFReal 0 1 (α * ((x - ξ₁) / ω)) / cdf (gaussianReal 0 1) (α * ((x - ξ₁) / ω)) -
        gaussianPDFReal 0 1 (α * ((x - ξ₀) / ω)) / cdf (gaussianReal 0 1) (α * ((x - ξ₀) / ω))))
      x := by
  have heq : (fun y : ℝ ↦ Real.log (skewNormalPDFReal ξ₁ ω α y / skewNormalPDFReal ξ₀ ω α y)) =
      fun y : ℝ ↦ (((ξ₁ - ξ₀) / ω ^ 2) * y + (ξ₀ ^ 2 - ξ₁ ^ 2) / (2 * ω ^ 2)) +
        (Real.log (cdf (gaussianReal 0 1) (α * ((y - ξ₁) / ω))) -
          Real.log (cdf (gaussianReal 0 1) (α * ((y - ξ₀) / ω)))) := by
    ext y; rw [Real.log_div (skewNormalPDFReal_pos hω ξ₁ α y).ne'
      (skewNormalPDFReal_pos hω ξ₀ α y).ne', log_skewNormalPDFReal hω, log_skewNormalPDFReal hω]
    field_simp [hω.ne']; ring
  rw [heq]
  have hquad := ((hasDerivAt_id x).const_mul ((ξ₁ - ξ₀) / ω ^ 2)).add_const
    ((ξ₀ ^ 2 - ξ₁ ^ 2) / (2 * ω ^ 2))
  have hlog := (hasDerivAt_log_cdf_affine ω ξ₁ α x).sub (hasDerivAt_log_cdf_affine ω ξ₀ α x)
  exact (hquad.add hlog).congr_deriv (by ring)

/-- Positive lower bound `(ξ₁ - ξ₀) / ω ^ 2` on the log-likelihood-ratio derivative (`ξ₀ < ξ₁`). -/
theorem le_deriv_log_skewNormalPDFReal_div {ξ₀ ξ₁ ω : ℝ} (hξ : ξ₀ < ξ₁) (hω : 0 < ω) (α x : ℝ) :
    (ξ₁ - ξ₀) / ω ^ 2 ≤
      deriv (fun y ↦ Real.log (skewNormalPDFReal ξ₁ ω α y / skewNormalPDFReal ξ₀ ω α y)) x := by
  rw [(hasDerivAt_log_skewNormalPDFReal_div hω ξ₀ ξ₁ α x).deriv]
  suffices hnn : 0 ≤ (α / ω) *
      (gaussianPDFReal 0 1 (α * ((x - ξ₁) / ω)) / cdf (gaussianReal 0 1) (α * ((x - ξ₁) / ω)) -
      gaussianPDFReal 0 1 (α * ((x - ξ₀) / ω)) / cdf (gaussianReal 0 1) (α * ((x - ξ₀) / ω))) by
    linarith
  have hz : (x - ξ₁) / ω < (x - ξ₀) / ω := div_lt_div_of_pos_right (by linarith) hω
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hα.le hω.le)
      (sub_nonpos.mpr (strictAnti_gaussianPDFReal_div_cdf (mul_lt_mul_of_neg_left hz hα)).le)
  · simp
  · exact mul_nonneg (div_nonneg hα.le hω.le)
      (sub_nonneg.mpr (strictAnti_gaussianPDFReal_div_cdf (mul_lt_mul_of_pos_left hz hα)).le)

/-- Strict monotone likelihood ratio of the skew-normal location family for `ξ₀ < ξ₁`, `0 < ω`. -/
theorem strictMono_skewNormalPDFReal_div_of_lt {ξ₀ ξ₁ ω : ℝ} (hξ : ξ₀ < ξ₁) (hω : 0 < ω) (α : ℝ) :
    StrictMono (fun x : ℝ ↦ skewNormalPDFReal ξ₁ ω α x / skewNormalPDFReal ξ₀ ω α x) := by
  have hlog_mono : StrictMono
      (fun x : ℝ ↦ Real.log (skewNormalPDFReal ξ₁ ω α x / skewNormalPDFReal ξ₀ ω α x)) := by
    refine strictMono_of_hasDerivAt_pos
      (fun x ↦ hasDerivAt_log_skewNormalPDFReal_div hω ξ₀ ξ₁ α x) fun x ↦ ?_
    have hle := le_deriv_log_skewNormalPDFReal_div hξ hω α x
    rw [(hasDerivAt_log_skewNormalPDFReal_div hω ξ₀ ξ₁ α x).deriv] at hle
    linarith [div_pos (sub_pos.mpr hξ) (sq_pos_of_pos hω)]
  intro a b hab
  exact (Real.log_lt_log_iff
    (div_pos (skewNormalPDFReal_pos hω ξ₁ α a) (skewNormalPDFReal_pos hω ξ₀ α a))
    (div_pos (skewNormalPDFReal_pos hω ξ₁ α b) (skewNormalPDFReal_pos hω ξ₀ α b))).mp
    (hlog_mono hab)

end SkewNormalMLR

end ProbabilityTheory
