/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Convex.Continuous
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Preservation of Strong Log-Concavity under Isotropic Gaussian Convolution

This module proves that convolving a `κ`-strongly log-concave probability measure
`logConcaveMeasure V` (`0 < κ`, `StrongConvexOn Set.univ κ V`) on a finite-dimensional real inner
product space `E` with a centered isotropic Gaussian of variance `a > 0` produces a strongly
log-concave probability measure with sharp strong-convexity parameter `(κ⁻¹ + a)⁻¹`.

## Main declarations

* `MeasureTheory.gaussianConvDensity`, `MeasureTheory.gaussianConvPotential`: the convolved
  probability density `(2 * π * a)^(-d / 2) * ∫ x, logConcaveDensity V x * exp (-‖y - x‖² / (2a))`
  and its log-potential `-log (gaussianConvDensity V a y)`, with `_def` and `@[simp]` API lemmas.
* `MeasureTheory.StrongConvexOn.integrable_logConcaveDensity_mul_gaussianKernel`,
  `MeasureTheory.StrongConvexOn.gaussianConvDensity_pos`,
  `MeasureTheory.StrongConvexOn.continuous_gaussianConvDensity`,
  `MeasureTheory.StrongConvexOn.integrable_gaussianConvDensity`,
  `MeasureTheory.StrongConvexOn.integral_gaussianConvDensity`,
  `MeasureTheory.StrongConvexOn.logConcavePartition_gaussianConvPotential`,
  `MeasureTheory.StrongConvexOn.logConcaveDensity_gaussianConvPotential`,
  `MeasureTheory.StrongConvexOn.logConcaveMeasure_gaussianConvPotential`: integrability, strict
  positivity, continuity, normalization, and partition/density/measure identities for the
  convolved potential.
* `MeasureTheory.StrongConvexOn.gaussianConvPotential`: preservation of strong convexity with
  parameter `(κ⁻¹ + a)⁻¹`, proved via Prékopa--Leindler marginalization
  (`TauCeti.LogConcave.lintegral_prod_right` and `TauCeti.hasPrekopaLeindler_volume`) after
  exact square completion on `E × E`.
* `MeasureTheory.StrongConvexOn.logConcaveMeasure_conv_stdGaussian`,
  `MeasureTheory.StrongConvexOn.logConcaveMeasure_conv_multivariateGaussian`: identification of
  `logConcaveMeasure (gaussianConvPotential V a)` with the additive convolution
  `Measure.conv (logConcaveMeasure V) ((stdGaussian E).map (fun z ↦ √a • z))` on `E` and with
  `Measure.conv (logConcaveMeasure V) (multivariateGaussian 0 (a • 1))` on `EuclideanSpace ℝ ι`.
* `MeasureTheory.logConcaveMeasure_quadratic_eq`,
  `MeasureTheory.logConcaveMeasure_quadratic_eq_multivariateGaussian`,
  `MeasureTheory.gaussianConvPotential_quadratic_eq`,
  `MeasureTheory.not_strongConvexOn_gaussianConvPotential_quadratic`: exact isotropic Gaussian
  witness `V x = (κ / 2) * ‖x‖²` and sharpness of `(κ⁻¹ + a)⁻¹` on any nontrivial space.

## References

* Zhuoer Shen, *A statistical theory for blind denoising: minimax estimation of the noise level
  from a single sample*, arXiv:2609.33008 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The density obtained by convolving `logConcaveDensity V` with the centered isotropic Gaussian
kernel of variance `a` on a finite-dimensional real inner product space `E`. -/
def gaussianConvDensity (V : E → ℝ) (a : ℝ) (y : E) : ℝ :=
  (2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    ∫ x : E, logConcaveDensity V x * Real.exp (-‖y - x‖ ^ 2 / (2 * a)) ∂volume

/-- The defining formula of `MeasureTheory.gaussianConvDensity`. -/
theorem gaussianConvDensity_def (V : E → ℝ) (a : ℝ) :
    gaussianConvDensity V a = fun y ↦
      (2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ x : E, logConcaveDensity V x * Real.exp (-‖y - x‖ ^ 2 / (2 * a)) ∂volume :=
  (rfl)

/-- Pointwise evaluation of `MeasureTheory.gaussianConvDensity`. -/
@[simp, grind =]
theorem gaussianConvDensity_apply (V : E → ℝ) (a : ℝ) (y : E) :
    gaussianConvDensity V a y =
      (2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ x : E, logConcaveDensity V x * Real.exp (-‖y - x‖ ^ 2 / (2 * a)) ∂volume :=
  (rfl)

/-- The potential `-log (gaussianConvDensity V a y)` of the Gaussian-convolved density. -/
def gaussianConvPotential (V : E → ℝ) (a : ℝ) (y : E) : ℝ :=
  -Real.log (gaussianConvDensity V a y)

/-- The defining formula of `MeasureTheory.gaussianConvPotential`. -/
theorem gaussianConvPotential_def (V : E → ℝ) (a : ℝ) :
    gaussianConvPotential V a = fun y ↦ -Real.log (gaussianConvDensity V a y) :=
  (rfl)

/-- Pointwise evaluation of `MeasureTheory.gaussianConvPotential`. -/
@[simp, grind =]
theorem gaussianConvPotential_apply (V : E → ℝ) (a : ℝ) (y : E) :
    gaussianConvPotential V a y = -Real.log (gaussianConvDensity V a y) :=
  (rfl)

/-- The Gaussian-convolved density is everywhere nonnegative whenever `0 ≤ a` and
`0 ≤ logConcavePartition V`. -/
theorem gaussianConvDensity_nonneg_of_partition_nonneg {V : E → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hZ : 0 ≤ logConcavePartition V) (y : E) :
    0 ≤ gaussianConvDensity V a y := by
  rw [gaussianConvDensity_apply]
  refine mul_nonneg (Real.rpow_nonneg (by positivity) _) (integral_nonneg fun x ↦ ?_)
  exact mul_nonneg (logConcaveDensity_nonneg_of_partition_nonneg hZ x) (Real.exp_pos _).le

/-- Whenever `0 < gaussianConvDensity V a y`, `exp (-gaussianConvPotential V a y)` recovers
`gaussianConvDensity V a y`. -/
theorem exp_neg_gaussianConvPotential_of_pos {V : E → ℝ} {a : ℝ} {y : E}
    (hpos : 0 < gaussianConvDensity V a y) :
    Real.exp (-gaussianConvPotential V a y) = gaussianConvDensity V a y := by
  rw [gaussianConvPotential_apply, neg_neg, Real.exp_log hpos]

end Definitions

section PropertiesAndStrongConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The product of `logConcaveDensity V` with the isotropic Gaussian kernel at variance `a > 0`
is Lebesgue integrable for every `κ`-strongly convex potential `V` (`0 < κ`). -/
theorem StrongConvexOn.integrable_logConcaveDensity_mul_gaussianKernel {κ a : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ha : 0 < a) (y : E) :
    Integrable (fun x : E ↦ logConcaveDensity V x * Real.exp (-‖y - x‖ ^ 2 / (2 * a))) volume := by
  have hcont : Continuous
      (fun x : E ↦ logConcaveDensity V x * Real.exp (-‖y - x‖ ^ 2 / (2 * a))) :=
    hV.continuous_logConcaveDensity.mul
      (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const (2 * a)))
  refine (hV.integrable_logConcaveDensity hκ).mono' hcont.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have hf_nn : 0 ≤ logConcaveDensity V x := (hV.logConcaveDensity_pos hκ x).le
  have hexp_le : Real.exp (-‖y - x‖ ^ 2 / (2 * a)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  rw [Real.norm_of_nonneg (mul_nonneg hf_nn (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right hf_nn hexp_le

/-- For `0 < κ`, `StrongConvexOn Set.univ κ V`, and `0 < a`, the convolved density
`gaussianConvDensity V a` is strictly positive everywhere. -/
theorem StrongConvexOn.gaussianConvDensity_pos {κ a : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ha : 0 < a) (y : E) :
    0 < gaussianConvDensity V a y := by
  rw [gaussianConvDensity_apply]
  have hcont : Continuous
      (fun x : E ↦ logConcaveDensity V x * Real.exp (-‖y - x‖ ^ 2 / (2 * a))) :=
    hV.continuous_logConcaveDensity.mul
      (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const (2 * a)))
  have hint_pos :
      0 < ∫ x : E, logConcaveDensity V x * Real.exp (-‖y - x‖ ^ 2 / (2 * a)) ∂volume :=
    integral_pos_of_integrable_nonneg_ne_zero hcont
      (hV.integrable_logConcaveDensity_mul_gaussianKernel hκ ha y)
      (fun x ↦ mul_nonneg (hV.logConcaveDensity_pos hκ x).le (Real.exp_pos _).le)
      (x := 0)
      (mul_pos (hV.logConcaveDensity_pos hκ 0) (Real.exp_pos _)).ne'
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) hint_pos

/-- For `0 < κ`, `StrongConvexOn Set.univ κ V`, and `0 < a`, `exp (-gaussianConvPotential V a y)`
equals `gaussianConvDensity V a y` for every `y : E`. -/
theorem StrongConvexOn.exp_neg_gaussianConvPotential {κ a : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ha : 0 < a) (y : E) :
    Real.exp (-gaussianConvPotential V a y) = gaussianConvDensity V a y :=
  exp_neg_gaussianConvPotential_of_pos (hV.gaussianConvDensity_pos hκ ha y)

/-- The convolved density `gaussianConvDensity V a` is continuous on `E`. -/
theorem StrongConvexOn.continuous_gaussianConvDensity {κ a : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ha : 0 < a) :
    Continuous (gaussianConvDensity V a) := by
  rw [gaussianConvDensity_def]
  refine continuous_const.mul (continuous_of_dominated
    (F := fun y x ↦ logConcaveDensity V x * Real.exp (-‖y - x‖ ^ 2 / (2 * a)))
    (bound := logConcaveDensity V)
    (fun y ↦ (hV.integrable_logConcaveDensity_mul_gaussianKernel hκ ha y).aestronglyMeasurable)
    (fun y ↦ .of_forall fun x ↦ ?_)
    (hV.integrable_logConcaveDensity hκ)
    (.of_forall fun x ↦ ?_))
  · have hf_nn : 0 ≤ logConcaveDensity V x := (hV.logConcaveDensity_pos hκ x).le
    have hexp_le : Real.exp (-‖y - x‖ ^ 2 / (2 * a)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    rw [Real.norm_of_nonneg (mul_nonneg hf_nn (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hf_nn hexp_le
  · exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).norm.pow 2).neg.div_const (2 * a)))

private lemma lintegral_ofReal_gaussianKernel_eq_one {a : ℝ} (ha : 0 < a) (x : E) :
    ∫⁻ y : E, ENNReal.ofReal ((2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖y - x‖ ^ 2 / (2 * a))) ∂volume = 1 := by
  have hint_gauss : Integrable (fun y : E ↦
      Real.exp (-((2 * a)⁻¹ * ‖y‖ ^ 2))) volume := by
    have hb : 0 < (2 * a)⁻¹ := by positivity
    have hc : Integrable
        (fun y : E ↦ Complex.exp (-((2 * a)⁻¹ : ℂ) * ‖y‖ ^ 2 + 0 * (⟪(0 : E), y⟫ : ℂ)))
        volume :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := ((2 * a)⁻¹ : ℂ))
        (by simpa using hb) 0 0
    refine hc.norm.congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [zero_mul, add_zero, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, ← Complex.ofReal_pow]
  have hint_sub : Integrable (fun y : E ↦
      (2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖y - x‖ ^ 2 / (2 * a))) volume := by
    have h1 := (hint_gauss.comp_sub_right x).const_mul
      ((2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2))
    refine h1.congr (.of_forall fun y ↦ ?_)
    dsimp only
    congr 2
    simp only [div_eq_mul_inv]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (.of_forall fun _ ↦ by positivity)]
  have hint_eq : ∫ y : E, (2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖y - x‖ ^ 2 / (2 * a)) ∂volume = 1 := by
    rw [integral_const_mul]
    have hshift : ∫ y : E, Real.exp (-‖y - x‖ ^ 2 / (2 * a)) ∂volume =
        ∫ y : E, Real.exp (-((2 * a)⁻¹) * ‖y‖ ^ 2) ∂volume := by
      rw [← integral_sub_right_eq_self (fun y : E ↦ Real.exp (-((2 * a)⁻¹) * ‖y‖ ^ 2)) x]
      congr 1; ext y; congr 1; ring
    rw [hshift, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : 0 < (2 * a)⁻¹)]
    have hdiv : Real.pi / (2 * a)⁻¹ = 2 * Real.pi * a := by
      rw [div_inv_eq_mul]; ring
    rw [hdiv, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi * a),
      neg_div, neg_add_cancel, Real.rpow_zero]
  rw [hint_eq, ENNReal.ofReal_one]

private lemma lintegral_ofReal_gaussianConvDensity_eq_one {κ a : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ha : 0 < a) :
    ∫⁻ y : E, ENNReal.ofReal (gaussianConvDensity V a y) ∂volume = 1 := by
  have hpt : ∀ y : E, ENNReal.ofReal (gaussianConvDensity V a y) =
      ∫⁻ x : E, ENNReal.ofReal (logConcaveDensity V x) *
        ENNReal.ofReal ((2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖y - x‖ ^ 2 / (2 * a))) ∂volume := by
    intro y
    rw [gaussianConvDensity_apply, ← integral_const_mul]
    have hint_mul := (hV.integrable_logConcaveDensity_mul_gaussianKernel hκ ha y).const_mul
      ((2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2))
    rw [ofReal_integral_eq_lintegral_ofReal hint_mul
      (.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (mul_nonneg (hV.logConcaveDensity_pos hκ x).le (Real.exp_pos _).le))]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (hV.logConcaveDensity_pos hκ x).le]
    congr 1; ring
  simp_rw [hpt]
  have hmeas : Measurable (fun p : E × E ↦ ENNReal.ofReal (logConcaveDensity V p.2) *
      ENNReal.ofReal ((2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * a)))) := by
    have h1 : Continuous (fun p : E × E ↦ logConcaveDensity V p.2) :=
      hV.continuous_logConcaveDensity.comp continuous_snd
    have h2 : Continuous (fun p : E × E ↦
        (2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * a))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const (2 * a)))
    exact (h1.measurable.ennreal_ofReal).mul (h2.measurable.ennreal_ofReal)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hx_eq : ∀ x : E,
      (∫⁻ y : E, ENNReal.ofReal (logConcaveDensity V x) *
        ENNReal.ofReal ((2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖y - x‖ ^ 2 / (2 * a))) ∂volume) =
      ENNReal.ofReal (logConcaveDensity V x) := fun x ↦ by
    rw [lintegral_const_mul _ (by fun_prop), lintegral_ofReal_gaussianKernel_eq_one ha x,
      mul_one]
  simp_rw [hx_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal (hV.integrable_logConcaveDensity hκ)
    (.of_forall fun x ↦ (hV.logConcaveDensity_pos hκ x).le),
    hV.integral_logConcaveDensity hκ, ENNReal.ofReal_one]

/-- The convolved density `gaussianConvDensity V a` is Lebesgue integrable on `E`. -/
theorem StrongConvexOn.integrable_gaussianConvDensity {κ a : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ha : 0 < a) :
    Integrable (gaussianConvDensity V a) volume := by
  refine ⟨(hV.continuous_gaussianConvDensity hκ ha).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun y : E ↦ ‖gaussianConvDensity V a y‖ₑ) =
      fun y ↦ ENNReal.ofReal (gaussianConvDensity V a y) := by
    ext y; exact Real.eNorm_eq_ofReal (hV.gaussianConvDensity_pos hκ ha y).le
  rw [heq, lintegral_ofReal_gaussianConvDensity_eq_one hκ hV ha]
  exact ENNReal.one_lt_top

/-- The convolved density `gaussianConvDensity V a` integrates to `1` over `E`. -/
theorem StrongConvexOn.integral_gaussianConvDensity {κ a : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ha : 0 < a) :
    ∫ y : E, gaussianConvDensity V a y ∂volume = 1 := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (hV.integrable_gaussianConvDensity hκ ha)
    (.of_forall fun y ↦ (hV.gaussianConvDensity_pos hκ ha y).le)
  rw [lintegral_ofReal_gaussianConvDensity_eq_one hκ hV ha] at h1
  exact ENNReal.ofReal_eq_one.mp h1

/-- The partition function of `gaussianConvPotential V a` is `1`. -/
theorem StrongConvexOn.logConcavePartition_gaussianConvPotential {κ a : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ha : 0 < a) :
    logConcavePartition (gaussianConvPotential V a) = 1 := by
  rw [logConcavePartition_def]
  simp_rw [hV.exp_neg_gaussianConvPotential hκ ha]
  exact hV.integral_gaussianConvDensity hκ ha

/-- The normalized log-concave density of `gaussianConvPotential V a` is `gaussianConvDensity V a`.
-/
theorem StrongConvexOn.logConcaveDensity_gaussianConvPotential {κ a : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ha : 0 < a) :
    logConcaveDensity (gaussianConvPotential V a) = gaussianConvDensity V a := by
  ext y
  rw [logConcaveDensity_apply, hV.logConcavePartition_gaussianConvPotential hκ ha,
    inv_one, one_mul, hV.exp_neg_gaussianConvPotential hκ ha]

/-- The log-concave measure of `gaussianConvPotential V a` is `volume` weighted by
`gaussianConvDensity V a`. -/
theorem StrongConvexOn.logConcaveMeasure_gaussianConvPotential {κ a : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ha : 0 < a) :
    logConcaveMeasure (gaussianConvPotential V a) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianConvDensity V a y)) := by
  rw [logConcaveMeasure_def, hV.logConcaveDensity_gaussianConvPotential hκ ha]

/-- **Preservation of strong log-concavity under isotropic Gaussian convolution**: if
`V : E → ℝ` is `κ`-strongly convex (`0 < κ`) on a finite-dimensional real inner product space `E`,
then for every `a > 0`, the Gaussian-convolved potential `gaussianConvPotential V a` is
`(κ⁻¹ + a)⁻¹`-strongly convex on `Set.univ`. -/
theorem StrongConvexOn.gaussianConvPotential {κ a : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ha : 0 < a) :
    StrongConvexOn Set.univ (κ⁻¹ + a)⁻¹ (gaussianConvPotential V a) := by
  set γ : ℝ := (κ⁻¹ + a)⁻¹
  have h1ka : 0 < 1 + κ * a := by positivity
  have hγ_eq : γ = κ / (1 + κ * a) := by
    simp only [γ]; field_simp [hκ.ne', h1ka.ne']
  have hsq_id : ∀ x y : E,
      (κ / 2) * ‖x‖ ^ 2 + ‖y - x‖ ^ 2 / (2 * a) - (γ / 2) * ‖y‖ ^ 2 =
        ((κ + a⁻¹) / 2) * ‖x - (1 + κ * a)⁻¹ • y‖ ^ 2 := by
    intro x y
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right,
      norm_smul, Real.norm_of_nonneg (inv_pos.mpr h1ka).le, real_inner_comm (x := y) (y := x),
      hγ_eq]
    field_simp [hκ.ne', ha.ne', h1ka.ne']
    ring
  set φ : E → ℝ := fun x ↦ V x - (κ / 2) * ‖x‖ ^ 2
  have hφ : ConvexOn ℝ Set.univ φ := strongConvexOn_univ_iff_convexOn_sub_norm_sq.mp hV
  set U : E × E → ℝ := fun p ↦ φ p.2 + ((κ + a⁻¹) / 2) * ‖p.2 - (1 + κ * a)⁻¹ • p.1‖ ^ 2
  have hU_conv : ConvexOn ℝ Set.univ U := by
    have h1 : ConvexOn ℝ Set.univ (fun p : E × E ↦ φ p.2) :=
      hφ.comp_linearMap (LinearMap.snd ℝ E E)
    have h2 : ConvexOn ℝ Set.univ
        (fun p : E × E ↦ ((κ + a⁻¹) / 2) * ‖p.2 - (1 + κ * a)⁻¹ • p.1‖ ^ 2) := by
      have hsq : ConvexOn ℝ Set.univ (fun z : E ↦ ‖z‖ ^ 2) :=
        (convexOn_univ_norm (E := E)).pow (fun _ _ ↦ norm_nonneg _) 2
      let L : E × E →ₗ[ℝ] E :=
        LinearMap.snd ℝ E E - (1 + κ * a)⁻¹ • LinearMap.fst ℝ E E
      have hcomp : ConvexOn ℝ Set.univ (fun p : E × E ↦ ‖L p‖ ^ 2) :=
        hsq.comp_linearMap L
      simpa only [L, LinearMap.sub_apply, LinearMap.snd_apply, LinearMap.smul_apply,
        LinearMap.fst_apply, smul_eq_mul] using hcomp.smul (by positivity : 0 ≤ (κ + a⁻¹) / 2)
    exact h1.add h2
  have hU_eq : ∀ y x : E, U (y, x) = V x + ‖y - x‖ ^ 2 / (2 * a) - (γ / 2) * ‖y‖ ^ 2 := by
    intro y x
    simp only [U, φ]
    linarith [hsq_id x y]
  set c : ℝ := (2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (logConcavePartition V)⁻¹
  have hc_pos : 0 < c :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (inv_pos.mpr (hV.logConcavePartition_pos hκ))
  set F : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (c * Real.exp (-U p))
  have hF_meas : Measurable F := by
    have hcont_U : Continuous U := by
      have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
      refine (hφ_cont.comp continuous_snd).add (continuous_const.mul ?_)
      exact ((continuous_snd.sub (continuous_const.smul continuous_fst)).norm.pow 2)
    exact (continuous_const.mul (Real.continuous_exp.comp hcont_U.neg)).measurable.ennreal_ofReal
  have hF_lc : TauCeti.LogConcave F := by
    have hsplit : F = (fun _ ↦ ENNReal.ofReal c) *
        fun p : E × E ↦ ENNReal.ofReal (Real.exp (-U p)) := by
      ext p; simp only [F, Pi.mul_apply, ENNReal.ofReal_mul hc_pos.le]
    rw [hsplit]
    exact (TauCeti.logConcave_const _).mul (TauCeti.logConcave_ofReal_exp_iff.mpr hU_conv.neg)
  set G : E → ℝ≥0∞ := fun y ↦ ∫⁻ x : E, F (y, x) ∂volume
  have hG_lc : TauCeti.LogConcave G :=
    hF_lc.lintegral_prod_right
      (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume E h0 h1) hF_meas
  have hG_eq : G = fun y : E ↦
      ENNReal.ofReal
        (Real.exp (-(MeasureTheory.gaussianConvPotential V a y - (γ / 2) * ‖y‖ ^ 2))) := by
    ext y
    have hint_y : Integrable (fun x : E ↦
        (Real.exp ((γ / 2) * ‖y‖ ^ 2) *
          (2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          (logConcaveDensity V x * Real.exp (-‖y - x‖ ^ 2 / (2 * a)))) volume :=
      (hV.integrable_logConcaveDensity_mul_gaussianKernel hκ ha y).const_mul _
    have hpt : (fun x : E ↦ F (y, x)) = fun x : E ↦
        ENNReal.ofReal ((Real.exp ((γ / 2) * ‖y‖ ^ 2) *
          (2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          (logConcaveDensity V x * Real.exp (-‖y - x‖ ^ 2 / (2 * a)))) := by
      ext x
      simp only [F, hU_eq y x, c, logConcaveDensity_apply]
      congr 1
      have hexp : Real.exp (-(V x + ‖y - x‖ ^ 2 / (2 * a) - (γ / 2) * ‖y‖ ^ 2)) =
          Real.exp ((γ / 2) * ‖y‖ ^ 2) * Real.exp (-V x) * Real.exp (-‖y - x‖ ^ 2 / (2 * a)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hexp]; ring
    have hnn : ∀ x : E, 0 ≤ (Real.exp ((γ / 2) * ‖y‖ ^ 2) *
        (2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        (logConcaveDensity V x * Real.exp (-‖y - x‖ ^ 2 / (2 * a))) := fun x ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _))
        (mul_nonneg (hV.logConcaveDensity_pos hκ x).le (Real.exp_pos _).le)
    simp only [G, hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y (.of_forall hnn), integral_const_mul]
    congr 1
    rw [mul_assoc, ← gaussianConvDensity_apply, ← hV.exp_neg_gaussianConvPotential hκ ha y,
      ← Real.exp_add]
    congr 1; ring
  rw [hG_eq, TauCeti.logConcave_ofReal_exp_iff] at hG_lc
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
  have hneg : (-fun y : E ↦ -(MeasureTheory.gaussianConvPotential V a y - (γ / 2) * ‖y‖ ^ 2)) =
      fun y : E ↦ MeasureTheory.gaussianConvPotential V a y - (γ / 2) * ‖y‖ ^ 2 := by
    ext y; simp only [Pi.neg_apply]; ring
  rw [← hneg]
  exact hG_lc.neg

/-- The convolved potential `gaussianConvPotential V a` is continuous on `E`. -/
theorem StrongConvexOn.continuous_gaussianConvPotential {κ a : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ha : 0 < a) :
    Continuous (MeasureTheory.gaussianConvPotential V a) :=
  (hV.gaussianConvPotential hκ ha).continuous_of_univ

end PropertiesAndStrongConvexity

section ConvolutionIdentification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma map_sqrt_smul_stdGaussian_eq_withDensity {a : ℝ} (ha : 0 < a) :
    (ProbabilityTheory.stdGaussian E).map (fun z : E ↦ Real.sqrt a • z) =
      volume.withDensity fun z : E ↦
        ENNReal.ofReal ((2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖z‖ ^ 2 / (2 * a))) := by
  set r : ℝ := Real.sqrt a
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  let A : E ≃L[ℝ] E :=
    { toLinearEquiv :=
        { toFun := fun x ↦ r • x
          invFun := fun x ↦ r⁻¹ • x
          left_inv := fun x ↦ by simp [smul_smul, hr.ne']
          right_inv := fun x ↦ by simp [smul_smul, hr.ne']
          map_add' := fun x y ↦ smul_add r x y
          map_smul' := fun c x ↦ smul_comm r c x }
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  have hA_fun : (fun z : E ↦ Real.sqrt a • z) = fun z ↦ (0 : E) + A z := by
    ext z; simp [A, r]
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) = r ^ Module.finrank ℝ E := by
    have hL : (A : E →ₗ[ℝ] E) = r • LinearMap.id := by
      ext x; rfl
    rw [hL, LinearMap.det_smul, LinearMap.det_id, mul_one]
  rw [hA_fun, TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    Measure.map_affine_withDensity volume A 0]
  refine withDensity_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _), hdet]
  congr 1
  have hA_symm : A.symm (z - 0) = r⁻¹ • z := by rw [sub_zero]; rfl
  rw [hA_symm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, mul_pow, inv_pow,
    Real.sq_sqrt ha.le]
  have hdet_rpow : |(r ^ Module.finrank ℝ E)⁻¹| = a ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hr _))]
    calc (r ^ Module.finrank ℝ E)⁻¹
        = (r ^ (Module.finrank ℝ E : ℝ))⁻¹ := by rw [Real.rpow_natCast]
      _ = ((a ^ ((1 : ℝ) / 2)) ^ (Module.finrank ℝ E : ℝ))⁻¹ := by
          simp [r, Real.sqrt_eq_rpow]
      _ = (a ^ (((1 : ℝ) / 2) * (Module.finrank ℝ E : ℝ)))⁻¹ := by
          rw [← Real.rpow_mul ha.le]
      _ = a ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
          rw [← Real.rpow_neg ha.le]; congr 1; ring
  have hconst : a ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
      (2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [← Real.mul_rpow ha.le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    congr 1; ring
  have hexp : -(a⁻¹ * ‖z‖ ^ 2) / 2 = -‖z‖ ^ 2 / (2 * a) := by
    field_simp [ha.ne']
  rw [hdet_rpow, ← mul_assoc, hconst, hexp]

/-- **Measure-convolution identification on `E`**: convolving `logConcaveMeasure V` with the
centered isotropic Gaussian `(stdGaussian E).map (fun z ↦ √a • z)` of variance `a > 0` equals
`logConcaveMeasure (gaussianConvPotential V a)`. -/
theorem StrongConvexOn.logConcaveMeasure_conv_stdGaussian {κ a : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ha : 0 < a) :
    (logConcaveMeasure V).conv
        ((ProbabilityTheory.stdGaussian E).map (fun z : E ↦ Real.sqrt a • z)) =
      logConcaveMeasure (MeasureTheory.gaussianConvPotential V a) := by
  have : IsProbabilityMeasure (logConcaveMeasure V) :=
    hV.isProbabilityMeasure_logConcaveMeasure hκ
  set g : E → ℝ := fun z ↦ (2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-‖z‖ ^ 2 / (2 * a))
  have hg_nn : ∀ z : E, 0 ≤ g z := fun z ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.exp_pos _).le
  have hg_meas : Measurable (fun z : E ↦ ENNReal.ofReal (g z)) := by
    have hc : Continuous g := continuous_const.mul
      (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const (2 * a)))
    exact hc.measurable.ennreal_ofReal
  have hf_meas : Measurable (fun x : E ↦ ENNReal.ofReal (logConcaveDensity V x)) :=
    hV.continuous_logConcaveDensity.measurable.ennreal_ofReal
  have hν : (ProbabilityTheory.stdGaussian E).map (fun z : E ↦ Real.sqrt a • z) =
      volume.withDensity (fun z : E ↦ ENNReal.ofReal (g z)) :=
    map_sqrt_smul_stdGaussian_eq_withDensity ha
  rw [hν, hV.logConcaveMeasure_gaussianConvPotential hκ ha]
  refine Measure.ext fun s hs ↦ ?_
  rw [← lintegral_indicator_one hs,
    Measure.lintegral_conv (measurable_one.indicator hs),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  simp_rw [logConcaveMeasure_def]
  rw [lintegral_withDensity_eq_lintegral_mul _ hf_meas]
  swap
  · exact (measurable_const.indicator hs).comp measurable_add |>.lintegral_prod_right'
  have hinner : ∀ x : E,
      (∫⁻ z : E, s.indicator (1 : E → ℝ≥0∞) (x + z) ∂volume.withDensity
        (fun z ↦ ENNReal.ofReal (g z))) =
      ∫⁻ y : E, ENNReal.ofReal (g (y - x)) * s.indicator (1 : E → ℝ≥0∞) y ∂volume := by
    intro x
    have hmeas_ind : Measurable (fun z : E ↦ s.indicator (1 : E → ℝ≥0∞) (x + z)) :=
      (measurable_one.indicator hs).comp (measurable_const_add x)
    rw [lintegral_withDensity_eq_lintegral_mul _ hg_meas hmeas_ind]
    have hshift : (fun z : E ↦ ENNReal.ofReal (g z) * s.indicator (1 : E → ℝ≥0∞) (x + z)) =
        fun z : E ↦ (fun y : E ↦ ENNReal.ofReal (g (y - x)) *
          s.indicator (1 : E → ℝ≥0∞) y) (x + z) := by
      ext z; dsimp only; rw [add_sub_cancel_left]
    simp only [Pi.mul_apply]
    rw [hshift, lintegral_add_left_eq_self
      (fun y : E ↦ ENNReal.ofReal (g (y - x)) * s.indicator (1 : E → ℝ≥0∞) y) x]
  have hconv_lhs :
      (∫⁻ x : E, ENNReal.ofReal (logConcaveDensity V x) *
        ∫⁻ z : E, s.indicator (1 : E → ℝ≥0∞) (x + z) ∂volume.withDensity
          (fun z ↦ ENNReal.ofReal (g z)) ∂volume) =
      ∫⁻ x : E, ENNReal.ofReal (logConcaveDensity V x) *
        ∫⁻ y : E, ENNReal.ofReal (g (y - x)) * s.indicator (1 : E → ℝ≥0∞) y ∂volume ∂volume :=
    lintegral_congr fun x ↦ congrArg _ (hinner x)
  simp only [Pi.mul_apply]
  rw [hconv_lhs]
  have hprod_eq :
      (∫⁻ x : E, ENNReal.ofReal (logConcaveDensity V x) *
        ∫⁻ y : E, ENNReal.ofReal (g (y - x)) * s.indicator (1 : E → ℝ≥0∞) y ∂volume ∂volume) =
      ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (logConcaveDensity V x) *
        (ENNReal.ofReal (g (y - x)) * s.indicator (1 : E → ℝ≥0∞) y) ∂volume ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    exact (lintegral_const_mul _ (hg_meas.comp (measurable_id.sub measurable_const) |>.mul
      (measurable_one.indicator hs))).symm
  rw [hprod_eq]
  have hmeas_prod : Measurable (fun p : E × E ↦ ENNReal.ofReal (logConcaveDensity V p.1) *
      (ENNReal.ofReal (g (p.2 - p.1)) * s.indicator (1 : E → ℝ≥0∞) p.2)) :=
    (hf_meas.comp measurable_fst).mul
      ((hg_meas.comp (measurable_snd.sub measurable_fst)).mul
        ((measurable_one.indicator hs).comp measurable_snd))
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ s
  · simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
    rw [gaussianConvDensity_apply, ← integral_const_mul]
    have hint_mul := (hV.integrable_logConcaveDensity_mul_gaussianKernel hκ ha y).const_mul
      ((2 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2))
    rw [ofReal_integral_eq_lintegral_ofReal hint_mul (.of_forall fun x ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (mul_nonneg (hV.logConcaveDensity_pos hκ x).le (Real.exp_pos _).le))]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (hV.logConcaveDensity_pos hκ x).le]
    congr 1; simp only [g]; ring
  · simp [Set.indicator_of_notMem hy]

/-- **Measure-convolution identification on `EuclideanSpace ℝ ι`**: convolving
`logConcaveMeasure V` with `ProbabilityTheory.multivariateGaussian 0 (a • 1)` (`0 < a`) equals
`logConcaveMeasure (gaussianConvPotential V a)`. -/
theorem StrongConvexOn.logConcaveMeasure_conv_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {κ a : ℝ} {V : EuclideanSpace ℝ ι → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (ha : 0 < a) :
    (logConcaveMeasure V).conv (ProbabilityTheory.multivariateGaussian 0 (a • (1 : Matrix ι ι ℝ))) =
      logConcaveMeasure (MeasureTheory.gaussianConvPotential V a) := by
  have hgauss :
      ProbabilityTheory.multivariateGaussian 0 (a • (1 : Matrix ι ι ℝ)) =
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map
          (fun z : EuclideanSpace ℝ ι ↦ Real.sqrt a • z) := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one 0 (Real.sqrt a)
    rw [ProbabilityTheory.multivariateGaussian_zero_one, Real.sq_sqrt ha.le] at h
    simpa only [zero_add, smul_zero] using h.symm
  rw [hgauss]
  exact hV.logConcaveMeasure_conv_stdGaussian hκ ha

end ConvolutionIdentification

section WitnessAndSharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma strongConvexOn_quadratic (κ : ℝ) :
    StrongConvexOn Set.univ κ (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) := by
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
  simpa only [sub_self] using convexOn_const (0 : ℝ) convex_univ

/-- **Exact quadratic witness on `E`**: for `V x = (κ / 2) * ‖x‖ ^ 2` (`0 < κ`), `V` is
`κ`-strongly convex on `Set.univ` and `logConcaveMeasure V` is the centered isotropic Gaussian
`(stdGaussian E).map (fun z ↦ √κ⁻¹ • z)` of variance `κ⁻¹`. -/
theorem logConcaveMeasure_quadratic_eq {κ : ℝ} (hκ : 0 < κ) :
    StrongConvexOn Set.univ κ (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) ∧
      logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) =
        (ProbabilityTheory.stdGaussian E).map (fun z : E ↦ Real.sqrt κ⁻¹ • z) := by
  set V : E → ℝ := fun x ↦ (κ / 2) * ‖x‖ ^ 2
  have hV : StrongConvexOn Set.univ κ V := strongConvexOn_quadratic κ
  refine ⟨hV, ?_⟩
  have hZ : logConcavePartition V = (2 * Real.pi / κ) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [logConcavePartition_def]
    have h1 : (fun x : E ↦ Real.exp (-V x)) = fun x ↦ Real.exp (-(κ / 2) * ‖x‖ ^ 2) := by
      ext x; simp [V, neg_mul]
    rw [h1, GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos hκ)]
    congr 1; field_simp [hκ.ne']
  rw [map_sqrt_smul_stdGaussian_eq_withDensity (inv_pos.mpr hκ), logConcaveMeasure_def]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  congr 1
  rw [logConcaveDensity_apply, hZ]
  have hconst : ((2 * Real.pi / κ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ =
      (2 * Real.pi * κ⁻¹) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [← Real.rpow_neg (by positivity), div_eq_mul_inv]
    congr 1; ring
  have hexp : -V x = -‖x‖ ^ 2 / (2 * κ⁻¹) := by
    simp only [V]; field_simp [hκ.ne']
  rw [hconst, hexp]

/-- **Exact quadratic witness on `EuclideanSpace ℝ ι`**: for `V x = (κ / 2) * ‖x‖ ^ 2` (`0 < κ`),
`logConcaveMeasure V = multivariateGaussian 0 (κ⁻¹ • 1)`. -/
theorem logConcaveMeasure_quadratic_eq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ℝ} (hκ : 0 < κ) :
    logConcaveMeasure (fun x : EuclideanSpace ℝ ι ↦ (κ / 2) * ‖x‖ ^ 2) =
      ProbabilityTheory.multivariateGaussian 0 (κ⁻¹ • (1 : Matrix ι ι ℝ)) := by
  rw [(logConcaveMeasure_quadratic_eq (E := EuclideanSpace ℝ ι) hκ).2]
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one 0 (Real.sqrt κ⁻¹)
  rw [ProbabilityTheory.multivariateGaussian_zero_one, Real.sq_sqrt (inv_pos.mpr hκ).le] at h
  simpa only [zero_add, smul_zero] using h

/-- **Exact Gaussian convolution potential**: convolving `V x = (κ / 2) * ‖x‖ ^ 2` (`0 < κ`) with
variance `a > 0` yields the quadratic potential
`((κ⁻¹ + a)⁻¹ / 2) * ‖y‖ ^ 2 + ((Module.finrank ℝ E : ℝ) / 2) * Real.log (2 * Real.pi * (κ⁻¹ + a))`
everywhere on `E`. -/
theorem gaussianConvPotential_quadratic_eq {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) (y : E) :
    gaussianConvPotential (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) a y =
      ((κ⁻¹ + a)⁻¹ / 2) * ‖y‖ ^ 2 +
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (2 * Real.pi * (κ⁻¹ + a)) := by
  set V : E → ℝ := fun x ↦ (κ / 2) * ‖x‖ ^ 2
  have hV : StrongConvexOn Set.univ κ V := strongConvexOn_quadratic κ
  set ν₁ : Measure E := (ProbabilityTheory.stdGaussian E).map (fun z : E ↦ Real.sqrt κ⁻¹ • z)
  set ν₂ : Measure E := (ProbabilityTheory.stdGaussian E).map (fun z : E ↦ Real.sqrt a • z)
  set ν₃ : Measure E :=
    (ProbabilityTheory.stdGaussian E).map (fun z : E ↦ Real.sqrt (κ⁻¹ + a) • z)
  have hcf : ∀ b : ℝ, 0 ≤ b → ∀ t : E,
      charFun ((ProbabilityTheory.stdGaussian E).map (fun z : E ↦ Real.sqrt b • z)) t =
        Complex.exp (-(b * ‖t‖ ^ 2) / 2) := fun b hb t ↦ by
    rw [charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg b),
      ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt hb]
    push_cast; ring
  have hconv_meas : ν₁.conv ν₂ = ν₃ := by
    have : IsProbabilityMeasure (ProbabilityTheory.stdGaussian E) := inferInstance
    have hfin1 : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ _
    have hfin2 : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map _ _
    have hfin3 : IsFiniteMeasure ν₃ := Measure.isFiniteMeasure_map _ _
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_conv]
    simp only [ν₁, ν₂, ν₃, hcf _ (inv_pos.mpr hκ).le, hcf _ ha.le,
      hcf _ (by positivity : 0 ≤ κ⁻¹ + a)]
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  have hmeas_eq :
      volume.withDensity (fun z : E ↦ ENNReal.ofReal (gaussianConvDensity V a z)) =
        volume.withDensity (fun z : E ↦
          ENNReal.ofReal ((2 * Real.pi * (κ⁻¹ + a)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖z‖ ^ 2 / (2 * (κ⁻¹ + a))))) := by
    rw [← hV.logConcaveMeasure_gaussianConvPotential hκ ha,
      ← hV.logConcaveMeasure_conv_stdGaussian hκ ha,
      show logConcaveMeasure V = ν₁ from (logConcaveMeasure_quadratic_eq (E := E) hκ).2,
      hconv_meas]
    dsimp only [ν₃]
    rw [map_sqrt_smul_stdGaussian_eq_withDensity (by positivity : 0 < κ⁻¹ + a)]
  have hdens_eq :
      gaussianConvDensity V a = fun z : E ↦
        (2 * Real.pi * (κ⁻¹ + a)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖z‖ ^ 2 / (2 * (κ⁻¹ + a))) := by
    refine continuous_eq_of_withDensity_ofReal_eq
      (hV.continuous_gaussianConvDensity hκ ha)
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_norm.pow 2).neg.div_const (2 * (κ⁻¹ + a)))))
      (fun z ↦ (hV.gaussianConvDensity_pos hκ ha z).le)
      (fun z ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)
      hmeas_eq
  rw [gaussianConvPotential_apply, congrFun hdens_eq y,
    Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.exp_pos _).ne',
    Real.log_rpow (by positivity), Real.log_exp]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **Sharpness of `(κ⁻¹ + a)⁻¹`**: on any nontrivial finite-dimensional real inner product space
`E`, the Gaussian convolution of `V x = (κ / 2) * ‖x‖ ^ 2` (`0 < κ`) with variance `a > 0` is
NOT `γ'`-strongly convex for any `γ' > (κ⁻¹ + a)⁻¹`. -/
theorem not_strongConvexOn_gaussianConvPotential_quadratic [Nontrivial E] {κ a γ' : ℝ}
    (hκ : 0 < κ) (ha : 0 < a) (hγ' : (κ⁻¹ + a)⁻¹ < γ') :
    ¬ StrongConvexOn Set.univ γ'
      (gaussianConvPotential (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) a) := by
  intro hsc
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq] at hsc
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have he_pos : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he)
  set γ : ℝ := (κ⁻¹ + a)⁻¹
  set C : ℝ := ((Module.finrank ℝ E : ℝ) / 2) * Real.log (2 * Real.pi * (κ⁻¹ + a))
  have hconv_val : ∀ z : E,
      gaussianConvPotential (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) a z - (γ' / 2) * ‖z‖ ^ 2 =
        ((γ - γ') / 2) * ‖z‖ ^ 2 + C := fun z ↦ by
    rw [gaussianConvPotential_quadratic_eq hκ ha z]
    ring
  have hmid := hsc.2 (mem_univ e) (mem_univ (-e))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • (-e) = 0 := by module
  dsimp only at hmid
  rw [hzero, hconv_val 0, hconv_val e, hconv_val (-e)] at hmid
  simp only [smul_eq_mul, norm_zero, norm_neg, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add] at hmid
  nlinarith

end WitnessAndSharpness

end MeasureTheory

end
