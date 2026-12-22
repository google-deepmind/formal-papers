/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.HeatFlow

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Gaussian Measure Smoothing, Heat-Flow Densities, and Normalized Derivative Moments

Convolution of an arbitrary finite or probability Borel measure `μ` on a finite-dimensional real
inner product space `E` with an integrable kernel `g : E → ℝ` (`measureDensityConv μ g x :=
∫ y, g (x - y) ∂μ`), and specifically with the isotropic Gaussian density `isotropicGaussianPDF t`
(`gaussianSmoothDensity μ t x`). All results in this module are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Measure-kernel convolution and positivity**: `InformationTheory.measureDensityConv` extends
   `densityConv` from probability densities to arbitrary Borel measures; for every probability
   measure `μ` and `t > 0`, `InformationTheory.gaussianSmoothDensity μ t` is strictly positive
   everywhere, Lebesgue integrable, and a probability density.
2. **Smoothness and heat equation**: for every finite Borel measure `μ` and `t > 0`,
   `gaussianSmoothDensity μ t` is `C^∞`, commutes spatial differentiation `iteratedFDeriv ℝ m`
   with integration against `μ`, and solves the probability-normalized heat equation
   `∂ₜ f_t = (1 / 2) Δ f_t`.
3. **Unconditional normalized derivative moments and Fisher information**: without any moment
   assumptions on `μ`, the weighted normalized derivative moments
   `f_s(x) * (‖D^m f_s(x)‖ / f_s(x))^p` admit a locally uniform Lebesgue integrable majorant on
   every compact `[a, b] ⊂ (0, ∞)`. Consequently all score moments `f_t(x) * ‖D(log f_t)(x)‖^p`
   are integrable, and `densityFisherInfo (gaussianSmoothDensity μ t)` admits the weighted
   Laplacian representation `-∫ x, f_t(x) * Δ (log f_t)(x)`.

## Main definitions

* `InformationTheory.measureDensityConv`: measure-function convolution `(μ * g)(x) = ∫ y, g (x - y)
  ∂μ`.
* `InformationTheory.gaussianSmoothDensity`: positive-time Gaussian smoothing
  `f_t = μ * isotropicGaussianPDF t`, guarded to `0` for `t ≤ 0`.

## Main results

* `InformationTheory.measureDensityConv_withDensity`,
  `InformationTheory.gaussianSmoothDensity_withDensity`: agreement with `densityConv` when `μ` has
  a Lebesgue probability density.
* `InformationTheory.gaussianSmoothDensity_pos`,
  `InformationTheory.integrable_gaussianSmoothDensity`,
  `InformationTheory.integral_gaussianSmoothDensity`,
  `InformationTheory.isProbabilityDensity_gaussianSmoothDensity`: strict positivity, integrability,
  and unit mass of `gaussianSmoothDensity μ t`.
* `InformationTheory.contDiff_gaussianSmoothDensity`,
  `InformationTheory.iteratedFDeriv_gaussianSmoothDensity`,
  `InformationTheory.hasDerivAt_gaussianSmoothDensity`: `C^∞` regularity, differentiation under
  the integral sign, and the heat equation `∂ₜ f_t = (1 / 2) Δ f_t`.
* `InformationTheory.exists_uniform_bound_mul_norm_iteratedFDeriv_div_pow_gaussianSmoothDensity`,
  `InformationTheory.integrable_mul_norm_iteratedFDeriv_div_pow_gaussianSmoothDensity`,
  `InformationTheory.integrable_mul_norm_fderiv_log_pow_gaussianSmoothDensity`: locally uniform
  integrable majorants and unconditional polynomial moment finiteness for normalized spatial
  derivatives and scores.
* `InformationTheory.fisherInfo_gaussianSmoothDensity_eq_neg_integral_laplacian`: weighted
  Laplacian representation of Fisher information along Gaussian smoothing.
* `InformationTheory.gaussianSmoothDensity_dirac_zero`,
  `InformationTheory.densityFisherInfo_gaussianSmoothDensity_dirac_zero`: concrete Dirac-mass
  evaluations on `E` and `EuclideanSpace ℝ (Fin 2)`.

## References

* A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and Shannon*
  (1959), Information and Control 2(2), 101--112, Sections 2--4, doi:10.1016/s0019-9958(59)90348-1.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), Wiley-Interscience,
  Hoboken, NJ, Chapter 17 (Sections 17.7--17.8), doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* L. C. Evans, *Partial Differential Equations* (2010), Graduate Studies in Mathematics 19, Section
  2.3.1 (Fundamental solution and smoothness of heat-kernel convolutions), doi:10.1090/gsm/019, ISBN
  978-0-8218-4974-3.
* D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators* (2014),
  Grundlehren der mathematischen Wissenschaften 348, Section 2.7 and Chapter 5 (Sections 5.1--5.2),
  doi:10.1007/978-3-319-00227-9, ISBN 978-3-319-00226-2.
* Fayez Abu-Ajamieh, Xiaoyan Huo, *An exact computer-assisted lower bound for Fisher-information
  convexity along the two-dimensional heat flow*, arXiv:2610.20653 (2026) (source licensed under
  CC BY 4.0).

## Tags

Gaussian smoothing, heat equation, Fisher information, score moments, measure convolution
-/

public section
open Filter InnerProductSpace Laplacian MeasureTheory Real Set
open scoped ContDiff Convolution ENNReal MeasureTheory RealInnerProductSpace Topology
noncomputable section
namespace InformationTheory

section MeasureConvolution
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Convolution `(μ * g)(x) = ∫ y, g (x - y) ∂μ` of a Borel measure `μ` with `g : E → ℝ`. -/
@[expose] def measureDensityConv (μ : Measure E) (g : E → ℝ) (x : E) : ℝ :=
  ∫ y : E, g (x - y) ∂μ

theorem measureDensityConv_def (μ : Measure E) (g : E → ℝ) (x : E) :
    measureDensityConv μ g x = ∫ y : E, g (x - y) ∂μ := rfl

@[simp, grind =] theorem measureDensityConv_apply (μ : Measure E) (g : E → ℝ) (x : E) :
    measureDensityConv μ g x = ∫ y : E, g (x - y) ∂μ := rfl

theorem measureDensityConv_nonneg (μ : Measure E) {g : E → ℝ} (hg : ∀ x, 0 ≤ g x) (x : E) :
    0 ≤ measureDensityConv μ g x :=
  integral_nonneg fun y ↦ hg (x - y)

/-- When `μ = volume.withDensity (ENNReal.ofReal ∘ f)` is given by a Lebesgue probability
density `f`, `measureDensityConv μ g` equals `densityConv f g`. -/
theorem measureDensityConv_withDensity [InnerProductSpace ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : IsProbabilityDensity f) (g : E → ℝ) (x : E) :
    measureDensityConv (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) g x =
      densityConv f g x := by
  let f' : E → ℝ := fun y ↦ max (hf.integrable.aestronglyMeasurable.mk f y) 0
  have hf'_m : Measurable f' :=
    hf.integrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hf_ae : f =ᵐ[volume] f' := hf.integrable.aestronglyMeasurable.ae_eq_mk.mono fun y hy ↦ by
    dsimp only [f']
    rw [← hy, max_eq_left (hf.nonneg y)]
  have hμ : (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (f' y) :=
    withDensity_congr_ae (hf_ae.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  rw [measureDensityConv_apply, hμ,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    densityConv_apply]
  have h1 : (∫ y : E, (ENNReal.ofReal (f' y)).toReal • g (x - y)) =
      ∫ y : E, f' y * g (x - y) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [f']
    rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
  rw [h1]
  refine integral_congr_ae (hf_ae.symm.mono fun y hy ↦ ?_)
  dsimp only
  rw [hy]

end MeasureConvolution

section GaussianSmoothingBasic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Positive-time Gaussian smoothing `f_t(x) = ∫ y, isotropicGaussianPDF t (x - y) ∂μ` of a Borel
measure `μ`, guarded to `0` for `t ≤ 0`. -/
@[expose] def gaussianSmoothDensity (μ : Measure E) (t : ℝ) (x : E) : ℝ :=
  if 0 < t then measureDensityConv μ (isotropicGaussianPDF t) x else 0

theorem gaussianSmoothDensity_def (μ : Measure E) (t : ℝ) (x : E) :
    gaussianSmoothDensity μ t x =
      if 0 < t then measureDensityConv μ (isotropicGaussianPDF t) x else 0 := rfl

theorem gaussianSmoothDensity_of_pos (μ : Measure E) {t : ℝ} (ht : 0 < t) (x : E) :
    gaussianSmoothDensity μ t x = measureDensityConv μ (isotropicGaussianPDF t) x :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem gaussianSmoothDensity_of_nonpos (μ : Measure E) {t : ℝ} (ht : t ≤ 0) (x : E) :
    gaussianSmoothDensity μ t x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_gt

@[simp, grind =] theorem gaussianSmoothDensity_apply (μ : Measure E) {t : ℝ} (ht : 0 < t)
    (x : E) :
    gaussianSmoothDensity μ t x = ∫ y : E, isotropicGaussianPDF t (x - y) ∂μ := by
  rw [gaussianSmoothDensity_of_pos μ ht, measureDensityConv_apply]

theorem gaussianSmoothDensity_nonneg (μ : Measure E) (t : ℝ) (x : E) :
    0 ≤ gaussianSmoothDensity μ t x := by
  by_cases ht : 0 < t
  · rw [gaussianSmoothDensity_of_pos μ ht]
    exact measureDensityConv_nonneg μ (isotropicGaussianPDF_nonneg t) x
  · rw [gaussianSmoothDensity_of_nonpos μ (le_of_not_gt ht)]

private lemma integrable_isotropicGaussianPDF_sub [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) (x : E) :
    Integrable (fun y : E ↦ isotropicGaussianPDF t (x - y)) μ := by
  have hcont : Continuous (fun y : E ↦ isotropicGaussianPDF t (x - y)) :=
    (contDiff_isotropicGaussianPDF t (k := 0)).continuous.comp (continuous_const.sub continuous_id)
  refine Integrable.of_bound hcont.aestronglyMeasurable
    ((4 * π * (t / 2)) ^ (-(Module.finrank ℝ E : ℝ) / 2)) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg t _), isotropicGaussianPDF_of_pos ht]
  exact TauCeti.heatKernel_le (half_pos ht) (x - y)

/-- Strict positivity `f_t(x) > 0` for every probability measure `μ`, `t > 0`, and `x : E`. -/
theorem gaussianSmoothDensity_pos [BorelSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) (x : E) :
    0 < gaussianSmoothDensity μ t x := by
  rw [gaussianSmoothDensity_apply μ ht]
  exact (integral_pos_iff_support_of_nonneg (fun y ↦ isotropicGaussianPDF_nonneg t (x - y))
    (integrable_isotropicGaussianPDF_sub μ ht x)).mpr (by
      have hsupp : Function.support (fun y : E ↦ isotropicGaussianPDF t (x - y)) = univ :=
        eq_univ_of_forall fun y ↦ (isotropicGaussianPDF_pos ht (x - y)).ne'
      rw [hsupp, measure_univ]
      exact one_pos)

/-- For a probability density `f`, `gaussianSmoothDensity (f dx) t = densityConv f γ_t`. -/
theorem gaussianSmoothDensity_withDensity [BorelSpace E] [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : IsProbabilityDensity f) {t : ℝ} (ht : 0 < t) :
    gaussianSmoothDensity (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) t =
      densityConv f (isotropicGaussianPDF t) := by
  funext x
  rw [gaussianSmoothDensity_of_pos _ ht]
  exact measureDensityConv_withDensity hf (isotropicGaussianPDF t) x

end GaussianSmoothingBasic

section GaussianSmoothingAnalytic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma integrable_prod_isotropicGaussianPDF (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : E × E ↦ isotropicGaussianPDF t (p.1 - p.2)) (volume.prod μ) := by
  have hcont : Continuous (fun p : E × E ↦ isotropicGaussianPDF t (p.1 - p.2)) :=
    (contDiff_isotropicGaussianPDF t (k := 0)).continuous.comp (continuous_fst.sub continuous_snd)
  refine (integrable_prod_iff hcont.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · exact integrable_isotropicGaussianPDF_sub μ ht x
  · have hswap : Integrable (fun y : E ↦ ∫ x : E, isotropicGaussianPDF t (x - y) ∂volume) μ := by
      have hconst : (fun y : E ↦ ∫ x : E, isotropicGaussianPDF t (x - y) ∂volume) =
          fun _ ↦ (1 : ℝ) := funext fun y ↦ by
        rw [integral_sub_right_eq_self (isotropicGaussianPDF t) y, integral_isotropicGaussianPDF ht]
      rw [hconst]
      exact integrable_const 1
    have hprod2 : Integrable (fun p : E × E ↦ isotropicGaussianPDF t (p.1 - p.2))
        (volume.prod μ) := by
      rw [integrable_prod_iff' hcont.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
      · simpa only [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg t _)] using
          (integrable_isotropicGaussianPDF t).comp_sub_right y
      · simpa only [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg t _)] using hswap
    refine hprod2.integral_norm_prod_left.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only

/-- Integrability of `gaussianSmoothDensity μ t` against Lebesgue measure for any finite `μ`. -/
theorem integrable_gaussianSmoothDensity (μ : Measure E) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (gaussianSmoothDensity μ t) volume := by
  by_cases ht : 0 < t
  · have hfun : gaussianSmoothDensity μ t = fun x ↦ ∫ y : E, isotropicGaussianPDF t (x - y) ∂μ :=
      funext (gaussianSmoothDensity_apply μ ht)
    rw [hfun]
    exact (integrable_prod_isotropicGaussianPDF μ ht).integral_prod_left
  · have hfun : gaussianSmoothDensity μ t = fun _ ↦ (0 : ℝ) :=
      funext (gaussianSmoothDensity_of_nonpos μ (le_of_not_gt ht))
    rw [hfun]
    exact integrable_zero _ _ _

/-- Total mass `∫ x, gaussianSmoothDensity μ t x = 1` for every probability measure `μ` and `t > 0`.
-/
theorem integral_gaussianSmoothDensity (μ : Measure E) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    ∫ x : E, gaussianSmoothDensity μ t x = 1 := by
  simp_rw [gaussianSmoothDensity_apply μ ht]
  rw [integral_integral_swap (integrable_prod_isotropicGaussianPDF μ ht)]
  simp_rw [integral_sub_right_eq_self (isotropicGaussianPDF t), integral_isotropicGaussianPDF ht]
  simp

/-- For every probability measure `μ` and `t > 0`, `gaussianSmoothDensity μ t` is a Lebesgue
probability density. -/
theorem isProbabilityDensity_gaussianSmoothDensity (μ : Measure E) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    IsProbabilityDensity (gaussianSmoothDensity μ t) :=
  ⟨gaussianSmoothDensity_nonneg μ t, integrable_gaussianSmoothDensity μ t,
    integral_gaussianSmoothDensity μ ht⟩

private noncomputable def gaussianTaylorSeriesBound {t : ℝ} (ht : 0 < t) (i : ℕ) : ℝ :=
  (TauCeti.exists_norm_iteratedFDeriv_heatKernel_le (E := E) (half_pos ht) i).choose *
    (4 * π * (2 * (t / 2))) ^ (-(Module.finrank ℝ E : ℝ) / 2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma norm_iteratedFDeriv_isotropicGaussianPDF_le {t : ℝ} (ht : 0 < t) (i : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ i (isotropicGaussianPDF t) z‖ ≤ gaussianTaylorSeriesBound (E := E) ht i := by
  have hgt : isotropicGaussianPDF t = (TauCeti.heatKernel (t / 2) : E → ℝ) :=
    funext (isotropicGaussianPDF_of_pos ht)
  rw [hgt]
  have hC := (TauCeti.exists_norm_iteratedFDeriv_heatKernel_le (E := E) (half_pos ht) i).choose_spec
  exact (hC.2 z).trans
    (mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le (by positivity) z) hC.1.le)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma iteratedFDeriv_isotropicGaussianPDF_sub (t : ℝ) (i : ℕ) (x y : E) :
    iteratedFDeriv ℝ i (fun z : E ↦ isotropicGaussianPDF t (z - y)) x =
      iteratedFDeriv ℝ i (isotropicGaussianPDF t) (x - y) := by
  have hsub : (fun z : E ↦ isotropicGaussianPDF t (z - y)) =
      fun z : E ↦ isotropicGaussianPDF t (z + (-y)) := funext fun z ↦ by rw [sub_eq_add_neg]
  rw [hsub, iteratedFDeriv_comp_add_right, ← sub_eq_add_neg]

private lemma hasFTaylorSeriesUpToOn_gaussianSmoothDensity (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    HasFTaylorSeriesUpToOn (n : ℕ∞ω)
      (fun x : E ↦ ∫ y : E, isotropicGaussianPDF t (x - y) ∂μ)
      (fun x i ↦ ∫ y : E,
        ftaylorSeries ℝ (fun z : E ↦ isotropicGaussianPDF t (z - y)) x i ∂μ) univ := by
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound
    (bound := fun i _ ↦ gaussianTaylorSeriesBound (E := E) ht i) isOpen_univ ?_ ?_ ?_ ?_
  · intro x _ i _
    have hcont : Continuous (fun y : E ↦
        ftaylorSeries ℝ (fun z : E ↦ isotropicGaussianPDF t (z - y)) x i) := by
      have heq : (fun y : E ↦ ftaylorSeries ℝ (fun z : E ↦ isotropicGaussianPDF t (z - y)) x i) =
          fun y : E ↦ iteratedFDeriv ℝ i (isotropicGaussianPDF t) (x - y) :=
        funext fun y ↦ iteratedFDeriv_isotropicGaussianPDF_sub t i x y
      rw [heq]
      exact ((contDiff_isotropicGaussianPDF t (k := i)).continuous_iteratedFDeriv le_rfl).comp
        (continuous_const.sub continuous_id)
    exact hcont.aestronglyMeasurable
  · refine ae_of_all _ fun y x _ i _ ↦ ?_
    change ‖iteratedFDeriv ℝ i (fun z : E ↦ isotropicGaussianPDF t (z - y)) x‖ ≤ _
    rw [iteratedFDeriv_isotropicGaussianPDF_sub]
    exact norm_iteratedFDeriv_isotropicGaussianPDF_le ht i (x - y)
  · intro i _
    exact integrable_const (gaussianTaylorSeriesBound (E := E) ht i)
  · refine ae_of_all _ fun y ↦ ?_
    have hsmooth : ContDiff ℝ (n : ℕ∞ω) (fun z : E ↦ isotropicGaussianPDF t (z - y)) :=
      (contDiff_isotropicGaussianPDF t).comp (contDiff_id.sub contDiff_const)
    exact (ContDiff.ftaylorSeries hsmooth).hasFTaylorSeriesUpToOn univ

/-- Smoothness (`ContDiff ℝ k`) of `gaussianSmoothDensity μ t` for every finite measure `μ` and
`t > 0`. -/
theorem contDiff_gaussianSmoothDensity (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) {k : ℕ∞} :
    ContDiff ℝ k (gaussianSmoothDensity μ t) := by
  have hfun : gaussianSmoothDensity μ t = fun x ↦ ∫ y : E, isotropicGaussianPDF t (x - y) ∂μ :=
    funext (gaussianSmoothDensity_apply μ ht)
  rw [hfun]
  have hall : ∀ n : ℕ, ContDiff ℝ n (fun x ↦ ∫ y : E, isotropicGaussianPDF t (x - y) ∂μ) := by
    intro n
    rw [← contDiffOn_univ]
    exact (hasFTaylorSeriesUpToOn_gaussianSmoothDensity μ ht n).contDiffOn
  exact (contDiff_infty.mpr hall).of_le (WithTop.coe_le_coe.mpr le_top)

/-- Exchange of `iteratedFDeriv ℝ m` and measure integration for `gaussianSmoothDensity μ t`
(`t > 0`). -/
theorem iteratedFDeriv_gaussianSmoothDensity (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (m : ℕ) (x : E) :
    iteratedFDeriv ℝ m (gaussianSmoothDensity μ t) x =
      ∫ y : E, iteratedFDeriv ℝ m (isotropicGaussianPDF t) (x - y) ∂μ := by
  have hfun : gaussianSmoothDensity μ t = fun z ↦ ∫ y : E, isotropicGaussianPDF t (z - y) ∂μ :=
    funext (gaussianSmoothDensity_apply μ ht)
  have hseries := hasFTaylorSeriesUpToOn_gaussianSmoothDensity μ ht m
  have heq := hseries.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := m) le_rfl
    uniqueDiffOn_univ (mem_univ x)
  rw [hfun, ← iteratedFDerivWithin_univ, ← heq]
  exact integral_congr_ae (ae_of_all _ fun y ↦ iteratedFDeriv_isotropicGaussianPDF_sub t m x y)

private lemma laplacian_gaussianSmoothDensity (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (x : E) :
    Δ (gaussianSmoothDensity μ t) x =
      ∫ y : E, Δ (TauCeti.heatKernel (t / 2) : E → ℝ) (x - y) ∂μ := by
  rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv, iteratedFDeriv_gaussianSmoothDensity μ ht 2 x]
  have hint2 :
      Integrable (fun y : E ↦ iteratedFDeriv ℝ 2 (isotropicGaussianPDF t) (x - y)) μ := by
    refine Integrable.of_bound ?_ (gaussianTaylorSeriesBound (E := E) ht 2)
      (ae_of_all _ fun y ↦ norm_iteratedFDeriv_isotropicGaussianPDF_le ht 2 (x - y))
    exact ((contDiff_isotropicGaussianPDF t (k := 2)).continuous_iteratedFDeriv le_rfl |>.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  rw [← ContinuousLinearMap.integral_comp_comm _ hint2]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hgt : isotropicGaussianPDF t = (TauCeti.heatKernel (t / 2) : E → ℝ) :=
    funext (isotropicGaussianPDF_of_pos ht)
  dsimp only
  rw [hgt, ← TauCeti.laplacian_eq_traceL_iteratedFDeriv]

/-- Probability-normalized heat equation `∂ₜ f_t(x) = (1 / 2) Δ f_t(x)` for `gaussianSmoothDensity`
at every `t > 0` and `x : E`. -/
theorem hasDerivAt_gaussianSmoothDensity (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s ↦ gaussianSmoothDensity μ s x)
      ((1 / 2 : ℝ) * Δ (gaussianSmoothDensity μ t) x) t := by
  have hev : (fun s ↦ gaussianSmoothDensity μ s x) =ᶠ[𝓝 t]
      fun s ↦ ∫ y : E, TauCeti.heatKernel (s / 2) (x - y) ∂μ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [gaussianSmoothDensity_apply μ hs]
    simp_rw [isotropicGaussianPDF_of_pos hs]
  refine (HasDerivAt.congr_of_eventuallyEq ?_ hev)
  have h1 : HasDerivAt (fun s ↦ ∫ y : E, TauCeti.heatKernel (s / 2) (x - y) ∂μ)
      (∫ y : E, ((1 / 2 : ℝ) * Δ (TauCeti.heatKernel (t / 2) : E → ℝ) (x - y)) ∂μ) t := by
    have hball : Set.Ioo (t / 2) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨C₁, hC₁⟩ := TauCeti.exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (E := E) 1 0
    let M : ℝ := (1 / 2 : ℝ) * |C₁| * (t / 4) ^ (-(Module.finrank ℝ E + 2 : ℝ) / 2)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (F := fun s y ↦ TauCeti.heatKernel (s / 2) (x - y))
      (F' := fun s y ↦ (1 / 2 : ℝ) * Δ (TauCeti.heatKernel (s / 2) : E → ℝ) (x - y))
      (x₀ := t) (s := Set.Ioo (t / 2) (2 * t)) hball ?_ ?_ ?_ ?_ (integrable_const M) ?_).2
    · exact Eventually.of_forall fun s ↦
        ((TauCeti.contDiff_heatKernel (s / 2) (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
    · exact Integrable.of_bound
        ((TauCeti.contDiff_heatKernel (t / 2) (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
        ((4 * π * (t / 2)) ^ (-(Module.finrank ℝ E : ℝ) / 2))
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos (half_pos ht) _).le]
          exact TauCeti.heatKernel_le (half_pos ht) (x - y))
    · exact ((TauCeti.contDiff_heatKernel (t / 2) (k := 2)).laplacian (m := 0) (by decide)
        |>.continuous.comp (continuous_const.sub continuous_id)).const_mul (1 / 2)
        |>.aestronglyMeasurable
    · refine ae_of_all _ fun y s hs ↦ ?_
      have hhs : 0 < s / 2 := by linarith [hs.1]
      have hnorm : ‖(1 / 2 : ℝ) * Δ (TauCeti.heatKernel (s / 2) : E → ℝ) (x - y)‖ =
          (1 / 2 : ℝ) * ‖iteratedDeriv 1 (fun u ↦ iteratedFDeriv ℝ 0
            (TauCeti.heatKernel u : E → ℝ) (x - y)) (s / 2)‖ := by
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        congr 1
        let L : ℝ →L[ℝ] (E [×0]→L[ℝ] ℝ) :=
          (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearMap
        have hrel : (fun u : ℝ ↦ iteratedFDeriv ℝ 0 (TauCeti.heatKernel u : E → ℝ) (x - y)) =
            L ∘ fun u : ℝ ↦ TauCeti.heatKernel u (x - y) := by
          funext u
          ext
          simp [L]
        have hcomp_deriv : HasDerivAt (L ∘ fun u : ℝ ↦ TauCeti.heatKernel u (x - y))
            (L (Δ (TauCeti.heatKernel (s / 2) : E → ℝ) (x - y))) (s / 2) :=
          (L.hasFDerivAt (𝕜 := ℝ)).comp_hasDerivAt (s / 2)
            (TauCeti.hasDerivAt_heatKernel hhs (x - y))
        rw [hrel, iteratedDeriv_one, hcomp_deriv.deriv]
        exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.norm_map _).symm
      rw [hnorm]
      have hb := hC₁ (s / 2) hhs (x - y)
      have hexp : Real.exp (-‖x - y‖ ^ 2 / (8 * (s / 2))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hrpow : (s / 2) ^ (-(Module.finrank ℝ E + (0 : ℕ) + 2 * (1 : ℕ) : ℝ) / 2) ≤
          (t / 4) ^ (-(Module.finrank ℝ E + 2 : ℝ) / 2) := by
        have heq_exp : -(Module.finrank ℝ E + (0 : ℕ) + 2 * (1 : ℕ) : ℝ) / 2 =
            -(Module.finrank ℝ E + 2 : ℝ) / 2 := by push_cast; ring
        rw [heq_exp]
        exact Real.rpow_le_rpow_of_nonpos (by linarith [hs.1]) (by linarith [hs.1])
          (div_nonpos_of_nonpos_of_nonneg
            (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]) zero_le_two)
      calc (1 / 2 : ℝ) * ‖iteratedDeriv 1 (fun u ↦ iteratedFDeriv ℝ 0
              (TauCeti.heatKernel u : E → ℝ) (x - y)) (s / 2)‖
          ≤ (1 / 2 : ℝ) * (C₁ * (s / 2) ^ (-(Module.finrank ℝ E + (0 : ℕ) + 2 * (1 : ℕ) : ℝ) / 2) *
              Real.exp (-‖x - y‖ ^ 2 / (8 * (s / 2)))) := by gcongr
        _ ≤ (1 / 2 : ℝ) * (|C₁| * (t / 4) ^ (-(Module.finrank ℝ E + 2 : ℝ) / 2) * 1) := by
            gcongr
            exact le_abs_self C₁
        _ = M := by simp only [M]; ring
    · refine ae_of_all _ fun y s hs ↦ ?_
      have hhs : 0 < s / 2 := by linarith [hs.1]
      have hderiv : HasDerivAt ((fun u ↦ TauCeti.heatKernel u (x - y)) ∘ fun u : ℝ ↦ u / 2)
          (Δ (TauCeti.heatKernel (s / 2) : E → ℝ) (x - y) * (1 / 2)) s :=
        (TauCeti.hasDerivAt_heatKernel hhs (x - y)).comp s ((hasDerivAt_id s).div_const 2)
      convert hderiv using 1
      · rfl
      · ring
  rw [laplacian_gaussianSmoothDensity μ ht x, ← integral_const_mul]
  exact h1

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma exists_norm_iteratedFDeriv_isotropicGaussianPDF_le_poly_mul {a : ℝ} (ha : 0 < a)
    (m : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ ⦃s : ℝ⦄, a ≤ s → ∀ z : E,
      ‖iteratedFDeriv ℝ m (isotropicGaussianPDF s) z‖ ≤
        C * (1 + ‖z‖) ^ N * isotropicGaussianPDF s z := by
  set qa : E → ℝ := fun z ↦ -(2 * a)⁻¹ * ‖z‖ ^ 2
  have hqa : qa.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul (Function.hasTemperateGrowth_norm_sq E)
  obtain ⟨j, C₀, hC₀, hj⟩ := hqa.norm_iteratedFDeriv_le_uniform m
  refine ⟨(Nat.factorial m : ℝ) * (1 + C₀) ^ m, j * m, by positivity, fun s has z ↦ ?_⟩
  have hs : 0 < s := ha.trans_le has
  set c : ℝ := (2 * π * s) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  set q : E → ℝ := (a / s) • qa
  have hfq : (isotropicGaussianPDF s : E → ℝ) = c • (Real.exp ∘ q) := funext fun w ↦ by
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, q, qa, c,
      isotropicGaussianPDF_apply hs]
    congr 2
    field_simp [ha.ne', hs.ne']
  have hq_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) q := hqa.1.const_smul (a / s)
  set D : ℝ := (1 + C₀) * (1 + ‖z‖) ^ j
  have hD₁ : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp))
  have hcomp : ‖iteratedFDeriv ℝ m (Real.exp ∘ q) z‖ ≤
      (Nat.factorial m : ℝ) * Real.exp (q z) * D ^ m := by
    refine norm_iteratedFDeriv_comp_le Real.contDiff_exp hq_smooth (by exact_mod_cast le_top) z
      (fun i _ ↦ ?_) (fun i _ him ↦ ?_)
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    · have hsmul : ‖iteratedFDeriv ℝ i q z‖ ≤ ‖iteratedFDeriv ℝ i qa z‖ := by
        dsimp only [q]
        rw [iteratedFDeriv_const_smul_apply (hqa.1.contDiffAt.of_le (by exact_mod_cast le_top)),
          norm_smul, Real.norm_of_nonneg (by positivity)]
        have hle1 : a / s ≤ 1 := (div_le_one hs).mpr has
        exact mul_le_of_le_one_left (norm_nonneg _) hle1
      exact (hsmul.trans (hj i him z)).trans
        ((mul_le_mul_of_nonneg_right (by linarith) (by positivity) :
          C₀ * (1 + ‖z‖) ^ j ≤ D).trans (le_self_pow₀ hD₁ (by omega)))
  rw [hfq, iteratedFDeriv_const_smul_apply ((Real.contDiff_exp.comp hq_smooth).contDiffAt.of_le
    (by exact_mod_cast le_top)), norm_smul, Real.norm_of_nonneg (by positivity)]
  calc c * ‖iteratedFDeriv ℝ m (Real.exp ∘ q) z‖
      ≤ c * ((Nat.factorial m : ℝ) * Real.exp (q z) * D ^ m) := by gcongr
    _ = (Nat.factorial m : ℝ) * (1 + C₀) ^ m * (1 + ‖z‖) ^ (j * m) *
          (c • (Real.exp ∘ q)) z := by
        dsimp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, D]
        rw [mul_pow, ← pow_mul]
        ring

/-- Locally uniform integrable majorant on `[a, b] ⊂ (0, ∞)` for the weighted normalized spatial
derivative moments `f_s(x) * (‖D^m f_s(x)‖ / f_s(x))^p` of `gaussianSmoothDensity μ s`, without any
moment assumptions on `μ`. -/
theorem exists_uniform_bound_mul_norm_iteratedFDeriv_div_pow_gaussianSmoothDensity (μ : Measure E)
    [IsProbabilityMeasure μ] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (m p : ℕ) :
    ∃ dom : E → ℝ, Integrable dom volume ∧ ∀ ⦃s : ℝ⦄, s ∈ Icc a b → ∀ x : E,
      gaussianSmoothDensity μ s x *
        (‖iteratedFDeriv ℝ m (gaussianSmoothDensity μ s) x‖ /
          gaussianSmoothDensity μ s x) ^ p ≤ dom x := by
  -- Step 1: Uniform heat-kernel comparison on `[a, b]` against the right endpoint `b`.
  have hb : 0 < b := ha.trans_le hab
  set κ : ℝ := (b / a) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hκ_pos : 0 < κ := by positivity
  have hhk_step : ∀ {s : ℝ}, s ∈ Icc a b → ∀ z : E,
      TauCeti.heatKernel (s / 2) z ≤ κ * TauCeti.heatKernel (b / 2) z := by
    intro s hs z
    have hs_pos : 0 < s := ha.trans_le hs.1
    have hstep := TauCeti.heatKernel_le_mul_heatKernel (half_pos hs_pos)
      (by linarith [hs.2] : s / 2 ≤ b / 2) z
    have hrat : (b / 2) / (s / 2) ≤ b / a := by
      have heq : (b / 2) / (s / 2) = b / s := by field_simp
      rw [heq]
      exact div_le_div_of_nonneg_left hb.le ha hs.1
    have hrpow : ((b / 2) / (s / 2)) ^ ((Module.finrank ℝ E : ℝ) / 2) ≤ κ :=
      Real.rpow_le_rpow (by positivity) hrat (by positivity)
    exact hstep.trans (mul_le_mul_of_nonneg_right hrpow
      (TauCeti.heatKernel_pos (half_pos hb) z).le)
  -- Step 2: Handle `p = 0` directly from the uniform kernel comparison.
  by_cases hp : p = 0
  · subst hp
    refine ⟨fun x ↦ κ * gaussianSmoothDensity μ b x,
      (integrable_gaussianSmoothDensity μ b).const_mul κ, fun s hs x ↦ ?_⟩
    have hs_pos : 0 < s := ha.trans_le hs.1
    simp only [pow_zero, mul_one, gaussianSmoothDensity_apply μ hs_pos,
      gaussianSmoothDensity_apply μ hb, ← integral_const_mul]
    refine integral_mono (integrable_isotropicGaussianPDF_sub μ hs_pos x)
      ((integrable_isotropicGaussianPDF_sub μ hb x).const_mul κ) fun y ↦ ?_
    dsimp only
    rw [isotropicGaussianPDF_of_pos hs_pos, isotropicGaussianPDF_of_pos hb]
    exact hhk_step hs (x - y)
  -- Step 3: For `p ≥ 1`, combine the polynomial-ratio derivative bound with posterior Jensen.
  · obtain ⟨C₁, N, hC₁, hratio⟩ :=
      exists_norm_iteratedFDeriv_isotropicGaussianPDF_le_poly_mul (E := E) ha m
    obtain ⟨C₂, hC₂, hpoly⟩ :=
      TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := E) (half_pos hb) (N * p)
    let dom : E → ℝ := fun x ↦ C₁ ^ p * κ * C₂ * gaussianSmoothDensity μ (2 * b) x
    refine ⟨dom, (integrable_gaussianSmoothDensity μ (2 * b)).const_mul _, fun s hs x ↦ ?_⟩
    have hs_pos : 0 < s := ha.trans_le hs.1
    have hfx : 0 < gaussianSmoothDensity μ s x := gaussianSmoothDensity_pos μ hs_pos x
    have hpoly_s : ∀ z : E, (1 + ‖z‖) ^ (N * p) * TauCeti.heatKernel (s / 2) z ≤
        κ * C₂ * TauCeti.heatKernel (2 * (b / 2)) z := fun z ↦ by
      calc (1 + ‖z‖) ^ (N * p) * TauCeti.heatKernel (s / 2) z
          ≤ (1 + ‖z‖) ^ (N * p) * (κ * TauCeti.heatKernel (b / 2) z) :=
            mul_le_mul_of_nonneg_left (hhk_step hs z) (by positivity)
        _ = κ * ((1 + ‖z‖) ^ (N * p) * TauCeti.heatKernel (b / 2) z) := by ring
        _ ≤ κ * (C₂ * TauCeti.heatKernel (2 * (b / 2)) z) :=
            mul_le_mul_of_nonneg_left (hpoly z) hκ_pos.le
        _ = κ * C₂ * TauCeti.heatKernel (2 * (b / 2)) z := by ring
    let w : E → ℝ := fun y ↦ isotropicGaussianPDF s (x - y) / gaussianSmoothDensity μ s x
    have hw_nn : ∀ y, 0 ≤ w y := fun y ↦ div_nonneg (isotropicGaussianPDF_nonneg s _) hfx.le
    have hw_meas : Measurable (fun y ↦ ENNReal.ofReal (w y)) := by
      have hcont : Continuous w :=
        ((contDiff_isotropicGaussianPDF s (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).div_const _
      exact ENNReal.measurable_ofReal.comp hcont.measurable
    have hw_int : Integrable w μ :=
      (integrable_isotropicGaussianPDF_sub μ hs_pos x).div_const (gaussianSmoothDensity μ s x)
    have hw_sum : ∫ y : E, w y ∂μ = 1 := by
      simp only [w, integral_div, ← gaussianSmoothDensity_apply μ hs_pos, div_self hfx.ne']
    let ν : Measure E := μ.withDensity fun y ↦ ENNReal.ofReal (w y)
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ hw_nn), hw_sum,
        ENNReal.ofReal_one]⟩
    let g : E → ℝ := fun y ↦ C₁ * (1 + ‖x - y‖) ^ N
    have hg_cont : Continuous g :=
      continuous_const.mul ((continuous_const.add (continuous_const.sub continuous_id).norm).pow N)
    have hg_int_w : Integrable (fun y : E ↦ g y * w y) μ := by
      refine Integrable.mono'
        ((integrable_isotropicGaussianPDF_sub μ (by positivity : 0 < 2 * b) x).const_mul
          (C₁ * κ * C₂ / gaussianSmoothDensity μ s x))
        (hg_cont.aestronglyMeasurable.mul hw_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hw_nn y))]
      dsimp only [g, w]
      have h1 : (1 + ‖x - y‖) ^ N ≤ (1 + ‖x - y‖) ^ (N * p) :=
        pow_le_pow_right₀ (by linarith [norm_nonneg (x - y)])
          (Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero hp))
      have hk_nn : 0 ≤ TauCeti.heatKernel (s / 2) (x - y) :=
        (TauCeti.heatKernel_pos (half_pos hs_pos) _).le
      rw [isotropicGaussianPDF_of_pos hs_pos,
        isotropicGaussianPDF_of_pos (by positivity : 0 < 2 * b),
        mul_div_cancel_left₀ b two_ne_zero]
      calc C₁ * (1 + ‖x - y‖) ^ N * (TauCeti.heatKernel (s / 2) (x - y) /
              gaussianSmoothDensity μ s x)
          = C₁ * ((1 + ‖x - y‖) ^ N * TauCeti.heatKernel (s / 2) (x - y)) /
              gaussianSmoothDensity μ s x := by ring
        _ ≤ C₁ * ((1 + ‖x - y‖) ^ (N * p) * TauCeti.heatKernel (s / 2) (x - y)) /
              gaussianSmoothDensity μ s x :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hk_nn) hC₁.le) hfx.le
        _ ≤ C₁ * (κ * C₂ * TauCeti.heatKernel (2 * (b / 2)) (x - y)) /
              gaussianSmoothDensity μ s x :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpoly_s (x - y)) hC₁.le) hfx.le
        _ = C₁ * κ * C₂ / gaussianSmoothDensity μ s x * TauCeti.heatKernel b (x - y) := by
            rw [mul_div_cancel₀ b two_ne_zero]; ring
    have hgp_int_w : Integrable (fun y : E ↦ g y ^ p * w y) μ := by
      refine Integrable.mono'
        ((integrable_isotropicGaussianPDF_sub μ (by positivity : 0 < 2 * b) x).const_mul
          (C₁ ^ p * κ * C₂ / gaussianSmoothDensity μ s x))
        ((hg_cont.pow p).aestronglyMeasurable.mul hw_int.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hw_nn y))]
      dsimp only [g, w]
      rw [mul_pow, ← pow_mul, isotropicGaussianPDF_of_pos hs_pos,
        isotropicGaussianPDF_of_pos (by positivity : 0 < 2 * b), mul_div_cancel_left₀ b two_ne_zero]
      calc C₁ ^ p * (1 + ‖x - y‖) ^ (N * p) * (TauCeti.heatKernel (s / 2) (x - y) /
              gaussianSmoothDensity μ s x)
          = C₁ ^ p * ((1 + ‖x - y‖) ^ (N * p) * TauCeti.heatKernel (s / 2) (x - y)) /
              gaussianSmoothDensity μ s x := by ring
        _ ≤ C₁ ^ p * (κ * C₂ * TauCeti.heatKernel (2 * (b / 2)) (x - y)) /
              gaussianSmoothDensity μ s x :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpoly_s (x - y)) (by positivity)) hfx.le
        _ = C₁ ^ p * κ * C₂ / gaussianSmoothDensity μ s x * TauCeti.heatKernel b (x - y) := by
            rw [mul_div_cancel₀ b two_ne_zero]; ring
    have hg_int_ν : Integrable g ν :=
      (integrable_withDensity_iff_integrable_smul' hw_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr (by
          simpa only [ENNReal.toReal_ofReal (hw_nn _), smul_eq_mul, mul_comm (w _)] using hg_int_w)
    have hgp_int_ν : Integrable (fun y : E ↦ g y ^ p) ν :=
      (integrable_withDensity_iff_integrable_smul' hw_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr (by
          simpa only [ENNReal.toReal_ofReal (hw_nn _), smul_eq_mul, mul_comm (w _)] using hgp_int_w)
    have hjensen : (∫ y : E, g y ∂ν) ^ p ≤ ∫ y : E, g y ^ p ∂ν :=
      (convexOn_pow p).map_integral_le (continuous_pow p).continuousOn isClosed_Ici
        (ae_of_all _ fun y ↦ show 0 ≤ g y by positivity) hg_int_ν hgp_int_ν
    have hstep1 : ‖iteratedFDeriv ℝ m (gaussianSmoothDensity μ s) x‖ /
        gaussianSmoothDensity μ s x ≤ ∫ y : E, g y ∂ν := by
      rw [iteratedFDeriv_gaussianSmoothDensity μ hs_pos m x,
        integral_withDensity_eq_integral_toReal_smul hw_meas
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hrew : (∫ y : E, (ENNReal.ofReal (w y)).toReal • g y ∂μ) =
          ∫ y : E, g y * w y ∂μ := integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only
        rw [ENNReal.toReal_ofReal (hw_nn y), smul_eq_mul, mul_comm])
      rw [hrew, div_le_iff₀ hfx]
      calc ‖∫ y : E, iteratedFDeriv ℝ m (isotropicGaussianPDF s) (x - y) ∂μ‖
          ≤ ∫ y : E, ‖iteratedFDeriv ℝ m (isotropicGaussianPDF s) (x - y)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y : E, g y * isotropicGaussianPDF s (x - y) ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) ?_
              (ae_of_all _ fun y ↦ hratio hs.1 (x - y))
            have hmul := hg_int_w.mul_const (gaussianSmoothDensity μ s x)
            refine hmul.congr (ae_of_all _ fun y ↦ ?_)
            dsimp only [g, w]
            field_simp [hfx.ne']
        _ = (∫ y : E, g y * w y ∂μ) * gaussianSmoothDensity μ s x := by
            rw [← integral_mul_const]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            dsimp only [g, w]
            field_simp [hfx.ne']
    -- Step 4: Bound the posterior `p`-th moment by `dom x` via the doubled-variance heat kernel.
    have hdom_eq : dom x = C₁ ^ p * κ * C₂ *
        ∫ y : E, TauCeti.heatKernel (2 * (b / 2)) (x - y) ∂μ := by
      dsimp only [dom]
      rw [gaussianSmoothDensity_apply μ (by positivity : 0 < 2 * b)]
      simp_rw [isotropicGaussianPDF_of_pos (show 0 < 2 * b by positivity),
        mul_div_cancel_left₀ b two_ne_zero, mul_div_cancel₀ b two_ne_zero]
    calc gaussianSmoothDensity μ s x *
          (‖iteratedFDeriv ℝ m (gaussianSmoothDensity μ s) x‖ /
            gaussianSmoothDensity μ s x) ^ p
        ≤ gaussianSmoothDensity μ s x * (∫ y : E, g y ∂ν) ^ p := by gcongr
      _ ≤ gaussianSmoothDensity μ s x * ∫ y : E, g y ^ p ∂ν := by gcongr
      _ ≤ dom x := by
          rw [hdom_eq, integral_withDensity_eq_integral_toReal_smul hw_meas
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul,
            ← integral_const_mul]
          refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ mul_nonneg hfx.le (by positivity))
            ?_ (ae_of_all _ fun y ↦ ?_)
          · have h2b : (fun y : E ↦ TauCeti.heatKernel (2 * (b / 2)) (x - y)) =
                fun y ↦ isotropicGaussianPDF (2 * b) (x - y) := funext fun y ↦ by
              rw [isotropicGaussianPDF_of_pos (by positivity : 0 < 2 * b),
                mul_div_cancel_left₀ b two_ne_zero, mul_div_cancel₀ b two_ne_zero]
            simp_rw [congrFun h2b]
            exact (integrable_isotropicGaussianPDF_sub μ (by positivity : 0 < 2 * b) x).const_mul _
          · dsimp only
            rw [ENNReal.toReal_ofReal (hw_nn y), smul_eq_mul]
            dsimp only [g, w]
            have hcancel : gaussianSmoothDensity μ s x *
                (isotropicGaussianPDF s (x - y) / gaussianSmoothDensity μ s x *
                  (C₁ * (1 + ‖x - y‖) ^ N) ^ p) =
                C₁ ^ p * ((1 + ‖x - y‖) ^ (N * p) * TauCeti.heatKernel (s / 2) (x - y)) := by
              rw [mul_pow, ← pow_mul, isotropicGaussianPDF_of_pos hs_pos]
              field_simp [hfx.ne']
            rw [hcancel]
            calc C₁ ^ p * ((1 + ‖x - y‖) ^ (N * p) * TauCeti.heatKernel (s / 2) (x - y))
                ≤ C₁ ^ p * (κ * C₂ * TauCeti.heatKernel (2 * (b / 2)) (x - y)) :=
                  mul_le_mul_of_nonneg_left (hpoly_s (x - y)) (by positivity)
              _ = C₁ ^ p * κ * C₂ * TauCeti.heatKernel (2 * (b / 2)) (x - y) := by ring

/-- Unconditional finiteness of all polynomial moments of normalized spatial derivatives
`‖D^m f_t(x)‖ / f_t(x)` with respect to `f_t(x) dx`, for every probability measure `μ` on `E`
and every `t > 0`, without any moment assumptions on `μ`. -/
theorem integrable_mul_norm_iteratedFDeriv_div_pow_gaussianSmoothDensity (μ : Measure E)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) (m p : ℕ) :
    Integrable (fun x : E ↦ gaussianSmoothDensity μ t x *
      (‖iteratedFDeriv ℝ m (gaussianSmoothDensity μ t) x‖ /
        gaussianSmoothDensity μ t x) ^ p) volume := by
  obtain ⟨dom, hdom_int, hdom_le⟩ :=
    exists_uniform_bound_mul_norm_iteratedFDeriv_div_pow_gaussianSmoothDensity μ ht le_rfl m p
  have hc1 : Continuous (gaussianSmoothDensity μ t) :=
    (contDiff_gaussianSmoothDensity μ ht (k := 0)).continuous
  have hc2 : Continuous (iteratedFDeriv ℝ m (gaussianSmoothDensity μ t)) :=
    (contDiff_gaussianSmoothDensity μ ht (k := m)).continuous_iteratedFDeriv le_rfl
  refine Integrable.mono' hdom_int
    (hc1.mul ((hc2.norm.div hc1 fun x ↦ (gaussianSmoothDensity_pos μ ht x).ne').pow p)
      |>.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  have hfx : 0 < gaussianSmoothDensity μ t x := gaussianSmoothDensity_pos μ ht x
  rw [Real.norm_of_nonneg (mul_nonneg hfx.le (pow_nonneg (div_nonneg (norm_nonneg _) hfx.le) p))]
  exact hdom_le ⟨le_rfl, le_rfl⟩ x

/-- Unconditional finiteness of all score moments `∫ x, f_t(x) * ‖D(log f_t)(x)‖^p dx` for every
probability measure `μ` on `E` and every `t > 0`. -/
theorem integrable_mul_norm_fderiv_log_pow_gaussianSmoothDensity (μ : Measure E)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) (p : ℕ) :
    Integrable (fun x : E ↦ gaussianSmoothDensity μ t x *
      ‖fderiv ℝ (fun y ↦ Real.log (gaussianSmoothDensity μ t y)) x‖ ^ p) volume := by
  have heq : (fun x : E ↦ gaussianSmoothDensity μ t x *
      ‖fderiv ℝ (fun y ↦ Real.log (gaussianSmoothDensity μ t y)) x‖ ^ p) =
      fun x : E ↦ gaussianSmoothDensity μ t x *
        (‖iteratedFDeriv ℝ 1 (gaussianSmoothDensity μ t) x‖ /
          gaussianSmoothDensity μ t x) ^ p := by
    funext x
    congr 2
    have hdiff : DifferentiableAt ℝ (gaussianSmoothDensity μ t) x :=
      ((contDiff_gaussianSmoothDensity μ ht (k := 1)).contDiffAt).differentiableAt (by decide)
    have hpos : 0 < gaussianSmoothDensity μ t x := gaussianSmoothDensity_pos μ ht x
    rw [((hdiff.hasFDerivAt).log hpos.ne').fderiv, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hpos, inv_mul_eq_div, norm_iteratedFDeriv_one]
  rw [heq]
  exact integrable_mul_norm_iteratedFDeriv_div_pow_gaussianSmoothDensity μ ht 1 p

/-- Weighted Laplacian representation of Fisher information along Gaussian smoothing:
`densityFisherInfo (gaussianSmoothDensity μ t) = -∫ x, f_t(x) * Δ (log f_t)(x)` for every
probability measure `μ` on `E` and `t > 0`. -/
theorem fisherInfo_gaussianSmoothDensity_eq_neg_integral_laplacian (μ : Measure E)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) :
    densityFisherInfo (gaussianSmoothDensity μ t) =
      -∫ x : E, gaussianSmoothDensity μ t x *
        Δ (fun y ↦ Real.log (gaussianSmoothDensity μ t y)) x := by
  set f := gaussianSmoothDensity μ t
  have hf_smooth : ContDiff ℝ 2 f := contDiff_gaussianSmoothDensity μ ht
  have hf_pos : ∀ x : E, 0 < f x := gaussianSmoothDensity_pos μ ht
  -- Step 1: Pointwise Laplacian chain-rule identity `f Δ(log f) = -f ‖D(log f)‖^2 + Δf`.
  have hpoint : ∀ x : E, f x * Δ (fun y ↦ Real.log (f y)) x =
      -(f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2) + Δ f x := by
    intro x
    have hcomp : (fun y : E ↦ Real.log (f y)) = Real.log ∘ f := rfl
    rw [hcomp, ContDiffAt.laplacian_comp (Real.contDiffAt_log.mpr (hf_pos x).ne')
      (hf_smooth.contDiffAt)]
    have hd1 : deriv Real.log (f x) = (f x)⁻¹ := Real.deriv_log (f x)
    have hd2 : deriv (deriv Real.log) (f x) = -((f x) ^ (-2 : ℤ)) := by
      have hev : deriv Real.log = fun u ↦ u⁻¹ := funext Real.deriv_log
      rw [hev, deriv_inv]
      simp [zpow_neg, sq]
    have hgrad_norm : ‖gradient f x‖ ^ 2 = ‖fderiv ℝ f x‖ ^ 2 := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    have hflog_norm : ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2 =
        (f x)⁻¹ ^ 2 * ‖fderiv ℝ f x‖ ^ 2 := by
      have hdiff : DifferentiableAt ℝ f x := hf_smooth.contDiffAt.differentiableAt (by decide)
      rw [((hdiff.hasFDerivAt).log (hf_pos x).ne').fderiv, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (hf_pos x), mul_pow]
    rw [hd1, hd2, hgrad_norm, ← hcomp, hflog_norm, zpow_neg, zpow_two]
    field_simp [(hf_pos x).ne']
  -- Step 2: Express `Δf` as a heat-kernel convolution and show `∫ Δf = 0` by Fubini.
  have hlap_eq : Δ f = fun x ↦ ∫ y : E, Δ (TauCeti.heatKernel (t / 2) : E → ℝ) (x - y) ∂μ :=
    funext (laplacian_gaussianSmoothDensity μ ht)
  have hprod_lap : Integrable (fun p : E × E ↦
      Δ (TauCeti.heatKernel (t / 2) : E → ℝ) (p.1 - p.2)) (volume.prod μ) := by
    have hcont : Continuous (fun p : E × E ↦
        Δ (TauCeti.heatKernel (t / 2) : E → ℝ) (p.1 - p.2)) :=
      ((TauCeti.contDiff_heatKernel (t / 2) (k := 2)).laplacian (m := 0) (by decide)
        |>.continuous).comp (continuous_fst.sub continuous_snd)
    obtain ⟨C₂, hC₂, hb₂⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le (E := E)
      (half_pos ht) 2
    let C_lap : ℝ := Module.finrank ℝ E * C₂
    refine Integrable.mono'
      ((integrable_prod_isotropicGaussianPDF μ (by positivity : 0 < 2 * t)).const_mul C_lap)
      hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have h1 := TauCeti.norm_laplacian_le (TauCeti.heatKernel (t / 2) : E → ℝ) (p.1 - p.2)
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
      LinearIsometryEquiv.norm_map] at h1
    have h2 := hb₂ (p.1 - p.2)
    rw [isotropicGaussianPDF_of_pos (by positivity : 0 < 2 * t), mul_div_cancel_left₀ t two_ne_zero]
    calc ‖Δ (TauCeti.heatKernel (t / 2) : E → ℝ) (p.1 - p.2)‖
        ≤ Module.finrank ℝ E * ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel (t / 2) : E → ℝ)
            (p.1 - p.2)‖ := h1
      _ ≤ Module.finrank ℝ E * (C₂ * TauCeti.heatKernel (2 * (t / 2)) (p.1 - p.2)) := by gcongr
      _ = C_lap * TauCeti.heatKernel t (p.1 - p.2) := by
          rw [mul_div_cancel₀ t two_ne_zero]; dsimp only [C_lap]; ring
  have hlap_int_zero : ∫ x : E, Δ f x = 0 := by
    rw [hlap_eq, integral_integral_swap hprod_lap]
    have hzero_slice : ∀ y : E,
        ∫ x : E, Δ (TauCeti.heatKernel (t / 2) : E → ℝ) (x - y) ∂volume = 0 := by
      intro y
      rw [integral_sub_right_eq_self (Δ (TauCeti.heatKernel (t / 2) : E → ℝ)) y]
      have htrace : (Δ (TauCeti.heatKernel (t / 2) : E → ℝ)) =
          fun z ↦ (∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
            ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i])
              (iteratedFDeriv ℝ 2 (TauCeti.heatKernel (t / 2) : E → ℝ) z) :=
        funext (TauCeti.laplacian_eq_traceL_iteratedFDeriv _)
      rw [htrace, ContinuousLinearMap.integral_comp_comm _
        (TauCeti.integrable_iteratedFDeriv_heatKernel (half_pos ht) 2),
        TauCeti.integral_iteratedFDeriv_heatKernel_eq_zero (half_pos ht) two_ne_zero, map_zero]
    simp_rw [hzero_slice, integral_zero]
  have hint_score : Integrable (fun x : E ↦ -(f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2))
      volume :=
    (integrable_mul_norm_fderiv_log_pow_gaussianSmoothDensity μ ht 2).neg
  have hint_lap : Integrable (Δ f) volume := by
    rw [hlap_eq]
    exact hprod_lap.integral_prod_left
  simp_rw [hpoint]
  rw [integral_add hint_score hint_lap, hlap_int_zero, add_zero, integral_neg, neg_neg]
  rfl

/-- Concrete witness: Gaussian smoothing of the Dirac measure at `0` recovers
`isotropicGaussianPDF t`. -/
theorem gaussianSmoothDensity_dirac_zero (t : ℝ) :
    gaussianSmoothDensity (Measure.dirac (0 : E)) t = isotropicGaussianPDF t := by
  funext x
  by_cases ht : 0 < t
  · rw [gaussianSmoothDensity_apply _ ht, integral_dirac, sub_zero]
  · rw [gaussianSmoothDensity_of_nonpos _ (le_of_not_gt ht),
      isotropicGaussianPDF_of_nonpos (le_of_not_gt ht)]

/-- Concrete witness on `ℝ²`:
`densityFisherInfo (gaussianSmoothDensity (Measure.dirac 0) t) = 2 / t` for every `t > 0`. -/
theorem densityFisherInfo_gaussianSmoothDensity_dirac_zero {t : ℝ} (ht : 0 < t) :
    densityFisherInfo
      (gaussianSmoothDensity (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) t) = 2 / t := by
  rw [gaussianSmoothDensity_dirac_zero, fisherInfo_isotropicGaussianPDF ht]
  simp

end GaussianSmoothingAnalytic

end InformationTheory
