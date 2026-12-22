/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.TiltMoments
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.MeasureTheory.Measure.Tilted

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multivariate Ornstein--Uhlenbeck Smoothing and Reverse Conditional Laws

This module develops the forward Ornstein--Uhlenbeck (OU) smoothing channel
`U = √(1 - σ ^ 2) • X + σ • Z` on a finite-dimensional real inner product space `E`, with
independent standard Gaussian noise `Z ~ stdGaussian E` and `X ~ P`:

- `PaperLib.ProbabilityTheory.ouPerturb`: the affine noise map `(x, z) ↦ √(1 - σ ^ 2) • x + σ • z`.
- `PaperLib.ProbabilityTheory.ouKernelPDF`: the isotropic Gaussian transition density `κ_σ(u, x)`
  for `0 < σ` (vanishing for `σ ≤ 0`).
- `PaperLib.ProbabilityTheory.ouLaw`: the smoothed marginal law `(P.prod (stdGaussian E)).map
  (ouPerturb σ)`.
- `PaperLib.ProbabilityTheory.ouSmoothedPDF`: the continuous, everywhere strictly positive,
  unit-integral Lebesgue density `q_P(u, σ) = ∫ x, κ_σ(u, x) ∂P` of `ouLaw P σ` for `0 < σ`.
- `PaperLib.ProbabilityTheory.ouReverseKernel`: the reverse Markov kernel matching `Kernel.id` at `σ
  = 0` and `expQuadLinearTilt P ((√(1 - σ ^ 2) / σ ^ 2) • u) ((1 - σ ^ 2) / σ ^ 2)` for `0 < σ ∧ σ ≤
  1`.
- `PaperLib.ProbabilityTheory.compProd_ouLaw_ouReverseKernel_eq` and
`PaperLib.ProbabilityTheory.condDistrib_fst_ouPerturb_ae_eq`: joint disintegration and `condDistrib`
identification `condDistrib Prod.fst (ouPerturb σ) (P.prod (stdGaussian E)) =ᵐ[ouLaw P σ]
ouReverseKernel P σ` for `0 ≤ σ ∧ σ ≤ 1`.

## Main declarations

- `PaperLib.ProbabilityTheory.ouPerturb`, `PaperLib.ProbabilityTheory.ouKernelPDF`,
  `PaperLib.ProbabilityTheory.ouKernelPDF_eq_mul_expQuadLinearWeight`.
- `PaperLib.ProbabilityTheory.ouLaw`, `PaperLib.ProbabilityTheory.ouSmoothedPDF`,
`PaperLib.ProbabilityTheory.map_add_smul_stdGaussian`,
`PaperLib.ProbabilityTheory.ouLaw_eq_withDensity`, `PaperLib.ProbabilityTheory.hasPDF_ouLaw`,
`PaperLib.ProbabilityTheory.pdf_ouLaw`, `PaperLib.ProbabilityTheory.integral_ouSmoothedPDF_eq_one`.
- `PaperLib.ProbabilityTheory.ouReverseKernel`,
  `PaperLib.ProbabilityTheory.isMarkovKernel_ouReverseKernel`,
  `PaperLib.ProbabilityTheory.ouReverseKernel_eq_withDensity`,
  `PaperLib.ProbabilityTheory.integral_ouReverseKernel_eq_div`,
  `PaperLib.ProbabilityTheory.compProd_ouLaw_ouReverseKernel_eq`,
  `PaperLib.ProbabilityTheory.condDistrib_fst_ouPerturb_ae_eq`.

## References

* Curtis McDonald, *Technical Note on Relating Scores of Tilted Distributions*, arXiv:2604.27196
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

section PerturbAndKernelPDF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Forward Ornstein--Uhlenbeck perturbation map `(x, z) ↦ √(1 - σ ^ 2) • x + σ • z`. -/
def ouPerturb (σ : ℝ) (p : E × E) : E :=
  √(1 - σ ^ 2) • p.1 + σ • p.2

/-- Defining formula for `PaperLib.ProbabilityTheory.ouPerturb`. -/
theorem ouPerturb_def (σ : ℝ) (p : E × E) :
    ouPerturb σ p = √(1 - σ ^ 2) • p.1 + σ • p.2 := by rfl

/-- At `σ = 0`, `PaperLib.ProbabilityTheory.ouPerturb 0` reduces to the first projection. -/
@[simp]
theorem ouPerturb_zero (p : E × E) : ouPerturb 0 p = p.1 := by
  simp [ouPerturb]

/-- At `σ = 1`, `PaperLib.ProbabilityTheory.ouPerturb 1` reduces to the second projection. -/
@[simp]
theorem ouPerturb_one (p : E × E) : ouPerturb 1 p = p.2 := by
  simp [ouPerturb]

/-- Joint continuity of `PaperLib.ProbabilityTheory.ouPerturb σ` in `(x, z)`. -/
@[fun_prop]
theorem continuous_ouPerturb (σ : ℝ) : Continuous (ouPerturb (E := E) σ) := by
  unfold ouPerturb
  fun_prop

/-- Isotropic Gaussian transition density `(2 * π * σ ^ 2) ^ (-d / 2) *
exp (-‖u - √(1 - σ ^ 2) • x‖ ^ 2 / (2 * σ ^ 2))` for `0 < σ` and `0` for `σ ≤ 0`. -/
def ouKernelPDF (σ : ℝ) (u x : E) : ℝ :=
  if 0 < σ then
    (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      exp (-‖u - √(1 - σ ^ 2) • x‖ ^ 2 / (2 * σ ^ 2))
  else 0

/-- Defining formula for `PaperLib.ProbabilityTheory.ouKernelPDF`. -/
theorem ouKernelPDF_def (σ : ℝ) (u x : E) :
    ouKernelPDF σ u x =
      if 0 < σ then
        (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          exp (-‖u - √(1 - σ ^ 2) • x‖ ^ 2 / (2 * σ ^ 2))
      else 0 := by rfl

/-- Explicit Gaussian density formula for `PaperLib.ProbabilityTheory.ouKernelPDF` when `0 < σ`. -/
theorem ouKernelPDF_of_pos {σ : ℝ} (hσ : 0 < σ) (u x : E) :
    ouKernelPDF σ u x =
      (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        exp (-‖u - √(1 - σ ^ 2) • x‖ ^ 2 / (2 * σ ^ 2)) := by
  simp [ouKernelPDF_def, hσ]

/-- Vanishing of `PaperLib.ProbabilityTheory.ouKernelPDF` when `σ ≤ 0`. -/
@[simp]
theorem ouKernelPDF_of_nonpos {σ : ℝ} (hσ : σ ≤ 0) (u x : E) :
    ouKernelPDF σ u x = 0 := by
  simp [ouKernelPDF_def, hσ]

/-- At `σ = 1`, `PaperLib.ProbabilityTheory.ouKernelPDF` reduces to the standard Gaussian density in
`u`. -/
@[simp]
theorem ouKernelPDF_sigma_one (u x : E) :
    ouKernelPDF 1 u x =
      (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖u‖ ^ 2 / 2) := by
  simp [ouKernelPDF]

/-- Strict positivity of `PaperLib.ProbabilityTheory.ouKernelPDF` for `0 < σ`. -/
theorem ouKernelPDF_pos {σ : ℝ} (hσ : 0 < σ) (u x : E) : 0 < ouKernelPDF σ u x := by
  rw [ouKernelPDF_of_pos hσ]
  positivity

/-- Nonnegativity of `PaperLib.ProbabilityTheory.ouKernelPDF` for all `σ : ℝ`. -/
theorem ouKernelPDF_nonneg (σ : ℝ) (u x : E) : 0 ≤ ouKernelPDF σ u x := by
  rcases le_or_gt σ 0 with hσ | hσ
  · rw [ouKernelPDF_of_nonpos hσ]
  · exact (ouKernelPDF_pos hσ u x).le

/-- Uniform upper bound `ouKernelPDF σ u x ≤ (2 * π * σ ^ 2) ^ (-d / 2)` for `0 < σ`. -/
theorem ouKernelPDF_le {σ : ℝ} (hσ : 0 < σ) (u x : E) :
    ouKernelPDF σ u x ≤ (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  rw [ouKernelPDF_of_pos hσ]
  have hexp : exp (-‖u - √(1 - σ ^ 2) • x‖ ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
    rw [exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  exact mul_le_of_le_one_right (by positivity) hexp

/-- Joint continuity of `(u, x) ↦ ouKernelPDF σ u x`. -/
@[fun_prop]
theorem continuous_ouKernelPDF_uncurry (σ : ℝ) :
    Continuous (fun p : E × E ↦ ouKernelPDF σ p.1 p.2) := by
  by_cases hσ : 0 < σ
  · simp_rw [ouKernelPDF_of_pos hσ]
    fun_prop
  · simp_rw [ouKernelPDF_of_nonpos (le_of_not_gt hσ)]
    exact continuous_const

/-- Continuity of `u ↦ ouKernelPDF σ u x`. -/
@[fun_prop]
theorem continuous_ouKernelPDF_left (σ : ℝ) (x : E) :
    Continuous (fun u : E ↦ ouKernelPDF σ u x) :=
  (continuous_ouKernelPDF_uncurry σ).comp (continuous_id.prodMk continuous_const)

/-- Continuity of `x ↦ ouKernelPDF σ u x`. -/
@[fun_prop]
theorem continuous_ouKernelPDF_right (σ : ℝ) (u : E) :
    Continuous (fun x : E ↦ ouKernelPDF σ u x) :=
  (continuous_ouKernelPDF_uncurry σ).comp (continuous_const.prodMk continuous_id)

/-- Exponential factorization of `PaperLib.ProbabilityTheory.ouKernelPDF` into an `x`-independent
factor and `exp (expQuadLinearWeight ((√(1 - σ ^ 2) / σ ^ 2) • u) ((1 - σ ^ 2) / σ ^ 2) x)` for `0 <
σ ≤ 1`. -/
theorem ouKernelPDF_eq_mul_expQuadLinearWeight {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u x : E) :
    ouKernelPDF σ u x =
      (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) *
        exp (expQuadLinearWeight ((√(1 - σ ^ 2) / σ ^ 2) • u) ((1 - σ ^ 2) / σ ^ 2) x) := by
  have h1s : 0 ≤ 1 - σ ^ 2 := by nlinarith
  have hsq : √(1 - σ ^ 2) ^ 2 = 1 - σ ^ 2 := sq_sqrt h1s
  have hnorm : ‖u - √(1 - σ ^ 2) • x‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * √(1 - σ ^ 2) * ⟪u, x⟫ + (1 - σ ^ 2) * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (sqrt_nonneg _), mul_pow, hsq,
      real_inner_smul_right]
    ring
  have hexp :
      -‖u - √(1 - σ ^ 2) • x‖ ^ 2 / (2 * σ ^ 2) =
        -‖u‖ ^ 2 / (2 * σ ^ 2) +
          expQuadLinearWeight ((√(1 - σ ^ 2) / σ ^ 2) • u) ((1 - σ ^ 2) / σ ^ 2) x := by
    rw [expQuadLinearWeight_def, real_inner_smul_left, hnorm]
    field_simp [hσ₀.ne']
    ring
  rw [ouKernelPDF_of_pos hσ₀, hexp, exp_add]
  ring

end PerturbAndKernelPDF

section SmoothedPDF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Joint measurability of `PaperLib.ProbabilityTheory.ouPerturb σ`. -/
@[fun_prop]
theorem measurable_ouPerturb [BorelSpace E] [SecondCountableTopology E] (σ : ℝ) :
    Measurable (ouPerturb (E := E) σ) :=
  (continuous_ouPerturb σ).measurable

/-- Joint measurability of `(u, x) ↦ ouKernelPDF σ u x`. -/
@[fun_prop]
theorem measurable_ouKernelPDF_uncurry [BorelSpace E] [SecondCountableTopology E]
    (σ : ℝ) :
    Measurable (fun p : E × E ↦ ouKernelPDF σ p.1 p.2) :=
  (continuous_ouKernelPDF_uncurry σ).measurable

/-- Ornstein--Uhlenbeck smoothed density `u ↦ ∫ x, ouKernelPDF σ u x ∂P`. -/
def ouSmoothedPDF (P : Measure E) (σ : ℝ) (u : E) : ℝ :=
  ∫ x, ouKernelPDF σ u x ∂P

/-- Defining formula for `PaperLib.ProbabilityTheory.ouSmoothedPDF`. -/
theorem ouSmoothedPDF_def (P : Measure E) (σ : ℝ) (u : E) :
    ouSmoothedPDF P σ u = ∫ x, ouKernelPDF σ u x ∂P := by rfl

/-- Vanishing of `PaperLib.ProbabilityTheory.ouSmoothedPDF` when `σ ≤ 0`. -/
@[simp]
theorem ouSmoothedPDF_of_nonpos (P : Measure E) {σ : ℝ} (hσ : σ ≤ 0) (u : E) :
    ouSmoothedPDF P σ u = 0 := by
  simp [ouSmoothedPDF_def, ouKernelPDF_of_nonpos hσ]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.ouSmoothedPDF` everywhere. -/
theorem ouSmoothedPDF_nonneg (P : Measure E) (σ : ℝ) (u : E) :
    0 ≤ ouSmoothedPDF P σ u := by
  rw [ouSmoothedPDF_def]
  exact integral_nonneg fun x ↦ ouKernelPDF_nonneg σ u x

/-- At `σ = 1`, `PaperLib.ProbabilityTheory.ouSmoothedPDF P 1 u` is the standard Gaussian density
for any probability measure `P`. -/
@[simp]
theorem ouSmoothedPDF_sigma_one (P : Measure E) [IsProbabilityMeasure P] (u : E) :
    ouSmoothedPDF P 1 u =
      (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖u‖ ^ 2 / 2) := by
  simp [ouSmoothedPDF_def]

/-- Factorization of `PaperLib.ProbabilityTheory.ouSmoothedPDF` in terms of `expQuadPartition` for
`0 < σ ≤ 1`. -/
theorem ouSmoothedPDF_eq_mul_expQuadPartition (P : Measure E) {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    ouSmoothedPDF P σ u =
      (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) *
        expQuadPartition P ((√(1 - σ ^ 2) / σ ^ 2) • u) ((1 - σ ^ 2) / σ ^ 2) := by
  rw [ouSmoothedPDF_def, expQuadPartition_def]
  simp_rw [ouKernelPDF_eq_mul_expQuadLinearWeight hσ₀ hσ₁ u, integral_const_mul]

section

variable [OpensMeasurableSpace E]

/-- Integrability of `x ↦ ouKernelPDF σ u x` against any finite Borel measure `P` for
`0 < σ`. -/
theorem integrable_ouKernelPDF (P : Measure E) [IsFiniteMeasure P] {σ : ℝ} (hσ : 0 < σ)
    (u : E) : Integrable (fun x ↦ ouKernelPDF σ u x) P := by
  let c : ℝ := (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  refine (integrable_const c).mono'
    (continuous_ouKernelPDF_right σ u).measurable.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (ouKernelPDF_nonneg σ u x)]
  exact ouKernelPDF_le hσ u x

/-- Strict positivity of `PaperLib.ProbabilityTheory.ouSmoothedPDF` for `0 < σ` under any finite
nonzero measure `P`. -/
theorem ouSmoothedPDF_pos (P : Measure E) [IsFiniteMeasure P] [NeZero P] {σ : ℝ} (hσ : 0 < σ)
    (u : E) : 0 < ouSmoothedPDF P σ u := by
  rw [ouSmoothedPDF_def]
  let c : ℝ := (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let g : E → ℝ := fun x ↦ -‖u - √(1 - σ ^ 2) • x‖ ^ 2 / (2 * σ ^ 2)
  have hc : 0 < c := by positivity
  have hint : Integrable (fun x ↦ exp (g x)) P := by
    have hcont : Continuous (fun x ↦ exp (g x)) := by unfold g; fun_prop
    refine (integrable_const (1 : ℝ)).mono' hcont.measurable.aestronglyMeasurable ?_
    refine ae_of_all P fun x ↦ ?_
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hkern : (fun x ↦ ouKernelPDF σ u x) = fun x ↦ c * exp (g x) := by
    ext x
    exact ouKernelPDF_of_pos hσ u x
  rw [hkern, integral_const_mul]
  exact mul_pos hc (MeasureTheory.integral_exp_pos hint)

/-- Uniform upper bound `ouSmoothedPDF P σ u ≤ (2 * π * σ ^ 2) ^ (-d / 2)` for `0 < σ` and any
probability measure `P`. -/
theorem ouSmoothedPDF_le (P : Measure E) [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ)
    (u : E) :
    ouSmoothedPDF P σ u ≤ (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  let c : ℝ := (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hint := integrable_ouKernelPDF P hσ u
  rw [ouSmoothedPDF_def]
  calc ∫ x, ouKernelPDF σ u x ∂P ≤ ∫ _x, c ∂P :=
        integral_mono hint (integrable_const c) fun x ↦ ouKernelPDF_le hσ u x
    _ = c := by simp

/-- Continuity of `PaperLib.ProbabilityTheory.ouSmoothedPDF P σ` for any finite measure `P`. -/
@[fun_prop]
theorem continuous_ouSmoothedPDF (P : Measure E) [IsFiniteMeasure P] (σ : ℝ) :
    Continuous (ouSmoothedPDF P σ) := by
  by_cases hσ : 0 < σ
  · let c : ℝ := (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    change Continuous (fun u ↦ ∫ x, ouKernelPDF σ u x ∂P)
    refine continuous_of_dominated (F := fun u x ↦ ouKernelPDF σ u x) (bound := fun _ ↦ c)
      (fun u ↦ (continuous_ouKernelPDF_right σ u).measurable.aestronglyMeasurable)
      (fun u ↦ ae_of_all P fun x ↦ ?_) (integrable_const c)
      (ae_of_all P fun x ↦ continuous_ouKernelPDF_left σ x)
    rw [Real.norm_of_nonneg (ouKernelPDF_nonneg σ u x)]
    exact ouKernelPDF_le hσ u x
  · have hzero : ouSmoothedPDF P σ = fun _ ↦ 0 :=
      funext (ouSmoothedPDF_of_nonpos P (le_of_not_gt hσ))
    rw [hzero]
    exact continuous_const

/-- Measurability of `PaperLib.ProbabilityTheory.ouSmoothedPDF P σ` for any finite measure `P`. -/
@[fun_prop]
theorem measurable_ouSmoothedPDF (P : Measure E) [IsFiniteMeasure P] (σ : ℝ) :
    Measurable (ouSmoothedPDF P σ) :=
  (continuous_ouSmoothedPDF P σ).measurable

end

end SmoothedPDF

section OUMarginalLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Forward Ornstein--Uhlenbeck marginal law `(P.prod (stdGaussian E)).map (ouPerturb σ)`. -/
def ouLaw (P : Measure E) (σ : ℝ) : Measure E :=
  (P.prod (stdGaussian E)).map (ouPerturb σ)

/-- Defining formula for `PaperLib.ProbabilityTheory.ouLaw`. -/
theorem ouLaw_def (P : Measure E) (σ : ℝ) :
    ouLaw P σ = (P.prod (stdGaussian E)).map (ouPerturb σ) := by rfl

/-- The forward Ornstein--Uhlenbeck marginal law `ouLaw P σ` is a probability measure whenever `P`
is a probability measure. -/
instance isProbabilityMeasure_ouLaw (P : Measure E) [IsProbabilityMeasure P] (σ : ℝ) :
    IsProbabilityMeasure (ouLaw P σ) := by
  rw [ouLaw_def]
  infer_instance

/-- At `σ = 0`, `PaperLib.ProbabilityTheory.ouLaw P 0` recovers `P`. -/
@[simp]
theorem ouLaw_zero (P : Measure E) : ouLaw P 0 = P := by
  have hfun : (ouPerturb (E := E) 0) = Prod.fst := funext ouPerturb_zero
  rw [ouLaw_def, hfun, Measure.map_fst_prod, measure_univ, one_smul]

/-- At `σ = 1`, `PaperLib.ProbabilityTheory.ouLaw P 1` equals `stdGaussian E` for any probability
measure `P`. -/
@[simp]
theorem ouLaw_one (P : Measure E) [IsProbabilityMeasure P] : ouLaw P 1 = stdGaussian E := by
  have hfun : (ouPerturb (E := E) 1) = Prod.snd := funext ouPerturb_one
  rw [ouLaw_def, hfun, Measure.map_snd_prod, measure_univ, one_smul]

end OUMarginalLaw

section SmoothedLawAndKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Affine pushforward of `stdGaussian E` under `z ↦ c + σ • z` for `0 < σ` has the
isotropic Gaussian density of scale `σ` centered at `c`. -/
theorem map_add_smul_stdGaussian {σ : ℝ} (hσ : 0 < σ) (c : E) :
    (stdGaussian E).map (fun z ↦ c + σ • z) =
      volume.withDensity fun u ↦
        ENNReal.ofReal ((2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          exp (-‖u - c‖ ^ 2 / (2 * σ ^ 2))) := by
  let d : ℕ := Module.finrank ℝ E
  let g : E → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * exp (-‖z‖ ^ 2 / 2))
  have hcomp : (fun z : E ↦ c + σ • z) = (fun y : E ↦ c + y) ∘ (fun z : E ↦ σ • z) := by rfl
  have hsmul : ((volume : Measure E).withDensity g).map (fun z : E ↦ σ • z) =
      (volume : Measure E).withDensity fun y ↦
        ENNReal.ofReal |(σ ^ d)⁻¹| * g (σ⁻¹ • y) := by
    let e := (Homeomorph.smulOfNeZero (α := E) σ hσ.ne').toMeasurableEquiv
    have he : (e : E → E) = fun z ↦ σ • z := by rfl
    have he_symm : (e.symm : E → E) = fun y ↦ σ⁻¹ • y := by
      ext y
      simp [e]
    rw [← he, MeasurableEquiv.map_withDensity, he, he_symm,
      Measure.map_addHaar_smul (volume : Measure E) hσ.ne', withDensity_smul_measure,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    rfl
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
  change ((volume : Measure E).withDensity g).map (fun z ↦ c + σ • z) = _
  rw [hcomp, ← Measure.map_map (measurable_const_add c) (measurable_const_smul σ), hsmul]
  rw [← MeasurableEquiv.coe_addLeft c, MeasurableEquiv.map_withDensity]
  simp only [MeasurableEquiv.coe_addLeft, MeasurableEquiv.symm_addLeft, map_add_left_eq_self]
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only [g]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), neg_add_eq_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hσ), abs_of_pos (inv_pos.mpr (pow_pos hσ d))]
  congr 1
  have hpow : (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) =
      (2 * π) ^ (-(d : ℝ) / 2) * (σ ^ d)⁻¹ := by
    have h2 : -(d : ℝ) = (2 : ℕ) * (-(d : ℝ) / 2) := by ring
    rw [mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast σ 2,
      ← Real.rpow_mul hσ.le, ← h2, Real.rpow_neg hσ.le, Real.rpow_natCast]
  have hnorm_sq : -(σ⁻¹ * ‖u - c‖) ^ 2 / 2 = -‖u - c‖ ^ 2 / (2 * σ ^ 2) := by
    field_simp [hσ.ne']
  rw [hpow, hnorm_sq]
  ring

/-- Marginal Ornstein--Uhlenbeck law `ouLaw P σ` has Lebesgue density `ouSmoothedPDF P σ` for
any probability measure `P` and `0 < σ`. -/
theorem ouLaw_eq_withDensity (P : Measure E) [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) :
    ouLaw P σ = volume.withDensity fun u ↦ ENNReal.ofReal (ouSmoothedPDF P σ u) := by
  have hm_kern : Measurable (fun q : E × E ↦ ENNReal.ofReal (ouKernelPDF σ q.1 q.2)) :=
    (measurable_ouKernelPDF_uncurry σ).ennreal_ofReal
  refine Measure.ext fun A hA ↦ ?_
  rw [ouLaw_def, Measure.map_apply (measurable_ouPerturb σ) hA,
    Measure.prod_apply ((measurable_ouPerturb σ) hA),
    withDensity_apply _ hA, ← lintegral_indicator hA]
  have hinner : (fun x : E ↦
      (stdGaussian E) (Prod.mk x ⁻¹' (ouPerturb σ ⁻¹' A))) =
      fun x : E ↦ ∫⁻ u in A, ENNReal.ofReal (ouKernelPDF σ u x) ∂volume := by
    ext x
    have hpre : Prod.mk x ⁻¹' (ouPerturb σ ⁻¹' A) =
        (fun z : E ↦ √(1 - σ ^ 2) • x + σ • z) ⁻¹' A := by
      ext z
      simp [ouPerturb_def]
    rw [hpre, ← Measure.map_apply (by fun_prop) hA,
      map_add_smul_stdGaussian hσ (√(1 - σ ^ 2) • x), withDensity_apply _ hA]
    refine setLIntegral_congr_fun hA fun u _ ↦ ?_
    rw [ouKernelPDF_of_pos hσ]
  rw [hinner]
  simp_rw [← lintegral_indicator hA]
  have hswap :
      (∫⁻ x, ∫⁻ u, A.indicator (fun u ↦ ENNReal.ofReal (ouKernelPDF σ u x)) u ∂volume ∂P) =
        ∫⁻ u, ∫⁻ x, A.indicator (fun u ↦ ENNReal.ofReal (ouKernelPDF σ u x)) u ∂P ∂volume := by
    have hfun : (fun p : E × E ↦
        A.indicator (fun u ↦ ENNReal.ofReal (ouKernelPDF σ u p.1)) p.2) =
        (Set.univ ×ˢ A).indicator
          (fun p : E × E ↦ ENNReal.ofReal (ouKernelPDF σ p.2 p.1)) := by
      ext ⟨x, u⟩
      by_cases hu : u ∈ A <;> simp [hu]
    have hm_curried : Measurable (Function.uncurry fun x u ↦
        A.indicator (fun u ↦ ENNReal.ofReal (ouKernelPDF σ u x)) u) := by
      rw [show (Function.uncurry fun x u ↦
            A.indicator (fun u ↦ ENNReal.ofReal (ouKernelPDF σ u x)) u) =
          (Set.univ ×ˢ A).indicator
            (fun p : E × E ↦ ENNReal.ofReal (ouKernelPDF σ p.2 p.1)) from hfun]
      exact (hm_kern.comp measurable_swap).indicator (MeasurableSet.univ.prod hA)
    exact lintegral_lintegral_swap hm_curried.aemeasurable
  rw [hswap]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ A
  · simp only [Set.indicator_of_mem hu]
    have hint := integrable_ouKernelPDF P hσ u
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all P fun x ↦ ouKernelPDF_nonneg σ u x), ouSmoothedPDF_def]
  · simp [Set.indicator_of_notMem hu]

/-- Existence of a Lebesgue PDF for the identity under `ouLaw P σ` for any probability measure
`P` and `0 < σ`. -/
theorem hasPDF_ouLaw (P : Measure E) [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) :
    HasPDF (id : E → E) (ouLaw P σ) volume :=
  hasPDF_of_map_eq_withDensity measurable_id.aemeasurable
    (fun u ↦ ENNReal.ofReal (ouSmoothedPDF P σ u))
    (measurable_ouSmoothedPDF P σ).ennreal_ofReal.aemeasurable
    (by simpa [Measure.map_id] using ouLaw_eq_withDensity P hσ)

/-- Identification of `pdf id (ouLaw P σ) volume` with `ENNReal.ofReal ∘ ouSmoothedPDF P σ` for
any probability measure `P` and `0 < σ`. -/
theorem pdf_ouLaw (P : Measure E) [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) :
    pdf (id : E → E) (ouLaw P σ) volume =ᵐ[volume]
      fun u ↦ ENNReal.ofReal (ouSmoothedPDF P σ u) := by
  have := hasPDF_ouLaw P hσ
  exact (pdf.eq_of_map_eq_withDensity' (fun u ↦ ENNReal.ofReal (ouSmoothedPDF P σ u))
    (measurable_ouSmoothedPDF P σ).ennreal_ofReal.aemeasurable).mp
    (by simpa [Measure.map_id] using ouLaw_eq_withDensity P hσ)

/-- Lebesgue integrability of `ouSmoothedPDF P σ` for any probability measure `P` and `0 < σ`. -/
theorem integrable_ouSmoothedPDF (P : Measure E) [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) :
    Integrable (ouSmoothedPDF P σ) volume :=
  TauCeti.MeasureTheory.integrable_of_eq_withDensity (ouLaw_eq_withDensity P hσ)
    (measurable_ouSmoothedPDF P σ).aemeasurable (ae_of_all _ (ouSmoothedPDF_nonneg P σ))

/-- Total integral normalization `∫ u, ouSmoothedPDF P σ u = 1` for any probability measure `P`
and `0 < σ`. -/
theorem integral_ouSmoothedPDF_eq_one (P : Measure E) [IsProbabilityMeasure P] {σ : ℝ}
    (hσ : 0 < σ) : ∫ u, ouSmoothedPDF P σ u = 1 := by
  have h := TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_ouSmoothedPDF P σ).aemeasurable
    (ae_of_all (volume : Measure E) (ouSmoothedPDF_nonneg P σ)) (fun _ : E ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, ← ouLaw_eq_withDensity P hσ, integral_const,
    probReal_univ] at h
  exact h.symm

/-- Reverse Markov kernel for the Ornstein--Uhlenbeck channel: `Kernel.id` off `(0, 1]` and
`expQuadLinearTilt P ((√(1 - σ ^ 2) / σ ^ 2) • u) ((1 - σ ^ 2) / σ ^ 2)` for `0 < σ ≤ 1`. -/
def ouReverseKernel (P : Measure E) (σ : ℝ) : Kernel E E :=
  if 0 < σ ∧ σ ≤ 1 then
    ⟨fun u ↦ expQuadLinearTilt P ((√(1 - σ ^ 2) / σ ^ 2) • u) ((1 - σ ^ 2) / σ ^ 2), by
      have hmeas : Measurable (fun u : E ↦
          P.tilted (expQuadLinearWeight ((√(1 - σ ^ 2) / σ ^ 2) • u)
            ((1 - σ ^ 2) / σ ^ 2))) :=
        Measure.measurable_tilted P (f := fun u x ↦
            expQuadLinearWeight ((√(1 - σ ^ 2) / σ ^ 2) • u) ((1 - σ ^ 2) / σ ^ 2) x) <| by
          have hcont : Continuous (fun q : E × E ↦
              expQuadLinearWeight ((√(1 - σ ^ 2) / σ ^ 2) • q.1) ((1 - σ ^ 2) / σ ^ 2) q.2) := by
            simp_rw [expQuadLinearWeight_def]
            fun_prop
          exact hcont.measurable
      simpa only [expQuadLinearTilt_def] using hmeas⟩
  else Kernel.id

/-- Defining formula for `PaperLib.ProbabilityTheory.ouReverseKernel`. -/
theorem ouReverseKernel_def (P : Measure E) (σ : ℝ) :
    ouReverseKernel P σ =
      if 0 < σ ∧ σ ≤ 1 then
        ⟨fun u ↦ expQuadLinearTilt P ((√(1 - σ ^ 2) / σ ^ 2) • u) ((1 - σ ^ 2) / σ ^ 2), by
          have hmeas : Measurable (fun u : E ↦
              P.tilted (expQuadLinearWeight ((√(1 - σ ^ 2) / σ ^ 2) • u)
                ((1 - σ ^ 2) / σ ^ 2))) :=
            Measure.measurable_tilted P (f := fun u x ↦
                expQuadLinearWeight ((√(1 - σ ^ 2) / σ ^ 2) • u) ((1 - σ ^ 2) / σ ^ 2) x) <| by
              have hcont : Continuous (fun q : E × E ↦
                  expQuadLinearWeight ((√(1 - σ ^ 2) / σ ^ 2) • q.1)
                    ((1 - σ ^ 2) / σ ^ 2) q.2) := by
                simp_rw [expQuadLinearWeight_def]
                fun_prop
              exact hcont.measurable
          simpa only [expQuadLinearTilt_def] using hmeas⟩
      else Kernel.id := by rfl

/-- At `σ = 0`, `PaperLib.ProbabilityTheory.ouReverseKernel P 0` is the deterministic identity
kernel. -/
@[simp]
theorem ouReverseKernel_zero (P : Measure E) : ouReverseKernel P 0 = Kernel.id := by
  simp [ouReverseKernel_def]

/-- Evaluation of `PaperLib.ProbabilityTheory.ouReverseKernel P σ u` for `0 < σ ≤ 1`. -/
theorem ouReverseKernel_apply_of_mem_Ioc (P : Measure E) {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    ouReverseKernel P σ u =
      expQuadLinearTilt P ((√(1 - σ ^ 2) / σ ^ 2) • u) ((1 - σ ^ 2) / σ ^ 2) := by
  simp [ouReverseKernel_def, hσ₀, hσ₁]

/-- At `σ = 1`, `PaperLib.ProbabilityTheory.ouReverseKernel P 1 u` equals `P` for every probability
measure `P` and every `u : E`. -/
@[simp]
theorem ouReverseKernel_sigma_one (P : Measure E) [IsProbabilityMeasure P] (u : E) :
    ouReverseKernel P 1 u = P := by
  rw [ouReverseKernel_apply_of_mem_Ioc P zero_lt_one le_rfl u]
  simp

/-- `PaperLib.ProbabilityTheory.ouReverseKernel P σ` is a Markov kernel whenever `P` is a
probability measure. -/
instance isMarkovKernel_ouReverseKernel (P : Measure E) [IsProbabilityMeasure P] (σ : ℝ) :
    IsMarkovKernel (ouReverseKernel P σ) := by
  by_cases hσ : 0 < σ ∧ σ ≤ 1
  · refine ⟨fun u ↦ ?_⟩
    rw [ouReverseKernel_apply_of_mem_Ioc P hσ.1 hσ.2 u]
    rcases hσ.2.eq_or_lt with rfl | hlt
    · have h0 :
          expQuadLinearTilt P ((√(1 - (1 : ℝ) ^ 2) / (1 : ℝ) ^ 2) • u)
            ((1 - (1 : ℝ) ^ 2) / (1 : ℝ) ^ 2) = P := by
        simp
      rw [h0]
      infer_instance
    · have hs : 0 < (1 - σ ^ 2) / σ ^ 2 := by
        have h1 : 0 < 1 - σ ^ 2 := by nlinarith
        exact div_pos h1 (sq_pos_of_pos hσ.1)
      exact isProbabilityMeasure_expQuadLinearTilt P _ hs
  · have hker : ouReverseKernel P σ = Kernel.id := by simp [ouReverseKernel_def, hσ]
    rw [hker]
    infer_instance

/-- Radon--Nikodym density representation of `ouReverseKernel P σ u` with respect to `P` for
`0 < σ ≤ 1`. -/
theorem ouReverseKernel_eq_withDensity (P : Measure E) {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1)
    (u : E) :
    ouReverseKernel P σ u =
      P.withDensity fun x ↦ ENNReal.ofReal (ouKernelPDF σ u x / ouSmoothedPDF P σ u) := by
  rw [ouReverseKernel_apply_of_mem_Ioc P hσ₀ hσ₁ u, expQuadLinearTilt_def, Measure.tilted]
  refine withDensity_congr_ae (ae_of_all P fun x ↦ ?_)
  let a : ℝ := (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖u‖ ^ 2 / (2 * σ ^ 2))
  have ha_ne : a ≠ 0 := by positivity
  have hnum := ouKernelPDF_eq_mul_expQuadLinearWeight hσ₀ hσ₁ u x
  have hden := ouSmoothedPDF_eq_mul_expQuadPartition P hσ₀ hσ₁ u
  rw [expQuadPartition_def] at hden
  change ENNReal.ofReal (exp (expQuadLinearWeight _ _ x) /
      ∫ y, exp (expQuadLinearWeight _ _ y) ∂P) =
    ENNReal.ofReal (ouKernelPDF σ u x / ouSmoothedPDF P σ u)
  rw [hnum, hden]
  congr 1
  field_simp [ha_ne]

/-- Expectation under `ouReverseKernel P σ u` expressed as the normalized `ouKernelPDF` ratio
integral against `P` (`0 < σ ≤ 1`). -/
theorem integral_ouReverseKernel_eq_div (P : Measure E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) (g : E → F) :
    ∫ x, g x ∂(ouReverseKernel P σ u) =
      (ouSmoothedPDF P σ u)⁻¹ • ∫ x, ouKernelPDF σ u x • g x ∂P := by
  let a : ℝ := (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖u‖ ^ 2 / (2 * σ ^ 2))
  have ha_pos : 0 < a := by positivity
  rw [ouReverseKernel_apply_of_mem_Ioc P hσ₀ hσ₁ u, integral_expQuadLinearTilt_eq_div,
    ouSmoothedPDF_eq_mul_expQuadPartition P hσ₀ hσ₁ u]
  simp_rw [ouKernelPDF_eq_mul_expQuadLinearWeight hσ₀ hσ₁ u]
  change _ = (a * expQuadPartition P _ _)⁻¹ • ∫ x, (a * exp (expQuadLinearWeight _ _ x)) • g x ∂P
  simp_rw [← smul_smul, integral_smul, mul_inv, smul_smul]
  congr 1
  field_simp [ha_pos.ne']

/-- Integrability of the identity under `ouReverseKernel P σ u` for `0 < σ < 1`. -/
theorem integrable_id_ouReverseKernel (P : Measure E) [IsFiniteMeasure P] {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (u : E) :
    Integrable (fun x : E ↦ x) (ouReverseKernel P σ u) := by
  rw [ouReverseKernel_apply_of_mem_Ioc P hσ₀ hσ₁.le u]
  have hs : 0 < (1 - σ ^ 2) / σ ^ 2 := div_pos (by nlinarith) (sq_pos_of_pos hσ₀)
  exact integrable_id_expQuadLinearTilt P _ hs

/-- Joint disintegration `(ouLaw P σ) ⊗ₘ (ouReverseKernel P σ)` equals the pushforward of
`P.prod (stdGaussian E)` under `(x, z) ↦ (ouPerturb σ (x, z), x)` for any probability measure `P`
and `0 ≤ σ ≤ 1`. -/
theorem compProd_ouLaw_ouReverseKernel_eq (P : Measure E) [IsProbabilityMeasure P] {σ : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    (ouLaw P σ) ⊗ₘ (ouReverseKernel P σ) =
      (P.prod (stdGaussian E)).map (fun p : E × E ↦ (ouPerturb σ p, p.1)) := by
  rcases hσ₀.eq_or_lt with rfl | hσ
  · rw [ouLaw_zero, ouReverseKernel_zero, Measure.compProd_id]
    have hfun : (fun p : E × E ↦ (ouPerturb 0 p, p.1)) = Function.diag ∘ Prod.fst := by
      ext p <;> simp [Function.diag]
    rw [hfun, ← Measure.map_map measurable_diag measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  · refine Measure.ext fun A hA ↦ ?_
    have hm_joint : Measurable (fun q : E × E ↦ ENNReal.ofReal (ouKernelPDF σ q.1 q.2)) :=
      (measurable_ouKernelPDF_uncurry σ).ennreal_ofReal
    have hm_dens : Measurable (fun u : E ↦ ENNReal.ofReal (ouSmoothedPDF P σ u)) :=
      (measurable_ouSmoothedPDF P σ).ennreal_ofReal
    have hker_meas : Measurable (fun u : E ↦ (ouReverseKernel P σ u) (Prod.mk u ⁻¹' A)) :=
      Kernel.measurable_kernel_prodMk_left hA
    have hlhs : ((ouLaw P σ) ⊗ₘ (ouReverseKernel P σ)) A =
        ∫⁻ q, A.indicator (fun q ↦ ENNReal.ofReal (ouKernelPDF σ q.1 q.2)) q ∂(volume.prod P) := by
      rw [Measure.compProd_apply hA, ouLaw_eq_withDensity P hσ,
        lintegral_withDensity_eq_lintegral_mul _ hm_dens hker_meas,
        lintegral_prod _ (hm_joint.indicator hA).aemeasurable]
      refine lintegral_congr fun u ↦ ?_
      have hslice : MeasurableSet (Prod.mk u ⁻¹' A) :=
        hA.preimage (measurable_const.prodMk measurable_id)
      have hpos : 0 < ouSmoothedPDF P σ u := ouSmoothedPDF_pos P hσ u
      dsimp only [Pi.mul_apply]
      rw [ouReverseKernel_eq_withDensity P hσ hσ₁ u, withDensity_apply _ hslice,
        ← lintegral_indicator hslice, ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hmem : (u, x) ∈ A
      · have hx : x ∈ Prod.mk u ⁻¹' A := hmem
        simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hx,
          ← ENNReal.ofReal_mul (ouSmoothedPDF_nonneg P σ u)]
        congr 1
        field_simp [hpos.ne']
      · have hx : x ∉ Prod.mk u ⁻¹' A := hmem
        simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hx]
    have hrhs : ((P.prod (stdGaussian E)).map (fun p : E × E ↦ (ouPerturb σ p, p.1))) A =
        ∫⁻ q, A.indicator (fun q ↦ ENNReal.ofReal (ouKernelPDF σ q.1 q.2)) q ∂(volume.prod P) := by
      have hm_map : Measurable (fun p : E × E ↦ (ouPerturb σ p, p.1)) :=
        (measurable_ouPerturb σ).prodMk measurable_fst
      rw [Measure.map_apply hm_map hA, Measure.prod_apply (hm_map hA),
        lintegral_prod_symm' _ (hm_joint.indicator hA)]
      refine lintegral_congr fun x ↦ ?_
      let B : Set E := (fun u : E ↦ (u, x)) ⁻¹' A
      have hB : MeasurableSet B := hA.preimage (measurable_id.prodMk measurable_const)
      have hpre : Prod.mk x ⁻¹' ((fun p : E × E ↦ (ouPerturb σ p, p.1)) ⁻¹' A) =
          (fun z : E ↦ √(1 - σ ^ 2) • x + σ • z) ⁻¹' B := by
        ext z
        simp [B, ouPerturb_def]
      rw [hpre, ← Measure.map_apply (by fun_prop) hB,
        map_add_smul_stdGaussian hσ (√(1 - σ ^ 2) • x),
        withDensity_apply _ hB, ← lintegral_indicator hB]
      refine lintegral_congr fun u ↦ ?_
      by_cases hmem : (u, x) ∈ A
      · have hu : u ∈ B := hmem
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hu, ouKernelPDF_of_pos hσ]
      · have hu : u ∉ B := hmem
        simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hu]
    exact hlhs.trans hrhs.symm

/-- Regular conditional distribution identification: for any probability measure `P` and
`0 ≤ σ ≤ 1`, `condDistrib Prod.fst (ouPerturb σ) (P.prod (stdGaussian E))` equals
`ouReverseKernel P σ` almost everywhere under `ouLaw P σ`. -/
theorem condDistrib_fst_ouPerturb_ae_eq (P : Measure E) [IsProbabilityMeasure P] {σ : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    condDistrib Prod.fst (ouPerturb σ) (P.prod (stdGaussian E)) =ᵐ[ouLaw P σ]
      ouReverseKernel P σ := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (measurable_ouPerturb σ)
    measurable_fst ?_
  rw [← ouLaw_def, compProd_ouLaw_ouReverseKernel_eq P hσ₀ hσ₁]

end SmoothedLawAndKernel

end PaperLib.ProbabilityTheory
