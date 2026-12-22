/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.GaussianSmoothing.Basic
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import PaperLib.Optimization.NonsmoothOptimization.GaussianSmoothing
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Gaussian Smoothing and Stein Integration by Parts on Euclidean Spaces

Isotropic Gaussian smoothing (Nesterov–Spokoiny) and first- and second-order Stein Gaussian
integration by parts on `EuclideanSpace ℝ ι`, built on canonical
`NonsmoothOptimization.stdGaussianDensity` and `PaperLib.Optimization.gaussianSmooth`, proved under
standard Lean axioms.

## Main declarations

- **Gaussian density calculus**: `Optimization.stdGaussianDensity_eq_multivariateGaussianPDFReal`,
  `Optimization.stdGaussianDensity_zero`, `Optimization.contDiff_stdGaussianDensity`,
  `Optimization.integral_stdGaussianDensity`, `Optimization.hasGradientAt_stdGaussianDensity`,
  `Optimization.gradient_stdGaussianDensity`, `Optimization.hessianMatrix_stdGaussianDensity`.
- **Sub-quadratic exponential growth**: `Optimization.HasSubquadraticExpGrowth`,
  `Optimization.integrable_exp_mul_norm_stdGaussian`,
  `Optimization.HasSubquadraticExpGrowth.integrable_stdGaussian`.
- **Stein integration by parts**: `Optimization.stein_first_order`,
  `Optimization.stein_first_order_vec`, `Optimization.stein_second_order`.
- **Gaussian smoothing & zeroth-order calculus** (extending
  `PaperLib.Optimization.FirstOrder.GaussianSmoothing.Basic`'s
  `PaperLib.Optimization.gaussianSmooth`):
  `Optimization.ConvexOn.gaussianSmooth`, `Optimization.LipschitzWith.gaussianSmooth`,
  `Optimization.gaussianSmooth_eq_integral_stdGaussianDensity`,
  `Optimization.hasGradientAt_gaussianSmooth`, `Optimization.hasDerivAt_gaussianSmooth_scale_stein`,
  `Optimization.gradient_gaussianSmooth_eq_integral_gradient`,
  `Optimization.gaussianSmooth_norm_sq`,
  `Optimization.differentiableAt_gaussianSmooth_norm_zero`,
  `Optimization.not_differentiableAt_norm_zero_fin1`.

## References

* Sam Reifenstein, Timothee Leleu, Yoshihisa Yamamoto, *Dynamic Anisotropic Smoothing for Noisy
  Derivative-Free Optimization*, arXiv:2405.01731 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory NonsmoothOptimization ProbabilityTheory Set
open scoped Topology ENat NNReal ENNReal InnerProductSpace Gradient

namespace Optimization

/-! ### 1. Smoothness, Normalization, Gradient, and Hessian of `stdGaussianDensity` -/

section GaussianDensityCalculus
variable {ι : Type*} [Fintype ι]

/-- `NonsmoothOptimization.stdGaussianDensity (EuclideanSpace ℝ ι)` agrees with the
covariance-one multivariate normal density `multivariateGaussianPDFReal 0 1`. -/
theorem stdGaussianDensity_eq_multivariateGaussianPDFReal [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) :
    stdGaussianDensity (EuclideanSpace ℝ ι) v =
      TauCeti.Probability.multivariateGaussianPDFReal 0 1 v := by
  rw [stdGaussianDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp

/-- Value of `NonsmoothOptimization.stdGaussianDensity (EuclideanSpace ℝ ι)` at the origin. -/
theorem stdGaussianDensity_zero :
    stdGaussianDensity (EuclideanSpace ℝ ι) 0 = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by
  simp [stdGaussianDensity_apply]

/-- Smoothness (`C^∞`) of `NonsmoothOptimization.stdGaussianDensity (EuclideanSpace ℝ ι)`. -/
theorem contDiff_stdGaussianDensity :
    ContDiff ℝ (⊤ : ℕ∞) (stdGaussianDensity (EuclideanSpace ℝ ι)) := by
  rw [stdGaussianDensity_def]
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).neg.div_const 2))

/-- Lebesgue normalization of `NonsmoothOptimization.stdGaussianDensity (EuclideanSpace ℝ ι)`. -/
theorem integral_stdGaussianDensity :
    ∫ v : EuclideanSpace ℝ ι, stdGaussianDensity (EuclideanSpace ℝ ι) v = 1 := by
  have h := (integral_stdGaussian_eq_volume_integral
    (E := EuclideanSpace ℝ ι) (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ))).symm
  simpa [smul_eq_mul] using h

/-- Exact Euclidean gradient of `NonsmoothOptimization.stdGaussianDensity` at `v`. -/
theorem hasGradientAt_stdGaussianDensity (v : EuclideanSpace ℝ ι) :
    HasGradientAt (stdGaussianDensity (EuclideanSpace ℝ ι))
      (-stdGaussianDensity (EuclideanSpace ℝ ι) v • v) v := by
  have hq : HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ -‖y‖ ^ 2 / 2) (-v) v := by
    convert TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ ι) (-1) 0 v using 1
    · ext y; ring
    · simp
  have hexp : HasDerivAt
      (fun t : ℝ ↦ (2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2) *
        Real.exp t) (stdGaussianDensity (EuclideanSpace ℝ ι) v) (-‖v‖ ^ 2 / 2) :=
    ((Real.hasDerivAt_exp _).const_mul _).congr_deriv (stdGaussianDensity_apply _ v).symm
  simpa [Function.comp_def, stdGaussianDensity_def, smul_neg, neg_smul] using
    HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ ι ↦ -‖y‖ ^ 2 / 2) (x := v) hexp hq

/-- Gradient formula for `NonsmoothOptimization.stdGaussianDensity (EuclideanSpace ℝ ι)`. -/
theorem gradient_stdGaussianDensity (v : EuclideanSpace ℝ ι) :
    ∇ (stdGaussianDensity (EuclideanSpace ℝ ι)) v =
      -stdGaussianDensity (EuclideanSpace ℝ ι) v • v :=
  (hasGradientAt_stdGaussianDensity v).gradient

/-- Entrywise Euclidean Hessian matrix of `NonsmoothOptimization.stdGaussianDensity`. -/
theorem hessianMatrix_stdGaussianDensity [DecidableEq ι] (v : EuclideanSpace ℝ ι) (i j : ι) :
    hessianMatrix (stdGaussianDensity (EuclideanSpace ℝ ι)) v i j =
      stdGaussianDensity (EuclideanSpace ℝ ι) v * (v i * v j - if i = j then 1 else 0) := by
  have hcd2 : ContDiff ℝ 2 (stdGaussianDensity (EuclideanSpace ℝ ι)) :=
    contDiff_stdGaussianDensity.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [hessianMatrix_eq_fderiv_gradient
    ((hcd2.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero)]
  have hgrad : (∇ (stdGaussianDensity (EuclideanSpace ℝ ι))) =
      (-stdGaussianDensity (EuclideanSpace ℝ ι)) • id := by
    ext y; simp [gradient_stdGaussianDensity, neg_smul]
  have hfderiv :=
    (((hasGradientAt_stdGaussianDensity v).hasFDerivAt.neg).smul (hasFDerivAt_id v)).fderiv
  rw [hgrad, hfderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply, InnerProductSpace.toDual_apply_apply, id_eq]
  rw [real_inner_smul_left, EuclideanSpace.inner_single_right]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij, Ne.symm hij]; ring

end GaussianDensityCalculus

/-! ### 2. Sub-Quadratic Exponential Growth and Gaussian Integrability -/

section SubquadraticExpGrowth
variable {ι : Type*} [Fintype ι]

/-- Sub-quadratic exponential growth condition `|f x| ≤ C exp(C ‖x‖)`. -/
def HasSubquadraticExpGrowth (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ ι, |f x| ≤ C * Real.exp (C * ‖x‖)

theorem hasSubquadraticExpGrowth_def (f : EuclideanSpace ℝ ι → ℝ) : HasSubquadraticExpGrowth f =
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ ι, |f x| ≤ C * Real.exp (C * ‖x‖)) := by rfl

@[simp, grind =] theorem hasSubquadraticExpGrowth_iff (f : EuclideanSpace ℝ ι → ℝ) :
    HasSubquadraticExpGrowth f ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ ι, |f x| ≤ C * Real.exp (C * ‖x‖) := by rfl

private lemma HasSubquadraticExpGrowth.abs {f : EuclideanSpace ℝ ι → ℝ}
    (hf : HasSubquadraticExpGrowth f) : HasSubquadraticExpGrowth (fun x ↦ |f x|) := by
  rcases hf with ⟨C, hC, h⟩; exact ⟨C, hC, fun x ↦ by simpa using h x⟩

theorem HasSubquadraticExpGrowth.const (c : ℝ) :
    HasSubquadraticExpGrowth (fun _ : EuclideanSpace ℝ ι ↦ c) :=
  ⟨|c|, abs_nonneg c, fun x ↦ by
    simpa using mul_le_mul_of_nonneg_left
      (Real.one_le_exp (mul_nonneg (abs_nonneg c) (norm_nonneg x))) (abs_nonneg c)⟩

theorem HasSubquadraticExpGrowth.zero : HasSubquadraticExpGrowth (0 : EuclideanSpace ℝ ι → ℝ) :=
  .const 0

theorem HasSubquadraticExpGrowth.neg {f : EuclideanSpace ℝ ι → ℝ}
    (hf : HasSubquadraticExpGrowth f) : HasSubquadraticExpGrowth (fun x ↦ -f x) := by
  rcases hf with ⟨C, hC, hf⟩; exact ⟨C, hC, fun x ↦ by simpa using hf x⟩

theorem HasSubquadraticExpGrowth.add {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : HasSubquadraticExpGrowth f) (hg : HasSubquadraticExpGrowth g) :
    HasSubquadraticExpGrowth (fun x ↦ f x + g x) := by
  rcases hf with ⟨C₁, hC₁, hf⟩; rcases hg with ⟨C₂, hC₂, hg⟩
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
  refine ((abs_add_le _ _).trans (add_le_add (hf x) (hg x))).trans ?_
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) (norm_nonneg x))) hC₁)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (norm_nonneg x))) hC₂)

theorem HasSubquadraticExpGrowth.sub {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : HasSubquadraticExpGrowth f) (hg : HasSubquadraticExpGrowth g) :
    HasSubquadraticExpGrowth (fun x ↦ f x - g x) := by simpa [sub_eq_add_neg] using hf.add hg.neg

theorem HasSubquadraticExpGrowth.smul {f : EuclideanSpace ℝ ι → ℝ} (c : ℝ)
    (hf : HasSubquadraticExpGrowth f) : HasSubquadraticExpGrowth (fun x ↦ c * f x) := by
  rcases hf with ⟨C, hC, hf⟩
  refine ⟨max (|c| * C) C, hC.trans (le_max_right _ _), fun x ↦ ?_⟩
  calc |c * f x| ≤ (|c| * C) * Real.exp (C * ‖x‖) := by
        rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg c)
    _ ≤ max (|c| * C) C * Real.exp (max (|c| * C) C * ‖x‖) :=
        mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)))
          (Real.exp_nonneg _) (hC.trans (le_max_right _ _))

theorem HasSubquadraticExpGrowth.of_bounded {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : HasSubquadraticExpGrowth f := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  exact ⟨M, hM0, fun x ↦ (hM x).trans (by
    simpa using mul_le_mul_of_nonneg_left
      (Real.one_le_exp (mul_nonneg hM0 (norm_nonneg x))) hM0)⟩

theorem HasSubquadraticExpGrowth.of_lipschitzWith {f : EuclideanSpace ℝ ι → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) : HasSubquadraticExpGrowth f := by
  let C : ℝ := max (|f 0| + K) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, hC0, fun x ↦ ?_⟩
  have hdist : |f x - f 0| ≤ (K : ℝ) * ‖x‖ := by
    simpa [Real.dist_eq, dist_zero_right] using hf.dist_le_mul x 0
  have htri : |f x| ≤ |f 0| + |f x - f 0| := by simpa using abs_add_le (f 0) (f x - f 0)
  have hf0 : |f 0| ≤ C := (le_add_of_nonneg_right (NNReal.coe_nonneg K)).trans (le_max_left _ _)
  have hKC : (K : ℝ) ≤ C := (le_add_of_nonneg_left (abs_nonneg (f 0))).trans (le_max_left _ _)
  exact (show |f x| ≤ C * (1 + ‖x‖) by nlinarith [norm_nonneg x]).trans
    ((mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ‖x‖]) hC0).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x])) hC0))

theorem HasSubquadraticExpGrowth.mul_norm_pow {f : EuclideanSpace ℝ ι → ℝ}
    (hf : HasSubquadraticExpGrowth f) (k : ℕ) :
    HasSubquadraticExpGrowth (fun x ↦ f x * ‖x‖ ^ k) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rcases ih with ⟨C, hC, hih⟩
    refine ⟨C + 1, by linarith, fun x ↦ ?_⟩
    calc |f x * ‖x‖ ^ (k + 1)| = |f x * ‖x‖ ^ k| * ‖x‖ := by
          rw [pow_succ, ← mul_assoc, abs_mul, abs_of_nonneg (norm_nonneg x)]
      _ ≤ (C * Real.exp (C * ‖x‖)) * Real.exp ‖x‖ :=
          mul_le_mul (hih x) (by linarith [Real.add_one_le_exp ‖x‖])
            (norm_nonneg x) (mul_nonneg hC (Real.exp_nonneg _))
      _ ≤ (C + 1) * Real.exp ((C + 1) * ‖x‖) := by
          rw [mul_assoc, ← Real.exp_add, show C * ‖x‖ + ‖x‖ = (C + 1) * ‖x‖ by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

theorem HasSubquadraticExpGrowth.pow_norm (k : ℕ) :
    HasSubquadraticExpGrowth (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ k) := by
  simpa using (HasSubquadraticExpGrowth.const (ι := ι) 1).mul_norm_pow k

theorem HasSubquadraticExpGrowth.comp_affine {f : EuclideanSpace ℝ ι → ℝ}
    (hf : HasSubquadraticExpGrowth f) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (b : EuclideanSpace ℝ ι) : HasSubquadraticExpGrowth (fun v ↦ f (A v + b)) := by
  rcases hf with ⟨C, hC, hf⟩
  let C' : ℝ := max (C * Real.exp (C * ‖b‖)) (C * ‖A‖)
  have hC' : 0 ≤ C' := (mul_nonneg hC (norm_nonneg A)).trans (le_max_right _ _)
  refine ⟨C', hC', fun v ↦ ?_⟩
  have hnorm : C * ‖A v + b‖ ≤ C * ‖A‖ * ‖v‖ + C * ‖b‖ := by
    have h1 := (norm_add_le (A v) b).trans (add_le_add (A.le_opNorm v) le_rfl); nlinarith
  calc |f (A v + b)| ≤ (C * Real.exp (C * ‖b‖)) * Real.exp ((C * ‖A‖) * ‖v‖) :=
        ((hf _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnorm) hC)).trans_eq
          (by rw [Real.exp_add]; ring)
    _ ≤ C' * Real.exp (C' * ‖v‖) :=
        mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)))
          (Real.exp_nonneg _) hC'

theorem HasSubquadraticExpGrowth.comp_continuousLinearMap {f : EuclideanSpace ℝ ι → ℝ}
    (hf : HasSubquadraticExpGrowth f) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    HasSubquadraticExpGrowth (fun v ↦ f (A v)) := by simpa using hf.comp_affine A 0

private lemma stdGaussian_absolutelyContinuous_volume :
    stdGaussian (EuclideanSpace ℝ ι) ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
  rw [stdGaussian_eq_withDensity_stdGaussianDensity]; exact withDensity_absolutelyContinuous _ _

/-- Exponential linear growth `exp(c ‖v‖)` is integrable against `stdGaussian`. -/
theorem integrable_exp_mul_norm_stdGaussian (c : ℝ) :
    Integrable (fun v : EuclideanSpace ℝ ι ↦ Real.exp (c * ‖v‖))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  obtain ⟨a, ha_pos, ha_int⟩ :=
    IsGaussian.exists_integrable_exp_sq (stdGaussian (EuclideanSpace ℝ ι))
  refine (ha_int.const_mul (Real.exp (c ^ 2 / (4 * a)))).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (2 * a * ‖v‖ - c) ^ 2 / (4 * a) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : c ^ 2 / (4 * a) + a * ‖v‖ ^ 2 - c * ‖v‖ = (2 * a * ‖v‖ - c) ^ 2 / (4 * a) := by
    field_simp; ring
  linarith

theorem HasSubquadraticExpGrowth.integrable_stdGaussian {f : EuclideanSpace ℝ ι → ℝ}
    (hf : HasSubquadraticExpGrowth f) (hmeas : AEStronglyMeasurable f volume) :
    Integrable f (stdGaussian (EuclideanSpace ℝ ι)) := by
  rcases hf with ⟨C, _, hC⟩
  exact ((integrable_exp_mul_norm_stdGaussian C).const_mul C).mono'
    (hmeas.mono_ac stdGaussian_absolutelyContinuous_volume)
    (Filter.Eventually.of_forall fun v ↦ by simpa [Real.norm_eq_abs] using hC v)

theorem HasSubquadraticExpGrowth.integrable_comp_affine_stdGaussian {f : EuclideanSpace ℝ ι → ℝ}
    (hf : HasSubquadraticExpGrowth f) (hmeas : Measurable f)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) :
    Integrable (fun v ↦ f (A v + b)) (stdGaussian (EuclideanSpace ℝ ι)) :=
  (hf.comp_affine A b).integrable_stdGaussian
    (hmeas.comp (A.continuous.measurable.add measurable_const)).aestronglyMeasurable

theorem HasSubquadraticExpGrowth.integrable_smul_id_stdGaussian {g : EuclideanSpace ℝ ι → ℝ}
    (hg : HasSubquadraticExpGrowth g) (hmeas : AEStronglyMeasurable g volume) :
    Integrable (fun v ↦ g v • v) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hdom : Integrable (fun v ↦ |g v| * ‖v‖) (stdGaussian (EuclideanSpace ℝ ι)) := by
    simpa using (hg.abs.mul_norm_pow 1).integrable_stdGaussian
      (hmeas.norm.mul (continuous_norm.pow 1).aestronglyMeasurable)
  have hm := (hmeas.mono_ac stdGaussian_absolutelyContinuous_volume).smul
    measurable_id.aestronglyMeasurable
  exact hdom.mono' hm (Filter.Eventually.of_forall fun v ↦ by simp [norm_smul])

theorem HasSubquadraticExpGrowth.integrable_norm_sq_mul_stdGaussian {g : EuclideanSpace ℝ ι → ℝ}
    (hg : HasSubquadraticExpGrowth g) (hmeas : AEStronglyMeasurable g volume) :
    Integrable (fun v ↦ ‖v‖ ^ 2 * g v) (stdGaussian (EuclideanSpace ℝ ι)) := by
  simpa only [mul_comm] using (hg.mul_norm_pow 2).integrable_stdGaussian
    (hmeas.mul (continuous_norm.pow 2).aestronglyMeasurable)

theorem HasSubquadraticExpGrowth.integrable_coord_mul_coord_stdGaussian
    {g : EuclideanSpace ℝ ι → ℝ} (hg : HasSubquadraticExpGrowth g)
    (hmeas : AEStronglyMeasurable g volume) (i j : ι) :
    Integrable (fun v ↦ v i * v j * g v) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hm : AEStronglyMeasurable (fun v ↦ v i * v j * g v) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ((((EuclideanSpace.proj i).continuous.measurable.mul
      (EuclideanSpace.proj j).continuous.measurable).aestronglyMeasurable).mul
      (hmeas.mono_ac stdGaussian_absolutelyContinuous_volume))
  refine (hg.abs.integrable_norm_sq_mul_stdGaussian hmeas.norm).mono' hm
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have hi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  rw [Real.norm_eq_abs, abs_mul, abs_mul, sq]
  exact mul_le_mul (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg v)) le_rfl
    (abs_nonneg _) (mul_nonneg (norm_nonneg v) (norm_nonneg v))

end SubquadraticExpGrowth

/-! ### 3. Stein's First- and Second-Order Gaussian Integration by Parts -/

section SteinIntegrationByParts
variable {ι : Type*} [Fintype ι]

private lemma hasSubquadraticExpGrowth_of_norm_le {f g : EuclideanSpace ℝ ι → ℝ}
    (hg : HasSubquadraticExpGrowth g) (hle : ∀ v, |f v| ≤ g v) :
    HasSubquadraticExpGrowth f := by
  rcases hg with ⟨C, hC, h⟩; exact ⟨C, hC, fun v ↦ (hle v).trans ((le_abs_self _).trans (h v))⟩

private lemma hasSubquadraticExpGrowth_coord_mul {g : EuclideanSpace ℝ ι → ℝ}
    (hg : HasSubquadraticExpGrowth g) (i : ι) :
    HasSubquadraticExpGrowth (fun v ↦ v i * g v) :=
  hasSubquadraticExpGrowth_of_norm_le (hg.abs.mul_norm_pow 1) fun v ↦ by
    have hi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    simpa [abs_mul, mul_comm] using mul_le_mul_of_nonneg_left hi (abs_nonneg (g v))

private lemma hasGradientAt_coord [DecidableEq ι] (i : ι) (v : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ y i) (EuclideanSpace.single i (1 : ℝ)) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := v)).congr_fderiv
    (by ext y; simp [EuclideanSpace.inner_single_left])

/-- **Stein's first-order Gaussian integration by parts** (coordinate form). -/
theorem stein_first_order {g : EuclideanSpace ℝ ι → ℝ} (hg : ContDiff ℝ 1 g)
    (hg_growth : HasSubquadraticExpGrowth g)
    (hgrad_growth : HasSubquadraticExpGrowth (fun x ↦ ‖∇ g x‖)) (i : ι) :
    ∫ v, v i * g v ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ v, (∇ g v) i ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  let γ₁ : Measure ℝ := gaussianReal 0 1
  let γRest : Measure ({j : ι // ¬ j = i} → ℝ) := Measure.pi fun _ ↦ γ₁
  let eSplit : (ι → ℝ) ≃ᵐ ℝ × ({j : ι // ¬ j = i} → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· = i)).trans
      ((MeasurableEquiv.funUnique {j : ι // j = i} ℝ).prodCongr (MeasurableEquiv.refl _))
  let eLp : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toHomeomorph.toMeasurableEquiv
  let ψ : ℝ × ({j : ι // ¬ j = i} → ℝ) ≃ᵐ EuclideanSpace ℝ ι := eSplit.symm.trans eLp
  have hp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ γ₁) (· = i)
  have hp2 : MeasurePreserving
      ((MeasurableEquiv.funUnique {j : ι // j = i} ℝ).prodCongr (MeasurableEquiv.refl _))
      ((@Measure.pi {j : ι // j = i} _ (Subtype.fintype _) _ fun _ ↦ γ₁).prod γRest)
      (γ₁.prod γRest) := by
    rw [show Subtype.fintype (fun j : ι ↦ j = i) = Unique.fintype from Subsingleton.elim _ _]
    convert (measurePreserving_funUnique γ₁ {j : ι // j = i}).prod (MeasurePreserving.id γRest)
    ext ⟨a, b⟩ <;> rfl
  have hpLp : MeasurePreserving eLp (Measure.pi fun _ ↦ γ₁) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨eLp.measurable, (show (eLp : (ι → ℝ) → EuclideanSpace ℝ ι) = WithLp.toLp 2 from rfl) ▸
      map_pi_eq_stdGaussian⟩
  have hpΨ : MeasurePreserving ψ (γ₁.prod γRest) (stdGaussian (EuclideanSpace ℝ ι)) :=
    hpLp.comp ((hp2.comp hp1).symm eSplit)
  let base : ({j : ι // ¬ j = i} → ℝ) → EuclideanSpace ℝ ι := fun w ↦ ψ (0, w)
  have hSplit_i : ∀ t w, (eSplit.symm (t, w)) i = t := fun t w ↦ by simp [eSplit]; rfl
  have hSplit_ne : ∀ t w (k : ι) (hk : ¬ k = i), (eSplit.symm (t, w)) k = w ⟨k, hk⟩ :=
    fun t w k hk ↦ by simp [eSplit, hk]; rfl
  have hψ_eq : ∀ t w, ψ (t, w) = base w + t • EuclideanSpace.single i (1 : ℝ) := by
    intro t w; ext k; by_cases hki : k = i
    · subst hki; simp [ψ, base, eLp, hSplit_i]
    · simp [ψ, base, eLp, hki, hSplit_ne]
  let F₁ : EuclideanSpace ℝ ι → ℝ := fun v ↦ v i * g v
  let F₂ : EuclideanSpace ℝ ι → ℝ := fun v ↦ (∇ g v) i
  have hF₁_int : Integrable F₁ (stdGaussian (EuclideanSpace ℝ ι)) :=
    (hasSubquadraticExpGrowth_coord_mul hg_growth i).integrable_stdGaussian
      (((EuclideanSpace.proj i).continuous.mul hg.continuous).aestronglyMeasurable)
  have hF₂_int : Integrable F₂ (stdGaussian (EuclideanSpace ℝ ι)) :=
    (hasSubquadraticExpGrowth_of_norm_le hgrad_growth fun v ↦ by
      simpa [F₂, Real.norm_eq_abs] using PiLp.norm_apply_le (∇ g v) i).integrable_stdGaussian
      (((EuclideanSpace.proj i).continuous.comp
        (hg.continuous_gradient one_ne_zero)).aestronglyMeasurable)
  have hF₁_prod := (hpΨ.integrable_comp_emb ψ.measurableEmbedding).mpr hF₁_int
  have hF₂_prod := (hpΨ.integrable_comp_emb ψ.measurableEmbedding).mpr hF₂_int
  rw [← hpΨ.integral_comp' F₁, ← hpΨ.integral_comp' F₂]
  change ∫ z, (F₁ ∘ ψ) z ∂(γ₁.prod γRest) = ∫ z, (F₂ ∘ ψ) z ∂(γ₁.prod γRest)
  rw [integral_prod_symm (F₁ ∘ ψ) hF₁_prod, integral_prod_symm (F₂ ∘ ψ) hF₂_prod]
  refine integral_congr_ae ?_
  filter_upwards [hF₁_prod.prod_left_ae, hF₂_prod.prod_left_ae] with w hw₁ hw₂
  let φ : ℝ → ℝ := fun t ↦ g (base w + t • EuclideanSpace.single i (1 : ℝ))
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ((∇ g (base w + t • EuclideanSpace.single i 1)) i) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ base w + s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) t := by
      simpa using
        ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (base w)
    have hcomp := (hasGradientAt_iff_hasFDerivAt.mp
      ((hg.contDiffAt.differentiableAt one_ne_zero).hasGradientAt
        (x := base w + t • EuclideanSpace.single i (1 : ℝ)))).comp_hasDerivAt t hline
    rwa [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right, one_mul] at hcomp
  have hderiv_eq : deriv φ = fun t ↦ (F₂ ∘ ψ) (t, w) := by
    ext t; simp [F₂, (hφ_deriv t).deriv, hψ_eq t w]
  have htφ_eq : (fun t ↦ t * φ t) = fun t ↦ (F₁ ∘ ψ) (t, w) := by
    ext t; simp [Function.comp_apply, F₁, φ, ← hψ_eq t w, ψ, eLp, hSplit_i]
  simpa [htφ_eq, hderiv_eq, γ₁] using
    TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ
      (fun t ↦ (hφ_deriv t).differentiableAt) (htφ_eq ▸ hw₁) (hderiv_eq ▸ hw₂)

/-- **Stein's first-order Gaussian integration by parts** (vector form). -/
theorem stein_first_order_vec {g : EuclideanSpace ℝ ι → ℝ} (hg : ContDiff ℝ 1 g)
    (hg_growth : HasSubquadraticExpGrowth g)
    (hgrad_growth : HasSubquadraticExpGrowth (fun x ↦ ‖∇ g x‖)) :
    ∫ v, g v • v ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ v, ∇ g v ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have hint_lhs := hg_growth.integrable_smul_id_stdGaussian hg.continuous.aestronglyMeasurable
  have hint_rhs : Integrable (∇ g) (stdGaussian (EuclideanSpace ℝ ι)) :=
    (hgrad_growth.integrable_stdGaussian
      (continuous_norm.comp (hg.continuous_gradient one_ne_zero)).aestronglyMeasurable).mono'
      ((hg.continuous_gradient one_ne_zero).aestronglyMeasurable.mono_ac
        stdGaussian_absolutelyContinuous_volume) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  ext i
  change EuclideanSpace.proj i (∫ v, g v • v ∂stdGaussian (EuclideanSpace ℝ ι)) =
    EuclideanSpace.proj i (∫ v, ∇ g v ∂stdGaussian (EuclideanSpace ℝ ι))
  rw [← (EuclideanSpace.proj i).integral_comp_comm hint_lhs,
    ← (EuclideanSpace.proj i).integral_comp_comm hint_rhs]
  simpa [EuclideanSpace.proj, mul_comm] using stein_first_order hg hg_growth hgrad_growth i

/-- **Stein's second-order Gaussian integration by parts**. -/
theorem stein_second_order [DecidableEq ι] {g : EuclideanSpace ℝ ι → ℝ} (hg : ContDiff ℝ 2 g)
    (hg_growth : HasSubquadraticExpGrowth g)
    (hgrad_growth : HasSubquadraticExpGrowth (fun x ↦ ‖∇ g x‖))
    (hhess_growth : HasSubquadraticExpGrowth (fun x ↦ ‖fderiv ℝ (fderiv ℝ g) x‖)) (i j : ι) :
    ∫ v, (v i * v j - if i = j then 1 else 0) * g v ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ v, hessianMatrix g v i j ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  let h₁ : EuclideanSpace ℝ ι → ℝ := fun v ↦ v i * g v
  have hh₁_cd : ContDiff ℝ 1 h₁ := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul hg1
  have hh₁_grad : ∀ v, ∇ h₁ v = g v • EuclideanSpace.single i (1 : ℝ) + v i • ∇ g v := by
    intro v
    have hgAt := hasGradientAt_iff_hasFDerivAt.mp
      ((hg1.contDiffAt.differentiableAt one_ne_zero).hasGradientAt (x := v))
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
      (((hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_coord i v)).mul hgAt).congr_fderiv ?_))
    ext w; simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, smul_eq_mul,
      inner_add_left, real_inner_smul_left]; ring
  have hh₁_grad_growth : HasSubquadraticExpGrowth (fun v ↦ ‖∇ h₁ v‖) := by
    refine hasSubquadraticExpGrowth_of_norm_le
      (hg_growth.abs.add (hgrad_growth.mul_norm_pow 1)) fun v ↦ ?_
    rw [abs_of_nonneg (norm_nonneg _), hh₁_grad v, pow_one]
    have hi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by simp
    have htri : ‖g v • EuclideanSpace.single i (1 : ℝ) + v i • ∇ g v‖ ≤
        |g v| * ‖EuclideanSpace.single i (1 : ℝ)‖ + |v i| * ‖∇ g v‖ := by
      simpa [norm_smul] using norm_add_le (g v • EuclideanSpace.single i (1 : ℝ)) (v i • ∇ g v)
    have h2 : |v i| * ‖∇ g v‖ ≤ ‖∇ g v‖ * ‖v‖ :=
      mul_comm |v i| _ ▸ mul_le_mul_of_nonneg_left hi (norm_nonneg (∇ g v))
    nlinarith [abs_nonneg (g v)]
  have hstep1 := stein_first_order hh₁_cd (hasSubquadraticExpGrowth_coord_mul hg_growth i)
    hh₁_grad_growth j
  let h₂ : EuclideanSpace ℝ ι → ℝ := fun v ↦ (∇ g v) j
  have hgrad_cd : ContDiff ℝ 1 (∇ g) :=
    ContDiff.gradient_right (E := EuclideanSpace ℝ ι) hg le_rfl
  have hh₂_cd : ContDiff ℝ 1 h₂ := (EuclideanSpace.proj (ι := ι) (𝕜 := ℝ) j).contDiff.comp hgrad_cd
  have hh₂_growth : HasSubquadraticExpGrowth h₂ :=
    hasSubquadraticExpGrowth_of_norm_le hgrad_growth fun v ↦ by
      simpa [h₂, Real.norm_eq_abs] using PiLp.norm_apply_le (∇ g v) j
  have hh₂_fderiv : ∀ v, HasFDerivAt h₂
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ (∇ g) v)) v := fun v ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp v
      (hgrad_cd.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  have hh₂_grad_growth : HasSubquadraticExpGrowth (fun v ↦ ‖∇ h₂ v‖) := by
    refine hasSubquadraticExpGrowth_of_norm_le hhess_growth fun v ↦ ?_
    rw [abs_of_nonneg (norm_nonneg _), TauCeti.norm_gradient_eq_norm_fderiv, (hh₂_fderiv v).fderiv]
    let toDualInv := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap
    have hfg_diff : DifferentiableAt ℝ (fderiv ℝ g) v :=
      (hg.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hgrad_fderiv : fderiv ℝ (∇ g) v = toDualInv.comp (fderiv ℝ (fderiv ℝ g) v) :=
      (show (∇ g) = toDualInv ∘ fderiv ℝ g by ext; rfl) ▸
        (toDualInv.hasFDerivAt.comp v hfg_diff.hasFDerivAt).fderiv
    have hproj_norm : ‖EuclideanSpace.proj (𝕜 := ℝ) j‖ ≤ (1 : ℝ) :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
        simpa [one_mul, Real.norm_eq_abs] using PiLp.norm_apply_le y j
    have hiso_le : ‖toDualInv.comp (fderiv ℝ (fderiv ℝ g) v)‖ ≤ ‖fderiv ℝ (fderiv ℝ g) v‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ (fderiv ℝ g) v)) fun y ↦ by
        have hmap : ‖toDualInv (fderiv ℝ (fderiv ℝ g) v y)‖ = ‖fderiv ℝ (fderiv ℝ g) v y‖ :=
          LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm _
        simpa [ContinuousLinearMap.comp_apply, hmap] using (fderiv ℝ (fderiv ℝ g) v).le_opNorm y
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hproj_norm (norm_nonneg _))).trans
        (by rw [one_mul, hgrad_fderiv]; exact hiso_le)
  have hh₂_grad_i : ∀ v, (∇ h₂ v) i = hessianMatrix g v i j := by
    intro v
    rw [hessianMatrix_eq_fderiv_gradient
      ((hg.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero)]
    have h1 : (∇ h₂ v) i = ⟪∇ h₂ v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
    have hh₂At := hasGradientAt_iff_hasFDerivAt.mp
      ((hh₂_cd.contDiffAt.differentiableAt one_ne_zero).hasGradientAt (x := v))
    rw [h1, ← InnerProductSpace.toDual_apply_apply, ← hh₂At.fderiv, (hh₂_fderiv v).fderiv]; rfl
  have hint_δg := (hg_growth.integrable_stdGaussian hg.continuous.aestronglyMeasurable).const_mul
    (if i = j then (1 : ℝ) else 0)
  have hint_vigj : Integrable (fun v ↦ v i * (∇ g v) j) (stdGaussian (EuclideanSpace ℝ ι)) :=
    (hasSubquadraticExpGrowth_coord_mul hh₂_growth i).integrable_stdGaussian
      (((EuclideanSpace.proj i).continuous.mul hh₂_cd.continuous).aestronglyMeasurable)
  have hint_vijg := hg_growth.integrable_coord_mul_coord_stdGaussian
    hg.continuous.aestronglyMeasurable i j
  rw [show (fun v ↦ (v i * v j - if i = j then 1 else 0) * g v) =
      fun v ↦ v i * v j * g v - (if i = j then 1 else 0) * g v by ext v; ring,
    integral_sub hint_vijg hint_δg,
    show (∫ v, v i * v j * g v ∂stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ v, v j * h₁ v ∂stdGaussian (EuclideanSpace ℝ ι) from
      integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by simp [h₁]; ring),
    hstep1,
    show (∫ v, (∇ h₁ v) j ∂stdGaussian (EuclideanSpace ℝ ι)) =
      (∫ v, (if i = j then 1 else 0) * g v ∂stdGaussian (EuclideanSpace ℝ ι)) +
        ∫ v, v i * (∇ g v) j ∂stdGaussian (EuclideanSpace ℝ ι) by
      rw [← integral_add hint_δg hint_vigj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only; rw [hh₁_grad v]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij],
    add_sub_cancel_left]
  simpa [h₂, hh₂_grad_i] using stein_first_order hh₂_cd hh₂_growth hh₂_grad_growth i

end SteinIntegrationByParts

/-! ### 4. Nesterov–Spokoiny Isotropic Gaussian Smoothing -/

section GaussianSmoothing
variable {ι : Type*} [Fintype ι]

theorem gaussianSmooth_neg_left (μ : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    PaperLib.Optimization.gaussianSmooth (-μ) f x = PaperLib.Optimization.gaussianSmooth μ f x := by
  rw [PaperLib.Optimization.gaussianSmooth_def, PaperLib.Optimization.gaussianSmooth_def,
    integral_stdGaussian_eq_volume_integral,
    integral_stdGaussian_eq_volume_integral, ← integral_neg_eq_self
      (fun v ↦ stdGaussianDensity (EuclideanSpace ℝ ι) v • f (x + (-μ) • v)) volume]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
    dsimp only
    rw [stdGaussianDensity_neg, smul_neg, neg_smul, neg_neg])

private lemma integrable_shift_stdGaussian (μ : ℝ) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) (x : EuclideanSpace ℝ ι) :
    Integrable (fun v ↦ f (x + μ • v)) (stdGaussian (EuclideanSpace ℝ ι)) := by
  simpa [add_comm] using hf_growth.integrable_comp_affine_stdGaussian hf
    (μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x

theorem gaussianSmooth_add_of_growth (μ : ℝ) {f g : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf_growth : HasSubquadraticExpGrowth f)
    (hg_growth : HasSubquadraticExpGrowth g) (x : EuclideanSpace ℝ ι) :
    PaperLib.Optimization.gaussianSmooth μ (fun y ↦ f y + g y) x =
      PaperLib.Optimization.gaussianSmooth μ f x + PaperLib.Optimization.gaussianSmooth μ g x :=
  PaperLib.Optimization.gaussianSmooth_add (integrable_shift_stdGaussian μ hf hf_growth x)
    (integrable_shift_stdGaussian μ hg hg_growth x)

theorem gaussianSmooth_mono_of_growth (μ : ℝ) {f g : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf_growth : HasSubquadraticExpGrowth f)
    (hg_growth : HasSubquadraticExpGrowth g) (hfg : ∀ y, f y ≤ g y) (x : EuclideanSpace ℝ ι) :
    PaperLib.Optimization.gaussianSmooth μ f x ≤ PaperLib.Optimization.gaussianSmooth μ g x :=
  PaperLib.Optimization.gaussianSmooth_mono (integrable_shift_stdGaussian μ hf hf_growth x)
    (integrable_shift_stdGaussian μ hg hg_growth x) hfg

/-- Isotropic Gaussian smoothing preserves convexity on `Set.univ`. -/
theorem ConvexOn.gaussianSmooth {f : EuclideanSpace ℝ ι → ℝ} (hf_conv : _root_.ConvexOn ℝ univ f)
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) (μ : ℝ) :
    _root_.ConvexOn ℝ univ (PaperLib.Optimization.gaussianSmooth μ f) :=
  PaperLib.Optimization.convexOn_gaussianSmooth μ hf_conv
    (fun x ↦ integrable_shift_stdGaussian μ hf_meas hf_growth x)

theorem ConcaveOn.gaussianSmooth {f : EuclideanSpace ℝ ι → ℝ}
    (hf_conc : _root_.ConcaveOn ℝ univ f) (hf_meas : Measurable f)
    (hf_growth : HasSubquadraticExpGrowth f) (μ : ℝ) :
    _root_.ConcaveOn ℝ univ (PaperLib.Optimization.gaussianSmooth μ f) := by
  rw [← neg_convexOn_iff] at hf_conc ⊢
  have h := ConvexOn.gaussianSmooth hf_conc hf_meas.neg hf_growth.neg μ
  have heq :
      PaperLib.Optimization.gaussianSmooth μ (-f) = -PaperLib.Optimization.gaussianSmooth μ f := by
    ext x; exact PaperLib.Optimization.gaussianSmooth_neg μ f x
  rwa [heq] at h

/-- Isotropic Gaussian smoothing preserves global Lipschitz constants. -/
theorem LipschitzWith.gaussianSmooth {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : _root_.LipschitzWith K f) (μ : ℝ) :
    _root_.LipschitzWith K (PaperLib.Optimization.gaussianSmooth μ f) := by
  refine _root_.LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hxi := integrable_shift_stdGaussian μ hf.continuous.measurable (.of_lipschitzWith hf) x
  have hyi := integrable_shift_stdGaussian μ hf.continuous.measurable (.of_lipschitzWith hf) y
  rw [Real.dist_eq, PaperLib.Optimization.gaussianSmooth_def,
    PaperLib.Optimization.gaussianSmooth_def, ← integral_sub hxi hyi]
  exact ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    (integral_mono (hxi.sub hyi).norm (integrable_const _) fun v ↦ by
      simpa [Real.norm_eq_abs, ← Real.dist_eq, dist_add_right] using
        hf.dist_le_mul (x + μ • v) (y + μ • v))).trans_eq (by simp)

/-- Uniform approximation bound `|f_μ(x) - f(x)| ≤ |μ| √|ι| K` for `K`-Lipschitz `f`. -/
theorem abs_gaussianSmooth_sub_self_le_of_lipschitzWith {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : _root_.LipschitzWith K f) (μ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    |PaperLib.Optimization.gaussianSmooth μ f x - f x| ≤
      |μ| * Real.sqrt (Fintype.card ι) * (K : ℝ) := by
  have hxi := integrable_shift_stdGaussian μ hf.continuous.measurable (.of_lipschitzWith hf) x
  have hint_norm : Integrable (fun v : EuclideanSpace ℝ ι ↦ ‖v‖)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    simpa using (HasSubquadraticExpGrowth.pow_norm (ι := ι) 1).integrable_stdGaussian
      (continuous_norm.pow 1).aestronglyMeasurable
  rw [PaperLib.Optimization.gaussianSmooth_def,
    show f x = ∫ _, f x ∂stdGaussian (EuclideanSpace ℝ ι) by simp,
    ← integral_sub hxi (integrable_const _)]
  calc |∫ v, f (x + μ • v) - f x ∂stdGaussian (EuclideanSpace ℝ ι)|
      ≤ ∫ v, ((K : ℝ) * |μ|) * ‖v‖ ∂stdGaussian (EuclideanSpace ℝ ι) :=
        (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
          (integral_mono (hxi.sub (integrable_const _)).norm (hint_norm.const_mul _) fun v ↦ by
            simpa [Real.norm_eq_abs, ← Real.dist_eq, norm_smul, mul_assoc] using
              hf.dist_le_mul (x + μ • v) x)
    _ ≤ |μ| * Real.sqrt (Fintype.card ι) * (K : ℝ) := by
        rw [integral_const_mul]
        have hnorm : ∫ v : EuclideanSpace ℝ ι, ‖v‖ ∂stdGaussian (EuclideanSpace ℝ ι) ≤
            Real.sqrt (Fintype.card ι) := by
          simpa [finrank_euclideanSpace] using
            (PaperLib.Optimization.integral_norm_stdGaussian_le_sqrt_finrank
              (E := EuclideanSpace ℝ ι))
        exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (by ring)

/-- Pointwise convergence `PaperLib.Optimization.gaussianSmooth μ f x → f x` as `μ → 0` for
continuous `f`. -/
theorem tendsto_gaussianSmooth_nhds_zero {f : EuclideanSpace ℝ ι → ℝ} (hf_cont : Continuous f)
    (hf_growth : HasSubquadraticExpGrowth f) (x : EuclideanSpace ℝ ι) :
    Tendsto (fun μ ↦ PaperLib.Optimization.gaussianSmooth μ f x) (𝓝 0) (𝓝 (f x)) := by
  have hshift_int := fun μ ↦ integrable_shift_stdGaussian μ hf_cont.measurable hf_growth x
  rcases hf_growth with ⟨C, hC, hbound⟩
  let bound : EuclideanSpace ℝ ι → ℝ := fun v ↦ (C * Real.exp (C * ‖x‖)) * Real.exp (C * ‖v‖)
  simpa [PaperLib.Optimization.gaussianSmooth_def] using
    tendsto_integral_filter_of_dominated_convergence
    (F := fun μ v ↦ f (x + μ • v)) (f := fun _ ↦ f x) bound
    (Filter.Eventually.of_forall fun μ ↦ (hshift_int μ).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun μ hμ ↦
      Filter.Eventually.of_forall fun v ↦ by
        have hμ1 : |μ| ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hμ)
        have hnv : ‖x + μ • v‖ ≤ ‖x‖ + ‖v‖ := (norm_add_le _ _).trans (by
          rw [norm_smul, Real.norm_eq_abs]
          linarith [mul_le_mul_of_nonneg_right hμ1 (norm_nonneg v)])
        rw [Real.norm_eq_abs]
        exact (hbound _).trans ((mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnv hC)) hC).trans_eq
          (by simp [bound, mul_add, Real.exp_add, mul_assoc])))
    ((integrable_exp_mul_norm_stdGaussian C).const_mul _)
    (Filter.Eventually.of_forall fun v ↦ by
      have hc : Continuous fun μ : ℝ ↦ f (x + μ • v) :=
        hf_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
      simpa using hc.continuousAt.tendsto (x := 0))

private lemma integral_stdGaussian_eq_haar_conv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} (hμ : μ ≠ 0)
    (Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) (x : EuclideanSpace ℝ ι) :
    ∫ v, Φ v (x + μ • v) ∂stdGaussian (EuclideanSpace ℝ ι) =
      |μ|⁻¹ ^ Fintype.card ι •
        ∫ u, stdGaussianDensity (EuclideanSpace ℝ ι) (μ⁻¹ • (u - x)) • Φ (μ⁻¹ • (u - x)) u := by
  rw [integral_stdGaussian_eq_volume_integral]
  let Ψ : EuclideanSpace ℝ ι → E := fun w ↦
    stdGaussianDensity (EuclideanSpace ℝ ι) (μ⁻¹ • w) • Φ (μ⁻¹ • w) (x + w)
  rw [show (fun v ↦ stdGaussianDensity (EuclideanSpace ℝ ι) v • Φ v (x + μ • v)) =
        fun v ↦ Ψ (μ • v) by ext v; simp [Ψ, inv_smul_smul₀ hμ],
    (volume : Measure (EuclideanSpace ℝ ι)).integral_comp_smul Ψ μ,
    finrank_euclideanSpace, abs_inv, abs_pow, inv_pow]
  congr 1
  simpa only [Ψ, add_sub_cancel_left] using integral_add_left_eq_self (μ := volume)
    (fun u ↦ stdGaussianDensity (EuclideanSpace ℝ ι) (μ⁻¹ • (u - x)) •
      Φ (μ⁻¹ • (u - x)) u) x

theorem gaussianSmooth_eq_integral_stdGaussianDensity {μ : ℝ} (hμ : μ ≠ 0)
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    PaperLib.Optimization.gaussianSmooth μ f x =
      |μ|⁻¹ ^ Fintype.card ι *
        ∫ u, stdGaussianDensity (EuclideanSpace ℝ ι) (μ⁻¹ • (u - x)) * f u := by
  simpa [PaperLib.Optimization.gaussianSmooth_def, smul_eq_mul] using
    integral_stdGaussian_eq_haar_conv hμ (fun _ u ↦ f u) x

private lemma integrable_density_mul_volume {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_growth : HasSubquadraticExpGrowth f) {μ : ℝ} (hμ : μ ≠ 0) (x : EuclideanSpace ℝ ι) :
    Integrable (fun u ↦ stdGaussianDensity (EuclideanSpace ℝ ι) (μ⁻¹ • (u - x)) * f u) volume := by
  have hfi := integrable_shift_stdGaussian μ hf_meas hf_growth x
  rw [stdGaussian_eq_withDensity_stdGaussianDensity] at hfi
  have hvol := (integrable_withDensity_iff
    (f := fun v ↦ ENNReal.ofReal (stdGaussianDensity (EuclideanSpace ℝ ι) v))
    (measurable_stdGaussianDensity (EuclideanSpace ℝ ι)).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hfi
  have hvol' : Integrable
      (fun v ↦ stdGaussianDensity (EuclideanSpace ℝ ι) v * f (x + μ • v)) volume :=
    hvol.congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg (EuclideanSpace ℝ ι) v), mul_comm])
  exact ((hvol'.comp_smul (inv_ne_zero hμ)).comp_sub_right x).congr
    (Filter.Eventually.of_forall fun u ↦ by dsimp only; rw [smul_inv_smul₀ hμ, add_sub_cancel])

private lemma integrable_stdGaussianDensity_volume :
    Integrable (stdGaussianDensity (EuclideanSpace ℝ ι)) volume :=
  (integrable_density_mul_volume measurable_const (.const 1) one_ne_zero 0).congr
    (Filter.Eventually.of_forall fun u ↦ by simp)

private lemma stdGaussianDensity_dom_bound {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ z, |f z| ≤ C * Real.exp (C * ‖z‖)) {μ : ℝ} (hμ : μ ≠ 0)
    (x u w : EuclideanSpace ℝ ι) {A K : ℝ}
    (hw : -‖w‖ ^ 2 / 2 ≤ -(2 / 9 : ℝ) * ‖μ⁻¹ • (u - x)‖ ^ 2 + A) :
    Real.exp (K * ‖μ⁻¹ • (u - x)‖) * stdGaussianDensity (EuclideanSpace ℝ ι) w * |f u| ≤
      C * Real.exp (A + C * ‖x‖ + 18 * (K + C * |μ|) ^ 2 / 7) *
        stdGaussianDensity (EuclideanSpace ℝ ι) ((2 * μ)⁻¹ • (u - x)) := by
  let v : EuclideanSpace ℝ ι := μ⁻¹ • (u - x)
  let B : ℝ := K + C * |μ|
  have hnu : ‖u‖ ≤ ‖x‖ + |μ| * ‖v‖ :=
    (show u = x + μ • v by simp [v, smul_inv_smul₀ hμ]) ▸
      (norm_add_le _ _).trans (by simp [norm_smul])
  have hfu : |f u| ≤ C * Real.exp (C * ‖x‖ + C * |μ| * ‖v‖) :=
    (hfC u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC)
  have hv2 : -‖(2 * μ)⁻¹ • (u - x)‖ ^ 2 / 2 = -‖v‖ ^ 2 / 8 := by
    rw [show (2 * μ)⁻¹ • (u - x) = (2 : ℝ)⁻¹ • v by rw [mul_inv, mul_smul],
      norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  have hexp : K * ‖v‖ + (-‖w‖ ^ 2 / 2) + (C * ‖x‖ + C * |μ| * ‖v‖) ≤
      (A + C * ‖x‖ + 18 * B ^ 2 / 7) + (-‖(2 * μ)⁻¹ • (u - x)‖ ^ 2 / 2) := by
    rw [hv2]
    have hsq : 0 ≤ 7 / 72 * (‖v‖ - 36 * B / 7) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hid : 7 / 72 * (‖v‖ - 36 * B / 7) ^ 2 =
        7 / 72 * ‖v‖ ^ 2 - B * ‖v‖ + 18 * B ^ 2 / 7 := by ring
    have hBv : B * ‖v‖ = K * ‖v‖ + C * |μ| * ‖v‖ := by simp [B]; ring
    linarith
  calc Real.exp (K * ‖v‖) * stdGaussianDensity (EuclideanSpace ℝ ι) w * |f u|
      ≤ Real.exp (K * ‖v‖) * stdGaussianDensity (EuclideanSpace ℝ ι) w *
          (C * Real.exp (C * ‖x‖ + C * |μ| * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hfu
          (mul_nonneg (Real.exp_nonneg _) (stdGaussianDensity_nonneg (EuclideanSpace ℝ ι) w))
    _ = C * (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (K * ‖v‖ + (-‖w‖ ^ 2 / 2) + (C * ‖x‖ + C * |μ| * ‖v‖)) := by
        simp only [stdGaussianDensity_apply, finrank_euclideanSpace, Real.exp_add]; ring
    _ ≤ C * (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp ((A + C * ‖x‖ + 18 * B ^ 2 / 7) + (-‖(2 * μ)⁻¹ • (u - x)‖ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
          (mul_nonneg hC (Real.rpow_pos_of_pos (by positivity) _).le)
    _ = C * Real.exp (A + C * ‖x‖ + 18 * B ^ 2 / 7) *
          stdGaussianDensity (EuclideanSpace ℝ ι) ((2 * μ)⁻¹ • (u - x)) := by
        simp only [stdGaussianDensity_apply, finrank_euclideanSpace, Real.exp_add]; ring

/-- **Zeroth-order spatial gradient** of `PaperLib.Optimization.gaussianSmooth μ f` for nonsmooth
measurable `f`. -/
theorem hasGradientAt_gaussianSmooth {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_growth : HasSubquadraticExpGrowth f) {μ : ℝ} (hμ : μ ≠ 0) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (PaperLib.Optimization.gaussianSmooth μ f)
      (μ⁻¹ • ∫ v, f (x + μ • v) • v ∂stdGaussian (EuclideanSpace ℝ ι)) x := by
  have hFx_int := integrable_density_mul_volume hf_meas hf_growth hμ x
  rcases hf_growth with ⟨C, hC, hfC⟩
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
    fun y u ↦ stdGaussianDensity (EuclideanSpace ℝ ι) (μ⁻¹ • (u - y)) * f u
  let gVec : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun y u ↦ (f u * μ⁻¹ * stdGaussianDensity (EuclideanSpace ℝ ι) (μ⁻¹ • (u - y))) •
      (μ⁻¹ • (u - y))
  let F' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → StrongDual ℝ (EuclideanSpace ℝ ι) :=
    fun y u ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (gVec y u)
  let r : ℝ := |μ|⁻¹
  let C_dom : ℝ := C * Real.exp (r ^ 2 / 2 + C * ‖x‖ + 18 * ((1 : ℝ) + C * |μ|) ^ 2 / 7)
  let M : ℝ := (r * Real.exp r) * C_dom
  let bound : EuclideanSpace ℝ ι → ℝ :=
    fun u ↦ M * stdGaussianDensity (EuclideanSpace ℝ ι) ((2 * μ)⁻¹ • (u - x))
  have hbound_int : Integrable bound volume :=
    ((integrable_stdGaussianDensity_volume.comp_smul
      (inv_ne_zero (mul_ne_zero two_ne_zero hμ))).comp_sub_right x).const_mul M
  have hF_deriv : ∀ u, ∀ y ∈ Metric.ball x 1, HasFDerivAt (fun z ↦ F z u) (F' y u) y := by
    intro u y _
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ μ⁻¹ • (u - z))
        ((-μ⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) y :=
      (((hasFDerivAt_const u y).sub (hasFDerivAt_id y)).const_smul μ⁻¹).congr_fderiv
        (by ext w; simp)
    refine (((hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_stdGaussianDensity (μ⁻¹ • (u - y)))).comp y hlin).mul_const
        (f u)).congr_fderiv ?_
    ext w
    simp only [F', gVec, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right,
      smul_eq_mul]; ring
  have hdom : ∀ u, ∀ y ∈ Metric.ball x 1, ‖F' y u‖ ≤ bound u := by
    intro u y hy
    let v : EuclideanSpace ℝ ι := μ⁻¹ • (u - x)
    let w : EuclideanSpace ℝ ι := μ⁻¹ • (u - y)
    have hyx : ‖x - y‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm'] using hy)
    have hwv : ‖w - v‖ ≤ r := by
      rw [show w - v = μ⁻¹ • (x - y) by simp [w, v, ← smul_sub, sub_sub_sub_cancel_left],
        norm_smul, Real.norm_eq_abs, abs_inv]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (abs_nonneg μ)) hyx
    have hv_le : ‖v‖ ≤ ‖w‖ + r := by
      linarith [show ‖v‖ ≤ ‖w‖ + ‖w - v‖ by simpa using norm_sub_le w (w - v)]
    have hw_le : ‖w‖ ≤ ‖v‖ + r := by
      linarith [show ‖w‖ ≤ ‖v‖ + ‖w - v‖ by simpa using norm_add_le v (w - v)]
    have hw_sq : -‖w‖ ^ 2 / 2 ≤ -(2 / 9 : ℝ) * ‖v‖ ^ 2 + r ^ 2 / 2 := by
      have hv2 : ‖v‖ ^ 2 ≤ (‖w‖ + r) ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) hv_le
      nlinarith [sq_nonneg (2 * ‖w‖ - r)]
    have hw_exp : ‖w‖ ≤ Real.exp r * Real.exp (1 * ‖v‖) := by
      calc ‖w‖ ≤ ‖v‖ + r := hw_le
        _ ≤ Real.exp (‖v‖ + r) := by linarith [Real.add_one_le_exp (‖v‖ + r)]
        _ = Real.exp r * Real.exp (1 * ‖v‖) := by rw [one_mul, add_comm, Real.exp_add]
    have hF'norm : ‖F' y u‖ =
        r * ‖w‖ * (stdGaussianDensity (EuclideanSpace ℝ ι) w * |f u|) := by
      rw [show ‖F' y u‖ = ‖gVec y u‖ from LinearIsometryEquiv.norm_map _ _]
      change ‖(f u * μ⁻¹ * stdGaussianDensity (EuclideanSpace ℝ ι) w) • w‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_inv,
        abs_of_nonneg (stdGaussianDensity_nonneg (EuclideanSpace ℝ ι) w)]; ring
    rw [hF'norm]
    calc r * ‖w‖ * (stdGaussianDensity (EuclideanSpace ℝ ι) w * |f u|)
        ≤ (r * Real.exp r) *
            (Real.exp (1 * ‖v‖) * stdGaussianDensity (EuclideanSpace ℝ ι) w * |f u|) :=
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw_exp (inv_nonneg.mpr (abs_nonneg μ)))
            (mul_nonneg (stdGaussianDensity_nonneg (EuclideanSpace ℝ ι) w)
              (abs_nonneg _))).trans_eq (by ring)
      _ ≤ bound u := (mul_le_mul_of_nonneg_left
          (stdGaussianDensity_dom_bound hC hfC hμ x u w hw_sq) (by positivity)).trans_eq
          (by simp [bound, M, C_dom, mul_assoc])
  have hsub : Measurable fun u : EuclideanSpace ℝ ι ↦ μ⁻¹ • (u - x) :=
    (measurable_id.sub measurable_const).const_smul μ⁻¹
  have hF'_meas : Measurable (F' x) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).continuous.measurable.comp
      (((hf_meas.mul_const μ⁻¹).mul
        ((measurable_stdGaussianDensity (EuclideanSpace ℝ ι)).comp hsub)).smul hsub)
  have hF_meas : ∀ y, AEStronglyMeasurable (F y) volume := fun y ↦
    (((measurable_stdGaussianDensity (EuclideanSpace ℝ ι)).comp
      ((measurable_id.sub measurable_const).const_smul μ⁻¹)).mul hf_meas).aestronglyMeasurable
  have hIntDeriv := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds x zero_lt_one) (Filter.Eventually.of_forall hF_meas)
    hFx_int hF'_meas.aestronglyMeasurable (Filter.Eventually.of_forall hdom) hbound_int
    (Filter.Eventually.of_forall hF_deriv)
  have hgVec_int : Integrable (gVec x) volume := by
    have hF'x_int := hbound_int.mono' hF'_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ hdom u x (Metric.mem_ball_self zero_lt_one))
    simpa [F', Function.comp_def] using
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap.integrable_comp
        hF'x_int
  let cScale : ℝ := |μ|⁻¹ ^ Fintype.card ι
  let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).toContinuousLinearMap
  rw [hasGradientAt_iff_hasFDerivAt,
    show PaperLib.Optimization.gaussianSmooth μ f = fun y ↦ cScale * ∫ u, F y u from
      funext fun y ↦ gaussianSmooth_eq_integral_stdGaussianDensity hμ f y]
  refine (hIntDeriv.const_mul cScale).congr_fderiv ?_
  change cScale • ∫ u, L (gVec x u) =
    L (μ⁻¹ • ∫ v, f (x + μ • v) • v ∂stdGaussian (EuclideanSpace ℝ ι))
  rw [L.integral_comp_comm hgVec_int, ← L.map_smul]; congr 1
  rw [← integral_smul μ⁻¹ (fun v ↦ f (x + μ • v) • v),
    integral_stdGaussian_eq_haar_conv hμ (fun v u ↦ μ⁻¹ • (f u • v)) x]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
    simp only [gVec, smul_smul]; congr 1; ring)

theorem gradient_gaussianSmooth {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_growth : HasSubquadraticExpGrowth f) {μ : ℝ} (hμ : μ ≠ 0) (x : EuclideanSpace ℝ ι) :
    ∇ (PaperLib.Optimization.gaussianSmooth μ f) x =
      μ⁻¹ • ∫ v, f (x + μ • v) • v ∂stdGaussian (EuclideanSpace ℝ ι) :=
  (hasGradientAt_gaussianSmooth hf_meas hf_growth hμ x).gradient

private lemma hasDerivAt_abs_inv_pow {t : ℝ} (ht : t ≠ 0) (d : ℕ) :
    HasDerivAt (fun s : ℝ ↦ |s|⁻¹ ^ d) (-(d : ℝ) * t⁻¹ * |t|⁻¹ ^ d) t := by
  have hpos : ∀ {r : ℝ}, 0 < r →
      HasDerivAt (fun s : ℝ ↦ |s|⁻¹ ^ d) (-(d : ℝ) * r⁻¹ * |r|⁻¹ ^ d) r := by
    intro r hr
    refine (((hasDerivAt_inv hr.ne').pow d).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hr) fun s hs ↦ by simp [abs_of_pos hs])
    rw [abs_of_pos hr]; cases d with
    | zero => simp
    | succ k => push_cast; rw [sq, mul_inv]; ring
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · exact (((hpos (neg_pos.mpr ht_neg)).comp t (hasDerivAt_neg t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp)).congr_deriv (by simp)
  · exact absurd rfl ht
  · exact hpos ht_pos

/-- **Zeroth-order scale derivative** of `t ↦ PaperLib.Optimization.gaussianSmooth t f x`
at `μ ≠ 0`. -/
theorem hasDerivAt_gaussianSmooth_scale_stein {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_growth : HasSubquadraticExpGrowth f) {μ : ℝ} (hμ : μ ≠ 0) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun t ↦ PaperLib.Optimization.gaussianSmooth t f x)
      (μ⁻¹ * ∫ v, (‖v‖ ^ 2 - Fintype.card ι) * f (x + μ • v) ∂stdGaussian (EuclideanSpace ℝ ι))
      μ := by
  let d : ℕ := Fintype.card ι
  have hGμ_int : Integrable
      (fun u ↦ |μ|⁻¹ ^ d * stdGaussianDensity (EuclideanSpace ℝ ι) (μ⁻¹ • (u - x)) * f u)
      volume := by
    simpa [mul_assoc] using
      (integrable_density_mul_volume hf_meas hf_growth hμ x).const_mul (|μ|⁻¹ ^ d)
  rcases hf_growth with ⟨C, hC, hfC⟩
  let G : ℝ → EuclideanSpace ℝ ι → ℝ :=
    fun t u ↦ |t|⁻¹ ^ d * stdGaussianDensity (EuclideanSpace ℝ ι) (t⁻¹ • (u - x)) * f u
  let G' : ℝ → EuclideanSpace ℝ ι → ℝ := fun t u ↦
    t⁻¹ * |t|⁻¹ ^ d * (‖t⁻¹ • (u - x)‖ ^ 2 - (d : ℝ)) *
      stdGaussianDensity (EuclideanSpace ℝ ι) (t⁻¹ • (u - x)) * f u
  let sBall : Set ℝ := Metric.ball μ (|μ| / 2)
  have hs_nhds : sBall ∈ 𝓝 μ := Metric.ball_mem_nhds μ (half_pos (abs_pos.mpr hμ))
  have ht_bounds : ∀ t ∈ sBall, |μ| / 2 < |t| ∧ |t| < 3 * |μ| / 2 := by
    intro t ht
    have hdist : |t - μ| < |μ| / 2 := by simpa [sBall, Metric.mem_ball, Real.dist_eq] using ht
    have h1 : |μ| - |t| ≤ |t - μ| := abs_sub_comm μ t ▸ abs_sub_abs_le_abs_sub μ t
    exact ⟨by linarith, by linarith [abs_sub_abs_le_abs_sub t μ]⟩
  let P : ℝ := 2 * |μ|⁻¹ * (2 * |μ|⁻¹) ^ d * (4 + (d : ℝ))
  let C_dom : ℝ := C * Real.exp (0 + C * ‖x‖ + 18 * ((2 : ℝ) + C * |μ|) ^ 2 / 7)
  let M : ℝ := P * C_dom
  let bound : EuclideanSpace ℝ ι → ℝ :=
    fun u ↦ M * stdGaussianDensity (EuclideanSpace ℝ ι) ((2 * μ)⁻¹ • (u - x))
  have hbound_int : Integrable bound volume :=
    ((integrable_stdGaussianDensity_volume.comp_smul
      (inv_ne_zero (mul_ne_zero two_ne_zero hμ))).comp_sub_right x).const_mul M
  have hG_deriv : ∀ u, ∀ t ∈ sBall, HasDerivAt (fun r ↦ G r u) (G' t u) t := by
    intro u t ht
    have ht_ne : t ≠ 0 := abs_pos.mp ((half_pos (abs_pos.mpr hμ)).trans (ht_bounds t ht).1)
    let c₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)
    have hexp_arg : HasDerivAt (fun r : ℝ ↦ -(r⁻¹ ^ 2 * (‖u - x‖ ^ 2 / 2)))
        (t⁻¹ * ‖t⁻¹ • (u - x)‖ ^ 2) t :=
      ((((hasDerivAt_inv ht_ne).pow 2).mul_const (‖u - x‖ ^ 2 / 2)).neg).congr_deriv
        (by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq t, mul_inv]; ring)
    have hd2 : HasDerivAt (fun r ↦ stdGaussianDensity (EuclideanSpace ℝ ι) (r⁻¹ • (u - x)))
        (t⁻¹ * ‖t⁻¹ • (u - x)‖ ^ 2 *
          stdGaussianDensity (EuclideanSpace ℝ ι) (t⁻¹ • (u - x))) t := by
      rw [show (fun r : ℝ ↦ stdGaussianDensity (EuclideanSpace ℝ ι) (r⁻¹ • (u - x))) =
          fun r ↦ c₀ * Real.exp (-(r⁻¹ ^ 2 * (‖u - x‖ ^ 2 / 2))) by
        ext r; simp only [stdGaussianDensity_apply, finrank_euclideanSpace, c₀, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs]
        ring_nf]
      exact (hexp_arg.exp.const_mul c₀).congr_deriv (by
        simp only [stdGaussianDensity_apply, finrank_euclideanSpace, c₀, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs]
        ring_nf)
    exact (((hasDerivAt_abs_inv_pow ht_ne d).mul hd2).mul_const (f u)).congr_deriv
      (by simp only [G']; ring)
  have hdom : ∀ u, ∀ t ∈ sBall, ‖G' t u‖ ≤ bound u := by
    intro u t ht
    obtain ⟨ht_lo, ht_hi⟩ := ht_bounds t ht
    have hμ_pos : 0 < |μ| := abs_pos.mpr hμ
    have ht_pos : 0 < |t| := (half_pos hμ_pos).trans ht_lo
    have ht_inv_le : |t|⁻¹ ≤ 2 * |μ|⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ ht_pos]
      have h1 := mul_le_mul_of_nonneg_right (show |μ| ≤ 2 * |t| by linarith)
        (inv_nonneg.mpr hμ_pos.le)
      rw [mul_inv_cancel₀ hμ_pos.ne'] at h1; linarith
    let v : EuclideanSpace ℝ ι := μ⁻¹ • (u - x)
    let w : EuclideanSpace ℝ ι := t⁻¹ • (u - x)
    have htw : |t| * ‖w‖ = |μ| * ‖v‖ := by
      simpa [norm_smul] using congr_arg norm
        (show t • w = μ • v by simp [w, v, smul_inv_smul₀ (abs_pos.mp ht_pos), smul_inv_smul₀ hμ])
    have hw_le : ‖w‖ ≤ 2 * ‖v‖ := by nlinarith [norm_nonneg v, norm_nonneg w]
    have hw_ge : 2 / 3 * ‖v‖ ≤ ‖w‖ := by nlinarith [norm_nonneg v, norm_nonneg w]
    have hw_sq : -‖w‖ ^ 2 / 2 ≤ -(2 / 9 : ℝ) * ‖v‖ ^ 2 + 0 := by
      have := sq_le_sq' (by linarith [norm_nonneg v, norm_nonneg w]) hw_ge; linarith
    have hpoly : |‖w‖ ^ 2 - (d : ℝ)| ≤ (4 + (d : ℝ)) * Real.exp (2 * ‖v‖) := by
      have h1 : |‖w‖ ^ 2 - (d : ℝ)| ≤ ‖w‖ ^ 2 + (d : ℝ) := (abs_sub _ _).trans
        (by rw [abs_of_nonneg (sq_nonneg ‖w‖), abs_of_nonneg (Nat.cast_nonneg d)])
      have h2 : ‖w‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
        have := sq_le_sq' (by linarith [norm_nonneg w, norm_nonneg v]) hw_le; linarith
      have hv_exp : ‖v‖ ^ 2 ≤ Real.exp (2 * ‖v‖) := by
        rw [sq, two_mul, Real.exp_add]
        exact mul_self_le_mul_self (norm_nonneg v) (by linarith [Real.add_one_le_exp ‖v‖])
      nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 2 * ‖v‖ by positivity),
        Nat.cast_nonneg (α := ℝ) d]
    have hpref : |t|⁻¹ * |t|⁻¹ ^ d ≤ 2 * |μ|⁻¹ * (2 * |μ|⁻¹) ^ d :=
      mul_le_mul ht_inv_le (pow_le_pow_left₀ (inv_nonneg.mpr ht_pos.le) ht_inv_le d)
        (pow_nonneg (inv_nonneg.mpr ht_pos.le) d) (by positivity)
    rw [Real.norm_eq_abs, show |G' t u| =
        ((|t|⁻¹ * |t|⁻¹ ^ d) * |‖w‖ ^ 2 - (d : ℝ)|) *
          (stdGaussianDensity (EuclideanSpace ℝ ι) w * |f u|) by
      change |t⁻¹ * |t|⁻¹ ^ d * (‖w‖ ^ 2 - (d : ℝ)) *
        stdGaussianDensity (EuclideanSpace ℝ ι) w * f u| = _
      simp only [abs_mul, abs_inv, abs_pow, abs_abs,
        abs_of_nonneg (stdGaussianDensity_nonneg (EuclideanSpace ℝ ι) w)]
      ring]
    calc ((|t|⁻¹ * |t|⁻¹ ^ d) * |‖w‖ ^ 2 - (d : ℝ)|) *
          (stdGaussianDensity (EuclideanSpace ℝ ι) w * |f u|)
        ≤ P * (Real.exp (2 * ‖v‖) * stdGaussianDensity (EuclideanSpace ℝ ι) w * |f u|) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul hpref hpoly (abs_nonneg _) (by positivity))
            (mul_nonneg (stdGaussianDensity_nonneg (EuclideanSpace ℝ ι) w)
              (abs_nonneg _))).trans_eq (by simp [P]; ring)
      _ ≤ bound u := (mul_le_mul_of_nonneg_left
          (stdGaussianDensity_dom_bound hC hfC hμ x u w hw_sq) (by positivity)).trans_eq
          (by simp [bound, M, C_dom, mul_assoc])
  have hsub : Measurable fun u : EuclideanSpace ℝ ι ↦ μ⁻¹ • (u - x) :=
    (measurable_id.sub measurable_const).const_smul μ⁻¹
  have hG'_meas : Measurable (G' μ) :=
    (((measurable_const.mul (((measurable_norm.comp hsub).pow_const 2).sub
      measurable_const)).mul
        ((measurable_stdGaussianDensity (EuclideanSpace ℝ ι)).comp hsub)).mul hf_meas)
  have hG_meas : ∀ t, AEStronglyMeasurable (G t) volume := fun t ↦
    ((((measurable_stdGaussianDensity (EuclideanSpace ℝ ι)).comp
      ((measurable_id.sub measurable_const).const_smul t⁻¹)).const_mul
        (|t|⁻¹ ^ d)).mul hf_meas).aestronglyMeasurable
  have hIntDeriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
    hs_nhds (Filter.Eventually.of_forall hG_meas) hGμ_int hG'_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall hdom) hbound_int (Filter.Eventually.of_forall hG_deriv)).2
  have heq_loc :
      (fun t ↦ PaperLib.Optimization.gaussianSmooth t f x) =ᶠ[𝓝 μ] fun t ↦ ∫ u, G t u :=
    Filter.eventually_of_mem hs_nhds fun t ht ↦ by
      have ht_ne : t ≠ 0 := abs_pos.mp ((half_pos (abs_pos.mpr hμ)).trans (ht_bounds t ht).1)
      dsimp only
      rw [gaussianSmooth_eq_integral_stdGaussianDensity ht_ne f x, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [G, d, mul_assoc])
  refine (hIntDeriv.congr_of_eventuallyEq heq_loc).congr_deriv ?_
  rw [← integral_const_mul,
    integral_stdGaussian_eq_haar_conv hμ (fun v u ↦ μ⁻¹ * ((‖v‖ ^ 2 - (d : ℝ)) * f u)) x]
  simp only [d, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp only [G', d]; ring)

theorem deriv_gaussianSmooth_scale_stein {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_growth : HasSubquadraticExpGrowth f) {μ : ℝ} (hμ : μ ≠ 0) (x : EuclideanSpace ℝ ι) :
    deriv (fun t ↦ PaperLib.Optimization.gaussianSmooth t f x) μ =
      μ⁻¹ * ∫ v, (‖v‖ ^ 2 - Fintype.card ι) * f (x + μ • v) ∂stdGaussian (EuclideanSpace ℝ ι) :=
  (hasDerivAt_gaussianSmooth_scale_stein hf_meas hf_growth hμ x).deriv

/-- For `C¹` objectives,
`∇ (PaperLib.Optimization.gaussianSmooth μ f) x = ∫ v, ∇ f (x + μ • v) ∂stdGaussian` for all
`μ : ℝ`. -/
theorem gradient_gaussianSmooth_eq_integral_gradient {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_growth : HasSubquadraticExpGrowth f)
    (hgrad_growth : HasSubquadraticExpGrowth (fun x ↦ ‖∇ f x‖))
    (μ : ℝ) (x : EuclideanSpace ℝ ι) :
    ∇ (PaperLib.Optimization.gaussianSmooth μ f) x =
      ∫ v, ∇ f (x + μ • v) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [show PaperLib.Optimization.gaussianSmooth 0 f = f from
      funext fun y ↦ PaperLib.Optimization.gaussianSmooth_zero f y]
    simp
  · rw [gradient_gaussianSmooth hf.continuous.measurable hf_growth hμ x]
    let g : EuclideanSpace ℝ ι → ℝ := fun v ↦ f (x + μ • v)
    let A := μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)
    have hg_cd : ContDiff ℝ 1 g := hf.comp (contDiff_const.add (contDiff_id.const_smul μ))
    have hg_growth : HasSubquadraticExpGrowth g := by
      simpa [g, A, add_comm] using hf_growth.comp_affine A x
    have hg_grad : ∀ v, ∇ g v = μ • ∇ f (x + μ • v) := by
      intro v; refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
      have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ x + μ • w) A v := by
        simpa [A] using ((hasFDerivAt_id (𝕜 := ℝ) v).const_smul μ).const_add x
      have hfAt := hasGradientAt_iff_hasFDerivAt.mp
        ((hf.contDiffAt.differentiableAt one_ne_zero).hasGradientAt (x := x + μ • v))
      exact (hfAt.comp v hlin).congr_fderiv (by ext w; simp [A])
    have hg_grad_growth : HasSubquadraticExpGrowth (fun v ↦ ‖∇ g v‖) := by
      have hdom : HasSubquadraticExpGrowth (fun v ↦ |μ| * ‖∇ f (x + μ • v)‖) := by
        simpa [A, add_comm] using (hgrad_growth.comp_affine A x).smul |μ|
      exact hasSubquadraticExpGrowth_of_norm_le hdom fun v ↦ by simp [hg_grad v, norm_smul]
    rw [stein_first_order_vec hg_cd hg_growth hg_grad_growth]
    simp only [hg_grad, integral_smul, inv_smul_smul₀ hμ]

/-- Exact Gaussian smoothing of the squared norm:
`PaperLib.Optimization.gaussianSmooth μ (‖·‖²) x = ‖x‖² + μ² |ι|`. -/
theorem gaussianSmooth_norm_sq (μ : ℝ) (x : EuclideanSpace ℝ ι) :
    PaperLib.Optimization.gaussianSmooth μ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x =
      ‖x‖ ^ 2 + μ ^ 2 * Fintype.card ι := by
  have hexpand : (fun v : EuclideanSpace ℝ ι ↦ ‖x + μ • v‖ ^ 2) =
      fun v ↦ (‖x‖ ^ 2 + 2 * μ * ⟪x, v⟫_ℝ) + μ ^ 2 * ‖v‖ ^ 2 := by
    ext v
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) x
  have hint_inner : Integrable (fun v : EuclideanSpace ℝ ι ↦ ⟪x, v⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ ι)) := L.integrable_comp IsGaussian.integrable_id
  have hint_sq := (HasSubquadraticExpGrowth.pow_norm (ι := ι) 2).integrable_stdGaussian
    (continuous_norm.pow 2).aestronglyMeasurable
  have h1 := integral_add ((integrable_const (‖x‖ ^ 2)).add (hint_inner.const_mul (2 * μ)))
    (hint_sq.const_mul (μ ^ 2))
  have h2 := integral_add (integrable_const (‖x‖ ^ 2)) (hint_inner.const_mul (2 * μ))
  simp only [Pi.add_apply] at h1 h2
  rw [PaperLib.Optimization.gaussianSmooth_def, hexpand, h1, h2, integral_const,
    integral_const_mul, integral_const_mul, PaperLib.Optimization.integral_norm_sq_stdGaussian,
    finrank_euclideanSpace,
    show ∫ v : EuclideanSpace ℝ ι, ⟪x, v⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ ι) = 0 from
      integral_strongDual_stdGaussian L]
  simp

theorem differentiableAt_gaussianSmooth_norm_zero {μ : ℝ} (hμ : μ ≠ 0) :
    DifferentiableAt ℝ
      (PaperLib.Optimization.gaussianSmooth μ (fun x : EuclideanSpace ℝ ι ↦ ‖x‖)) 0 := by
  have hgrowth : HasSubquadraticExpGrowth (fun x : EuclideanSpace ℝ ι ↦ ‖x‖) := by
    simpa using HasSubquadraticExpGrowth.pow_norm (ι := ι) 1
  exact (hasGradientAt_gaussianSmooth continuous_norm.measurable hgrowth hμ 0).differentiableAt

theorem not_differentiableAt_norm_zero_fin1 :
    ¬ DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖) 0 :=
  not_differentiableAt_norm_zero (EuclideanSpace ℝ (Fin 1))

end GaussianSmoothing

end Optimization
