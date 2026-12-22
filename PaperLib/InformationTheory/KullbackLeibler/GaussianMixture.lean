/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Divergence Bounds for Symmetric Two-Component Multivariate Gaussian Mixtures

This module develops Radon–Nikodym densities, exact Pearson `χ²`-divergence formulas, and
non-asymptotic Kullback–Leibler upper bounds for symmetric two-component multivariate Gaussian
mixtures `symmGaussianMixture μ S = (2⁻¹ : ℝ≥0) • multivariateGaussian μ S +`
`(2⁻¹ : ℝ≥0) • multivariateGaussian (-μ) S` on `EuclideanSpace ℝ ι` against centered isotropic
Gaussian references `multivariateGaussian 0 (v • 1)` (`0 < v`). All results compile under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `InformationTheory.symmGaussianMixture`: symmetric two-component multivariate Gaussian mixture
  `(2⁻¹ : ℝ≥0) • multivariateGaussian μ S + (2⁻¹ : ℝ≥0) • multivariateGaussian (-μ) S`.

## Main results

* `InformationTheory.symmGaussianMixture_def`, `InformationTheory.symmGaussianMixture_zero`,
  `InformationTheory.symmGaussianMixture_neg`,
  `InformationTheory.symmGaussianMixture_eq_multivariateGaussianMixtureMeasure`,
  `InformationTheory.instIsProbabilityMeasureSymmGaussianMixture`: definitional unfolding,
  zero/negation symmetries, `TauCeti.Probability` mixture bridge, and probability-measure instance.
* `InformationTheory.symmGaussianMixture_smul_one_eq_withDensity`,
  `InformationTheory.symmGaussianMixture_smul_one_absolutelyContinuous`,
  `InformationTheory.rnDeriv_symmGaussianMixture_smul_one_ae`: isotropic density representation,
  absolute continuity, and Radon–Nikodym derivative
  `x ↦ exp (-‖μ‖ ^ 2 / (2 * v)) * cosh (⟪μ, x⟫ / v)` against `multivariateGaussian 0 (v • 1)`.
* `InformationTheory.chiSqDiv_symmGaussianMixture_smul_one`,
  `InformationTheory.toReal_chiSqDiv_symmGaussianMixture_smul_one`: exact Pearson `χ²`-divergence
  `Real.cosh (‖μ‖ ^ 2 / v) - 1`.
* `InformationTheory.cosh_sub_one_le_sq`: quadratic bound `Real.cosh u - 1 ≤ u ^ 2` for `|u| ≤ 1`.
* `InformationTheory.klDiv_symmGaussianMixture_smul_one_le_cosh`,
  `InformationTheory.klDiv_symmGaussianMixture_smul_one_le_log_cosh`,
  `InformationTheory.klDiv_symmGaussianMixture_smul_one_le_sq`,
  `InformationTheory.klDiv_symmGaussianMixture_smul_one_ne_top`: hyperbolic cosine, logarithmic
  hyperbolic cosine, and local quadratic relative-entropy upper bounds.
* `InformationTheory.symmGaussianMixture_single_one_witness`,
  `InformationTheory.not_cosh_sub_one_le_sq_four`,
  `InformationTheory.not_chiSqDiv_symmGaussianMixture_single_two_le_sq`: nontrivial bivariate
  witness and sharpness counterexamples showing that `|u| ≤ 1` cannot be omitted.

## References

* Alexandre B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2008
  (`doi:10.1007/b13794`).
* Igal Sason and Sergio Verdú, "$f$-Divergence Inequalities", *IEEE Transactions on Information
  Theory*, 2016 (`doi:10.1109/tit.2016.2603151`).
* Martin J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019 (`doi:10.1017/9781108627771`).
* Abhinav Chakraborty, Subha Maity, *The Statistical Cost of Adaptation in Multi-Source Transfer
  Learning*, arXiv:2605.09471 (2026) (source licensed under CC BY 4.0).

## Tags

Gaussian mixture, Kullback-Leibler divergence, chi-squared divergence, Radon-Nikodym derivative
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace InformationTheory

/-! ### 1. Symmetric two-component multivariate Gaussian mixtures -/

section SymmGaussianMixture

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symmetric two-component multivariate Gaussian mixture on `EuclideanSpace ℝ ι` with mean
offsets `±μ` and common covariance matrix `S`:
`(2⁻¹ : ℝ≥0) • multivariateGaussian μ S + (2⁻¹ : ℝ≥0) • multivariateGaussian (-μ) S`. -/
noncomputable def symmGaussianMixture (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  (2⁻¹ : ℝ≥0) • multivariateGaussian μ S + (2⁻¹ : ℝ≥0) • multivariateGaussian (-μ) S

/-- Definitional unfolding of `symmGaussianMixture`. -/
theorem symmGaussianMixture_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    symmGaussianMixture μ S =
      (2⁻¹ : ℝ≥0) • multivariateGaussian μ S + (2⁻¹ : ℝ≥0) • multivariateGaussian (-μ) S :=
  (rfl)

/-- Every symmetric two-component multivariate Gaussian mixture is a Borel probability measure on
`EuclideanSpace ℝ ι`. -/
instance instIsProbabilityMeasureSymmGaussianMixture (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : IsProbabilityMeasure (symmGaussianMixture μ S) where
  measure_univ := by
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
    rw [symmGaussianMixture_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      ← add_smul, hhalf, one_smul]

/-- At zero offset `μ = 0`, `symmGaussianMixture 0 S` collapses to `multivariateGaussian 0 S`. -/
@[simp, grind =]
theorem symmGaussianMixture_zero (S : Matrix ι ι ℝ) :
    symmGaussianMixture (0 : EuclideanSpace ℝ ι) S = multivariateGaussian 0 S := by
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
  rw [symmGaussianMixture_def, neg_zero, ← add_smul, hhalf, one_smul]

/-- Negating the mean offset leaves `symmGaussianMixture μ S` invariant. -/
@[simp, grind =]
theorem symmGaussianMixture_neg (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    symmGaussianMixture (-μ) S = symmGaussianMixture μ S := by
  rw [symmGaussianMixture_def, neg_neg, add_comm, ← symmGaussianMixture_def]

/-- Bridge identifying `symmGaussianMixture μ S` with `TauCeti.Probability`'s finite multivariate
Gaussian mixture over `Bool` with equal weights `2⁻¹`. -/
theorem symmGaussianMixture_eq_multivariateGaussianMixtureMeasure
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    symmGaussianMixture μ S =
      multivariateGaussianMixtureMeasure
        (Convexity.StdSimplex.duple (s := (2⁻¹ : ℝ≥0)) (t := (2⁻¹ : ℝ≥0))
          true false zero_le zero_le (by norm_num))
        (fun b ↦ if b then μ else -μ) (fun _ ↦ S) := by
  let p : Convexity.StdSimplex ℝ≥0 Bool :=
    Convexity.StdSimplex.duple (s := (2⁻¹ : ℝ≥0)) (t := (2⁻¹ : ℝ≥0))
      true false zero_le zero_le (by norm_num)
  have htrue : p.weights true = (2⁻¹ : ℝ≥0) := by simp [p]
  have hfalse : p.weights false = (2⁻¹ : ℝ≥0) := by simp [p]
  rw [symmGaussianMixture_def, multivariateGaussianMixtureMeasure_def, Fintype.sum_bool,
    htrue, hfalse]
  rfl

end SymmGaussianMixture

/-! ### 2. Radon–Nikodym derivative, chi-squared divergence, and KL upper bounds -/

section DivergenceBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma posDef_smul_one {v : ℝ} (hv : 0 < v) : (v • (1 : Matrix ι ι ℝ)).PosDef :=
  Matrix.PosDef.one.smul hv

private lemma inv_smul_one {v : ℝ} (hv : v ≠ 0) :
    (v • (1 : Matrix ι ι ℝ))⁻¹ = v⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hv, one_smul]

private lemma inner_smul_one_toEuclideanLin (c : ℝ) (z : EuclideanSpace ℝ ι) :
    ⟪z, (c • (1 : Matrix ι ι ℝ)).toEuclideanLin z⟫ = c * ‖z‖ ^ 2 := by
  rw [map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq]

private lemma inner_inv_smul_one_toEuclideanLin {v : ℝ} (hv : v ≠ 0)
    (z : EuclideanSpace ℝ ι) :
    ⟪z, (v • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin z⟫ = v⁻¹ * ‖z‖ ^ 2 := by
  rw [inv_smul_one hv, inner_smul_one_toEuclideanLin]

private lemma half_add_half_multivariateGaussianPDFReal_smul_one
    (μ : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) (x : EuclideanSpace ℝ ι) :
    2⁻¹ * multivariateGaussianPDFReal μ (v • 1) x +
        2⁻¹ * multivariateGaussianPDFReal (-μ) (v • 1) x =
      multivariateGaussianPDFReal 0 (v • 1) x *
        (Real.exp (-‖μ‖ ^ 2 / (2 * v)) * Real.cosh (⟪μ, x⟫ / v)) := by
  have hv0 : v ≠ 0 := hv.ne'
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def]
  dsimp only
  rw [sub_zero, inner_inv_smul_one_toEuclideanLin hv0 (x - μ),
    inner_inv_smul_one_toEuclideanLin hv0 (x - (-μ)),
    inner_inv_smul_one_toEuclideanLin hv0 x, sub_neg_eq_add,
    norm_sub_sq_real, norm_add_sq_real, Real.cosh_eq]
  have h1 : -(v⁻¹ * (‖x‖ ^ 2 - 2 * ⟪x, μ⟫ + ‖μ‖ ^ 2)) / 2 =
      -(v⁻¹ * ‖x‖ ^ 2) / 2 + (-‖μ‖ ^ 2 / (2 * v)) + ⟪μ, x⟫ / v := by
    rw [real_inner_comm]; field_simp [hv0]; ring
  have h2 : -(v⁻¹ * (‖x‖ ^ 2 + 2 * ⟪x, μ⟫ + ‖μ‖ ^ 2)) / 2 =
      -(v⁻¹ * ‖x‖ ^ 2) / 2 + (-‖μ‖ ^ 2 / (2 * v)) + -(⟪μ, x⟫ / v) := by
    rw [real_inner_comm]; field_simp [hv0]; ring
  rw [h1, h2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  ring

omit [DecidableEq ι] in
private lemma measurable_tilt_cosh (μ : EuclideanSpace ℝ ι) (v : ℝ) :
    Measurable fun x : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (Real.exp (-‖μ‖ ^ 2 / (2 * v)) * Real.cosh (⟪μ, x⟫ / v)) :=
  ((Continuous.inner continuous_const continuous_id).div_const v).measurable.cosh.const_mul
    _ |>.ennreal_ofReal

/-- Density representation of `symmGaussianMixture μ (v • 1)` with respect to
`multivariateGaussian 0 (v • 1)` for `0 < v`. -/
theorem symmGaussianMixture_smul_one_eq_withDensity (μ : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) :
    symmGaussianMixture μ (v • 1) =
      (multivariateGaussian 0 (v • 1)).withDensity fun x ↦
        ENNReal.ofReal (Real.exp (-‖μ‖ ^ 2 / (2 * v)) * Real.cosh (⟪μ, x⟫ / v)) := by
  have hS : (v • (1 : Matrix ι ι ℝ)).PosDef := posDef_smul_one hv
  have hvol₀ : multivariateGaussian (0 : EuclideanSpace ℝ ι) (v • 1) =
      volume.withDensity (multivariateGaussianPDF 0 (v • 1)) :=
    multivariateGaussian_eq_withDensity hS 0
  have hvol_pos : multivariateGaussian μ (v • 1) =
      volume.withDensity (multivariateGaussianPDF μ (v • 1)) :=
    multivariateGaussian_eq_withDensity hS μ
  have hvol_neg : multivariateGaussian (-μ) (v • 1) =
      volume.withDensity (multivariateGaussianPDF (-μ) (v • 1)) :=
    multivariateGaussian_eq_withDensity hS (-μ)
  rw [symmGaussianMixture_def, hvol_pos, hvol_neg, hvol₀,
    ← withDensity_mul _ (measurable_multivariateGaussianPDF 0 (v • 1)) (measurable_tilt_cosh μ v)]
  have hhalf_coe : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by simp
  change ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • volume.withDensity (multivariateGaussianPDF μ (v • 1)) +
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • volume.withDensity (multivariateGaussianPDF (-μ) (v • 1)) = _
  rw [← withDensity_smul ((2⁻¹ : ℝ≥0) : ℝ≥0∞) (measurable_multivariateGaussianPDF μ (v • 1)),
    ← withDensity_smul ((2⁻¹ : ℝ≥0) : ℝ≥0∞) (measurable_multivariateGaussianPDF (-μ) (v • 1)),
    ← withDensity_add_left ((measurable_multivariateGaussianPDF μ (v • 1)).const_smul _)]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, multivariateGaussianPDF_def,
    hhalf_coe]
  rw [← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (multivariateGaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (by norm_num) (multivariateGaussianPDFReal_nonneg _ _ _)),
    ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
    half_add_half_multivariateGaussianPDFReal_smul_one μ hv x]

/-- For `0 < v`, `symmGaussianMixture μ (v • 1)` is absolutely continuous with respect to the
centered isotropic reference `multivariateGaussian 0 (v • 1)`. -/
theorem symmGaussianMixture_smul_one_absolutelyContinuous (μ : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) :
    symmGaussianMixture μ (v • 1) ≪ multivariateGaussian 0 (v • 1) := by
  rw [symmGaussianMixture_smul_one_eq_withDensity μ hv]
  exact withDensity_absolutelyContinuous _ _

/-- For `0 < v`, the Radon–Nikodym derivative of `symmGaussianMixture μ (v • 1)` with respect to
`multivariateGaussian 0 (v • 1)` agrees almost everywhere under `multivariateGaussian 0 (v • 1)`
with `x ↦ ENNReal.ofReal (Real.exp (-‖μ‖ ^ 2 / (2 * v)) * Real.cosh (⟪μ, x⟫ / v))`. -/
theorem rnDeriv_symmGaussianMixture_smul_one_ae (μ : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) :
    (symmGaussianMixture μ (v • 1)).rnDeriv (multivariateGaussian 0 (v • 1)) =ᵐ[
        multivariateGaussian 0 (v • 1)]
      fun x ↦ ENNReal.ofReal (Real.exp (-‖μ‖ ^ 2 / (2 * v)) * Real.cosh (⟪μ, x⟫ / v)) := by
  rw [symmGaussianMixture_smul_one_eq_withDensity μ hv]
  exact Measure.rnDeriv_withDensity _ (measurable_tilt_cosh μ v)

private lemma cosh_sq_eq_half_one_add_half_add (u : ℝ) :
    Real.cosh u ^ 2 = (1 + (Real.exp (2 * u) + Real.exp (-2 * u)) / 2) / 2 := by
  have h2u : Real.cosh u ^ 2 = (1 + Real.cosh (2 * u)) / 2 := by
    linarith [Real.cosh_sq u, Real.cosh_two_mul u]
  rw [h2u, Real.cosh_eq, neg_mul]

private lemma integrable_exp_mul_inner_smul_one (μ : EuclideanSpace ℝ ι) (v t : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (t * ⟪μ, x⟫))
      (multivariateGaussian 0 (v • 1)) :=
  integrable_of_mem_integrableExpSet
    (by rw [integrableExpSet_inner_multivariateGaussian]; trivial)

private lemma integral_exp_mul_inner_smul_one (μ : EuclideanSpace ℝ ι) {v : ℝ}
    (hv : 0 < v) (t : ℝ) :
    ∫ x : EuclideanSpace ℝ ι, Real.exp (t * ⟪μ, x⟫) ∂multivariateGaussian 0 (v • 1) =
      Real.exp (t ^ 2 / 2 * (v * ‖μ‖ ^ 2)) := by
  have hS : (v • (1 : Matrix ι ι ℝ)).PosSemidef := (posDef_smul_one hv).posSemidef
  have hmgf := mgf_inner_multivariateGaussian (ι := ι) 0 μ hS t
  change ∫ x, Real.exp (t * ⟪μ, x⟫) ∂multivariateGaussian 0 (v • 1) = _ at hmgf
  rw [hmgf, inner_zero_right, mul_zero, zero_add, inner_smul_one_toEuclideanLin]

private noncomputable def symmTilt (μ : EuclideanSpace ℝ ι) (v : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-‖μ‖ ^ 2 / (2 * v)) * Real.cosh (⟪μ, x⟫ / v)

omit [DecidableEq ι] in
private lemma symmTilt_nonneg (μ : EuclideanSpace ℝ ι) (v : ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ symmTilt μ v x :=
  mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le

omit [DecidableEq ι] in
private lemma symmTilt_eq (μ : EuclideanSpace ℝ ι) (v : ℝ) (x : EuclideanSpace ℝ ι) :
    symmTilt μ v x = Real.exp (-‖μ‖ ^ 2 / (2 * v)) * 2⁻¹ *
      (Real.exp (v⁻¹ * ⟪μ, x⟫) + Real.exp ((-v⁻¹) * ⟪μ, x⟫)) := by
  simp only [symmTilt, Real.cosh_eq]
  rw [show ⟪μ, x⟫ / v = v⁻¹ * ⟪μ, x⟫ by ring, show -(v⁻¹ * ⟪μ, x⟫) = (-v⁻¹) * ⟪μ, x⟫ by ring]
  ring

omit [DecidableEq ι] in
private lemma symmTilt_sq_eq (μ : EuclideanSpace ℝ ι) (v : ℝ) (x : EuclideanSpace ℝ ι) :
    symmTilt μ v x ^ 2 = Real.exp (-‖μ‖ ^ 2 / v) * 2⁻¹ *
      (1 + (Real.exp ((2 * v⁻¹) * ⟪μ, x⟫) + Real.exp ((-2 * v⁻¹) * ⟪μ, x⟫)) / 2) := by
  dsimp only [symmTilt]
  rw [mul_pow, cosh_sq_eq_half_one_add_half_add]
  have hexp2 : Real.exp (-‖μ‖ ^ 2 / (2 * v)) ^ 2 = Real.exp (-‖μ‖ ^ 2 / v) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hu1 : 2 * (⟪μ, x⟫ / v) = (2 * v⁻¹) * ⟪μ, x⟫ := by ring
  have hu2 : -2 * (⟪μ, x⟫ / v) = (-2 * v⁻¹) * ⟪μ, x⟫ := by ring
  rw [hexp2, hu1, hu2]
  ring

private lemma integrable_symmTilt (μ : EuclideanSpace ℝ ι) (v : ℝ) :
    Integrable (symmTilt μ v) (multivariateGaussian 0 (v • 1)) := by
  rw [show symmTilt μ v = fun x ↦ Real.exp (-‖μ‖ ^ 2 / (2 * v)) * 2⁻¹ *
      (Real.exp (v⁻¹ * ⟪μ, x⟫) + Real.exp ((-v⁻¹) * ⟪μ, x⟫)) from funext (symmTilt_eq μ v)]
  exact ((integrable_exp_mul_inner_smul_one μ v v⁻¹).add
    (integrable_exp_mul_inner_smul_one μ v (-v⁻¹))).const_mul _

private lemma integral_symmTilt (μ : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) :
    ∫ x : EuclideanSpace ℝ ι, symmTilt μ v x ∂multivariateGaussian 0 (v • 1) = 1 := by
  have hv0 : v ≠ 0 := hv.ne'
  rw [show symmTilt μ v = fun x ↦ Real.exp (-‖μ‖ ^ 2 / (2 * v)) * 2⁻¹ *
      (Real.exp (v⁻¹ * ⟪μ, x⟫) + Real.exp ((-v⁻¹) * ⟪μ, x⟫)) from funext (symmTilt_eq μ v),
    integral_const_mul, integral_add (integrable_exp_mul_inner_smul_one μ v v⁻¹)
      (integrable_exp_mul_inner_smul_one μ v (-v⁻¹)),
    integral_exp_mul_inner_smul_one μ hv v⁻¹, integral_exp_mul_inner_smul_one μ hv (-v⁻¹)]
  have hpow : (v⁻¹) ^ 2 / 2 * (v * ‖μ‖ ^ 2) = ‖μ‖ ^ 2 / (2 * v) := by field_simp [hv0]
  have hpow' : (-v⁻¹) ^ 2 / 2 * (v * ‖μ‖ ^ 2) = ‖μ‖ ^ 2 / (2 * v) := by field_simp [hv0]
  rw [hpow, hpow']
  have hexp : Real.exp (-‖μ‖ ^ 2 / (2 * v)) * Real.exp (‖μ‖ ^ 2 / (2 * v)) = 1 := by
    rw [← Real.exp_add]; simp [neg_div]
  linear_combination hexp

private lemma integrable_symmTilt_sq (μ : EuclideanSpace ℝ ι) (v : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ symmTilt μ v x ^ 2)
      (multivariateGaussian 0 (v • 1)) := by
  rw [show (fun x ↦ symmTilt μ v x ^ 2) = fun x ↦ Real.exp (-‖μ‖ ^ 2 / v) * 2⁻¹ *
      (1 + (Real.exp ((2 * v⁻¹) * ⟪μ, x⟫) + Real.exp ((-2 * v⁻¹) * ⟪μ, x⟫)) / 2) from
    funext (symmTilt_sq_eq μ v)]
  exact ((integrable_const 1).add
    (((integrable_exp_mul_inner_smul_one μ v (2 * v⁻¹)).add
      (integrable_exp_mul_inner_smul_one μ v (-2 * v⁻¹))).div_const 2)).const_mul _

private lemma integral_symmTilt_sq (μ : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) :
    ∫ x : EuclideanSpace ℝ ι, symmTilt μ v x ^ 2 ∂multivariateGaussian 0 (v • 1) =
      Real.cosh (‖μ‖ ^ 2 / v) := by
  have hv0 : v ≠ 0 := hv.ne'
  have he1 := integrable_exp_mul_inner_smul_one μ v (2 * v⁻¹)
  have he2 := integrable_exp_mul_inner_smul_one μ v (-2 * v⁻¹)
  rw [show (fun x ↦ symmTilt μ v x ^ 2) = fun x ↦ Real.exp (-‖μ‖ ^ 2 / v) * 2⁻¹ *
      (1 + (Real.exp ((2 * v⁻¹) * ⟪μ, x⟫) + Real.exp ((-2 * v⁻¹) * ⟪μ, x⟫)) / 2) from
    funext (symmTilt_sq_eq μ v),
    integral_const_mul,
    integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦
      (Real.exp ((2 * v⁻¹) * ⟪μ, x⟫) + Real.exp ((-2 * v⁻¹) * ⟪μ, x⟫)) / 2)
      (integrable_const 1) ((he1.add he2).div_const 2),
    integral_const, probReal_univ, smul_eq_mul, mul_one, integral_div,
    integral_add (f := fun x ↦ Real.exp ((2 * v⁻¹) * ⟪μ, x⟫))
      (g := fun x ↦ Real.exp ((-2 * v⁻¹) * ⟪μ, x⟫)) he1 he2,
    integral_exp_mul_inner_smul_one μ hv (2 * v⁻¹),
    integral_exp_mul_inner_smul_one μ hv (-2 * v⁻¹)]
  have hpow2 : (2 * v⁻¹) ^ 2 / 2 * (v * ‖μ‖ ^ 2) = 2 * (‖μ‖ ^ 2 / v) := by field_simp [hv0]
  have hpow2' : (-2 * v⁻¹) ^ 2 / 2 * (v * ‖μ‖ ^ 2) = 2 * (‖μ‖ ^ 2 / v) := by field_simp [hv0]
  rw [hpow2, hpow2', Real.cosh_eq]
  have hmul : Real.exp (-‖μ‖ ^ 2 / v) * Real.exp (2 * (‖μ‖ ^ 2 / v)) =
      Real.exp (‖μ‖ ^ 2 / v) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg : Real.exp (-‖μ‖ ^ 2 / v) = Real.exp (-(‖μ‖ ^ 2 / v)) := by congr 1; ring
  rw [hneg] at hmul ⊢
  linear_combination hmul / 2

/-- Exact Pearson `χ²`-divergence of a symmetric two-component multivariate Gaussian mixture
`symmGaussianMixture μ (v • 1)` against the centered isotropic reference
`multivariateGaussian 0 (v • 1)` for `0 < v`:
`chiSqDiv (symmGaussianMixture μ (v • 1)) (multivariateGaussian 0 (v • 1)) =`
`ENNReal.ofReal (Real.cosh (‖μ‖ ^ 2 / v) - 1)`. -/
theorem chiSqDiv_symmGaussianMixture_smul_one (μ : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) :
    chiSqDiv (symmGaussianMixture μ (v • 1)) (multivariateGaussian 0 (v • 1)) =
      ENNReal.ofReal (Real.cosh (‖μ‖ ^ 2 / v) - 1) := by
  set Q₀ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (v • (1 : Matrix ι ι ℝ))
  -- Step 1: Rewrite `(r x - 1) ^ 2` and compute its integral from the first two moments of `r`.
  have hsq_eq : (fun x ↦ (symmTilt μ v x - 1) ^ 2) =
      fun x ↦ symmTilt μ v x ^ 2 - 2 * symmTilt μ v x + 1 := by ext x; ring
  have hsq_int : Integrable (fun x ↦ (symmTilt μ v x - 1) ^ 2) Q₀ := by
    rw [hsq_eq]
    exact ((integrable_symmTilt_sq μ v).sub ((integrable_symmTilt μ v).const_mul 2)).add
      (integrable_const 1)
  have hsq_mean : ∫ x, (symmTilt μ v x - 1) ^ 2 ∂Q₀ = Real.cosh (‖μ‖ ^ 2 / v) - 1 := by
    rw [hsq_eq,
      integral_add (f := fun x ↦ symmTilt μ v x ^ 2 - 2 * symmTilt μ v x) (g := fun _ ↦ (1 : ℝ))
        ((integrable_symmTilt_sq μ v).sub ((integrable_symmTilt μ v).const_mul 2))
        (integrable_const 1),
      integral_sub (f := fun x ↦ symmTilt μ v x ^ 2) (g := fun x ↦ 2 * symmTilt μ v x)
        (integrable_symmTilt_sq μ v) ((integrable_symmTilt μ v).const_mul 2),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_symmTilt_sq μ hv, integral_symmTilt μ hv]
    ring
  -- Step 2: Identify the `χ²` Lebesgue integral with `ENNReal.ofReal (∫ (r - 1)^2 dQ₀)`.
  have hae_sub :
      (fun x ↦ ENNReal.ofReal ((((symmGaussianMixture μ (v • 1)).rnDeriv Q₀ x).toReal - 1) ^ 2)) =ᵐ[
          Q₀]
        fun x ↦ ENNReal.ofReal ((symmTilt μ v x - 1) ^ 2) := by
    filter_upwards [rnDeriv_symmGaussianMixture_smul_one_ae μ hv] with x hx
    rw [hx, ENNReal.toReal_ofReal (by simpa [symmTilt] using symmTilt_nonneg μ v x)]
    rfl
  rw [chiSqDiv_of_ac (symmGaussianMixture_smul_one_absolutelyContinuous μ hv),
    lintegral_congr_ae hae_sub,
    ← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _), hsq_mean]

/-- Real-valued Pearson `χ²`-divergence of `symmGaussianMixture μ (v • 1)` against
`multivariateGaussian 0 (v • 1)` for `0 < v`:
`(chiSqDiv (symmGaussianMixture μ (v • 1)) (multivariateGaussian 0 (v • 1))).toReal =`
`Real.cosh (‖μ‖ ^ 2 / v) - 1`. -/
theorem toReal_chiSqDiv_symmGaussianMixture_smul_one (μ : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) :
    (chiSqDiv (symmGaussianMixture μ (v • 1)) (multivariateGaussian 0 (v • 1))).toReal =
      Real.cosh (‖μ‖ ^ 2 / v) - 1 := by
  rw [chiSqDiv_symmGaussianMixture_smul_one μ hv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.one_le_cosh _))]

/-- Elementary scalar bound on the hyperbolic cosine near zero: whenever `|u| ≤ 1`,
`Real.cosh u - 1 ≤ u ^ 2` (while `0 ≤ Real.cosh u - 1` holds for all `u : ℝ` via
`Real.one_le_cosh`). -/
theorem cosh_sub_one_le_sq {u : ℝ} (hu : |u| ≤ 1) : Real.cosh u - 1 ≤ u ^ 2 := by
  set t : ℝ := u ^ 2 / 2
  have hsq : u ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one u).mpr hu
  have ht0 : 0 ≤ t := by positivity
  have ht_half : 2⁻¹ ≤ 1 - t := by dsimp [t]; linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have hexp_inv : 1 - t ≤ (Real.exp t)⁻¹ := by
    simpa [Real.exp_neg, sub_eq_add_neg, neg_add_eq_sub] using Real.add_one_le_exp (-t)
  have hexp_le : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos t) h1t_pos]
    exact hexp_inv
  have hinv_le : (1 - t)⁻¹ - 1 ≤ u ^ 2 := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1t_pos]
    have hmul : (1 + u ^ 2) * (1 - t) - 1 = t * (1 - 2 * t) := by
      dsimp [t]; ring
    nlinarith [mul_nonneg ht0 (by linarith : 0 ≤ 1 - 2 * t)]
  exact ((sub_le_sub_right (Real.cosh_le_exp_half_sq u) 1).trans
    (sub_le_sub_right hexp_le 1)).trans hinv_le

/-- Hyperbolic-cosine upper bound on the Kullback–Leibler divergence of
`symmGaussianMixture μ (v • 1)` against `multivariateGaussian 0 (v • 1)` for `0 < v`. -/
theorem klDiv_symmGaussianMixture_smul_one_le_cosh (μ : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) :
    klDiv (symmGaussianMixture μ (v • 1)) (multivariateGaussian 0 (v • 1)) ≤
      ENNReal.ofReal (Real.cosh (‖μ‖ ^ 2 / v) - 1) := by
  rw [← chiSqDiv_symmGaussianMixture_smul_one μ hv]
  exact klDiv_le_chiSqDiv _ _

/-- Relative entropy of `symmGaussianMixture μ (v • 1)` against `multivariateGaussian 0 (v • 1)`
is finite for `0 < v`. -/
theorem klDiv_symmGaussianMixture_smul_one_ne_top (μ : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) :
    klDiv (symmGaussianMixture μ (v • 1)) (multivariateGaussian 0 (v • 1)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_symmGaussianMixture_smul_one_le_cosh μ hv)

/-- Logarithmic hyperbolic-cosine upper bound on the Kullback–Leibler divergence of
`symmGaussianMixture μ (v • 1)` against `multivariateGaussian 0 (v • 1)` for `0 < v`. -/
theorem klDiv_symmGaussianMixture_smul_one_le_log_cosh (μ : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) :
    klDiv (symmGaussianMixture μ (v • 1)) (multivariateGaussian 0 (v • 1)) ≤
      ENNReal.ofReal (Real.log (Real.cosh (‖μ‖ ^ 2 / v))) := by
  have hχ : chiSqDiv (symmGaussianMixture μ (v • 1)) (multivariateGaussian 0 (v • 1)) ≠ ∞ := by
    rw [chiSqDiv_symmGaussianMixture_smul_one μ hv]
    exact ENNReal.ofReal_ne_top
  refine (klDiv_le_ofReal_log_one_add_toReal_chiSqDiv hχ).trans_eq ?_
  rw [toReal_chiSqDiv_symmGaussianMixture_smul_one μ hv, add_sub_cancel]

/-- Local quadratic upper bound on the Kullback–Leibler divergence of
`symmGaussianMixture μ (v • 1)` against `multivariateGaussian 0 (v • 1)`: whenever `0 < v` and
`‖μ‖ ^ 2 ≤ v`,
`klDiv (symmGaussianMixture μ (v • 1)) (multivariateGaussian 0 (v • 1)) ≤`
`ENNReal.ofReal ((‖μ‖ ^ 2 / v) ^ 2)`. -/
theorem klDiv_symmGaussianMixture_smul_one_le_sq (μ : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) (hμv : ‖μ‖ ^ 2 ≤ v) :
    klDiv (symmGaussianMixture μ (v • 1)) (multivariateGaussian 0 (v • 1)) ≤
      ENNReal.ofReal ((‖μ‖ ^ 2 / v) ^ 2) := by
  have hu_nonneg : 0 ≤ ‖μ‖ ^ 2 / v := div_nonneg (sq_nonneg _) hv.le
  have hu_abs : |‖μ‖ ^ 2 / v| ≤ 1 := by
    rw [abs_of_nonneg hu_nonneg]
    exact (div_le_one hv).mpr hμv
  exact (klDiv_symmGaussianMixture_smul_one_le_cosh μ hv).trans
    (ENNReal.ofReal_le_ofReal (cosh_sub_one_le_sq hu_abs))

end DivergenceBounds

/-! ### 3. Constructive nontrivial and sharpness witnesses -/

section Witnesses

/-- Nontrivial positive witness on `EuclideanSpace ℝ (Fin 2)` with
`μ = EuclideanSpace.single 0 1` and `v = 1`: `symmGaussianMixture μ 1` has strictly positive,
finite `χ²`-divergence and strictly positive relative entropy bounded by `1` against
`multivariateGaussian 0 1`. -/
theorem symmGaussianMixture_single_one_witness :
    0 < chiSqDiv (symmGaussianMixture (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)
        (multivariateGaussian 0 1) ∧
      chiSqDiv (symmGaussianMixture (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)
        (multivariateGaussian 0 1) < ∞ ∧
      0 < klDiv (symmGaussianMixture (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)
        (multivariateGaussian 0 1) ∧
      klDiv (symmGaussianMixture (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)
        (multivariateGaussian 0 1) ≤ 1 := by
  set μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hnorm : ‖μ‖ = 1 := by simp [μ, PiLp.norm_single]
  have hμv : ‖μ‖ ^ 2 ≤ (1 : ℝ) := by rw [hnorm]; norm_num
  have hsmul : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := one_smul _ _
  have hχ : chiSqDiv (symmGaussianMixture μ 1) (multivariateGaussian 0 1) =
      ENNReal.ofReal (Real.cosh 1 - 1) := by
    have h := chiSqDiv_symmGaussianMixture_smul_one μ (one_pos : (0 : ℝ) < 1)
    rwa [hsmul, hnorm, one_pow, div_one] at h
  have hcosh1 : 0 < Real.cosh 1 - 1 := by
    rw [Real.cosh_eq]
    linarith [Real.exp_one_gt_two, Real.exp_pos (-1)]
  have hχ_pos : 0 < chiSqDiv (symmGaussianMixture μ 1) (multivariateGaussian 0 1) := by
    rw [hχ]
    exact ENNReal.ofReal_pos.mpr hcosh1
  have hne : symmGaussianMixture μ 1 ≠ multivariateGaussian 0 1 := by
    intro heq
    rw [heq, chiSqDiv_self] at hχ_pos
    exact lt_irrefl 0 hχ_pos
  have hkl_pos : 0 < klDiv (symmGaussianMixture μ 1) (multivariateGaussian 0 1) := by
    rw [pos_iff_ne_zero, ne_eq, klDiv_eq_zero_iff]
    exact hne
  have hkl_le : klDiv (symmGaussianMixture μ 1) (multivariateGaussian 0 1) ≤ 1 := by
    have h := klDiv_symmGaussianMixture_smul_one_le_sq μ (one_pos : (0 : ℝ) < 1) hμv
    rwa [hsmul, hnorm, one_pow, div_one, one_pow, ENNReal.ofReal_one] at h
  exact ⟨hχ_pos, by rw [hχ]; exact ENNReal.ofReal_lt_top, hkl_pos, hkl_le⟩

/-- Sharpness witness for `cosh_sub_one_le_sq`: the hypothesis `|u| ≤ 1` (or boundedness) is
essential for the quadratic upper bound `Real.cosh u - 1 ≤ u ^ 2`, which fails at `u = 4`. -/
theorem not_cosh_sub_one_le_sq_four : ¬ Real.cosh 4 - 1 ≤ (4 : ℝ) ^ 2 := by
  have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp4 : (5 / 2 : ℝ) ^ 4 < Real.exp 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, exp_natCast_mul]
    exact pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
  have hcosh : (4 : ℝ) ^ 2 < Real.cosh 4 - 1 := by
    rw [Real.cosh_eq]
    have hpos : 0 < Real.exp (-4) := Real.exp_pos _
    norm_num at hexp4
    linarith
  exact not_le.mpr hcosh

/-- Mixture-level sharpness witness on `EuclideanSpace ℝ (Fin 2)` with
`μ = EuclideanSpace.single 0 2` and `v = 1` (so `‖μ‖ ^ 2 / v = 4 > 1`): the `χ²`-divergence
exceeds `(‖μ‖ ^ 2 / v) ^ 2`. -/
theorem not_chiSqDiv_symmGaussianMixture_single_two_le_sq :
    ¬ chiSqDiv (symmGaussianMixture (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) 1)
        (multivariateGaussian 0 1) ≤
      ENNReal.ofReal ((‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ ^ 2 / 1) ^ 2) := by
  set μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  have hnorm : ‖μ‖ = 2 := by simp [μ, PiLp.norm_single]
  have hsmul : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := one_smul _ _
  have hχ : chiSqDiv (symmGaussianMixture μ 1) (multivariateGaussian 0 1) =
      ENNReal.ofReal (Real.cosh 4 - 1) := by
    have h := chiSqDiv_symmGaussianMixture_smul_one μ (one_pos : (0 : ℝ) < 1)
    rw [hsmul, hnorm, show ((2 : ℝ) ^ 2 / 1) = 4 by norm_num] at h
    exact h
  have hrhs : ENNReal.ofReal ((‖μ‖ ^ 2 / (1 : ℝ)) ^ 2) = ENNReal.ofReal ((4 : ℝ) ^ 2) := by
    rw [hnorm]; norm_num
  rw [hχ, hrhs, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  exact not_cosh_sub_one_le_sq_four

end Witnesses

end InformationTheory
