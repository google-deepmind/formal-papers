module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Coordinate Independence and Modulus Moments for Proper Complex Gaussians

This module establishes coordinatewise independence and modulus moment formulas for finite
dimensional proper complex Gaussian measures `TauCeti.Probability.properComplexGaussianMeasure`
over an arbitrary finite decidable index type `ι`.

## Main results

- `ProbabilityTheory.indepFun_eval_properComplexGaussianMeasure_diagonal` and
  `ProbabilityTheory.indepFun_eval_properComplexGaussianMeasure_one`: distinct coordinates of a
  proper complex Gaussian with diagonal covariance (and in particular standard covariance `1`) are
  independent.
- `ProbabilityTheory.indepFun_norm_eval_properComplexGaussianMeasure_one`: distinct coordinate
  moduli of a standard proper complex Gaussian are independent.
- `ProbabilityTheory.integral_norm_eval_properComplexGaussianMeasure_one`,
  `ProbabilityTheory.integrable_norm_sq_eval_properComplexGaussianMeasure_one`, and
  `ProbabilityTheory.integral_norm_mul_norm_properComplexGaussianMeasure_one`: first modulus
  moment `Real.sqrt Real.pi / 2`, second-moment integrability, and cross-moment `Real.pi / 4`
  for distinct coordinates.
- `ProbabilityTheory.integral_sum_norm_sq_properComplexGaussianMeasure_one`,
  `ProbabilityTheory.integrable_sum_sq_norm_prod_properComplexGaussianMeasure_one_prod`,
  `ProbabilityTheory.integral_sum_sq_norm_prod_properComplexGaussianMeasure_one_prod`,
  `ProbabilityTheory.integrable_sum_mul_sum_properComplexGaussianMeasure_one_prod`, and
  `ProbabilityTheory.integral_sum_mul_sum_disjoint_properComplexGaussianMeasure_one_prod`:
  subset-sum second-moment identities for single and independent product standard proper complex
  Gaussian vectors.

## References

* Matteo Nerini, Bruno Clerckx, *Dual-Polarized Beyond Diagonal RIS*, arXiv:2412.16097 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped ComplexOrder Matrix

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem indepFun_dirac {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace γ] {f : Ω → β} {g : Ω → γ} (hf : Measurable f) (hg : Measurable g)
    (ω : Ω) : IndepFun f g (Measure.dirac ω) := by
  rw [IndepFun_iff]
  rintro t₁ t₂ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
  have ht₁ : MeasurableSet (f ⁻¹' s₁) := hf hs₁
  have ht₂ : MeasurableSet (g ⁻¹' s₂) := hg hs₂
  rw [Measure.dirac_apply' ω (ht₁.inter ht₂),
    Measure.dirac_apply' ω ht₁, Measure.dirac_apply' ω ht₂]
  by_cases h₁ : ω ∈ f ⁻¹' s₁ <;> by_cases h₂ : ω ∈ g ⁻¹' s₂ <;> simp [h₁, h₂]

private def coordProjMatrix (i : ι) : Matrix (Fin 2) (ι ⊕ ι) ℝ :=
  Matrix.of fun r k ↦ if ![Sum.inl i, Sum.inr i] r = k then 1 else 0

private theorem coordProjMatrix_mulVec_apply (i : ι) (v : ι ⊕ ι → ℝ) (r : Fin 2) :
    (coordProjMatrix i *ᵥ v) r = v (![Sum.inl i, Sum.inr i] r) := by
  simp [Matrix.mulVec, dotProduct, coordProjMatrix]

private theorem coordProjMatrix_mul_cov_mul_transpose_eq_zero (d : ι → ℂ) {i j : ι}
    (hij : i ≠ j) :
    coordProjMatrix i *
      TauCeti.Probability.complexGaussianRealCovariance (Matrix.diagonal d) *
      (coordProjMatrix j).transpose = 0 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordProjMatrix, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Matrix.zero_apply]
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.diagonal_apply_ne _ hij]

private noncomputable def reconstructComplex (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (y 0 : ℂ) + (y 1 : ℂ) * Complex.I

private theorem measurable_reconstructComplex : Measurable reconstructComplex := by
  unfold reconstructComplex
  fun_prop

private theorem reconstructComplex_coordProjMatrix (i : ι) (z : ι → ℂ) :
    reconstructComplex
      ((coordProjMatrix i).toEuclideanLin (TauCeti.complexToRealEuclidean ι z)) = z i := by
  dsimp [reconstructComplex]
  rw [coordProjMatrix_mulVec_apply, coordProjMatrix_mulVec_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.ofLp_complexToRealEuclidean,
    TauCeti.complexToRealPi_apply, Sum.elim_inl, Sum.elim_inr, Complex.re_add_im]

/-- Distinct coordinates of a proper complex Gaussian vector with diagonal covariance are
independent. -/
theorem indepFun_eval_properComplexGaussianMeasure_diagonal
    (m d : ι → ℂ) {i j : ι} (hij : i ≠ j) :
    IndepFun (fun z : ι → ℂ ↦ z i) (fun z : ι → ℂ ↦ z j)
      (TauCeti.Probability.properComplexGaussianMeasure m (Matrix.diagonal d)) := by
  by_cases hC : (Matrix.diagonal d).PosSemidef
  · have hS :
        (TauCeti.Probability.complexGaussianRealCovariance (Matrix.diagonal d)).PosSemidef :=
      (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).2 hC
    have hX : HasLaw (TauCeti.complexToRealEuclidean ι)
        (multivariateGaussian (TauCeti.complexToRealEuclidean ι m)
          (TauCeti.Probability.complexGaussianRealCovariance (Matrix.diagonal d)))
        (TauCeti.Probability.properComplexGaussianMeasure m (Matrix.diagonal d)) :=
      HasLaw.mk (by fun_prop)
        (TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure m
          (Matrix.diagonal d))
    have hind :=
      (TauCeti.Probability.indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hX
        (coordProjMatrix i) (coordProjMatrix j)).2
        (coordProjMatrix_mul_cov_mul_transpose_eq_zero d hij)
    have hcomp := hind.comp measurable_reconstructComplex measurable_reconstructComplex
    simpa only [Function.comp_def, reconstructComplex_coordProjMatrix] using hcomp
  · rw [TauCeti.Probability.properComplexGaussianMeasure_of_not_posSemidef m hC]
    exact indepFun_dirac (continuous_apply i).measurable (continuous_apply j).measurable m

/-- Distinct coordinates of a standard proper complex Gaussian vector are independent. -/
theorem indepFun_eval_properComplexGaussianMeasure_one {i j : ι} (hij : i ≠ j) :
    IndepFun (fun z : ι → ℂ ↦ z i) (fun z : ι → ℂ ↦ z j)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  simpa only [Matrix.diagonal_one] using
    indepFun_eval_properComplexGaussianMeasure_diagonal (0 : ι → ℂ) (fun _ ↦ 1) hij

/-- Distinct coordinate moduli of a standard proper complex Gaussian vector are independent. -/
theorem indepFun_norm_eval_properComplexGaussianMeasure_one {i j : ι} (hij : i ≠ j) :
    IndepFun (fun z : ι → ℂ ↦ ‖z i‖) (fun z : ι → ℂ ↦ ‖z j‖)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) :=
  (indepFun_eval_properComplexGaussianMeasure_one hij).comp
    continuous_norm.measurable continuous_norm.measurable

private theorem memLp_two_eval_one (i : ι) :
    MemLp (fun z : ι → ℂ ↦ z i) 2
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) :=
  TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 i 2 (by simp)

private theorem memLp_two_norm_eval_one (i : ι) :
    MemLp (fun z : ι → ℂ ↦ ‖z i‖) 2
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) :=
  (memLp_two_eval_one i).norm

private theorem integrable_norm_eval_one (i : ι) :
    Integrable (fun z : ι → ℂ ↦ ‖z i‖)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) :=
  (memLp_two_norm_eval_one i).integrable one_le_two

private theorem integrable_norm_mul_norm_one (i j : ι) :
    Integrable (fun z : ι → ℂ ↦ ‖z i‖ * ‖z j‖)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) :=
  (memLp_two_norm_eval_one i).integrable_mul (memLp_two_norm_eval_one j)

/-- Under a standard proper complex Gaussian measure, each coordinate modulus has expectation
`Real.sqrt Real.pi / 2`. -/
theorem integral_norm_eval_properComplexGaussianMeasure_one (i : ι) :
    ∫ z, ‖z i‖ ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      Real.sqrt Real.pi / 2 := by
  have hpos : 0 < ((1 : Matrix ι ι ℂ) i i).re := by simp
  have hmap := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure (0 : ι → ℂ)
    (C := (1 : Matrix ι ι ℂ)) Matrix.PosSemidef.one i hpos
  simp only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re] at hmap
  have hint :
      ∫ x, x ∂(TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).map
        (fun z : ι → ℂ ↦ ‖z i‖) =
        ∫ z, ‖z i‖ ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) :=
    integral_map (integrable_norm_eval_one i).aemeasurable aestronglyMeasurable_id
  rw [← hint, hmap, TauCeti.Probability.integral_id_chiMeasure (by norm_num) (by positivity)]
  have hsqrt : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hhalf : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by ring
  have htwo : (2 : ℝ) / 2 = 1 := by ring
  rw [hsqrt, one_mul, hhalf, htwo, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    Real.Gamma_one]
  ring

/-- Squared coordinate modulus `z ↦ ‖z i‖ ^ 2` is integrable under the standard proper complex
Gaussian measure. -/
theorem integrable_norm_sq_eval_properComplexGaussianMeasure_one (i : ι) :
    Integrable (fun z : ι → ℂ ↦ ‖z i‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0
    (1 : Matrix ι ι ℂ) i

private theorem integral_norm_sq_eval_one (i : ι) :
    ∫ z, ‖z i‖ ^ 2 ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) = 1 := by
  simpa using TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : ι → ℂ) (C := (1 : Matrix ι ι ℂ)) Matrix.PosSemidef.one i

/-- For distinct coordinates `i ≠ j` of a standard proper complex Gaussian vector, the cross-moment
of their moduli is `Real.pi / 4`. -/
theorem integral_norm_mul_norm_properComplexGaussianMeasure_one {i j : ι} (hij : i ≠ j) :
    ∫ z, ‖z i‖ * ‖z j‖
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      Real.pi / 4 := by
  rw [(indepFun_norm_eval_properComplexGaussianMeasure_one hij).integral_fun_mul_eq_mul_integral
    (integrable_norm_eval_one i).aestronglyMeasurable
    (integrable_norm_eval_one j).aestronglyMeasurable,
    integral_norm_eval_properComplexGaussianMeasure_one i,
    integral_norm_eval_properComplexGaussianMeasure_one j]
  calc
    Real.sqrt Real.pi / 2 * (Real.sqrt Real.pi / 2) =
        (Real.sqrt Real.pi * Real.sqrt Real.pi) / 4 := by ring
    _ = Real.pi / 4 := by rw [Real.mul_self_sqrt Real.pi_nonneg]

private theorem integral_norm_mul_norm_one_ite (i j : ι) :
    ∫ z, ‖z i‖ * ‖z j‖
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      if i = j then 1 else Real.pi / 4 := by
  split_ifs with hij
  · subst hij
    simpa only [sq] using integral_norm_sq_eval_one i
  · exact integral_norm_mul_norm_properComplexGaussianMeasure_one hij

/-- The expected sum of squared coordinate norms over a finite subset `S : Finset ι` under a
standard proper complex Gaussian measure equals `S.card`. -/
theorem integral_sum_norm_sq_properComplexGaussianMeasure_one (S : Finset ι) :
    ∫ z, (∑ i ∈ S, ‖z i‖ ^ 2)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      (S.card : ℝ) := by
  rw [integral_finsetSum S fun i _ ↦ integrable_norm_sq_eval_properComplexGaussianMeasure_one i]
  simp [integral_norm_sq_eval_one]

private theorem integrable_norm_prod_mul_one_prod (i j : ι) :
    Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ‖p.1 i * p.2 i‖ * ‖p.1 j * p.2 j‖)
      ((TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ))) := by
  have heq :
      (fun p : (ι → ℂ) × (ι → ℂ) ↦ ‖p.1 i * p.2 i‖ * ‖p.1 j * p.2 j‖) =
        fun p ↦ (‖p.1 i‖ * ‖p.1 j‖) * (‖p.2 i‖ * ‖p.2 j‖) := by
    funext p
    simp only [norm_mul]
    ring
  rw [heq]
  exact (integrable_norm_mul_norm_one i j).mul_prod (integrable_norm_mul_norm_one i j)

private theorem integral_norm_prod_mul_one_prod (i j : ι) :
    ∫ p, ‖p.1 i * p.2 i‖ * ‖p.1 j * p.2 j‖
        ∂((TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).prod
          (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ))) =
      if i = j then 1 else Real.pi ^ 2 / 16 := by
  have heq :
      (fun p : (ι → ℂ) × (ι → ℂ) ↦ ‖p.1 i * p.2 i‖ * ‖p.1 j * p.2 j‖) =
        fun p ↦ (‖p.1 i‖ * ‖p.1 j‖) * (‖p.2 i‖ * ‖p.2 j‖) := by
    funext p
    simp only [norm_mul]
    ring
  rw [heq,
    integral_prod_mul (fun z : ι → ℂ ↦ ‖z i‖ * ‖z j‖) (fun z : ι → ℂ ↦ ‖z i‖ * ‖z j‖),
    integral_norm_mul_norm_one_ite]
  split_ifs <;> ring

/-- Product of sums of coordinatewise product magnitudes is integrable under the product of two
independent standard proper complex Gaussian measures. -/
theorem integrable_sum_mul_sum_properComplexGaussianMeasure_one_prod (S T : Finset ι) :
    Integrable
      (fun p : (ι → ℂ) × (ι → ℂ) ↦
        (∑ i ∈ S, ‖p.1 i * p.2 i‖) * (∑ j ∈ T, ‖p.1 j * p.2 j‖))
      ((TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ))) := by
  have hexp :
      (fun p : (ι → ℂ) × (ι → ℂ) ↦
        (∑ i ∈ S, ‖p.1 i * p.2 i‖) * (∑ j ∈ T, ‖p.1 j * p.2 j‖)) =
        fun p ↦ ∑ i ∈ S, ∑ j ∈ T, ‖p.1 i * p.2 i‖ * ‖p.1 j * p.2 j‖ := by
    funext p
    exact Finset.sum_mul_sum S T _ _
  rw [hexp]
  exact integrable_finsetSum S fun i _ ↦
    integrable_finsetSum T fun j _ ↦ integrable_norm_prod_mul_one_prod i j

/-- Squared sum of coordinatewise product magnitudes is integrable under the product of two
independent standard proper complex Gaussian measures. -/
theorem integrable_sum_sq_norm_prod_properComplexGaussianMeasure_one_prod (S : Finset ι) :
    Integrable
      (fun p : (ι → ℂ) × (ι → ℂ) ↦ (∑ i ∈ S, ‖p.1 i * p.2 i‖) ^ 2)
      ((TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ))) := by
  simpa only [sq] using integrable_sum_mul_sum_properComplexGaussianMeasure_one_prod S S

/-- Expected squared sum of coordinatewise product magnitudes over a finite subset `S : Finset ι`
under the product of two independent standard proper complex Gaussian measures. -/
theorem integral_sum_sq_norm_prod_properComplexGaussianMeasure_one_prod (S : Finset ι) :
    ∫ p, (∑ i ∈ S, ‖p.1 i * p.2 i‖) ^ 2
        ∂((TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).prod
          (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ))) =
      (S.card : ℝ) + (S.card : ℝ) * ((S.card : ℝ) - 1) * (Real.pi ^ 2 / 16) := by
  have hexp :
      (fun p : (ι → ℂ) × (ι → ℂ) ↦ (∑ i ∈ S, ‖p.1 i * p.2 i‖) ^ 2) =
        fun p ↦ ∑ i ∈ S, ∑ j ∈ S, ‖p.1 i * p.2 i‖ * ‖p.1 j * p.2 j‖ := by
    funext p
    rw [sq, Finset.sum_mul_sum]
  rw [hexp, integral_finsetSum S fun i _ ↦
    integrable_finsetSum S fun j _ ↦ integrable_norm_prod_mul_one_prod i j]
  have hinner : ∀ i ∈ S,
      ∫ p, (∑ j ∈ S, ‖p.1 i * p.2 i‖ * ‖p.1 j * p.2 j‖)
          ∂((TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).prod
            (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ))) =
        1 + ((S.card : ℝ) - 1) * (Real.pi ^ 2 / 16) := by
    intro i hi
    rw [integral_finsetSum S fun j _ ↦ integrable_norm_prod_mul_one_prod i j]
    simp_rw [integral_norm_prod_mul_one_prod]
    have hsum : (∑ j ∈ S, if i = j then (1 : ℝ) else Real.pi ^ 2 / 16) =
        ∑ j ∈ S, (Real.pi ^ 2 / 16 + if i = j then 1 - Real.pi ^ 2 / 16 else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq,
      ite_eq_left hi]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Expected product of sums of coordinatewise product magnitudes over disjoint subsets `S` and `T`
under the product of two independent standard proper complex Gaussian measures. -/
theorem integral_sum_mul_sum_disjoint_properComplexGaussianMeasure_one_prod
    {S T : Finset ι} (hST : Disjoint S T) :
    ∫ p, (∑ i ∈ S, ‖p.1 i * p.2 i‖) * (∑ j ∈ T, ‖p.1 j * p.2 j‖)
        ∂((TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).prod
          (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ))) =
      (S.card : ℝ) * (T.card : ℝ) * (Real.pi ^ 2 / 16) := by
  have hexp :
      (fun p : (ι → ℂ) × (ι → ℂ) ↦
        (∑ i ∈ S, ‖p.1 i * p.2 i‖) * (∑ j ∈ T, ‖p.1 j * p.2 j‖)) =
        fun p ↦ ∑ i ∈ S, ∑ j ∈ T, ‖p.1 i * p.2 i‖ * ‖p.1 j * p.2 j‖ := by
    funext p
    exact Finset.sum_mul_sum S T _ _
  rw [hexp, integral_finsetSum S fun i _ ↦
    integrable_finsetSum T fun j _ ↦ integrable_norm_prod_mul_one_prod i j]
  have hinner : ∀ i ∈ S,
      ∫ p, (∑ j ∈ T, ‖p.1 i * p.2 i‖ * ‖p.1 j * p.2 j‖)
          ∂((TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).prod
            (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ))) =
        (T.card : ℝ) * (Real.pi ^ 2 / 16) := by
    intro i hi
    rw [integral_finsetSum T fun j _ ↦ integrable_norm_prod_mul_one_prod i j]
    have hterm : ∀ j ∈ T,
        ∫ p, ‖p.1 i * p.2 i‖ * ‖p.1 j * p.2 j‖
            ∂((TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).prod
              (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ))) =
          Real.pi ^ 2 / 16 := by
      intro j hj
      have hne : i ≠ j := fun hij ↦ Finset.disjoint_left.mp hST hi (hij ▸ hj)
      rw [integral_norm_prod_mul_one_prod, ite_eq_right hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  ring

end ProbabilityTheory
