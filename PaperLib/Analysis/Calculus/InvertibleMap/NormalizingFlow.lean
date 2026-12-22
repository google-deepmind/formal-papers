/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.InvertibleMap.AffineCoupling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Normalizing Flows, Change-of-Variables Densities, and Differentiable Affine Coupling Layers

Reusable foundations for continuous-density normalizing flows and differentiable RealNVP affine
coupling networks on `Fin n → ℝ`:

1. **Standard multivariate Gaussian density on `Fin n → ℝ`**
   (`PaperLib.Analysis.stdGaussianPiPDFReal`, `PaperLib.Analysis.stdGaussianPiMeasure`): product
   standard normal density and product probability measure on `Fin n → ℝ`, with explicit
   exponential normalization, log-density formula, density-measure identification (`withDensity`),
   integrability, and unit total integral.
2. **Exact change-of-variables density formula for normalizing flows**
   (`PaperLib.Analysis.pushforwardDensity`,
   `PaperLib.Analysis.map_withDensity_eq_withDensity_pushforwardDensity`,
   `PaperLib.Analysis.map_stdGaussianPiMeasure_eq_withDensity`,
   `PaperLib.Analysis.map_stdGaussianPiMeasure_conditional_eq_withDensity`): pushforward of
   Lebesgue-density measures and standard multivariate Gaussian measures under homeomorphisms with
   Fréchet differentiable inverses, conditional normalizing flows, total-mass normalization, exact
   log-likelihoods, and chain-rule composition laws.
3. **Genuine Fréchet derivatives and lower-triangular Jacobian determinants of RealNVP affine
   coupling layers** (`PaperLib.Analysis.fderiv_dependsOnlyOnPrefix_eq_zero`,
   `PaperLib.Analysis.affineCouplingForwardDeriv`,
   `PaperLib.Analysis.hasFDerivAt_affineCouplingForward`,
   `PaperLib.Analysis.det_affineCouplingForwardDeriv`,
   `PaperLib.Analysis.affineCouplingInverseDeriv`,
   `PaperLib.Analysis.hasFDerivAt_affineCouplingInverse`,
   `PaperLib.Analysis.det_affineCouplingInverseDeriv`,
   `PaperLib.Analysis.map_stdGaussianPiMeasure_affineCouplingHomeomorph`): explicit coordinatewise
   Fréchet derivatives for forward and inverse affine coupling maps, lower-triangular Jacobian
   structure forced by prefix dependence, exact identification of `ContinuousLinearMap.det` with
   `affineCouplingDet` and `(affineCouplingDet)⁻¹`, and the exact RealNVP Gaussian pushforward
   density theorem.
4. **Coordinate permutation layers and multi-layer normalizing flows**
   (`PaperLib.Analysis.permLayerCLM`, `PaperLib.Analysis.hasFDerivAt_permLayerFun`,
   `PaperLib.Analysis.abs_det_permLayerCLM`,
   `PaperLib.Analysis.map_stdGaussianPiMeasure_permLayerHomeomorph`, `PaperLib.Analysis.FlowLayer`,
   `PaperLib.Analysis.FlowLayer.composeHomeomorph`, `PaperLib.Analysis.FlowLayer.invDeriv`,
   `PaperLib.Analysis.FlowLayer.hasFDerivAt_composeHomeomorph_symm`,
   `PaperLib.Analysis.FlowLayer.log_abs_det_invDeriv`,
   `PaperLib.Analysis.FlowLayer.map_stdGaussianPiMeasure_composeHomeomorph`): unit-Jacobian
   coordinate permutations preserving the standard Gaussian measure, plus multi-layer alternating
   compositions of differentiable affine coupling layers and permutation layers whose inverse
   log-Jacobian determinant equals minus the sum of layer `affineCouplingLogDet`s along the
   inverse pass.
5. **Nontrivial differentiable witness on `Fin 2 → ℝ`**
   (`PaperLib.Analysis.exampleCouplingScaleDeriv`, `PaperLib.Analysis.exampleCouplingShiftDeriv`,
   `PaperLib.Analysis.hasFDerivAt_exampleCouplingHomeomorph`,
   `PaperLib.Analysis.det_exampleCouplingForwardDeriv`,
   `PaperLib.Analysis.map_stdGaussianPiMeasure_exampleCoupling`): explicit Fréchet derivative, exact
   determinant `exp (x 0)`, and exact pushforward Gaussian density for
   `(x₀, x₁) ↦ (x₀, x₁ * exp x₀ + x₀ ^ 2)`.

## Main declarations

* `PaperLib.Analysis.stdGaussianPiPDFReal`, `PaperLib.Analysis.stdGaussianPiMeasure`,
  `PaperLib.Analysis.stdGaussianPiPDFReal_eq_exp`, `PaperLib.Analysis.log_stdGaussianPiPDFReal`,
  `PaperLib.Analysis.stdGaussianPiMeasure_eq_withDensity`,
  `PaperLib.Analysis.integrable_stdGaussianPiPDFReal`,
  `PaperLib.Analysis.integral_stdGaussianPiPDFReal`: standard multivariate Gaussian density and
  measure on `Fin n → ℝ`.
* `PaperLib.Analysis.pushforwardDensity`, `PaperLib.Analysis.log_pushforwardDensity`,
  `PaperLib.Analysis.map_withDensity_eq_withDensity_pushforwardDensity`,
  `PaperLib.Analysis.map_stdGaussianPiMeasure_eq_withDensity`,
  `PaperLib.Analysis.integral_pushforwardDensity_stdGaussianPi_eq_one`,
  `PaperLib.Analysis.log_pushforwardDensity_stdGaussianPi`,
  `PaperLib.Analysis.map_stdGaussianPiMeasure_conditional_eq_withDensity`,
  `PaperLib.Analysis.pushforwardDensity_trans`, `PaperLib.Analysis.log_abs_det_comp`: exact
  change-of-variables formula for normalizing flows, conditional flows, and compositions.
* `PaperLib.Analysis.fderiv_dependsOnlyOnPrefix_eq_zero`,
  `PaperLib.Analysis.affineCouplingForwardDeriv`,
  `PaperLib.Analysis.hasFDerivAt_affineCouplingForward`,
  `PaperLib.Analysis.toMatrix'_affineCouplingForwardDeriv_isLowerTriangular`,
  `PaperLib.Analysis.det_affineCouplingForwardDeriv`,
  `PaperLib.Analysis.log_abs_det_affineCouplingForwardDeriv`,
  `PaperLib.Analysis.affineCouplingInverseDeriv`,
  `PaperLib.Analysis.hasFDerivAt_affineCouplingInverse`,
  `PaperLib.Analysis.toMatrix'_affineCouplingInverseDeriv_isLowerTriangular`,
  `PaperLib.Analysis.det_affineCouplingInverseDeriv`,
  `PaperLib.Analysis.det_affineCouplingInverseDeriv_eq_exp_neg`,
  `PaperLib.Analysis.log_abs_det_affineCouplingInverseDeriv`,
  `PaperLib.Analysis.map_stdGaussianPiMeasure_affineCouplingHomeomorph`: Fréchet derivatives,
  triangular Jacobians, and exact RealNVP pushforward density.
* `PaperLib.Analysis.permLayerCLM`, `PaperLib.Analysis.hasFDerivAt_permLayerFun`,
  `PaperLib.Analysis.abs_det_permLayerCLM`,
  `PaperLib.Analysis.map_stdGaussianPiMeasure_permLayerHomeomorph`, `PaperLib.Analysis.FlowLayer`,
  `PaperLib.Analysis.FlowLayer.composeHomeomorph`, `PaperLib.Analysis.FlowLayer.invDeriv`,
  `PaperLib.Analysis.FlowLayer.hasFDerivAt_composeHomeomorph_symm`,
  `PaperLib.Analysis.FlowLayer.log_abs_det_invDeriv`,
  `PaperLib.Analysis.FlowLayer.map_stdGaussianPiMeasure_composeHomeomorph`: permutation layers and
  multi-layer alternating RealNVP normalizing flows.
* `PaperLib.Analysis.exampleCouplingScaleDeriv`, `PaperLib.Analysis.exampleCouplingShiftDeriv`,
  `PaperLib.Analysis.hasFDerivAt_exampleCouplingHomeomorph`,
  `PaperLib.Analysis.det_exampleCouplingForwardDeriv`,
  `PaperLib.Analysis.map_stdGaussianPiMeasure_exampleCoupling`: nontrivial differentiable witness on
  `Fin 2 → ℝ`.

## References

* Eike Cramer, Leonard Paeleke, Alexander Mitsos, Manuel Dahmen, *Normalizing Flow-based
  Day-Ahead Wind Power Scenario Generation for Profitable and Reliable Delivery Commitments by
  Wind Farm Operators*, arXiv:2204.02242 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Analysis

/-! ### 1. Standard Multivariate Gaussian Density on `Fin n → ℝ` -/

/-- Standard multivariate Gaussian probability density function on `Fin n → ℝ`, given by the
coordinatewise product of one-dimensional standard Gaussian densities. -/
@[expose] noncomputable def stdGaussianPiPDFReal (n : ℕ) (z : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (z i)

/-- Standard multivariate Gaussian product measure on `Fin n → ℝ`. -/
@[expose] noncomputable def stdGaussianPiMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)

theorem stdGaussianPiPDFReal_def (n : ℕ) (z : Fin n → ℝ) :
    stdGaussianPiPDFReal n z = ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (z i) := rfl

theorem stdGaussianPiMeasure_def (n : ℕ) :
    stdGaussianPiMeasure n =
      Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) := rfl

/-- The standard multivariate Gaussian density is strictly positive everywhere. -/
theorem stdGaussianPiPDFReal_pos (n : ℕ) (z : Fin n → ℝ) : 0 < stdGaussianPiPDFReal n z := by
  rw [stdGaussianPiPDFReal_def]
  exact Finset.prod_pos fun i _ ↦ ProbabilityTheory.gaussianPDFReal_pos 0 1 (z i) one_ne_zero

/-- The standard multivariate Gaussian density is everywhere nonnegative. -/
theorem stdGaussianPiPDFReal_nonneg (n : ℕ) (z : Fin n → ℝ) : 0 ≤ stdGaussianPiPDFReal n z :=
  (stdGaussianPiPDFReal_pos n z).le

/-- The standard multivariate Gaussian density is continuous on `Fin n → ℝ`. -/
theorem continuous_stdGaussianPiPDFReal (n : ℕ) : Continuous (stdGaussianPiPDFReal n) := by
  have heq : stdGaussianPiPDFReal n = fun z ↦
      ∏ i : Fin n, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z i) ^ 2 / 2) := by
    funext z
    rw [stdGaussianPiPDFReal_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [ProbabilityTheory.gaussianPDFReal]
  rw [heq]
  refine continuous_finsetProd _ fun i _ ↦ ?_
  exact continuous_const.mul
    (Real.continuous_exp.comp (((continuous_apply i).pow 2).neg.div_const 2))

/-- The standard multivariate Gaussian density is Borel measurable. -/
theorem measurable_stdGaussianPiPDFReal (n : ℕ) : Measurable (stdGaussianPiPDFReal n) :=
  (continuous_stdGaussianPiPDFReal n).measurable

/-- Product-of-exponentials formula for `stdGaussianPiPDFReal` with inverse square-root power
prefactor. -/
theorem stdGaussianPiPDFReal_eq_inv_sqrt_pow (n : ℕ) (z : Fin n → ℝ) :
    stdGaussianPiPDFReal n z =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i : Fin n, (z i) ^ 2) / 2) := by
  rw [stdGaussianPiPDFReal_def]
  have hcoord : ∀ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (z i) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z i) ^ 2 / 2) := fun i ↦ by
    simp [ProbabilityTheory.gaussianPDFReal]
  simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_neg_distrib, ← Finset.sum_div]

/-- Standard exponential formula `(2π)^(-n/2) exp (-∑ z_i² / 2)` for `stdGaussianPiPDFReal`. -/
theorem stdGaussianPiPDFReal_eq_exp (n : ℕ) (z : Fin n → ℝ) :
    stdGaussianPiPDFReal n z =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(∑ i : Fin n, (z i) ^ 2) / 2) := by
  rw [stdGaussianPiPDFReal_eq_inv_sqrt_pow]
  congr 1
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ ^ n = ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ ^ n := by
      rw [Real.sqrt_eq_rpow]
    _ = ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) ^ n := by
      rw [← Real.rpow_neg h2pi]
    _ = (2 * Real.pi) ^ (-(1 / 2 : ℝ) * (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi]
    _ = (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
      congr 1
      ring

/-- Exact log-density of the standard multivariate Gaussian on `Fin n → ℝ`. -/
theorem log_stdGaussianPiPDFReal (n : ℕ) (z : Fin n → ℝ) :
    Real.log (stdGaussianPiPDFReal n z) =
      -(n : ℝ) / 2 * Real.log (2 * Real.pi) - (∑ i : Fin n, (z i) ^ 2) / 2 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [stdGaussianPiPDFReal_eq_exp,
    Real.log_mul (Real.rpow_pos_of_pos h2pi _).ne' (Real.exp_pos _).ne',
    Real.log_rpow h2pi, Real.log_exp]
  ring

/-- The standard multivariate Gaussian product measure is a probability measure. -/
instance isProbabilityMeasure_stdGaussianPiMeasure (n : ℕ) :
    IsProbabilityMeasure (stdGaussianPiMeasure n) := by
  rw [stdGaussianPiMeasure_def]
  infer_instance

/-- The standard multivariate Gaussian product measure has Lebesgue density
`stdGaussianPiPDFReal n`. -/
theorem stdGaussianPiMeasure_eq_withDensity (n : ℕ) :
    stdGaussianPiMeasure n =
      volume.withDensity (fun z ↦ ENNReal.ofReal (stdGaussianPiPDFReal n z)) := by
  rw [stdGaussianPiMeasure_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas_s : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hmeas_s]
  have hprod_ofReal : ∀ z : Fin n → ℝ,
      ENNReal.ofReal (stdGaussianPiPDFReal n z) =
        ∏ i : Fin n, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 (z i)) := fun z ↦ by
    rw [stdGaussianPiPDFReal_def,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 (z i)]
  have hind : ∀ z : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun z ↦ ENNReal.ofReal (stdGaussianPiPDFReal n z)) z =
        ∏ i : Fin n, (s i).indicator
          (fun x ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 x)) (z i) := by
    intro z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz, hprod_ofReal]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_univ_pi, not_forall] at hz
      rcases hz with ⟨i₀, hi₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  have hint_ind : ∀ i : Fin n,
      Integrable ((s i).indicator (fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 x)) := fun i ↦
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hint_prod : Integrable
      (fun z : Fin n → ℝ ↦
        ∏ i : Fin n, (s i).indicator (fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 x) (z i)) := by
    rw [volume_pi]
    exact MeasureTheory.Integrable.fintype_prod
      (μ := fun _ : Fin n ↦ (volume : Measure ℝ)) hint_ind
  have hnonneg_ind : ∀ i : Fin n, ∀ x : ℝ,
      0 ≤ (s i).indicator (fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 t) x := fun i x ↦
    Set.indicator_nonneg (fun t _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t) x
  have hlhs : ∫⁻ z in Set.univ.pi s, ENNReal.ofReal (stdGaussianPiPDFReal n z) =
      ∫⁻ z : Fin n → ℝ, ENNReal.ofReal
        (∏ i : Fin n, (s i).indicator (fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 x) (z i)) := by
    rw [← lintegral_indicator hmeas_s]
    refine lintegral_congr fun z ↦ ?_
    rw [hind z, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnonneg_ind i (z i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hzi : z i ∈ s i <;> simp [hzi]
  rw [hlhs, ← ofReal_integral_eq_lintegral_ofReal hint_prod
    (ae_of_all _ fun z ↦ Finset.prod_nonneg fun i _ ↦ hnonneg_ind i (z i))]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg (hnonneg_ind i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (s i),
    integral_indicator (hs i)]

/-- The standard multivariate Gaussian density is integrable with respect to Lebesgue measure on
`Fin n → ℝ`. -/
theorem integrable_stdGaussianPiPDFReal (n : ℕ) :
    Integrable (stdGaussianPiPDFReal n) := by
  have heq : stdGaussianPiPDFReal n =
      fun z : Fin n → ℝ ↦ ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (z i) :=
    funext (stdGaussianPiPDFReal_def n)
  rw [heq, volume_pi]
  exact MeasureTheory.Integrable.fintype_prod
    (μ := fun _ : Fin n ↦ (volume : Measure ℝ))
    (fun _ : Fin n ↦ ProbabilityTheory.integrable_gaussianPDFReal 0 1)

/-- The Lebesgue integral of `stdGaussianPiPDFReal n` over `Fin n → ℝ` equals `1`. -/
theorem integral_stdGaussianPiPDFReal (n : ℕ) :
    ∫ z : Fin n → ℝ, stdGaussianPiPDFReal n z = 1 := by
  rw [show (fun z ↦ stdGaussianPiPDFReal n z) =
      fun z ↦ ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (z i) from
      funext (stdGaussianPiPDFReal_def n)]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_pow,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_pow]

/-! ### 2. Exact Change-of-Variables Density Formula for Normalizing Flows -/

/-- Exact change-of-variables pushforward density for a base density `ρ`, inverse map `inv`, and
inverse Jacobian derivative `invDeriv`: `x ↦ ρ (inv x) * |(invDeriv x).det|`. -/
@[expose] noncomputable def pushforwardDensity {n : ℕ} (ρ : (Fin n → ℝ) → ℝ)
    (inv : (Fin n → ℝ) → (Fin n → ℝ))
    (invDeriv : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (x : Fin n → ℝ) : ℝ :=
  ρ (inv x) * |(invDeriv x).det|

theorem pushforwardDensity_def {n : ℕ} (ρ : (Fin n → ℝ) → ℝ)
    (inv : (Fin n → ℝ) → (Fin n → ℝ))
    (invDeriv : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (x : Fin n → ℝ) :
    pushforwardDensity ρ inv invDeriv x = ρ (inv x) * |(invDeriv x).det| := rfl

/-- The pushforward density is nonnegative whenever the base density is nonnegative at `inv x`. -/
theorem pushforwardDensity_nonneg {n : ℕ} {ρ : (Fin n → ℝ) → ℝ}
    {inv : (Fin n → ℝ) → (Fin n → ℝ)}
    {invDeriv : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {x : Fin n → ℝ} (hρ : 0 ≤ ρ (inv x)) :
    0 ≤ pushforwardDensity ρ inv invDeriv x :=
  mul_nonneg hρ (abs_nonneg _)

/-- The pushforward density is strictly positive when the base density is strictly positive at
`inv x` and the inverse Jacobian determinant is nonzero. -/
theorem pushforwardDensity_pos {n : ℕ} {ρ : (Fin n → ℝ) → ℝ}
    {inv : (Fin n → ℝ) → (Fin n → ℝ)}
    {invDeriv : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {x : Fin n → ℝ} (hρ : 0 < ρ (inv x)) (hdet : (invDeriv x).det ≠ 0) :
    0 < pushforwardDensity ρ inv invDeriv x :=
  mul_pos hρ (abs_pos.mpr hdet)

/-- Exact log-density change-of-variables identity:
`log (pushforwardDensity ρ inv invDeriv x) = log (ρ (inv x)) + log |(invDeriv x).det|`. -/
theorem log_pushforwardDensity {n : ℕ} {ρ : (Fin n → ℝ) → ℝ}
    {inv : (Fin n → ℝ) → (Fin n → ℝ)}
    {invDeriv : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {x : Fin n → ℝ} (hρ : ρ (inv x) ≠ 0) (hdet : (invDeriv x).det ≠ 0) :
    Real.log (pushforwardDensity ρ inv invDeriv x) =
      Real.log (ρ (inv x)) + Real.log |(invDeriv x).det| := by
  rw [pushforwardDensity_def, Real.log_mul hρ (abs_ne_zero.mpr hdet)]

/-- Master change-of-variables measure theorem for normalizing flows on `Fin n → ℝ`: pushing
forward a Lebesgue-density measure `volume.withDensity (ofReal ∘ ρ)` by a homeomorphism `T` whose
inverse `T.symm` has Fréchet derivative `invDeriv` everywhere yields the Lebesgue-density measure
with density `pushforwardDensity ρ T.symm invDeriv`. -/
theorem map_withDensity_eq_withDensity_pushforwardDensity {n : ℕ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (invDeriv : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hderiv : ∀ x, HasFDerivAt T.symm (invDeriv x) x)
    (ρ : (Fin n → ℝ) → ℝ) (hρ : ∀ z, 0 ≤ ρ z) :
    (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))).map T =
      volume.withDensity (fun x ↦ ENNReal.ofReal (pushforwardDensity ρ T.symm invDeriv x)) := by
  ext s hs
  rw [Measure.map_apply T.continuous.measurable hs,
    withDensity_apply _ (T.continuous.measurable hs), withDensity_apply _ hs]
  have hpre : T ⁻¹' s = T.symm '' s := by
    ext z
    constructor
    · intro hz
      exact ⟨T z, hz, T.symm_apply_apply z⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  rw [hpre, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x _ ↦ (hderiv x).hasFDerivWithinAt) T.symm.injective.injOn]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [pushforwardDensity_def, ENNReal.ofReal_mul (hρ (T.symm x)), mul_comm]

/-- Pushforward of the standard multivariate Gaussian measure under a homeomorphism `T` with
everywhere Fréchet-differentiable inverse `T.symm`. -/
theorem map_stdGaussianPiMeasure_eq_withDensity {n : ℕ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (invDeriv : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hderiv : ∀ x, HasFDerivAt T.symm (invDeriv x) x) :
    (stdGaussianPiMeasure n).map T =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (pushforwardDensity (stdGaussianPiPDFReal n) T.symm invDeriv x)) :=
  by
  rw [stdGaussianPiMeasure_eq_withDensity]
  exact map_withDensity_eq_withDensity_pushforwardDensity T invDeriv hderiv
    (stdGaussianPiPDFReal n) (stdGaussianPiPDFReal_nonneg n)

/-- The pushforward density of the standard multivariate Gaussian integrates to `1` over
`Fin n → ℝ`. -/
theorem integral_pushforwardDensity_stdGaussianPi_eq_one {n : ℕ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (invDeriv : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hderiv : ∀ x, HasFDerivAt T.symm (invDeriv x) x) :
    ∫ x : Fin n → ℝ, pushforwardDensity (stdGaussianPiPDFReal n) T.symm invDeriv x = 1 := by
  have hmap := map_stdGaussianPiMeasure_eq_withDensity T invDeriv hderiv
  have huniv :
      ∫⁻ x : Fin n → ℝ,
          ENNReal.ofReal (pushforwardDensity (stdGaussianPiPDFReal n) T.symm invDeriv x) = 1 := by
    have h1 := congrArg (fun μ : Measure (Fin n → ℝ) ↦ μ Set.univ) hmap
    simp only [Measure.map_apply T.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1.symm
  have hcont_pdf : Continuous (fun x ↦ stdGaussianPiPDFReal n (T.symm x)) :=
    (continuous_stdGaussianPiPDFReal n).comp T.symm.continuous
  have hae_det : AEMeasurable (fun x ↦ |(invDeriv x).det|) volume := by
    have h := MeasureTheory.aemeasurable_ofReal_abs_det_fderivWithin volume MeasurableSet.univ
      (fun x _ ↦ (hderiv x).hasFDerivWithinAt)
    have h' : AEMeasurable (fun x ↦ (ENNReal.ofReal |(invDeriv x).det|).toReal) volume := by
      simpa using h.ennreal_toReal
    exact h'.congr (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (abs_nonneg _))
  have hae_pf :
      AEStronglyMeasurable
        (fun x ↦ pushforwardDensity (stdGaussianPiPDFReal n) T.symm invDeriv x) volume := by
    exact (hcont_pdf.aemeasurable.mul hae_det).aestronglyMeasurable
  have hnonneg :
      ∀ x, 0 ≤ pushforwardDensity (stdGaussianPiPDFReal n) T.symm invDeriv x := fun x ↦
    pushforwardDensity_nonneg (stdGaussianPiPDFReal_nonneg n (T.symm x))
  have hint :
      Integrable (fun x ↦ pushforwardDensity (stdGaussianPiPDFReal n) T.symm invDeriv x) volume :=
    by
    refine ⟨hae_pf, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm :
        ∀ x, ‖pushforwardDensity (stdGaussianPiPDFReal n) T.symm invDeriv x‖ₑ =
          ENNReal.ofReal (pushforwardDensity (stdGaussianPiPDFReal n) T.symm invDeriv x) := by
      intro x
      rw [Real.eNorm_eq_ofReal (hnonneg x)]
    simp_rw [hnorm, huniv]
    exact ENNReal.one_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg),
    ← ENNReal.ofReal_one] at huniv
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg) zero_le_one).mp huniv

/-- Exact log-likelihood formula for a standard Gaussian normalizing flow. -/
theorem log_pushforwardDensity_stdGaussianPi {n : ℕ}
    (inv : (Fin n → ℝ) → (Fin n → ℝ))
    (invDeriv : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    {x : Fin n → ℝ} (hdet : (invDeriv x).det ≠ 0) :
    Real.log (pushforwardDensity (stdGaussianPiPDFReal n) inv invDeriv x) =
      -(n : ℝ) / 2 * Real.log (2 * Real.pi) - (∑ i : Fin n, (inv x i) ^ 2) / 2 +
        Real.log |(invDeriv x).det| := by
  rw [log_pushforwardDensity (stdGaussianPiPDFReal_pos n (inv x)).ne' hdet,
    log_stdGaussianPiPDFReal]

/-- Conditional normalizing flow change-of-variables theorem: for any conditioning parameter space
`Y` and family of homeomorphisms `T y` with Fréchet-differentiable inverses, the conditional
pushforward of the standard multivariate Gaussian has density
`pushforwardDensity (stdGaussianPiPDFReal n) (T y).symm (invDeriv y)`. -/
theorem map_stdGaussianPiMeasure_conditional_eq_withDensity {n : ℕ} {Y : Type*}
    (T : Y → ((Fin n → ℝ) ≃ₜ (Fin n → ℝ)))
    (invDeriv : Y → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (y : Y) (hderiv : ∀ x, HasFDerivAt (T y).symm (invDeriv y x) x) :
    (stdGaussianPiMeasure n).map (T y) =
      volume.withDensity
        (fun x ↦
          ENNReal.ofReal
            (pushforwardDensity (stdGaussianPiPDFReal n) (T y).symm (invDeriv y) x)) :=
  map_stdGaussianPiMeasure_eq_withDensity (T y) (invDeriv y) hderiv

/-- Chain rule for the inverse of a composition of two homeomorphisms `T₁.trans T₂`. -/
theorem hasFDerivAt_trans_symm {n : ℕ}
    {T₁ T₂ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)}
    {invDeriv₁ invDeriv₂ : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hderiv₁ : ∀ y, HasFDerivAt T₁.symm (invDeriv₁ y) y)
    (hderiv₂ : ∀ x, HasFDerivAt T₂.symm (invDeriv₂ x) x)
    (x : Fin n → ℝ) :
    HasFDerivAt (T₁.trans T₂).symm ((invDeriv₁ (T₂.symm x)).comp (invDeriv₂ x)) x :=
  (hderiv₁ (T₂.symm x)).comp x (hderiv₂ x)

/-- Multiplicative determinant rule for composition of continuous linear endomorphisms on
`Fin n → ℝ`. -/
theorem abs_det_comp {n : ℕ} (A B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    |(A.comp B).det| = |A.det| * |B.det| := by
  change |LinearMap.det ((A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
    (B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))| = _
  rw [LinearMap.det_comp, abs_mul]

/-- Additive log-absolute-determinant rule for composition of invertible continuous linear
endomorphisms on `Fin n → ℝ`. -/
theorem log_abs_det_comp {n : ℕ} {A B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    Real.log |(A.comp B).det| = Real.log |A.det| + Real.log |B.det| := by
  rw [abs_det_comp, Real.log_mul (abs_ne_zero.mpr hA) (abs_ne_zero.mpr hB)]

/-- Chain-rule factorization of `pushforwardDensity` across a left-to-right composition
`T₁.trans T₂`. -/
theorem pushforwardDensity_trans {n : ℕ}
    (ρ : (Fin n → ℝ) → ℝ)
    (T₁ T₂ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (invDeriv₁ invDeriv₂ : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (x : Fin n → ℝ) :
    pushforwardDensity ρ (T₁.trans T₂).symm
        (fun y ↦ (invDeriv₁ (T₂.symm y)).comp (invDeriv₂ y)) x =
      pushforwardDensity ρ T₁.symm invDeriv₁ (T₂.symm x) * |(invDeriv₂ x).det| := by
  simp only [pushforwardDensity_def, Homeomorph.symm_trans_apply, abs_det_comp]
  ring

/-! ### 3. Fréchet Derivatives & Triangular Jacobians of RealNVP Affine Coupling Layers -/

/-- If `f : (Fin n → ℝ) → E` depends only on the first `d` coordinates and has Fréchet derivative
`L` at `x`, then `L v = 0` for every direction `v` vanishing on the first `d` coordinates. -/
theorem fderiv_dependsOnlyOnPrefix_eq_zero {n : ℕ} {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin n → ℝ) → E} {L : (Fin n → ℝ) →L[ℝ] E} {x v : Fin n → ℝ}
    (hf : DependsOnlyOnPrefix d f) (hL : HasFDerivAt f L x)
    (hv : ∀ i : Fin n, i.val < d → v i = 0) :
    L v = 0 := by
  have hline : HasDerivAt (fun r : ℝ ↦ x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hL0 : HasFDerivAt f L (x + (0 : ℝ) • v) := by
    simpa using hL
  have hcomp : HasDerivAt (fun r : ℝ ↦ f (x + r • v)) (L v) 0 :=
    hL0.comp_hasDerivAt 0 hline
  have hconst : (fun r : ℝ ↦ f (x + r • v)) = fun _ ↦ f x := by
    funext r
    refine hf (x + r • v) x fun i hi ↦ ?_
    simp [hv i hi]
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) (f x))

/-- Specialization of `fderiv_dependsOnlyOnPrefix_eq_zero` to standard basis vectors `Pi.single j 1`
with `d ≤ j.val`. -/
theorem fderiv_dependsOnlyOnPrefix_single_eq_zero {n : ℕ} {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin n → ℝ) → E} {L : (Fin n → ℝ) →L[ℝ] E} {x : Fin n → ℝ} {j : Fin n}
    (hf : DependsOnlyOnPrefix d f) (hL : HasFDerivAt f L x) (hj : d ≤ j.val) :
    L (Pi.single j (1 : ℝ)) = 0 := by
  refine fderiv_dependsOnlyOnPrefix_eq_zero hf hL fun i hi ↦ ?_
  have hne : i ≠ j := fun h ↦ by
    subst h
    exact Nat.not_lt.mpr hj hi
  simp [Pi.single_eq_of_ne hne]

/-- Explicit coordinatewise Fréchet derivative of `affineCouplingForward d s t` at `x`, built from
the Fréchet derivatives `s' x` and `t' x` of `s` and `t`. -/
@[expose] noncomputable def affineCouplingForwardDeriv {n : ℕ} (d : ℕ)
    (s _t : (Fin n → ℝ) → Fin n → ℝ)
    (s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin n ↦
    if i.val < d then
      ContinuousLinearMap.proj (R := ℝ) i
    else
      Real.exp (s x i) • ContinuousLinearMap.proj (R := ℝ) i +
        (x i * Real.exp (s x i)) • ((ContinuousLinearMap.proj (R := ℝ) i).comp (s' x)) +
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (t' x))

theorem affineCouplingForwardDeriv_apply {n : ℕ} (d : ℕ)
    (s t : (Fin n → ℝ) → Fin n → ℝ)
    (s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (x v : Fin n → ℝ) (i : Fin n) :
    affineCouplingForwardDeriv d s t s' t' x v i =
      if i.val < d then v i
      else v i * Real.exp (s x i) + x i * Real.exp (s x i) * s' x v i + t' x v i := by
  by_cases hi : i.val < d
  · simp [affineCouplingForwardDeriv, hi]
  · simp only [affineCouplingForwardDeriv, ContinuousLinearMap.pi_apply, hi, ↓reduceIte,
      add_apply, smul_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul]
    ring

/-- The forward affine coupling map has exact Fréchet derivative `affineCouplingForwardDeriv` at
`x` whenever `s` and `t` have Fréchet derivatives `s' x` and `t' x` at `x`. -/
theorem hasFDerivAt_affineCouplingForward {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ}
    {s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {x : Fin n → ℝ} (hs' : HasFDerivAt s (s' x) x) (ht' : HasFDerivAt t (t' x) x) :
    HasFDerivAt (affineCouplingForward d s t) (affineCouplingForwardDeriv d s t s' t' x) x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  by_cases hi : i.val < d
  · have hfun : (fun y ↦ affineCouplingForward d s t y i) = fun y ↦ y i :=
      funext fun _ ↦ affineCouplingForward_of_lt hi
    have hlin : (ContinuousLinearMap.proj (R := ℝ) i).comp
        (affineCouplingForwardDeriv d s t s' t' x) =
        ContinuousLinearMap.proj (R := ℝ) i := by
      ext v
      simp [affineCouplingForwardDeriv_apply, hi]
    rw [hfun, hlin]
    exact hasFDerivAt_apply i x
  · have hle : d ≤ i.val := Nat.le_of_not_lt hi
    have hfun : (fun y ↦ affineCouplingForward d s t y i) =
        fun y ↦ y i * Real.exp (s y i) + t y i :=
      funext fun _ ↦ affineCouplingForward_of_le hle
    have hsi : HasFDerivAt (fun y ↦ s y i) ((ContinuousLinearMap.proj (R := ℝ) i).comp (s' x)) x :=
      (hasFDerivAt_pi'.mp hs') i
    have hti : HasFDerivAt (fun y ↦ t y i) ((ContinuousLinearMap.proj (R := ℝ) i).comp (t' x)) x :=
      (hasFDerivAt_pi'.mp ht') i
    have hcoord := ((hasFDerivAt_apply i x).mul hsi.exp).add hti
    have hlin :
        (ContinuousLinearMap.proj (R := ℝ) i).comp
          (affineCouplingForwardDeriv d s t s' t' x) =
          x i • (Real.exp (s x i) • ((ContinuousLinearMap.proj (R := ℝ) i).comp (s' x))) +
            Real.exp (s x i) • ContinuousLinearMap.proj (R := ℝ) i +
            (ContinuousLinearMap.proj (R := ℝ) i).comp (t' x) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        affineCouplingForwardDeriv_apply, hi, ↓reduceIte, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hfun, hlin]
    exact hcoord

/-- Standard-basis matrix entries of `affineCouplingForwardDeriv` are lower-triangular when `s`
and `t` depend only on the first `d` coordinates and are differentiable at `x`. -/
theorem toMatrix'_affineCouplingForwardDeriv_isLowerTriangular {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ}
    {s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {x : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : HasFDerivAt s (s' x) x) (ht' : HasFDerivAt t (t' x) x) :
    (LinearMap.toMatrix' (affineCouplingForwardDeriv d s t s' t' x :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).IsLowerTriangular := by
  intro i j hij
  have hij_lt : i < j := hij
  have hne : i ≠ j := ne_of_lt hij_lt
  rw [LinearMap.toMatrix'_apply]
  change affineCouplingForwardDeriv d s t s' t' x (Pi.single j (1 : ℝ)) i = 0
  rw [affineCouplingForwardDeriv_apply]
  by_cases hi : i.val < d
  · simp [hi, Pi.single_eq_of_ne hne]
  · have hj : d ≤ j.val := le_trans (Nat.le_of_not_lt hi) (Nat.le_of_lt hij_lt)
    have hs0 : s' x (Pi.single j (1 : ℝ)) = 0 :=
      fderiv_dependsOnlyOnPrefix_single_eq_zero hs hs' hj
    have ht0 : t' x (Pi.single j (1 : ℝ)) = 0 :=
      fderiv_dependsOnlyOnPrefix_single_eq_zero ht ht' hj
    simp [hi, Pi.single_eq_of_ne hne, hs0, ht0]

/-- Diagonal entries of the Jacobian matrix of `affineCouplingForwardDeriv` equal `1` for
`i.val < d` and `exp (s x i)` for `d ≤ i.val`. -/
theorem toMatrix'_affineCouplingForwardDeriv_diag {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ}
    {s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {x : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : HasFDerivAt s (s' x) x) (ht' : HasFDerivAt t (t' x) x) (i : Fin n) :
    LinearMap.toMatrix' (affineCouplingForwardDeriv d s t s' t' x :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) i i =
      if i.val < d then 1 else Real.exp (s x i) := by
  rw [LinearMap.toMatrix'_apply]
  change affineCouplingForwardDeriv d s t s' t' x (Pi.single i (1 : ℝ)) i = _
  rw [affineCouplingForwardDeriv_apply]
  by_cases hi : i.val < d
  · simp [hi]
  · have hle : d ≤ i.val := Nat.le_of_not_lt hi
    have hs0 : s' x (Pi.single i (1 : ℝ)) = 0 :=
      fderiv_dependsOnlyOnPrefix_single_eq_zero hs hs' hle
    have ht0 : t' x (Pi.single i (1 : ℝ)) = 0 :=
      fderiv_dependsOnlyOnPrefix_single_eq_zero ht ht' hle
    simp [hi, hs0, ht0]

/-- Exact Jacobian determinant theorem for RealNVP forward affine coupling layers: the determinant
of the Fréchet derivative equals `affineCouplingDet d s x`. -/
theorem det_affineCouplingForwardDeriv {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ}
    {s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {x : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : HasFDerivAt s (s' x) x) (ht' : HasFDerivAt t (t' x) x) :
    (affineCouplingForwardDeriv d s t s' t' x).det = affineCouplingDet d s x := by
  change LinearMap.det (affineCouplingForwardDeriv d s t s' t' x :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = affineCouplingDet d s x
  rw [← LinearMap.det_toMatrix',
    Matrix.det_of_isLowerTriangular _
      (toMatrix'_affineCouplingForwardDeriv_isLowerTriangular hs ht hs' ht'),
    affineCouplingDet_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact toMatrix'_affineCouplingForwardDeriv_diag hs ht hs' ht' i

/-- Exact log-absolute-determinant of the forward affine coupling Fréchet derivative. -/
theorem log_abs_det_affineCouplingForwardDeriv {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ}
    {s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {x : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : HasFDerivAt s (s' x) x) (ht' : HasFDerivAt t (t' x) x) :
    Real.log |(affineCouplingForwardDeriv d s t s' t' x).det| = affineCouplingLogDet d s x := by
  rw [det_affineCouplingForwardDeriv hs ht hs' ht', abs_of_pos (affineCouplingDet_pos d s x),
    log_affineCouplingDet]

/-- Explicit coordinatewise Fréchet derivative of `affineCouplingInverse d s t` at `y`, built from
the Fréchet derivatives `s' y` and `t' y` of `s` and `t`. -/
@[expose] noncomputable def affineCouplingInverseDeriv {n : ℕ} (d : ℕ)
    (s t : (Fin n → ℝ) → Fin n → ℝ)
    (s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (y : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin n ↦
    if i.val < d then
      ContinuousLinearMap.proj (R := ℝ) i
    else
      Real.exp (-(s y i)) •
        (ContinuousLinearMap.proj (R := ℝ) i -
          (ContinuousLinearMap.proj (R := ℝ) i).comp (t' y)) -
      (Real.exp (-(s y i)) * (y i - t y i)) •
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (s' y))

theorem affineCouplingInverseDeriv_apply {n : ℕ} (d : ℕ)
    (s t : (Fin n → ℝ) → Fin n → ℝ)
    (s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (y v : Fin n → ℝ) (i : Fin n) :
    affineCouplingInverseDeriv d s t s' t' y v i =
      if i.val < d then v i
      else Real.exp (-(s y i)) * (v i - t' y v i) -
        Real.exp (-(s y i)) * (y i - t y i) * s' y v i := by
  by_cases hi : i.val < d
  · simp [affineCouplingInverseDeriv, hi]
  · simp only [affineCouplingInverseDeriv, ContinuousLinearMap.pi_apply, hi, ↓reduceIte,
      sub_apply, smul_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul]

/-- The inverse affine coupling map has exact Fréchet derivative `affineCouplingInverseDeriv` at
`y` whenever `s` and `t` have Fréchet derivatives `s' y` and `t' y` at `y`. -/
theorem hasFDerivAt_affineCouplingInverse {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ}
    {s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {y : Fin n → ℝ} (hs' : HasFDerivAt s (s' y) y) (ht' : HasFDerivAt t (t' y) y) :
    HasFDerivAt (affineCouplingInverse d s t) (affineCouplingInverseDeriv d s t s' t' y) y := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  by_cases hi : i.val < d
  · have hfun : (fun z ↦ affineCouplingInverse d s t z i) = fun z ↦ z i :=
      funext fun _ ↦ affineCouplingInverse_of_lt hi
    have hlin : (ContinuousLinearMap.proj (R := ℝ) i).comp
        (affineCouplingInverseDeriv d s t s' t' y) =
        ContinuousLinearMap.proj (R := ℝ) i := by
      ext v
      simp [affineCouplingInverseDeriv_apply, hi]
    rw [hfun, hlin]
    exact hasFDerivAt_apply i y
  · have hle : d ≤ i.val := Nat.le_of_not_lt hi
    have hfun : (fun z ↦ affineCouplingInverse d s t z i) =
        fun z ↦ Real.exp (-(s z i)) * (z i - t z i) :=
      funext fun _ ↦ affineCouplingInverse_of_le hle
    have hsi : HasFDerivAt (fun z ↦ s z i) ((ContinuousLinearMap.proj (R := ℝ) i).comp (s' y)) y :=
      (hasFDerivAt_pi'.mp hs') i
    have hti : HasFDerivAt (fun z ↦ t z i) ((ContinuousLinearMap.proj (R := ℝ) i).comp (t' y)) y :=
      (hasFDerivAt_pi'.mp ht') i
    have hcoord := hsi.neg.exp.mul ((hasFDerivAt_apply i y).sub hti)
    have hlin :
        (ContinuousLinearMap.proj (R := ℝ) i).comp
          (affineCouplingInverseDeriv d s t s' t' y) =
          Real.exp (-(s y i)) •
            (ContinuousLinearMap.proj (R := ℝ) i -
              (ContinuousLinearMap.proj (R := ℝ) i).comp (t' y)) +
            (y i - t y i) •
              (Real.exp (-(s y i)) •
                -((ContinuousLinearMap.proj (R := ℝ) i).comp (s' y))) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        affineCouplingInverseDeriv_apply, hi, ↓reduceIte, add_apply, sub_apply, smul_apply,
        neg_apply, smul_eq_mul]
      ring
    rw [hfun, hlin]
    exact hcoord

/-- Standard-basis matrix entries of `affineCouplingInverseDeriv` are lower-triangular when `s`
and `t` depend only on the first `d` coordinates and are differentiable at `y`. -/
theorem toMatrix'_affineCouplingInverseDeriv_isLowerTriangular {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ}
    {s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {y : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : HasFDerivAt s (s' y) y) (ht' : HasFDerivAt t (t' y) y) :
    (LinearMap.toMatrix' (affineCouplingInverseDeriv d s t s' t' y :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).IsLowerTriangular := by
  intro i j hij
  have hij_lt : i < j := hij
  have hne : i ≠ j := ne_of_lt hij_lt
  rw [LinearMap.toMatrix'_apply]
  change affineCouplingInverseDeriv d s t s' t' y (Pi.single j (1 : ℝ)) i = 0
  rw [affineCouplingInverseDeriv_apply]
  by_cases hi : i.val < d
  · simp [hi, Pi.single_eq_of_ne hne]
  · have hj : d ≤ j.val := le_trans (Nat.le_of_not_lt hi) (Nat.le_of_lt hij_lt)
    have hs0 : s' y (Pi.single j (1 : ℝ)) = 0 :=
      fderiv_dependsOnlyOnPrefix_single_eq_zero hs hs' hj
    have ht0 : t' y (Pi.single j (1 : ℝ)) = 0 :=
      fderiv_dependsOnlyOnPrefix_single_eq_zero ht ht' hj
    simp [hi, Pi.single_eq_of_ne hne, hs0, ht0]

/-- Diagonal entries of the Jacobian matrix of `affineCouplingInverseDeriv` equal `1` for
`i.val < d` and `exp (-(s y i))` for `d ≤ i.val`. -/
theorem toMatrix'_affineCouplingInverseDeriv_diag {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ}
    {s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {y : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : HasFDerivAt s (s' y) y) (ht' : HasFDerivAt t (t' y) y) (i : Fin n) :
    LinearMap.toMatrix' (affineCouplingInverseDeriv d s t s' t' y :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) i i =
      if i.val < d then 1 else Real.exp (-(s y i)) := by
  rw [LinearMap.toMatrix'_apply]
  change affineCouplingInverseDeriv d s t s' t' y (Pi.single i (1 : ℝ)) i = _
  rw [affineCouplingInverseDeriv_apply]
  by_cases hi : i.val < d
  · simp [hi]
  · have hle : d ≤ i.val := Nat.le_of_not_lt hi
    have hs0 : s' y (Pi.single i (1 : ℝ)) = 0 :=
      fderiv_dependsOnlyOnPrefix_single_eq_zero hs hs' hle
    have ht0 : t' y (Pi.single i (1 : ℝ)) = 0 :=
      fderiv_dependsOnlyOnPrefix_single_eq_zero ht ht' hle
    simp [hi, hs0, ht0]

/-- Exact Jacobian determinant theorem for RealNVP inverse affine coupling layers: the determinant
of the inverse Fréchet derivative equals `(affineCouplingDet d s y)⁻¹`. -/
theorem det_affineCouplingInverseDeriv {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ}
    {s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {y : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : HasFDerivAt s (s' y) y) (ht' : HasFDerivAt t (t' y) y) :
    (affineCouplingInverseDeriv d s t s' t' y).det = (affineCouplingDet d s y)⁻¹ := by
  change LinearMap.det (affineCouplingInverseDeriv d s t s' t' y :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = (affineCouplingDet d s y)⁻¹
  rw [← LinearMap.det_toMatrix',
    Matrix.det_of_isLowerTriangular _
      (toMatrix'_affineCouplingInverseDeriv_isLowerTriangular hs ht hs' ht'),
    affineCouplingDet_def, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [toMatrix'_affineCouplingInverseDeriv_diag hs ht hs' ht' i]
  by_cases hi : i.val < d
  · simp [hi]
  · simp [hi, Real.exp_neg]

/-- Exponential form of the inverse affine coupling Jacobian determinant:
`(affineCouplingInverseDeriv d s t s' t' y).det = exp (-affineCouplingLogDet d s y)`. -/
theorem det_affineCouplingInverseDeriv_eq_exp_neg {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ}
    {s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {y : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : HasFDerivAt s (s' y) y) (ht' : HasFDerivAt t (t' y) y) :
    (affineCouplingInverseDeriv d s t s' t' y).det =
      Real.exp (-affineCouplingLogDet d s y) := by
  rw [det_affineCouplingInverseDeriv hs ht hs' ht', affineCouplingDet_eq_exp_logDet, Real.exp_neg]

/-- Exact log-absolute-determinant of the inverse affine coupling Fréchet derivative:
`log |(affineCouplingInverseDeriv d s t s' t' y).det| = -affineCouplingLogDet d s y`. -/
theorem log_abs_det_affineCouplingInverseDeriv {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ}
    {s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {y : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : HasFDerivAt s (s' y) y) (ht' : HasFDerivAt t (t' y) y) :
    Real.log |(affineCouplingInverseDeriv d s t s' t' y).det| =
      -affineCouplingLogDet d s y := by
  rw [det_affineCouplingInverseDeriv_eq_exp_neg hs ht hs' ht', abs_of_pos (Real.exp_pos _),
    Real.log_exp]

/-- RealNVP Gaussian pushforward density theorem: pushing forward the standard multivariate
Gaussian measure by a differentiable affine coupling homeomorphism yields the Lebesgue-density
measure with exact density
`x ↦ stdGaussianPiPDFReal n (affineCouplingInverse d s t x) * exp (-affineCouplingLogDet d s x)`.
-/
theorem map_stdGaussianPiMeasure_affineCouplingHomeomorph {n : ℕ} (d : ℕ)
    (s t : (Fin n → ℝ) → Fin n → ℝ)
    (s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hcs : Continuous s) (hct : Continuous t)
    (hs' : ∀ x, HasFDerivAt s (s' x) x) (ht' : ∀ x, HasFDerivAt t (t' x) x) :
    (stdGaussianPiMeasure n).map (affineCouplingHomeomorph d s t hs ht hcs hct) =
      volume.withDensity
        (fun x ↦
          ENNReal.ofReal
            (stdGaussianPiPDFReal n (affineCouplingInverse d s t x) *
              Real.exp (-affineCouplingLogDet d s x))) := by
  have hderiv : ∀ x,
      HasFDerivAt (affineCouplingHomeomorph d s t hs ht hcs hct).symm
        (affineCouplingInverseDeriv d s t s' t' x) x := fun x ↦ by
    have hfun : (affineCouplingHomeomorph d s t hs ht hcs hct).symm =
        affineCouplingInverse d s t :=
      funext (affineCouplingHomeomorph_symm_apply d s t hs ht hcs hct)
    rw [hfun]
    exact hasFDerivAt_affineCouplingInverse (hs' x) (ht' x)
  rw [map_stdGaussianPiMeasure_eq_withDensity (affineCouplingHomeomorph d s t hs ht hcs hct)
    (affineCouplingInverseDeriv d s t s' t') hderiv]
  congr 1
  funext x
  rw [pushforwardDensity_def, affineCouplingHomeomorph_symm_apply,
    det_affineCouplingInverseDeriv_eq_exp_neg hs ht (hs' x) (ht' x),
    abs_of_pos (Real.exp_pos _)]

/-! ### 4. Coordinate Permutation Layers and Multi-Layer Normalizing Flows -/

/-- Continuous linear map on `Fin n → ℝ` induced by a coordinate permutation `σ`. -/
@[expose] def permLayerCLM {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin n ↦ ContinuousLinearMap.proj (R := ℝ) (σ i)

@[simp]
theorem permLayerCLM_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    permLayerCLM σ x i = x (σ i) := rfl

/-- The coordinate permutation map `permLayerFun σ` has constant Fréchet derivative
`permLayerCLM σ`. -/
theorem hasFDerivAt_permLayerFun {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    HasFDerivAt (permLayerFun σ) (permLayerCLM σ) x := by
  have heq : permLayerFun σ = fun y ↦ permLayerCLM σ y := by
    funext y i
    exact permLayerFun_def σ y i
  rw [heq]
  exact (permLayerCLM σ).hasFDerivAt

/-- The determinant of `permLayerCLM σ` equals the sign of `σ` (hence has absolute value `1`). -/
theorem det_permLayerCLM {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permLayerCLM σ).det = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  have hlin : (permLayerCLM σ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      (σ.permMatrix ℝ).mulVecLin := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change permLayerCLM σ v i = Matrix.mulVec (σ.permMatrix ℝ) v i
    rw [permLayerCLM_apply, Matrix.permMatrix_mulVec]
    rfl
  change LinearMap.det (permLayerCLM σ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = _
  rw [hlin, Matrix.det_mulVecLin, Matrix.det_permutation]

/-- Every coordinate permutation layer has unit absolute Jacobian determinant. -/
@[simp]
theorem abs_det_permLayerCLM {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    |(permLayerCLM σ).det| = 1 := by
  rw [det_permLayerCLM]
  exact abs_unit_intCast (Equiv.Perm.sign σ)

/-- Coordinate permutation layers preserve the standard multivariate Gaussian probability measure on
`Fin n → ℝ`. -/
theorem map_stdGaussianPiMeasure_permLayerHomeomorph {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (stdGaussianPiMeasure n).map (permLayerHomeomorph σ) = stdGaussianPiMeasure n := by
  have hderiv : ∀ x, HasFDerivAt (permLayerHomeomorph σ).symm (permLayerCLM σ⁻¹) x := fun x ↦ by
    have hfun : (permLayerHomeomorph σ).symm = permLayerFun σ⁻¹ :=
      funext (permLayerHomeomorph_symm_apply σ)
    rw [hfun]
    exact hasFDerivAt_permLayerFun σ⁻¹ x
  rw [map_stdGaussianPiMeasure_eq_withDensity (permLayerHomeomorph σ) (fun _ ↦ permLayerCLM σ⁻¹)
    hderiv, stdGaussianPiMeasure_eq_withDensity]
  congr 1
  funext x
  rw [pushforwardDensity_def, abs_det_permLayerCLM, mul_one, permLayerHomeomorph_symm_apply,
    stdGaussianPiPDFReal_def, stdGaussianPiPDFReal_def]
  congr 1
  have heq : (fun i : Fin n ↦
      ProbabilityTheory.gaussianPDFReal 0 1 (permLayerFun σ⁻¹ x i)) =
      fun i : Fin n ↦ ProbabilityTheory.gaussianPDFReal 0 1 (x (σ⁻¹ i)) := by
    funext i
    rw [permLayerFun_def]
  rw [heq]
  exact Fintype.prod_equiv σ⁻¹
    (fun i ↦ ProbabilityTheory.gaussianPDFReal 0 1 (x (σ⁻¹ i)))
    (fun j ↦ ProbabilityTheory.gaussianPDFReal 0 1 (x j)) (fun _ ↦ rfl)

/-- A single differentiable layer in an alternating RealNVP normalizing flow on `Fin n → ℝ`: either
a differentiable prefix-dependent affine coupling layer or a coordinate permutation layer. -/
inductive FlowLayer (n : ℕ) where
  | coupling (d : ℕ) (s t : (Fin n → ℝ) → Fin n → ℝ)
      (s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
      (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
      (hs' : ∀ x, HasFDerivAt s (s' x) x) (ht' : ∀ x, HasFDerivAt t (t' x) x) : FlowLayer n
  | perm (σ : Equiv.Perm (Fin n)) : FlowLayer n

namespace FlowLayer

/-- Underlying self-homeomorphism of a single `FlowLayer`. -/
@[expose] noncomputable def toHomeomorph {n : ℕ} :
    FlowLayer n → ((Fin n → ℝ) ≃ₜ (Fin n → ℝ))
  | .coupling d s t _ _ hs ht hs' ht' =>
    affineCouplingHomeomorph d s t hs ht
      (continuous_iff_continuousAt.mpr fun x ↦ (hs' x).continuousAt)
      (continuous_iff_continuousAt.mpr fun x ↦ (ht' x).continuousAt)
  | .perm σ => permLayerHomeomorph σ

/-- Explicit Fréchet derivative of the inverse of a single `FlowLayer`. -/
@[expose] noncomputable def layerInvDeriv {n : ℕ} :
    FlowLayer n → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)
  | .coupling d s t s' t' _ _ _ _ => affineCouplingInverseDeriv d s t s' t'
  | .perm σ => fun _ ↦ permLayerCLM σ⁻¹

/-- Forward log-Jacobian contribution of a single `FlowLayer` (`affineCouplingLogDet` for coupling
layers, `0` for permutation layers). -/
@[expose] def layerLogDet {n : ℕ} : FlowLayer n → (Fin n → ℝ) → ℝ
  | .coupling d s _ _ _ _ _ _ _ => affineCouplingLogDet d s
  | .perm _ => fun _ ↦ 0

@[simp]
theorem toHomeomorph_coupling {n : ℕ} (d : ℕ) (s t : (Fin n → ℝ) → Fin n → ℝ)
    (s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : ∀ x, HasFDerivAt s (s' x) x) (ht' : ∀ x, HasFDerivAt t (t' x) x) :
    (FlowLayer.coupling d s t s' t' hs ht hs' ht').toHomeomorph =
      affineCouplingHomeomorph d s t hs ht
        (continuous_iff_continuousAt.mpr fun x ↦ (hs' x).continuousAt)
        (continuous_iff_continuousAt.mpr fun x ↦ (ht' x).continuousAt) := rfl

@[simp]
theorem toHomeomorph_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (FlowLayer.perm σ).toHomeomorph = permLayerHomeomorph σ := rfl

@[simp]
theorem layerInvDeriv_coupling {n : ℕ} (d : ℕ) (s t : (Fin n → ℝ) → Fin n → ℝ)
    (s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : ∀ x, HasFDerivAt s (s' x) x) (ht' : ∀ x, HasFDerivAt t (t' x) x) :
    (FlowLayer.coupling d s t s' t' hs ht hs' ht').layerInvDeriv =
      affineCouplingInverseDeriv d s t s' t' := rfl

@[simp]
theorem layerInvDeriv_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (FlowLayer.perm σ).layerInvDeriv x = permLayerCLM σ⁻¹ := rfl

@[simp]
theorem layerLogDet_coupling {n : ℕ} (d : ℕ) (s t : (Fin n → ℝ) → Fin n → ℝ)
    (s' t' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : ∀ x, HasFDerivAt s (s' x) x) (ht' : ∀ x, HasFDerivAt t (t' x) x) :
    (FlowLayer.coupling d s t s' t' hs ht hs' ht').layerLogDet = affineCouplingLogDet d s := rfl

@[simp]
theorem layerLogDet_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (FlowLayer.perm σ).layerLogDet x = 0 := rfl

/-- Every `FlowLayer` has Fréchet-differentiable inverse with derivative `layerInvDeriv`. -/
theorem hasFDerivAt_toHomeomorph_symm {n : ℕ} (L : FlowLayer n) (x : Fin n → ℝ) :
    HasFDerivAt L.toHomeomorph.symm (L.layerInvDeriv x) x := by
  cases L with
  | coupling d s t s' t' hs ht hs' ht' =>
    have hcs : Continuous s := continuous_iff_continuousAt.mpr fun y ↦ (hs' y).continuousAt
    have hct : Continuous t := continuous_iff_continuousAt.mpr fun y ↦ (ht' y).continuousAt
    have hfun : (FlowLayer.coupling d s t s' t' hs ht hs' ht').toHomeomorph.symm =
        affineCouplingInverse d s t :=
      funext (affineCouplingHomeomorph_symm_apply d s t hs ht hcs hct)
    rw [hfun]
    exact hasFDerivAt_affineCouplingInverse (hs' x) (ht' x)
  | perm σ =>
    have hfun : (FlowLayer.perm σ).toHomeomorph.symm = permLayerFun σ⁻¹ :=
      funext (permLayerHomeomorph_symm_apply σ)
    rw [hfun]
    exact hasFDerivAt_permLayerFun σ⁻¹ x

/-- The inverse Jacobian determinant of a single `FlowLayer` has absolute value
`exp (-L.layerLogDet x)`. -/
theorem abs_det_layerInvDeriv {n : ℕ} (L : FlowLayer n) (x : Fin n → ℝ) :
    |(L.layerInvDeriv x).det| = Real.exp (-L.layerLogDet x) := by
  cases L with
  | coupling d s t s' t' hs ht hs' ht' =>
    rw [layerInvDeriv, layerLogDet,
      det_affineCouplingInverseDeriv_eq_exp_neg hs ht (hs' x) (ht' x),
      abs_of_pos (Real.exp_pos _)]
  | perm σ =>
    simp [layerInvDeriv, layerLogDet]

/-- The inverse Jacobian determinant of a single `FlowLayer` is nonzero everywhere. -/
theorem det_layerInvDeriv_ne_zero {n : ℕ} (L : FlowLayer n) (x : Fin n → ℝ) :
    (L.layerInvDeriv x).det ≠ 0 := by
  intro h0
  have h1 := abs_det_layerInvDeriv L x
  rw [h0, abs_zero] at h1
  exact (Real.exp_pos _).ne h1

/-- Left-to-right composition of a finite list of `FlowLayer`s as a self-homeomorphism of
`Fin n → ℝ`, built directly from `composeHomeomorphList`. -/
@[expose] noncomputable def composeHomeomorph {n : ℕ} (ls : List (FlowLayer n)) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  composeHomeomorphList (ls.map FlowLayer.toHomeomorph)

/-- Explicit chain-rule Fréchet derivative of `(composeHomeomorph ls).symm`. -/
@[expose] noncomputable def invDeriv {n : ℕ} :
    List (FlowLayer n) → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)
  | [], _ => ContinuousLinearMap.id ℝ (Fin n → ℝ)
  | L :: ls, x =>
    (L.layerInvDeriv ((composeHomeomorph ls).symm x)).comp (invDeriv ls x)

/-- Total forward log-Jacobian accumulated along the inverse pass of `ls`. -/
@[expose] noncomputable def totalLogDetAlongInv {n : ℕ} :
    List (FlowLayer n) → (Fin n → ℝ) → ℝ
  | [], _ => 0
  | L :: ls, x =>
    L.layerLogDet ((composeHomeomorph ls).symm x) + totalLogDetAlongInv ls x

@[simp]
theorem composeHomeomorph_nil {n : ℕ} :
    composeHomeomorph ([] : List (FlowLayer n)) = Homeomorph.refl (Fin n → ℝ) := by
  simp [composeHomeomorph]

@[simp]
theorem composeHomeomorph_cons {n : ℕ} (L : FlowLayer n) (ls : List (FlowLayer n)) :
    composeHomeomorph (L :: ls) = L.toHomeomorph.trans (composeHomeomorph ls) := by
  simp [composeHomeomorph]

@[simp]
theorem invDeriv_nil {n : ℕ} (x : Fin n → ℝ) :
    invDeriv ([] : List (FlowLayer n)) x = ContinuousLinearMap.id ℝ (Fin n → ℝ) := rfl

@[simp]
theorem invDeriv_cons {n : ℕ} (L : FlowLayer n) (ls : List (FlowLayer n)) (x : Fin n → ℝ) :
    invDeriv (L :: ls) x =
      (L.layerInvDeriv ((composeHomeomorph ls).symm x)).comp (invDeriv ls x) := rfl

@[simp]
theorem totalLogDetAlongInv_nil {n : ℕ} (x : Fin n → ℝ) :
    totalLogDetAlongInv ([] : List (FlowLayer n)) x = 0 := rfl

@[simp]
theorem totalLogDetAlongInv_cons {n : ℕ} (L : FlowLayer n) (ls : List (FlowLayer n))
    (x : Fin n → ℝ) :
    totalLogDetAlongInv (L :: ls) x =
      L.layerLogDet ((composeHomeomorph ls).symm x) + totalLogDetAlongInv ls x := rfl

/-- The inverse of a multi-layer RealNVP normalizing flow is everywhere Fréchet differentiable
with explicit derivative `invDeriv ls`. -/
theorem hasFDerivAt_composeHomeomorph_symm {n : ℕ} (ls : List (FlowLayer n)) (x : Fin n → ℝ) :
    HasFDerivAt (composeHomeomorph ls).symm (invDeriv ls x) x := by
  induction ls generalizing x with
  | nil =>
    simpa [invDeriv] using (hasFDerivAt_id (𝕜 := ℝ) x)
  | cons L ls ih =>
    rw [composeHomeomorph_cons, invDeriv]
    exact hasFDerivAt_trans_symm L.hasFDerivAt_toHomeomorph_symm ih x

/-- Exact absolute Jacobian determinant of the inverse pass of a multi-layer RealNVP flow:
`|(invDeriv ls x).det| = exp (-totalLogDetAlongInv ls x)`. -/
theorem abs_det_invDeriv {n : ℕ} (ls : List (FlowLayer n)) (x : Fin n → ℝ) :
    |(invDeriv ls x).det| = Real.exp (-totalLogDetAlongInv ls x) := by
  induction ls generalizing x with
  | nil =>
    simp [invDeriv, totalLogDetAlongInv, ContinuousLinearMap.det]
  | cons L ls ih =>
    rw [invDeriv, totalLogDetAlongInv, abs_det_comp, abs_det_layerInvDeriv, ih, ← Real.exp_add]
    congr 1
    ring

/-- Exact log-absolute-determinant of the inverse pass of a multi-layer RealNVP flow:
`log |(invDeriv ls x).det| = -totalLogDetAlongInv ls x`. -/
theorem log_abs_det_invDeriv {n : ℕ} (ls : List (FlowLayer n)) (x : Fin n → ℝ) :
    Real.log |(invDeriv ls x).det| = -totalLogDetAlongInv ls x := by
  rw [abs_det_invDeriv, Real.log_exp]

/-- Exact Gaussian pushforward density theorem for a multi-layer alternating RealNVP normalizing
flow composed of differentiable affine coupling layers and coordinate permutation layers. -/
theorem map_stdGaussianPiMeasure_composeHomeomorph {n : ℕ} (ls : List (FlowLayer n)) :
    (stdGaussianPiMeasure n).map (composeHomeomorph ls) =
      volume.withDensity
        (fun x ↦
          ENNReal.ofReal
            (stdGaussianPiPDFReal n ((composeHomeomorph ls).symm x) *
              Real.exp (-totalLogDetAlongInv ls x))) := by
  rw [map_stdGaussianPiMeasure_eq_withDensity (composeHomeomorph ls) (invDeriv ls)
    (hasFDerivAt_composeHomeomorph_symm ls)]
  congr 1
  funext x
  rw [pushforwardDensity_def, abs_det_invDeriv]

end FlowLayer

/-! ### 5. Nontrivial Differentiable Witness on `Fin 2 → ℝ` -/

/-- Exact Fréchet derivative of `exampleCouplingScale` at `x : Fin 2 → ℝ`:
`v ↦ ![0, v 0]`. -/
@[expose] def exampleCouplingScaleDeriv (_ : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 2 ↦
    if i = 1 then ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) else 0

/-- Exact Fréchet derivative of `exampleCouplingShift` at `x : Fin 2 → ℝ`:
`v ↦ ![0, 2 * x 0 * v 0]`. -/
@[expose] def exampleCouplingShiftDeriv (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 2 ↦
    if i = 1 then (2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) else 0

theorem exampleCouplingScaleDeriv_apply (x v : Fin 2 → ℝ) (i : Fin 2) :
    exampleCouplingScaleDeriv x v i = if i = 1 then v 0 else 0 := by
  by_cases hi : i = 1 <;> simp [exampleCouplingScaleDeriv, hi]

theorem exampleCouplingShiftDeriv_apply (x v : Fin 2 → ℝ) (i : Fin 2) :
    exampleCouplingShiftDeriv x v i = if i = 1 then 2 * x 0 * v 0 else 0 := by
  by_cases hi : i = 1 <;> simp [exampleCouplingShiftDeriv, hi, mul_assoc]

/-- `exampleCouplingScale` has Fréchet derivative `exampleCouplingScaleDeriv x` everywhere. -/
theorem hasFDerivAt_exampleCouplingScale (x : Fin 2 → ℝ) :
    HasFDerivAt exampleCouplingScale (exampleCouplingScaleDeriv x) x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  by_cases hi : i = 1
  · subst hi
    have hfun : (fun y ↦ exampleCouplingScale y 1) = fun y ↦ y 0 :=
      funext fun y ↦ by simp [exampleCouplingScale_def]
    have hlin : (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (exampleCouplingScaleDeriv x) = ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) := by
      ext v
      simp [exampleCouplingScaleDeriv_apply]
    rw [hfun, hlin]
    exact hasFDerivAt_apply (0 : Fin 2) x
  · have hfun : (fun y ↦ exampleCouplingScale y i) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by simp [exampleCouplingScale_def, hi]
    have hlin : (ContinuousLinearMap.proj (R := ℝ) i).comp
        (exampleCouplingScaleDeriv x) = 0 := by
      ext v
      simp [exampleCouplingScaleDeriv_apply, hi]
    rw [hfun, hlin]
    exact hasFDerivAt_const (0 : ℝ) x

/-- `exampleCouplingShift` has Fréchet derivative `exampleCouplingShiftDeriv x` everywhere. -/
theorem hasFDerivAt_exampleCouplingShift (x : Fin 2 → ℝ) :
    HasFDerivAt exampleCouplingShift (exampleCouplingShiftDeriv x) x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  by_cases hi : i = 1
  · subst hi
    have hfun : (fun y ↦ exampleCouplingShift y 1) = fun y ↦ y 0 * y 0 :=
      funext fun y ↦ by simp [exampleCouplingShift_def, sq]
    have hcoord := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x).mul
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x)
    have hlin : (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (exampleCouplingShiftDeriv x) =
        x 0 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
          x 0 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        exampleCouplingShiftDeriv_apply, ↓reduceIte, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hfun, hlin]
    exact hcoord
  · have hfun : (fun y ↦ exampleCouplingShift y i) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by simp [exampleCouplingShift_def, hi]
    have hlin : (ContinuousLinearMap.proj (R := ℝ) i).comp
        (exampleCouplingShiftDeriv x) = 0 := by
      ext v
      simp [exampleCouplingShiftDeriv_apply, hi]
    rw [hfun, hlin]
    exact hasFDerivAt_const (0 : ℝ) x

/-- `exampleCouplingHomeomorph` is everywhere Fréchet differentiable with derivative
`affineCouplingForwardDeriv 1 exampleCouplingScale exampleCouplingShift ...`. -/
theorem hasFDerivAt_exampleCouplingHomeomorph (x : Fin 2 → ℝ) :
    HasFDerivAt exampleCouplingHomeomorph
      (affineCouplingForwardDeriv 1 exampleCouplingScale exampleCouplingShift
        exampleCouplingScaleDeriv exampleCouplingShiftDeriv x) x := by
  have hfun : (exampleCouplingHomeomorph : (Fin 2 → ℝ) → Fin 2 → ℝ) =
      affineCouplingForward 1 exampleCouplingScale exampleCouplingShift := by
    funext y i
    fin_cases i
    · change exampleCouplingHomeomorph y 0 =
        affineCouplingForward 1 exampleCouplingScale exampleCouplingShift y 0
      rw [exampleCouplingHomeomorph_apply_zero,
        affineCouplingForward_of_lt (by decide : (0 : Fin 2).val < 1)]
    · change exampleCouplingHomeomorph y 1 =
        affineCouplingForward 1 exampleCouplingScale exampleCouplingShift y 1
      rw [exampleCouplingHomeomorph_apply_one,
        affineCouplingForward_of_le (by decide : 1 ≤ (1 : Fin 2).val)]
      simp [exampleCouplingScale_def, exampleCouplingShift_def]
  rw [hfun]
  exact hasFDerivAt_affineCouplingForward
    (hasFDerivAt_exampleCouplingScale x) (hasFDerivAt_exampleCouplingShift x)

/-- Exact Jacobian determinant of the Fréchet derivative of `exampleCouplingHomeomorph` at `x`:
it equals `Real.exp (x 0)`. -/
theorem det_exampleCouplingForwardDeriv (x : Fin 2 → ℝ) :
    (affineCouplingForwardDeriv 1 exampleCouplingScale exampleCouplingShift
      exampleCouplingScaleDeriv exampleCouplingShiftDeriv x).det = Real.exp (x 0) := by
  rw [det_affineCouplingForwardDeriv exampleCouplingScale_dependsOnlyOnPrefix
    exampleCouplingShift_dependsOnlyOnPrefix (hasFDerivAt_exampleCouplingScale x)
    (hasFDerivAt_exampleCouplingShift x), affineCouplingDet_exampleCouplingScale]

/-- Exact Gaussian pushforward density theorem for `exampleCouplingHomeomorph` on `Fin 2 → ℝ`:
pushing forward `stdGaussianPiMeasure 2` yields the Lebesgue-density measure with density
`x ↦ stdGaussianPiPDFReal 2 (exampleCouplingHomeomorph.symm x) * Real.exp (-(x 0))`. -/
theorem map_stdGaussianPiMeasure_exampleCoupling :
    (stdGaussianPiMeasure 2).map exampleCouplingHomeomorph =
      volume.withDensity
        (fun x ↦
          ENNReal.ofReal
            (stdGaussianPiPDFReal 2 (exampleCouplingHomeomorph.symm x) * Real.exp (-(x 0)))) := by
  have hhomeo :
      exampleCouplingHomeomorph =
        affineCouplingHomeomorph 1 exampleCouplingScale exampleCouplingShift
          exampleCouplingScale_dependsOnlyOnPrefix exampleCouplingShift_dependsOnlyOnPrefix
          continuous_exampleCouplingScale continuous_exampleCouplingShift := by
    ext x i
    fin_cases i
    · change exampleCouplingHomeomorph x 0 =
        affineCouplingHomeomorph 1 exampleCouplingScale exampleCouplingShift
          exampleCouplingScale_dependsOnlyOnPrefix exampleCouplingShift_dependsOnlyOnPrefix
          continuous_exampleCouplingScale continuous_exampleCouplingShift x 0
      rw [exampleCouplingHomeomorph_apply_zero, affineCouplingHomeomorph_apply,
        affineCouplingForward_of_lt (by decide : (0 : Fin 2).val < 1)]
    · change exampleCouplingHomeomorph x 1 =
        affineCouplingHomeomorph 1 exampleCouplingScale exampleCouplingShift
          exampleCouplingScale_dependsOnlyOnPrefix exampleCouplingShift_dependsOnlyOnPrefix
          continuous_exampleCouplingScale continuous_exampleCouplingShift x 1
      rw [exampleCouplingHomeomorph_apply_one, affineCouplingHomeomorph_apply,
        affineCouplingForward_of_le (by decide : 1 ≤ (1 : Fin 2).val)]
      simp [exampleCouplingScale_def, exampleCouplingShift_def]
  rw [hhomeo,
    map_stdGaussianPiMeasure_affineCouplingHomeomorph 1 exampleCouplingScale exampleCouplingShift
      exampleCouplingScaleDeriv exampleCouplingShiftDeriv
      exampleCouplingScale_dependsOnlyOnPrefix exampleCouplingShift_dependsOnlyOnPrefix
      continuous_exampleCouplingScale continuous_exampleCouplingShift
      hasFDerivAt_exampleCouplingScale hasFDerivAt_exampleCouplingShift]
  congr 1
  funext x
  rw [affineCouplingHomeomorph_symm_apply, affineCouplingLogDet_exampleCouplingScale]

/-- Concrete `FlowLayer 2` witness wrapping the nonlinear coupling layer
`(x₀, x₁) ↦ (x₀, x₁ * exp x₀ + x₀ ^ 2)`. -/
@[expose] noncomputable def exampleCouplingFlowLayer : FlowLayer 2 :=
  FlowLayer.coupling 1 exampleCouplingScale exampleCouplingShift
    exampleCouplingScaleDeriv exampleCouplingShiftDeriv
    exampleCouplingScale_dependsOnlyOnPrefix exampleCouplingShift_dependsOnlyOnPrefix
    hasFDerivAt_exampleCouplingScale hasFDerivAt_exampleCouplingShift

/-- Concrete two-layer alternating RealNVP flow on `Fin 2 → ℝ` consisting of
`exampleCouplingFlowLayer` followed by a coordinate swap `Equiv.swap 0 1`. -/
@[expose] noncomputable def exampleAlternatingFlow : List (FlowLayer 2) :=
  [exampleCouplingFlowLayer, FlowLayer.perm (Equiv.swap (0 : Fin 2) 1)]

/-- Exact log-absolute-determinant of the inverse of `exampleAlternatingFlow` at `x`: because the
trailing swap exchanges coordinates `0` and `1`, the coupling layer evaluates at `x 1`, giving
`-(x 1)`. -/
theorem log_abs_det_invDeriv_exampleAlternatingFlow (x : Fin 2 → ℝ) :
    Real.log |(FlowLayer.invDeriv exampleAlternatingFlow x).det| = -(x 1) := by
  rw [FlowLayer.log_abs_det_invDeriv]
  simp only [exampleAlternatingFlow, exampleCouplingFlowLayer, FlowLayer.totalLogDetAlongInv,
    FlowLayer.layerLogDet, FlowLayer.composeHomeomorph_cons, FlowLayer.composeHomeomorph_nil,
    FlowLayer.toHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.refl_symm,
    Homeomorph.refl_apply, permLayerHomeomorph_symm_apply, add_zero,
    affineCouplingLogDet_exampleCouplingScale, permLayerFun_def]
  simp

end PaperLib.Analysis
