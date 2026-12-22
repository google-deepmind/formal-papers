module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Circularly Symmetric Complex Gaussian Measures and Product Expectations

This module defines the circularly symmetric scalar complex Gaussian probability measure
`ProbabilityTheory.circularComplexGaussianMeasure v` on `ℂ` with complex variance `v : ℝ` (and
vanishing pseudocovariance) as the single-coordinate pushforward of
`TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) (Matrix.diagonal fun _ ↦ v)`.
For `v ≤ 0`, the measure reduces to the point mass `Measure.dirac 0`.

For `v > 0`, the modulus `‖z‖` under `circularComplexGaussianMeasure v` follows the two-degree
Rayleigh/chi law `TauCeti.Probability.chiMeasure 2 (Real.sqrt (v / 2))`, yielding exact closed-form
expectations for `‖z‖`, `‖z‖ ^ 2`, `(‖z‖ + a) ^ 2`, and `(‖z‖ + v) ^ 2` across all `v ≥ 0` and
`a ≥ 0`. On finite index types `ι`, diagonal proper complex Gaussian vectors have mutually
independent coordinates distributed as `circularComplexGaussianMeasure (v i)`, giving product
moment formulas both for diagonal proper complex Gaussian vectors and for arbitrary mutually
independent circular complex Gaussian families.

## Main declarations

* `ProbabilityTheory.circularComplexGaussianMeasure`,
  `ProbabilityTheory.circularComplexGaussianMeasure_def`: circularly symmetric scalar complex
  Gaussian measure on `ℂ` and its defining equation.
* `ProbabilityTheory.isProbabilityMeasure_circularComplexGaussianMeasure`,
  `ProbabilityTheory.isGaussian_circularComplexGaussianMeasure`: probability and real-Gaussian
  structure instances for all `v : ℝ`.
* `ProbabilityTheory.circularComplexGaussianMeasure_nonpos`,
  `ProbabilityTheory.circularComplexGaussianMeasure_zero`,
  `ProbabilityTheory.integral_id_circularComplexGaussian`: degenerate Dirac reduction for `v ≤ 0`
  and vanishing first moment.
* `ProbabilityTheory.map_norm_circularComplexGaussian`,
  `ProbabilityTheory.integral_norm_circularComplexGaussian`,
  `ProbabilityTheory.integral_norm_sq_circularComplexGaussian`,
  `ProbabilityTheory.integral_norm_add_const_sq_circularComplexGaussian`,
  `ProbabilityTheory.integral_norm_add_var_sq_circularComplexGaussian`: Rayleigh modulus law and
  exact first, second, and shifted quadratic modulus moments.
* `ProbabilityTheory.iIndepFun_eval_properComplexGaussianMeasure_diagonal`,
  `ProbabilityTheory.hasLaw_eval_properComplexGaussianMeasure_diagonal`,
  `ProbabilityTheory.integral_prod_norm_add_const_sq_properComplexGaussianMeasure_diagonal`,
  `ProbabilityTheory.iIndepFun.integral_prod_norm_add_const_sq_circularComplexGaussian`:
  coordinate independence, marginal laws, and product expectation formulas for diagonal proper
  complex Gaussians and independent circular complex Gaussian families.
* `ProbabilityTheory.integral_norm_circularComplexGaussian_sixteen`,
  `ProbabilityTheory.integral_norm_sq_circularComplexGaussian_sixteen`,
  `ProbabilityTheory.integral_norm_add_var_sq_circularComplexGaussian_sixteen`: closed-form
  modulus moment evaluations at `v = 16`.

## References

* Matteo Nerini, Gabriele Gradoni, Bruno Clerckx, *Physics-Compliant Modeling and Scaling Laws
  of Multi-RIS Aided Systems*, arXiv:2410.13089 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder ENNReal NNReal

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

private lemma posSemidef_diagonal_ofReal_iff {ι : Type*} [DecidableEq ι] (v : ι → ℝ) :
    (Matrix.diagonal fun i ↦ (v i : ℂ)).PosSemidef ↔ ∀ i, 0 ≤ v i := by
  rw [Matrix.posSemidef_diagonal_iff]
  refine forall_congr' fun i ↦ ?_
  rw [RCLike.nonneg_iff]
  simp

/-! ### 1. Circularly Symmetric Scalar Complex Gaussian Measure -/

section ScalarCircularGaussian

/-- The circularly symmetric scalar complex Gaussian measure on `ℂ` with variance `v : ℝ` (and
pseudocovariance `0`). When `v ≤ 0`, it reduces to `Measure.dirac 0`. -/
def circularComplexGaussianMeasure (v : ℝ) : Measure ℂ :=
  (properComplexGaussianMeasure (0 : Unit → ℂ) (Matrix.diagonal fun _ ↦ (v : ℂ))).map
    (fun z ↦ z ())

/-- Defining equation for `circularComplexGaussianMeasure`. -/
theorem circularComplexGaussianMeasure_def (v : ℝ) :
    circularComplexGaussianMeasure v =
      (properComplexGaussianMeasure (0 : Unit → ℂ) (Matrix.diagonal fun _ ↦ (v : ℂ))).map
        (fun z ↦ z ()) := by
  rfl

instance isProbabilityMeasure_circularComplexGaussianMeasure (v : ℝ) :
    IsProbabilityMeasure (circularComplexGaussianMeasure v) := by
  rw [circularComplexGaussianMeasure_def]
  infer_instance

instance isGaussian_circularComplexGaussianMeasure (v : ℝ) :
    IsGaussian (circularComplexGaussianMeasure v) := by
  rw [circularComplexGaussianMeasure_def]
  exact isGaussian_map_of_measurable
    (L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℂ) ()) (by fun_prop)

private lemma measurable_eval_unit : Measurable (fun z : Unit → ℂ ↦ z ()) :=
  (continuous_apply ()).measurable

/-- For nonpositive variance `v ≤ 0`, `circularComplexGaussianMeasure v` is `Measure.dirac 0`. -/
theorem circularComplexGaussianMeasure_nonpos {v : ℝ} (hv : v ≤ 0) :
    circularComplexGaussianMeasure v = Measure.dirac 0 := by
  rw [circularComplexGaussianMeasure_def]
  rcases eq_or_lt_of_le hv with rfl | hv_neg
  · have hdiag : (Matrix.diagonal fun _ : Unit ↦ ((0 : ℝ) : ℂ)) = 0 := by
      ext i j; simp
    rw [hdiag, properComplexGaussianMeasure_zero, Measure.map_dirac' measurable_eval_unit]
    rfl
  · have hnot : ¬ (Matrix.diagonal fun _ : Unit ↦ (v : ℂ)).PosSemidef := by
      rw [posSemidef_diagonal_ofReal_iff]
      exact fun h ↦ not_lt_of_ge (h ()) hv_neg
    rw [properComplexGaussianMeasure_of_not_posSemidef 0 hnot,
      Measure.map_dirac' measurable_eval_unit]
    rfl

/-- At variance zero, `circularComplexGaussianMeasure 0` is `Measure.dirac 0`. -/
@[simp]
theorem circularComplexGaussianMeasure_zero :
    circularComplexGaussianMeasure 0 = Measure.dirac 0 :=
  circularComplexGaussianMeasure_nonpos le_rfl

/-- The Bochner mean of `circularComplexGaussianMeasure v` is `0` for every `v : ℝ`. -/
@[simp]
theorem integral_id_circularComplexGaussian (v : ℝ) :
    ∫ z : ℂ, z ∂circularComplexGaussianMeasure v = 0 := by
  rw [circularComplexGaussianMeasure_def,
    integral_map measurable_eval_unit.aemeasurable (by fun_prop)]
  simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℂ) ()).integral_comp_comm
    (IsGaussian.integrable_id (μ := properComplexGaussianMeasure (0 : Unit → ℂ)
      (Matrix.diagonal fun _ ↦ (v : ℂ))))

/-- For `0 < v`, the modulus `‖z‖` under `circularComplexGaussianMeasure v` has the Rayleigh law
`TauCeti.Probability.chiMeasure 2 (Real.sqrt (v / 2))`. -/
theorem map_norm_circularComplexGaussian {v : ℝ} (hv : 0 < v) :
    (circularComplexGaussianMeasure v).map (fun z : ℂ ↦ ‖z‖) =
      chiMeasure 2 (Real.sqrt (v / 2)) := by
  let C : Matrix Unit Unit ℂ := Matrix.diagonal fun _ ↦ (v : ℂ)
  have hC : C.PosSemidef := (posSemidef_diagonal_ofReal_iff _).mpr fun _ ↦ hv.le
  have hnorm := map_norm_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ) hC ()
    (by simpa [C] using hv)
  rw [circularComplexGaussianMeasure_def,
    Measure.map_map (by fun_prop) measurable_eval_unit]
  simpa [C, Function.comp_def] using hnorm

/-- The squared modulus `‖z‖ ^ 2` is integrable under `circularComplexGaussianMeasure v` for
every `v : ℝ`. -/
theorem integrable_norm_sq_circularComplexGaussian (v : ℝ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (circularComplexGaussianMeasure v) := by
  rw [circularComplexGaussianMeasure_def,
    integrable_map_measure (by fun_prop) measurable_eval_unit.aemeasurable]
  simpa [Function.comp_def] using
    integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ)
      (Matrix.diagonal fun _ ↦ (v : ℂ)) ()

/-- The modulus `‖z‖` is integrable under `circularComplexGaussianMeasure v` for every `v : ℝ`. -/
theorem integrable_norm_circularComplexGaussian (v : ℝ) :
    Integrable (fun z : ℂ ↦ ‖z‖) (circularComplexGaussianMeasure v) := by
  refine ((integrable_const (1 : ℝ)).add
    (integrable_norm_sq_circularComplexGaussian v)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg z)]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖z‖ - 1)]

/-- For any `a v : ℝ`, `(‖z‖ + a) ^ 2` is integrable under `circularComplexGaussianMeasure v`. -/
theorem integrable_norm_add_const_sq_circularComplexGaussian (a v : ℝ) :
    Integrable (fun z : ℂ ↦ (‖z‖ + a) ^ 2) (circularComplexGaussianMeasure v) := by
  have hsq : (fun z : ℂ ↦ (‖z‖ + a) ^ 2) =
      fun z : ℂ ↦ ‖z‖ ^ 2 + (2 * a) * ‖z‖ + a ^ 2 := by
    ext z; ring
  rw [hsq]
  exact ((integrable_norm_sq_circularComplexGaussian v).add
    ((integrable_norm_circularComplexGaussian v).const_mul (2 * a))).add (integrable_const _)

/-- Exact Rayleigh first moment: for `0 ≤ v`,
`∫ z : ℂ, ‖z‖ ∂circularComplexGaussianMeasure v = Real.sqrt (Real.pi / 4 * v)`. -/
theorem integral_norm_circularComplexGaussian {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ℂ, ‖z‖ ∂circularComplexGaussianMeasure v = Real.sqrt (Real.pi / 4 * v) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp
  · have hs_pos : 0 < Real.sqrt (v / 2) := Real.sqrt_pos.mpr (half_pos hv_pos)
    have hmap := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ)
      (map_norm_circularComplexGaussian hv_pos)
    rw [integral_map (by fun_prop) (by fun_prop),
      integral_id_chiMeasure (by norm_num) hs_pos] at hmap
    have hgamma_num : Real.Gamma ((2 + 1 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      have h1 : (2 + 1 : ℝ) / 2 = (1 / 2 : ℝ) + 1 := by ring
      rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hgamma_den : Real.Gamma ((2 : ℝ) / 2) = 1 := by
      rw [div_self two_ne_zero, Real.Gamma_one]
    have hsqrt_v : Real.sqrt (v / 2) * Real.sqrt 2 = Real.sqrt v := by
      rw [← Real.sqrt_mul (half_pos hv_pos).le, div_mul_cancel₀ v two_ne_zero]
    rw [hmap, hgamma_num, hgamma_den, div_one, hsqrt_v]
    calc
      Real.sqrt v * ((1 / 2 : ℝ) * Real.sqrt Real.pi)
          = Real.sqrt (1 / 4 : ℝ) * (Real.sqrt Real.pi * Real.sqrt v) := by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            ring
      _ = Real.sqrt (Real.pi / 4 * v) := by
            rw [← Real.sqrt_mul Real.pi_pos.le, ← Real.sqrt_mul (by norm_num)]
            congr 1
            ring

/-- Exact second modulus moment: for `0 ≤ v`,
`∫ z : ℂ, ‖z‖ ^ 2 ∂circularComplexGaussianMeasure v = v`. -/
theorem integral_norm_sq_circularComplexGaussian {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂circularComplexGaussianMeasure v = v := by
  let C : Matrix Unit Unit ℂ := Matrix.diagonal fun _ ↦ (v : ℂ)
  have hC : C.PosSemidef := (posSemidef_diagonal_ofReal_iff _).mpr fun _ ↦ hv
  rw [circularComplexGaussianMeasure_def,
    integral_map measurable_eval_unit.aemeasurable (by fun_prop)]
  simpa [C, Function.comp_def] using
    integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ) hC ()

/-- Exact shifted quadratic Rayleigh moment: for `0 ≤ a` and `0 ≤ v`,
`∫ z : ℂ, (‖z‖ + a) ^ 2 ∂circularComplexGaussianMeasure v` equals
`a ^ 2 + a * Real.sqrt (Real.pi * v) + v`. -/
theorem integral_norm_add_const_sq_circularComplexGaussian {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    ∫ z : ℂ, (‖z‖ + a) ^ 2 ∂circularComplexGaussianMeasure v =
      a ^ 2 + a * Real.sqrt (Real.pi * v) + v := by
  have h1 := integrable_norm_circularComplexGaussian v
  have h2 := integrable_norm_sq_circularComplexGaussian v
  have hexp : (fun z : ℂ ↦ (‖z‖ + a) ^ 2) =
      fun z : ℂ ↦ ‖z‖ ^ 2 + (2 * a) * ‖z‖ + a ^ 2 := by
    ext z; ring
  rw [hexp, integral_add (f := fun z : ℂ ↦ ‖z‖ ^ 2 + (2 * a) * ‖z‖) (g := fun _ ↦ a ^ 2)
      (h2.add (h1.const_mul (2 * a))) (integrable_const _),
    integral_add (f := fun z : ℂ ↦ ‖z‖ ^ 2) (g := fun z : ℂ ↦ (2 * a) * ‖z‖)
      h2 (h1.const_mul (2 * a)),
    integral_const_mul, integral_norm_sq_circularComplexGaussian hv,
    integral_norm_circularComplexGaussian hv, integral_const, probReal_univ, one_smul]
  have hcross : 2 * a * Real.sqrt (Real.pi / 4 * v) = a * Real.sqrt (Real.pi * v) := by
    calc
      2 * a * Real.sqrt (Real.pi / 4 * v)
          = Real.sqrt ((2 * a) ^ 2) * Real.sqrt (Real.pi / 4 * v) := by
            rw [Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (a ^ 2) * Real.sqrt (Real.pi * v) := by
            rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (sq_nonneg a)]
            congr 1
            ring
      _ = a * Real.sqrt (Real.pi * v) := by
            rw [Real.sqrt_sq ha]
  linarith

/-- Variance-shifted quadratic Rayleigh moment specialization (`a = v`): for `0 ≤ v`,
`∫ z : ℂ, (‖z‖ + v) ^ 2 ∂circularComplexGaussianMeasure v` equals
`v ^ 2 + Real.sqrt (Real.pi * v) * v + v`. -/
theorem integral_norm_add_var_sq_circularComplexGaussian {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ℂ, (‖z‖ + v) ^ 2 ∂circularComplexGaussianMeasure v =
      v ^ 2 + Real.sqrt (Real.pi * v) * v + v := by
  simpa [mul_comm] using integral_norm_add_const_sq_circularComplexGaussian hv hv

/-- Closed-form Rayleigh first moment of `circularComplexGaussianMeasure 16`: `2 * √π`. -/
theorem integral_norm_circularComplexGaussian_sixteen :
    ∫ z : ℂ, ‖z‖ ∂circularComplexGaussianMeasure 16 = 2 * Real.sqrt Real.pi := by
  rw [integral_norm_circularComplexGaussian (by norm_num),
    show Real.pi / 4 * 16 = 2 ^ 2 * Real.pi by ring,
    Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]

/-- Closed-form second modulus moment of `circularComplexGaussianMeasure 16`: `16`. -/
theorem integral_norm_sq_circularComplexGaussian_sixteen :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂circularComplexGaussianMeasure 16 = 16 :=
  integral_norm_sq_circularComplexGaussian (by norm_num)

/-- Closed-form variance-shifted quadratic Rayleigh moment of `circularComplexGaussianMeasure 16`:
`272 + 64 * √π`. -/
theorem integral_norm_add_var_sq_circularComplexGaussian_sixteen :
    ∫ z : ℂ, (‖z‖ + 16) ^ 2 ∂circularComplexGaussianMeasure 16 =
      272 + 64 * Real.sqrt Real.pi := by
  rw [integral_norm_add_var_sq_circularComplexGaussian (by norm_num),
    show Real.pi * 16 = 4 ^ 2 * Real.pi by ring,
    Real.sqrt_mul (sq_nonneg 4), Real.sqrt_sq (by norm_num)]
  ring

end ScalarCircularGaussian

/-! ### 2. Independent Product Circular Complex Gaussians and Product Expectations -/

section ProductCircularGaussian

/-- Coordinate projections `z ↦ z i` of a centered diagonal proper complex Gaussian vector on
`ι → ℂ` are mutually independent (`iIndepFun`). -/
theorem iIndepFun_eval_properComplexGaussianMeasure_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    iIndepFun (fun (i : ι) (z : ι → ℂ) ↦ z i)
      (properComplexGaussianMeasure 0 (Matrix.diagonal fun i ↦ (v i : ℂ))) := by
  let C : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (v i : ℂ)
  let μ : Measure (ι → ℂ) := properComplexGaussianMeasure 0 C
  have hC : C.PosSemidef := (posSemidef_diagonal_ofReal_iff v).mpr hv
  have hS : (complexGaussianRealCovariance C).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C).2 hC
  have hmap : μ.map (complexToRealEuclidean ι) =
      multivariateGaussian 0 (complexGaussianRealCovariance C) := by
    rw [map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
  have hcov_block (a b : ι ⊕ ι) :
      cov[fun z : ι → ℂ ↦ complexToRealEuclidean ι z a,
        fun z : ι → ℂ ↦ complexToRealEuclidean ι z b; μ] =
        complexGaussianRealCovariance C a b := by
    have heval := covariance_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (ι ⊕ ι))) hS a b
    rw [← hmap, covariance_map (by fun_prop) (by fun_prop) (by fun_prop)] at heval
    exact heval
  let X : (i : ι) → Bool → (ι → ℂ) → ℝ := fun i b z ↦
    bif b then (z i).im else (z i).re
  have hX_cov (i j : ι) (hij : i ≠ j) (k l : Bool) : cov[X i k, X j l; μ] = 0 := by
    cases k <;> cases l
    · have h := hcov_block (Sum.inl i) (Sum.inl j)
      simp only [complexToRealEuclidean_apply, Sum.elim_inl,
        complexGaussianRealCovariance_inl_inl] at h
      simpa [X, C, hij] using h
    · have h := hcov_block (Sum.inl i) (Sum.inr j)
      simp only [complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr,
        complexGaussianRealCovariance_inl_inr] at h
      simpa [X, C, hij] using h
    · have h := hcov_block (Sum.inr i) (Sum.inl j)
      simp only [complexToRealEuclidean_apply, Sum.elim_inr, Sum.elim_inl,
        complexGaussianRealCovariance_inr_inl] at h
      simpa [X, C, hij] using h
    · have h := hcov_block (Sum.inr i) (Sum.inr j)
      simp only [complexToRealEuclidean_apply, Sum.elim_inr,
        complexGaussianRealCovariance_inr_inr] at h
      simpa [X, C, hij] using h
  let eBool : (ι → ℂ) ≃L[ℝ] (ι → Bool → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z i b ↦ X i b z
        invFun := fun f i ↦ (f i false : ℂ) + (f i true : ℂ) * Complex.I
        left_inv := fun z ↦ by ext i; simp [X]
        right_inv := fun f ↦ by ext i b; cases b <;> simp [X]
        map_add' := fun z w ↦ by ext i b; cases b <;> simp [X]
        map_smul' := fun r z ↦ by ext i b; cases b <;> simp [X] }
  have hGX : HasGaussianLaw (fun z i b ↦ X i b z) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_equiv eBool
  have hindX : iIndepFun (fun i z b ↦ X i b z) μ :=
    hGX.iIndepFun_of_covariance_eval hX_cov
  have hcomp : (fun (i : ι) (z : ι → ℂ) ↦ z i) =
      fun i z ↦ (X i false z : ℂ) + (X i true z : ℂ) * Complex.I := by
    ext i z; simp [X]
  rw [hcomp]
  exact hindX.comp (fun _ f ↦ (f false : ℂ) + (f true : ℂ) * Complex.I) (fun _ ↦ by fun_prop)

/-- Each coordinate projection `z ↦ z i` of a centered diagonal proper complex Gaussian vector
has law `circularComplexGaussianMeasure (v i)`. -/
theorem hasLaw_eval_properComplexGaussianMeasure_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (i : ι) :
    HasLaw (fun (z : ι → ℂ) ↦ z i) (circularComplexGaussianMeasure (v i))
      (properComplexGaussianMeasure 0 (Matrix.diagonal fun k ↦ (v k : ℂ))) := by
  let C : Matrix ι ι ℂ := Matrix.diagonal fun k ↦ (v k : ℂ)
  let C₁ : Matrix Unit Unit ℂ := Matrix.diagonal fun _ ↦ (v i : ℂ)
  have hC : C.PosSemidef := (posSemidef_diagonal_ofReal_iff v).mpr hv
  have hS : (complexGaussianRealCovariance C).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C).2 hC
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  let f : Unit ⊕ Unit → ι ⊕ ι := Sum.map (fun _ ↦ i) (fun _ ↦ i)
  have hsub : (complexGaussianRealCovariance C).submatrix f f =
      complexGaussianRealCovariance C₁ := by
    ext a b
    rcases a with _ | _ <;> rcases b with _ | _ <;> simp [C, C₁, f]
  have hcomp := map_comp_multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) hS f
  have hzero : (WithLp.toLp 2 fun k : Unit ⊕ Unit ↦
      (0 : EuclideanSpace ℝ (ι ⊕ ι)) (f k)) = 0 := by
    ext k; rcases k with _ | _ <;> simp
  rw [hzero, hsub] at hcomp
  let g : EuclideanSpace ℝ (Unit ⊕ Unit) → ℂ := fun x ↦ (complexToRealEuclidean Unit).symm x ()
  have hg_meas : Measurable g := (measurable_pi_apply ()).comp (by fun_prop)
  have hmap_lhs :
      (properComplexGaussianMeasure 0 C).map (fun z : ι → ℂ ↦ z i) =
        ((multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
          (complexGaussianRealCovariance C)).map
          (fun x ↦ WithLp.toLp 2 fun k ↦ x (f k))).map g := by
    rw [properComplexGaussianMeasure_def, (complexToRealEuclidean ι).map_zero,
      Measure.map_map (measurable_pi_apply i) (by fun_prop),
      Measure.map_map hg_meas (by fun_prop)]
    congr 1
    funext x
    simp [g, f, complexToRealEuclidean_symm_apply]
  have hmap_rhs :
      circularComplexGaussianMeasure (v i) =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Unit ⊕ Unit))
          (complexGaussianRealCovariance C₁)).map g := by
    rw [circularComplexGaussianMeasure_def, properComplexGaussianMeasure_def,
      (complexToRealEuclidean Unit).map_zero,
      Measure.map_map (measurable_pi_apply ()) (by fun_prop)]
    rfl
  rw [hmap_lhs, hcomp, hmap_rhs]

/-- Product expectation of shifted squared moduli for arbitrary mutually independent circular
complex Gaussian random variables `c i ~ circularComplexGaussianMeasure (v i)`. -/
theorem iIndepFun.integral_prod_norm_add_const_sq_circularComplexGaussian
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {c : ι → Ω → ℂ} {a v : ι → ℝ} (hindep : iIndepFun c P)
    (hc : ∀ i, HasLaw (c i) (circularComplexGaussianMeasure (v i)) P)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ i, 0 ≤ v i) :
    ∫ ω, ∏ i : ι, (‖c i ω‖ + a i) ^ 2 ∂P =
      ∏ i : ι, (a i ^ 2 + a i * Real.sqrt (Real.pi * v i) + v i) := by
  let _ := hindep.isProbabilityMeasure
  have hprod := hindep.integral_fun_prod_comp (fun i ↦ (hc i).aemeasurable)
    (fun i ↦ (by fun_prop : Continuous fun z : ℂ ↦ (‖z‖ + a i) ^ 2).aestronglyMeasurable)
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← integral_map (f := fun z : ℂ ↦ (‖z‖ + a i) ^ 2) (hc i).aemeasurable (by fun_prop),
    (hc i).map_eq, integral_norm_add_const_sq_circularComplexGaussian (ha i) (hv i)]

/-- Product expectation of shifted squared moduli under a centered diagonal proper complex Gaussian
measure on `ι → ℂ`. -/
theorem integral_prod_norm_add_const_sq_properComplexGaussianMeasure_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a v : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ i, 0 ≤ v i) :
    ∫ z : ι → ℂ, ∏ i : ι, (‖z i‖ + a i) ^ 2
        ∂properComplexGaussianMeasure 0 (Matrix.diagonal fun i ↦ (v i : ℂ)) =
      ∏ i : ι, (a i ^ 2 + a i * Real.sqrt (Real.pi * v i) + v i) :=
  (iIndepFun_eval_properComplexGaussianMeasure_diagonal
    hv).integral_prod_norm_add_const_sq_circularComplexGaussian
    (hasLaw_eval_properComplexGaussianMeasure_diagonal hv) ha hv

end ProductCircularGaussian

end ProbabilityTheory
