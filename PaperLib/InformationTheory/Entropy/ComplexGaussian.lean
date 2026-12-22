module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Circularly Symmetric Complex Gaussian Density, Differential Entropy, and Mixture Bounds

This module develops the measure-theoretic differential entropy and uniform-mixture mutual
information bounds for circularly symmetric complex Gaussian distributions on `ℂ` with respect to
two-dimensional Lebesgue measure `MeasureTheory.volume`, and bridges directly to
`TauCeti.Probability.properComplexGaussianPDFReal` on `Unit → ℂ`:

- **Circularly symmetric complex Gaussian density (`InformationTheory.complexGaussianPDF`)**:
  pointwise nonnegativity, strict positivity, upper bound `(π * v)⁻¹`, Cartesian factorization
  in real and imaginary parts, bridge to `TauCeti.Probability.properComplexGaussianPDFReal`,
  continuity, measurability, and Lebesgue integrability for `0 ≤ v`.
- **Normalization and cross-overlap (`InformationTheory.integral_complexGaussianPDF_eq_one`,
  `InformationTheory.integral_mul_complexGaussianPDF`)**: unit total mass for `0 < v` via
  `Complex.volume_preserving_equiv_real_prod` and Fubini factorization, and exact closed-form
  cross-overlap integral `(π * (v₁ + v₂))⁻¹` for two positive variances `v₁, v₂ > 0`.
- **Differential entropy (`InformationTheory.integral_complexGaussianPDF_mul_logb_two`,
  `InformationTheory.neg_integral_complexGaussianPDF_mul_logb_two`)**: exact second-moment
  evaluation `∫ y : ℂ, complexGaussianPDF v y * (normSq y / v) = 1` and base-`2` differential
  entropy `h(Y) = log₂(π e v)`.
- **Uniform-mixture Jensen bound and mutual information lower bound
  (`InformationTheory.integral_complexGaussianPDF_mul_logb_mixture_le`,
  `InformationTheory.complexGaussianMixtureMILowerBound`)**: Jensen's inequality for the base-`2`
  log-mixture integral against a component density `complexGaussianPDF (v i)`, the resulting
  average mutual information lower bound across an `S`-component variance constellation, and
  concrete `S = 1` equality witnesses.

## Main declarations

- `InformationTheory.complexGaussianPDF`, `InformationTheory.complexGaussianPDF_def`,
  `InformationTheory.complexGaussianPDF_zero_var`, `InformationTheory.complexGaussianPDF_nonneg`,
  `InformationTheory.complexGaussianPDF_pos`, `InformationTheory.complexGaussianPDF_ne_zero`,
  `InformationTheory.complexGaussianPDF_le_inv_pi_mul`,
  `InformationTheory.complexGaussianPDF_eq_real_prod`,
  `InformationTheory.complexGaussianPDF_eq_properComplexGaussianPDFReal`,
  `InformationTheory.continuous_complexGaussianPDF`,
  `InformationTheory.measurable_complexGaussianPDF`,
  `InformationTheory.stronglyMeasurable_complexGaussianPDF`,
  `InformationTheory.integrable_complexGaussianPDF`.
- `InformationTheory.integral_complexGaussianPDF_eq_one`,
  `InformationTheory.integrable_mul_complexGaussianPDF`,
  `InformationTheory.integral_mul_complexGaussianPDF`.
- `InformationTheory.integrable_complexGaussianPDF_mul_normSq_div`,
  `InformationTheory.integral_complexGaussianPDF_mul_normSq_div`,
  `InformationTheory.integrable_complexGaussianPDF_mul_logb_two`,
  `InformationTheory.integral_complexGaussianPDF_mul_logb_two`,
  `InformationTheory.neg_integral_complexGaussianPDF_mul_logb_two`.
- `InformationTheory.integrable_complexGaussianPDF_mul_logb_mixture`,
  `InformationTheory.integral_complexGaussianPDF_mul_logb_mixture_le`,
  `InformationTheory.complexGaussianMixtureMILowerBound`.
- `InformationTheory.integral_complexGaussianPDF_mul_logb_mixture_one`,
  `InformationTheory.complexGaussianMixtureMI_one_eq_zero`,
  `InformationTheory.complexGaussianMixtureMILowerBound_unit_witness`.

## References

* Ahmet M. Elbir, Abdulkadir Celik, Asmaa Abdallah, Ahmed M. Eltawil, *Boosting Spectral
  Efficiency via Spatial Path Index Modulation in RIS-Aided mMIMO*, arXiv:2603.12619 (2026)
  (source licensed under CC0 1.0).
-/

public section

open MeasureTheory Real
open scoped BigOperators ComplexOrder Matrix NNReal

namespace InformationTheory

/-! ### Circularly symmetric complex Gaussian density and basic properties -/

/-- Circularly symmetric complex Gaussian probability density function on `ℂ` with mean `0` and
variance parameter `v : ℝ`, defined by `y ↦ (π * v)⁻¹ * exp (-normSq y / v)`. -/
@[expose]
noncomputable def complexGaussianPDF (v : ℝ) (y : ℂ) : ℝ :=
  (Real.pi * v)⁻¹ * Real.exp (-(Complex.normSq y / v))

/-- Definitional unfolding of `complexGaussianPDF`. -/
theorem complexGaussianPDF_def (v : ℝ) (y : ℂ) :
    complexGaussianPDF v y = (Real.pi * v)⁻¹ * Real.exp (-(Complex.normSq y / v)) :=
  rfl

/-- At zero variance parameter, `complexGaussianPDF` vanishes identically. -/
@[simp]
theorem complexGaussianPDF_zero_var (y : ℂ) : complexGaussianPDF 0 y = 0 := by
  rw [complexGaussianPDF_def, mul_zero, inv_zero, zero_mul]

/-- Nonnegativity of `complexGaussianPDF` for nonnegative variance parameter `0 ≤ v`. -/
theorem complexGaussianPDF_nonneg {v : ℝ} (hv : 0 ≤ v) (y : ℂ) :
    0 ≤ complexGaussianPDF v y := by
  rw [complexGaussianPDF_def]
  positivity

/-- Strict positivity of `complexGaussianPDF` for positive variance `0 < v`. -/
theorem complexGaussianPDF_pos {v : ℝ} (hv : 0 < v) (y : ℂ) :
    0 < complexGaussianPDF v y := by
  rw [complexGaussianPDF_def]
  positivity

/-- Nonvanishing of `complexGaussianPDF` for positive variance `0 < v`. -/
theorem complexGaussianPDF_ne_zero {v : ℝ} (hv : 0 < v) (y : ℂ) :
    complexGaussianPDF v y ≠ 0 :=
  (complexGaussianPDF_pos hv y).ne'

/-- Pointwise upper bound `complexGaussianPDF v y ≤ (π * v)⁻¹` for positive variance `0 < v`. -/
theorem complexGaussianPDF_le_inv_pi_mul {v : ℝ} (hv : 0 < v) (y : ℂ) :
    complexGaussianPDF v y ≤ (Real.pi * v)⁻¹ := by
  rw [complexGaussianPDF_def]
  have hexp : Real.exp (-(Complex.normSq y / v)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (Complex.normSq_nonneg y) hv.le))
  calc
    (Real.pi * v)⁻¹ * Real.exp (-(Complex.normSq y / v))
      ≤ (Real.pi * v)⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.pi * v)⁻¹ := mul_one _

/-- Cartesian product factorization of `complexGaussianPDF` into real and imaginary parts. -/
theorem complexGaussianPDF_eq_real_prod (v x y : ℝ) :
    complexGaussianPDF v (x + y * Complex.I) =
      (Real.pi * v)⁻¹ * Real.exp (-(x ^ 2 / v)) * Real.exp (-(y ^ 2 / v)) := by
  rw [complexGaussianPDF_def, Complex.normSq_add_mul_I,
    show -((x ^ 2 + y ^ 2) / v) = -(x ^ 2 / v) + -(y ^ 2 / v) by ring,
    Real.exp_add, mul_assoc]

/-- For `0 < v`, `complexGaussianPDF v y` coincides with the one-coordinate proper complex Gaussian
density `TauCeti.Probability.properComplexGaussianPDFReal` on `Unit → ℂ` with mean `0` and
variance `v`. -/
theorem complexGaussianPDF_eq_properComplexGaussianPDFReal {v : ℝ} (hv : 0 < v) (y : ℂ) :
    complexGaussianPDF v y =
      TauCeti.Probability.properComplexGaussianPDFReal (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (v : ℂ)) (fun _ ↦ y) := by
  let C : Matrix Unit Unit ℂ := Matrix.diagonal fun _ : Unit ↦ (v : ℂ)
  have hC : C.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun _ ↦ Complex.zero_lt_real.mpr hv
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hC, complexGaussianPDF_def]
  have hdet : C.det.re = v := by simp [C]
  have hinv : C⁻¹ = Matrix.diagonal fun _ : Unit ↦ ((v : ℂ)⁻¹) := by
    simp [C]
  have hquad :
      (star ((fun _ : Unit ↦ y) - (0 : Unit → ℂ)) ⬝ᵥ C⁻¹ *ᵥ
          ((fun _ : Unit ↦ y) - (0 : Unit → ℂ))).re =
        Complex.normSq y / v := by
    rw [sub_zero, hinv]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def,
      Fintype.sum_unique]
    rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm, div_eq_mul_inv]
  rw [Fintype.card_unit, pow_one, hdet, hquad, div_eq_inv_mul]
  ring

/-- Continuity of `complexGaussianPDF v` on `ℂ` for any `v : ℝ`. -/
@[fun_prop]
theorem continuous_complexGaussianPDF (v : ℝ) : Continuous (complexGaussianPDF v) := by
  rw [show complexGaussianPDF v =
    fun y : ℂ ↦ (Real.pi * v)⁻¹ * Real.exp (-(Complex.normSq y / v)) from
      funext (complexGaussianPDF_def v)]
  fun_prop

/-- Measurability of `complexGaussianPDF v` on `ℂ` for any `v : ℝ`. -/
@[fun_prop]
theorem measurable_complexGaussianPDF (v : ℝ) : Measurable (complexGaussianPDF v) :=
  (continuous_complexGaussianPDF v).measurable

/-- Strong measurability of `complexGaussianPDF v` on `ℂ` for any `v : ℝ`. -/
@[fun_prop]
theorem stronglyMeasurable_complexGaussianPDF (v : ℝ) :
    StronglyMeasurable (complexGaussianPDF v) :=
  (continuous_complexGaussianPDF v).stronglyMeasurable

/-! ### Cartesian decomposition, normalization, and cross-overlap -/

private lemma complexGaussianPDF_eq_gaussianPDFReal_prod {v : ℝ} (hv : 0 < v) (p : ℝ × ℝ) :
    complexGaussianPDF v (Complex.measurableEquivRealProd.symm p) =
      ProbabilityTheory.gaussianPDFReal 0 (v / 2).toNNReal p.1 *
        ProbabilityTheory.gaussianPDFReal 0 (v / 2).toNNReal p.2 := by
  have hcoe : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I :=
    Complex.equivRealProd_symm_apply p
  rw [hcoe, complexGaussianPDF_eq_real_prod, ProbabilityTheory.gaussianPDFReal_def]
  simp only [sub_zero, Real.coe_toNNReal _ (by positivity : 0 ≤ v / 2)]
  have hpi : Real.sqrt (2 * Real.pi * (v / 2)) = Real.sqrt (Real.pi * v) := by
    congr 1
    ring
  rw [hpi, show -(p.1 ^ 2) / (2 * (v / 2)) = -(p.1 ^ 2 / v) by ring,
    show -(p.2 ^ 2) / (2 * (v / 2)) = -(p.2 ^ 2 / v) by ring]
  have hsq : (Real.sqrt (Real.pi * v))⁻¹ * (Real.sqrt (Real.pi * v))⁻¹ = (Real.pi * v)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [← hsq]
  ring

/-- Lebesgue integrability of `complexGaussianPDF v` on `ℂ` for `0 ≤ v`. -/
@[fun_prop]
theorem integrable_complexGaussianPDF {v : ℝ} (hv : 0 ≤ v) :
    Integrable (complexGaussianPDF v) := by
  rcases hv.eq_or_lt with rfl | hv
  · have h0 : complexGaussianPDF 0 = 0 := funext complexGaussianPDF_zero_var
    rw [h0]
    exact integrable_zero ℂ ℝ volume
  · rw [← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    simp_rw [Function.comp_def, complexGaussianPDF_eq_gaussianPDFReal_prod hv]
    exact (ProbabilityTheory.integrable_gaussianPDFReal 0 _).mul_prod
      (ProbabilityTheory.integrable_gaussianPDFReal 0 _)

/-- Probability normalization of the circularly symmetric complex Gaussian density on `ℂ` for
positive variance `0 < v`. -/
theorem integral_complexGaussianPDF_eq_one {v : ℝ} (hv : 0 < v) :
    ∫ y : ℂ, complexGaussianPDF v y = 1 := by
  have hσ2 : (v / 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  simp_rw [complexGaussianPDF_eq_gaussianPDFReal_prod hv]
  rw [Measure.volume_eq_prod, integral_prod_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hσ2, one_mul]

private lemma mul_complexGaussianPDF_eq {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (y : ℂ) :
    complexGaussianPDF v₁ y * complexGaussianPDF v₂ y =
      (Real.pi * (v₁ + v₂))⁻¹ * complexGaussianPDF (v₁ * v₂ / (v₁ + v₂)) y := by
  simp only [complexGaussianPDF_def]
  have hpre : (Real.pi * v₁)⁻¹ * (Real.pi * v₂)⁻¹ =
      (Real.pi * (v₁ + v₂))⁻¹ * (Real.pi * (v₁ * v₂ / (v₁ + v₂)))⁻¹ := by
    field_simp
  have hexp : -(Complex.normSq y / v₁) + -(Complex.normSq y / v₂) =
      -(Complex.normSq y / (v₁ * v₂ / (v₁ + v₂))) := by
    field_simp
    ring
  rw [mul_mul_mul_comm, ← Real.exp_add, hpre, hexp, mul_assoc]

/-- Integrability of the product of two circularly symmetric complex Gaussian densities with
positive variances `v₁` and `v₂`. -/
theorem integrable_mul_complexGaussianPDF {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    Integrable (fun y : ℂ ↦ complexGaussianPDF v₁ y * complexGaussianPDF v₂ y) := by
  simp_rw [mul_complexGaussianPDF_eq hv₁ hv₂]
  exact (integrable_complexGaussianPDF (by positivity)).const_mul _

/-- Cross-overlap integral of two circularly symmetric complex Gaussian densities with positive
variances `v₁` and `v₂`: `∫ y : ℂ, complexGaussianPDF v₁ y * complexGaussianPDF v₂ y =
(π * (v₁ + v₂))⁻¹`. -/
theorem integral_mul_complexGaussianPDF {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    ∫ y : ℂ, complexGaussianPDF v₁ y * complexGaussianPDF v₂ y =
      (Real.pi * (v₁ + v₂))⁻¹ := by
  simp_rw [mul_complexGaussianPDF_eq hv₁ hv₂]
  rw [integral_const_mul, integral_complexGaussianPDF_eq_one (by positivity), mul_one]

/-! ### Second moment and differential entropy -/

private lemma integrable_gaussianPDFReal_mul_sq {v : ℝ} (hv : 0 < v) :
    Integrable
      (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 (v / 2).toNNReal x * x ^ 2) := by
  let σ2 : ℝ≥0 := (v / 2).toNNReal
  have hσ2 : σ2 ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (ProbabilityTheory.gaussianReal 0 σ2) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hσ2, integrable_withDensity_iff
    (ProbabilityTheory.measurable_gaussianPDF 0 σ2)
    (ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at hsq
  simpa [σ2, smul_eq_mul, mul_comm] using hsq

private lemma integral_gaussianPDFReal_mul_sq {v : ℝ} (hv : 0 < v) :
    ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 (v / 2).toNNReal x * x ^ 2 = v / 2 := by
  let σ2 : ℝ≥0 := (v / 2).toNNReal
  have hσ2 : σ2 ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have h := TauCeti.Probability.integral_sq_gaussianReal 0 σ2
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hσ2] at h
  simpa [σ2, Real.coe_toNNReal _ (by positivity : 0 ≤ v / 2)] using h

private lemma complexGaussianPDF_mul_normSq_div_prod {v : ℝ} (hv : 0 < v) (p : ℝ × ℝ) :
    complexGaussianPDF v (Complex.measurableEquivRealProd.symm p) *
        (Complex.normSq (Complex.measurableEquivRealProd.symm p) / v) =
      v⁻¹ * ((ProbabilityTheory.gaussianPDFReal 0 (v / 2).toNNReal p.1 * p.1 ^ 2) *
          ProbabilityTheory.gaussianPDFReal 0 (v / 2).toNNReal p.2 +
        ProbabilityTheory.gaussianPDFReal 0 (v / 2).toNNReal p.1 *
          (ProbabilityTheory.gaussianPDFReal 0 (v / 2).toNNReal p.2 * p.2 ^ 2)) := by
  rw [complexGaussianPDF_eq_gaussianPDFReal_prod hv]
  have hns : Complex.normSq (Complex.measurableEquivRealProd.symm p) = p.1 ^ 2 + p.2 ^ 2 := by
    change Complex.normSq { re := p.1, im := p.2 } = p.1 ^ 2 + p.2 ^ 2
    rw [Complex.normSq_mk]
    ring
  rw [hns]
  ring

/-- Integrability of the normalized radial second moment
`y ↦ complexGaussianPDF v y * (normSq y / v)` on `ℂ` for `0 < v`. -/
theorem integrable_complexGaussianPDF_mul_normSq_div {v : ℝ} (hv : 0 < v) :
    Integrable (fun y : ℂ ↦ complexGaussianPDF v y * (Complex.normSq y / v)) := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  simp_rw [Function.comp_def, complexGaussianPDF_mul_normSq_div_prod hv]
  have h1 := ProbabilityTheory.integrable_gaussianPDFReal 0 (v / 2).toNNReal
  have h2 := integrable_gaussianPDFReal_mul_sq hv
  exact ((h2.mul_prod h1).add (h1.mul_prod h2)).const_mul v⁻¹

/-- Exact evaluation of the normalized radial second moment:
`∫ y : ℂ, complexGaussianPDF v y * (normSq y / v) = 1` for `0 < v`. -/
theorem integral_complexGaussianPDF_mul_normSq_div {v : ℝ} (hv : 0 < v) :
    ∫ y : ℂ, complexGaussianPDF v y * (Complex.normSq y / v) = 1 := by
  have hσ2 : (v / 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  simp_rw [complexGaussianPDF_mul_normSq_div_prod hv, Measure.volume_eq_prod]
  let g : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 (v / 2).toNNReal
  have h1 : Integrable g := ProbabilityTheory.integrable_gaussianPDFReal 0 (v / 2).toNNReal
  have h2 : Integrable (fun x : ℝ ↦ g x * x ^ 2) := integrable_gaussianPDFReal_mul_sq hv
  have hI1 : ∫ a : ℝ × ℝ, (g a.1 * a.1 ^ 2) * g a.2 ∂volume.prod volume =
      (∫ x : ℝ, g x * x ^ 2) * ∫ y : ℝ, g y :=
    integral_prod_mul (fun x : ℝ ↦ g x * x ^ 2) g
  have hI2 : ∫ a : ℝ × ℝ, g a.1 * (g a.2 * a.2 ^ 2) ∂volume.prod volume =
      (∫ x : ℝ, g x) * ∫ y : ℝ, g y * y ^ 2 :=
    integral_prod_mul g (fun y : ℝ ↦ g y * y ^ 2)
  rw [integral_const_mul, integral_add (h2.mul_prod h1) (h1.mul_prod h2), hI1, hI2]
  simp only [g, integral_gaussianPDFReal_mul_sq hv,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hσ2, mul_one, one_mul]
  field_simp
  ring

private lemma complexGaussianPDF_mul_logb_two_eq {v : ℝ} (hv : 0 < v) (y : ℂ) :
    complexGaussianPDF v y * Real.logb 2 (complexGaussianPDF v y) =
      (Real.log 2)⁻¹ * (-Real.log (Real.pi * v) * complexGaussianPDF v y -
        complexGaussianPDF v y * (Complex.normSq y / v)) := by
  rw [Real.logb, complexGaussianPDF_def]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  rw [← complexGaussianPDF_def]
  ring

/-- Integrability of `y ↦ complexGaussianPDF v y * logb 2 (complexGaussianPDF v y)` on `ℂ` for
positive variance `0 < v`. -/
theorem integrable_complexGaussianPDF_mul_logb_two {v : ℝ} (hv : 0 < v) :
    Integrable (fun y : ℂ ↦ complexGaussianPDF v y * Real.logb 2 (complexGaussianPDF v y)) := by
  simp_rw [complexGaussianPDF_mul_logb_two_eq hv]
  exact (((integrable_complexGaussianPDF hv.le).const_mul _).sub
    (integrable_complexGaussianPDF_mul_normSq_div hv)).const_mul _

/-- Base-`2` negentropy integral of a circularly symmetric complex Gaussian density on `ℂ`:
`∫ y : ℂ, complexGaussianPDF v y * logb 2 (complexGaussianPDF v y) = -logb 2 (π * exp 1 * v)`
for `0 < v`. -/
theorem integral_complexGaussianPDF_mul_logb_two {v : ℝ} (hv : 0 < v) :
    ∫ y : ℂ, complexGaussianPDF v y * Real.logb 2 (complexGaussianPDF v y) =
      -Real.logb 2 (Real.pi * Real.exp 1 * v) := by
  simp_rw [complexGaussianPDF_mul_logb_two_eq hv]
  rw [integral_const_mul, integral_sub ((integrable_complexGaussianPDF hv.le).const_mul _)
    (integrable_complexGaussianPDF_mul_normSq_div hv), integral_const_mul,
    integral_complexGaussianPDF_eq_one hv, integral_complexGaussianPDF_mul_normSq_div hv, mul_one]
  rw [Real.logb, show Real.pi * Real.exp 1 * v = (Real.pi * v) * Real.exp 1 by ring,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- Base-`2` differential entropy of a circularly symmetric complex Gaussian distribution on `ℂ`:
`-∫ y : ℂ, complexGaussianPDF v y * logb 2 (complexGaussianPDF v y) = logb 2 (π * exp 1 * v)`
for `0 < v`. -/
theorem neg_integral_complexGaussianPDF_mul_logb_two {v : ℝ} (hv : 0 < v) :
    -∫ y : ℂ, complexGaussianPDF v y * Real.logb 2 (complexGaussianPDF v y) =
      Real.logb 2 (Real.pi * Real.exp 1 * v) := by
  rw [integral_complexGaussianPDF_mul_logb_two hv, neg_neg]

/-! ### Uniform-mixture Jensen inequality and mutual information lower bound -/

private lemma abs_le_of_neg_sub_le_of_le {t A B C : ℝ} (hB : 0 ≤ B)
    (hlo : -A - B ≤ t) (hhi : t ≤ C) : |t| ≤ |A| + |C| + B := by
  rw [abs_le]
  constructor <;> cases abs_cases A <;> cases abs_cases C <;> linarith

/-- Integrability of
`y ↦ complexGaussianPDF (v i) y * logb 2 (S⁻¹ * ∑ j, complexGaussianPDF (v j) y)` on `ℂ` for any
`0 < S` and positive variance family `∀ j, 0 < v j`. -/
theorem integrable_complexGaussianPDF_mul_logb_mixture {S : ℕ} (hS : 0 < S)
    {v : Fin S → ℝ} (hv : ∀ j, 0 < v j) (i : Fin S) :
    Integrable (fun y : ℂ ↦
      complexGaussianPDF (v i) y *
        Real.logb 2 ((S : ℝ)⁻¹ * ∑ j : Fin S, complexGaussianPDF (v j) y)) := by
  let g : ℂ → ℝ := fun y ↦ (S : ℝ)⁻¹ * ∑ j : Fin S, complexGaussianPDF (v j) y
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hg_pos : ∀ y, 0 < g y := fun y ↦
    mul_pos (inv_pos.mpr hS_pos)
      (Finset.sum_pos (fun j _ ↦ complexGaussianPDF_pos (hv j) y) ⟨i, Finset.mem_univ i⟩)
  have hg_cont : Continuous g := by fun_prop
  have hlogb_cont : Continuous (fun y ↦ Real.logb 2 (g y)) := by
    simp_rw [Real.logb]
    exact (hg_cont.log fun y ↦ (hg_pos y).ne').div_const _
  have hae : AEStronglyMeasurable
      (fun y : ℂ ↦ complexGaussianPDF (v i) y * Real.logb 2 (g y)) volume :=
    ((continuous_complexGaussianPDF (v i)).mul hlogb_cont).aestronglyMeasurable
  let M : ℝ := (S : ℝ)⁻¹ * ∑ j : Fin S, (Real.pi * v j)⁻¹
  have hM_pos : 0 < M := lt_of_lt_of_le (hg_pos 0)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      complexGaussianPDF_le_inv_pi_mul (hv j) 0) (inv_nonneg.mpr hS_pos.le))
  let A : ℝ := -Real.log (((S : ℝ) * Real.pi * v i)⁻¹)
  let C : ℝ := Real.log M
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdom : Integrable (fun y : ℂ ↦
      (Real.log 2)⁻¹ * ((|A| + |C|) * complexGaussianPDF (v i) y +
        complexGaussianPDF (v i) y * (Complex.normSq y / v i))) :=
    (((integrable_complexGaussianPDF (hv i).le).const_mul (|A| + |C|)).add
      (integrable_complexGaussianPDF_mul_normSq_div (hv i))).const_mul _
  refine hdom.mono' hae (ae_of_all _ fun y ↦ ?_)
  have h_upper : Real.log (g y) ≤ C := by
    refine Real.log_le_log (hg_pos y) ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ complexGaussianPDF_le_inv_pi_mul (hv j) y)
      (inv_nonneg.mpr hS_pos.le)
  have h_lower : -A - Complex.normSq y / v i ≤ Real.log (g y) := by
    have hprod_pos : 0 < (S : ℝ)⁻¹ * complexGaussianPDF (v i) y :=
      mul_pos (inv_pos.mpr hS_pos) (complexGaussianPDF_pos (hv i) y)
    have hle_g : (S : ℝ)⁻¹ * complexGaussianPDF (v i) y ≤ g y :=
      mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ (complexGaussianPDF_pos (hv j) y).le) (Finset.mem_univ i))
        (inv_nonneg.mpr hS_pos.le)
    have hlog_eq : Real.log ((S : ℝ)⁻¹ * complexGaussianPDF (v i) y) =
        -A - Complex.normSq y / v i := by
      have hvi : 0 < v i := hv i
      rw [complexGaussianPDF_def,
        Real.log_mul (inv_pos.mpr hS_pos).ne' (mul_pos (inv_pos.mpr (mul_pos Real.pi_pos hvi))
          (Real.exp_pos _)).ne',
        Real.log_mul (inv_pos.mpr (mul_pos Real.pi_pos hvi)).ne' (Real.exp_pos _).ne',
        Real.log_exp]
      simp only [A, Real.log_inv, Real.log_mul hS_pos.ne' Real.pi_pos.ne',
        Real.log_mul (mul_pos hS_pos Real.pi_pos).ne' hvi.ne',
        Real.log_mul Real.pi_pos.ne' hvi.ne']
      ring
    rw [← hlog_eq]
    exact Real.log_le_log hprod_pos hle_g
  have habs_log : |Real.log (g y)| ≤ |A| + |C| + Complex.normSq y / v i :=
    abs_le_of_neg_sub_le_of_le (div_nonneg (Complex.normSq_nonneg y) (hv i).le) h_lower h_upper
  have hp_nonneg : 0 ≤ complexGaussianPDF (v i) y := complexGaussianPDF_nonneg (hv i).le y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp_nonneg, Real.logb, abs_div,
    abs_of_pos hlog2_pos]
  calc
    complexGaussianPDF (v i) y * (|Real.log (g y)| / Real.log 2)
      ≤ complexGaussianPDF (v i) y * ((|A| + |C| + Complex.normSq y / v i) / Real.log 2) := by
        gcongr
    _ = (Real.log 2)⁻¹ * ((|A| + |C|) * complexGaussianPDF (v i) y +
          complexGaussianPDF (v i) y * (Complex.normSq y / v i)) := by
        ring

/-- Jensen's inequality for the base-`2` log-mixture integral against a circularly symmetric
complex Gaussian component density:
`∫ y : ℂ, complexGaussianPDF (v i) y * logb 2 (S⁻¹ * ∑ j, complexGaussianPDF (v j) y) ≤
-logb 2 π + logb 2 (S⁻¹ * ∑ j, (v i + v j)⁻¹)`. -/
theorem integral_complexGaussianPDF_mul_logb_mixture_le {S : ℕ} (hS : 0 < S)
    {v : Fin S → ℝ} (hv : ∀ j, 0 < v j) (i : Fin S) :
    ∫ y : ℂ, complexGaussianPDF (v i) y *
        Real.logb 2 ((S : ℝ)⁻¹ * ∑ j : Fin S, complexGaussianPDF (v j) y) ≤
      -Real.logb 2 Real.pi + Real.logb 2 ((S : ℝ)⁻¹ * ∑ j : Fin S, (v i + v j)⁻¹) := by
  let g : ℂ → ℝ := fun y ↦ (S : ℝ)⁻¹ * ∑ j : Fin S, complexGaussianPDF (v j) y
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hg_pos : ∀ y, 0 < g y := fun y ↦
    mul_pos (inv_pos.mpr hS_pos)
      (Finset.sum_pos (fun j _ ↦ complexGaussianPDF_pos (hv j) y) ⟨i, Finset.mem_univ i⟩)
  have hsum_inv_pos : 0 < ∑ j : Fin S, (v i + v j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (add_pos (hv i) (hv j))) ⟨i, Finset.mem_univ i⟩
  let m : ℝ := (Real.pi : ℝ)⁻¹ * ((S : ℝ)⁻¹ * ∑ j : Fin S, (v i + v j)⁻¹)
  have hm_pos : 0 < m := by positivity
  have hint_pg : Integrable (fun y : ℂ ↦ complexGaussianPDF (v i) y * g y) := by
    have hEq : (fun y : ℂ ↦ complexGaussianPDF (v i) y * g y) = fun y : ℂ ↦
        (S : ℝ)⁻¹ * ∑ j : Fin S, complexGaussianPDF (v i) y * complexGaussianPDF (v j) y := by
      ext y
      simp only [g, mul_left_comm, Finset.mul_sum]
    rw [hEq]
    exact (integrable_finsetSum _
      fun j _ ↦ integrable_mul_complexGaussianPDF (hv i) (hv j)).const_mul _
  have hint_pg_val : ∫ y : ℂ, complexGaussianPDF (v i) y * g y = m := by
    have hEq : (fun y : ℂ ↦ complexGaussianPDF (v i) y * g y) = fun y : ℂ ↦
        (S : ℝ)⁻¹ * ∑ j : Fin S, complexGaussianPDF (v i) y * complexGaussianPDF (v j) y := by
      ext y
      simp only [g, mul_left_comm, Finset.mul_sum]
    rw [hEq, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ integrable_mul_complexGaussianPDF (hv i) (hv j)]
    simp_rw [integral_mul_complexGaussianPDF (hv i) (hv _), mul_inv, ← Finset.mul_sum]
    simp only [m]
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hint_plog : Integrable (fun y : ℂ ↦ complexGaussianPDF (v i) y * Real.log (g y)) := by
    have h := (integrable_complexGaussianPDF_mul_logb_mixture hS hv i).const_mul (Real.log 2)
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    change Real.log 2 * (complexGaussianPDF (v i) y * (Real.log (g y) / Real.log 2)) =
      complexGaussianPDF (v i) y * Real.log (g y)
    rw [mul_left_comm, mul_div_cancel₀ _ hlog2_pos.ne']
  have h_jensen_log : ∫ y : ℂ, complexGaussianPDF (v i) y * Real.log (g y) ≤ Real.log m := by
    have hrhs_int : Integrable (fun y : ℂ ↦
        (Real.log m - 1) * complexGaussianPDF (v i) y +
          m⁻¹ * (complexGaussianPDF (v i) y * g y)) :=
      ((integrable_complexGaussianPDF (hv i).le).const_mul _).add (hint_pg.const_mul _)
    have hmono : ∫ y : ℂ, complexGaussianPDF (v i) y * Real.log (g y) ≤
        ∫ y : ℂ, (Real.log m - 1) * complexGaussianPDF (v i) y +
          m⁻¹ * (complexGaussianPDF (v i) y * g y) := by
      refine integral_mono hint_plog hrhs_int fun y ↦ ?_
      have hlog_le : Real.log (g y / m) ≤ g y / m - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hg_pos y) hm_pos)
      rw [Real.log_div (hg_pos y).ne' hm_pos.ne', div_eq_inv_mul] at hlog_le
      have hp : 0 ≤ complexGaussianPDF (v i) y := complexGaussianPDF_nonneg (hv i).le y
      calc
        complexGaussianPDF (v i) y * Real.log (g y)
          ≤ complexGaussianPDF (v i) y * (Real.log m - 1 + m⁻¹ * g y) :=
            mul_le_mul_of_nonneg_left (by linarith) hp
        _ = (Real.log m - 1) * complexGaussianPDF (v i) y +
              m⁻¹ * (complexGaussianPDF (v i) y * g y) := by
            ring
    rw [integral_add ((integrable_complexGaussianPDF (hv i).le).const_mul _) (hint_pg.const_mul _),
      integral_const_mul, integral_const_mul, integral_complexGaussianPDF_eq_one (hv i),
      hint_pg_val, mul_one, inv_mul_cancel₀ hm_pos.ne', sub_add_cancel] at hmono
    exact hmono
  have h_logb_eq : ∫ y : ℂ, complexGaussianPDF (v i) y * Real.logb 2 (g y) =
      (∫ y : ℂ, complexGaussianPDF (v i) y * Real.log (g y)) / Real.log 2 := by
    simp_rw [Real.logb, ← mul_div_assoc, integral_div]
  have hdiv_le : (∫ y : ℂ, complexGaussianPDF (v i) y * Real.log (g y)) / Real.log 2 ≤
      Real.log m / Real.log 2 :=
    div_le_div_of_nonneg_right h_jensen_log hlog2_pos.le
  have hrhs_eq : Real.log m / Real.log 2 =
      -Real.logb 2 Real.pi + Real.logb 2 ((S : ℝ)⁻¹ * ∑ j : Fin S, (v i + v j)⁻¹) := by
    change Real.logb 2 m = _
    simp only [m]
    rw [Real.logb_mul (inv_ne_zero Real.pi_ne_zero) (by positivity), Real.logb_inv]
  exact h_logb_eq ▸ hrhs_eq ▸ hdiv_le

/-- Average mutual information lower bound for a uniform `S`-component circularly symmetric complex
Gaussian mixture with positive component variances `v : Fin S → ℝ`:
`(S : ℝ)⁻¹ * ∑ i, ((∫ y, f_{v i}(y) log₂ f_{v i}(y)) - ∫ y, f_{v i}(y) log₂ (S⁻¹ ∑ j, f_{v j}(y)))
≥ log₂ (S / exp 1) - (S : ℝ)⁻¹ * ∑ i, log₂ (∑ j, v i / (v i + v j))`. -/
theorem complexGaussianMixtureMILowerBound {S : ℕ} (hS : 0 < S)
    {v : Fin S → ℝ} (hv : ∀ i, 0 < v i) :
    (S : ℝ)⁻¹ * ∑ i : Fin S,
        ((∫ y : ℂ, complexGaussianPDF (v i) y * Real.logb 2 (complexGaussianPDF (v i) y)) -
          ∫ y : ℂ, complexGaussianPDF (v i) y *
            Real.logb 2 ((S : ℝ)⁻¹ * ∑ j : Fin S, complexGaussianPDF (v j) y)) ≥
      Real.logb 2 (S / Real.exp 1) -
        (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, v i / (v i + v j)) := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have h_term : ∀ i : Fin S,
      Real.logb 2 (S / Real.exp 1) - Real.logb 2 (∑ j : Fin S, v i / (v i + v j)) ≤
        (∫ y : ℂ, complexGaussianPDF (v i) y * Real.logb 2 (complexGaussianPDF (v i) y)) -
          ∫ y : ℂ, complexGaussianPDF (v i) y *
            Real.logb 2 ((S : ℝ)⁻¹ * ∑ j : Fin S, complexGaussianPDF (v j) y) := by
    intro i
    have h_ent := integral_complexGaussianPDF_mul_logb_two (hv i)
    have h_jen := integral_complexGaussianPDF_mul_logb_mixture_le hS hv i
    have hsum_pos : 0 < ∑ j : Fin S, (v i + v j)⁻¹ :=
      Finset.sum_pos (fun j _ ↦ inv_pos.mpr (add_pos (hv i) (hv j))) ⟨i, Finset.mem_univ i⟩
    have h_alg :
        -Real.logb 2 (Real.pi * Real.exp 1 * v i) -
            (-Real.logb 2 Real.pi + Real.logb 2 ((S : ℝ)⁻¹ * ∑ j : Fin S, (v i + v j)⁻¹)) =
          Real.logb 2 (S / Real.exp 1) - Real.logb 2 (∑ j : Fin S, v i / (v i + v j)) := by
      rw [Real.logb_mul (mul_ne_zero Real.pi_ne_zero (Real.exp_pos 1).ne') (hv i).ne',
        Real.logb_mul Real.pi_ne_zero (Real.exp_pos 1).ne',
        Real.logb_mul (inv_ne_zero hS_pos.ne') hsum_pos.ne', Real.logb_inv,
        Real.logb_div hS_pos.ne' (Real.exp_pos 1).ne']
      have hmul_sum : ∑ j : Fin S, v i / (v i + v j) = v i * ∑ j : Fin S, (v i + v j)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [div_eq_mul_inv]
      rw [hmul_sum, Real.logb_mul (hv i).ne' hsum_pos.ne']
      ring
    calc
      Real.logb 2 (S / Real.exp 1) - Real.logb 2 (∑ j : Fin S, v i / (v i + v j))
        = -Real.logb 2 (Real.pi * Real.exp 1 * v i) -
            (-Real.logb 2 Real.pi + Real.logb 2 ((S : ℝ)⁻¹ * ∑ j : Fin S, (v i + v j)⁻¹)) :=
          h_alg.symm
      _ ≤ (∫ y : ℂ, complexGaussianPDF (v i) y * Real.logb 2 (complexGaussianPDF (v i) y)) -
            ∫ y : ℂ, complexGaussianPDF (v i) y *
              Real.logb 2 ((S : ℝ)⁻¹ * ∑ j : Fin S, complexGaussianPDF (v j) y) :=
          sub_le_sub h_ent.ge h_jen
  have h_sum_le :
      ∑ i : Fin S, (Real.logb 2 (S / Real.exp 1) - Real.logb 2 (∑ j : Fin S, v i / (v i + v j))) ≤
        ∑ i : Fin S,
          ((∫ y : ℂ, complexGaussianPDF (v i) y * Real.logb 2 (complexGaussianPDF (v i) y)) -
            ∫ y : ℂ, complexGaussianPDF (v i) y *
              Real.logb 2 ((S : ℝ)⁻¹ * ∑ j : Fin S, complexGaussianPDF (v j) y)) :=
    Finset.sum_le_sum fun i _ ↦ h_term i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h_sum_le
  have h_scaled := mul_le_mul_of_nonneg_left h_sum_le (inv_nonneg.mpr hS_pos.le)
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul] at h_scaled
  exact h_scaled

/-! ### Concrete `S = 1` equality witnesses -/

/-- For a single-component (`S = 1`) complex Gaussian mixture with variance `0 < v 0`, the mixture
log-integral equals the single-component negentropy `-logb 2 (π * exp 1 * v 0)`. -/
theorem integral_complexGaussianPDF_mul_logb_mixture_one {v : Fin 1 → ℝ} (hv : 0 < v 0) :
    ∫ y : ℂ, complexGaussianPDF (v 0) y *
        Real.logb 2 (((1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 1, complexGaussianPDF (v j) y) =
      -Real.logb 2 (Real.pi * Real.exp 1 * v 0) := by
  simp [integral_complexGaussianPDF_mul_logb_two hv]

/-- For any single-component (`S = 1`) constellation `v : Fin 1 → ℝ`, the average mixture mutual
information vanishes identically (`= 0`). -/
theorem complexGaussianMixtureMI_one_eq_zero (v : Fin 1 → ℝ) :
    ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1,
        ((∫ y : ℂ, complexGaussianPDF (v i) y * Real.logb 2 (complexGaussianPDF (v i) y)) -
          ∫ y : ℂ, complexGaussianPDF (v i) y *
            Real.logb 2 (((1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 1, complexGaussianPDF (v j) y)) = 0 := by
  simp

/-- Concrete `S = 1` unit-variance witness (`v = fun _ : Fin 1 ↦ 1`): the average mutual
information equals `0`, the Jensen lower bound evaluates to `logb 2 (2 / exp 1)`, and
`logb 2 (2 / exp 1) < 0`. -/
theorem complexGaussianMixtureMILowerBound_unit_witness :
    (((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1,
        ((∫ y : ℂ, complexGaussianPDF ((fun _ : Fin 1 ↦ (1 : ℝ)) i) y *
            Real.logb 2 (complexGaussianPDF ((fun _ : Fin 1 ↦ (1 : ℝ)) i) y)) -
          ∫ y : ℂ, complexGaussianPDF ((fun _ : Fin 1 ↦ (1 : ℝ)) i) y *
            Real.logb 2 (((1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 1,
              complexGaussianPDF ((fun _ : Fin 1 ↦ (1 : ℝ)) j) y)) = 0) ∧
      (Real.logb 2 ((1 : ℕ) / Real.exp 1) - ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1,
        Real.logb 2 (∑ j : Fin 1,
          (fun _ : Fin 1 ↦ (1 : ℝ)) i /
            ((fun _ : Fin 1 ↦ (1 : ℝ)) i + (fun _ : Fin 1 ↦ (1 : ℝ)) j)) =
        Real.logb 2 (2 / Real.exp 1)) ∧
      Real.logb 2 (2 / Real.exp 1) < 0 := by
  refine ⟨complexGaussianMixtureMI_one_eq_zero _, ?_, ?_⟩
  · simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, one_div, Real.logb_inv]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_div (by norm_num) (Real.exp_pos 1).ne']
    ring
  · refine Real.logb_neg one_lt_two (div_pos two_pos (Real.exp_pos 1)) ?_
    exact (div_lt_one (Real.exp_pos 1)).mpr (lt_trans (by norm_num) Real.exp_one_gt_d9)

end InformationTheory
