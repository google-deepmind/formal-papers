module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.HasLaw

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Standard Bivariate Normal Distribution: Density, Law, and Joint CDF

This module develops the standard bivariate normal distribution with correlation parameter `ρ` on
`ℝ × ℝ`:

1. **Bivariate correlation matrix**: `ProbabilityTheory.corrMatrix`, its symmetry, trace,
   determinant `1 - ρ ^ 2`, positive-semidefiniteness equivalence `|ρ| ≤ 1`,
   positive-definiteness (`|ρ| < 1`), and explicit inverse for `|ρ| < 1`.
2. **Standard bivariate normal density**: `ProbabilityTheory.bivariateStdGaussianPDF`,
   nonnegativity, positivity, coordinate and reflection symmetry, uncorrelated product
   factorization, conditional Gaussian factorization, identification with
   `TauCeti.Probability.multivariateGaussianPDFReal`, integrability on `ℝ × ℝ` with unit integral,
   partial derivatives, and the Stein divergence identity
   `-x * φ₂(x, y; ρ) = ∂ₓ φ₂(x, y; ρ) + ρ * ∂_y φ₂(x, y; ρ)`.
3. **Standard bivariate normal law and joint CDF**: `ProbabilityTheory.bivariateStdNormal` and
   `ProbabilityTheory.bivariateStdGaussianCDF`, representation via independent standard Gaussians
   `(U, ρ * U + √(1 - ρ ^ 2) * V)` for all `|ρ| ≤ 1`, Radon-Nikodym density presentation for
   `|ρ| < 1`, iterated `φ · Φ` and double Lebesgue integral formulas, positivity, symmetry, and
   uncorrelated factorization `Φ₂(x, y; 0) = Φ(x) * Φ(y)`.

## Main declarations

* `ProbabilityTheory.corrMatrix`: `2 × 2` correlation matrix `!![1, ρ; ρ, 1]`.
* `ProbabilityTheory.posSemidef_corrMatrix_iff`, `ProbabilityTheory.posDef_corrMatrix_iff`:
  positive-semidefiniteness (`|ρ| ≤ 1`) and positive-definiteness (`|ρ| < 1`) characterizations.
* `ProbabilityTheory.bivariateStdGaussianPDF`: standard bivariate normal density `φ₂(x, y; ρ)`.
* `ProbabilityTheory.bivariateStdGaussianPDF_eq_conditional_mul`,
  `ProbabilityTheory.neg_mul_bivariateStdGaussianPDF_eq_deriv_add`: conditional factorization and
  Stein divergence identity.
* `ProbabilityTheory.bivariateStdNormal`: standard bivariate normal measure on `ℝ × ℝ`.
* `ProbabilityTheory.bivariateStdGaussianCDF`: joint cumulative distribution function `Φ₂(x, y; ρ)`.
* `ProbabilityTheory.bivariateStdGaussianCDF_eq_integral_cdf`,
  `ProbabilityTheory.bivariateStdGaussianCDF_eq_double_integral`: iterated and double integral
  representations of `Φ₂(x, y; ρ)`.

## References

* Andrew Thompson, Miles McCrory, *Uncertainty propagation through trained multi-layer
  perceptrons: Exact analytical results*, arXiv:2601.16830 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Bivariate Correlation Matrix -/

section CorrelationMatrix

/-- The `2 × 2` correlation matrix with unit diagonal and off-diagonal entry `ρ`. -/
def corrMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, ρ; ρ, 1]

/-- Definitional unfolding of `corrMatrix`. -/
theorem corrMatrix_def (ρ : ℝ) : corrMatrix ρ = !![1, ρ; ρ, 1] := rfl

@[simp, grind =]
theorem corrMatrix_zero_zero (ρ : ℝ) : corrMatrix ρ 0 0 = 1 := rfl

@[simp, grind =]
theorem corrMatrix_zero_one (ρ : ℝ) : corrMatrix ρ 0 1 = ρ := rfl

@[simp, grind =]
theorem corrMatrix_one_zero (ρ : ℝ) : corrMatrix ρ 1 0 = ρ := rfl

@[simp, grind =]
theorem corrMatrix_one_one (ρ : ℝ) : corrMatrix ρ 1 1 = 1 := rfl

/-- The correlation matrix `corrMatrix ρ` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_corrMatrix (ρ : ℝ) : (corrMatrix ρ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The correlation matrix `corrMatrix ρ` is symmetric. -/
theorem isSymm_corrMatrix (ρ : ℝ) : (corrMatrix ρ).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_corrMatrix ρ)

/-- The trace of `corrMatrix ρ` is `2`. -/
@[simp]
theorem trace_corrMatrix (ρ : ℝ) : (corrMatrix ρ).trace = 2 := by
  rw [Matrix.trace_fin_two]
  norm_num

/-- The determinant of `corrMatrix ρ` is `1 - ρ ^ 2`. -/
@[simp]
theorem det_corrMatrix (ρ : ℝ) : (corrMatrix ρ).det = 1 - ρ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [sq]

/-- `corrMatrix ρ` is positive semidefinite if and only if `|ρ| ≤ 1`. -/
@[simp]
theorem posSemidef_corrMatrix_iff {ρ : ℝ} : (corrMatrix ρ).PosSemidef ↔ |ρ| ≤ 1 := by
  have h := Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℝ) (1 : ℝ) ρ 1
  have hsq : ρ ^ 2 ≤ 1 ↔ |ρ| ≤ 1 := by
    rw [← sq_abs, sq_le_one_iff₀ (abs_nonneg ρ)]
  rw [corrMatrix_def]
  simpa [hsq] using h

/-- `corrMatrix ρ` is positive definite if and only if `|ρ| < 1`. -/
@[simp]
theorem posDef_corrMatrix_iff {ρ : ℝ} : (corrMatrix ρ).PosDef ↔ |ρ| < 1 := by
  constructor
  · intro h
    have hle : |ρ| ≤ 1 := posSemidef_corrMatrix_iff.mp h.posSemidef
    have hdet : 0 < 1 - ρ ^ 2 := by simpa using h.det_pos
    have hne : |ρ| ≠ 1 := fun h1 ↦ by
      have : ρ ^ 2 = 1 := by rw [← sq_abs, h1, one_pow]
      linarith
    exact lt_of_le_of_ne hle hne
  · intro h
    have hpsd : (corrMatrix ρ).PosSemidef := posSemidef_corrMatrix_iff.mpr h.le
    refine hpsd.posDef_iff_det_ne_zero.mpr ?_
    rw [det_corrMatrix]
    have hsq : ρ ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ρ]
    linarith

/-- Explicit inverse of `corrMatrix ρ` when `|ρ| < 1`. -/
theorem inv_corrMatrix {ρ : ℝ} (hρ : |ρ| < 1) :
    (corrMatrix ρ)⁻¹ = (1 - ρ ^ 2)⁻¹ • !![1, -ρ; -ρ, 1] := by
  have hdet : (corrMatrix ρ).det ≠ 0 := (posDef_corrMatrix_iff.mpr hρ).det_pos.ne'
  rw [Matrix.inv_eq_left_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals
    have hne : 1 - ρ ^ 2 ≠ 0 := by simpa using hdet
    field_simp
    ring

end CorrelationMatrix

/-! ### 2. Standard Bivariate Normal Density -/

section BivariateDensity

/-- The standard bivariate normal probability density function `φ₂(x, y; ρ)` for `|ρ| < 1`,
extended by `0` outside `|ρ| < 1`. -/
def bivariateStdGaussianPDF (x y ρ : ℝ) : ℝ :=
  if |ρ| < 1 then
    (2 * π * √(1 - ρ ^ 2))⁻¹ *
      Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))
  else 0

/-- Definitional unfolding of `bivariateStdGaussianPDF`. -/
theorem bivariateStdGaussianPDF_def (x y ρ : ℝ) :
    bivariateStdGaussianPDF x y ρ =
      if |ρ| < 1 then
        (2 * π * √(1 - ρ ^ 2))⁻¹ *
          Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))
      else 0 := rfl

/-- Evaluation of `bivariateStdGaussianPDF` when `|ρ| < 1`. -/
@[simp, grind =]
theorem bivariateStdGaussianPDF_of_abs_lt_one {x y ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateStdGaussianPDF x y ρ =
      (2 * π * √(1 - ρ ^ 2))⁻¹ *
        Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) :=
  ite_eq_left hρ

/-- Evaluation of `bivariateStdGaussianPDF` outside `|ρ| < 1`. -/
@[simp, grind =]
theorem bivariateStdGaussianPDF_of_one_le_abs {x y ρ : ℝ} (hρ : 1 ≤ |ρ|) :
    bivariateStdGaussianPDF x y ρ = 0 :=
  ite_eq_right (not_lt.mpr hρ)

/-- `bivariateStdGaussianPDF` is nonnegative everywhere. -/
theorem bivariateStdGaussianPDF_nonneg (x y ρ : ℝ) : 0 ≤ bivariateStdGaussianPDF x y ρ := by
  by_cases hρ : |ρ| < 1
  · rw [bivariateStdGaussianPDF_of_abs_lt_one hρ]
    positivity
  · rw [bivariateStdGaussianPDF_of_one_le_abs (not_lt.mp hρ)]

/-- `bivariateStdGaussianPDF` is strictly positive whenever `|ρ| < 1`. -/
theorem bivariateStdGaussianPDF_pos (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    0 < bivariateStdGaussianPDF x y ρ := by
  have h1 : 0 < 1 - ρ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  rw [bivariateStdGaussianPDF_of_abs_lt_one hρ]
  positivity

/-- Coordinate symmetry `φ₂(x, y; ρ) = φ₂(y, x; ρ)`. -/
theorem bivariateStdGaussianPDF_symm (x y ρ : ℝ) :
    bivariateStdGaussianPDF x y ρ = bivariateStdGaussianPDF y x ρ := by
  by_cases hρ : |ρ| < 1
  · simp only [bivariateStdGaussianPDF_of_abs_lt_one hρ]
    congr 2
    ring
  · simp [not_lt.mp hρ]

/-- Simultaneous sign-reflection symmetry `φ₂(-x, -y; ρ) = φ₂(x, y; ρ)`. -/
theorem bivariateStdGaussianPDF_neg_neg (x y ρ : ℝ) :
    bivariateStdGaussianPDF (-x) (-y) ρ = bivariateStdGaussianPDF x y ρ := by
  by_cases hρ : |ρ| < 1
  · simp only [bivariateStdGaussianPDF_of_abs_lt_one hρ]
    congr 2
    ring
  · simp [not_lt.mp hρ]

/-- At zero correlation, `φ₂(x, y; 0) = φ(x) * φ(y)`. -/
theorem bivariateStdGaussianPDF_zero (x y : ℝ) :
    bivariateStdGaussianPDF x y 0 = gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y := by
  have h0 : |(0 : ℝ)| < 1 := by norm_num
  rw [bivariateStdGaussianPDF_of_abs_lt_one h0, gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
  have hpi : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
    rw [← mul_inv, mul_self_sqrt (by positivity)]
  simp only [sq, mul_zero, zero_mul, sub_zero, Real.sqrt_one, mul_one]
  calc
    (2 * π)⁻¹ * Real.exp (-(x * x + y * y) / 2)
        = ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) * Real.exp (-(x * x / 2) + -(y * y / 2)) := by
          rw [hpi]
          congr 2
          ring
    _ = (√(2 * π))⁻¹ * Real.exp (-(x * x / 2)) * ((√(2 * π))⁻¹ * Real.exp (-(y * y / 2))) := by
          rw [exp_add]
          ring

/-- Standardized conditional Gaussian factorization of `bivariateStdGaussianPDF`: for `|ρ| < 1`,
`φ₂(x, y; ρ) = φ(x) * φ((y - ρ * x) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2)`. -/
theorem bivariateStdGaussianPDF_eq_std_conditional_mul (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateStdGaussianPDF x y ρ =
      gaussianPDFReal 0 1 x *
        (gaussianPDFReal 0 1 ((y - ρ * x) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2)) := by
  have hs2 : 0 < 1 - ρ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  rw [bivariateStdGaussianPDF_of_abs_lt_one hρ, gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
  have hcoef : (√(2 * π))⁻¹ * ((√(2 * π))⁻¹ / √(1 - ρ ^ 2)) = (2 * π * √(1 - ρ ^ 2))⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, ← mul_inv, mul_self_sqrt (by positivity)]
    ring
  have hexp : -(x ^ 2 / 2) + -(((y - ρ * x) / √(1 - ρ ^ 2)) ^ 2 / 2) =
      -(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)) := by
    have hne : 1 - ρ ^ 2 ≠ 0 := hs2.ne'
    rw [div_pow, Real.sq_sqrt hs2.le]
    field_simp
    ring
  calc
    (2 * π * √(1 - ρ ^ 2))⁻¹ *
        Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))
        = ((√(2 * π))⁻¹ * ((√(2 * π))⁻¹ / √(1 - ρ ^ 2))) *
            Real.exp (-(x ^ 2 / 2) + -(((y - ρ * x) / √(1 - ρ ^ 2)) ^ 2 / 2)) := by
          rw [hcoef, hexp]
    _ = _ := by
          rw [exp_add]
          ring

/-- Conditional Gaussian factorization of `bivariateStdGaussianPDF`: for `|ρ| < 1`,
`φ₂(x, y; ρ) = φ(x) * gaussianPDFReal (ρ * x) (1 - ρ ^ 2) y`. -/
theorem bivariateStdGaussianPDF_eq_conditional_mul (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateStdGaussianPDF x y ρ =
      gaussianPDFReal 0 1 x *
        gaussianPDFReal (ρ * x) ⟨1 - ρ ^ 2, by rw [← sq_abs]; nlinarith [abs_nonneg ρ]⟩ y := by
  have hs2 : 0 ≤ 1 - ρ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  rw [bivariateStdGaussianPDF_eq_std_conditional_mul x y hρ,
    gaussianPDFReal_eq_gaussianPDFReal_zero_one (ρ * x) ⟨1 - ρ ^ 2, hs2⟩ y]
  rfl

/-- `bivariateStdGaussianPDF x y ρ` agrees with `TauCeti.Probability.multivariateGaussianPDFReal`
for `corrMatrix ρ` whenever `|ρ| < 1`. -/
theorem bivariateStdGaussianPDF_eq_multivariateGaussianPDFReal (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateStdGaussianPDF x y ρ =
      multivariateGaussianPDFReal 0 (corrMatrix ρ) (WithLp.toLp 2 ![x, y]) := by
  have hs2 : 0 < 1 - ρ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  rw [bivariateStdGaussianPDF_of_abs_lt_one hρ, multivariateGaussianPDFReal_def]
  have hpref : (2 * π * √(1 - ρ ^ 2))⁻¹ =
      (2 * π) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * (corrMatrix ρ).det ^ (-(1 : ℝ) / 2) := by
    simp only [Fintype.card_fin, Nat.cast_ofNat, det_corrMatrix]
    have h1 : (2 * π) ^ (-(2 : ℝ) / 2) = (2 * π)⁻¹ := by
      rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
    have h2 : (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) = (√(1 - ρ ^ 2))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs2.le]
      congr 1
      ring
    rw [h1, h2, mul_inv]
  have hquad : ⟪WithLp.toLp 2 ![x, y] - 0,
      (corrMatrix ρ)⁻¹.toEuclideanLin (WithLp.toLp 2 ![x, y] - 0)⟫ =
      (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (1 - ρ ^ 2) := by
    rw [sub_zero, inv_corrMatrix hρ]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.of_apply]
    have hne : 1 - ρ ^ 2 ≠ 0 := hs2.ne'
    field_simp
    ring
  dsimp only
  rw [hpref, hquad]
  have hne : 1 - ρ ^ 2 ≠ 0 := hs2.ne'
  congr 2
  field_simp

/-- `bivariateStdGaussianPDF · · ρ` is measurable on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_bivariateStdGaussianPDF (ρ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ bivariateStdGaussianPDF p.1 p.2 ρ := by
  unfold bivariateStdGaussianPDF
  fun_prop

private lemma one_sub_sq_pos_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg ρ]

/-- `bivariateStdGaussianPDF · · ρ` is Lebesgue integrable on `ℝ × ℝ`. -/
theorem integrable_bivariateStdGaussianPDF (ρ : ℝ) :
    Integrable fun p : ℝ × ℝ ↦ bivariateStdGaussianPDF p.1 p.2 ρ := by
  by_cases hρ : |ρ| < 1
  swap
  · simp [not_lt.mp hρ]
  have hs2 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  let vρ : ℝ≥0 := ⟨1 - ρ ^ 2, hs2.le⟩
  have hvρ : vρ ≠ 0 := NNReal.coe_ne_zero.mp hs2.ne'
  refine (integrable_prod_iff (measurable_bivariateStdGaussianPDF ρ).aestronglyMeasurable).mpr ?_
  refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · simp_rw [bivariateStdGaussianPDF_eq_conditional_mul x _ hρ]
    exact (integrable_gaussianPDFReal (ρ * x) _).const_mul (gaussianPDFReal 0 1 x)
  · have hint : (fun x : ℝ ↦ ∫ y : ℝ, ‖bivariateStdGaussianPDF x y ρ‖) =
        fun x : ℝ ↦ gaussianPDFReal 0 1 x := by
      ext x
      have hsub : ∀ y : ℝ, gaussianPDFReal (ρ * x)
          ⟨1 - ρ ^ 2, (one_sub_sq_pos_of_abs_lt_one hρ).le⟩ y =
          gaussianPDFReal (ρ * x) vρ y := fun _ ↦ rfl
      simp_rw [Real.norm_of_nonneg (bivariateStdGaussianPDF_nonneg x _ ρ),
        bivariateStdGaussianPDF_eq_conditional_mul x _ hρ, hsub, integral_const_mul,
        integral_gaussianPDFReal_eq_one (ρ * x) hvρ, mul_one]
    rw [hint]
    exact integrable_gaussianPDFReal 0 1

/-- For `|ρ| < 1`, the standard bivariate normal density integrates to `1` over `ℝ × ℝ`. -/
theorem integral_bivariateStdGaussianPDF_eq_one {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ p : ℝ × ℝ, bivariateStdGaussianPDF p.1 p.2 ρ = 1 := by
  have hs2 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  let vρ : ℝ≥0 := ⟨1 - ρ ^ 2, hs2.le⟩
  have hvρ : vρ ≠ 0 := NNReal.coe_ne_zero.mp hs2.ne'
  have hsub : ∀ x y : ℝ, gaussianPDFReal (ρ * x)
      ⟨1 - ρ ^ 2, (one_sub_sq_pos_of_abs_lt_one hρ).le⟩ y =
      gaussianPDFReal (ρ * x) vρ y := fun _ _ ↦ rfl
  rw [Measure.volume_eq_prod, integral_prod _ (by
    rw [← Measure.volume_eq_prod]
    exact integrable_bivariateStdGaussianPDF ρ)]
  simp_rw [bivariateStdGaussianPDF_eq_conditional_mul _ _ hρ, hsub, integral_const_mul,
    integral_gaussianPDFReal_eq_one _ hvρ, mul_one, integral_gaussianPDFReal_eq_one 0 one_ne_zero]

/-- Partial derivative of `bivariateStdGaussianPDF` in its first coordinate when `|ρ| < 1`. -/
theorem hasDerivAt_bivariateStdGaussianPDF_left (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    HasDerivAt (fun u ↦ bivariateStdGaussianPDF u y ρ)
      (-(x - ρ * y) / (1 - ρ ^ 2) * bivariateStdGaussianPDF x y ρ) x := by
  have hs2 : 0 < 1 - ρ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  have hne : 1 - ρ ^ 2 ≠ 0 := hs2.ne'
  simp_rw [bivariateStdGaussianPDF_of_abs_lt_one hρ]
  have hq : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 - 2 * ρ * u * y + y ^ 2) / (2 * (1 - ρ ^ 2)))
      (-(x - ρ * y) / (1 - ρ ^ 2)) x := by
    have hpoly : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 2 * ρ * u * y + y ^ 2)
        (2 * x - 2 * ρ * y) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h2 : HasDerivAt (fun u : ℝ ↦ (2 * ρ * y) * u) (2 * ρ * y) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * ρ * y)
      have h12 : HasDerivAt (fun u : ℝ ↦ u ^ 2 - (2 * ρ * y) * u + y ^ 2)
          (2 * x - 2 * ρ * y) x :=
        (h1.sub h2).add_const (y ^ 2)
      refine h12.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
      ring
    convert hpoly.neg.div_const (2 * (1 - ρ ^ 2)) using 1
    field_simp
  convert hq.exp.const_mul (2 * π * √(1 - ρ ^ 2))⁻¹ using 1
  ring

/-- Partial derivative of `bivariateStdGaussianPDF` in its second coordinate when `|ρ| < 1`. -/
theorem hasDerivAt_bivariateStdGaussianPDF_right (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    HasDerivAt (fun v ↦ bivariateStdGaussianPDF x v ρ)
      (-(y - ρ * x) / (1 - ρ ^ 2) * bivariateStdGaussianPDF x y ρ) y := by
  simp_rw [bivariateStdGaussianPDF_symm x _ ρ]
  exact hasDerivAt_bivariateStdGaussianPDF_left y x hρ

/-- Pointwise Stein divergence identity for `bivariateStdGaussianPDF` when `|ρ| < 1`:
`-x * φ₂(x, y; ρ) = ∂ₓ φ₂(x, y; ρ) + ρ * ∂_y φ₂(x, y; ρ)`. -/
theorem neg_mul_bivariateStdGaussianPDF_eq_deriv_add (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    -x * bivariateStdGaussianPDF x y ρ =
      (-(x - ρ * y) / (1 - ρ ^ 2) * bivariateStdGaussianPDF x y ρ) +
        ρ * (-(y - ρ * x) / (1 - ρ ^ 2) * bivariateStdGaussianPDF x y ρ) := by
  have hne : 1 - ρ ^ 2 ≠ 0 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  field_simp
  ring

end BivariateDensity

/-! ### 3. Standard Bivariate Normal Measure and Joint CDF -/

section BivariateMeasureAndCDF

/-- The standard bivariate normal probability measure on `ℝ × ℝ` with correlation `ρ`. -/
def bivariateStdNormal (ρ : ℝ) : Measure (ℝ × ℝ) :=
  (multivariateGaussian 0 (corrMatrix ρ)).map (fun z ↦ (z 0, z 1))

/-- Definitional unfolding of `bivariateStdNormal`. -/
theorem bivariateStdNormal_def (ρ : ℝ) :
    bivariateStdNormal ρ = (multivariateGaussian 0 (corrMatrix ρ)).map (fun z ↦ (z 0, z 1)) :=
  rfl

/-- `bivariateStdNormal ρ` is a probability measure for every `ρ : ℝ`. -/
instance instIsProbabilityMeasureBivariateStdGaussian (ρ : ℝ) :
    IsProbabilityMeasure (bivariateStdNormal ρ) := by
  rw [bivariateStdNormal_def]
  infer_instance

/-- Representation of `bivariateStdNormal ρ` for `|ρ| ≤ 1` as the pushforward of two independent
standard normal variables `(U, V)` along `(u, v) ↦ (u, ρ * u + √(1 - ρ ^ 2) * v)`. -/
theorem bivariateStdGaussian_eq_map_prod_gaussianReal {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivariateStdNormal ρ =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)) := by
  let s : ℝ := √(1 - ρ ^ 2)
  have hs_sq : s ^ 2 = 1 - ρ ^ 2 := by
    dsimp [s]
    rw [Real.sq_sqrt (by rw [← sq_abs]; nlinarith [abs_nonneg ρ])]
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; ρ, s]
  have hL_cov : L * (1 : Matrix (Fin 2) (Fin 2) ℝ) * L.transpose = corrMatrix ρ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, corrMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hs_sq
  have h_aff :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
          (fun x ↦ L.toEuclideanLin x + 0) =
        multivariateGaussian 0 (corrMatrix ρ) := by
    rw [map_affine_multivariateGaussian _ Matrix.PosSemidef.one L 0, hL_cov, map_zero, add_zero]
  have h_one :
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 =
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) := by
    rw [multivariateGaussian_one_eq_map_pi]
    simp only [PiLp.zero_apply]
    let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
    have hpi : Measure.pi (fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)) =
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).map e.symm := by
      have hmeas : Measurable (e : (Fin 2 → ℝ) → ℝ × ℝ) := e.measurable
      have hmap : (Measure.pi fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)).map e =
          (gaussianReal 0 1).prod (gaussianReal 0 1) := by
        symm
        apply Measure.prod_eq
        intro A B hA hB
        rw [Measure.map_apply hmeas (hA.prod hB)]
        have hpre : (e ⁻¹' (A ×ˢ B) : Set (Fin 2 → ℝ)) =
            Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then A else B) := by
          ext f
          simp [e, Fin.forall_fin_two]
        rw [hpre, Measure.pi_pi]
        simp [Fin.prod_univ_two]
      rw [← hmap, Measure.map_map e.symm.measurable hmeas]
      simp
    rw [hpi, Measure.map_map (by fun_prop) e.symm.measurable]
    refine congrArg (fun f ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).map f) ?_
    ext p i
    fin_cases i <;> rfl
  rw [bivariateStdNormal_def, ← h_aff, h_one,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (fun f ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).map f) ?_
  ext p
  · simp [L, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  · simp [L, s, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- Integration against `bivariateStdNormal ρ` for `|ρ| ≤ 1` in terms of two independent
standard normal variables. -/
theorem integral_bivariateStdGaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : ℝ × ℝ → E}
    (hf : AEStronglyMeasurable f (bivariateStdNormal ρ)) :
    ∫ z, f z ∂bivariateStdNormal ρ =
      ∫ p : ℝ × ℝ, f (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  rw [bivariateStdGaussian_eq_map_prod_gaussianReal hρ] at hf ⊢
  exact integral_map (by fun_prop) hf

/-- When `|ρ| < 1`, `bivariateStdNormal ρ` has Radon-Nikodym density `bivariateStdGaussianPDF`
with respect to planar Lebesgue measure `volume`. -/
theorem bivariateStdGaussian_eq_withDensity {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateStdNormal ρ =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivariateStdGaussianPDF p.1 p.2 ρ)) := by
  have hs2 : 0 < 1 - ρ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  set s : ℝ := √(1 - ρ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs2
  refine Measure.ext fun S hS ↦ ?_
  rw [bivariateStdGaussian_eq_map_prod_gaussianReal hρ.le,
    Measure.map_apply (by fun_prop) hS,
    withDensity_apply _ hS]
  have hind : ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + s * p.2)) ⁻¹' S) =
      ENNReal.ofReal (∫ p : ℝ × ℝ,
        S.indicator (fun _ ↦ (1 : ℝ)) (p.1, ρ * p.1 + s * p.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
    have hmeas : Measurable (fun p : ℝ × ℝ ↦
        S.indicator (fun _ ↦ (1 : ℝ)) (p.1, ρ * p.1 + s * p.2)) :=
      (measurable_const.indicator hS).comp (by fun_prop)
    have hnonneg : 0 ≤ᵐ[(gaussianReal 0 1).prod (gaussianReal 0 1)]
        fun p : ℝ × ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (p.1, ρ * p.1 + s * p.2) :=
      ae_of_all _ fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hint : Integrable (fun p : ℝ × ℝ ↦
        S.indicator (fun _ ↦ (1 : ℝ)) (p.1, ρ * p.1 + s * p.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      Integrable.of_bound hmeas.aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) _ |>.trans (by norm_num))
    rw [ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    have hset : (fun p : ℝ × ℝ ↦ ENNReal.ofReal
        (S.indicator (fun _ ↦ (1 : ℝ)) (p.1, ρ * p.1 + s * p.2))) =
        ((fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + s * p.2)) ⁻¹' S).indicator 1 := by
      ext p
      by_cases hp : (p.1, ρ * p.1 + s * p.2) ∈ S
      · simp [hp]
      · simp [hp]
    rw [hset, lintegral_indicator_one (hS.preimage (by fun_prop))]
  rw [hind]
  have hdens_int : ∫ p : ℝ × ℝ, S.indicator (fun _ ↦ (1 : ℝ)) (p.1, ρ * p.1 + s * p.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ p : ℝ × ℝ, S.indicator (fun _ ↦ (1 : ℝ)) p * bivariateStdGaussianPDF p.1 p.2 ρ := by
    have hint1 : Integrable (fun p : ℝ × ℝ ↦
        S.indicator (fun _ ↦ (1 : ℝ)) (p.1, ρ * p.1 + s * p.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      Integrable.of_bound
        ((measurable_const.indicator hS).comp (by fun_prop)).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) _ |>.trans (by norm_num))
    have hint2 : Integrable (fun p : ℝ × ℝ ↦
        S.indicator (fun _ ↦ (1 : ℝ)) p * bivariateStdGaussianPDF p.1 p.2 ρ) := by
      refine (integrable_bivariateStdGaussianPDF ρ).mono'
        ((measurable_const.indicator hS).mul
          (measurable_bivariateStdGaussianPDF ρ)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bivariateStdGaussianPDF_nonneg p.1 p.2 ρ)]
      exact mul_le_of_le_one_left (bivariateStdGaussianPDF_nonneg p.1 p.2 ρ)
        (by by_cases hp : p ∈ S <;> simp [hp])
    have hprod2 : (∫ p : ℝ × ℝ,
        S.indicator (fun _ ↦ (1 : ℝ)) p * bivariateStdGaussianPDF p.1 p.2 ρ) =
        ∫ u : ℝ, ∫ v : ℝ,
          S.indicator (fun _ ↦ (1 : ℝ)) (u, v) * bivariateStdGaussianPDF u v ρ := by
      rw [Measure.volume_eq_prod]
      exact integral_prod _ hint2
    rw [integral_prod _ hint1, hprod2]
    have hv0 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
    rw [integral_gaussianReal_eq_integral_smul hv0]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [integral_gaussianReal_eq_integral_smul hv0]
    simp_rw [smul_eq_mul]
    have hsub : (∫ v : ℝ, gaussianPDFReal 0 1 v *
          S.indicator (fun _ ↦ (1 : ℝ)) (u, ρ * u + s * v)) =
        s⁻¹ * ∫ y : ℝ, gaussianPDFReal 0 1 ((y - ρ * u) / s) *
          S.indicator (fun _ ↦ (1 : ℝ)) (u, y) := by
      let g : ℝ → ℝ := fun t ↦ gaussianPDFReal 0 1 ((t - ρ * u) / s) *
        S.indicator (fun _ ↦ (1 : ℝ)) (u, t)
      have hscale := Measure.integral_comp_mul_left (fun w ↦ g (ρ * u + w)) s
      rw [abs_of_pos (inv_pos.mpr hs_pos), smul_eq_mul,
        integral_add_left_eq_self (μ := volume) g (ρ * u)] at hscale
      rw [← hscale]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      have harg : (ρ * u + s * v - ρ * u) / s = v := by
        field_simp [hs_pos.ne']
        ring
      simp only [g, harg]
    rw [hsub, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [bivariateStdGaussianPDF_eq_std_conditional_mul u y hρ]
    change gaussianPDFReal 0 1 u * (s⁻¹ * (gaussianPDFReal 0 1 ((y - ρ * u) / s) *
      S.indicator (fun _ ↦ (1 : ℝ)) (u, y))) =
      S.indicator (fun _ ↦ (1 : ℝ)) (u, y) *
        (gaussianPDFReal 0 1 u * (gaussianPDFReal 0 1 ((y - ρ * u) / s) / s))
    ring
  rw [hdens_int]
  have hnonneg2 : 0 ≤ᵐ[volume] fun p : ℝ × ℝ ↦
      S.indicator (fun _ ↦ (1 : ℝ)) p * bivariateStdGaussianPDF p.1 p.2 ρ :=
    ae_of_all _ fun p ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) p)
      (bivariateStdGaussianPDF_nonneg p.1 p.2 ρ)
  have hint2 : Integrable (fun p : ℝ × ℝ ↦
      S.indicator (fun _ ↦ (1 : ℝ)) p * bivariateStdGaussianPDF p.1 p.2 ρ) :=
    (integrable_bivariateStdGaussianPDF ρ).mono'
      ((measurable_const.indicator hS).mul
        (measurable_bivariateStdGaussianPDF ρ)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bivariateStdGaussianPDF_nonneg p.1 p.2 ρ)]
        exact mul_le_of_le_one_left (bivariateStdGaussianPDF_nonneg p.1 p.2 ρ)
          (by by_cases hp : p ∈ S <;> simp [hp]))
  rw [ofReal_integral_eq_lintegral_ofReal hint2 hnonneg2, ← lintegral_indicator hS]
  refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_)
  by_cases hp : p ∈ S
  · simp [hp]
  · simp [hp]

/-- Swapping coordinates preserves `bivariateStdNormal ρ`. -/
theorem bivariateStdGaussian_map_swap (ρ : ℝ) :
    (bivariateStdNormal ρ).map Prod.swap = bivariateStdNormal ρ := by
  by_cases hρ : |ρ| ≤ 1
  · let L : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    have hL : L * corrMatrix ρ * L.transpose = corrMatrix ρ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [L, corrMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    have hmap : (multivariateGaussian 0 (corrMatrix ρ)).map (fun x ↦ L.toEuclideanLin x + 0) =
        multivariateGaussian 0 (corrMatrix ρ) := by
      rw [map_affine_multivariateGaussian _ (posSemidef_corrMatrix_iff.mpr hρ) L 0, hL,
        map_zero, add_zero]
    rw [bivariateStdNormal_def, Measure.map_map measurable_swap (by fun_prop)]
    have hcomp : (Prod.swap ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) =
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) ∘ (fun x ↦ L.toEuclideanLin x + 0) := by
      ext z <;> simp [L, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap]
  · have hnsd : ¬ (corrMatrix ρ).PosSemidef := fun h ↦ hρ (posSemidef_corrMatrix_iff.mp h)
    rw [bivariateStdNormal_def, multivariateGaussian_of_not_posSemidef 0 hnsd,
      Measure.map_dirac' (by fun_prop), Measure.map_dirac' measurable_swap]
    simp

/-- Negating both coordinates preserves `bivariateStdNormal ρ`. -/
theorem bivariateStdGaussian_map_neg (ρ : ℝ) :
    (bivariateStdNormal ρ).map (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) = bivariateStdNormal ρ := by
  by_cases hρ : |ρ| ≤ 1
  · have hmap := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (posSemidef_corrMatrix_iff.mpr hρ) 0 (-1 : ℝ)
    simp only [smul_zero, add_zero, neg_one_sq, one_smul] at hmap
    rw [bivariateStdNormal_def, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun p : ℝ × ℝ ↦ (-p.1, -p.2)) ∘
        fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) =
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) ∘
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)) + (-1 : ℝ) • z) := by
      ext z <;> simp
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap]
  · have hnsd : ¬ (corrMatrix ρ).PosSemidef := fun h ↦ hρ (posSemidef_corrMatrix_iff.mp h)
    rw [bivariateStdNormal_def, multivariateGaussian_of_not_posSemidef 0 hnsd,
      Measure.map_dirac' (by fun_prop), Measure.map_dirac' (by fun_prop)]
    simp

/-- The standard bivariate normal cumulative distribution function `Φ₂(x, y; ρ)`. -/
def bivariateStdGaussianCDF (x y ρ : ℝ) : ℝ :=
  (bivariateStdNormal ρ).real (Iic x ×ˢ Iic y)

/-- Definitional unfolding of `bivariateStdGaussianCDF`. -/
theorem bivariateStdGaussianCDF_def (x y ρ : ℝ) :
    bivariateStdGaussianCDF x y ρ = (bivariateStdNormal ρ).real (Iic x ×ˢ Iic y) := rfl

/-- `bivariateStdGaussianCDF` is nonnegative. -/
theorem bivariateStdGaussianCDF_nonneg (x y ρ : ℝ) : 0 ≤ bivariateStdGaussianCDF x y ρ :=
  measureReal_nonneg

/-- `bivariateStdGaussianCDF` is at most `1`. -/
theorem bivariateStdGaussianCDF_le_one (x y ρ : ℝ) : bivariateStdGaussianCDF x y ρ ≤ 1 :=
  measureReal_le_one

/-- Symmetry of `bivariateStdGaussianCDF` in its first two arguments. -/
theorem bivariateStdGaussianCDF_symm (x y ρ : ℝ) :
    bivariateStdGaussianCDF x y ρ = bivariateStdGaussianCDF y x ρ := by
  rw [bivariateStdGaussianCDF_def, bivariateStdGaussianCDF_def]
  conv_lhs =>
    rw [← bivariateStdGaussian_map_swap ρ,
      map_measureReal_apply measurable_swap (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : (Prod.swap ⁻¹' (Iic x ×ˢ Iic y) : Set (ℝ × ℝ)) = Iic y ×ˢ Iic x := by
    ext ⟨u, v⟩
    simp only [mem_preimage, Prod.swap_prod_mk, mem_prod, mem_Iic, and_comm]
  rw [hpre]

/-- Tail orthant probability `P(Z₁ ≥ x, Z₂ ≥ y) = Φ₂(-x, -y; ρ)` for `bivariateStdNormal ρ`. -/
theorem bivariateStdGaussianCDF_eq_measureReal_Ici (x y ρ : ℝ) :
    bivariateStdGaussianCDF (-x) (-y) ρ = (bivariateStdNormal ρ).real (Ici x ×ˢ Ici y) := by
  rw [bivariateStdGaussianCDF_def]
  conv_lhs =>
    rw [← bivariateStdGaussian_map_neg ρ,
      map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : ((fun p : ℝ × ℝ ↦ (-p.1, -p.2)) ⁻¹' (Iic (-x) ×ˢ Iic (-y)) : Set (ℝ × ℝ)) =
      Ici x ×ˢ Ici y := by
    ext ⟨u, v⟩
    simp only [mem_preimage, mem_prod, mem_Iic, mem_Ici, neg_le_neg_iff]
  rw [hpre]

/-- Strict upper orthant probability `P(Z₁ > x, Z₂ > y) = Φ₂(-x, -y; ρ)` when `|ρ| ≤ 1`. -/
theorem bivariateStdGaussianCDF_eq_measureReal_Ioi (x y : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivariateStdGaussianCDF (-x) (-y) ρ = (bivariateStdNormal ρ).real (Ioi x ×ˢ Ioi y) := by
  rw [bivariateStdGaussianCDF_eq_measureReal_Ici]
  have h1 : (bivariateStdNormal ρ).map Prod.fst = gaussianReal 0 1 := by
    rw [bivariateStdGaussian_eq_map_prod_gaussianReal hρ,
      Measure.map_map measurable_fst (by fun_prop)]
    simp [Function.comp_def]
  have h2 : (bivariateStdNormal ρ).map Prod.snd = gaussianReal 0 1 := by
    rw [← bivariateStdGaussian_map_swap ρ, Measure.map_map measurable_snd measurable_swap]
    simpa [Function.comp_def] using h1
  have hnull1 : (bivariateStdNormal ρ) ({x} ×ˢ univ) = 0 := by
    have h := gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton (a := x))
    rw [← h1, Measure.map_apply measurable_fst (measurableSet_singleton x)] at h
    have hpre : (Prod.fst ⁻¹' {x} : Set (ℝ × ℝ)) = {x} ×ˢ univ := by
      ext ⟨u, v⟩
      simp
    rwa [hpre] at h
  have hnull2 : (bivariateStdNormal ρ) (univ ×ˢ {y}) = 0 := by
    have h := gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton (a := y))
    rw [← h2, Measure.map_apply measurable_snd (measurableSet_singleton y)] at h
    have hpre : (Prod.snd ⁻¹' {y} : Set (ℝ × ℝ)) = univ ×ˢ {y} := by
      ext ⟨u, v⟩
      simp
    rwa [hpre] at h
  have hsub : (Ici x ×ˢ Ici y : Set (ℝ × ℝ)) \ (Ioi x ×ˢ Ioi y) ⊆
      ({x} ×ˢ univ) ∪ (univ ×ˢ {y}) := by
    rintro ⟨u, v⟩ ⟨⟨hux, hvy⟩, huv⟩
    by_cases hux' : u = x
    · exact Or.inl ⟨hux', trivial⟩
    · refine Or.inr ⟨trivial, ?_⟩
      by_contra hvy'
      exact huv ⟨lt_of_le_of_ne hux (Ne.symm hux'), lt_of_le_of_ne hvy (Ne.symm hvy')⟩
  have hdiff0 : (bivariateStdNormal ρ) ((Ici x ×ˢ Ici y : Set (ℝ × ℝ)) \ (Ioi x ×ˢ Ioi y)) = 0 :=
    measure_mono_null hsub (measure_union_null hnull1 hnull2)
  have heq : (Ici x ×ˢ Ici y : Set (ℝ × ℝ)) =ᵐ[bivariateStdNormal ρ] (Ioi x ×ˢ Ioi y) := by
    rw [ae_eq_set]
    exact ⟨hdiff0, measure_mono_null
      (sdiff_eq_empty.mpr (prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self)).subset measure_empty⟩
  exact measureReal_congr heq

/-- Iterated Gaussian integral representation of `bivariateStdGaussianCDF` for `|ρ| < 1`:
`Φ₂(x, y; ρ) = ∫ u in Iic x, φ(u) * Φ((y - ρ * u) / √(1 - ρ ^ 2))`. -/
theorem bivariateStdGaussianCDF_eq_integral_cdf (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateStdGaussianCDF x y ρ =
      ∫ u in Iic x, gaussianPDFReal 0 1 u *
        cdf (gaussianReal 0 1) ((y - ρ * u) / √(1 - ρ ^ 2)) := by
  have hs2 : 0 < 1 - ρ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  let s : ℝ := √(1 - ρ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs2
  rw [bivariateStdGaussianCDF_def, bivariateStdGaussian_eq_map_prod_gaussianReal hρ.le,
    map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic)]
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ x ∧ ρ * p.1 + s * p.2 ≤ y then 1 else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ρ * p.1 + s * p.2)
        measurable_const)
  have hF_int : Integrable F ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      dsimp [F]; split_ifs <;> norm_num)
  have hmeas_eq : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      ((fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + s * p.2)) ⁻¹' (Iic x ×ˢ Iic y)) =
      ∫ p : ℝ × ℝ, F p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [← integral_indicator_one ((measurableSet_Iic.prod measurableSet_Iic).preimage
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + s * p.2)))]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p.1 ≤ x ∧ ρ * p.1 + s * p.2 ≤ y
    · simp [F, hp]
    · simp [F, hp]
  rw [hmeas_eq, integral_prod F hF_int]
  have hint_outer : Integrable (fun u : ℝ ↦
      gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((y - ρ * u) / s)) := by
    refine (integrable_gaussianPDFReal 0 1).mono' ?_ (ae_of_all _ fun u ↦ ?_)
    · exact ((measurable_gaussianPDFReal 0 1).mul
        ((monotone_cdf _).measurable.comp (by fun_prop))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u),
        abs_of_nonneg (cdf_nonneg _ _)]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 u) (cdf_le_one _ _)
  rw [← integral_indicator measurableSet_Iic, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  by_cases hu : u ≤ x
  · have hu' : u ∈ Iic x := hu
    rw [indicator_of_mem hu']
    have hinner : (∫ v : ℝ, F (u, v) ∂gaussianReal 0 1) =
        cdf (gaussianReal 0 1) ((y - ρ * u) / s) := by
      rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      have hiff : ρ * u + s * v ≤ y ↔ v ≤ (y - ρ * u) / s := by
        rw [le_div_iff₀' hs_pos]
        constructor <;> intro h <;> linarith
      by_cases hv : v ≤ (y - ρ * u) / s
      · have hv1 : ρ * u + s * v ≤ y := hiff.mpr hv
        simp [F, hu, hv1, hv]
      · have hv1 : ¬ (ρ * u + s * v ≤ y) := fun h ↦ hv (hiff.mp h)
        simp [F, hu, hv1, hv]
    rw [hinner]
  · have hu' : u ∉ Iic x := hu
    rw [indicator_of_notMem hu']
    have hzero : (fun v : ℝ ↦ F (u, v)) = 0 := by
      ext v
      simp [F, hu]
    rw [hzero]
    simp

/-- Double Lebesgue integral representation of `bivariateStdGaussianCDF` for `|ρ| < 1`. -/
theorem bivariateStdGaussianCDF_eq_double_integral (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateStdGaussianCDF x y ρ =
      ∫ u in Iic x, ∫ v in Iic y, bivariateStdGaussianPDF u v ρ := by
  have hs2 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  let vρ : ℝ≥0 := ⟨1 - ρ ^ 2, hs2.le⟩
  have hvρ : vρ ≠ 0 := NNReal.coe_ne_zero.mp hs2.ne'
  have hsub : ∀ u v : ℝ, gaussianPDFReal (ρ * u)
      ⟨1 - ρ ^ 2, (one_sub_sq_pos_of_abs_lt_one hρ).le⟩ v =
      gaussianPDFReal (ρ * u) vρ v := fun _ _ ↦ rfl
  rw [bivariateStdGaussianCDF_eq_integral_cdf x y hρ]
  refine setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
  simp_rw [bivariateStdGaussianPDF_eq_conditional_mul u _ hρ, hsub]
  rw [integral_const_mul, integral_Iic_gaussianPDFReal (ρ * u) hvρ y,
    ← cdf_gaussianReal_eq (ρ * u) hvρ y, cdf_gaussianReal_eq_cdf_zero_one (ρ * u) hvρ y]
  simp only [vρ]
  rfl

/-- For `|ρ| < 1`, `bivariateStdGaussianCDF x y ρ` is strictly positive for all `x, y : ℝ`. -/
theorem bivariateStdGaussianCDF_pos (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    0 < bivariateStdGaussianCDF x y ρ := by
  have hs2 : 0 < 1 - ρ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  let g : ℝ → ℝ := fun u ↦
    gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((y - ρ * u) / √(1 - ρ ^ 2))
  have hg_nonneg : ∀ u, 0 ≤ g u := fun u ↦
    mul_nonneg (gaussianPDFReal_nonneg 0 1 u) (cdf_nonneg _ _)
  have hg_pos : 0 < g x :=
    mul_pos (gaussianPDFReal_pos 0 1 x one_ne_zero) (cdf_gaussianReal_pos 0 one_ne_zero _)
  have hg_cont : Continuous g := by
    have hpdf : Continuous (gaussianPDFReal 0 1) := by
      rw [funext gaussianPDFReal_zero_one]
      fun_prop
    have hcdf : Continuous (cdf (gaussianReal 0 1)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).continuousAt
    exact hpdf.mul (hcdf.comp (by fun_prop))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g x / 2) (by linarith)
  let a : ℝ := max (x - 1) (x - δ / 2)
  have hax : a < x := max_lt (by linarith) (by linarith)
  have ha_ge : x - δ / 2 ≤ a := le_max_right _ _
  have hsub : Ioo a x ⊆ Iic x := fun _ h ↦ h.2.le
  have hg_int : IntegrableOn g (Iic x) := by
    refine ((integrable_gaussianPDFReal 0 1).mono' ?_ (ae_of_all _ fun u ↦ ?_)).integrableOn
    · exact hg_cont.measurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg u)]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 u) (cdf_le_one _ _)
  have hle : ∫ u in Ioo a x, g u ≤ ∫ u in Iic x, g u :=
    setIntegral_mono_set hg_int (ae_of_all _ hg_nonneg) (Filter.Eventually.of_forall hsub)
  have hlow : (x - a) * (g x / 2) ≤ ∫ u in Ioo a x, g u := by
    have hconst : ∫ _ in Ioo a x, (g x / 2 : ℝ) = (x - a) * (g x / 2) := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hax.le, smul_eq_mul]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hg_int.mono_set hsub) measurableSet_Ioo fun u hu ↦ ?_
    have hdist : dist u x < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2, ha_ge]
    have hgx := hδ hdist
    rw [Real.dist_eq, abs_lt] at hgx
    linarith
  have hpos_prod : 0 < (x - a) * (g x / 2) := mul_pos (by linarith) (by linarith)
  rw [bivariateStdGaussianCDF_eq_integral_cdf x y hρ]
  linarith

/-- At zero correlation, `Φ₂(x, y; 0) = Φ(x) * Φ(y)`. -/
@[simp]
theorem bivariateStdGaussianCDF_zero (x y : ℝ) :
    bivariateStdGaussianCDF x y 0 = cdf (gaussianReal 0 1) x * cdf (gaussianReal 0 1) y := by
  have h0 : |(0 : ℝ)| < 1 := by norm_num
  rw [bivariateStdGaussianCDF_eq_integral_cdf x y h0]
  simp only [zero_mul, sub_zero, sq, Real.sqrt_one, div_one]
  rw [integral_mul_const, integral_Iic_gaussianPDFReal 0 one_ne_zero x,
    ← cdf_gaussianReal_eq 0 one_ne_zero x]

end BivariateMeasureAndCDF

end ProbabilityTheory
