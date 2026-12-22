module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Mahalanobis Quadratic Forms, Classical Test Statistics, and Exact Chi-Squared Laws

This module defines the Euclidean quadratic forms and classical quadratic test statistics for
regular finite-dimensional parametric models, together with exact whitening and central/noncentral
chi-squared pushforward laws of Gaussian Mahalanobis forms:

1. **Quadratic forms and test statistics**: `matrixQuadForm`, `mahalanobisForm`, `waldStat`,
   `raoScoreStat`, `wilksLRStat`, and `compositeWaldStat` with definitional and `@[simp, grind =]`
   evaluation lemmas.
2. **Exact Gaussian whitening and chi-squared laws**: positive definiteness and symmetry of
   `(CFC.sqrt S)⁻¹`, `mahalanobisForm S x = ‖(CFC.sqrt S)⁻¹ x‖ ^ 2`, strict definiteness, whitening
   to `multivariateGaussian _ 1`, and pushforward/`HasLaw` identifications with
   `TauCeti.Probability.noncentralChiSquaredMeasure` and `TauCeti.Probability.chiSquaredMeasure`.

## Main declarations

* `ProbabilityTheory.matrixQuadForm`, `ProbabilityTheory.mahalanobisForm`,
  `ProbabilityTheory.waldStat`, `ProbabilityTheory.raoScoreStat`,
  `ProbabilityTheory.wilksLRStat`, `ProbabilityTheory.compositeWaldStat`.
* `ProbabilityTheory.posDef_inv_cfcSqrt`, `ProbabilityTheory.isSymm_inv_cfcSqrt`,
  `ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt`,
  `ProbabilityTheory.mahalanobisForm_nonneg`, `ProbabilityTheory.mahalanobisForm_eq_zero_iff`,
  `ProbabilityTheory.mahalanobisForm_pos_of_ne_zero`.
* `ProbabilityTheory.map_inv_cfcSqrt_multivariateGaussian`,
  `ProbabilityTheory.hasLaw_inv_cfcSqrt_multivariateGaussian`,
  `ProbabilityTheory.map_mahalanobisForm_multivariateGaussian`,
  `ProbabilityTheory.hasLaw_mahalanobisForm_multivariateGaussian`,
  `ProbabilityTheory.map_mahalanobisForm_multivariateGaussian_zero`,
  `ProbabilityTheory.hasLaw_mahalanobisForm_multivariateGaussian_zero`.

## References

* Anthony C. Davison, Nancy Reid, *The Tangent Exponential Model*, arXiv:2106.10496 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability WithLp
open scoped MatrixOrder NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Mahalanobis Quadratic Forms and the Wald, Rao Score, and Wilks Statistics -/

section QuadFormsAndBasicStats

variable {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀]

/-- The Euclidean quadratic form `Q_A(x) = ⟪x, A x⟫` of `A : Matrix I₀ I₀ ℝ`. -/
def matrixQuadForm (A : Matrix I₀ I₀ ℝ) (x : EuclideanSpace ℝ I₀) : ℝ := ⟪x, A.toEuclideanLin x⟫

/-- Unfolding lemma for `matrixQuadForm`. -/
theorem matrixQuadForm_def (A : Matrix I₀ I₀ ℝ) (x : EuclideanSpace ℝ I₀) :
    matrixQuadForm A x = ⟪x, A.toEuclideanLin x⟫ := by rfl

/-- Evaluating a matrix quadratic form at the zero vector yields `0`. -/
@[simp, grind =]
theorem matrixQuadForm_zero_right (A : Matrix I₀ I₀ ℝ) : matrixQuadForm A 0 = 0 := by
  simp [matrixQuadForm]

/-- The quadratic form of the zero matrix vanishes identically. -/
@[simp, grind =] theorem matrixQuadForm_zero_left (x : EuclideanSpace ℝ I₀) :
    matrixQuadForm (0 : Matrix I₀ I₀ ℝ) x = 0 := by simp [matrixQuadForm]

/-- The quadratic form of the identity matrix equals the squared Euclidean norm `‖x‖ ^ 2`. -/
@[simp, grind =] theorem matrixQuadForm_one (x : EuclideanSpace ℝ I₀) :
    matrixQuadForm (1 : Matrix I₀ I₀ ℝ) x = ‖x‖ ^ 2 := by simp [matrixQuadForm]

/-- A matrix quadratic form is even: `matrixQuadForm A (-x) = matrixQuadForm A x`. -/
@[simp, grind =] theorem matrixQuadForm_neg (A : Matrix I₀ I₀ ℝ) (x : EuclideanSpace ℝ I₀) :
    matrixQuadForm A (-x) = matrixQuadForm A x := by simp [matrixQuadForm]

/-- Scalar homogeneity of degree $2$ for `matrixQuadForm`. -/
@[simp, grind =]
theorem matrixQuadForm_smul (A : Matrix I₀ I₀ ℝ) (c : ℝ) (x : EuclideanSpace ℝ I₀) :
    matrixQuadForm A (c • x) = c ^ 2 * matrixQuadForm A x := by
  rw [matrixQuadForm, map_smul, real_inner_smul_left, real_inner_smul_right, ← matrixQuadForm]; ring

/-- Transposing the matrix leaves `matrixQuadForm` unchanged. -/
@[simp, grind =] theorem matrixQuadForm_transpose (A : Matrix I₀ I₀ ℝ) (x : EuclideanSpace ℝ I₀) :
    matrixQuadForm A.transpose x = matrixQuadForm A x := by
  rw [matrixQuadForm, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    real_inner_comm, matrixQuadForm]

/-- For a positive semidefinite matrix `A`, `0 ≤ ⟪x, A.toEuclideanLin x⟫`. -/
theorem inner_toEuclideanLin_nonneg_of_posSemidef {A : Matrix I₀ I₀ ℝ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℝ I₀) : 0 ≤ ⟪x, A.toEuclideanLin x⟫ := by
  have heq : ⟪x, A.toEuclideanLin x⟫ = x.ofLp ⬝ᵥ A.mulVec x.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm]
  exact heq ▸ hA.dotProduct_mulVec_nonneg x.ofLp

/-- For a positive semidefinite matrix `A`, `0 ≤ matrixQuadForm A x`. -/
theorem matrixQuadForm_nonneg_of_posSemidef {A : Matrix I₀ I₀ ℝ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℝ I₀) : 0 ≤ matrixQuadForm A x :=
  inner_toEuclideanLin_nonneg_of_posSemidef hA x

/-- The Mahalanobis quadratic form `⟪x, S⁻¹ x⟫` associated with `S : Matrix I₀ I₀ ℝ`. -/
def mahalanobisForm (S : Matrix I₀ I₀ ℝ) (x : EuclideanSpace ℝ I₀) : ℝ := ⟪x, S⁻¹.toEuclideanLin x⟫

/-- Unfolding lemma for `mahalanobisForm`. -/
theorem mahalanobisForm_def (S : Matrix I₀ I₀ ℝ) (x : EuclideanSpace ℝ I₀) :
    mahalanobisForm S x = ⟪x, S⁻¹.toEuclideanLin x⟫ := by rfl

/-- Expresses `mahalanobisForm S x` as `matrixQuadForm S⁻¹ x`. -/
theorem mahalanobisForm_eq_matrixQuadForm_inv (S : Matrix I₀ I₀ ℝ) (x : EuclideanSpace ℝ I₀) :
    mahalanobisForm S x = matrixQuadForm S⁻¹ x := by rfl

/-- Evaluating `mahalanobisForm` at the zero vector yields `0`. -/
@[simp, grind =] theorem mahalanobisForm_zero (S : Matrix I₀ I₀ ℝ) : mahalanobisForm S 0 = 0 := by
  simp [mahalanobisForm]

/-- The Mahalanobis form of the identity matrix equals the squared Euclidean norm `‖x‖ ^ 2`. -/
@[simp, grind =] theorem mahalanobisForm_one (x : EuclideanSpace ℝ I₀) :
    mahalanobisForm (1 : Matrix I₀ I₀ ℝ) x = ‖x‖ ^ 2 := by simp [mahalanobisForm]

/-- The Mahalanobis form is even: `mahalanobisForm S (-x) = mahalanobisForm S x`. -/
@[simp, grind =] theorem mahalanobisForm_neg (S : Matrix I₀ I₀ ℝ) (x : EuclideanSpace ℝ I₀) :
    mahalanobisForm S (-x) = mahalanobisForm S x := by simp [mahalanobisForm]

/-- Scalar homogeneity of degree $2$ for `mahalanobisForm`. -/
@[simp, grind =]
theorem mahalanobisForm_smul (S : Matrix I₀ I₀ ℝ) (c : ℝ) (x : EuclideanSpace ℝ I₀) :
    mahalanobisForm S (c • x) = c ^ 2 * mahalanobisForm S x := by
  rw [mahalanobisForm_eq_matrixQuadForm_inv, matrixQuadForm_smul,
    ← mahalanobisForm_eq_matrixQuadForm_inv]

/-- The **Wald statistic** `⟪r • (θ_hat ω - θ₀), I_hat ω (r • (θ_hat ω - θ₀))⟫`. -/
def waldStat (r : ℝ) (θ₀ : EuclideanSpace ℝ I₀) (θ_hat : Ω → EuclideanSpace ℝ I₀)
    (I_hat : Ω → Matrix I₀ I₀ ℝ) (ω : Ω) : ℝ :=
  ⟪r • (θ_hat ω - θ₀), (I_hat ω).toEuclideanLin (r • (θ_hat ω - θ₀))⟫

/-- Unfolding lemma for `waldStat`. -/
theorem waldStat_def (r : ℝ) (θ₀ : EuclideanSpace ℝ I₀) (θ_hat : Ω → EuclideanSpace ℝ I₀)
    (I_hat : Ω → Matrix I₀ I₀ ℝ) : waldStat r θ₀ θ_hat I_hat =
      fun ω ↦ ⟪r • (θ_hat ω - θ₀), (I_hat ω).toEuclideanLin (r • (θ_hat ω - θ₀))⟫ := by rfl

/-- Pointwise evaluation of `waldStat`. -/
@[simp, grind =]
theorem waldStat_apply (r : ℝ) (θ₀ : EuclideanSpace ℝ I₀) (θ_hat : Ω → EuclideanSpace ℝ I₀)
    (I_hat : Ω → Matrix I₀ I₀ ℝ) (ω : Ω) : waldStat r θ₀ θ_hat I_hat ω =
      ⟪r • (θ_hat ω - θ₀), (I_hat ω).toEuclideanLin (r • (θ_hat ω - θ₀))⟫ := by rfl

/-- Expresses `waldStat` as `matrixQuadForm (I_hat ω) (r • (θ_hat ω - θ₀))`. -/
theorem waldStat_eq_matrixQuadForm (r : ℝ) (θ₀ : EuclideanSpace ℝ I₀)
    (θ_hat : Ω → EuclideanSpace ℝ I₀) (I_hat : Ω → Matrix I₀ I₀ ℝ) (ω : Ω) :
    waldStat r θ₀ θ_hat I_hat ω = matrixQuadForm (I_hat ω) (r • (θ_hat ω - θ₀)) := by rfl

/-- At rate `r = 0`, `waldStat` evaluates to `0`. -/
theorem waldStat_zero_rate (θ₀ : EuclideanSpace ℝ I₀) (θ_hat : Ω → EuclideanSpace ℝ I₀)
    (I_hat : Ω → Matrix I₀ I₀ ℝ) (ω : Ω) : waldStat 0 θ₀ θ_hat I_hat ω = 0 := by simp [waldStat]

/-- When the estimator equals the null parameter `θ₀` identically, `waldStat` vanishes. -/
theorem waldStat_const_self (r : ℝ) (θ₀ : EuclideanSpace ℝ I₀) (I_hat : Ω → Matrix I₀ I₀ ℝ)
    (ω : Ω) : waldStat r θ₀ (fun _ ↦ θ₀) I_hat ω = 0 := by simp [waldStat]

/-- The **Rao score (Lagrange multiplier) statistic** `⟪Δ ω, (I_hat ω)⁻¹ (Δ ω)⟫`. -/
def raoScoreStat (Δ : Ω → EuclideanSpace ℝ I₀) (I_hat : Ω → Matrix I₀ I₀ ℝ) (ω : Ω) : ℝ :=
  ⟪Δ ω, (I_hat ω)⁻¹.toEuclideanLin (Δ ω)⟫

/-- Unfolding lemma for `raoScoreStat`. -/
theorem raoScoreStat_def (Δ : Ω → EuclideanSpace ℝ I₀) (I_hat : Ω → Matrix I₀ I₀ ℝ) :
    raoScoreStat Δ I_hat = fun ω ↦ ⟪Δ ω, (I_hat ω)⁻¹.toEuclideanLin (Δ ω)⟫ := by rfl

/-- Pointwise evaluation of `raoScoreStat`. -/
@[simp, grind =]
theorem raoScoreStat_apply (Δ : Ω → EuclideanSpace ℝ I₀) (I_hat : Ω → Matrix I₀ I₀ ℝ) (ω : Ω) :
    raoScoreStat Δ I_hat ω = ⟪Δ ω, (I_hat ω)⁻¹.toEuclideanLin (Δ ω)⟫ := by rfl

/-- Expresses `raoScoreStat` as `mahalanobisForm (I_hat ω) (Δ ω)`. -/
theorem raoScoreStat_eq_mahalanobisForm (Δ : Ω → EuclideanSpace ℝ I₀)
    (I_hat : Ω → Matrix I₀ I₀ ℝ) (ω : Ω) :
    raoScoreStat Δ I_hat ω = mahalanobisForm (I_hat ω) (Δ ω) := by rfl

/-- When the score vanishes identically, `raoScoreStat` evaluates to `0`. -/
theorem raoScoreStat_zero_score (I_hat : Ω → Matrix I₀ I₀ ℝ) (ω : Ω) :
    raoScoreStat (fun _ ↦ 0) I_hat ω = 0 := by simp [raoScoreStat]

end QuadFormsAndBasicStats

section WilksAndCompositeStats

variable {I₀ K₀ Ω : Type*}

/-- The **Wilks likelihood-ratio statistic** `2 * (ℓ ω (θ_hat ω) - ℓ ω θ₀)`. -/
def wilksLRStat (ℓ : Ω → EuclideanSpace ℝ I₀ → ℝ) (θ₀ : EuclideanSpace ℝ I₀)
    (θ_hat : Ω → EuclideanSpace ℝ I₀) (ω : Ω) : ℝ :=
  2 * (ℓ ω (θ_hat ω) - ℓ ω θ₀)

/-- Unfolding lemma for `wilksLRStat`. -/
theorem wilksLRStat_def (ℓ : Ω → EuclideanSpace ℝ I₀ → ℝ) (θ₀ : EuclideanSpace ℝ I₀)
    (θ_hat : Ω → EuclideanSpace ℝ I₀) :
    wilksLRStat ℓ θ₀ θ_hat = fun ω ↦ 2 * (ℓ ω (θ_hat ω) - ℓ ω θ₀) := by rfl

/-- Pointwise evaluation of `wilksLRStat`. -/
@[simp, grind =]
theorem wilksLRStat_apply (ℓ : Ω → EuclideanSpace ℝ I₀ → ℝ) (θ₀ : EuclideanSpace ℝ I₀)
    (θ_hat : Ω → EuclideanSpace ℝ I₀) (ω : Ω) :
    wilksLRStat ℓ θ₀ θ_hat ω = 2 * (ℓ ω (θ_hat ω) - ℓ ω θ₀) := by rfl

/-- When the estimator equals the null parameter `θ₀` identically, `wilksLRStat` vanishes. -/
theorem wilksLRStat_const_self (ℓ : Ω → EuclideanSpace ℝ I₀ → ℝ) (θ₀ : EuclideanSpace ℝ I₀)
    (ω : Ω) : wilksLRStat ℓ θ₀ (fun _ ↦ θ₀) ω = 0 := by simp [wilksLRStat]

section CompositeWald

variable [Fintype K₀] [DecidableEq K₀]

/-- The **composite constraint Wald statistic**
`⟪r • (ψ (θ_hat ω) - ψ θ₀), (V_hat ω)⁻¹ (r • (ψ (θ_hat ω) - ψ θ₀))⟫`. -/
def compositeWaldStat (r : ℝ) (ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀)
    (θ₀ : EuclideanSpace ℝ I₀) (θ_hat : Ω → EuclideanSpace ℝ I₀)
    (V_hat : Ω → Matrix K₀ K₀ ℝ) (ω : Ω) : ℝ :=
  ⟪r • (ψ (θ_hat ω) - ψ θ₀), (V_hat ω)⁻¹.toEuclideanLin (r • (ψ (θ_hat ω) - ψ θ₀))⟫

/-- Unfolding lemma for `compositeWaldStat`. -/
theorem compositeWaldStat_def (r : ℝ) (ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀)
    (θ₀ : EuclideanSpace ℝ I₀) (θ_hat : Ω → EuclideanSpace ℝ I₀) (V_hat : Ω → Matrix K₀ K₀ ℝ) :
    compositeWaldStat r ψ θ₀ θ_hat V_hat = fun ω ↦
      ⟪r • (ψ (θ_hat ω) - ψ θ₀), (V_hat ω)⁻¹.toEuclideanLin (r • (ψ (θ_hat ω) - ψ θ₀))⟫ := by rfl

/-- Pointwise evaluation of `compositeWaldStat`. -/
@[simp, grind =]
theorem compositeWaldStat_apply (r : ℝ) (ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀)
    (θ₀ : EuclideanSpace ℝ I₀) (θ_hat : Ω → EuclideanSpace ℝ I₀)
    (V_hat : Ω → Matrix K₀ K₀ ℝ) (ω : Ω) : compositeWaldStat r ψ θ₀ θ_hat V_hat ω =
      ⟪r • (ψ (θ_hat ω) - ψ θ₀), (V_hat ω)⁻¹.toEuclideanLin (r • (ψ (θ_hat ω) - ψ θ₀))⟫ := by rfl

/-- Expresses `compositeWaldStat` as `mahalanobisForm (V_hat ω) (r • (ψ (θ_hat ω) - ψ θ₀))`. -/
theorem compositeWaldStat_eq_mahalanobisForm (r : ℝ)
    (ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀) (θ₀ : EuclideanSpace ℝ I₀)
    (θ_hat : Ω → EuclideanSpace ℝ I₀) (V_hat : Ω → Matrix K₀ K₀ ℝ) (ω : Ω) :
    compositeWaldStat r ψ θ₀ θ_hat V_hat ω =
      mahalanobisForm (V_hat ω) (r • (ψ (θ_hat ω) - ψ θ₀)) := by rfl

/-- At rate `r = 0`, `compositeWaldStat` evaluates to `0`. -/
theorem compositeWaldStat_zero_rate (ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀)
    (θ₀ : EuclideanSpace ℝ I₀) (θ_hat : Ω → EuclideanSpace ℝ I₀)
    (V_hat : Ω → Matrix K₀ K₀ ℝ) (ω : Ω) :
    compositeWaldStat 0 ψ θ₀ θ_hat V_hat ω = 0 := by simp [compositeWaldStat]

/-- When the estimator equals the null parameter `θ₀` identically, `compositeWaldStat` vanishes. -/
theorem compositeWaldStat_const_self (r : ℝ) (ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀)
    (θ₀ : EuclideanSpace ℝ I₀) (V_hat : Ω → Matrix K₀ K₀ ℝ) (ω : Ω) :
    compositeWaldStat r ψ θ₀ (fun _ ↦ θ₀) V_hat ω = 0 := by simp [compositeWaldStat]

end CompositeWald

end WilksAndCompositeStats

/-! ### 2. Exact Central and Noncentral Chi-Squared Laws of Gaussian Mahalanobis Forms -/

section MahalanobisChiSquared

variable {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] {S : Matrix I₀ I₀ ℝ}

/-- For a real symmetric positive definite matrix `S`, `(CFC.sqrt S)⁻¹` is positive definite. -/
theorem posDef_inv_cfcSqrt (hS : S.PosDef) : ((CFC.sqrt S)⁻¹).PosDef := by
  have hpsd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  refine (hpsd.posDef_iff_det_ne_zero.mpr fun h ↦ ?_).inv
  have hp := hS.det_pos; rw [← hsq, Matrix.det_mul, h, mul_zero] at hp; exact lt_irrefl 0 hp

/-- For a real symmetric positive definite matrix `S`, `(CFC.sqrt S)⁻¹` is symmetric. -/
theorem isSymm_inv_cfcSqrt (hS : S.PosDef) : ((CFC.sqrt S)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_inv_cfcSqrt hS).isHermitian.eq

private lemma inv_cfcSqrt_mul_self (hS : S.PosDef) : (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
  conv_rhs => rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]; rw [Matrix.mul_inv_rev]

private lemma inv_cfcSqrt_mul_self_mul_transpose (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * S * ((CFC.sqrt S)⁻¹).transpose = 1 := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hS.det_pos; rw [← hsq, Matrix.det_mul, h, mul_zero] at hp; exact lt_irrefl 0 hp
  calc
    (CFC.sqrt S)⁻¹ * S * ((CFC.sqrt S)⁻¹).transpose
        = (CFC.sqrt S)⁻¹ * (CFC.sqrt S * CFC.sqrt S) * (CFC.sqrt S)⁻¹ := by
          rw [(isSymm_inv_cfcSqrt hS).eq, hsq]
    _ = ((CFC.sqrt S)⁻¹ * CFC.sqrt S) * (CFC.sqrt S * (CFC.sqrt S)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- **Whitened norm-square representation of the Mahalanobis form**: for positive definite `S`,
`mahalanobisForm S x = ‖(CFC.sqrt S)⁻¹ x‖ ^ 2`. -/
theorem mahalanobisForm_eq_norm_sq_inv_cfcSqrt (hS : S.PosDef) (x : EuclideanSpace ℝ I₀) :
    mahalanobisForm S x = ‖((CFC.sqrt S)⁻¹).toEuclideanLin x‖ ^ 2 := by
  rw [mahalanobisForm_def, ← real_inner_self_eq_norm_sq]
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ)
    ((CFC.sqrt S)⁻¹) (1 : Matrix I₀ I₀ ℝ) x
  have h1 (y : EuclideanSpace ℝ I₀) : (1 : Matrix I₀ I₀ ℝ).toEuclideanLin y = y := by simp
  simpa only [h1, Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_inv_cfcSqrt hS).eq,
    Matrix.mul_one, inv_cfcSqrt_mul_self hS] using h.symm

/-- For positive definite `S`, the Mahalanobis quadratic form is nonnegative everywhere. -/
theorem mahalanobisForm_nonneg (hS : S.PosDef) (x : EuclideanSpace ℝ I₀) :
    0 ≤ mahalanobisForm S x := mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS x ▸ sq_nonneg _

/-- For positive definite `S`, `mahalanobisForm S x = 0` holds if and only if `x = 0`. -/
@[simp, grind =]
theorem mahalanobisForm_eq_zero_iff (hS : S.PosDef) (x : EuclideanSpace ℝ I₀) :
    mahalanobisForm S x = 0 ↔ x = 0 := by
  rw [mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS, sq_eq_zero_iff, norm_eq_zero]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hS.det_pos; rw [← hsq, Matrix.det_mul, h, mul_zero] at hp; exact lt_irrefl 0 hp
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, WithLp.toLp_ofLp, map_zero] using
    congrArg (CFC.sqrt S).toEuclideanLin hx

/-- For positive definite `S` and `x ≠ 0`, `0 < mahalanobisForm S x`. -/
theorem mahalanobisForm_pos_of_ne_zero (hS : S.PosDef) {x : EuclideanSpace ℝ I₀} (hx : x ≠ 0) :
    0 < mahalanobisForm S x :=
  lt_of_le_of_ne (mahalanobisForm_nonneg hS x)
    (Ne.symm ((mahalanobisForm_eq_zero_iff hS x).not.mpr hx))

/-- **Gaussian whitening pushforward**: pushing `multivariateGaussian m S` (`S.PosDef`) forward
along `x ↦ (CFC.sqrt S)⁻¹ x` yields `multivariateGaussian ((CFC.sqrt S)⁻¹ m) 1`. -/
theorem map_inv_cfcSqrt_multivariateGaussian (hS : S.PosDef) (m : EuclideanSpace ℝ I₀) :
    (multivariateGaussian m S).map (fun x ↦ ((CFC.sqrt S)⁻¹).toEuclideanLin x) =
      multivariateGaussian (((CFC.sqrt S)⁻¹).toEuclideanLin m) (1 : Matrix I₀ I₀ ℝ) := by
  simpa only [add_zero, inv_cfcSqrt_mul_self_mul_transpose hS] using
    map_affine_multivariateGaussian m hS.posSemidef ((CFC.sqrt S)⁻¹) 0

/-- Random-vector `HasLaw` form of `ProbabilityTheory.map_inv_cfcSqrt_multivariateGaussian`. -/
theorem hasLaw_inv_cfcSqrt_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ I₀} {m : EuclideanSpace ℝ I₀} (hS : S.PosDef)
    (hX : HasLaw X (multivariateGaussian m S) P) :
    HasLaw (fun ω ↦ ((CFC.sqrt S)⁻¹).toEuclideanLin (X ω))
      (multivariateGaussian (((CFC.sqrt S)⁻¹).toEuclideanLin m) (1 : Matrix I₀ I₀ ℝ)) P :=
  (HasLaw.mk (by fun_prop) (map_inv_cfcSqrt_multivariateGaussian hS m)).fun_comp hX

/-- **Exact noncentral chi-squared law of a Gaussian Mahalanobis form**: pushing
`multivariateGaussian m S` (`S.PosDef`) forward along `mahalanobisForm S` yields
`noncentralChiSquaredMeasure (Fintype.card I₀) ⟨mahalanobisForm S m, mahalanobisForm_nonneg hS m⟩`.
-/
theorem map_mahalanobisForm_multivariateGaussian (hS : S.PosDef) (m : EuclideanSpace ℝ I₀) :
    (multivariateGaussian m S).map (mahalanobisForm S) =
      noncentralChiSquaredMeasure (Fintype.card I₀)
        (NNReal.mk (mahalanobisForm S m) (mahalanobisForm_nonneg hS m)) := by
  have hcomp : mahalanobisForm S = (fun y : EuclideanSpace ℝ I₀ ↦ ‖y‖ ^ 2) ∘
      (fun x ↦ ((CFC.sqrt S)⁻¹).toEuclideanLin x) :=
    funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)
  calc
    (multivariateGaussian m S).map (mahalanobisForm S)
        = ((multivariateGaussian m S).map (fun x ↦ ((CFC.sqrt S)⁻¹).toEuclideanLin x)).map
            (fun y : EuclideanSpace ℝ I₀ ↦ ‖y‖ ^ 2) := by
          rw [hcomp, Measure.map_map (by fun_prop) (by fun_prop)]
    _ = noncentralChiSquaredMeasure (Fintype.card I₀)
          (‖((CFC.sqrt S)⁻¹).toEuclideanLin m‖₊ ^ 2) := by
          rw [map_inv_cfcSqrt_multivariateGaussian hS m,
            map_norm_sq_multivariateGaussian_noncentral]
    _ = noncentralChiSquaredMeasure (Fintype.card I₀)
          (NNReal.mk (mahalanobisForm S m) (mahalanobisForm_nonneg hS m)) := by
          congr 1; apply NNReal.eq
          simpa only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_mk] using
            (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS m).symm

/-- Random-vector `HasLaw` form of `ProbabilityTheory.map_mahalanobisForm_multivariateGaussian`. -/
theorem hasLaw_mahalanobisForm_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ I₀} {m : EuclideanSpace ℝ I₀}
    (hS : S.PosDef) (hX : HasLaw X (multivariateGaussian m S) P) :
    HasLaw (fun ω ↦ mahalanobisForm S (X ω))
      (noncentralChiSquaredMeasure (Fintype.card I₀)
        (NNReal.mk (mahalanobisForm S m) (mahalanobisForm_nonneg hS m))) P := by
  have hmeas : Measurable (mahalanobisForm S) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]; fun_prop
  exact (HasLaw.mk hmeas.aemeasurable (map_mahalanobisForm_multivariateGaussian hS m)).fun_comp hX

/-- **Exact central chi-squared law of a centered Gaussian Mahalanobis form**: at `m = 0` with
`S.PosDef`, `(multivariateGaussian 0 S).map (mahalanobisForm S) = chiSquaredMeasure |I₀|`. -/
theorem map_mahalanobisForm_multivariateGaussian_zero (hS : S.PosDef) :
    (multivariateGaussian 0 S).map (mahalanobisForm S) =
      chiSquaredMeasure (Fintype.card I₀) := by
  rw [map_mahalanobisForm_multivariateGaussian hS 0]
  have h0 : NNReal.mk (mahalanobisForm S 0) (mahalanobisForm_nonneg hS 0) = 0 :=
    NNReal.eq (by simp)
  rw [h0, noncentralChiSquaredMeasure_zero_noncentrality]

/-- Random-vector `HasLaw` form of
`ProbabilityTheory.map_mahalanobisForm_multivariateGaussian_zero`. -/
theorem hasLaw_mahalanobisForm_multivariateGaussian_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ I₀} (hS : S.PosDef)
    (hX : HasLaw X (multivariateGaussian 0 S) P) :
    HasLaw (fun ω ↦ mahalanobisForm S (X ω)) (chiSquaredMeasure (Fintype.card I₀)) P := by
  have hmeas : Measurable (mahalanobisForm S) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]; fun_prop
  exact (HasLaw.mk hmeas.aemeasurable (map_mahalanobisForm_multivariateGaussian_zero hS)).fun_comp
    hX

end MahalanobisChiSquared

end ProbabilityTheory

end
