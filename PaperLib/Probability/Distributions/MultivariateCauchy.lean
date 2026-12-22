module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.MultivariateT.PDF

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.MultivariateT.Marginal
import TauCeti.Probability.Distributions.StudentT.Basic

/-!
# Multivariate Cauchy Distributions: Characteristic Functions, Convolutions, and Score Functions

The multivariate Cauchy distribution `ProbabilityTheory.multivariateCauchyMeasure m S` with location
`m : EuclideanSpace ℝ ι` and positive semidefinite scale matrix `S : Matrix ι ι ℝ` is the
`ν = 1` specialization of `TauCeti.Probability.multivariateTMeasure`. For positive definite `S`,
it admits the Lebesgue density `ProbabilityTheory.multivariateCauchyPDFReal m S`, proportional to
`(1 + ⟪x - m, S⁻¹ (x - m)⟫) ^ (-(d + 1) / 2)`.

This module establishes its foundational API, characteristic function
`θ ↦ exp (i ⟪θ, m⟫ - √⟪θ, S θ⟫)`, scaled-matrix measure convolution for common shape matrix `S`,
exact density convolution (both Lebesgue and expectation forms), exact log-density gradient (score)
function, and nontrivial positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ProbabilityTheory.multivariateCauchyMeasure`,
  `ProbabilityTheory.multivariateCauchyPDFReal`,
  `ProbabilityTheory.multivariateCauchyPDF`: definitions, `_def` equations, and `@[simp]` boundary
  and evaluation lemmas.
* `ProbabilityTheory.isProbabilityMeasure_multivariateCauchyMeasure`,
  `ProbabilityTheory.multivariateCauchyMeasure_eq_withDensity`,
  `ProbabilityTheory.lintegral_multivariateCauchyPDF_eq_one`,
  `ProbabilityTheory.integral_multivariateCauchyPDFReal_eq_one`,
  `ProbabilityTheory.integrable_multivariateCauchyPDFReal`,
  `ProbabilityTheory.continuous_multivariateCauchyPDFReal`,
  `ProbabilityTheory.multivariateCauchyPDFReal_le_at_loc`: measure-theoretic, integrability,
  continuity, and global upper bound properties.
* `ProbabilityTheory.charFun_multivariateCauchyMeasure`: characteristic function of
  `multivariateCauchyMeasure m S` for positive semidefinite `S`.
* `ProbabilityTheory.multivariateCauchyMeasure_conv`: measure convolution for nonnegative scalar
  multiples `c₁ ^ 2 • S` and `c₂ ^ 2 • S` of a common positive semidefinite matrix `S`.
* `ProbabilityTheory.integral_multivariateCauchyPDFReal_mul_sub` and
  `ProbabilityTheory.integral_multivariateCauchyPDFReal_sub_multivariateCauchyMeasure`: exact
  density convolution and expectation identities for positive definite `S` and `0 < c₁, c₂`.
* `ProbabilityTheory.hasGradientAt_log_multivariateCauchyPDFReal` and
  `ProbabilityTheory.hasGradientAt_log_multivariateCauchyPDFReal_zero_one`: exact log-density
  gradient (score function) and its centered unit-scale specialization.
* `ProbabilityTheory.multivariateCauchy_isotropic_witness_fin_two` and
  `ProbabilityTheory.not_exists_multivariateCauchyMeasure_conv_diagonal_fin_two`: positive
  isotropic convolution witness and negative non-convolution witness for anisotropic diagonal
  scales on `EuclideanSpace ℝ (Fin 2)`.

## References

* Zheyuan Hu, Zhongqiang Zhang, George Em Karniadakis, Kenji Kawaguchi, *Score-Based
  Physics-Informed Neural Networks for High-Dimensional Fokker-Planck Equations*,
  arXiv:2402.07465 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Convolution

namespace ProbabilityTheory

section Basic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The multivariate Cauchy law on `EuclideanSpace ℝ ι` with location `m` and scale matrix `S`,
defined as the `ν = 1` specialization of `TauCeti.Probability.multivariateTMeasure`. It is a
probability measure when `S` is positive semidefinite, and vanishes otherwise. -/
def multivariateCauchyMeasure (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  TauCeti.Probability.multivariateTMeasure m S 1

/-- The real-valued density of the multivariate Cauchy law with location `m` and scale `S`,
defined as `TauCeti.Probability.multivariateTPDFReal m S 1`. It vanishes when `S` is not positive
definite. -/
def multivariateCauchyPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateTPDFReal m S 1 x

/-- The `ℝ≥0∞`-valued density companion to `ProbabilityTheory.multivariateCauchyPDFReal`. -/
def multivariateCauchyPDF (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  TauCeti.Probability.multivariateTPDF m S 1 x

/-- Definitional equation for `multivariateCauchyMeasure`. -/
theorem multivariateCauchyMeasure_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateCauchyMeasure m S = TauCeti.Probability.multivariateTMeasure m S 1 := rfl

/-- Definitional equation for `multivariateCauchyPDFReal`. -/
theorem multivariateCauchyPDFReal_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    multivariateCauchyPDFReal m S x = TauCeti.Probability.multivariateTPDFReal m S 1 x := rfl

/-- Definitional equation for `multivariateCauchyPDF`. -/
theorem multivariateCauchyPDF_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    multivariateCauchyPDF m S x = TauCeti.Probability.multivariateTPDF m S 1 x := rfl

/-- The `ℝ≥0∞`-valued Cauchy density is the `ENNReal.ofReal` lift of the real-valued one. -/
theorem multivariateCauchyPDF_eq_ofReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    multivariateCauchyPDF m S x = ENNReal.ofReal (multivariateCauchyPDFReal m S x) :=
  TauCeti.Probability.multivariateTPDF_eq_ofReal m S 1 x

/-- Zero scale gives the Dirac point mass at `m`. -/
@[simp]
theorem multivariateCauchyMeasure_zero_scale (m : EuclideanSpace ℝ ι) :
    multivariateCauchyMeasure m 0 = Measure.dirac m := by
  rw [multivariateCauchyMeasure_def]
  exact TauCeti.Probability.multivariateTMeasure_zero_scale m one_pos

/-- A scale matrix that is not positive semidefinite gives the zero measure. -/
@[simp]
theorem multivariateCauchyMeasure_of_not_posSemidef (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : ¬ S.PosSemidef) : multivariateCauchyMeasure m S = 0 := by
  rw [multivariateCauchyMeasure_def]
  exact TauCeti.Probability.multivariateTMeasure_of_not_posSemidef m 1 hS

/-- A scale matrix that is not positive definite has vanishing Cauchy density. -/
@[simp]
theorem multivariateCauchyPDFReal_of_not_posDef (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : ¬ S.PosDef) (x : EuclideanSpace ℝ ι) : multivariateCauchyPDFReal m S x = 0 := by
  rw [multivariateCauchyPDFReal_def]
  exact TauCeti.Probability.multivariateTPDFReal_of_not_posDef m 1 hS x

/-- A scale matrix that is not positive definite has vanishing extended-real Cauchy density. -/
@[simp]
theorem multivariateCauchyPDF_of_not_posDef (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : ¬ S.PosDef) (x : EuclideanSpace ℝ ι) : multivariateCauchyPDF m S x = 0 := by
  rw [multivariateCauchyPDF_eq_ofReal, multivariateCauchyPDFReal_of_not_posDef m hS x,
    ENNReal.ofReal_zero]

/-- Explicit closed-form formula for the multivariate Cauchy density when `S` is positive
definite. -/
@[simp]
theorem multivariateCauchyPDFReal_of_posDef (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateCauchyPDFReal m S x =
      Real.Gamma ((Fintype.card ι + 1 : ℝ) / 2) /
          (π ^ ((Fintype.card ι + 1 : ℝ) / 2) * √S.det) *
        (1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) ^ (-((Fintype.card ι + 1 : ℝ) / 2)) := by
  rw [multivariateCauchyPDFReal_def,
    TauCeti.Probability.multivariateTPDFReal_of_posDef m one_pos hS x]
  have hpi : π ^ ((Fintype.card ι + 1 : ℝ) / 2) =
      Real.Gamma (1 / 2) * (1 * π) ^ ((Fintype.card ι : ℝ) / 2) := by
    rw [Real.Gamma_one_half_eq, one_mul, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  rw [← hpi, div_one, add_comm (1 : ℝ) (Fintype.card ι : ℝ)]

/-- Converting the `ℝ≥0∞`-valued Cauchy density to reals recovers `multivariateCauchyPDFReal`. -/
@[simp]
theorem toReal_multivariateCauchyPDF (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    (multivariateCauchyPDF m S x).toReal = multivariateCauchyPDFReal m S x := by
  rw [multivariateCauchyPDF_def, multivariateCauchyPDFReal_def]
  exact TauCeti.Probability.toReal_multivariateTPDF m S 1 x

/-- For positive definite scale `S`, the multivariate Cauchy density is everywhere positive. -/
theorem multivariateCauchyPDFReal_pos (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ ι) : 0 < multivariateCauchyPDFReal m S x := by
  rw [multivariateCauchyPDFReal_def]
  exact TauCeti.Probability.multivariateTPDFReal_pos m one_pos hS x

/-- The multivariate Cauchy density is everywhere nonnegative for every scale matrix `S`. -/
theorem multivariateCauchyPDFReal_nonneg (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : 0 ≤ multivariateCauchyPDFReal m S x := by
  rw [multivariateCauchyPDFReal_def]
  exact TauCeti.Probability.multivariateTPDFReal_nonneg m S 1 x

/-- The multivariate Cauchy density achieves its global maximum at the location `m`. -/
theorem multivariateCauchyPDFReal_le_at_loc (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    multivariateCauchyPDFReal m S x ≤ multivariateCauchyPDFReal m S m := by
  by_cases hS : S.PosDef
  · have hq : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ :=
      (Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).inner_nonneg_right (x - m)
    have hdet : 0 < S.det := hS.det_pos
    have hC : 0 ≤ Real.Gamma ((Fintype.card ι + 1 : ℝ) / 2) /
        (π ^ ((Fintype.card ι + 1 : ℝ) / 2) * √S.det) := by positivity
    rw [multivariateCauchyPDFReal_of_posDef m hS x, multivariateCauchyPDFReal_of_posDef m hS m]
    simp only [sub_self, map_zero, inner_zero_left, add_zero, Real.one_rpow, mul_one]
    refine mul_le_of_le_one_right hC ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (by positivity))
  · simp [hS]

/-- The real-valued multivariate Cauchy density is measurable. -/
@[fun_prop]
theorem measurable_multivariateCauchyPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable (multivariateCauchyPDFReal m S) := by
  have hfun : multivariateCauchyPDFReal m S = TauCeti.Probability.multivariateTPDFReal m S 1 :=
    funext (multivariateCauchyPDFReal_def m S)
  rw [hfun]
  exact TauCeti.Probability.measurable_multivariateTPDFReal m S 1

/-- The `ℝ≥0∞`-valued multivariate Cauchy density is measurable. -/
@[fun_prop]
theorem measurable_multivariateCauchyPDF (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable (multivariateCauchyPDF m S) := by
  have hfun : multivariateCauchyPDF m S =
      fun x ↦ ENNReal.ofReal (multivariateCauchyPDFReal m S x) :=
    funext (multivariateCauchyPDF_eq_ofReal m S)
  rw [hfun]
  exact (measurable_multivariateCauchyPDFReal m S).ennreal_ofReal

/-- The real-valued multivariate Cauchy density is continuous for every scale matrix `S`. -/
theorem continuous_multivariateCauchyPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Continuous (multivariateCauchyPDFReal m S) := by
  by_cases hS : S.PosDef
  · have hfun : multivariateCauchyPDFReal m S = fun x ↦
        Real.Gamma ((Fintype.card ι + 1 : ℝ) / 2) /
            (π ^ ((Fintype.card ι + 1 : ℝ) / 2) * √S.det) *
          (1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) ^ (-((Fintype.card ι + 1 : ℝ) / 2)) :=
      funext (multivariateCauchyPDFReal_of_posDef m hS)
    rw [hfun]
    have hlin : Continuous (S⁻¹.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
      LinearMap.continuous_of_finiteDimensional _
    have hq : Continuous fun x : EuclideanSpace ℝ ι ↦
        1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ :=
      continuous_const.add ((continuous_id.sub continuous_const).inner
        (hlin.comp (continuous_id.sub continuous_const)))
    have hqpos : ∀ x : EuclideanSpace ℝ ι, 1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ ≠ 0 := by
      intro x
      have hnn : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ :=
        (Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).inner_nonneg_right (x - m)
      linarith
    exact continuous_const.mul (hq.rpow continuous_const fun x ↦ Or.inl (hqpos x))
  · have hfun : multivariateCauchyPDFReal m S = fun _ ↦ (0 : ℝ) :=
      funext (multivariateCauchyPDFReal_of_not_posDef m hS)
    rw [hfun]
    exact continuous_const

/-- For any positive semidefinite scale matrix `S`, `multivariateCauchyMeasure m S` is a
probability measure. -/
theorem isProbabilityMeasure_multivariateCauchyMeasure (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    IsProbabilityMeasure (multivariateCauchyMeasure m S) := by
  rw [multivariateCauchyMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure m one_pos hS

/-- For positive definite scale `S`, `multivariateCauchyMeasure m S` has Lebesgue density
`multivariateCauchyPDF m S`. -/
theorem multivariateCauchyMeasure_eq_withDensity (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    multivariateCauchyMeasure m S = volume.withDensity (multivariateCauchyPDF m S) := by
  rw [multivariateCauchyMeasure_def, TauCeti.Probability.multivariateTMeasure_eq_withDensity m
    one_pos hS]
  rfl

/-- For positive definite scale `S`, the `ℝ≥0∞`-valued multivariate Cauchy density integrates to
`1`. -/
theorem lintegral_multivariateCauchyPDF_eq_one (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : ∫⁻ x, multivariateCauchyPDF m S x = 1 := by
  have hfun : multivariateCauchyPDF m S = TauCeti.Probability.multivariateTPDF m S 1 :=
    funext (multivariateCauchyPDF_def m S)
  rw [hfun]
  exact TauCeti.Probability.lintegral_multivariateTPDF_eq_one m one_pos hS

/-- For positive definite scale `S`, the real-valued multivariate Cauchy density integrates to
`1`. -/
theorem integral_multivariateCauchyPDFReal_eq_one (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : ∫ x, multivariateCauchyPDFReal m S x = 1 := by
  have hfun : multivariateCauchyPDFReal m S = TauCeti.Probability.multivariateTPDFReal m S 1 :=
    funext (multivariateCauchyPDFReal_def m S)
  rw [hfun]
  exact TauCeti.Probability.integral_multivariateTPDFReal_eq_one m one_pos hS

/-- The real-valued multivariate Cauchy density is Lebesgue integrable for every scale matrix `S`.
-/
theorem integrable_multivariateCauchyPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Integrable (multivariateCauchyPDFReal m S) := by
  by_cases hS : S.PosDef
  · refine ⟨(measurable_multivariateCauchyPDFReal m S).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (multivariateCauchyPDFReal_nonneg m S))]
    simp_rw [← multivariateCauchyPDF_eq_ofReal]
    rw [lintegral_multivariateCauchyPDF_eq_one m hS]
    exact ENNReal.one_lt_top
  · have hfun : multivariateCauchyPDFReal m S = fun _ ↦ (0 : ℝ) :=
      funext (multivariateCauchyPDFReal_of_not_posDef m hS)
    rw [hfun]
    exact integrable_zero _ _ _

end Basic

section CharFunAndConv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Characteristic function of the multivariate Cauchy law.** For location `m` and positive
semidefinite scale matrix `S`, `charFun (multivariateCauchyMeasure m S) θ` equals
`exp (i ⟪θ, m⟫ - √⟪θ, S θ⟫)`. -/
theorem charFun_multivariateCauchyMeasure (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (θ : EuclideanSpace ℝ ι) :
    charFun (multivariateCauchyMeasure m S) θ =
      Complex.exp ((⟪θ, m⟫ : ℂ) * Complex.I - √⟪θ, S.toEuclideanLin θ⟫) := by
  have h1 : charFun (multivariateCauchyMeasure m S) θ =
      charFun ((multivariateCauchyMeasure m S).map fun x ↦ ⟪θ, x⟫) 1 := by
    have h0 := charFun_map_eq_charFun_map_inner_one (μ := multivariateCauchyMeasure m S)
      aemeasurable_id θ
    rw [Measure.map_id] at h0
    simpa only [id_eq, real_inner_comm _ θ] using h0
  rw [h1, multivariateCauchyMeasure_def,
    TauCeti.Probability.map_inner_multivariateTMeasure m θ hS 1,
    TauCeti.Probability.studentTMeasure_one]
  set σ : ℝ := √⟪θ, S.toEuclideanLin θ⟫
  have hcomp : (fun t : ℝ ↦ ⟪θ, m⟫ + σ * t) = (⟪θ, m⟫ + ·) ∘ (σ * ·) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), charFun_map_const_add,
    charFun_map_mul, TauCeti.Probability.charFun_cauchyMeasure, ← Complex.exp_add]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial, mul_one, one_mul]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  push_cast
  ring

/-- **Scaled-matrix convolution of multivariate Cauchy measures.** Convolving two multivariate
Cauchy laws with scalar-multiple scale matrices `c₁ ^ 2 • S` and `c₂ ^ 2 • S` (`0 ≤ c₁, c₂`)
adds their locations and adds their linear scale factors: `(c₁ + c₂) ^ 2 • S`. -/
theorem multivariateCauchyMeasure_conv (m₁ m₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    multivariateCauchyMeasure m₁ (c₁ ^ 2 • S) ∗ multivariateCauchyMeasure m₂ (c₂ ^ 2 • S) =
      multivariateCauchyMeasure (m₁ + m₂) ((c₁ + c₂) ^ 2 • S) := by
  have hS₁ : (c₁ ^ 2 • S).PosSemidef := hS.smul (sq_nonneg c₁)
  have hS₂ : (c₂ ^ 2 • S).PosSemidef := hS.smul (sq_nonneg c₂)
  have hS₃ : ((c₁ + c₂) ^ 2 • S).PosSemidef := hS.smul (sq_nonneg (c₁ + c₂))
  have _ : IsProbabilityMeasure (multivariateCauchyMeasure m₁ (c₁ ^ 2 • S)) :=
    isProbabilityMeasure_multivariateCauchyMeasure m₁ hS₁
  have _ : IsProbabilityMeasure (multivariateCauchyMeasure m₂ (c₂ ^ 2 • S)) :=
    isProbabilityMeasure_multivariateCauchyMeasure m₂ hS₂
  have _ : IsProbabilityMeasure (multivariateCauchyMeasure (m₁ + m₂) ((c₁ + c₂) ^ 2 • S)) :=
    isProbabilityMeasure_multivariateCauchyMeasure (m₁ + m₂) hS₃
  refine Measure.ext_of_charFun (funext fun θ ↦ ?_)
  rw [charFun_conv, charFun_multivariateCauchyMeasure m₁ hS₁ θ,
    charFun_multivariateCauchyMeasure m₂ hS₂ θ,
    charFun_multivariateCauchyMeasure (m₁ + m₂) hS₃ θ, ← Complex.exp_add]
  have hscale (c : ℝ) (hc : 0 ≤ c) :
      √⟪θ, (c ^ 2 • S).toEuclideanLin θ⟫ = c * √⟪θ, S.toEuclideanLin θ⟫ := by
    rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc]
  rw [hscale c₁ hc₁, hscale c₂ hc₂, hscale (c₁ + c₂) (add_nonneg hc₁ hc₂), inner_add_right]
  congr 1
  push_cast
  ring

omit [DecidableEq ι] in
private lemma density_convolution_eq_of_withDensity_conv {f g h : EuclideanSpace ℝ ι → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g) (hh_cont : Continuous h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hf_int : Integrable f) {M : ℝ} (hg_bdd : ∀ x, ‖g x‖ ≤ M)
    (hconv : volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∗
        volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (h x))) :
    (∀ x, ∫ y, f y * g (x - y) = h x) ∧
      (∀ x, ∫ y, g (x - y) ∂(volume.withDensity fun z ↦ ENNReal.ofReal (f z)) = h x) := by
  have hfg_ex : ConvolutionExists f g (ContinuousLinearMap.mul ℝ ℝ) volume :=
    convolutionExists_of_integrable_of_ae_norm_le _ hf_int hg_cont.aestronglyMeasurable
      (ae_of_all _ hg_bdd)
  have hmeas_conv :
      volume.withDensity (fun x ↦ ENNReal.ofReal ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x)) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (h x)) := by
    rw [← conv_withDensity_ofReal_eq_withDensity_convolution hf_cont.measurable hg_cont.measurable
      hf0 hg0 (ae_of_all _ hfg_ex), hconv]
  have hconv_cont : Continuous (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) :=
    BddAbove.continuous_convolution_right_of_integrable (L := ContinuousLinearMap.mul ℝ ℝ)
      ⟨M, Set.forall_mem_range.2 hg_bdd⟩ hf_int hg_cont
  have hconv_nn : 0 ≤ f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g := fun x ↦ by
    rw [convolution_def]
    exact integral_nonneg fun y ↦ mul_nonneg (hf0 y) (hg0 (x - y))
  have hfun : f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g = h :=
    continuous_eq_of_withDensity_ofReal_eq hconv_cont hh_cont hconv_nn hh0 hmeas_conv
  have h1 : ∀ x, ∫ y, f y * g (x - y) = h x := fun x ↦ by
    simpa [convolution_def] using congrFun hfun x
  refine ⟨h1, fun x ↦ ?_⟩
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hf_cont.measurable.aemeasurable
    (ae_of_all _ hf0)]
  simpa only [smul_eq_mul] using h1 x

/-- **Density convolution identity for multivariate Cauchy distributions.** For positive definite
scale `S` and positive scale multipliers `c₁, c₂ > 0`, the convolution of the Cauchy densities
with parameters `(m₁, c₁ ^ 2 • S)` and `(m₂, c₂ ^ 2 • S)` is the Cauchy density with parameters
`(m₁ + m₂, (c₁ + c₂) ^ 2 • S)`. -/
theorem integral_multivariateCauchyPDFReal_mul_sub (m₁ m₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (x : EuclideanSpace ℝ ι) :
    ∫ y, multivariateCauchyPDFReal m₁ (c₁ ^ 2 • S) y *
        multivariateCauchyPDFReal m₂ (c₂ ^ 2 • S) (x - y) =
      multivariateCauchyPDFReal (m₁ + m₂) ((c₁ + c₂) ^ 2 • S) x := by
  have hS₁ : (c₁ ^ 2 • S).PosDef := hS.smul (sq_pos_of_pos hc₁)
  have hS₂ : (c₂ ^ 2 • S).PosDef := hS.smul (sq_pos_of_pos hc₂)
  have hS₃ : ((c₁ + c₂) ^ 2 • S).PosDef := hS.smul (sq_pos_of_pos (add_pos hc₁ hc₂))
  have hconv := multivariateCauchyMeasure_conv m₁ m₂ hS.posSemidef hc₁.le hc₂.le
  have hpdf1 : multivariateCauchyPDF m₁ (c₁ ^ 2 • S) =
      fun y ↦ ENNReal.ofReal (multivariateCauchyPDFReal m₁ (c₁ ^ 2 • S) y) :=
    funext (multivariateCauchyPDF_eq_ofReal m₁ (c₁ ^ 2 • S))
  have hpdf2 : multivariateCauchyPDF m₂ (c₂ ^ 2 • S) =
      fun y ↦ ENNReal.ofReal (multivariateCauchyPDFReal m₂ (c₂ ^ 2 • S) y) :=
    funext (multivariateCauchyPDF_eq_ofReal m₂ (c₂ ^ 2 • S))
  have hpdf3 : multivariateCauchyPDF (m₁ + m₂) ((c₁ + c₂) ^ 2 • S) =
      fun y ↦ ENNReal.ofReal (multivariateCauchyPDFReal (m₁ + m₂) ((c₁ + c₂) ^ 2 • S) y) :=
    funext (multivariateCauchyPDF_eq_ofReal (m₁ + m₂) ((c₁ + c₂) ^ 2 • S))
  rw [multivariateCauchyMeasure_eq_withDensity m₁ hS₁,
    multivariateCauchyMeasure_eq_withDensity m₂ hS₂,
    multivariateCauchyMeasure_eq_withDensity (m₁ + m₂) hS₃, hpdf1, hpdf2, hpdf3] at hconv
  exact (density_convolution_eq_of_withDensity_conv
    (continuous_multivariateCauchyPDFReal m₁ (c₁ ^ 2 • S))
    (continuous_multivariateCauchyPDFReal m₂ (c₂ ^ 2 • S))
    (continuous_multivariateCauchyPDFReal (m₁ + m₂) ((c₁ + c₂) ^ 2 • S))
    (multivariateCauchyPDFReal_nonneg m₁ (c₁ ^ 2 • S))
    (multivariateCauchyPDFReal_nonneg m₂ (c₂ ^ 2 • S))
    (multivariateCauchyPDFReal_nonneg (m₁ + m₂) ((c₁ + c₂) ^ 2 • S))
    (integrable_multivariateCauchyPDFReal m₁ (c₁ ^ 2 • S))
    (M := multivariateCauchyPDFReal m₂ (c₂ ^ 2 • S) m₂)
    (fun z ↦ by
      rw [Real.norm_of_nonneg (multivariateCauchyPDFReal_nonneg _ _ z)]
      exact multivariateCauchyPDFReal_le_at_loc m₂ (c₂ ^ 2 • S) z)
    hconv).1 x

/-- **Expectation form of the multivariate Cauchy density convolution.** Integrating
`y ↦ multivariateCauchyPDFReal m₂ (c₂ ^ 2 • S) (x - y)` against
`multivariateCauchyMeasure m₁ (c₁ ^ 2 • S)` recovers
`multivariateCauchyPDFReal (m₁ + m₂) ((c₁ + c₂) ^ 2 • S) x`. -/
theorem integral_multivariateCauchyPDFReal_sub_multivariateCauchyMeasure
    (m₁ m₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (x : EuclideanSpace ℝ ι) :
    ∫ y, multivariateCauchyPDFReal m₂ (c₂ ^ 2 • S) (x - y)
        ∂(multivariateCauchyMeasure m₁ (c₁ ^ 2 • S)) =
      multivariateCauchyPDFReal (m₁ + m₂) ((c₁ + c₂) ^ 2 • S) x := by
  have hS₁ : (c₁ ^ 2 • S).PosDef := hS.smul (sq_pos_of_pos hc₁)
  have hpdf1 : multivariateCauchyPDF m₁ (c₁ ^ 2 • S) =
      fun y ↦ ENNReal.ofReal (multivariateCauchyPDFReal m₁ (c₁ ^ 2 • S) y) :=
    funext (multivariateCauchyPDF_eq_ofReal m₁ (c₁ ^ 2 • S))
  rw [multivariateCauchyMeasure_eq_withDensity m₁ hS₁, hpdf1,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (measurable_multivariateCauchyPDFReal m₁ (c₁ ^ 2 • S)).aemeasurable
      (ae_of_all _ (multivariateCauchyPDFReal_nonneg m₁ (c₁ ^ 2 • S)))]
  simp only [smul_eq_mul]
  exact integral_multivariateCauchyPDFReal_mul_sub m₁ m₂ hS hc₁ hc₂ x

end CharFunAndConv

section Score

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hasGradientAt_inner_toEuclideanLin (m : EuclideanSpace ℝ ι) {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ ⟪y - m, A.toEuclideanLin (y - m)⟫)
      (2 • A.toEuclideanLin (x - m)) x := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hL : ∀ y : EuclideanSpace ℝ ι, L y = A.toEuclideanLin y := Matrix.toEuclideanCLM_apply A
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y - m)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x :=
    (hasFDerivAt_id x).sub_const m
  have hfderiv := hsub.inner ℝ (L.hasFDerivAt.comp x hsub)
  dsimp only [Function.comp_apply] at hfderiv
  have hcongr :
      ((fderivInnerCLM ℝ (x - m, L (x - m))).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod
            (L.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))))) =
        toDual ℝ (EuclideanSpace ℝ ι) (2 • A.toEuclideanLin (x - m)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, toDual_apply_apply]
    have hadj : ⟪x - m, L v⟫ = ⟪L (x - m), v⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM, hA.eq]
    have hsymm : ⟪v, A.toEuclideanLin (x - m)⟫ = ⟪A.toEuclideanLin (x - m), v⟫ :=
      real_inner_comm _ _
    rw [hadj, hL, ← hsymm, two_smul, inner_add_left, ← hsymm]
  rw [hcongr] at hfderiv
  simpa only [hL, Function.comp_apply] using hasGradientAt_iff_hasFDerivAt.2 hfderiv

/-- **Exact log-density gradient (score function) of a multivariate Cauchy distribution.**
For positive definite scale `S`, the gradient of `y ↦ log (multivariateCauchyPDFReal m S y)` at
`x` is `-((d + 1) / (1 + ⟪x - m, S⁻¹ (x - m)⟫)) • S⁻¹ (x - m)`. -/
theorem hasGradientAt_log_multivariateCauchyPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ Real.log (multivariateCauchyPDFReal m S y))
      (-((Fintype.card ι + 1 : ℝ) / (1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫)) •
        S⁻¹.toEuclideanLin (x - m)) x := by
  let C : ℝ := Real.Gamma ((Fintype.card ι + 1 : ℝ) / 2) /
      (π ^ ((Fintype.card ι + 1 : ℝ) / 2) * √S.det)
  have hdet : 0 < S.det := hS.det_pos
  have hC : 0 < C := by positivity
  have hq : ∀ y, 0 ≤ ⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫ := fun y ↦
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).inner_nonneg_right (y - m)
  have h1q : ∀ y, 0 < 1 + ⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫ := fun y ↦ by
    linarith [hq y]
  have hlog : ∀ y, Real.log (multivariateCauchyPDFReal m S y) =
      Real.log C - ((Fintype.card ι + 1 : ℝ) / 2) *
        Real.log (1 + ⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫) := by
    intro y
    rw [multivariateCauchyPDFReal_of_posDef m hS y,
      Real.log_mul hC.ne' (Real.rpow_pos_of_pos (h1q y) _).ne',
      Real.log_rpow (h1q y)]
    ring
  have hq_fderiv : HasFDerivAt (fun y ↦ 1 + ⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫)
      (toDual ℝ (EuclideanSpace ℝ ι) (2 • S⁻¹.toEuclideanLin (x - m))) x :=
    (hasGradientAt_inner_toEuclideanLin m hS.inv.isHermitian x).hasFDerivAt.const_add 1
  have hlogq_fderiv : HasFDerivAt (fun y ↦ Real.log (1 + ⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫))
      ((1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫)⁻¹ •
        toDual ℝ (EuclideanSpace ℝ ι) (2 • S⁻¹.toEuclideanLin (x - m))) x := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_log (h1q x).ne').comp_hasFDerivAt x hq_fderiv
  have htot_fderiv : HasFDerivAt
      (fun y ↦ Real.log C - ((Fintype.card ι + 1 : ℝ) / 2) *
        Real.log (1 + ⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫))
      (-(((Fintype.card ι + 1 : ℝ) / 2) •
        ((1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫)⁻¹ •
          toDual ℝ (EuclideanSpace ℝ ι) (2 • S⁻¹.toEuclideanLin (x - m))))) x := by
    have hm := (hlogq_fderiv.const_mul ((Fintype.card ι + 1 : ℝ) / 2)).const_sub (Real.log C)
    simpa only [← smul_eq_mul] using hm
  have hcongr :
      -(((Fintype.card ι + 1 : ℝ) / 2) •
          ((1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫)⁻¹ •
            toDual ℝ (EuclideanSpace ℝ ι) (2 • S⁻¹.toEuclideanLin (x - m)))) =
        toDual ℝ (EuclideanSpace ℝ ι)
          (-((Fintype.card ι + 1 : ℝ) / (1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫)) •
            S⁻¹.toEuclideanLin (x - m)) := by
    ext v
    simp only [neg_apply, smul_apply, toDual_apply_apply, real_inner_smul_left, two_smul,
      inner_add_left, smul_eq_mul]
    have hpos : 1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ ≠ 0 := (h1q x).ne'
    field_simp
    ring
  rw [hcongr] at htot_fderiv
  exact (hasGradientAt_iff_hasFDerivAt.2 htot_fderiv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hlog)

/-- Centered unit-scale specialization of the multivariate Cauchy score function: at `m = 0` and
`S = 1`, the log-density gradient at `x` is `-((d + 1) / (1 + ‖x‖ ^ 2)) • x`. -/
theorem hasGradientAt_log_multivariateCauchyPDFReal_zero_one (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ Real.log (multivariateCauchyPDFReal 0 (1 : Matrix ι ι ℝ) y))
      (-((Fintype.card ι + 1 : ℝ) / (1 + ‖x‖ ^ 2)) • x) x := by
  have h := hasGradientAt_log_multivariateCauchyPDFReal (0 : EuclideanSpace ℝ ι)
    (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef) x
  have hlin : ∀ z : EuclideanSpace ℝ ι, (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin z = z := fun z ↦ by
    ext i
    simp
  simpa only [sub_zero, hlin, real_inner_self_eq_norm_sq] using h

end Score

section Witnesses

/-- **Positive isotropic witness on `EuclideanSpace ℝ (Fin 2)`.** Centered Cauchy distributions
with scales `1` and `2 ^ 2 • 1` are probability measures that convolve to the centered Cauchy law
with scale `3 ^ 2 • 1`, with matching positive density convolution at every point. -/
theorem multivariateCauchy_isotropic_witness_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure
        (multivariateCauchyMeasure (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (multivariateCauchyMeasure (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) ∗
        multivariateCauchyMeasure 0 ((2 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
          multivariateCauchyMeasure 0 ((3 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      (∫ y, multivariateCauchyPDFReal (0 : EuclideanSpace ℝ (Fin 2)) 1 y *
          multivariateCauchyPDFReal 0 ((2 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (x - y) =
        multivariateCauchyPDFReal 0 ((3 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x) ∧
      0 < multivariateCauchyPDFReal (0 : EuclideanSpace ℝ (Fin 2))
        ((3 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x := by
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  refine ⟨isProbabilityMeasure_multivariateCauchyMeasure 0 hI.posSemidef, ?_, ?_, ?_⟩
  · simpa only [one_pow, one_smul, add_zero, show (1 : ℝ) + 2 = 3 by norm_num] using
      multivariateCauchyMeasure_conv (0 : EuclideanSpace ℝ (Fin 2)) 0 hI.posSemidef
        (c₁ := 1) (c₂ := 2) zero_le_one (by norm_num)
  · simpa only [one_pow, one_smul, add_zero, show (1 : ℝ) + 2 = 3 by norm_num] using
      integral_multivariateCauchyPDFReal_mul_sub (0 : EuclideanSpace ℝ (Fin 2)) 0 hI
        (c₁ := 1) (c₂ := 2) one_pos (by norm_num) x
  · exact multivariateCauchyPDFReal_pos 0 (hI.smul (by norm_num)) x

private lemma quad_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (x₀ x₁ : ℝ) :
    ⟪WithLp.toLp 2 ![x₀, x₁], A.toEuclideanLin (WithLp.toLp 2 ![x₀, x₁])⟫ =
      A 0 0 * x₀ ^ 2 + (A 0 1 + A 1 0) * x₀ * x₁ + A 1 1 * x₁ ^ 2 := by
  simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **Negative non-convolution witness on `EuclideanSpace ℝ (Fin 2)`.** Two multivariate Cauchy
laws with positive definite diagonal scales `diag(1, 4)` and `diag(4, 1)` are probability
measures whose convolution is NOT `multivariateCauchyMeasure m₃ S₃` for any `m₃` and `S₃`. -/
theorem not_exists_multivariateCauchyMeasure_conv_diagonal_fin_two
    (m₁ m₂ : EuclideanSpace ℝ (Fin 2)) :
    ¬ ∃ (m₃ : EuclideanSpace ℝ (Fin 2)) (S₃ : Matrix (Fin 2) (Fin 2) ℝ),
      multivariateCauchyMeasure m₁ (Matrix.diagonal ![1, 4]) ∗
        multivariateCauchyMeasure m₂ (Matrix.diagonal ![4, 1]) =
          multivariateCauchyMeasure m₃ S₃ := by
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  have hS₁ : S₁.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS₂ : S₂.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have _ : IsProbabilityMeasure (multivariateCauchyMeasure m₁ S₁) :=
    isProbabilityMeasure_multivariateCauchyMeasure m₁ hS₁
  have _ : IsProbabilityMeasure (multivariateCauchyMeasure m₂ S₂) :=
    isProbabilityMeasure_multivariateCauchyMeasure m₂ hS₂
  rintro ⟨m₃, S₃, hconv⟩
  by_cases hS₃ : S₃.PosSemidef
  · have hcf : ∀ θ : EuclideanSpace ℝ (Fin 2),
        √⟪θ, S₁.toEuclideanLin θ⟫ + √⟪θ, S₂.toEuclideanLin θ⟫ =
          √⟪θ, S₃.toEuclideanLin θ⟫ := by
      intro θ
      have hθ := congrArg (fun μ ↦ ‖charFun μ θ‖) hconv
      rw [charFun_conv, norm_mul, charFun_multivariateCauchyMeasure m₁ hS₁ θ,
        charFun_multivariateCauchyMeasure m₂ hS₂ θ,
        charFun_multivariateCauchyMeasure m₃ hS₃ θ] at hθ
      simp only [Complex.norm_exp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_sub, ← Real.exp_add] at hθ
      linarith [Real.exp_injective hθ]
    have hdiag_quad (d₀ d₁ x₀ x₁ : ℝ) :
        ⟪WithLp.toLp 2 ![x₀, x₁],
          (Matrix.diagonal ![d₀, d₁]).toEuclideanLin (WithLp.toLp 2 ![x₀, x₁])⟫ =
          d₀ * x₀ ^ 2 + d₁ * x₁ ^ 2 := by
      rw [quad_fin_two]
      simp
    have he₀ := hcf (WithLp.toLp 2 ![1, 0])
    have he₁ := hcf (WithLp.toLp 2 ![0, 1])
    have hu := hcf (WithLp.toLp 2 ![1, 1])
    have hv := hcf (WithLp.toLp 2 ![1, -1])
    rw [hdiag_quad 1 4 1 0, hdiag_quad 4 1 1 0, quad_fin_two S₃ 1 0] at he₀
    rw [hdiag_quad 1 4 0 1, hdiag_quad 4 1 0 1, quad_fin_two S₃ 0 1] at he₁
    rw [hdiag_quad 1 4 1 1, hdiag_quad 4 1 1 1, quad_fin_two S₃ 1 1] at hu
    rw [hdiag_quad 1 4 1 (-1), hdiag_quad 4 1 1 (-1), quad_fin_two S₃ 1 (-1)] at hv
    have hs00_nn : 0 ≤ S₃ 0 0 := by
      have hpos := (Matrix.isPositive_toEuclideanLin_iff.mpr hS₃).inner_nonneg_right
        (WithLp.toLp 2 ![1, 0])
      rw [quad_fin_two] at hpos
      nlinarith
    have hs11_nn : 0 ≤ S₃ 1 1 := by
      have hpos := (Matrix.isPositive_toEuclideanLin_iff.mpr hS₃).inner_nonneg_right
        (WithLp.toLp 2 ![0, 1])
      rw [quad_fin_two] at hpos
      nlinarith
    have hsqrt1 : √(1 : ℝ) = 1 := Real.sqrt_one
    have hsqrt4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hs00 : S₃ 0 0 = 9 := by
      have h0 : √(S₃ 0 0) = 3 := by
        have h' : (1 : ℝ) * 1 ^ 2 + 4 * 0 ^ 2 = 1 := by norm_num
        have h'' : (4 : ℝ) * 1 ^ 2 + 1 * 0 ^ 2 = 4 := by norm_num
        have h''' : S₃ 0 0 * 1 ^ 2 + (S₃ 0 1 + S₃ 1 0) * 1 * 0 + S₃ 1 1 * 0 ^ 2 = S₃ 0 0 := by
          ring
        rw [h', h'', h''', hsqrt1, hsqrt4] at he₀
        linarith
      nlinarith [Real.sq_sqrt hs00_nn]
    have hs11 : S₃ 1 1 = 9 := by
      have h1 : √(S₃ 1 1) = 3 := by
        have h' : (1 : ℝ) * 0 ^ 2 + 4 * 1 ^ 2 = 4 := by norm_num
        have h'' : (4 : ℝ) * 0 ^ 2 + 1 * 1 ^ 2 = 1 := by norm_num
        have h''' : S₃ 0 0 * 0 ^ 2 + (S₃ 0 1 + S₃ 1 0) * 0 * 1 + S₃ 1 1 * 1 ^ 2 = S₃ 1 1 := by
          ring
        rw [h', h'', h''', hsqrt1, hsqrt4] at he₁
        linarith
      nlinarith [Real.sq_sqrt hs11_nn]
    have hu_nn : 0 ≤ S₃ 0 0 + (S₃ 0 1 + S₃ 1 0) + S₃ 1 1 := by
      have hpos := (Matrix.isPositive_toEuclideanLin_iff.mpr hS₃).inner_nonneg_right
        (WithLp.toLp 2 ![1, 1])
      rw [quad_fin_two] at hpos
      nlinarith
    have hv_nn : 0 ≤ S₃ 0 0 - (S₃ 0 1 + S₃ 1 0) + S₃ 1 1 := by
      have hpos := (Matrix.isPositive_toEuclideanLin_iff.mpr hS₃).inner_nonneg_right
        (WithLp.toLp 2 ![1, -1])
      rw [quad_fin_two] at hpos
      nlinarith
    have hu_sq : S₃ 0 0 + (S₃ 0 1 + S₃ 1 0) + S₃ 1 1 = 20 := by
      have h' : (1 : ℝ) * 1 ^ 2 + 4 * 1 ^ 2 = 5 := by norm_num
      have h'' : (4 : ℝ) * 1 ^ 2 + 1 * 1 ^ 2 = 5 := by norm_num
      have h''' : S₃ 0 0 * 1 ^ 2 + (S₃ 0 1 + S₃ 1 0) * 1 * 1 + S₃ 1 1 * 1 ^ 2 =
          S₃ 0 0 + (S₃ 0 1 + S₃ 1 0) + S₃ 1 1 := by ring
      rw [h', h'', h'''] at hu
      have hsq := congrArg (· ^ 2) hu
      rw [Real.sq_sqrt hu_nn] at hsq
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have hv_sq : S₃ 0 0 - (S₃ 0 1 + S₃ 1 0) + S₃ 1 1 = 20 := by
      have h' : (1 : ℝ) * 1 ^ 2 + 4 * (-1) ^ 2 = 5 := by norm_num
      have h'' : (4 : ℝ) * 1 ^ 2 + 1 * (-1) ^ 2 = 5 := by norm_num
      have h''' : S₃ 0 0 * 1 ^ 2 + (S₃ 0 1 + S₃ 1 0) * 1 * (-1) + S₃ 1 1 * (-1) ^ 2 =
          S₃ 0 0 - (S₃ 0 1 + S₃ 1 0) + S₃ 1 1 := by ring
      rw [h', h'', h'''] at hv
      have hsq := congrArg (· ^ 2) hv
      rw [Real.sq_sqrt hv_nn] at hsq
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    linarith
  · rw [multivariateCauchyMeasure_of_not_posSemidef m₃ hS₃] at hconv
    have hmass := congrArg (fun μ ↦ μ Set.univ) hconv
    have _ : IsProbabilityMeasure
        (multivariateCauchyMeasure m₁ S₁ ∗ multivariateCauchyMeasure m₂ S₂) := by
      infer_instance
    simp at hmass

end Witnesses

end ProbabilityTheory
