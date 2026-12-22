/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.FoldedNormal.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Density
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# The Multivariate Skew-Normal Distribution

Theory of the Azzalini–Dalla Valle multivariate skew-normal distribution on `EuclideanSpace ℝ ι`
for a finite index type `ι`. Given location `ξ`, positive-definite dispersion `Ω`, marginal scale
`multivariateSkewNormalScale Ω = Matrix.diagonal (fun i ↦ √(Ω i i))`, and slant `α`, the density
`multivariateSkewNormalPDFReal ξ Ω α` is
`2 * φ_Ω(x - ξ) * Φ(⟪α, (multivariateSkewNormalScale Ω)⁻¹ (x - ξ)⟫)`, generating
`multivariateSkewNormalMeasure ξ Ω α`. We prove measurability, positivity, integrability,
normalization (`integral_multivariateSkewNormalPDFReal`,
`isProbabilityMeasure_multivariateSkewNormalMeasure`), `HasPDF`/Radon–Nikodym bridges, `α = 0`
Gaussian reduction (`multivariateSkewNormalMeasure_zero_shape`), rank-one updates
(`posDef_add_vecMulVec`, `inv_add_vecMulVec_posDef`, `toEuclideanLin_inv_add_vecMulVec_self`,
`one_sub_inner_inv_add_vecMulVec`, `inner_inv_add_vecMulVec_lt_one`, `det_add_vecMulVec_posDef`),
Azzalini's half-normal convolution (`hasLaw_multivariateSkewNormalMeasure_of_indepFun`,
`map_foldedNormal_prod_multivariateGaussian_eq_multivariateSkewNormalMeasure`,
`hasLaw_multivariateSkewNormalMeasure_of_indepFun_of_diag_one`), and planar witnesses
(`multivariateSkewNormalMeasure_fin_two_witness`,
`multivariateSkewNormalMeasure_fin_two_zero_sharpness`).

## References

* A. Azzalini and A. Dalla Valle (1996), *Biometrika* 83(4), 715–726.
* A. Azzalini (2005), *Scandinavian Journal of Statistics* 32(2), 159–188.
* A. Azzalini and A. Capitanio (2014), *The Skew-Normal and Related Families*, Cambridge UP.
* Alessandro Ramponi, Sergio Scarlatti, *Credit risk for large portfolios of green and brown
  loans: extending the ASRF model*, arXiv:2506.12510 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Matrix Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory
/-! ### Marginal Scale Matrix, Density, and Measure -/
section Scale
variable {ι : Type*} [DecidableEq ι]
/-- Diagonal matrix of marginal standard deviations `diag(√(Ω i i))` of `Ω`. -/
def multivariateSkewNormalScale (Ω : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ √(Ω i i)

/-- Definitional unfolding of `multivariateSkewNormalScale`. -/
theorem multivariateSkewNormalScale_def (Ω : Matrix ι ι ℝ) :
    multivariateSkewNormalScale Ω = Matrix.diagonal fun i ↦ √(Ω i i) := by rfl

/-- Diagonal entries of `multivariateSkewNormalScale Ω` equal `√(Ω i i)`. -/
@[simp] theorem multivariateSkewNormalScale_apply_same (Ω : Matrix ι ι ℝ) (i : ι) :
    multivariateSkewNormalScale Ω i i = √(Ω i i) := by simp [multivariateSkewNormalScale]

/-- Off-diagonal entries of `multivariateSkewNormalScale Ω` vanish. -/
@[simp] theorem multivariateSkewNormalScale_apply_ne (Ω : Matrix ι ι ℝ) {i j : ι} (h : i ≠ j) :
    multivariateSkewNormalScale Ω i j = 0 := by simp [multivariateSkewNormalScale, h]

/-- When `Ω` has unit diagonal, `multivariateSkewNormalScale Ω` is the identity matrix. -/
@[simp] theorem multivariateSkewNormalScale_of_diag_one {Ω : Matrix ι ι ℝ} (h : ∀ i, Ω i i = 1) :
    multivariateSkewNormalScale Ω = 1 := by
  ext i j; rcases eq_or_ne i j with rfl | hij
  · simp [multivariateSkewNormalScale, h]
  · simp [multivariateSkewNormalScale, hij]
end Scale
section PosDefUpdate
variable {ι : Type*}
private theorem posSemidef_vecMulVec_self (b : ι → ℝ) : (Matrix.vecMulVec b b).PosSemidef := by
  refine ⟨by ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun x ↦ ?_⟩
  suffices (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.vecMulVec b b i j * xj) =
      (x.sum fun i xi ↦ xi * b i) ^ 2 from this ▸ sq_nonneg _
  rw [sq, Finsupp.sum_mul]; refine Finsupp.sum_congr fun i _ ↦ ?_
  rw [Finsupp.mul_sum]; refine Finsupp.sum_congr fun j _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, star_trivial]; ring

/-- Adding `Matrix.vecMulVec b b` to a positive-definite real matrix preserves `Matrix.PosDef`. -/
theorem posDef_add_vecMulVec {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) (b : ι → ℝ) :
    (Ψ + Matrix.vecMulVec b b).PosDef := hΨ.add_posSemidef (posSemidef_vecMulVec_self b)
end PosDefUpdate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Real density of the Azzalini multivariate skew-normal law, guarded by `Ω.PosDef`. -/
def multivariateSkewNormalPDFReal (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ)
    (α x : EuclideanSpace ℝ ι) : ℝ := by
  classical
  exact if Ω.PosDef then 2 * multivariateGaussianPDFReal ξ Ω x *
    cdf (gaussianReal 0 1) ⟪α, (multivariateSkewNormalScale Ω)⁻¹.toEuclideanLin (x - ξ)⟫ else 0

/-- `ℝ≥0∞`-valued probability density function of the multivariate skew-normal distribution. -/
def multivariateSkewNormalPDF (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ)
    (α x : EuclideanSpace ℝ ι) : ℝ≥0∞ := ENNReal.ofReal (multivariateSkewNormalPDFReal ξ Ω α x)

/-- Borel measure of the multivariate skew-normal distribution on `EuclideanSpace ℝ ι`. -/
def multivariateSkewNormalMeasure (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ)
    (α : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity (multivariateSkewNormalPDF ξ Ω α)

/-- Definitional unfolding of `multivariateSkewNormalPDFReal`. -/
theorem multivariateSkewNormalPDFReal_def (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ)
    (α x : EuclideanSpace ℝ ι) : multivariateSkewNormalPDFReal ξ Ω α x =
      @ite ℝ Ω.PosDef (Classical.propDecidable _) (2 * multivariateGaussianPDFReal ξ Ω x *
        cdf (gaussianReal 0 1) ⟪α, (multivariateSkewNormalScale Ω)⁻¹.toEuclideanLin (x - ξ)⟫)
      0 := by rfl

/-- Definitional unfolding of `multivariateSkewNormalPDF`. -/
theorem multivariateSkewNormalPDF_def (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ)
    (α x : EuclideanSpace ℝ ι) : multivariateSkewNormalPDF ξ Ω α x =
      ENNReal.ofReal (multivariateSkewNormalPDFReal ξ Ω α x) := by rfl

/-- Definitional unfolding of `multivariateSkewNormalMeasure`. -/
theorem multivariateSkewNormalMeasure_def (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ)
    (α : EuclideanSpace ℝ ι) : multivariateSkewNormalMeasure ξ Ω α =
      volume.withDensity (multivariateSkewNormalPDF ξ Ω α) := by rfl

/-- At positive-definite `Ω`, `multivariateSkewNormalPDFReal` unfolds to `2 * φ_Ω * Φ(...)`. -/
@[simp] theorem multivariateSkewNormalPDFReal_of_posDef {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (ξ α x : EuclideanSpace ℝ ι) :
    multivariateSkewNormalPDFReal ξ Ω α x = 2 * multivariateGaussianPDFReal ξ Ω x *
      cdf (gaussianReal 0 1) ⟪α, (multivariateSkewNormalScale Ω)⁻¹.toEuclideanLin (x - ξ)⟫ := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hΩ h

/-- Outside the positive-definite cone, `multivariateSkewNormalPDFReal` vanishes. -/
@[simp] theorem multivariateSkewNormalPDFReal_of_not_posDef {Ω : Matrix ι ι ℝ} (hΩ : ¬ Ω.PosDef)
    (ξ α x : EuclideanSpace ℝ ι) : multivariateSkewNormalPDFReal ξ Ω α x = 0 := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hΩ

/-- At positive-definite `Ω` with unit diagonal, the marginal scale factor simplifies to `1`. -/
theorem multivariateSkewNormalPDFReal_of_posDef_of_diag_one {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (hdiag : ∀ i, Ω i i = 1) (ξ α x : EuclideanSpace ℝ ι) :
    multivariateSkewNormalPDFReal ξ Ω α x =
      2 * multivariateGaussianPDFReal ξ Ω x * cdf (gaussianReal 0 1) ⟪α, x - ξ⟫ := by
  simp [hΩ, multivariateSkewNormalScale_of_diag_one hdiag]

/-- At positive-definite `Ω`, `multivariateSkewNormalPDF` is the `ENNReal` lift of the density. -/
@[simp] theorem multivariateSkewNormalPDF_of_posDef {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (ξ α x : EuclideanSpace ℝ ι) :
    multivariateSkewNormalPDF ξ Ω α x = ENNReal.ofReal (2 * multivariateGaussianPDFReal ξ Ω x *
      cdf (gaussianReal 0 1) ⟪α, (multivariateSkewNormalScale Ω)⁻¹.toEuclideanLin (x - ξ)⟫) := by
  rw [multivariateSkewNormalPDF_def, multivariateSkewNormalPDFReal_of_posDef hΩ]

/-- Outside the positive-definite cone, `multivariateSkewNormalPDF` vanishes. -/
@[simp] theorem multivariateSkewNormalPDF_of_not_posDef {Ω : Matrix ι ι ℝ} (hΩ : ¬ Ω.PosDef)
    (ξ α x : EuclideanSpace ℝ ι) : multivariateSkewNormalPDF ξ Ω α x = 0 := by
  simp [multivariateSkewNormalPDF_def, hΩ]

/-- Outside the positive-definite cone, `multivariateSkewNormalMeasure` is the zero measure. -/
@[simp] theorem multivariateSkewNormalMeasure_of_not_posDef {Ω : Matrix ι ι ℝ} (hΩ : ¬ Ω.PosDef)
    (ξ α : EuclideanSpace ℝ ι) : multivariateSkewNormalMeasure ξ Ω α = 0 := by
  have h0 := funext (multivariateSkewNormalPDF_of_not_posDef hΩ ξ α)
  simp [multivariateSkewNormalMeasure_def, h0]

/-- The real multivariate skew-normal density is everywhere nonnegative for all parameters. -/
theorem multivariateSkewNormalPDFReal_nonneg (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ)
    (α x : EuclideanSpace ℝ ι) : 0 ≤ multivariateSkewNormalPDFReal ξ Ω α x := by
  by_cases hΩ : Ω.PosDef
  · have := multivariateGaussianPDFReal_nonneg ξ Ω x
    have := cdf_nonneg (gaussianReal 0 1)
      ⟪α, (multivariateSkewNormalScale Ω)⁻¹.toEuclideanLin (x - ξ)⟫
    rw [multivariateSkewNormalPDFReal_of_posDef hΩ]; positivity
  · simp [hΩ]

/-- When `Ω` is positive definite, `multivariateSkewNormalPDFReal ξ Ω α` is strictly positive. -/
theorem multivariateSkewNormalPDFReal_pos {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (ξ α x : EuclideanSpace ℝ ι) : 0 < multivariateSkewNormalPDFReal ξ Ω α x := by
  have := multivariateGaussianPDFReal_pos hΩ.det_pos ξ x
  have := cdf_gaussianReal_pos 0 one_ne_zero
    ⟪α, (multivariateSkewNormalScale Ω)⁻¹.toEuclideanLin (x - ξ)⟫
  rw [multivariateSkewNormalPDFReal_of_posDef hΩ]; positivity

/-- `ENNReal.toReal` recovers `multivariateSkewNormalPDFReal` from `multivariateSkewNormalPDF`. -/
@[simp] theorem toReal_multivariateSkewNormalPDF (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ)
    (α x : EuclideanSpace ℝ ι) :
    (multivariateSkewNormalPDF ξ Ω α x).toReal = multivariateSkewNormalPDFReal ξ Ω α x :=
  ENNReal.toReal_ofReal (multivariateSkewNormalPDFReal_nonneg ξ Ω α x)

/-- The real-valued multivariate skew-normal density is Borel measurable. -/
@[fun_prop] theorem measurable_multivariateSkewNormalPDFReal (ξ : EuclideanSpace ℝ ι)
    (Ω : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    Measurable (multivariateSkewNormalPDFReal ξ Ω α) := by
  by_cases hΩ : Ω.PosDef
  · have hlin : Continuous fun x : EuclideanSpace ℝ ι ↦
        ⟪α, (multivariateSkewNormalScale Ω)⁻¹.toEuclideanLin (x - ξ)⟫ := by
      simp_rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]; fun_prop
    rw [funext (multivariateSkewNormalPDFReal_of_posDef hΩ ξ α)]
    exact (measurable_const.mul (measurable_multivariateGaussianPDFReal ξ Ω)).mul
      ((monotone_cdf (gaussianReal 0 1)).measurable.comp hlin.measurable)
  · rw [funext (multivariateSkewNormalPDFReal_of_not_posDef hΩ ξ α)]; exact measurable_const

/-- The `ℝ≥0∞`-valued multivariate skew-normal density is Borel measurable. -/
@[fun_prop] theorem measurable_multivariateSkewNormalPDF (ξ : EuclideanSpace ℝ ι)
    (Ω : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) : Measurable (multivariateSkewNormalPDF ξ Ω α) :=
  (measurable_multivariateSkewNormalPDFReal ξ Ω α).ennreal_ofReal

/-! ### Integrability, Normalization, HasPDF Bridge, and Zero-Shape Gaussian Case -/
private theorem integrable_multivariateGaussianPDFReal_of_posDef {Ω : Matrix ι ι ℝ}
    (hΩ : Ω.PosDef) (ξ : EuclideanSpace ℝ ι) : Integrable (multivariateGaussianPDFReal ξ Ω) := by
  have hwd := multivariateGaussian_eq_withDensity hΩ ξ; rw [multivariateGaussianPDF_def] at hwd
  exact TauCeti.MeasureTheory.integrable_of_eq_withDensity hwd
    (measurable_multivariateGaussianPDFReal ξ Ω).aemeasurable
    (Filter.Eventually.of_forall (multivariateGaussianPDFReal_nonneg ξ Ω))

private theorem integral_multivariateGaussianPDFReal_of_posDef {Ω : Matrix ι ι ℝ}
    (hΩ : Ω.PosDef) (ξ : EuclideanSpace ℝ ι) : ∫ x, multivariateGaussianPDFReal ξ Ω x = 1 := by
  have h := TauCeti.MeasureTheory.measureReal_withDensity_ofReal
    (Filter.Eventually.of_forall (multivariateGaussianPDFReal_nonneg ξ Ω))
    MeasurableSet.univ.nullMeasurableSet
    (integrable_multivariateGaussianPDFReal_of_posDef hΩ ξ).aemeasurable.restrict
  rw [Measure.restrict_univ, ← multivariateGaussianPDF_def,
    ← multivariateGaussian_eq_withDensity hΩ ξ, probReal_univ] at h; exact h.symm

/-- `multivariateSkewNormalPDFReal ξ Ω α` is Lebesgue integrable on `EuclideanSpace ℝ ι`. -/
theorem integrable_multivariateSkewNormalPDFReal (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ)
    (α : EuclideanSpace ℝ ι) : Integrable (multivariateSkewNormalPDFReal ξ Ω α) := by
  by_cases hΩ : Ω.PosDef
  · refine ((integrable_multivariateGaussianPDFReal_of_posDef hΩ ξ).const_mul 2).mono'
      (measurable_multivariateSkewNormalPDFReal ξ Ω α).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (multivariateSkewNormalPDFReal_nonneg ξ Ω α x),
      multivariateSkewNormalPDFReal_of_posDef hΩ]
    exact mul_le_of_le_one_right
      (mul_nonneg zero_le_two (multivariateGaussianPDFReal_nonneg ξ Ω x)) (cdf_le_one _ _)
  · rw [funext (multivariateSkewNormalPDFReal_of_not_posDef hΩ ξ α)]; exact integrable_zero _ _ _

/-- For positive-definite `Ω`, `multivariateSkewNormalPDFReal ξ Ω α` integrates to `1`. -/
theorem integral_multivariateSkewNormalPDFReal {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (ξ α : EuclideanSpace ℝ ι) : ∫ x, multivariateSkewNormalPDFReal ξ Ω α x = 1 := by
  let g : EuclideanSpace ℝ ι → ℝ := fun u ↦ multivariateSkewNormalPDFReal ξ Ω α (ξ + u)
  have hg : Integrable g := (integrable_multivariateSkewNormalPDFReal ξ Ω α).comp_add_left ξ
  have hshift : ∫ x, multivariateSkewNormalPDFReal ξ Ω α x = ∫ u, g u :=
    (integral_add_left_eq_self (fun x ↦ multivariateSkewNormalPDFReal ξ Ω α x) ξ).symm
  have hsum (u : EuclideanSpace ℝ ι) : g u + g (-u) = 2 * multivariateGaussianPDFReal 0 Ω u := by
    simp only [g, multivariateSkewNormalPDFReal_of_posDef hΩ, multivariateGaussianPDFReal_def,
      add_sub_cancel_left, sub_zero, map_neg, inner_neg_left, inner_neg_right, neg_neg,
      cdf_gaussianReal_zero_one_neg]; ring
  have h2 : 2 * ∫ u, g u = 2 := by
    calc 2 * ∫ u, g u = (∫ u, g u) + ∫ u, g (-u) := by rw [integral_neg_eq_self, two_mul]
      _ = 2 * ∫ u, multivariateGaussianPDFReal 0 Ω u := by
        rw [← integral_add hg hg.comp_neg]; simp_rw [hsum]; exact integral_const_mul 2 _
      _ = 2 := by rw [integral_multivariateGaussianPDFReal_of_posDef hΩ 0, mul_one]
  linarith

/-- Evaluation of `multivariateSkewNormalMeasure` on a measurable set via the real density. -/
theorem multivariateSkewNormalMeasure_apply (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ)
    (α : EuclideanSpace ℝ ι) {A : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A) :
    multivariateSkewNormalMeasure ξ Ω α A =
      ENNReal.ofReal (∫ x in A, multivariateSkewNormalPDFReal ξ Ω α x) := by
  rw [multivariateSkewNormalMeasure_def, withDensity_apply _ hA]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_multivariateSkewNormalPDFReal ξ Ω α).integrableOn
    (Filter.Eventually.of_forall (multivariateSkewNormalPDFReal_nonneg ξ Ω α))).symm

/-- For positive-definite `Ω`, `multivariateSkewNormalMeasure ξ Ω α` is a probability measure. -/
theorem isProbabilityMeasure_multivariateSkewNormalMeasure {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (ξ α : EuclideanSpace ℝ ι) : IsProbabilityMeasure (multivariateSkewNormalMeasure ξ Ω α) :=
  ⟨by rw [multivariateSkewNormalMeasure_apply ξ Ω α MeasurableSet.univ, Measure.restrict_univ,
    integral_multivariateSkewNormalPDFReal hΩ ξ α, ENNReal.ofReal_one]⟩

/-- A random vector with law `multivariateSkewNormalMeasure ξ Ω α` has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_multivariateSkewNormalMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {X : Ω₀ → EuclideanSpace ℝ ι} {ξ : EuclideanSpace ℝ ι} {Ω : Matrix ι ι ℝ}
    {α : EuclideanSpace ℝ ι} (hX : HasLaw X (multivariateSkewNormalMeasure ξ Ω α) P) :
    HasPDF X P :=
  hX.hasPDF (measurable_multivariateSkewNormalPDF ξ Ω α).aemeasurable

/-- If `X` has law `multivariateSkewNormalMeasure ξ Ω α`, its `pdf` is the skew-normal density. -/
theorem pdf_eq_multivariateSkewNormalPDF_of_hasLaw {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {X : Ω₀ → EuclideanSpace ℝ ι} {ξ : EuclideanSpace ℝ ι} {Ω : Matrix ι ι ℝ}
    {α : EuclideanSpace ℝ ι} (hX : HasLaw X (multivariateSkewNormalMeasure ξ Ω α) P) :
    pdf X P =ᵐ[volume] multivariateSkewNormalPDF ξ Ω α :=
  hX.pdf_eq (measurable_multivariateSkewNormalPDF ξ Ω α).aemeasurable

/-- Radon–Nikodym derivative of `multivariateSkewNormalMeasure ξ Ω α` against Lebesgue measure. -/
theorem rnDeriv_multivariateSkewNormalMeasure (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ)
    (α : EuclideanSpace ℝ ι) : (multivariateSkewNormalMeasure ξ Ω α).rnDeriv volume =ᵐ[volume]
      multivariateSkewNormalPDF ξ Ω α :=
  Measure.rnDeriv_withDensity volume (measurable_multivariateSkewNormalPDF ξ Ω α)

/-- At zero slant (`α = 0`) and positive-definite `Ω`, the density equals `φ_{ξ, Ω}`. -/
theorem multivariateSkewNormalPDFReal_zero_shape {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (ξ x : EuclideanSpace ℝ ι) :
    multivariateSkewNormalPDFReal ξ Ω 0 x = multivariateGaussianPDFReal ξ Ω x := by
  rw [multivariateSkewNormalPDFReal_of_posDef hΩ, inner_zero_left,
    cdf_gaussianReal_self 0 one_ne_zero]; ring

/-- At `α = 0` and positive-definite `Ω`, the measure equals `multivariateGaussian ξ Ω`. -/
theorem multivariateSkewNormalMeasure_zero_shape {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (ξ : EuclideanSpace ℝ ι) :
    multivariateSkewNormalMeasure ξ Ω 0 = multivariateGaussian ξ Ω := by
  rw [multivariateSkewNormalMeasure_def, multivariateGaussian_eq_withDensity hΩ]
  exact withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    rw [multivariateSkewNormalPDF_def, multivariateSkewNormalPDFReal_zero_shape hΩ,
      multivariateGaussianPDF_def])

/-! ### Sherman–Morrison and Determinant Identities for Rank-One Updates -/

private theorem inner_toEuclideanLin_symm {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (x y : EuclideanSpace ℝ ι) : ⟪S.toEuclideanLin x, y⟫ = ⟪x, S.toEuclideanLin y⟫ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hS.eq]

private theorem inner_inv_posDef_nonneg {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef)
    (b : EuclideanSpace ℝ ι) : 0 ≤ ⟪b, Ψ⁻¹.toEuclideanLin b⟫ := by
  simpa [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using
    hΨ.inv.posSemidef.dotProduct_mulVec_nonneg b.ofLp

private theorem one_add_inner_inv_pos {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef)
    (b : EuclideanSpace ℝ ι) : 0 < 1 + ⟪b, Ψ⁻¹.toEuclideanLin b⟫ :=
  add_pos_of_pos_of_nonneg zero_lt_one (inner_inv_posDef_nonneg hΨ b)

private theorem toEuclideanLin_vecMulVec (u v x : EuclideanSpace ℝ ι) :
    (Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin x = ⟪v, x⟫ • u := by
  ext i; simp only [Matrix.toLpLin_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem toEuclideanLin_mul_inv {A : Matrix ι ι ℝ} (hA : 0 < A.det)
    (x : EuclideanSpace ℝ ι) : A.toEuclideanLin (A⁻¹.toEuclideanLin x) = x := by
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.ne')
  calc A.toEuclideanLin (A⁻¹.toEuclideanLin x) = (A * A⁻¹).toEuclideanLin x := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    _ = x := by simp [hmul]

/-- **Sherman–Morrison formula** for positive-definite `Ψ` perturbed by `b bᵀ`. -/
theorem inv_add_vecMulVec_posDef {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) (b : EuclideanSpace ℝ ι) :
    (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)⁻¹ = Ψ⁻¹ - (1 + ⟪b, Ψ⁻¹.toEuclideanLin b⟫)⁻¹ •
      Matrix.vecMulVec (Ψ⁻¹.toEuclideanLin b).ofLp (Ψ⁻¹.toEuclideanLin b).ofLp := by
  set Ω := Ψ + Matrix.vecMulVec b.ofLp b.ofLp; set u := Ψ⁻¹.toEuclideanLin b
  set κ : ℝ := 1 + ⟪b, u⟫; have hκ : κ ≠ 0 := (one_add_inner_inv_pos hΨ b).ne'
  set M := Ψ⁻¹ - κ⁻¹ • Matrix.vecMulVec u.ofLp u.ofLp
  suffices hΩM : Ω * M = 1 from Matrix.inv_eq_right_inv hΩM
  apply Matrix.toEuclideanLin.injective; ext x i
  have hbu : ⟪b, Ψ⁻¹.toEuclideanLin x⟫ = ⟪u, x⟫ :=
    (inner_toEuclideanLin_symm hΨ.inv.isHermitian b x).symm
  have hMx : M.toEuclideanLin x = Ψ⁻¹.toEuclideanLin x - (κ⁻¹ * ⟪u, x⟫) • u := by
    simp [M, map_sub, map_smul, toEuclideanLin_vecMulVec, smul_smul]
  have hΩMx : (Ω * M).toEuclideanLin x = Ψ.toEuclideanLin (M.toEuclideanLin x) +
      (Matrix.vecMulVec b.ofLp b.ofLp).toEuclideanLin (M.toEuclideanLin x) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Ω]
  rw [show (1 : Matrix ι ι ℝ).toEuclideanLin x = x by simp, hΩMx, hMx, map_sub, map_smul,
    toEuclideanLin_mul_inv hΨ.det_pos x, toEuclideanLin_mul_inv hΨ.det_pos b,
    toEuclideanLin_vecMulVec, inner_sub_right, inner_smul_right, hbu]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show ⟪b, u⟫ = κ - 1 by simp [κ]]; field_simp [hκ]; ring

/-- Action of `(Ψ + b bᵀ)⁻¹` on the update vector `b`. -/
theorem toEuclideanLin_inv_add_vecMulVec_self {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef)
    (b : EuclideanSpace ℝ ι) : (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)⁻¹.toEuclideanLin b =
      (1 + ⟪b, Ψ⁻¹.toEuclideanLin b⟫)⁻¹ • Ψ⁻¹.toEuclideanLin b := by
  set u := Ψ⁻¹.toEuclideanLin b; set κ : ℝ := 1 + ⟪b, u⟫
  have hκ : κ ≠ 0 := (one_add_inner_inv_pos hΨ b).ne'
  rw [inv_add_vecMulVec_posDef hΨ b, show 1 + ⟪b, Ψ⁻¹.toEuclideanLin b⟫ = κ from rfl,
    show Ψ⁻¹.toEuclideanLin b = u from rfl, map_sub Matrix.toEuclideanLin,
    map_smul Matrix.toEuclideanLin, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_vecMulVec, smul_smul, show ⟪u, b⟫ = κ - 1 by rw [real_inner_comm]; simp [κ, u]]
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hκ]; ring

/-- Complement identity `1 - ⟪b, (Ψ + b bᵀ)⁻¹ b⟫ = (1 + ⟪b, Ψ⁻¹ b⟫)⁻¹`. -/
theorem one_sub_inner_inv_add_vecMulVec {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef)
    (b : EuclideanSpace ℝ ι) : 1 - ⟪b, (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)⁻¹.toEuclideanLin b⟫ =
      (1 + ⟪b, Ψ⁻¹.toEuclideanLin b⟫)⁻¹ := by
  set κ : ℝ := 1 + ⟪b, Ψ⁻¹.toEuclideanLin b⟫; have hκ : κ ≠ 0 := (one_add_inner_inv_pos hΨ b).ne'
  rw [toEuclideanLin_inv_add_vecMulVec_self hΨ b, inner_smul_right,
    show ⟪b, Ψ⁻¹.toEuclideanLin b⟫ = κ - 1 by simp [κ]]; field_simp [hκ]; ring

/-- For positive-definite `Ψ`, the quadratic form `⟪b, (Ψ + b bᵀ)⁻¹ b⟫` is strictly below `1`. -/
theorem inner_inv_add_vecMulVec_lt_one {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef)
    (b : EuclideanSpace ℝ ι) : ⟪b, (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)⁻¹.toEuclideanLin b⟫ < 1 :=
  by linarith [inv_pos.mpr (one_add_inner_inv_pos hΨ b), one_sub_inner_inv_add_vecMulVec hΨ b]

/-- **Matrix determinant lemma**: `det(Ψ + b bᵀ) = det(Ψ) * (1 + ⟪b, Ψ⁻¹ b⟫)`. -/
theorem det_add_vecMulVec_posDef {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) (b : EuclideanSpace ℝ ι) :
    (Ψ + Matrix.vecMulVec b.ofLp b.ofLp).det = Ψ.det * (1 + ⟪b, Ψ⁻¹.toEuclideanLin b⟫) := by
  have hrep : Matrix.vecMulVec b.ofLp b.ofLp =
      Matrix.replicateCol Unit b.ofLp * Matrix.replicateRow Unit b.ofLp := by
    ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [hrep, Matrix.det_add_replicateCol_mul_replicateRow (ι := Unit)
      (isUnit_iff_ne_zero.mpr hΨ.det_pos.ne')]; congr 1; rw [Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, RCLike.conj_to_real]
  congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    mul_rotate (b.ofLp i) (Ψ⁻¹ i j) (b.ofLp j)

/-! ### Azzalini Half-Normal Convolution Representation -/

private theorem inner_scale_toEuclideanLin_inv_scale {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (y w : EuclideanSpace ℝ ι) : ⟪(multivariateSkewNormalScale Ω).toEuclideanLin y,
      (multivariateSkewNormalScale Ω)⁻¹.toEuclideanLin w⟫ = ⟪y, w⟫ := by
  have hsymm : (multivariateSkewNormalScale Ω).IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [multivariateSkewNormalScale, hij, eq_comm]
  have hdet : 0 < (multivariateSkewNormalScale Ω).det := by
    rw [multivariateSkewNormalScale_def, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr hΩ.diag_pos
  rw [inner_toEuclideanLin_symm hsymm, toEuclideanLin_mul_inv hdet w]

private theorem gaussianPDFReal_mul_multivariateGaussianPDFReal_abs {Ψ : Matrix ι ι ℝ}
    (hΨ : Ψ.PosDef) (ξ b x : EuclideanSpace ℝ ι) (z : ℝ) :
    gaussianPDFReal 0 1 z * multivariateGaussianPDFReal (ξ + |z| • b) Ψ x =
      multivariateGaussianPDFReal ξ (Ψ + Matrix.vecMulVec b.ofLp b.ofLp) x *
        gaussianPDFReal ⟪(Ψ + Matrix.vecMulVec b.ofLp b.ofLp)⁻¹.toEuclideanLin b, x - ξ⟫
          (⟨1 - ⟪b, (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)⁻¹.toEuclideanLin b⟫,
            (sub_pos.mpr (inner_inv_add_vecMulVec_lt_one hΨ b)).le⟩ : ℝ≥0) |z| := by
  set Ω := Ψ + Matrix.vecMulVec b.ofLp b.ofLp; have hΩ := posDef_add_vecMulVec hΨ b.ofLp
  set w := x - ξ; set κ : ℝ := 1 + ⟪b, Ψ⁻¹.toEuclideanLin b⟫
  have hκ_pos : 0 < κ := one_add_inner_inv_pos hΨ b; have hκ_ne : κ ≠ 0 := hκ_pos.ne'
  set v : ℝ := 1 - ⟪b, Ω⁻¹.toEuclideanLin b⟫
  have hv_eq : v = κ⁻¹ := one_sub_inner_inv_add_vecMulVec hΨ b
  have hv_pos : 0 < v := hv_eq ▸ inv_pos.mpr hκ_pos; set m_x : ℝ := ⟪Ω⁻¹.toEuclideanLin b, w⟫
  have hm_eq : m_x = κ⁻¹ * ⟪w, Ψ⁻¹.toEuclideanLin b⟫ := by
    rw [show m_x = ⟪Ω⁻¹.toEuclideanLin b, w⟫ from rfl, toEuclideanLin_inv_add_vecMulVec_self hΨ b,
      inner_smul_left, RCLike.conj_to_real, real_inner_comm (Ψ⁻¹.toEuclideanLin b) w]
  have hquad_Ω : ⟪w, Ω⁻¹.toEuclideanLin w⟫ =
      ⟪w, Ψ⁻¹.toEuclideanLin w⟫ - κ⁻¹ * ⟪w, Ψ⁻¹.toEuclideanLin b⟫ ^ 2 := by
    have hlin : Ω⁻¹.toEuclideanLin w =
        Ψ⁻¹.toEuclideanLin w - (κ⁻¹ * ⟪Ψ⁻¹.toEuclideanLin b, w⟫) • Ψ⁻¹.toEuclideanLin b := by
      rw [show Ω = Ψ + Matrix.vecMulVec b.ofLp b.ofLp from rfl, inv_add_vecMulVec_posDef hΨ b,
        map_sub Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin, LinearMap.sub_apply,
        LinearMap.smul_apply, toEuclideanLin_vecMulVec, smul_smul]
    rw [hlin, inner_sub_right, inner_smul_right, real_inner_comm (Ψ⁻¹.toEuclideanLin b) w]; ring
  have hquad_shift : ⟪x - (ξ + |z| • b), Ψ⁻¹.toEuclideanLin (x - (ξ + |z| • b))⟫ =
      ⟪w, Ψ⁻¹.toEuclideanLin w⟫ - 2 * |z| * ⟪w, Ψ⁻¹.toEuclideanLin b⟫ +
        |z| ^ 2 * ⟪b, Ψ⁻¹.toEuclideanLin b⟫ := by
    rw [show x - (ξ + |z| • b) = w - |z| • b by simp [w, sub_add_eq_sub_sub], map_sub, map_smul,
      inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      ← inner_toEuclideanLin_symm hΨ.inv.isHermitian b w,
      real_inner_comm (Ψ⁻¹.toEuclideanLin b) w]; ring
  have hexp_eq : -z ^ 2 / 2 + (-⟪x - (ξ + |z| • b), Ψ⁻¹.toEuclideanLin (x - (ξ + |z| • b))⟫ / 2) =
      -⟪w, Ω⁻¹.toEuclideanLin w⟫ / 2 + (-(|z| - m_x) ^ 2 / (2 * v)) := by
    rw [(sq_abs z).symm, hquad_shift, hquad_Ω, hm_eq, hv_eq,
      show ⟪b, Ψ⁻¹.toEuclideanLin b⟫ = κ - 1 by simp [κ]]; field_simp [hκ_ne]; ring
  have hdet : Ψ.det ^ (-(1 : ℝ) / 2) = Ω.det ^ (-(1 : ℝ) / 2) * (√v)⁻¹ := by
    have hΨdet_eq : Ψ.det = Ω.det * v := by
      rw [det_add_vecMulVec_posDef hΨ b, hv_eq, mul_assoc, mul_inv_cancel₀ hκ_ne, mul_one]
    rw [hΨdet_eq, Real.mul_rpow hΩ.det_pos.le hv_pos.le, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hv_pos.le]; congr 2; ring
  have hsqrt_mul : (√(2 * π * v))⁻¹ = (√(2 * π))⁻¹ * (√v)⁻¹ := by
    rw [Real.sqrt_mul (by positivity), mul_inv]
  let vnn : ℝ≥0 := ⟨v, hv_pos.le⟩; have hvnn_coe : (vnn : ℝ) = v := rfl
  change gaussianPDFReal 0 1 z * multivariateGaussianPDFReal (ξ + |z| • b) Ψ x =
    multivariateGaussianPDFReal ξ Ω x * gaussianPDFReal m_x vnn |z|
  simp only [gaussianPDFReal, multivariateGaussianPDFReal_def, NNReal.coe_one, hvnn_coe, mul_one,
    sub_zero, show x - ξ = w from rfl]
  rw [hsqrt_mul, hdet, mul_mul_mul_comm, mul_mul_mul_comm _ (Real.exp _), ← Real.exp_add,
    ← Real.exp_add, hexp_eq]; ring

private theorem lintegral_gaussianPDF_mul_multivariateGaussianPDF_abs {Ψ : Matrix ι ι ℝ}
    (hΨ : Ψ.PosDef) (ξ b x : EuclideanSpace ℝ ι) :
    ∫⁻ z, gaussianPDF 0 1 z * multivariateGaussianPDF (ξ + |z| • b) Ψ x =
      multivariateSkewNormalPDF ξ (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)
        ((√(1 - ⟪b, (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)⁻¹.toEuclideanLin b⟫))⁻¹ •
          (multivariateSkewNormalScale (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)).toEuclideanLin
            ((Ψ + Matrix.vecMulVec b.ofLp b.ofLp)⁻¹.toEuclideanLin b)) x := by
  set Ω := Ψ + Matrix.vecMulVec b.ofLp b.ofLp; have hΩ := posDef_add_vecMulVec hΨ b.ofLp
  set v : ℝ := 1 - ⟪b, Ω⁻¹.toEuclideanLin b⟫
  have hv_pos : 0 < v := sub_pos.mpr (inner_inv_add_vecMulVec_lt_one hΨ b)
  let vnn : ℝ≥0 := ⟨v, hv_pos.le⟩; have hvnn_ne : vnn ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  set m_x : ℝ := ⟪Ω⁻¹.toEuclideanLin b, x - ξ⟫
  have hint : Integrable fun z : ℝ ↦
      gaussianPDFReal 0 1 z * multivariateGaussianPDFReal (ξ + |z| • b) Ψ x := by
    have hcont : Continuous fun z : ℝ ↦ multivariateGaussianPDFReal (ξ + |z| • b) Ψ x := by
      simp_rw [multivariateGaussianPDFReal_def, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]; fun_prop
    refine (integrable_gaussianPDFReal 0 1).mul_bdd
      (c := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Ψ.det ^ (-(1 : ℝ) / 2))
      hcont.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _),
      multivariateGaussianPDFReal_def]
    exact mul_le_of_le_one_right
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hΨ.det_pos.le _))
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (inner_inv_posDef_nonneg hΨ _)) zero_le_two))
  simp_rw [gaussianPDF, multivariateGaussianPDF_def,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun z ↦
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (multivariateGaussianPDFReal_nonneg _ _ _))]
  simp_rw [gaussianPDFReal_mul_multivariateGaussianPDFReal_abs hΨ ξ b x]
  rw [integral_const_mul, integral_comp_abs (f := gaussianPDFReal m_x vnn),
    integral_Ioi_gaussianPDFReal_eq_cdf m_x hvnn_ne 0, sub_zero,
    multivariateSkewNormalPDF_of_posDef hΩ]; congr 1
  have hinner : ⟪(√v)⁻¹ • (multivariateSkewNormalScale Ω).toEuclideanLin (Ω⁻¹.toEuclideanLin b),
      (multivariateSkewNormalScale Ω)⁻¹.toEuclideanLin (x - ξ)⟫ = m_x / √v := by
    rw [inner_smul_left, RCLike.conj_to_real, inner_scale_toEuclideanLin_inv_scale hΩ,
      div_eq_inv_mul]
  rw [show (vnn : ℝ) = v from rfl, hinner, show Ψ + Matrix.vecMulVec b.ofLp b.ofLp = Ω from rfl]
  ring

/-- **Azzalini's half-normal additive convolution theorem** (measure pushforward form). -/
theorem map_foldedNormal_prod_multivariateGaussian_eq_multivariateSkewNormalMeasure
    {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) (ξ b : EuclideanSpace ℝ ι) :
    ((foldedNormalMeasure 0 1).prod (multivariateGaussian 0 Ψ)).map
        (fun p : ℝ × EuclideanSpace ℝ ι ↦ ξ + p.1 • b + p.2) =
      multivariateSkewNormalMeasure ξ (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)
        ((√(1 - ⟪b, (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)⁻¹.toEuclideanLin b⟫))⁻¹ •
          (multivariateSkewNormalScale (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)).toEuclideanLin
            ((Ψ + Matrix.vecMulVec b.ofLp b.ofLp)⁻¹.toEuclideanLin b)) := by
  have hfn : foldedNormalMeasure 0 1 = (gaussianReal 0 1).map (|·|) := by
    simpa using foldedNormalMeasure_of_scale_pos (m := 0) zero_lt_one
  let F : ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun p ↦ ξ + |p.1| • b + p.2
  have hF : Measurable F := by fun_prop
  have habs : Measurable (|·| : ℝ → ℝ) := (continuous_abs (G := ℝ)).measurable
  have hprod_map : ((foldedNormalMeasure 0 1).prod (multivariateGaussian 0 Ψ)).map
      (fun p : ℝ × EuclideanSpace ℝ ι ↦ ξ + p.1 • b + p.2) =
      ((gaussianReal 0 1).prod (multivariateGaussian 0 Ψ)).map F := by
    have hprod : ((gaussianReal 0 1).map (|·|)).prod (multivariateGaussian 0 Ψ) =
        ((gaussianReal 0 1).prod (multivariateGaussian 0 Ψ)).map (Prod.map (|·|) id) := by
      conv_lhs => rw [← Measure.map_id (μ := multivariateGaussian 0 Ψ)]
      exact Measure.map_prod_map _ _ habs measurable_id
    rw [hfn, hprod, Measure.map_map (by fun_prop) (habs.prodMap measurable_id)]; rfl
  rw [hprod_map]; ext A hA
  rw [Measure.map_apply hF hA, Measure.prod_apply (hF hA), multivariateSkewNormalMeasure_def,
    withDensity_apply _ hA]
  have hslice (z : ℝ) : multivariateGaussian 0 Ψ (Prod.mk z ⁻¹' (F ⁻¹' A)) =
      ∫⁻ x in A, multivariateGaussianPDF (ξ + |z| • b) Ψ x := by
    have hmap_z : (multivariateGaussian 0 Ψ).map (fun u ↦ ξ + |z| • b + u) =
        multivariateGaussian (ξ + |z| • b) Ψ := by
      simpa using map_add_smul_multivariateGaussian 0 hΨ.posSemidef (ξ + |z| • b) 1
    rw [← withDensity_apply _ hA, ← multivariateGaussian_eq_withDensity hΨ (ξ + |z| • b),
      ← hmap_z, Measure.map_apply (by fun_prop) hA]; rfl
  simp_rw [hslice]
  have hmeas_joint : Measurable fun p : ℝ × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDF (ξ + |p.1| • b) Ψ p.2 := by
    have hcont : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦
        multivariateGaussianPDFReal (ξ + |p.1| • b) Ψ p.2 := by
      simp_rw [multivariateGaussianPDFReal_def, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]; fun_prop
    simp_rw [multivariateGaussianPDF_def]; exact hcont.measurable.ennreal_ofReal
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF 0 1) hmeas_joint.lintegral_prod_right']
  simp_rw [Pi.mul_apply, ← lintegral_const_mul' _ _ gaussianPDF_ne_top]
  rw [lintegral_lintegral_swap
    (((measurable_gaussianPDF 0 1).comp measurable_fst).mul hmeas_joint).aemeasurable]
  exact setLIntegral_congr_fun hA fun x _ ↦
    lintegral_gaussianPDF_mul_multivariateGaussianPDF_abs hΨ ξ b x

/-- **Azzalini's half-normal convolution theorem** for independent random variables. -/
theorem hasLaw_multivariateSkewNormalMeasure_of_indepFun {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {X₂ : Ω₀ → ℝ} {U : Ω₀ → EuclideanSpace ℝ ι} {Ψ : Matrix ι ι ℝ}
    (hΨ : Ψ.PosDef) (hX₂ : HasLaw X₂ (foldedNormalMeasure 0 1) P)
    (hU : HasLaw U (multivariateGaussian 0 Ψ) P) (hindep : X₂ ⟂ᵢ[P] U)
    (ξ b : EuclideanSpace ℝ ι) : HasLaw (fun ω ↦ ξ + X₂ ω • b + U ω)
      (multivariateSkewNormalMeasure ξ (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)
        ((√(1 - ⟪b, (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)⁻¹.toEuclideanLin b⟫))⁻¹ •
          (multivariateSkewNormalScale (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)).toEuclideanLin
            ((Ψ + Matrix.vecMulVec b.ofLp b.ofLp)⁻¹.toEuclideanLin b))) P :=
  have := hU.isProbabilityMeasure
  (HasLaw.mk (by fun_prop)
    (map_foldedNormal_prod_multivariateGaussian_eq_multivariateSkewNormalMeasure hΨ ξ b)).fun_comp
    (hindep.hasLaw_prod hX₂ hU)

/-- **Unit-diagonal specialization** of Azzalini's half-normal convolution theorem. -/
theorem hasLaw_multivariateSkewNormalMeasure_of_indepFun_of_diag_one {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P : Measure Ω₀} {X₂ : Ω₀ → ℝ} {U : Ω₀ → EuclideanSpace ℝ ι}
    {Ψ : Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι} (hΨ : Ψ.PosDef)
    (hdiag : ∀ i, (Ψ + Matrix.vecMulVec b.ofLp b.ofLp) i i = 1)
    (hX₂ : HasLaw X₂ (foldedNormalMeasure 0 1) P)
    (hU : HasLaw U (multivariateGaussian 0 Ψ) P) (hindep : X₂ ⟂ᵢ[P] U) (ξ : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ ξ + X₂ ω • b + U ω)
      (multivariateSkewNormalMeasure ξ (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)
        ((√(1 - ⟪b, (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)⁻¹.toEuclideanLin b⟫))⁻¹ •
          (Ψ + Matrix.vecMulVec b.ofLp b.ofLp)⁻¹.toEuclideanLin b)) P := by
  simpa [multivariateSkewNormalScale_of_diag_one hdiag] using
    hasLaw_multivariateSkewNormalMeasure_of_indepFun hΨ hX₂ hU hindep ξ b

/-! ### Concrete Planar Witnesses and Boundary Sharpness -/
/-- Non-degenerate planar (`Fin 2`) witness: `Ψ = diag(3/4, 1)` and `b = (1/2, 0)` produce
`Ω = 1`, `α ≠ 0`, strict density asymmetry, and separation from `multivariateGaussian 0 Ω`. -/
theorem multivariateSkewNormalMeasure_fin_two_witness :
    let Ψ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 4, 1]
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Ψ + Matrix.vecMulVec b.ofLp b.ofLp
    let α := (√(1 - ⟪b, Ω⁻¹.toEuclideanLin b⟫))⁻¹ • Ω⁻¹.toEuclideanLin b
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    Ψ.PosDef ∧ Ω = 1 ∧ α ≠ 0 ∧ IsProbabilityMeasure (multivariateSkewNormalMeasure 0 Ω α) ∧
      multivariateSkewNormalPDFReal 0 Ω α (-e₀) < multivariateSkewNormalPDFReal 0 Ω α e₀ ∧
      multivariateSkewNormalMeasure 0 Ω α ≠ multivariateGaussian 0 Ω := by
  intro Ψ b Ω α e₀
  have hΨ : Ψ.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hΩ_eq : Ω = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ω, Ψ, b, Matrix.vecMulVec_apply]; norm_num
  have hΩ : Ω.PosDef := hΩ_eq ▸ Matrix.PosDef.one
  have hdiag : ∀ i : Fin 2, Ω i i = 1 := fun i ↦ by rw [hΩ_eq]; simp
  have hα_pos : 0 < α 0 := by
    have hb2 : ⟪b, Ω⁻¹.toEuclideanLin b⟫ = 1 / 4 := by rw [hΩ_eq]; simp [b]; norm_num
    have hα_0 : α 0 = (√(3 / 4 : ℝ))⁻¹ * (1 / 2) := by
      simp only [α, hb2]; rw [hΩ_eq]; simp [b]; norm_num
    rw [hα_0]; positivity
  have hg_even (x : EuclideanSpace ℝ (Fin 2)) :
      multivariateGaussianPDFReal 0 Ω (-x) = multivariateGaussianPDFReal 0 Ω x := by
    simp only [multivariateGaussianPDFReal_def, sub_zero, map_neg, inner_neg_left,
      inner_neg_right, neg_neg]
  have hasym : multivariateSkewNormalPDFReal 0 Ω α (-e₀) <
      multivariateSkewNormalPDFReal 0 Ω α e₀ := by
    rw [multivariateSkewNormalPDFReal_of_posDef_of_diag_one hΩ hdiag,
      multivariateSkewNormalPDFReal_of_posDef_of_diag_one hΩ hdiag, hg_even e₀]
    have hg_pos := multivariateGaussianPDFReal_pos hΩ.det_pos 0 e₀
    rw [show ⟪α, e₀ - 0⟫ = α 0 by simp [e₀, EuclideanSpace.inner_single_right],
      show ⟪α, -e₀ - 0⟫ = -α 0 by simp [e₀, EuclideanSpace.inner_single_right]]
    exact mul_lt_mul_of_pos_left (strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith))
      (by positivity)
  refine ⟨hΨ, hΩ_eq, fun h ↦ by simp [h] at hα_pos,
    isProbabilityMeasure_multivariateSkewNormalMeasure hΩ 0 α, hasym, fun heq ↦ ?_⟩
  rw [multivariateSkewNormalMeasure_def, multivariateGaussian_eq_withDensity hΩ 0,
    show multivariateSkewNormalPDF 0 Ω α =
      fun x ↦ ENNReal.ofReal (multivariateSkewNormalPDFReal 0 Ω α x) from rfl,
    multivariateGaussianPDF_def] at heq
  have hcont_sn : Continuous (multivariateSkewNormalPDFReal 0 Ω α) := by
    have : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
    rw [funext (multivariateSkewNormalPDFReal_of_posDef_of_diag_one hΩ hdiag 0 α)]
    simp_rw [multivariateGaussianPDFReal_def, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]; fun_prop
  have hcont_g : Continuous (multivariateGaussianPDFReal 0 Ω) := by
    simp_rw [multivariateGaussianPDFReal_def, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]; fun_prop
  have hfun_eq := MeasureTheory.continuous_eq_of_withDensity_ofReal_eq hcont_sn hcont_g
    (multivariateSkewNormalPDFReal_nonneg 0 Ω α) (multivariateGaussianPDFReal_nonneg 0 Ω) heq
  linarith [congrFun hfun_eq e₀, congrFun hfun_eq (-e₀), hg_even e₀]

/-- Boundary sharpness on `Fin 2`: `0` is not positive definite and yields the zero measure. -/
theorem multivariateSkewNormalMeasure_fin_two_zero_sharpness (ξ α : EuclideanSpace ℝ (Fin 2)) :
    ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧ multivariateSkewNormalMeasure ξ 0 α = 0 ∧
      ¬ IsProbabilityMeasure (multivariateSkewNormalMeasure ξ 0 α) := by
  have hnot : ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := fun h ↦ by
    have hpos := h.diag_pos (i := (0 : Fin 2)); simp at hpos
  have hmeas := multivariateSkewNormalMeasure_of_not_posDef hnot ξ α
  refine ⟨hnot, hmeas, fun hprob ↦ ?_⟩
  rw [hmeas] at hprob; have huniv := hprob.measure_univ; simp at huniv
end ProbabilityTheory
