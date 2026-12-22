module

public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import Mathlib.Probability.Distributions.Gaussian.Fernique
import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Probability.HasLaw

/-!
# Multivariate Generalized Asymmetric Laplace and Asymmetric Laplace Distributions

This module defines the multivariate generalized asymmetric Laplace distribution
`\mathcal{GAL}_\iota(\mu, S, \lambda)` (`ProbabilityTheory.multivariateGenAsymmetricLaplaceMeasure`)
and its shape-one specialization `\mathcal{AL}_\iota(\mu, S)`
(`ProbabilityTheory.multivariateAsymmetricLaplaceMeasure`) on `EuclideanSpace ℝ ι` for a finite
index type `ι`, defined via the Gamma–Gaussian scale mixture `W • μ + Real.sqrt W • Z` with
independent `W ~ gammaMeasure lam 1` and `Z ~ multivariateGaussian 0 S`.

## Main declarations

* `ProbabilityTheory.multivariateGenAsymmetricLaplacePDFReal`,
  `ProbabilityTheory.multivariateGenAsymmetricLaplacePDF`,
  `ProbabilityTheory.multivariateAsymmetricLaplacePDFReal`,
  `ProbabilityTheory.multivariateAsymmetricLaplacePDF`: real- and `ℝ≥0∞`-valued Lebesgue densities.
* `ProbabilityTheory.multivariateGenAsymmetricLaplaceMeasure`,
  `ProbabilityTheory.multivariateAsymmetricLaplaceMeasure`,
  `ProbabilityTheory.IndepFun.hasLaw_multivariateGenAsymmetricLaplaceMeasure`,
  `ProbabilityTheory.identDistrib_scaleMixture_of_hasLaw_multivariateGenAsymmetricLaplaceMeasure`:
  scale-mixture measures, probability-measure characterizations, and stochastic representations.
* `ProbabilityTheory.charFun_multivariateGenAsymmetricLaplaceMeasure`,
  `ProbabilityTheory.charFun_multivariateGenAsymmetricLaplaceMeasure_eq_one_div`,
  `ProbabilityTheory.hasLaw_multivariateGenAsymmetricLaplaceMeasure_iff_charFun`,
  `ProbabilityTheory.charFun_multivariateAsymmetricLaplaceMeasure`,
  `ProbabilityTheory.hasLaw_multivariateAsymmetricLaplaceMeasure_iff_charFun`: characteristic
  functions and Fourier uniqueness.
* `ProbabilityTheory.memLp_id_multivariateGenAsymmetricLaplaceMeasure`,
  `ProbabilityTheory.integrable_id_multivariateGenAsymmetricLaplaceMeasure`,
  `ProbabilityTheory.integral_id_multivariateGenAsymmetricLaplaceMeasure`,
  `ProbabilityTheory.covMatrix_multivariateGenAsymmetricLaplaceMeasure`: `L²` integrability,
  mean `lam • μ`, and covariance `lam • (S + Matrix.vecMulVec μ.ofLp μ.ofLp)`.
* `ProbabilityTheory.map_toEuclideanLin_multivariateGenAsymmetricLaplaceMeasure`,
  `ProbabilityTheory.map_toEuclideanLin_multivariateAsymmetricLaplaceMeasure`: linear closure.
* `ProbabilityTheory.multivariateGenAsymmetricLaplaceMeasure_eq_withDensity`,
  `ProbabilityTheory.integral_multivariateGenAsymmetricLaplacePDFReal_eq_one`,
  `ProbabilityTheory.hasPDF_of_hasLaw_multivariateGenAsymmetricLaplaceMeasure`,
  `ProbabilityTheory.pdf_eq_multivariateGenAsymmetricLaplacePDF_of_hasLaw`,
  `ProbabilityTheory.rnDeriv_multivariateGenAsymmetricLaplaceMeasure`,
  `ProbabilityTheory.hasLaw_multivariateGenAsymmetricLaplaceMeasure_iff_pdf`: Lebesgue density
  identification via generalized inverse Gaussian disintegration.
* `ProbabilityTheory.witnessGALMatrix_posDef`, `ProbabilityTheory.witnessGAL_properties`:
  concrete non-diagonal `Fin 2` non-vacuity witness.

## References

* Yurii Yurchenko, *Matrix variate and tensor variate Laplace distributions*, arXiv:2104.05669
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Private algebraic and analytic helper lemmas -/

private lemma besselK_nonneg (ν x : ℝ) : 0 ≤ Real.besselK ν x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [Real.besselK_def,
      integral_undef (Real.not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos ν hx)]
  · exact (Real.besselK_pos ν hx).le

private lemma measurable_besselK_right (ν : ℝ) : Measurable (Real.besselK ν) := by
  have h : Real.besselK ν = fun x ↦
      ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) :=
    funext (Real.besselK_def ν)
  rw [h]
  exact (show Continuous fun q : ℝ × ℝ ↦
      Real.exp (-q.1 * Real.cosh q.2) * Real.cosh (ν * q.2) by fun_prop)
    |>.stronglyMeasurable.integral_prod_right.measurable

private lemma inv_posSemidef_quad_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef) (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ S⁻¹ *ᵥ v := by simpa using hS.inv.posSemidef.dotProduct_mulVec_nonneg v

private lemma inv_posDef_quad_pos {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) : 0 < x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (by ext i; exact congrFun h i)
  simpa using hS.inv.dotProduct_mulVec_pos hx'

private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix ι ι ℝ)
    (u v : EuclideanSpace ℝ ι) : ⟪u, M.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma inv_quad_symm {S : Matrix ι ι ℝ} (hS : S.PosDef) (u v : ι → ℝ) :
    u ⬝ᵥ S⁻¹ *ᵥ v = v ⬝ᵥ S⁻¹ *ᵥ u := by
  have hsymm : S⁻¹ᵀ = S⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  rw [Matrix.dotProduct_mulVec u S⁻¹ v, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]

private lemma smul_matrix_inv {S : Matrix ι ι ℝ} (hS : S.PosDef) {w : ℝ} (hw : w ≠ 0) :
    (w • S)⁻¹ = w⁻¹ • S⁻¹ := by
  have : Invertible S := hS.isUnit.invertible
  exact Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hw, one_smul,
      Matrix.mul_inv_of_invertible])

/-! ### Real- and `ℝ≥0∞`-valued densities -/

/-- The real-valued Lebesgue density of `\mathcal{GAL}_\iota(\mu, S, \lambda)` on
`EuclideanSpace ℝ ι`, returning `0` unless `S.PosDef` and `0 < lam`. -/
def multivariateGenAsymmetricLaplacePDFReal (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  @ite ℝ (S.PosDef ∧ 0 < lam) (Classical.propDecidable _)
    (let d : ℝ := Fintype.card ι
     let qx : ℝ := x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp
     let qμ : ℝ := μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp
     2 * Real.exp (x.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) /
       ((2 * Real.pi) ^ (d / 2) * Real.Gamma lam * S.det ^ (1 / 2 : ℝ)) *
       (qx / (2 + qμ)) ^ (lam / 2 - d / 4) *
       Real.besselK (lam - d / 2) (Real.sqrt ((2 + qμ) * qx)))
    0

/-- The `ℝ≥0∞`-valued Lebesgue density of `\mathcal{GAL}_\iota(\mu, S, \lambda)`. -/
def multivariateGenAsymmetricLaplacePDF (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal (multivariateGenAsymmetricLaplacePDFReal μ S lam x)

/-- Unfolding formula for `multivariateGenAsymmetricLaplacePDFReal`. -/
theorem multivariateGenAsymmetricLaplacePDFReal_def (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateGenAsymmetricLaplacePDFReal μ S lam x =
      @ite ℝ (S.PosDef ∧ 0 < lam) (Classical.propDecidable _)
        (let d : ℝ := Fintype.card ι
         let qx : ℝ := x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp
         let qμ : ℝ := μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp
         2 * Real.exp (x.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) /
           ((2 * Real.pi) ^ (d / 2) * Real.Gamma lam * S.det ^ (1 / 2 : ℝ)) *
           (qx / (2 + qμ)) ^ (lam / 2 - d / 4) *
           Real.besselK (lam - d / 2) (Real.sqrt ((2 + qμ) * qx)))
        0 := rfl

/-- Unfolding formula for `multivariateGenAsymmetricLaplacePDF`. -/
theorem multivariateGenAsymmetricLaplacePDF_def (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateGenAsymmetricLaplacePDF μ S lam x =
      ENNReal.ofReal (multivariateGenAsymmetricLaplacePDFReal μ S lam x) := rfl

/-- `multivariateGenAsymmetricLaplacePDF` as `ENNReal.ofReal` of the real density. -/
theorem multivariateGenAsymmetricLaplacePDF_eq_ofReal (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateGenAsymmetricLaplacePDF μ S lam x =
      ENNReal.ofReal (multivariateGenAsymmetricLaplacePDFReal μ S lam x) := rfl

/-- Closed-form expression for `multivariateGenAsymmetricLaplacePDFReal` when `S.PosDef`
and `0 < lam`. -/
@[simp, grind =]
theorem multivariateGenAsymmetricLaplacePDFReal_of_posDef (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) :
    multivariateGenAsymmetricLaplacePDFReal μ S lam x =
      let d : ℝ := Fintype.card ι
      let qx : ℝ := x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp
      let qμ : ℝ := μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp
      2 * Real.exp (x.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) /
        ((2 * Real.pi) ^ (d / 2) * Real.Gamma lam * S.det ^ (1 / 2 : ℝ)) *
        (qx / (2 + qμ)) ^ (lam / 2 - d / 4) *
        Real.besselK (lam - d / 2) (Real.sqrt ((2 + qμ) * qx)) := by
  classical
  exact ite_eq_left ⟨hS, hlam⟩

/-- `multivariateGenAsymmetricLaplacePDFReal` vanishes outside `S.PosDef ∧ 0 < lam`. -/
@[simp, grind =]
theorem multivariateGenAsymmetricLaplacePDFReal_of_not (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} {lam : ℝ} (h : ¬ (S.PosDef ∧ 0 < lam)) (x : EuclideanSpace ℝ ι) :
    multivariateGenAsymmetricLaplacePDFReal μ S lam x = 0 := by
  classical
  exact ite_eq_right h

/-- `multivariateGenAsymmetricLaplacePDFReal` is everywhere nonnegative. -/
theorem multivariateGenAsymmetricLaplacePDFReal_nonneg (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ multivariateGenAsymmetricLaplacePDFReal μ S lam x := by
  by_cases h : S.PosDef ∧ 0 < lam
  · obtain ⟨hS, hlam⟩ := h
    rw [multivariateGenAsymmetricLaplacePDFReal_of_posDef μ hS hlam x]
    have hqx : 0 ≤ x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp := inv_posSemidef_quad_nonneg hS x.ofLp
    have hqμ : 0 ≤ μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp := inv_posSemidef_quad_nonneg hS μ.ofLp
    have hdet : 0 < S.det := hS.det_pos
    have hGam : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
    have hbes : 0 ≤ Real.besselK (lam - (Fintype.card ι : ℝ) / 2)
        (Real.sqrt ((2 + μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) * (x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp))) :=
      besselK_nonneg _ _
    positivity
  · rw [multivariateGenAsymmetricLaplacePDFReal_of_not μ h x]

/-- `multivariateGenAsymmetricLaplacePDFReal` is strictly positive away from `0` whenever
`S.PosDef` and `0 < lam`. -/
theorem multivariateGenAsymmetricLaplacePDFReal_pos (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < multivariateGenAsymmetricLaplacePDFReal μ S lam x := by
  rw [multivariateGenAsymmetricLaplacePDFReal_of_posDef μ hS hlam x]
  have hqx : 0 < x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp := inv_posDef_quad_pos hS hx
  have hqμ : 0 ≤ μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp := inv_posSemidef_quad_nonneg hS μ.ofLp
  have hdet : 0 < S.det := hS.det_pos
  have hGam : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hbes : 0 < Real.besselK (lam - (Fintype.card ι : ℝ) / 2)
      (Real.sqrt ((2 + μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) * (x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp))) :=
    Real.besselK_pos _ (Real.sqrt_pos.mpr (by positivity))
  positivity

/-- Measurability of `multivariateGenAsymmetricLaplacePDFReal μ S lam`. -/
@[fun_prop]
theorem measurable_multivariateGenAsymmetricLaplacePDFReal (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (lam : ℝ) :
    Measurable (multivariateGenAsymmetricLaplacePDFReal μ S lam) := by
  by_cases h : S.PosDef ∧ 0 < lam
  · obtain ⟨hS, hlam⟩ := h
    have hfun : multivariateGenAsymmetricLaplacePDFReal μ S lam = fun x ↦
        2 * Real.exp (x.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) /
          ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * Real.Gamma lam *
            S.det ^ (1 / 2 : ℝ)) *
          ((x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp) / (2 + μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp)) ^
            (lam / 2 - (Fintype.card ι : ℝ) / 4) *
          Real.besselK (lam - (Fintype.card ι : ℝ) / 2)
            (Real.sqrt ((2 + μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) * (x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp))) := by
      ext x; exact multivariateGenAsymmetricLaplacePDFReal_of_posDef μ hS hlam x
    rw [hfun]
    have hqx : Measurable fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp := by
      simp_rw [dotProduct, Matrix.mulVec]; fun_prop
    have hlin : Measurable fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp := by
      simp_rw [dotProduct, Matrix.mulVec]; fun_prop
    have hbes : Measurable fun x : EuclideanSpace ℝ ι ↦
        Real.besselK (lam - (Fintype.card ι : ℝ) / 2)
          (Real.sqrt ((2 + μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) * (x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp))) :=
      (measurable_besselK_right _).comp (by fun_prop)
    fun_prop
  · rw [funext (multivariateGenAsymmetricLaplacePDFReal_of_not μ h)]; exact measurable_const

/-- `ENNReal.toReal` recovers `multivariateGenAsymmetricLaplacePDFReal`. -/
@[simp]
theorem toReal_multivariateGenAsymmetricLaplacePDF
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    (multivariateGenAsymmetricLaplacePDF μ S lam x).toReal =
      multivariateGenAsymmetricLaplacePDFReal μ S lam x :=
  ENNReal.toReal_ofReal (multivariateGenAsymmetricLaplacePDFReal_nonneg μ S lam x)

/-- `multivariateGenAsymmetricLaplacePDF` never takes the value `⊤`. -/
@[simp]
theorem multivariateGenAsymmetricLaplacePDF_ne_top
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateGenAsymmetricLaplacePDF μ S lam x ≠ ⊤ := ENNReal.ofReal_ne_top

/-- `multivariateGenAsymmetricLaplacePDF` is everywhere finite (`< ⊤`). -/
theorem multivariateGenAsymmetricLaplacePDF_lt_top
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateGenAsymmetricLaplacePDF μ S lam x < ⊤ := ENNReal.ofReal_lt_top

/-- `multivariateGenAsymmetricLaplacePDF` is strictly positive away from `0` whenever
`S.PosDef` and `0 < lam`. -/
theorem multivariateGenAsymmetricLaplacePDF_pos (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < multivariateGenAsymmetricLaplacePDF μ S lam x :=
  ENNReal.ofReal_pos.mpr (multivariateGenAsymmetricLaplacePDFReal_pos μ hS hlam hx)

/-- Measurability of `multivariateGenAsymmetricLaplacePDF μ S lam`. -/
@[fun_prop]
theorem measurable_multivariateGenAsymmetricLaplacePDF
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (lam : ℝ) :
    Measurable (multivariateGenAsymmetricLaplacePDF μ S lam) :=
  (measurable_multivariateGenAsymmetricLaplacePDFReal μ S lam).ennreal_ofReal

/-- The real-valued Lebesgue density of `\mathcal{AL}_\iota(\mu, S)`. -/
def multivariateAsymmetricLaplacePDFReal
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  multivariateGenAsymmetricLaplacePDFReal μ S 1 x

/-- The `ℝ≥0∞`-valued Lebesgue density of `\mathcal{AL}_\iota(\mu, S)`. -/
def multivariateAsymmetricLaplacePDF
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  multivariateGenAsymmetricLaplacePDF μ S 1 x

/-- Unfolding formula for `multivariateAsymmetricLaplacePDFReal`. -/
theorem multivariateAsymmetricLaplacePDFReal_def
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateAsymmetricLaplacePDFReal μ S x =
      multivariateGenAsymmetricLaplacePDFReal μ S 1 x := rfl

/-- Unfolding formula for `multivariateAsymmetricLaplacePDF`. -/
theorem multivariateAsymmetricLaplacePDF_def
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateAsymmetricLaplacePDF μ S x =
      multivariateGenAsymmetricLaplacePDF μ S 1 x := rfl

/-- `multivariateAsymmetricLaplacePDF` as `ENNReal.ofReal` of the real density. -/
theorem multivariateAsymmetricLaplacePDF_eq_ofReal
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateAsymmetricLaplacePDF μ S x =
      ENNReal.ofReal (multivariateAsymmetricLaplacePDFReal μ S x) := rfl

/-- Simplified formula for `multivariateAsymmetricLaplacePDFReal` using `Real.Gamma_one = 1`. -/
theorem multivariateAsymmetricLaplacePDFReal_eq (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateAsymmetricLaplacePDFReal μ S x =
      @ite ℝ S.PosDef (Classical.propDecidable _)
        (let d : ℝ := Fintype.card ι
         let qx : ℝ := x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp
         let qμ : ℝ := μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp
         2 * Real.exp (x.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) /
           ((2 * Real.pi) ^ (d / 2) * S.det ^ (1 / 2 : ℝ)) *
           (qx / (2 + qμ)) ^ (1 / 2 - d / 4) *
           Real.besselK (1 - d / 2) (Real.sqrt ((2 + qμ) * qx)))
        0 := by
  classical
  by_cases hS : S.PosDef
  · rw [multivariateAsymmetricLaplacePDFReal_def,
      multivariateGenAsymmetricLaplacePDFReal_of_posDef μ hS zero_lt_one x, ite_eq_left hS]
    simp only [Real.Gamma_one, mul_one]
  · rw [multivariateAsymmetricLaplacePDFReal_def,
      multivariateGenAsymmetricLaplacePDFReal_of_not μ (fun h ↦ hS h.1) x, ite_eq_right hS]

/-- Closed-form expression for `multivariateAsymmetricLaplacePDFReal` when `S.PosDef`. -/
@[simp, grind =]
theorem multivariateAsymmetricLaplacePDFReal_of_posDef (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateAsymmetricLaplacePDFReal μ S x =
      let d : ℝ := Fintype.card ι
      let qx : ℝ := x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp
      let qμ : ℝ := μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp
      2 * Real.exp (x.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) /
        ((2 * Real.pi) ^ (d / 2) * S.det ^ (1 / 2 : ℝ)) *
        (qx / (2 + qμ)) ^ (1 / 2 - d / 4) *
        Real.besselK (1 - d / 2) (Real.sqrt ((2 + qμ) * qx)) := by
  classical
  rw [multivariateAsymmetricLaplacePDFReal_eq]
  exact ite_eq_left hS

/-- `multivariateAsymmetricLaplacePDFReal` vanishes when `S` is not positive definite. -/
@[simp, grind =]
theorem multivariateAsymmetricLaplacePDFReal_of_not (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : ¬ S.PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateAsymmetricLaplacePDFReal μ S x = 0 := by
  classical
  rw [multivariateAsymmetricLaplacePDFReal_eq]
  exact ite_eq_right hS

/-- `multivariateAsymmetricLaplacePDFReal` is everywhere nonnegative. -/
theorem multivariateAsymmetricLaplacePDFReal_nonneg
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ multivariateAsymmetricLaplacePDFReal μ S x :=
  multivariateGenAsymmetricLaplacePDFReal_nonneg μ S 1 x

/-- `multivariateAsymmetricLaplacePDFReal` is strictly positive away from `0` when `S.PosDef`. -/
theorem multivariateAsymmetricLaplacePDFReal_pos (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < multivariateAsymmetricLaplacePDFReal μ S x :=
  multivariateGenAsymmetricLaplacePDFReal_pos μ hS zero_lt_one hx

/-- Measurability of `multivariateAsymmetricLaplacePDFReal μ S`. -/
@[fun_prop]
theorem measurable_multivariateAsymmetricLaplacePDFReal (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : Measurable (multivariateAsymmetricLaplacePDFReal μ S) :=
  measurable_multivariateGenAsymmetricLaplacePDFReal μ S 1

/-- Simplified formula for `multivariateAsymmetricLaplacePDF`. -/
theorem multivariateAsymmetricLaplacePDF_eq
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateAsymmetricLaplacePDF μ S x =
      @ite ℝ≥0∞ S.PosDef (Classical.propDecidable _)
        (let d : ℝ := Fintype.card ι
         let qx : ℝ := x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp
         let qμ : ℝ := μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp
         ENNReal.ofReal
           (2 * Real.exp (x.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) /
             ((2 * Real.pi) ^ (d / 2) * S.det ^ (1 / 2 : ℝ)) *
             (qx / (2 + qμ)) ^ (1 / 2 - d / 4) *
             Real.besselK (1 - d / 2) (Real.sqrt ((2 + qμ) * qx))))
        0 := by
  classical
  rw [multivariateAsymmetricLaplacePDF_eq_ofReal, multivariateAsymmetricLaplacePDFReal_eq]
  split_ifs <;> simp

/-- `ENNReal.toReal` recovers `multivariateAsymmetricLaplacePDFReal`. -/
@[simp]
theorem toReal_multivariateAsymmetricLaplacePDF
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (multivariateAsymmetricLaplacePDF μ S x).toReal = multivariateAsymmetricLaplacePDFReal μ S x :=
  toReal_multivariateGenAsymmetricLaplacePDF μ S 1 x

/-- `multivariateAsymmetricLaplacePDF` never takes the value `⊤`. -/
@[simp]
theorem multivariateAsymmetricLaplacePDF_ne_top
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateAsymmetricLaplacePDF μ S x ≠ ⊤ :=
  multivariateGenAsymmetricLaplacePDF_ne_top μ S 1 x

/-- `multivariateAsymmetricLaplacePDF` is everywhere finite (`< ⊤`). -/
theorem multivariateAsymmetricLaplacePDF_lt_top
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateAsymmetricLaplacePDF μ S x < ⊤ :=
  multivariateGenAsymmetricLaplacePDF_lt_top μ S 1 x

/-- Measurability of `multivariateAsymmetricLaplacePDF μ S`. -/
@[fun_prop]
theorem measurable_multivariateAsymmetricLaplacePDF (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : Measurable (multivariateAsymmetricLaplacePDF μ S) :=
  measurable_multivariateGenAsymmetricLaplacePDF μ S 1

/-! ### Measures and stochastic representations -/

/-- The multivariate generalized asymmetric Laplace measure `\mathcal{GAL}_\iota(\mu, S, \lambda)`
on `EuclideanSpace ℝ ι`, defined as the Gamma–Gaussian scale mixture
`W • μ + Real.sqrt W • Z` with `W ~ gammaMeasure lam 1` and `Z ~ multivariateGaussian 0 S`,
returning `0` unless `S.PosSemidef` and `0 < lam`. -/
def multivariateGenAsymmetricLaplaceMeasure (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (lam : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  @ite (Measure (EuclideanSpace ℝ ι)) (S.PosSemidef ∧ 0 < lam) (Classical.propDecidable _)
    (((gammaMeasure lam 1).prod (multivariateGaussian 0 S)).map
      fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 • μ + Real.sqrt p.1 • p.2)
    0

/-- The multivariate asymmetric Laplace measure `\mathcal{AL}_\iota(\mu, S)`. -/
def multivariateAsymmetricLaplaceMeasure (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGenAsymmetricLaplaceMeasure μ S 1

/-- Unfolding formula for `multivariateGenAsymmetricLaplaceMeasure`. -/
theorem multivariateGenAsymmetricLaplaceMeasure_def (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (lam : ℝ) :
    multivariateGenAsymmetricLaplaceMeasure μ S lam =
      @ite (Measure (EuclideanSpace ℝ ι)) (S.PosSemidef ∧ 0 < lam) (Classical.propDecidable _)
        (((gammaMeasure lam 1).prod (multivariateGaussian 0 S)).map
          fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 • μ + Real.sqrt p.1 • p.2)
        0 := rfl

/-- Scale-mixture representation of `multivariateGenAsymmetricLaplaceMeasure` when `S.PosSemidef`
and `0 < lam`. -/
@[grind =]
theorem multivariateGenAsymmetricLaplaceMeasure_of_posSemidef (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    multivariateGenAsymmetricLaplaceMeasure μ S lam =
      ((gammaMeasure lam 1).prod (multivariateGaussian 0 S)).map
        fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 • μ + Real.sqrt p.1 • p.2 := by
  classical
  exact ite_eq_left ⟨hS, hlam⟩

/-- `multivariateGenAsymmetricLaplaceMeasure` is `0` when `¬ (S.PosSemidef ∧ 0 < lam)`. -/
@[simp, grind =]
theorem multivariateGenAsymmetricLaplaceMeasure_of_not (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} {lam : ℝ} (h : ¬ (S.PosSemidef ∧ 0 < lam)) :
    multivariateGenAsymmetricLaplaceMeasure μ S lam = 0 := by
  classical
  exact ite_eq_right h

/-- Unfolding formula for `multivariateAsymmetricLaplaceMeasure`. -/
theorem multivariateAsymmetricLaplaceMeasure_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateAsymmetricLaplaceMeasure μ S = multivariateGenAsymmetricLaplaceMeasure μ S 1 := rfl

/-- Exponential–Gaussian scale-mixture formula for `multivariateAsymmetricLaplaceMeasure`. -/
theorem multivariateAsymmetricLaplaceMeasure_eq (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateAsymmetricLaplaceMeasure μ S =
      @ite (Measure (EuclideanSpace ℝ ι)) S.PosSemidef (Classical.propDecidable _)
        (((expMeasure 1).prod (multivariateGaussian 0 S)).map
          fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 • μ + Real.sqrt p.1 • p.2)
        0 := by
  classical
  by_cases hS : S.PosSemidef
  · rw [multivariateAsymmetricLaplaceMeasure_def,
      multivariateGenAsymmetricLaplaceMeasure_of_posSemidef μ hS zero_lt_one, ite_eq_left hS]
    rfl
  · rw [multivariateAsymmetricLaplaceMeasure_def,
      multivariateGenAsymmetricLaplaceMeasure_of_not μ (fun h ↦ hS h.1), ite_eq_right hS]

/-- Scale-mixture representation of `multivariateAsymmetricLaplaceMeasure` when `S.PosSemidef`. -/
@[grind =]
theorem multivariateAsymmetricLaplaceMeasure_of_posSemidef
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    multivariateAsymmetricLaplaceMeasure μ S =
      ((expMeasure 1).prod (multivariateGaussian 0 S)).map
        fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 • μ + Real.sqrt p.1 • p.2 := by
  classical
  rw [multivariateAsymmetricLaplaceMeasure_eq]
  exact ite_eq_left hS

/-- `multivariateAsymmetricLaplaceMeasure` is `0` when `¬ S.PosSemidef`. -/
@[simp, grind =]
theorem multivariateAsymmetricLaplaceMeasure_of_not
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : ¬ S.PosSemidef) :
    multivariateAsymmetricLaplaceMeasure μ S = 0 := by
  classical
  rw [multivariateAsymmetricLaplaceMeasure_eq]
  exact ite_eq_right hS

/-- `multivariateGenAsymmetricLaplaceMeasure μ S lam` is a probability measure whenever
`S.PosSemidef` and `0 < lam`. -/
theorem isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (multivariateGenAsymmetricLaplaceMeasure μ S lam) := by
  rw [multivariateGenAsymmetricLaplaceMeasure_of_posSemidef μ hS hlam]
  have hgam : IsProbabilityMeasure (gammaMeasure lam 1) :=
    isProbabilityMeasure_gammaMeasure hlam one_pos
  have hae : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 • μ + Real.sqrt p.1 • p.2)
      ((gammaMeasure lam 1).prod (multivariateGaussian 0 S)) :=
    (by fun_prop : Measurable _).aemeasurable
  infer_instance

/-- Characterization of when `multivariateGenAsymmetricLaplaceMeasure μ S lam` is a
probability measure. -/
@[simp]
theorem isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure_iff
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (lam : ℝ) :
    IsProbabilityMeasure (multivariateGenAsymmetricLaplaceMeasure μ S lam) ↔
      S.PosSemidef ∧ 0 < lam := by
  refine ⟨fun h ↦ ?_, fun h ↦
    isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure μ h.1 h.2⟩
  by_contra hnot
  have huniv := h.measure_univ
  rw [multivariateGenAsymmetricLaplaceMeasure_of_not μ hnot] at huniv
  simp at huniv

/-- `multivariateAsymmetricLaplaceMeasure μ S` is a probability measure whenever `S.PosSemidef`. -/
theorem isProbabilityMeasure_multivariateAsymmetricLaplaceMeasure
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    IsProbabilityMeasure (multivariateAsymmetricLaplaceMeasure μ S) :=
  isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure μ hS zero_lt_one

/-- Characterization of when `multivariateAsymmetricLaplaceMeasure μ S` is a probability measure. -/
@[simp]
theorem isProbabilityMeasure_multivariateAsymmetricLaplaceMeasure_iff
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    IsProbabilityMeasure (multivariateAsymmetricLaplaceMeasure μ S) ↔ S.PosSemidef := by
  simp [multivariateAsymmetricLaplaceMeasure_def]

/-- **Stochastic representation of `\mathcal{GAL}_\iota(\mu, S, \lambda)`**: if `W` has law
`gammaMeasure lam 1` and `Z` has law `multivariateGaussian 0 S` and `W` and `Z` are independent,
then `W • μ + Real.sqrt W • Z` has law `multivariateGenAsymmetricLaplaceMeasure μ S lam`. -/
theorem IndepFun.hasLaw_multivariateGenAsymmetricLaplaceMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℝ} {Z : Ω → EuclideanSpace ℝ ι}
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {lam : ℝ}
    (hS : S.PosSemidef) (hlam : 0 < lam) (hWZ : IndepFun W Z P)
    (hW : HasLaw W (gammaMeasure lam 1) P) (hZ : HasLaw Z (multivariateGaussian 0 S) P) :
    HasLaw (fun ω ↦ W ω • μ + Real.sqrt (W ω) • Z ω)
      (multivariateGenAsymmetricLaplaceMeasure μ S lam) P := by
  have hgam : IsProbabilityMeasure (gammaMeasure lam 1) :=
    isProbabilityMeasure_gammaMeasure hlam one_pos
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hpair : HasLaw (fun ω ↦ (W ω, Z ω))
      ((gammaMeasure lam 1).prod (multivariateGaussian 0 S)) P := hWZ.hasLaw_prod hW hZ
  have hg : Measurable fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 • μ + Real.sqrt p.1 • p.2 := by
    fun_prop
  have hmap : HasLaw
      ((fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 • μ + Real.sqrt p.1 • p.2) ∘ fun ω ↦ (W ω, Z ω))
      (((gammaMeasure lam 1).prod (multivariateGaussian 0 S)).map
        fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 • μ + Real.sqrt p.1 • p.2) P :=
    (hasLaw_map hg.aemeasurable).comp hpair
  rwa [← multivariateGenAsymmetricLaplaceMeasure_of_posSemidef μ hS hlam] at hmap

/-- Any `\mathcal{GAL}_\iota(\mu, S, \lambda)` random vector is identically distributed to the
Gamma–Gaussian scale mixture `W • μ + Real.sqrt W • Z`. -/
theorem identDistrib_scaleMixture_of_hasLaw_multivariateGenAsymmetricLaplaceMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ ι} {W : Ω → ℝ} {Z : Ω → EuclideanSpace ℝ ι}
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {lam : ℝ} (hS : S.PosSemidef) (hlam : 0 < lam)
    (hY : HasLaw Y (multivariateGenAsymmetricLaplaceMeasure μ S lam) P)
    (hWZ : IndepFun W Z P) (hW : HasLaw W (gammaMeasure lam 1) P)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P) :
    IdentDistrib Y (fun ω ↦ W ω • μ + Real.sqrt (W ω) • Z ω) P P :=
  hY.identDistrib (hWZ.hasLaw_multivariateGenAsymmetricLaplaceMeasure hS hlam hW hZ)

/-- **Stochastic representation of `\mathcal{AL}_\iota(\mu, S)`**: if `W ~ expMeasure 1` and
`Z ~ multivariateGaussian 0 S` are independent, then `W • μ + Real.sqrt W • Z` has law
`multivariateAsymmetricLaplaceMeasure μ S`. -/
theorem IndepFun.hasLaw_multivariateAsymmetricLaplaceMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℝ} {Z : Ω → EuclideanSpace ℝ ι}
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hWZ : IndepFun W Z P)
    (hW : HasLaw W (expMeasure 1) P) (hZ : HasLaw Z (multivariateGaussian 0 S) P) :
    HasLaw (fun ω ↦ W ω • μ + Real.sqrt (W ω) • Z ω)
      (multivariateAsymmetricLaplaceMeasure μ S) P :=
  hWZ.hasLaw_multivariateGenAsymmetricLaplaceMeasure hS zero_lt_one hW hZ

/-- Any `\mathcal{AL}_\iota(\mu, S)` random vector is identically distributed to the
Exponential–Gaussian scale mixture `W • μ + Real.sqrt W • Z`. -/
theorem identDistrib_scaleMixture_of_hasLaw_multivariateAsymmetricLaplaceMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ ι} {W : Ω → ℝ} {Z : Ω → EuclideanSpace ℝ ι}
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hY : HasLaw Y (multivariateAsymmetricLaplaceMeasure μ S) P) (hWZ : IndepFun W Z P)
    (hW : HasLaw W (expMeasure 1) P) (hZ : HasLaw Z (multivariateGaussian 0 S) P) :
    IdentDistrib Y (fun ω ↦ W ω • μ + Real.sqrt (W ω) • Z ω) P P :=
  identDistrib_scaleMixture_of_hasLaw_multivariateGenAsymmetricLaplaceMeasure
    hS zero_lt_one hY hWZ hW hZ

/-! ### Characteristic function and uniqueness -/

/-- **Characteristic function of `\mathcal{GAL}_\iota(\mu, S, \lambda)`**: for `S.PosSemidef`
and `0 < lam`, `charFun (multivariateGenAsymmetricLaplaceMeasure μ S lam) t` equals
`(1 + (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) - Complex.I * (⟪μ, t⟫ : ℝ)) ^ (-(lam : ℂ))`. -/
theorem charFun_multivariateGenAsymmetricLaplaceMeasure
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (t : EuclideanSpace ℝ ι) :
    charFun (multivariateGenAsymmetricLaplaceMeasure μ S lam) t =
      (1 + (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) -
        Complex.I * (⟪μ, t⟫ : ℝ)) ^ (-(lam : ℂ)) := by
  have := isProbabilityMeasure_gammaMeasure hlam one_pos
  have hg : Measurable fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 • μ + Real.sqrt p.1 • p.2 := by
    fun_prop
  rw [charFun_apply, multivariateGenAsymmetricLaplaceMeasure_of_posSemidef μ hS hlam,
    integral_map hg.aemeasurable (by fun_prop)]
  have hint : Integrable
      (fun p : ℝ × EuclideanSpace ℝ ι ↦
        Complex.exp ((⟪p.1 • μ + Real.sqrt p.1 • p.2, t⟫ : ℝ) * Complex.I))
      ((gammaMeasure lam 1).prod (multivariateGaussian 0 S)) :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun p ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  rw [integral_prod _ hint]
  set z₀ : ℂ := Complex.I * (⟪μ, t⟫ : ℝ) - (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ)
  have hinner : ∀ w : ℝ, 0 < w →
      (∫ z : EuclideanSpace ℝ ι,
        Complex.exp ((⟪w • μ + Real.sqrt w • z, t⟫ : ℝ) * Complex.I)
          ∂(multivariateGaussian 0 S)) = Complex.exp (z₀ * (w : ℂ)) := by
    intro w hw
    have hexp_eq : (fun z : EuclideanSpace ℝ ι ↦
        Complex.exp ((⟪w • μ + Real.sqrt w • z, t⟫ : ℝ) * Complex.I)) =
        fun z ↦ Complex.exp ((w : ℂ) * (⟪μ, t⟫ : ℝ) * Complex.I) *
          Complex.exp ((⟪z, Real.sqrt w • t⟫ : ℝ) * Complex.I) := by
      ext z
      rw [← Complex.exp_add]
      congr 1
      conv_lhs => rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      conv_rhs => rw [real_inner_smul_right]
      push_cast; ring
    rw [hexp_eq, integral_const_mul]
    have hcf : (∫ z : EuclideanSpace ℝ ι,
        Complex.exp ((⟪z, Real.sqrt w • t⟫ : ℝ) * Complex.I)
          ∂(multivariateGaussian 0 S)) =
        charFun (multivariateGaussian 0 S) (Real.sqrt w • t) :=
      (charFun_apply (Real.sqrt w • t)).symm
    rw [hcf, charFun_multivariateGaussian hS (Real.sqrt w • t)]
    have hquad : (Real.sqrt w • t).ofLp ⬝ᵥ S *ᵥ (Real.sqrt w • t).ofLp =
        w * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp) := by
      change (Real.sqrt w • t.ofLp) ⬝ᵥ S *ᵥ (Real.sqrt w • t.ofLp) =
        w * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp)
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, Real.mul_self_sqrt hw.le]
    rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add, hquad]
    congr 1; push_cast; dsimp only [z₀]; ring
  have hae : (fun w : ℝ ↦
      ∫ z : EuclideanSpace ℝ ι,
        Complex.exp ((⟪w • μ + Real.sqrt w • z, t⟫ : ℝ) * Complex.I)
          ∂(multivariateGaussian 0 S)) =ᵐ[gammaMeasure lam 1]
      fun w : ℝ ↦ Complex.exp (z₀ * (w : ℂ)) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure lam 1] with w hw
    exact hinner w hw
  rw [integral_congr_ae hae]
  have hzre : z₀.re < 1 := by
    have hqnonneg : 0 ≤ t.ofLp ⬝ᵥ S *ᵥ t.ofLp := by
      simpa using hS.dotProduct_mulVec_nonneg t.ofLp
    dsimp only [z₀]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, Complex.div_ofNat,
      Complex.one_re, zero_sub]
    linarith
  have hmgf := TauCeti.Probability.complexMGF_id_gammaMeasure hlam one_pos hzre
  have hbase : (1 : ℂ) - z₀ / ((1 : ℝ) : ℂ) =
      1 + (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) - Complex.I * (⟪μ, t⟫ : ℝ) := by
    dsimp only [z₀]; simp only [Complex.ofReal_one, div_one]; ring
  rw [← hbase]; exact hmgf

/-- Quotient form `(1 / (1 + ...)) ^ (lam : ℂ)` of the characteristic function of
`\mathcal{GAL}_\iota(\mu, S, \lambda)`. -/
theorem charFun_multivariateGenAsymmetricLaplaceMeasure_eq_one_div
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (t : EuclideanSpace ℝ ι) :
    charFun (multivariateGenAsymmetricLaplaceMeasure μ S lam) t =
      (1 / (1 + (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) -
        Complex.I * (⟪μ, t⟫ : ℝ))) ^ (lam : ℂ) := by
  rw [charFun_multivariateGenAsymmetricLaplaceMeasure μ hS hlam t]
  set z : ℂ := 1 + (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) - Complex.I * (⟪μ, t⟫ : ℝ)
  have hre : 0 < z.re := by
    have hqnonneg : 0 ≤ t.ofLp ⬝ᵥ S *ᵥ t.ofLp := by
      simpa using hS.dotProduct_mulVec_nonneg t.ofLp
    dsimp only [z]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.div_ofNat, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.I_re, Complex.I_im, zero_mul]
    linarith
  have harg : z.arg ≠ Real.pi := by simp [Complex.arg_eq_pi_iff, hre.le]
  rw [one_div, Complex.inv_cpow z (lam : ℂ) harg, ← Complex.cpow_neg]

/-- Characteristic-function characterization of
`HasLaw X (multivariateGenAsymmetricLaplaceMeasure μ S lam) P`. -/
theorem hasLaw_multivariateGenAsymmetricLaplaceMeasure_iff_charFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {lam : ℝ} (hS : S.PosSemidef) (hlam : 0 < lam) :
    HasLaw X (multivariateGenAsymmetricLaplaceMeasure μ S lam) P ↔
      AEMeasurable X P ∧ ∀ t : EuclideanSpace ℝ ι,
        ∫ ω, Complex.exp ((⟪X ω, t⟫ : ℝ) * Complex.I) ∂P =
          (1 + (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) -
            Complex.I * (⟪μ, t⟫ : ℝ)) ^ (-(lam : ℂ)) := by
  constructor
  · intro hX
    refine ⟨hX.aemeasurable, fun t ↦ ?_⟩
    rw [← charFun_multivariateGenAsymmetricLaplaceMeasure μ hS hlam t, ← hX.map_eq,
      charFun_apply, integral_map hX.aemeasurable (by fun_prop)]
  · rintro ⟨hXm, hcf⟩
    have h0 : ∫ ω, Complex.exp ((⟪X ω, 0⟫ : ℝ) * Complex.I) ∂P = 1 := by simpa using hcf 0
    have hPreal : P.real Set.univ = 1 :=
      Complex.ofReal_injective (by simpa [Complex.real_smul] using h0)
    have hPne : P Set.univ ≠ ⊤ := fun htop ↦ by simp [htop, measureReal_def] at hPreal
    have hPprob : IsProbabilityMeasure P :=
      ⟨by rw [← ENNReal.ofReal_toReal hPne, ← measureReal_def, hPreal, ENNReal.ofReal_one]⟩
    have hmapprob : IsProbabilityMeasure (P.map X) := inferInstance
    have hgalprob : IsProbabilityMeasure (multivariateGenAsymmetricLaplaceMeasure μ S lam) :=
      isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure μ hS hlam
    refine ⟨hXm, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
    rw [charFun_apply, integral_map hXm (by fun_prop), hcf t,
      charFun_multivariateGenAsymmetricLaplaceMeasure μ hS hlam t]

/-- **Characteristic function of `\mathcal{AL}_\iota(\mu, S)`**: for `S.PosSemidef`,
`charFun (multivariateAsymmetricLaplaceMeasure μ S) t` equals
`1 / (1 + (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) - Complex.I * (⟪μ, t⟫ : ℝ))`. -/
theorem charFun_multivariateAsymmetricLaplaceMeasure
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (t : EuclideanSpace ℝ ι) :
    charFun (multivariateAsymmetricLaplaceMeasure μ S) t =
      1 / (1 + (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) - Complex.I * (⟪μ, t⟫ : ℝ)) := by
  rw [multivariateAsymmetricLaplaceMeasure_def,
    charFun_multivariateGenAsymmetricLaplaceMeasure μ hS zero_lt_one t,
    Complex.ofReal_one, Complex.cpow_neg_one, inv_eq_one_div]

/-- Characteristic-function characterization of
`HasLaw X (multivariateAsymmetricLaplaceMeasure μ S) P`. -/
theorem hasLaw_multivariateAsymmetricLaplaceMeasure_iff_charFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    HasLaw X (multivariateAsymmetricLaplaceMeasure μ S) P ↔
      AEMeasurable X P ∧ ∀ t : EuclideanSpace ℝ ι,
        ∫ ω, Complex.exp ((⟪X ω, t⟫ : ℝ) * Complex.I) ∂P =
          1 / (1 + (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) - Complex.I * (⟪μ, t⟫ : ℝ)) := by
  rw [multivariateAsymmetricLaplaceMeasure_def,
    hasLaw_multivariateGenAsymmetricLaplaceMeasure_iff_charFun hS zero_lt_one]
  simp only [Complex.ofReal_one, Complex.cpow_neg_one, inv_eq_one_div]

/-! ### Moments: integrability, mean, and covariance matrix -/

/-- The identity on `EuclideanSpace ℝ ι` belongs to `L²` under
`multivariateGenAsymmetricLaplaceMeasure μ S lam` for all parameters. -/
theorem memLp_id_multivariateGenAsymmetricLaplaceMeasure
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (lam : ℝ) :
    MemLp id 2 (multivariateGenAsymmetricLaplaceMeasure μ S lam) := by
  by_cases h : S.PosSemidef ∧ 0 < lam
  · obtain ⟨hS, hlam⟩ := h
    have := isProbabilityMeasure_gammaMeasure hlam one_pos
    rw [multivariateGenAsymmetricLaplaceMeasure_of_posSemidef μ hS hlam,
      memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
    set γ := gammaMeasure lam 1
    set η := multivariateGaussian 0 S
    have h1 : MemLp (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 • μ) 2 (γ.prod η) := by
      rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
      have hw2 : Integrable (fun w : ℝ ↦ w ^ 2) γ :=
        TauCeti.Probability.integrable_pow_gammaMeasure hlam one_pos 2
      refine ((hw2.mul_const (‖μ‖ ^ 2)).comp_fst η).congr (ae_of_all _ fun p ↦ ?_)
      dsimp only; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h2 : MemLp (fun p : ℝ × EuclideanSpace ℝ ι ↦ Real.sqrt p.1 • p.2) 2 (γ.prod η) := by
      rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
      have hw1 : Integrable (fun w : ℝ ↦ w) γ := by
        simpa using TauCeti.Probability.integrable_pow_gammaMeasure hlam one_pos 1
      have hprod_int : Integrable (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 * ‖p.2‖ ^ 2) (γ.prod η) :=
        hw1.mul_prod ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1
          (IsGaussian.memLp_two_id (μ := η)))
      refine hprod_int.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (TauCeti.Probability.ae_pos_gammaMeasure lam 1)] with p hp
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg p.1), mul_pow, Real.sq_sqrt hp.le]
    exact h1.add h2
  · rw [multivariateGenAsymmetricLaplaceMeasure_of_not μ h]; simp

private lemma isFiniteMeasure_multivariateGenAsymmetricLaplaceMeasure
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (lam : ℝ) :
    IsFiniteMeasure (multivariateGenAsymmetricLaplaceMeasure μ S lam) := by
  by_cases h : S.PosSemidef ∧ 0 < lam
  · have := isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure μ h.1 h.2; infer_instance
  · rw [multivariateGenAsymmetricLaplaceMeasure_of_not μ h]; infer_instance

/-- The identity on `EuclideanSpace ℝ ι` is integrable under
`multivariateGenAsymmetricLaplaceMeasure μ S lam` for all parameters. -/
theorem integrable_id_multivariateGenAsymmetricLaplaceMeasure
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (lam : ℝ) :
    Integrable id (multivariateGenAsymmetricLaplaceMeasure μ S lam) := by
  have := isFiniteMeasure_multivariateGenAsymmetricLaplaceMeasure μ S lam
  exact (memLp_id_multivariateGenAsymmetricLaplaceMeasure μ S lam).integrable one_le_two

/-- **Mean of `\mathcal{GAL}_\iota(\mu, S, \lambda)`**: for `S.PosSemidef` and `0 < lam`,
`∫ x, x ∂(multivariateGenAsymmetricLaplaceMeasure μ S lam) = lam • μ`. -/
@[simp]
theorem integral_id_multivariateGenAsymmetricLaplaceMeasure
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, x ∂(multivariateGenAsymmetricLaplaceMeasure μ S lam) = lam • μ := by
  have hgam : IsProbabilityMeasure (gammaMeasure lam 1) :=
    isProbabilityMeasure_gammaMeasure hlam one_pos
  set γ := gammaMeasure lam 1
  set η := multivariateGaussian 0 S
  rw [multivariateGenAsymmetricLaplaceMeasure_of_posSemidef μ hS hlam,
    integral_map (f := fun x : EuclideanSpace ℝ ι ↦ x) (by fun_prop) aestronglyMeasurable_id]
  have hw_int : Integrable (fun w : ℝ ↦ w) γ := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure hlam one_pos 1
  have h1 : Integrable (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 • μ) (γ.prod η) :=
    (hw_int.comp_fst η).smul_const μ
  have h2 : Integrable (fun p : ℝ × EuclideanSpace ℝ ι ↦ Real.sqrt p.1 • p.2) (γ.prod η) := by
    have hsqrt_int : Integrable (fun w : ℝ ↦ Real.sqrt w) γ := by
      have hrpow := (TauCeti.Probability.integrable_rpow_gammaMeasure_iff hlam one_pos
        (1 / 2 : ℝ)).2 (by linarith)
      refine hrpow.congr ?_
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure lam 1] with w hw
      exact (Real.sqrt_eq_rpow w).symm
    have hnorm_int : Integrable (fun p : ℝ × EuclideanSpace ℝ ι ↦ Real.sqrt p.1 * ‖p.2‖)
        (γ.prod η) := hsqrt_int.mul_prod (IsGaussian.integrable_id (μ := η)).norm
    refine hnorm_int.mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg p.1)]
  rw [integral_add h1 h2]
  have hint1 : ∫ p : ℝ × EuclideanSpace ℝ ι, p.1 • μ ∂(γ.prod η) = lam • μ := by
    rw [integral_prod _ h1]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_smul_const, TauCeti.Probability.integral_id_gammaMeasure hlam one_pos, div_one]
  have hint2 : ∫ p : ℝ × EuclideanSpace ℝ ι, Real.sqrt p.1 • p.2 ∂(γ.prod η) = 0 := by
    rw [integral_prod _ h2]
    have hinner0 : ∀ x : ℝ, ∫ y : EuclideanSpace ℝ ι, Real.sqrt x • y ∂η = 0 := fun x ↦ by
      rw [integral_smul, integral_id_multivariateGaussian, smul_zero]
    simp [hinner0]
  rw [hint1, hint2, add_zero]

/-- Bochner mean of a random vector with law `\mathcal{GAL}_\iota(\mu, S, \lambda)`. -/
theorem integral_of_hasLaw_multivariateGenAsymmetricLaplaceMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {lam : ℝ} (hS : S.PosSemidef) (hlam : 0 < lam)
    (hX : HasLaw X (multivariateGenAsymmetricLaplaceMeasure μ S lam) P) :
    ∫ ω, X ω ∂P = lam • μ := by
  rw [hX.integral_eq, integral_id_multivariateGenAsymmetricLaplaceMeasure μ hS hlam]

private lemma integral_mul_coord_multivariateGenAsymmetricLaplaceMeasure
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (i j : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i * x j ∂(multivariateGenAsymmetricLaplaceMeasure μ S lam) =
      lam * (lam + 1) * (μ i * μ j) + lam * S i j := by
  have hgam : IsProbabilityMeasure (gammaMeasure lam 1) :=
    isProbabilityMeasure_gammaMeasure hlam one_pos
  set γ := gammaMeasure lam 1
  set η := multivariateGaussian 0 S
  rw [multivariateGenAsymmetricLaplaceMeasure_of_posSemidef μ hS hlam]
  change ∫ x : EuclideanSpace ℝ ι, x i * x j
      ∂((γ.prod η).map fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 • μ + Real.sqrt p.1 • p.2) =
    lam * (lam + 1) * (μ i * μ j) + lam * S i j
  rw [integral_map (f := fun x : EuclideanSpace ℝ ι ↦ x i * x j) (by fun_prop) (by fun_prop)]
  have hexpand : (fun p : ℝ × EuclideanSpace ℝ ι ↦
      (p.1 • μ + Real.sqrt p.1 • p.2) i * (p.1 • μ + Real.sqrt p.1 • p.2) j) =
      fun p : ℝ × EuclideanSpace ℝ ι ↦
        (p.1 ^ 2 * (μ i * μ j) + p.1 * Real.sqrt p.1 * (μ i * p.2 j)) +
        (p.1 * Real.sqrt p.1 * (μ j * p.2 i) + Real.sqrt p.1 ^ 2 * (p.2 i * p.2 j)) := by
    ext p; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hexpand]
  have hw2 : Integrable (fun w : ℝ ↦ w ^ 2) γ :=
    TauCeti.Probability.integrable_pow_gammaMeasure hlam one_pos 2
  have hw1 : Integrable (fun w : ℝ ↦ w) γ := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure hlam one_pos 1
  have hw32 : Integrable (fun w : ℝ ↦ w * Real.sqrt w) γ := by
    have hrpow := (TauCeti.Probability.integrable_rpow_gammaMeasure_iff hlam one_pos
      (3 / 2 : ℝ)).2 (by linarith)
    refine hrpow.congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure lam 1] with w hw
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hw.le (by norm_num)]; norm_num
  have hz_mem : ∀ k : ι, MemLp (fun z : EuclideanSpace ℝ ι ↦ z k) 2 η := fun k ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (IsGaussian.memLp_two_id (μ := η)).continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hz_int : ∀ k : ι, Integrable (fun z : EuclideanSpace ℝ ι ↦ z k) η := fun k ↦
    (hz_mem k).integrable one_le_two
  have ht1 : Integrable (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 ^ 2 * (μ i * μ j)) (γ.prod η) :=
    hw2.mul_prod (integrable_const (μ i * μ j))
  have ht2 : Integrable
      (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 * Real.sqrt p.1 * (μ i * p.2 j)) (γ.prod η) :=
    hw32.mul_prod ((hz_int j).const_mul (μ i))
  have ht3 : Integrable
      (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 * Real.sqrt p.1 * (μ j * p.2 i)) (γ.prod η) :=
    hw32.mul_prod ((hz_int i).const_mul (μ j))
  have ht4 : Integrable
      (fun p : ℝ × EuclideanSpace ℝ ι ↦ Real.sqrt p.1 ^ 2 * (p.2 i * p.2 j)) (γ.prod η) := by
    refine (hw1.mul_prod ((hz_mem i).integrable_mul (hz_mem j))).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (TauCeti.Probability.ae_pos_gammaMeasure lam 1)] with p hp
    simp only [Pi.mul_apply, Real.sq_sqrt hp.le]
  have h1234 := integral_add (ht1.add ht2) (ht3.add ht4)
  have h12 := integral_add ht1 ht2
  have h34 := integral_add ht3 ht4
  simp only [Pi.add_apply] at h1234 h12 h34
  rw [h1234, h12, h34]
  have hi1 : ∫ p : ℝ × EuclideanSpace ℝ ι, p.1 ^ 2 * (μ i * μ j) ∂(γ.prod η) =
      lam * (lam + 1) * (μ i * μ j) := by
    rw [integral_prod_mul (fun w : ℝ ↦ w ^ 2) (fun _ : EuclideanSpace ℝ ι ↦ μ i * μ j),
      TauCeti.Probability.integral_sq_gammaMeasure hlam one_pos,
      one_pow, div_one, integral_const, probReal_univ, one_smul]
  have hi2 : ∫ p : ℝ × EuclideanSpace ℝ ι,
      p.1 * Real.sqrt p.1 * (μ i * p.2 j) ∂(γ.prod η) = 0 := by
    rw [integral_prod_mul (fun w : ℝ ↦ w * Real.sqrt w) (fun z : EuclideanSpace ℝ ι ↦ μ i * z j),
      integral_const_mul, TauCeti.Probability.integral_eval_multivariateGaussian 0 S j]
    simp
  have hi3 : ∫ p : ℝ × EuclideanSpace ℝ ι,
      p.1 * Real.sqrt p.1 * (μ j * p.2 i) ∂(γ.prod η) = 0 := by
    rw [integral_prod_mul (fun w : ℝ ↦ w * Real.sqrt w) (fun z : EuclideanSpace ℝ ι ↦ μ j * z i),
      integral_const_mul, TauCeti.Probability.integral_eval_multivariateGaussian 0 S i]
    simp
  have hi4 : ∫ p : ℝ × EuclideanSpace ℝ ι,
      Real.sqrt p.1 ^ 2 * (p.2 i * p.2 j) ∂(γ.prod η) = lam * S i j := by
    have hae4 : (fun p : ℝ × EuclideanSpace ℝ ι ↦ Real.sqrt p.1 ^ 2 * (p.2 i * p.2 j)) =ᵐ[γ.prod η]
        fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 * (p.2 i * p.2 j) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (TauCeti.Probability.ae_pos_gammaMeasure lam 1)] with p hp
      rw [Real.sq_sqrt hp.le]
    rw [integral_congr_ae hae4,
      integral_prod_mul (fun w : ℝ ↦ w) (fun z : EuclideanSpace ℝ ι ↦ z i * z j),
      TauCeti.Probability.integral_id_gammaMeasure hlam one_pos, div_one]
    have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS i j
    rw [covariance_eq_sub (hz_mem i) (hz_mem j),
      TauCeti.Probability.integral_eval_multivariateGaussian 0 S i,
      TauCeti.Probability.integral_eval_multivariateGaussian 0 S j] at hcov
    simp only [PiLp.zero_apply, mul_zero, sub_zero, Pi.mul_apply] at hcov
    rw [hcov]
  rw [hi1, hi2, hi3, hi4]; ring

/-- **Covariance matrix of `\mathcal{GAL}_\iota(\mu, S, \lambda)`**: for `S.PosSemidef` and
`0 < lam`, `TauCeti.covMatrix (multivariateGenAsymmetricLaplaceMeasure μ S lam) =
lam • (S + Matrix.vecMulVec μ.ofLp μ.ofLp)`. -/
@[simp]
theorem covMatrix_multivariateGenAsymmetricLaplaceMeasure
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.covMatrix (multivariateGenAsymmetricLaplaceMeasure μ S lam) =
      lam • (S + Matrix.vecMulVec μ.ofLp μ.ofLp) := by
  have hprob : IsProbabilityMeasure (multivariateGenAsymmetricLaplaceMeasure μ S lam) :=
    isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure μ hS hlam
  have hmem := memLp_id_multivariateGenAsymmetricLaplaceMeasure μ S lam
  have hint := integrable_id_multivariateGenAsymmetricLaplaceMeasure μ S lam
  ext i j
  rw [TauCeti.covMatrix_apply]
  have hcoord : ∀ k : ι, MemLp (fun x : EuclideanSpace ℝ ι ↦ x k) 2
      (multivariateGenAsymmetricLaplaceMeasure μ S lam) := fun k ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  rw [covariance_eq_sub (hcoord i) (hcoord j)]
  have hmean : ∀ k : ι,
      (∫ x : EuclideanSpace ℝ ι, x k ∂(multivariateGenAsymmetricLaplaceMeasure μ S lam)) =
      lam * μ k := fun k ↦ by
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hint
    simpa [integral_id_multivariateGenAsymmetricLaplaceMeasure μ hS hlam] using hc
  simp only [Pi.mul_apply]
  rw [hmean i, hmean j, integral_mul_coord_multivariateGenAsymmetricLaplaceMeasure μ hS hlam i j]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- `id` belongs to `L²` under `multivariateAsymmetricLaplaceMeasure μ S`. -/
theorem memLp_id_multivariateAsymmetricLaplaceMeasure (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    MemLp id 2 (multivariateAsymmetricLaplaceMeasure μ S) :=
  memLp_id_multivariateGenAsymmetricLaplaceMeasure μ S 1

/-- `id` is integrable under `multivariateAsymmetricLaplaceMeasure μ S`. -/
theorem integrable_id_multivariateAsymmetricLaplaceMeasure (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : Integrable id (multivariateAsymmetricLaplaceMeasure μ S) :=
  integrable_id_multivariateGenAsymmetricLaplaceMeasure μ S 1

/-- **Mean of `\mathcal{AL}_\iota(\mu, S)`**: for `S.PosSemidef`, the mean is `μ`. -/
@[simp]
theorem integral_id_multivariateAsymmetricLaplaceMeasure (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ x, x ∂(multivariateAsymmetricLaplaceMeasure μ S) = μ := by
  rw [multivariateAsymmetricLaplaceMeasure_def,
    integral_id_multivariateGenAsymmetricLaplaceMeasure μ hS zero_lt_one, one_smul]

/-- Bochner mean of a random vector with law `\mathcal{AL}_\iota(\mu, S)`. -/
theorem integral_of_hasLaw_multivariateAsymmetricLaplaceMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateAsymmetricLaplaceMeasure μ S) P) : ∫ ω, X ω ∂P = μ := by
  rw [hX.integral_eq, integral_id_multivariateAsymmetricLaplaceMeasure μ hS]

/-- **Covariance matrix of `\mathcal{AL}_\iota(\mu, S)`**: for `S.PosSemidef`, the covariance
matrix equals `S + Matrix.vecMulVec μ.ofLp μ.ofLp`. -/
@[simp]
theorem covMatrix_multivariateAsymmetricLaplaceMeasure (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    TauCeti.covMatrix (multivariateAsymmetricLaplaceMeasure μ S) =
      S + Matrix.vecMulVec μ.ofLp μ.ofLp := by
  rw [multivariateAsymmetricLaplaceMeasure_def,
    covMatrix_multivariateGenAsymmetricLaplaceMeasure μ hS zero_lt_one, one_smul]

/-! ### Linear transformation equivariance -/

/-- **Linear transformation equivariance for `\mathcal{GAL}_\iota(\mu, S, \lambda)`**: pushing
forward along `A.toEuclideanLin` yields
`multivariateGenAsymmetricLaplaceMeasure (A.toEuclideanLin μ) (A * S * Aᵀ) lam`. -/
theorem map_toEuclideanLin_multivariateGenAsymmetricLaplaceMeasure
    {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ ι ℝ)
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (multivariateGenAsymmetricLaplaceMeasure μ S lam).map A.toEuclideanLin =
      multivariateGenAsymmetricLaplaceMeasure (A.toEuclideanLin μ) (A * S * Aᵀ) lam := by
  have hASA : (A * S * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A
  have := isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure μ hS hlam
  have := isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure
    (A.toEuclideanLin μ) hASA hlam
  have hAmeas : Measurable (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hAae : AEMeasurable (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
      (multivariateGenAsymmetricLaplaceMeasure μ S lam) := hAmeas.aemeasurable
  have : IsProbabilityMeasure ((multivariateGenAsymmetricLaplaceMeasure μ S lam).map
      A.toEuclideanLin) := inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hadj : ∀ x : EuclideanSpace ℝ ι, ⟪A.toEuclideanLin x, t⟫ = ⟪x, Aᵀ.toEuclideanLin t⟫ := by
    intro x
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [charFun_apply, integral_map hAmeas.aemeasurable (by fun_prop)]
  simp_rw [hadj]
  change charFun (multivariateGenAsymmetricLaplaceMeasure μ S lam) (Aᵀ.toEuclideanLin t) =
    charFun (multivariateGenAsymmetricLaplaceMeasure (A.toEuclideanLin μ) (A * S * Aᵀ) lam) t
  rw [charFun_multivariateGenAsymmetricLaplaceMeasure μ hS hlam (Aᵀ.toEuclideanLin t),
    charFun_multivariateGenAsymmetricLaplaceMeasure (A.toEuclideanLin μ) hASA hlam t]
  have hlin : ⟪μ, Aᵀ.toEuclideanLin t⟫ = ⟪A.toEuclideanLin μ, t⟫ := (hadj μ).symm
  have hquad : (Aᵀ.toEuclideanLin t).ofLp ⬝ᵥ S *ᵥ (Aᵀ.toEuclideanLin t).ofLp =
      t.ofLp ⬝ᵥ (A * S * Aᵀ) *ᵥ t.ofLp := by
    have hAT : (Aᵀ.toEuclideanLin t).ofLp = Aᵀ *ᵥ t.ofLp :=
      Matrix.ofLp_toLpLin 2 2 Aᵀ t
    rw [hAT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec]
  rw [hlin, hquad]

/-- Random-variable linear equivariance for `\mathcal{GAL}_\iota(\mu, S, \lambda)`. -/
theorem hasLaw_toEuclideanLin_of_hasLaw_multivariateGenAsymmetricLaplaceMeasure
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (A : Matrix κ ι ℝ)
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {lam : ℝ} (hS : S.PosSemidef) (hlam : 0 < lam)
    (hX : HasLaw X (multivariateGenAsymmetricLaplaceMeasure μ S lam) P) :
    HasLaw (fun ω ↦ A.toEuclideanLin (X ω))
      (multivariateGenAsymmetricLaplaceMeasure (A.toEuclideanLin μ) (A * S * Aᵀ) lam) P := by
  have hAmeas : Measurable (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hmap := (hasLaw_map hAmeas.aemeasurable).comp hX
  rwa [map_toEuclideanLin_multivariateGenAsymmetricLaplaceMeasure A μ hS hlam] at hmap

/-- **Linear transformation equivariance for `\mathcal{AL}_\iota(\mu, S)`**. -/
theorem map_toEuclideanLin_multivariateAsymmetricLaplaceMeasure
    {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ ι ℝ)
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateAsymmetricLaplaceMeasure μ S).map A.toEuclideanLin =
      multivariateAsymmetricLaplaceMeasure (A.toEuclideanLin μ) (A * S * Aᵀ) :=
  map_toEuclideanLin_multivariateGenAsymmetricLaplaceMeasure A μ hS zero_lt_one

/-- Random-variable linear equivariance for `\mathcal{AL}_\iota(\mu, S)`. -/
theorem hasLaw_toEuclideanLin_of_hasLaw_multivariateAsymmetricLaplaceMeasure
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (A : Matrix κ ι ℝ)
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateAsymmetricLaplaceMeasure μ S) P) :
    HasLaw (fun ω ↦ A.toEuclideanLin (X ω))
      (multivariateAsymmetricLaplaceMeasure (A.toEuclideanLin μ) (A * S * Aᵀ)) P :=
  hasLaw_toEuclideanLin_of_hasLaw_multivariateGenAsymmetricLaplaceMeasure A hS zero_lt_one hX

/-! ### Lebesgue density bridge via generalized inverse Gaussian disintegration -/

private lemma map_scale_shift_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {w : ℝ} (hw : 0 < w) :
    (multivariateGaussian 0 S).map (fun z : EuclideanSpace ℝ ι ↦ w • μ + Real.sqrt w • z) =
      multivariateGaussian (w • μ) (w • S) := by
  have hwS : (w • S).PosSemidef := hS.smul hw.le
  have : AEMeasurable (fun z : EuclideanSpace ℝ ι ↦ w • μ + Real.sqrt w • z)
      (multivariateGaussian 0 S) := (by fun_prop : Measurable _).aemeasurable
  have : IsProbabilityMeasure ((multivariateGaussian 0 S).map
      (fun z : EuclideanSpace ℝ ι ↦ w • μ + Real.sqrt w • z)) := inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hexp : (fun z : EuclideanSpace ℝ ι ↦
      Complex.exp ((⟪w • μ + Real.sqrt w • z, t⟫ : ℝ) * Complex.I)) =
      fun z ↦ Complex.exp ((⟪w • μ, t⟫ : ℝ) * Complex.I) *
        Complex.exp ((⟪z, Real.sqrt w • t⟫ : ℝ) * Complex.I) := by
    ext z; rw [← Complex.exp_add]; congr 1
    conv_lhs => rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    conv_rhs => rw [real_inner_smul_left, real_inner_smul_right]
    push_cast; ring
  rw [hexp, integral_const_mul]
  have hcf : (∫ z : EuclideanSpace ℝ ι,
      Complex.exp ((⟪z, Real.sqrt w • t⟫ : ℝ) * Complex.I) ∂(multivariateGaussian 0 S)) =
      charFun (multivariateGaussian 0 S) (Real.sqrt w • t) :=
    (charFun_apply (Real.sqrt w • t)).symm
  rw [hcf, charFun_multivariateGaussian hS (Real.sqrt w • t), charFun_multivariateGaussian hwS t]
  have hquad : (Real.sqrt w • t).ofLp ⬝ᵥ S *ᵥ (Real.sqrt w • t).ofLp =
      t.ofLp ⬝ᵥ (w • S) *ᵥ t.ofLp := by
    change (Real.sqrt w • t.ofLp) ⬝ᵥ S *ᵥ (Real.sqrt w • t.ofLp) =
      t.ofLp ⬝ᵥ (w • S) *ᵥ t.ofLp
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Real.mul_self_sqrt hw.le, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add,
    real_inner_comm (w • μ) t, hquad, sub_eq_add_neg]

private noncomputable def galPrefactor (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (x.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) /
    ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * Real.Gamma lam * S.det ^ (1 / 2 : ℝ))

private lemma galPrefactor_nonneg (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ ι) :
    0 ≤ galPrefactor μ S lam x := by
  have := hS.det_pos; have := Real.Gamma_pos_of_pos hlam
  dsimp only [galPrefactor]; positivity

private lemma gammaPDFReal_mul_multivariateGaussianPDFReal_eq
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {lam w : ℝ} (hw : 0 < w) (x : EuclideanSpace ℝ ι) :
    gammaPDFReal lam 1 w * TauCeti.Probability.multivariateGaussianPDFReal (w • μ) (w • S) x =
      galPrefactor μ S lam x *
        gigKernel (lam - (Fintype.card ι : ℝ) / 2)
          (2 + μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) (x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp) w := by
  set d : ℝ := (Fintype.card ι : ℝ)
  set qx : ℝ := x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp
  set qμ : ℝ := μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp
  set lin : ℝ := x.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hw.le,
    TauCeti.Probability.multivariateGaussianPDFReal_def, gigKernel_of_pos _ _ _ hw]
  have hdet_eq : (w • S).det ^ (-(1 : ℝ) / 2) = w ^ (-d / 2) * (S.det ^ (1 / 2 : ℝ))⁻¹ := by
    rw [Matrix.det_smul, Real.mul_rpow (pow_nonneg hw.le _) hS.det_pos.le,
      ← Real.rpow_natCast w (Fintype.card ι), ← Real.rpow_mul hw.le, ← Real.rpow_neg hS.det_pos.le]
    congr 1
    · change w ^ (d * (-(1 : ℝ) / 2)) = w ^ (-d / 2); congr 1; ring
    · congr 1; norm_num
  have hpi_eq : (2 * Real.pi) ^ (-d / 2) = ((2 * Real.pi) ^ (d / 2))⁻¹ := by
    rw [← Real.rpow_neg (by positivity)]; congr 1; ring
  have hquad_eq : ⟪x - w • μ, (w • S)⁻¹.toEuclideanLin (x - w • μ)⟫ =
      qx / w - 2 * lin + w * qμ := by
    rw [smul_matrix_inv hS hw.ne', inner_toEuclideanLin_eq_dotProduct]
    have hdiff : (x - w • μ).ofLp = x.ofLp - w • μ.ofLp := rfl
    rw [hdiff, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      inv_quad_symm hS μ.ofLp x.ofLp]
    change w⁻¹ * (qx - w * lin - w * (lin - w * qμ)) = qx / w - 2 * lin + w * qμ
    field_simp [hw.ne']; ring
  have hw_pow : w ^ (lam - 1) * w ^ (-d / 2) = w ^ (lam - d / 2 - 1) := by
    rw [← Real.rpow_add hw]; congr 1; ring
  have hexp_eq : Real.exp (-(1 * w)) *
      Real.exp (-⟪x - w • μ, (w • S)⁻¹.toEuclideanLin (x - w • μ)⟫ / 2) =
      Real.exp lin * Real.exp (-((2 + qμ) * w + qx / w) / 2) := by
    rw [hquad_eq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hdet_eq, hpi_eq, Real.one_rpow, one_div]
  dsimp only [galPrefactor]
  calc
    (Real.Gamma lam)⁻¹ * w ^ (lam - 1) * Real.exp (-(1 * w)) *
        (((2 * Real.pi) ^ (d / 2))⁻¹ * (w ^ (-d / 2) * (S.det ^ (1 / 2 : ℝ))⁻¹) *
          Real.exp (-⟪x - w • μ, (w • S)⁻¹.toEuclideanLin (x - w • μ)⟫ / 2))
      = ((2 * Real.pi) ^ (d / 2) * Real.Gamma lam * S.det ^ (1 / 2 : ℝ))⁻¹ *
          (w ^ (lam - 1) * w ^ (-d / 2)) *
          (Real.exp (-(1 * w)) *
            Real.exp (-⟪x - w • μ, (w • S)⁻¹.toEuclideanLin (x - w • μ)⟫ / 2)) := by ring
    _ = Real.exp lin / ((2 * Real.pi) ^ (d / 2) * Real.Gamma lam * S.det ^ (1 / 2 : ℝ)) *
          (w ^ (lam - d / 2 - 1) * Real.exp (-((2 + qμ) * w + qx / w) / 2)) := by
        rw [hw_pow, hexp_eq, div_eq_mul_inv]; ring

private lemma galPrefactor_mul_gigNormConst_eq
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ ι) :
    galPrefactor μ S lam x *
        gigNormConst (lam - (Fintype.card ι : ℝ) / 2)
          (2 + μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) (x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp) =
      multivariateGenAsymmetricLaplacePDFReal μ S lam x := by
  rw [gigNormConst_def, multivariateGenAsymmetricLaplacePDFReal_of_posDef μ hS hlam x]
  dsimp only [galPrefactor]
  have hexp : (lam - (Fintype.card ι : ℝ) / 2) / 2 = lam / 2 - (Fintype.card ι : ℝ) / 4 := by ring
  rw [hexp]; ring

private lemma inner_lintegral_eq_pdf_of_ne_zero
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {lam : ℝ} (hlam : 0 < lam) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    (∫⁻ w in Ioi (0 : ℝ),
      ENNReal.ofReal (galPrefactor μ S lam x *
        gigKernel (lam - (Fintype.card ι : ℝ) / 2)
          (2 + μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) (x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp) w)) =
      multivariateGenAsymmetricLaplacePDF μ S lam x := by
  set q : ℝ := lam - (Fintype.card ι : ℝ) / 2
  set a : ℝ := 2 + μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp
  set b : ℝ := x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp
  have ha : 0 < a := by have := inv_posSemidef_quad_nonneg hS μ.ofLp; linarith
  have hb : 0 < b := inv_posDef_quad_pos hS hx
  have hc : 0 ≤ galPrefactor μ S lam x := galPrefactor_nonneg μ hS hlam x
  have hint : IntegrableOn (fun w ↦ galPrefactor μ S lam x * gigKernel q a b w) (Ioi 0) :=
    (integrableOn_gigKernel_Ioi q ha hb).const_mul (galPrefactor μ S lam x)
  have hae : ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ galPrefactor μ S lam x * gigKernel q a b w :=
    ae_of_all _ fun w ↦ mul_nonneg hc (gigKernel_nonneg q a b w)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae, integral_const_mul,
    integral_gigKernel_Ioi q ha hb, galPrefactor_mul_gigNormConst_eq μ hS hlam x,
    multivariateGenAsymmetricLaplacePDF_eq_ofReal]

/-- **Lebesgue density of `\mathcal{GAL}_\iota(\mu, S, \lambda)`**: when `ι` is nonempty, `S` is
positive definite, and `0 < lam`, `multivariateGenAsymmetricLaplaceMeasure μ S lam` equals
`volume.withDensity (multivariateGenAsymmetricLaplacePDF μ S lam)`. -/
theorem multivariateGenAsymmetricLaplaceMeasure_eq_withDensity
    [Nonempty ι] (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    multivariateGenAsymmetricLaplaceMeasure μ S lam =
      volume.withDensity (multivariateGenAsymmetricLaplacePDF μ S lam) := by
  ext B hB
  rw [withDensity_apply _ hB,
    multivariateGenAsymmetricLaplaceMeasure_of_posSemidef μ hS.posSemidef hlam]
  set γ := gammaMeasure lam 1
  set η := multivariateGaussian 0 S
  set g : ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun p ↦ p.1 • μ + Real.sqrt p.1 • p.2
  have hg : Measurable g := by fun_prop
  rw [Measure.map_apply hg hB, Measure.prod_apply (hg hB)]
  have hγ_eq : γ = (volume.restrict (Ioi (0 : ℝ))).withDensity (gammaPDF lam 1) :=
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi lam 1
  have hsec_meas : Measurable fun w : ℝ ↦ η (Prod.mk w ⁻¹' (g ⁻¹' B)) :=
    measurable_measure_prodMk_left (hg hB)
  rw [hγ_eq, lintegral_withDensity_eq_lintegral_mul _
    (TauCeti.Probability.measurable_gammaPDF lam 1) hsec_meas]
  simp only [Pi.mul_apply]
  set F : ℝ → EuclideanSpace ℝ ι → ℝ≥0∞ := fun w x ↦
    ENNReal.ofReal (galPrefactor μ S lam x *
      gigKernel (lam - (Fintype.card ι : ℝ) / 2)
        (2 + μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) (x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp) w)
  have hcongr_w : EqOn (fun w : ℝ ↦ gammaPDF lam 1 w * η (Prod.mk w ⁻¹' (g ⁻¹' B)))
      (fun w : ℝ ↦ ∫⁻ x in B, F w x) (Ioi 0) := by
    intro w (hw : 0 < w)
    dsimp only
    have hpre : Prod.mk w ⁻¹' (g ⁻¹' B) =
        (fun z : EuclideanSpace ℝ ι ↦ w • μ + Real.sqrt w • z) ⁻¹' B := rfl
    rw [hpre, ← Measure.map_apply (by fun_prop) hB,
      map_scale_shift_multivariateGaussian μ hS.posSemidef hw,
      TauCeti.Probability.multivariateGaussian_eq_withDensity (hS.smul hw) (w • μ),
      withDensity_apply _ hB, ← lintegral_const_mul _
        (TauCeti.Probability.measurable_multivariateGaussianPDF (w • μ) (w • S))]
    refine setLIntegral_congr_fun hB fun x _ ↦ ?_
    have hgam_nn : 0 ≤ gammaPDFReal lam 1 w := by
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg hw.le]
      have := Real.Gamma_pos_of_pos hlam
      positivity
    have hgam_eq : gammaPDF lam 1 w = ENNReal.ofReal (gammaPDFReal lam 1 w) := by
      rw [gammaPDF_eq, TauCeti.Probability.gammaPDFReal_of_nonneg hw.le, ite_eq_left hw.le]
    rw [hgam_eq, TauCeti.Probability.multivariateGaussianPDF_def, ← ENNReal.ofReal_mul hgam_nn,
      gammaPDFReal_mul_multivariateGaussianPDFReal_eq μ hS hw x]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_w]
  have hF_meas : Measurable (Function.uncurry F) := by
    have hpref : Measurable fun x : EuclideanSpace ℝ ι ↦ galPrefactor μ S lam x := by
      dsimp only [galPrefactor]
      simp_rw [dotProduct, Matrix.mulVec]
      fun_prop
    have hqx : Measurable fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp := by
      simp_rw [dotProduct, Matrix.mulVec]; fun_prop
    have hker : Measurable fun p : ℝ × EuclideanSpace ℝ ι ↦
        gigKernel (lam - (Fintype.card ι : ℝ) / 2)
          (2 + μ.ofLp ⬝ᵥ S⁻¹ *ᵥ μ.ofLp) (p.2.ofLp ⬝ᵥ S⁻¹ *ᵥ p.2.ofLp) p.1 :=
      measurable_uncurry_gigKernel.comp
        ((measurable_const.prodMk (measurable_const.prodMk (hqx.comp measurable_snd))).prodMk
          measurable_fst)
    exact ((hpref.comp measurable_snd).mul hker).ennreal_ofReal
  rw [lintegral_lintegral_swap hF_meas.aemeasurable]
  have hnontriv : Nontrivial (EuclideanSpace ℝ ι) := by
    let i₀ := Classical.arbitrary ι
    refine ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h
    simp at h0
  have hvol0 : (volume : Measure (EuclideanSpace ℝ ι)) {0} = 0 := measure_singleton 0
  have hae_ne : ∀ᵐ x ∂(volume.restrict B), x ≠ (0 : EuclideanSpace ℝ ι) := by
    rw [ae_iff]; simp only [not_not]
    exact le_antisymm ((Measure.restrict_apply_le B _).trans hvol0.le) bot_le
  refine lintegral_congr_ae ?_
  filter_upwards [hae_ne] with x hx
  exact inner_lintegral_eq_pdf_of_ne_zero μ hS hlam hx

/-- `multivariateGenAsymmetricLaplacePDFReal μ S lam` is Lebesgue integrable when `ι` is
nonempty, `S.PosDef`, and `0 < lam`. -/
theorem integrable_multivariateGenAsymmetricLaplacePDFReal [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (multivariateGenAsymmetricLaplacePDFReal μ S lam) := by
  have := isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure μ hS.posSemidef hlam
  exact TauCeti.MeasureTheory.integrable_of_eq_withDensity
    (multivariateGenAsymmetricLaplaceMeasure_eq_withDensity μ hS hlam)
    (measurable_multivariateGenAsymmetricLaplacePDFReal μ S lam).aemeasurable
    (ae_of_all _ (multivariateGenAsymmetricLaplacePDFReal_nonneg μ S lam))

/-- When `ι` is nonempty, `S.PosDef`, and `0 < lam`, `multivariateGenAsymmetricLaplacePDFReal`
integrates to `1` over `EuclideanSpace ℝ ι`. -/
theorem integral_multivariateGenAsymmetricLaplacePDFReal_eq_one [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : EuclideanSpace ℝ ι, multivariateGenAsymmetricLaplacePDFReal μ S lam x = 1 := by
  have := isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure μ hS.posSemidef hlam
  have hint := TauCeti.MeasureTheory.integral_withDensity_ofReal (μ := volume)
    (measurable_multivariateGenAsymmetricLaplacePDFReal μ S lam).aemeasurable
    (ae_of_all _ (multivariateGenAsymmetricLaplacePDFReal_nonneg μ S lam)) (fun _ ↦ (1 : ℝ))
  rw [← funext (multivariateGenAsymmetricLaplacePDF_eq_ofReal μ S lam),
    ← multivariateGenAsymmetricLaplaceMeasure_eq_withDensity μ hS hlam] at hint
  simpa using hint.symm

/-- Total `ℝ≥0∞` mass of `multivariateGenAsymmetricLaplacePDF`. -/
@[simp]
theorem lintegral_multivariateGenAsymmetricLaplacePDF_eq_one [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ x : EuclideanSpace ℝ ι, multivariateGenAsymmetricLaplacePDF μ S lam x = 1 := by
  simp_rw [multivariateGenAsymmetricLaplacePDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_multivariateGenAsymmetricLaplacePDFReal μ hS hlam)
      (ae_of_all _ (multivariateGenAsymmetricLaplacePDFReal_nonneg μ S lam)),
    integral_multivariateGenAsymmetricLaplacePDFReal_eq_one μ hS hlam, ENNReal.ofReal_one]

/-- A random vector with law `multivariateGenAsymmetricLaplaceMeasure μ S lam` has a Lebesgue
density when `ι` is nonempty, `S.PosDef`, and `0 < lam`. -/
theorem hasPDF_of_hasLaw_multivariateGenAsymmetricLaplaceMeasure
    [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hX : HasLaw X (multivariateGenAsymmetricLaplaceMeasure μ S lam) P) : HasPDF X P :=
  HasLaw.hasPDF (by rwa [← multivariateGenAsymmetricLaplaceMeasure_eq_withDensity μ hS hlam])
    (measurable_multivariateGenAsymmetricLaplacePDF μ S lam).aemeasurable

/-- Identification of `MeasureTheory.pdf` for a random vector with law
`multivariateGenAsymmetricLaplaceMeasure μ S lam`. -/
theorem pdf_eq_multivariateGenAsymmetricLaplacePDF_of_hasLaw
    [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hX : HasLaw X (multivariateGenAsymmetricLaplaceMeasure μ S lam) P) :
    pdf X P =ᵐ[volume] multivariateGenAsymmetricLaplacePDF μ S lam :=
  HasLaw.pdf_eq (by rwa [← multivariateGenAsymmetricLaplaceMeasure_eq_withDensity μ hS hlam])
    (measurable_multivariateGenAsymmetricLaplacePDF μ S lam).aemeasurable

/-- Radon–Nikodym derivative of `multivariateGenAsymmetricLaplaceMeasure μ S lam` w.r.t.
Lebesgue measure. -/
theorem rnDeriv_multivariateGenAsymmetricLaplaceMeasure [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    (multivariateGenAsymmetricLaplaceMeasure μ S lam).rnDeriv volume =ᵐ[volume]
      multivariateGenAsymmetricLaplacePDF μ S lam := by
  rw [multivariateGenAsymmetricLaplaceMeasure_eq_withDensity μ hS hlam]
  exact Measure.rnDeriv_withDensity volume (measurable_multivariateGenAsymmetricLaplacePDF μ S lam)

/-- Density characterization of `HasLaw X (multivariateGenAsymmetricLaplaceMeasure μ S lam) P`. -/
theorem hasLaw_multivariateGenAsymmetricLaplaceMeasure_iff_pdf
    [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    HasLaw X (multivariateGenAsymmetricLaplaceMeasure μ S lam) P ↔
      HasPDF X P ∧ pdf X P =ᵐ[volume] multivariateGenAsymmetricLaplacePDF μ S lam := by
  refine ⟨fun hX ↦ ⟨hasPDF_of_hasLaw_multivariateGenAsymmetricLaplaceMeasure μ hS hlam hX,
      pdf_eq_multivariateGenAsymmetricLaplacePDF_of_hasLaw μ hS hlam hX⟩,
    fun ⟨hpdf, heq⟩ ↦ ?_⟩
  have h1 : HasLaw X (volume.withDensity (pdf X P)) P :=
    ⟨hpdf.aemeasurable, map_eq_withDensity_pdf X P volume⟩
  rwa [withDensity_congr_ae heq,
    ← multivariateGenAsymmetricLaplaceMeasure_eq_withDensity μ hS hlam] at h1

/-- **Lebesgue density of `\mathcal{AL}_\iota(\mu, S)`** when `Nonempty ι` and `S.PosDef`. -/
theorem multivariateAsymmetricLaplaceMeasure_eq_withDensity [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    multivariateAsymmetricLaplaceMeasure μ S =
      volume.withDensity (multivariateAsymmetricLaplacePDF μ S) :=
  multivariateGenAsymmetricLaplaceMeasure_eq_withDensity μ hS zero_lt_one

/-- `multivariateAsymmetricLaplacePDFReal μ S` is integrable when `Nonempty ι` and `S.PosDef`. -/
theorem integrable_multivariateAsymmetricLaplacePDFReal [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (multivariateAsymmetricLaplacePDFReal μ S) :=
  integrable_multivariateGenAsymmetricLaplacePDFReal μ hS zero_lt_one

/-- `multivariateAsymmetricLaplacePDFReal μ S` integrates to `1` over `EuclideanSpace ℝ ι`. -/
theorem integral_multivariateAsymmetricLaplacePDFReal_eq_one [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ ι, multivariateAsymmetricLaplacePDFReal μ S x = 1 :=
  integral_multivariateGenAsymmetricLaplacePDFReal_eq_one μ hS zero_lt_one

/-- Total `ℝ≥0∞` mass of `multivariateAsymmetricLaplacePDF`. -/
@[simp]
theorem lintegral_multivariateAsymmetricLaplacePDF_eq_one [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫⁻ x : EuclideanSpace ℝ ι, multivariateAsymmetricLaplacePDF μ S x = 1 :=
  lintegral_multivariateGenAsymmetricLaplacePDF_eq_one μ hS zero_lt_one

/-- A random vector with law `multivariateAsymmetricLaplaceMeasure μ S` has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_multivariateAsymmetricLaplaceMeasure [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hX : HasLaw X (multivariateAsymmetricLaplaceMeasure μ S) P) : HasPDF X P :=
  hasPDF_of_hasLaw_multivariateGenAsymmetricLaplaceMeasure μ hS zero_lt_one hX

/-- Identification of `MeasureTheory.pdf` for `multivariateAsymmetricLaplaceMeasure μ S`. -/
theorem pdf_eq_multivariateAsymmetricLaplacePDF_of_hasLaw [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hX : HasLaw X (multivariateAsymmetricLaplaceMeasure μ S) P) :
    pdf X P =ᵐ[volume] multivariateAsymmetricLaplacePDF μ S :=
  pdf_eq_multivariateGenAsymmetricLaplacePDF_of_hasLaw μ hS zero_lt_one hX

/-- Radon–Nikodym derivative of `multivariateAsymmetricLaplaceMeasure μ S` w.r.t. Lebesgue. -/
theorem rnDeriv_multivariateAsymmetricLaplaceMeasure [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (multivariateAsymmetricLaplaceMeasure μ S).rnDeriv volume =ᵐ[volume]
      multivariateAsymmetricLaplacePDF μ S :=
  rnDeriv_multivariateGenAsymmetricLaplaceMeasure μ hS zero_lt_one

/-- Density characterization of `HasLaw X (multivariateAsymmetricLaplaceMeasure μ S) P`. -/
theorem hasLaw_multivariateAsymmetricLaplaceMeasure_iff_pdf [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    HasLaw X (multivariateAsymmetricLaplaceMeasure μ S) P ↔
      HasPDF X P ∧ pdf X P =ᵐ[volume] multivariateAsymmetricLaplacePDF μ S :=
  hasLaw_multivariateGenAsymmetricLaplaceMeasure_iff_pdf μ hS zero_lt_one

/-! ### Concrete non-diagonal 2D witness -/

section Witness

/-- Positive definiteness of the non-diagonal `2 × 2` witness scatter matrix `!![2, 1; 1, 2]`. -/
theorem witnessGALMatrix_posDef :
    (!![(2 : ℝ), 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hquad : star x ⬝ᵥ (!![(2 : ℝ), 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num; ring
    rw [hquad]
    have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases h01 with h0 | h1 <;> positivity

/-- The `Fin 2` witness `\mathcal{GAL}_2((1, -2), !![2, 1; 1, 2], 3 / 2)` is a probability
measure with a Lebesgue density, explicit characteristic function, mean `(3 / 2, -3)`, and
covariance matrix `!![9 / 2, -3 / 2; -3 / 2, 9]`. -/
theorem witnessGAL_properties :
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(1 : ℝ), -2])
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 2]
    let ν := multivariateGenAsymmetricLaplaceMeasure μ S (3 / 2)
    S 0 1 ≠ 0 ∧ IsProbabilityMeasure ν ∧ HasPDF id ν ∧
      (∀ t : EuclideanSpace ℝ (Fin 2),
        charFun ν t =
          (1 + (t 0 ^ 2 + t 0 * t 1 + t 1 ^ 2 : ℝ) -
            Complex.I * ((t 0 - 2 * t 1 : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ))) ∧
      (∫ x, x ∂ν) = (3 / 2 : ℝ) • μ ∧
      TauCeti.covMatrix ν = !![(9 / 2 : ℝ), -3 / 2; -3 / 2, 9] := by
  intro μ S ν
  have hS : S.PosDef := witnessGALMatrix_posDef
  have hlam : (0 : ℝ) < 3 / 2 := by norm_num
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure μ hS.posSemidef hlam
  refine ⟨?_, hprob, ?_, ?_, ?_, ?_⟩
  · simp [S]
  · exact hasPDF_of_hasLaw_multivariateGenAsymmetricLaplaceMeasure μ hS hlam HasLaw.id
  · intro t
    rw [charFun_multivariateGenAsymmetricLaplaceMeasure μ hS.posSemidef hlam t]
    have hqr : (1 / 2 : ℝ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp) = t 0 ^ 2 + t 0 * t 1 + t 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, S]; norm_num; ring
    have hq : (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) =
        (t 0 ^ 2 + t 0 * t 1 + t 1 ^ 2 : ℝ) := by rw [← hqr]; push_cast; ring
    have hl : (⟪μ, t⟫ : ℝ) = t 0 - 2 * t 1 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, μ]
      norm_num; ring
    rw [hq, hl]; norm_num
  · exact integral_id_multivariateGenAsymmetricLaplaceMeasure μ hS.posSemidef hlam
  · rw [covMatrix_multivariateGenAsymmetricLaplaceMeasure μ hS.posSemidef hlam]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, S, μ] <;> norm_num

end Witness

end ProbabilityTheory

end
