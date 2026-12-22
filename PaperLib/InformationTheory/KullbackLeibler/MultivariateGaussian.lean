module

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Multivariate Gaussian Relative Entropy, Moment-Projection Optimality, and Correlation Matrices

This module develops the Kullback–Leibler divergence theory of multivariate Gaussian Borel
probability measures (`ProbabilityTheory.multivariateGaussian`) on `EuclideanSpace ℝ ι`, covering:

1. **Log-likelihood ratio and shifted quadratic moment decomposition**: mutual absolute
   continuity of nondegenerate multivariate Gaussian laws (`S.PosDef`) with respect to Lebesgue
   measure and each other, the quadratic log-likelihood ratio formula for
   `llr (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)`, and the shifted quadratic
   moment identity for symmetric `B` and square-integrable probability measures `P` on
   `EuclideanSpace ℝ ι`.
2. **Closed-form relative entropy, Jeffreys divergence, and diagonal congruence invariance**: exact
   extended-nonnegative and real formulas for `klDiv` and `jeffreysDiv` between nondegenerate
   multivariate Gaussians, equal-covariance and equal-mean specializations, and scale invariance
   under diagonal congruence `S = D * R * D`.
3. **Multivariate Gaussian Pythagorean identity and moment-projection optimality**: Csiszár's
   Pythagorean identity `klDiv P N₀ = klDiv P N + klDiv N N₀` for square-integrable probability
   measures `P` with mean `m` and positive-definite covariance `S = TauCeti.covMatrix P` (where
   `N = multivariateGaussian m S` and `N₀ = multivariateGaussian m₀ S₀`),
   minimum-relative-entropy optimality, unique attainment when finite, and a genuine non-Gaussian
   bimodal witness on `EuclideanSpace ℝ (Fin 2)`.
4. **Correlation inverse diagonal bound and equicorrelated covariance matrices**: the sharp diagonal
   precision bound `1 ≤ R⁻¹ j j` with equality iff `∀ i ≠ j, R i j = 0`, its bridge to
   coordinatewise independence under `multivariateGaussian`, and exact determinant,
   positive-definiteness, inverse, and Gaussian KL formulas for `Matrix.equicorr ι ρ`.

## Main declarations

* `InformationTheory.multivariateGaussian_absolutelyContinuous_volume`,
  `InformationTheory.volume_absolutelyContinuous_multivariateGaussian`,
  `InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian`,
  `InformationTheory.llr_multivariateGaussian_ae_volume`,
  `InformationTheory.llr_multivariateGaussian_ae`: mutual absolute continuity and quadratic
  log-likelihood ratio of nondegenerate multivariate Gaussians.
* `InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two`,
  `InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add`: integrability and shifted
  quadratic-form moment identity on `EuclideanSpace ℝ ι`.
* `InformationTheory.integrable_llr_multivariateGaussian`,
  `InformationTheory.klDiv_multivariateGaussian_ne_top`,
  `InformationTheory.toReal_klDiv_multivariateGaussian`,
  `InformationTheory.klDiv_multivariateGaussian`,
  `InformationTheory.toReal_klDiv_multivariateGaussian_same_cov`,
  `InformationTheory.klDiv_multivariateGaussian_same_cov`,
  `InformationTheory.toReal_klDiv_multivariateGaussian_same_mean`,
  `InformationTheory.klDiv_multivariateGaussian_same_mean`,
  `InformationTheory.jeffreysDiv_multivariateGaussian_ne_top`,
  `InformationTheory.toReal_jeffreysDiv_multivariateGaussian`,
  `InformationTheory.jeffreysDiv_multivariateGaussian`: closed-form relative entropy and Jeffreys
  divergence for nondegenerate multivariate Gaussians.
* `Matrix.posDef_diagonal_mul_mul_diagonal_iff`,
  `InformationTheory.inner_inv_diagonal_mul_mul_diagonal`,
  `InformationTheory.klDiv_multivariateGaussian_diagonal_congruence`: diagonal congruence invariance
  of multivariate Gaussian relative entropy and Mahalanobis quadratic forms.
* `InformationTheory.klDiv_eq_klDiv_multivariateGaussian_add`,
  `InformationTheory.klDiv_eq_klDiv_multivariateGaussian_covMatrix_add`,
  `InformationTheory.klDiv_multivariateGaussian_le_klDiv`,
  `InformationTheory.klDiv_multivariateGaussian_covMatrix_le_klDiv`,
  `InformationTheory.klDiv_eq_klDiv_multivariateGaussian_iff`,
  `InformationTheory.klDiv_eq_klDiv_multivariateGaussian_covMatrix_iff`: multivariate Gaussian
  Pythagorean identity and moment-projection optimality.
* `InformationTheory.bivariateGaussianMixture`,
  `InformationTheory.exists_nonGaussian_klDiv_multivariateGaussian_lt`: bivariate non-Gaussian
  witness exercising both branches of the finite-KL optimality characterization.
* `Matrix.PosDef.one_le_inv_diag`, `Matrix.PosDef.inv_diag_eq_one_iff`,
  `InformationTheory.indepFun_eval_rest_multivariateGaussian_iff`,
  `InformationTheory.inv_diag_eq_one_iff_indepFun_eval_rest`: correlation inverse diagonal bound
  and independence characterization.
* `Matrix.equicorr`, `Matrix.equicorr_def`, `Matrix.equicorr_apply`,
  `Matrix.isHermitian_equicorr`, `Matrix.isSymm_equicorr`, `Matrix.det_equicorr`,
  `Matrix.posDef_equicorr_iff`, `Matrix.posDef_equicorr_of_mem_Ioo`, `Matrix.inv_equicorr`,
  `InformationTheory.toReal_klDiv_multivariateGaussian_equicorr_fin_two`,
  `InformationTheory.toReal_klDiv_multivariateGaussian_one_equicorr_fin_two`,
  `InformationTheory.toReal_klDiv_multivariateGaussian_equicorr_fin`: equicorrelated covariance
  matrix API and closed-form multivariate Gaussian KL divergences.

## References

* Nabaneet Das, Subir K. Bhandari, *Bound on FWER for correlated normal distribution*,
  arXiv:1908.02193 (2019) (source licensed under CC0 1.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace InformationTheory

/-! ### 1. Log-likelihood ratio and shifted quadratic moment decomposition -/

section LlrAndMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every nondegenerate multivariate Gaussian measure on `EuclideanSpace ℝ ι` is absolutely
continuous with respect to Lebesgue measure. -/
theorem multivariateGaussian_absolutelyContinuous_volume (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    multivariateGaussian m S ≪ volume := by
  rw [multivariateGaussian_eq_withDensity hS]
  exact withDensity_absolutelyContinuous _ _

/-- Lebesgue measure on `EuclideanSpace ℝ ι` is absolutely continuous with respect to every
nondegenerate multivariate Gaussian measure. -/
theorem volume_absolutelyContinuous_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (volume : Measure (EuclideanSpace ℝ ι)) ≪ multivariateGaussian m S := by
  rw [multivariateGaussian_eq_withDensity hS, multivariateGaussianPDF_def]
  exact absolutelyContinuous_withDensity_ofReal
    (measurable_multivariateGaussianPDFReal m S).aemeasurable
    (.of_forall (multivariateGaussianPDFReal_pos hS.det_pos m))

/-- Any two nondegenerate multivariate Gaussian measures on `EuclideanSpace ℝ ι` are mutually
absolutely continuous. -/
theorem multivariateGaussian_absolutelyContinuous_multivariateGaussian
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    multivariateGaussian m₁ S₁ ≪ multivariateGaussian m₂ S₂ :=
  (multivariateGaussian_absolutelyContinuous_volume m₁ hS₁).trans
    (volume_absolutelyContinuous_multivariateGaussian m₂ hS₂)

/-- For positive-definite covariance matrices `S₁` and `S₂`, the log-likelihood ratio between
`multivariateGaussian m₁ S₁` and `multivariateGaussian m₂ S₂` agrees Lebesgue-almost everywhere
with the quadratic form
`x ↦ 2⁻¹ * (log (S₂.det / S₁.det) - ⟪x - m₁, S₁⁻¹ x - m₁⟫ + ⟪x - m₂, S₂⁻¹ x - m₂⟫)`. -/
theorem llr_multivariateGaussian_ae_volume (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    llr (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =ᵐ[volume]
      fun x ↦ 2⁻¹ * (Real.log (S₂.det / S₁.det) -
        ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ + ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫) := by
  have hac₂ := volume_absolutelyContinuous_multivariateGaussian m₂ hS₂
  have hdiv : (multivariateGaussian m₁ S₁).rnDeriv (multivariateGaussian m₂ S₂) =ᵐ[volume]
      fun x ↦ (multivariateGaussian m₁ S₁).rnDeriv volume x /
        (multivariateGaussian m₂ S₂).rnDeriv volume x :=
    hac₂.ae_le (Measure.rnDeriv_eq_div
      (multivariateGaussian_absolutelyContinuous_volume m₁ hS₁)
      (multivariateGaussian_absolutelyContinuous_volume m₂ hS₂))
  filter_upwards [hdiv, rnDeriv_multivariateGaussian hS₁ m₁,
    rnDeriv_multivariateGaussian hS₂ m₂] with x hx h₁ h₂
  have hp₁ : 0 < multivariateGaussianPDFReal m₁ S₁ x :=
    multivariateGaussianPDFReal_pos hS₁.det_pos m₁ x
  have hp₂ : 0 < multivariateGaussianPDFReal m₂ S₂ x :=
    multivariateGaussianPDFReal_pos hS₂.det_pos m₂ x
  have hdet₁ : 0 < S₁.det := hS₁.det_pos
  have hdet₂ : 0 < S₂.det := hS₂.det_pos
  rw [llr, hx, h₁, h₂, ENNReal.toReal_div, toReal_multivariateGaussianPDF,
    toReal_multivariateGaussianPDF, Real.log_div hp₁.ne' hp₂.ne',
    multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet₁ _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet₂ _).ne',
    Real.log_exp, Real.log_exp, Real.log_rpow hdet₁, Real.log_rpow hdet₂,
    Real.log_div hdet₂.ne' hdet₁.ne']
  ring

/-- For positive-definite covariance matrices `S₁` and `S₂`, the log-likelihood ratio between
`multivariateGaussian m₁ S₁` and `multivariateGaussian m₂ S₂` agrees
`multivariateGaussian m₁ S₁`-almost everywhere with its Lebesgue-a.e. quadratic formula. -/
theorem llr_multivariateGaussian_ae (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    llr (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =ᵐ[multivariateGaussian m₁ S₁]
      fun x ↦ 2⁻¹ * (Real.log (S₂.det / S₁.det) -
        ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ + ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫) :=
  (multivariateGaussian_absolutelyContinuous_volume m₁ hS₁).ae_le
    (llr_multivariateGaussian_ae_volume m₁ m₂ hS₁ hS₂)

/-- Under any Borel probability measure `P` on `EuclideanSpace ℝ ι` for which `id` belongs to
`L²(P)`, every shifted quadratic form `x ↦ ⟪x - c, B.toEuclideanLin (x - c)⟫` is integrable. -/
theorem integrable_inner_toEuclideanLin_sub_of_memLp_two {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (B : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ ⟪x - c, B.toEuclideanLin (x - c)⟫) P := by
  have hsub : MemLp (fun x : EuclideanSpace ℝ ι ↦ x - c) 2 P := hP.sub (memLp_const c)
  have hint := hsub.integrable_inner_toEuclideanLin B
  simpa only [real_inner_comm] using hint

/-- **Shifted quadratic-form expectation identity**: for a Borel probability measure `P` on
`EuclideanSpace ℝ ι` with `MemLp id 2 P`, a symmetric matrix `B : Matrix ι ι ℝ`
(`B.IsHermitian`), and any center `c : EuclideanSpace ℝ ι`,
`∫ x, ⟪x - c, B.toEuclideanLin (x - c)⟫ ∂P` equals
`(B * TauCeti.covMatrix P).trace + ⟪m - c, B.toEuclideanLin (m - c)⟫` where `m = ∫ y, y ∂P`. -/
theorem integral_inner_toEuclideanLin_sub_eq_trace_add {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪x - c, B.toEuclideanLin (x - c)⟫ ∂P =
      (B * TauCeti.covMatrix P).trace +
        ⟪(∫ y, y ∂P) - c, B.toEuclideanLin ((∫ y, y ∂P) - c)⟫ := by
  set m := ∫ y, y ∂P
  have hsym : B.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hsub_mem : MemLp (fun x : EuclideanSpace ℝ ι ↦ x - m) 2 P := hP.sub (memLp_const m)
  have hquad : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x - m, B.toEuclideanLin (x - m)⟫) P :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two hP B m
  have hlin : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ 2 * ⟪x - m, B.toEuclideanLin (m - c)⟫) P :=
    ((hsub_mem.integrable one_le_two).inner_const (B.toEuclideanLin (m - c))).const_mul 2
  have hcov : ∫ x, ⟪x - m, B.toEuclideanLin (x - m)⟫ ∂P = (B * TauCeti.covMatrix P).trace := by
    have hcov_eq : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - m, B.toEuclideanLin (x - m)⟫) =
        fun x ↦ ⟪B.toEuclideanLin (x - m), x - m⟫ := funext fun x ↦ real_inner_comm _ _
    rw [hcov_eq]
    exact TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix P hP B
  have hmean0 : ∫ x, ⟪x - m, B.toEuclideanLin (m - c)⟫ ∂P = 0 := by
    have h0 : ∫ x, x - m ∂P = 0 := by
      rw [integral_sub (f := fun x ↦ x) (hP.integrable one_le_two) (integrable_const m),
        integral_const, probReal_univ, one_smul, sub_self]
    have hmean_eq : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - m, B.toEuclideanLin (m - c)⟫) =
        fun x ↦ ⟪B.toEuclideanLin (m - c), x - m⟫ := funext fun x ↦ real_inner_comm _ _
    rw [hmean_eq, integral_inner (hsub_mem.integrable one_le_two), h0, inner_zero_right]
  have hpt : ∀ x : EuclideanSpace ℝ ι, ⟪x - c, B.toEuclideanLin (x - c)⟫ =
      (⟪x - m, B.toEuclideanLin (x - m)⟫ + 2 * ⟪x - m, B.toEuclideanLin (m - c)⟫) +
        ⟪m - c, B.toEuclideanLin (m - c)⟫ := fun x ↦ by
    have hx : x - c = (x - m) + (m - c) := by abel
    have hcross : ⟪m - c, B.toEuclideanLin (x - m)⟫ = ⟪x - m, B.toEuclideanLin (m - c)⟫ :=
      (real_inner_comm _ _).trans (hsym (x - m) (m - c))
    rw [hx, map_add, inner_add_left, inner_add_right, inner_add_right, hcross]
    ring
  rw [integral_congr_ae (.of_forall hpt),
    integral_add (f := fun x ↦ ⟪x - m, B.toEuclideanLin (x - m)⟫ +
      2 * ⟪x - m, B.toEuclideanLin (m - c)⟫) (hquad.add hlin) (integrable_const _),
    integral_add (f := fun x ↦ ⟪x - m, B.toEuclideanLin (x - m)⟫) hquad hlin,
    integral_const_mul, hmean0, mul_zero, add_zero, hcov, integral_const, probReal_univ,
    one_smul]

private lemma integrable_mvn_quadratic_of_memLp_two {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (m₁ m₂ : EuclideanSpace ℝ ι)
    (S₁ S₂ : Matrix ι ι ℝ) :
    Integrable (fun x ↦ 2⁻¹ * (Real.log (S₂.det / S₁.det) -
      ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ + ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫)) P := by
  have h1 := integrable_inner_toEuclideanLin_sub_of_memLp_two hP S₁⁻¹ m₁
  have h2 := integrable_inner_toEuclideanLin_sub_of_memLp_two hP S₂⁻¹ m₂
  exact (((integrable_const _).sub h1).add h2).const_mul _

private lemma integral_mvn_quadratic_of_memLp_two {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (m₁ m₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ∫ x, (2⁻¹ * (Real.log (S₂.det / S₁.det) -
      ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ + ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫)) ∂P =
      2⁻¹ * (Real.log (S₂.det / S₁.det) -
        ((S₁⁻¹ * TauCeti.covMatrix P).trace +
          ⟪(∫ y, y ∂P) - m₁, S₁⁻¹.toEuclideanLin ((∫ y, y ∂P) - m₁)⟫) +
        ((S₂⁻¹ * TauCeti.covMatrix P).trace +
          ⟪(∫ y, y ∂P) - m₂, S₂⁻¹.toEuclideanLin ((∫ y, y ∂P) - m₂)⟫)) := by
  have h1 := integrable_inner_toEuclideanLin_sub_of_memLp_two hP S₁⁻¹ m₁
  have h2 := integrable_inner_toEuclideanLin_sub_of_memLp_two hP S₂⁻¹ m₂
  rw [integral_const_mul,
    integral_add (f := fun x ↦ Real.log (S₂.det / S₁.det) -
      ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫) ((integrable_const _).sub h1) h2,
    integral_sub (f := fun _ ↦ Real.log (S₂.det / S₁.det)) (integrable_const _) h1,
    integral_const, probReal_univ, one_smul,
    integral_inner_toEuclideanLin_sub_eq_trace_add hP hS₁.inv.isHermitian m₁,
    integral_inner_toEuclideanLin_sub_eq_trace_add hP hS₂.inv.isHermitian m₂]

end LlrAndMoments

/-! ### 2. Closed-form relative entropy, Jeffreys divergence, and diagonal congruence invariance -/

section ClosedForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For positive-definite covariance matrices `S₁` and `S₂`, the log-likelihood ratio
`llr (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)` is integrable under
`multivariateGaussian m₁ S₁`. -/
theorem integrable_llr_multivariateGaussian (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Integrable (llr (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂))
      (multivariateGaussian m₁ S₁) :=
  (integrable_congr (llr_multivariateGaussian_ae m₁ m₂ hS₁ hS₂)).mpr
    (integrable_mvn_quadratic_of_memLp_two IsGaussian.memLp_two_id m₁ m₂ S₁ S₂)

/-- Relative entropy between two nondegenerate multivariate Gaussian measures on
`EuclideanSpace ℝ ι` is finite. -/
theorem klDiv_multivariateGaussian_ne_top {m₁ m₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ≠ ∞ :=
  klDiv_ne_top (multivariateGaussian_absolutelyContinuous_multivariateGaussian m₁ m₂ hS₁ hS₂)
    (integrable_llr_multivariateGaussian m₁ m₂ hS₁ hS₂)

/-- Real-valued closed form for the Kullback–Leibler divergence between two nondegenerate
multivariate Gaussian measures on `EuclideanSpace ℝ ι`. -/
theorem toReal_klDiv_multivariateGaussian (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal =
      2⁻¹ * (Real.log (S₂.det / S₁.det) - (Fintype.card ι : ℝ) + (S₂⁻¹ * S₁).trace +
        ⟪m₂ - m₁, S₂⁻¹.toEuclideanLin (m₂ - m₁)⟫) := by
  have hac := multivariateGaussian_absolutelyContinuous_multivariateGaussian m₁ m₂ hS₁ hS₂
  have hinv₁ : S₁⁻¹ * S₁ = 1 :=
    Matrix.nonsing_inv_mul S₁ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne')
  have hquad_neg : ⟪m₁ - m₂, S₂⁻¹.toEuclideanLin (m₁ - m₂)⟫ =
      ⟪m₂ - m₁, S₂⁻¹.toEuclideanLin (m₂ - m₁)⟫ := by
    have h : m₁ - m₂ = -(m₂ - m₁) := by abel
    rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_congr_ae (llr_multivariateGaussian_ae m₁ m₂ hS₁ hS₂),
    integral_mvn_quadratic_of_memLp_two IsGaussian.memLp_two_id m₁ m₂ hS₁ hS₂,
    integral_id_multivariateGaussian, covMatrix_multivariateGaussian m₁ hS₁.posSemidef,
    hinv₁, Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero, hquad_neg]
  ring

/-- Extended-nonnegative closed form for the Kullback–Leibler divergence between two nondegenerate
multivariate Gaussian measures on `EuclideanSpace ℝ ι`. -/
theorem klDiv_multivariateGaussian (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal (2⁻¹ * (Real.log (S₂.det / S₁.det) - (Fintype.card ι : ℝ) +
        (S₂⁻¹ * S₁).trace + ⟪m₂ - m₁, S₂⁻¹.toEuclideanLin (m₂ - m₁)⟫)) := by
  rw [← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top hS₁ hS₂),
    toReal_klDiv_multivariateGaussian m₁ m₂ hS₁ hS₂]

/-- Real-valued equal-covariance specialization: for common positive-definite covariance `S`,
`(klDiv (multivariateGaussian m₁ S) (multivariateGaussian m₂ S)).toReal =
  2⁻¹ * ⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫`. -/
theorem toReal_klDiv_multivariateGaussian_same_cov (m₁ m₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (klDiv (multivariateGaussian m₁ S) (multivariateGaussian m₂ S)).toReal =
      2⁻¹ * ⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫ := by
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [toReal_klDiv_multivariateGaussian m₁ m₂ hS hS, div_self hS.det_pos.ne', Real.log_one,
    hinv, Matrix.trace_one]
  ring

/-- Extended-nonnegative equal-covariance specialization of multivariate Gaussian relative
entropy. -/
theorem klDiv_multivariateGaussian_same_cov (m₁ m₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    klDiv (multivariateGaussian m₁ S) (multivariateGaussian m₂ S) =
      ENNReal.ofReal (2⁻¹ * ⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫) := by
  rw [← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top hS hS),
    toReal_klDiv_multivariateGaussian_same_cov m₁ m₂ hS]

/-- Real-valued equal-mean specialization: for common mean `m` and positive-definite `S₁, S₂`,
`(klDiv (multivariateGaussian m S₁) (multivariateGaussian m S₂)).toReal =
  2⁻¹ * (Real.log (S₂.det / S₁.det) - Fintype.card ι + (S₂⁻¹ * S₁).trace)`. -/
theorem toReal_klDiv_multivariateGaussian_same_mean (m : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (klDiv (multivariateGaussian m S₁) (multivariateGaussian m S₂)).toReal =
      2⁻¹ * (Real.log (S₂.det / S₁.det) - (Fintype.card ι : ℝ) + (S₂⁻¹ * S₁).trace) := by
  rw [toReal_klDiv_multivariateGaussian m m hS₁ hS₂, sub_self, map_zero, inner_zero_right,
    add_zero]

/-- Extended-nonnegative equal-mean specialization of multivariate Gaussian relative entropy. -/
theorem klDiv_multivariateGaussian_same_mean (m : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    klDiv (multivariateGaussian m S₁) (multivariateGaussian m S₂) =
      ENNReal.ofReal (2⁻¹ * (Real.log (S₂.det / S₁.det) - (Fintype.card ι : ℝ) +
        (S₂⁻¹ * S₁).trace)) := by
  rw [← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top hS₁ hS₂),
    toReal_klDiv_multivariateGaussian_same_mean m hS₁ hS₂]

/-- Jeffreys divergence between two nondegenerate multivariate Gaussian measures on
`EuclideanSpace ℝ ι` is finite. -/
theorem jeffreysDiv_multivariateGaussian_ne_top {m₁ m₂ : EuclideanSpace ℝ ι}
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    jeffreysDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ≠ ∞ :=
  jeffreysDiv_ne_top
    (multivariateGaussian_absolutelyContinuous_multivariateGaussian m₁ m₂ hS₁ hS₂)
    (multivariateGaussian_absolutelyContinuous_multivariateGaussian m₂ m₁ hS₂ hS₁)
    (integrable_llr_multivariateGaussian m₁ m₂ hS₁ hS₂)
    (integrable_llr_multivariateGaussian m₂ m₁ hS₂ hS₁)

/-- Real-valued closed-form Jeffreys divergence between two nondegenerate multivariate Gaussian
measures on `EuclideanSpace ℝ ι`. -/
theorem toReal_jeffreysDiv_multivariateGaussian (m₁ m₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (jeffreysDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal =
      2⁻¹ * ((S₂⁻¹ * S₁).trace + (S₁⁻¹ * S₂).trace - 2 * (Fintype.card ι : ℝ) +
        ⟪m₂ - m₁, (S₁⁻¹ + S₂⁻¹).toEuclideanLin (m₂ - m₁)⟫) := by
  have hdet₁ := hS₁.det_pos
  have hdet₂ := hS₂.det_pos
  have hquad_neg : ⟪m₁ - m₂, S₁⁻¹.toEuclideanLin (m₁ - m₂)⟫ =
      ⟪m₂ - m₁, S₁⁻¹.toEuclideanLin (m₂ - m₁)⟫ := by
    have h : m₁ - m₂ = -(m₂ - m₁) := by abel
    rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [jeffreysDiv_def,
    ENNReal.toReal_add (klDiv_multivariateGaussian_ne_top hS₁ hS₂)
      (klDiv_multivariateGaussian_ne_top hS₂ hS₁),
    toReal_klDiv_multivariateGaussian m₁ m₂ hS₁ hS₂,
    toReal_klDiv_multivariateGaussian m₂ m₁ hS₂ hS₁,
    Real.log_div hdet₂.ne' hdet₁.ne', Real.log_div hdet₁.ne' hdet₂.ne',
    hquad_neg, map_add, LinearMap.add_apply, inner_add_right]
  ring

/-- Extended-nonnegative closed-form Jeffreys divergence between two nondegenerate multivariate
Gaussian measures on `EuclideanSpace ℝ ι`. -/
theorem jeffreysDiv_multivariateGaussian (m₁ m₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    jeffreysDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal (2⁻¹ * ((S₂⁻¹ * S₁).trace + (S₁⁻¹ * S₂).trace -
        2 * (Fintype.card ι : ℝ) + ⟪m₂ - m₁, (S₁⁻¹ + S₂⁻¹).toEuclideanLin (m₂ - m₁)⟫)) := by
  rw [← ENNReal.ofReal_toReal (jeffreysDiv_multivariateGaussian_ne_top hS₁ hS₂),
    toReal_jeffreysDiv_multivariateGaussian m₁ m₂ hS₁ hS₂]

end ClosedForm

end InformationTheory

namespace Matrix

section DiagonalCongruence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal congruence `D * R * D` with `D = diagonal d` (`∀ i, d i ≠ 0`) preserves and
reflects positive definiteness. -/
theorem posDef_diagonal_mul_mul_diagonal_iff {d : ι → ℝ} (hd : ∀ i, d i ≠ 0)
    {R : Matrix ι ι ℝ} :
    (diagonal d * R * diagonal d).PosDef ↔ R.PosDef := by
  have hU : IsUnit (diagonal d) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i))
  have hstar : star (diagonal d) = diagonal d := by
    ext i j
    by_cases h : i = j <;> simp [h, Ne.symm]
  simpa only [hstar] using Matrix.IsUnit.posDef_star_left_conjugate_iff (x := R) hU

end DiagonalCongruence

end Matrix

namespace InformationTheory

section DiagonalCongruenceKL

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluation of the Mahalanobis quadratic form of a diagonally congruent precision matrix
`(D * R * D)⁻¹` in terms of standardized coordinates `(m₂ i - m₁ i) / d i`. -/
theorem inner_inv_diagonal_mul_mul_diagonal {d : ι → ℝ} (hd : ∀ i, d i ≠ 0)
    (R : Matrix ι ι ℝ) (m₁ m₂ : EuclideanSpace ℝ ι) :
    ⟪m₂ - m₁, (Matrix.diagonal d * R * Matrix.diagonal d)⁻¹.toEuclideanLin (m₂ - m₁)⟫ =
      ∑ i, ∑ j, ((m₂ i - m₁ i) / d i) * R⁻¹ i j * ((m₂ j - m₁ j) / d j) := by
  have hinv_d : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij, hd, Matrix.one_apply]
  have hinv : (Matrix.diagonal d * R * Matrix.diagonal d)⁻¹ =
      Matrix.diagonal (fun i ↦ (d i)⁻¹) * R⁻¹ * Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv_d, Matrix.mul_assoc]
  have hmul : (((Matrix.diagonal d * R * Matrix.diagonal d)⁻¹).toEuclideanLin (m₂ - m₁)).ofLp =
      (Matrix.diagonal (fun i ↦ (d i)⁻¹) * R⁻¹ * Matrix.diagonal (fun i ↦ (d i)⁻¹)).mulVec
        (m₂ - m₁).ofLp := by
    rw [hinv]
    exact Matrix.ofLp_toLpLin (p := 2) (q := 2)
      (Matrix.diagonal (fun i ↦ (d i)⁻¹) * R⁻¹ * Matrix.diagonal (fun i ↦ (d i)⁻¹)) (m₂ - m₁)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((Matrix.diagonal d * R * Matrix.diagonal d)⁻¹.toEuclideanLin (m₂ - m₁)).ofLp i *
      (m₂ - m₁).ofLp i =
    ∑ j, ((m₂ i - m₁ i) / d i) * R⁻¹ i j * ((m₂ j - m₁ j) / d j)
  rw [hmul, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', PiLp.sub_apply,
    div_eq_mul_inv]
  ring

/-- **Scale invariance of multivariate Gaussian relative entropy**: for common mean `m`, invertible
diagonal scaling `D = Matrix.diagonal d` (`∀ i, d i ≠ 0`), and positive-definite correlation or
base covariance matrices `R₁, R₂`, `klDiv (multivariateGaussian m (D * R₁ * D))` against
`multivariateGaussian m (D * R₂ * D)` equals
`klDiv (multivariateGaussian 0 R₁) (multivariateGaussian 0 R₂)`. -/
theorem klDiv_multivariateGaussian_diagonal_congruence (m : EuclideanSpace ℝ ι) {d : ι → ℝ}
    (hd : ∀ i, d i ≠ 0) {R₁ R₂ : Matrix ι ι ℝ} (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    klDiv (multivariateGaussian m (Matrix.diagonal d * R₁ * Matrix.diagonal d))
        (multivariateGaussian m (Matrix.diagonal d * R₂ * Matrix.diagonal d)) =
      klDiv (multivariateGaussian 0 R₁) (multivariateGaussian 0 R₂) := by
  set U := Matrix.diagonal d
  have hS₁ : (U * R₁ * U).PosDef := (Matrix.posDef_diagonal_mul_mul_diagonal_iff hd).mpr hR₁
  have hS₂ : (U * R₂ * U).PosDef := (Matrix.posDef_diagonal_mul_mul_diagonal_iff hd).mpr hR₂
  have hU_det : U.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i
  have hdet_eq : (U * R₂ * U).det / (U * R₁ * U).det = R₂.det / R₁.det := by
    simp only [Matrix.det_mul]
    field_simp [hU_det]
  have hinv_U : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU_det)
  have hU_inv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU_det)
  have hinv₂ : (U * R₂ * U)⁻¹ = U⁻¹ * R₂⁻¹ * U⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have htrace_eq : ((U * R₂ * U)⁻¹ * (U * R₁ * U)).trace = (R₂⁻¹ * R₁).trace := by
    have hmul : (U * R₂ * U)⁻¹ * (U * R₁ * U) = U⁻¹ * (R₂⁻¹ * R₁) * U := by
      calc (U * R₂ * U)⁻¹ * (U * R₁ * U)
          = U⁻¹ * R₂⁻¹ * U⁻¹ * (U * R₁ * U) := by rw [hinv₂]
        _ = U⁻¹ * (R₂⁻¹ * ((U⁻¹ * U) * R₁)) * U := by simp only [Matrix.mul_assoc]
        _ = U⁻¹ * (R₂⁻¹ * R₁) * U := by rw [hinv_U, Matrix.one_mul]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_inv, Matrix.one_mul]
  rw [klDiv_multivariateGaussian_same_mean m hS₁ hS₂,
    klDiv_multivariateGaussian_same_mean 0 hR₁ hR₂, hdet_eq, htrace_eq]

end DiagonalCongruenceKL

/-! ### 3. Multivariate Gaussian Pythagorean identity and moment-projection optimality -/

section PythagoreanMinimization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Multivariate Gaussian Pythagorean identity** (parameterized form): for any Borel
probability measure `P` on `EuclideanSpace ℝ ι` with `MemLp id 2 P`, mean `m = ∫ x, x ∂P`, and
positive-definite covariance matrix `S = TauCeti.covMatrix P`, and any nondegenerate reference
Gaussian `multivariateGaussian m₀ S₀` (`S₀.PosDef`), `klDiv P (multivariateGaussian m₀ S₀)`
splits as `klDiv P (multivariateGaussian m S) +`
`klDiv (multivariateGaussian m S) (multivariateGaussian m₀ S₀)`. -/
theorem klDiv_eq_klDiv_multivariateGaussian_add {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hm : ∫ x, x ∂P = m) (hcov : TauCeti.covMatrix P = S)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    klDiv P (multivariateGaussian m₀ S₀) =
      klDiv P (multivariateGaussian m S) +
        klDiv (multivariateGaussian m S) (multivariateGaussian m₀ S₀) := by
  by_cases hac : P ≪ multivariateGaussian m S
  · have hac₀ := multivariateGaussian_absolutelyContinuous_multivariateGaussian m m₀ hS hS₀
    have hllr_ae := llr_multivariateGaussian_ae m m₀ hS hS₀
    have hllr_P : llr (multivariateGaussian m S) (multivariateGaussian m₀ S₀) =ᵐ[P]
        fun x ↦ 2⁻¹ * (Real.log (S₀.det / S.det) -
          ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ +
          ⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫) := hac.ae_le hllr_ae
    have hint_P : Integrable
        (llr (multivariateGaussian m S) (multivariateGaussian m₀ S₀)) P :=
      (integrable_congr hllr_P).mpr (integrable_mvn_quadratic_of_memLp_two hP m m₀ S S₀)
    have hint_N : Integrable (llr (multivariateGaussian m S) (multivariateGaussian m₀ S₀))
        (multivariateGaussian m S) :=
      integrable_llr_multivariateGaussian m m₀ hS hS₀
    refine TauCeti.klDiv_eq_klDiv_add_klDiv hac hac₀ hint_P hint_N ?_
    rw [integral_congr_ae hllr_P, integral_congr_ae hllr_ae,
      integral_mvn_quadratic_of_memLp_two hP m m₀ hS hS₀,
      integral_mvn_quadratic_of_memLp_two IsGaussian.memLp_two_id m m₀ hS hS₀,
      hm, hcov, integral_id_multivariateGaussian, covMatrix_multivariateGaussian m hS.posSemidef]
  · have hac' : ¬ P ≪ multivariateGaussian m₀ S₀ := fun h ↦
      hac (h.trans (multivariateGaussian_absolutelyContinuous_multivariateGaussian m₀ m hS₀ hS))
    rw [klDiv_of_not_ac hac', klDiv_of_not_ac hac, top_add]

/-- **Multivariate Gaussian Pythagorean identity** (direct moment form). -/
theorem klDiv_eq_klDiv_multivariateGaussian_covMatrix_add {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    klDiv P (multivariateGaussian m₀ S₀) =
      klDiv P (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P)) +
        klDiv (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
          (multivariateGaussian m₀ S₀) :=
  klDiv_eq_klDiv_multivariateGaussian_add hP hS rfl rfl m₀ hS₀

/-- **Minimum-relative-entropy optimality of multivariate Gaussian laws** (parameterized form):
among all square-integrable probability measures `P` on `EuclideanSpace ℝ ι` with mean `m` and
positive-definite covariance matrix `S`, `multivariateGaussian m S` minimizes
`klDiv · (multivariateGaussian m₀ S₀)` for every positive-definite `S₀`. -/
theorem klDiv_multivariateGaussian_le_klDiv {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hm : ∫ x, x ∂P = m) (hcov : TauCeti.covMatrix P = S)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    klDiv (multivariateGaussian m S) (multivariateGaussian m₀ S₀) ≤
      klDiv P (multivariateGaussian m₀ S₀) := by
  rw [klDiv_eq_klDiv_multivariateGaussian_add hP hS hm hcov m₀ hS₀]
  exact le_add_self

/-- **Minimum-relative-entropy optimality of multivariate Gaussian laws** (direct moment form). -/
theorem klDiv_multivariateGaussian_covMatrix_le_klDiv {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    klDiv (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P)) (multivariateGaussian m₀ S₀) ≤
      klDiv P (multivariateGaussian m₀ S₀) :=
  klDiv_multivariateGaussian_le_klDiv hP hS rfl rfl m₀ hS₀

/-- **Unique attainment in multivariate Gaussian minimum-relative-entropy projection**
(parameterized form): when `klDiv P (multivariateGaussian m₀ S₀) ≠ ∞`, equality with the Gaussian
lower bound holds if and only if `P = multivariateGaussian m S`. -/
theorem klDiv_eq_klDiv_multivariateGaussian_iff {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hm : ∫ x, x ∂P = m) (hcov : TauCeti.covMatrix P = S)
    {m₀ : EuclideanSpace ℝ ι} {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (hfin : klDiv P (multivariateGaussian m₀ S₀) ≠ ∞) :
    klDiv P (multivariateGaussian m₀ S₀) =
        klDiv (multivariateGaussian m S) (multivariateGaussian m₀ S₀) ↔
      P = multivariateGaussian m S := by
  refine ⟨fun heq ↦ ?_, fun hP_eq ↦ by rw [hP_eq]⟩
  have hne : klDiv (multivariateGaussian m S) (multivariateGaussian m₀ S₀) ≠ ∞ := by
    rw [← heq]
    exact hfin
  rw [klDiv_eq_klDiv_multivariateGaussian_add hP hS hm hcov m₀ hS₀] at heq
  nth_rw 2 [← zero_add (klDiv (multivariateGaussian m S) (multivariateGaussian m₀ S₀))] at heq
  exact klDiv_eq_zero_iff.mp ((ENNReal.add_left_inj hne).mp heq)

/-- **Unique attainment in multivariate Gaussian minimum-relative-entropy projection**
(direct moment form). -/
theorem klDiv_eq_klDiv_multivariateGaussian_covMatrix_iff {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef)
    {m₀ : EuclideanSpace ℝ ι} {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (hfin : klDiv P (multivariateGaussian m₀ S₀) ≠ ∞) :
    klDiv P (multivariateGaussian m₀ S₀) =
        klDiv (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
          (multivariateGaussian m₀ S₀) ↔
      P = multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P) :=
  klDiv_eq_klDiv_multivariateGaussian_iff hP hS rfl rfl hS₀ hfin

end PythagoreanMinimization

/-! #### Domain-authentic non-Gaussian witness on `EuclideanSpace ℝ (Fin 2)` -/

section MultivariateWitnesses

private lemma posDef_witnessCov :
    (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- Symmetric two-component multivariate Gaussian mixture on `EuclideanSpace ℝ (Fin 2)` with
mean `0`, covariance `diag(2, 1)`, and finite relative entropy against `multivariateGaussian 0 1`,
providing a non-Gaussian witness for multivariate moment-projection optimality. -/
noncomputable def bivariateGaussianMixture : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (2⁻¹ : ℝ≥0) • multivariateGaussian (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 +
    (2⁻¹ : ℝ≥0) • multivariateGaussian (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1

/-- Definitional unfolding of `bivariateGaussianMixture`. -/
theorem bivariateGaussianMixture_def :
    bivariateGaussianMixture =
      (2⁻¹ : ℝ≥0) • multivariateGaussian (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 +
        (2⁻¹ : ℝ≥0) • multivariateGaussian (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 := (rfl)

/-- `bivariateGaussianMixture` is a Borel probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsProbabilityMeasureBivariateGaussianMixture :
    IsProbabilityMeasure bivariateGaussianMixture where
  measure_univ := by
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
    rw [bivariateGaussianMixture_def, add_apply, smul_apply, smul_apply,
      measure_univ, measure_univ, ← add_smul, hhalf, one_smul]

/-- The identity map is square-integrable under `bivariateGaussianMixture`. -/
theorem memLp_id_bivariateGaussianMixture : MemLp id 2 bivariateGaussianMixture := by
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
      (multivariateGaussian (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
      (multivariateGaussian (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id, bivariateGaussianMixture_def]
  exact h1.smul_measure_nnreal.add_measure h2.smul_measure_nnreal

/-- `bivariateGaussianMixture` is centered (`∫ x, x ∂bivariateGaussianMixture = 0`). -/
@[simp, grind =]
theorem integral_id_bivariateGaussianMixture :
    ∫ x, x ∂bivariateGaussianMixture = 0 := by
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x)
      (multivariateGaussian (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) :=
    IsGaussian.integrable_id
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x)
      (multivariateGaussian (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) :=
    IsGaussian.integrable_id
  rw [bivariateGaussianMixture_def,
    integral_add_measure h1.smul_measure_nnreal h2.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_id_multivariateGaussian, integral_id_multivariateGaussian]
  simp [NNReal.smul_def]

/-- `bivariateGaussianMixture` has covariance matrix `diag(2, 1)`. -/
theorem covMatrix_bivariateGaussianMixture :
    TauCeti.covMatrix bivariateGaussianMixture =
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1 := by
  ext i j
  have hcoord : ∀ (m : EuclideanSpace ℝ (Fin 2)) (k : Fin 2),
      MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) 2 (multivariateGaussian m 1) := fun m k ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      IsGaussian.memLp_two_id.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hcoord_mix : ∀ k : Fin 2,
      MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) 2 bivariateGaussianMixture := fun k ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      memLp_id_bivariateGaussianMixture.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hprod : ∀ m : EuclideanSpace ℝ (Fin 2),
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j) (multivariateGaussian m 1) :=
    fun m ↦ (hcoord m i).integrable_mul (hcoord m j)
  have hmean : ∀ k : Fin 2, ∫ x, x k ∂bivariateGaussianMixture = 0 := fun k ↦ by
    have h := eval_integral_piLp (q := 2) (μ := bivariateGaussianMixture)
      (fun r ↦ (hcoord_mix r).integrable one_le_two) k
    simpa [integral_id_bivariateGaussianMixture] using h.symm
  have hcov_comp : ∀ m : EuclideanSpace ℝ (Fin 2),
      ∫ x, x i * x j ∂multivariateGaussian m 1 =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j + m i * m j := fun m ↦ by
    have h1 := covariance_eval_multivariateGaussian (μ := m) Matrix.PosSemidef.one i j
    rw [covariance_eq_sub (hcoord m i) (hcoord m j), integral_eval_multivariateGaussian,
      integral_eval_multivariateGaussian] at h1
    simp only [Pi.mul_apply] at h1
    linarith
  rw [TauCeti.covMatrix_apply, covariance_eq_sub (hcoord_mix i) (hcoord_mix j),
    hmean i, hmean j, mul_zero, sub_zero]
  simp only [Pi.mul_apply]
  rw [bivariateGaussianMixture_def,
    integral_add_measure (hprod _).smul_measure_nnreal (hprod _).smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, hcov_comp, hcov_comp]
  simp only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul,
    PiLp.neg_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- `bivariateGaussianMixture` is genuinely non-Gaussian: its first coordinate marginal is the
bimodal univariate mixture `symmetricGaussianMixture ≠ gaussianReal 0 2`. -/
theorem bivariateGaussianMixture_ne_multivariateGaussian :
    bivariateGaussianMixture ≠
      multivariateGaussian 0 (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1) := by
  intro heq
  set S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1
  set w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hmap_eq : bivariateGaussianMixture.map (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) =
      (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    congrArg (Measure.map fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by fun_prop
  have hleft : bivariateGaussianMixture.map (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) =
      symmetricGaussianMixture := by
    have hm1 := (measurePreserving_eval_multivariateGaussian (μ := -w)
      (S := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosSemidef.one (i := 0)).map_eq
    have hm2 := (measurePreserving_eval_multivariateGaussian (μ := w)
      (S := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosSemidef.one (i := 0)).map_eq
    have h1 : (-w) 0 = -1 := by simp [w]
    have h2 : w 0 = 1 := by simp [w]
    have h11 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0).toNNReal = 1 := by simp
    rw [h1, h11] at hm1
    rw [h2, h11] at hm2
    rw [bivariateGaussianMixture_def, Measure.map_add _ _ hmeas,
      Measure.map_smul _ hmeas.aemeasurable, Measure.map_smul _ hmeas.aemeasurable,
      hm1, hm2, ← symmetricGaussianMixture_def]
  have hright : (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) =
      gaussianReal 0 2 := by
    have hm := (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
      posDef_witnessCov.posSemidef (i := 0)).map_eq
    have hw : (S 0 0).toNNReal = 2 := by simp [S]
    simpa [hw] using hm
  rw [hleft, hright] at hmap_eq
  exact symmetricGaussianMixture_ne_gaussianReal hmap_eq

/-- `bivariateGaussianMixture` has finite relative entropy against `multivariateGaussian 0 1`. -/
theorem klDiv_bivariateGaussianMixture_ne_top :
    klDiv bivariateGaussianMixture (multivariateGaussian 0 1) ≠ ∞ := by
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
  have hle := TauCeti.klDiv_smul_add_smul_le
    (μ := multivariateGaussian (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)
    (ν := multivariateGaussian (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)
    (ρ := multivariateGaussian 0 1) hhalf
  rw [← bivariateGaussianMixture_def] at hle
  refine ne_top_of_le_ne_top ?_ hle
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
        (klDiv_multivariateGaussian_ne_top Matrix.PosDef.one Matrix.PosDef.one),
      ENNReal.mul_ne_top ENNReal.coe_ne_top
        (klDiv_multivariateGaussian_ne_top Matrix.PosDef.one Matrix.PosDef.one)⟩

/-- Domain-authentic `[Nontrivial]` non-Gaussian witness on `EuclideanSpace ℝ (Fin 2)` exercising
both branches of the finite-KL multivariate Gaussian optimality characterization. -/
theorem exists_nonGaussian_klDiv_multivariateGaussian_lt :
    (∃ P : Measure (EuclideanSpace ℝ (Fin 2)), IsProbabilityMeasure P ∧ MemLp id 2 P ∧
      (∫ x, x ∂P = 0) ∧ (TauCeti.covMatrix P).PosDef ∧
      P ≠ multivariateGaussian 0 (TauCeti.covMatrix P) ∧
      0 < klDiv P (multivariateGaussian 0 (TauCeti.covMatrix P)) ∧
      klDiv (multivariateGaussian 0 (TauCeti.covMatrix P)) (multivariateGaussian 0 1) <
        klDiv P (multivariateGaussian 0 1) ∧
      klDiv P (multivariateGaussian 0 1) < ∞) ∧
    (∃ Q : Measure (EuclideanSpace ℝ (Fin 2)), IsProbabilityMeasure Q ∧ MemLp id 2 Q ∧
      (∫ x, x ∂Q = 0) ∧
      TauCeti.covMatrix Q = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1) ∧
      klDiv Q (multivariateGaussian 0 1) =
        klDiv (multivariateGaussian 0
          (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1))
          (multivariateGaussian 0 1) ∧
      klDiv Q (multivariateGaussian 0 1) < ∞) := by
  have hcov_pd : (TauCeti.covMatrix bivariateGaussianMixture).PosDef := by
    rw [covMatrix_bivariateGaussianMixture]
    exact posDef_witnessCov
  refine ⟨⟨bivariateGaussianMixture, inferInstance, memLp_id_bivariateGaussianMixture,
    integral_id_bivariateGaussianMixture, hcov_pd, ?_, ?_, ?_,
    klDiv_bivariateGaussianMixture_ne_top.lt_top⟩,
    ⟨multivariateGaussian 0 (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1),
      inferInstance, IsGaussian.memLp_two_id, integral_id_multivariateGaussian,
      covMatrix_multivariateGaussian 0 posDef_witnessCov.posSemidef, rfl,
      (klDiv_multivariateGaussian_ne_top posDef_witnessCov Matrix.PosDef.one).lt_top⟩⟩
  · rw [covMatrix_bivariateGaussianMixture]
    exact bivariateGaussianMixture_ne_multivariateGaussian
  · rw [pos_iff_ne_zero, ne_eq, klDiv_eq_zero_iff, covMatrix_bivariateGaussianMixture]
    exact bivariateGaussianMixture_ne_multivariateGaussian
  · refine lt_of_le_of_ne
      (klDiv_multivariateGaussian_le_klDiv memLp_id_bivariateGaussianMixture hcov_pd
        integral_id_bivariateGaussianMixture rfl 0 Matrix.PosDef.one)
      fun heq ↦ ?_
    have heq' := (klDiv_eq_klDiv_multivariateGaussian_iff memLp_id_bivariateGaussianMixture hcov_pd
      integral_id_bivariateGaussianMixture rfl Matrix.PosDef.one
      klDiv_bivariateGaussianMixture_ne_top).mp heq.symm
    rw [covMatrix_bivariateGaussianMixture] at heq'
    exact bivariateGaussianMixture_ne_multivariateGaussian heq'

end MultivariateWitnesses

end InformationTheory

/-! ### 4. Correlation inverse diagonal bound and equicorrelated covariance matrices -/

namespace Matrix

section CorrelationInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma dotProduct_mulVec_sub_single {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (hdiag : ∀ i, R i i = 1) (j : ι) :
    let v : ι → ℝ := R⁻¹ *ᵥ Pi.single j 1 - Pi.single j 1
    v ⬝ᵥ (R *ᵥ v) = R⁻¹ j j - 1 := by
  intro v
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hunit
  have hR'R : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hunit
  have hRv : R *ᵥ v = Pi.single j 1 - R *ᵥ Pi.single j 1 := by
    simp only [v, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
  have h1 : (R⁻¹ *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ Pi.single j 1 = R⁻¹ j j := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have h2 : (R⁻¹ *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ (R *ᵥ Pi.single j 1) = 1 := by
    have hsym : R⁻¹ᵀ = R⁻¹ := hR.inv.isHermitian.eq
    rw [← Matrix.vecMul_transpose, hsym, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hR'R,
      Matrix.vecMul_one]
    simp [dotProduct, Pi.single_apply]
  have h3 : (Pi.single j (1 : ℝ)) ⬝ᵥ Pi.single j 1 = 1 := by simp [dotProduct, Pi.single_apply]
  have h4 : (Pi.single j (1 : ℝ)) ⬝ᵥ (R *ᵥ Pi.single j 1) = 1 := by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hdiag j
  rw [hRv]
  simp only [v, sub_dotProduct, dotProduct_sub, h1, h2, h3, h4]
  ring

/-- **Correlation inverse diagonal bound**: for any positive-definite real matrix `R` with unit
diagonal (`∀ i, R i i = 1`), every diagonal entry of its inverse satisfies `1 ≤ R⁻¹ j j`. -/
theorem PosDef.one_le_inv_diag {R : Matrix ι ι ℝ} (hR : R.PosDef) (hdiag : ∀ i, R i i = 1)
    (j : ι) : 1 ≤ R⁻¹ j j := by
  set v : ι → ℝ := R⁻¹ *ᵥ Pi.single j 1 - Pi.single j 1
  have hid := dotProduct_mulVec_sub_single hR hdiag j
  by_cases hv : v = 0
  · have hz : v ⬝ᵥ (R *ᵥ v) = 0 := by simp [hv]
    linarith [hid, hz]
  · have hpos : 0 < v ⬝ᵥ (R *ᵥ v) := by simpa using hR.dotProduct_mulVec_pos hv
    linarith [hid, hpos]

/-- **Equality case in the correlation inverse diagonal bound**: for a positive-definite real
matrix `R` with unit diagonal (`∀ i, R i i = 1`), `R⁻¹ j j = 1` holds if and only if coordinate `j`
is uncorrelated with all other coordinates (`∀ i ≠ j, R i j = 0`). -/
theorem PosDef.inv_diag_eq_one_iff {R : Matrix ι ι ℝ} (hR : R.PosDef) (hdiag : ∀ i, R i i = 1)
    (j : ι) : R⁻¹ j j = 1 ↔ ∀ i ≠ j, R i j = 0 := by
  set v : ι → ℝ := R⁻¹ *ᵥ Pi.single j 1 - Pi.single j 1
  have hid := dotProduct_mulVec_sub_single hR hdiag j
  have hv_iff : R⁻¹ j j = 1 ↔ v = 0 := by
    constructor
    · intro heq
      by_contra hv
      have hpos : 0 < v ⬝ᵥ (R *ᵥ v) := by simpa using hR.dotProduct_mulVec_pos hv
      linarith [hid, hpos, heq]
    · intro hv
      have hz : v ⬝ᵥ (R *ᵥ v) = 0 := by simp [hv]
      linarith [hid, hz]
  rw [hv_iff, sub_eq_zero]
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hunit
  have hinj : Function.Injective R.mulVec := hR.mulVec_injective
  have h_eq : (Pi.single j (1 : ℝ) = R *ᵥ Pi.single j 1) ↔
      ∀ i, (R *ᵥ Pi.single j (1 : ℝ)) i = if i = j then 1 else 0 := by
    rw [eq_comm, funext_iff]
    simp only [Pi.single_apply]
  calc R⁻¹ *ᵥ Pi.single j 1 = Pi.single j 1
      ↔ R *ᵥ (R⁻¹ *ᵥ Pi.single j 1) = R *ᵥ Pi.single j 1 := hinj.eq_iff.symm
    _ ↔ Pi.single j 1 = R *ᵥ Pi.single j 1 := by
        rw [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
    _ ↔ ∀ i, (R *ᵥ Pi.single j (1 : ℝ)) i = if i = j then 1 else 0 := h_eq
    _ ↔ ∀ i ≠ j, R i j = 0 := by
        refine ⟨fun h i hij ↦ ?_, fun h i ↦ ?_⟩
        · have hi := h i
          rw [Matrix.mulVec, dotProduct] at hi
          simpa [Pi.single_apply, hij] using hi
        · by_cases hij : i = j
          · subst hij
            rw [Matrix.mulVec, dotProduct]
            simp [Pi.single_apply, hdiag i]
          · rw [Matrix.mulVec, dotProduct]
            simpa [Pi.single_apply, hij] using h i hij

end CorrelationInverse

section Equicorr

/-- The equicorrelated matrix on index type `ι` with off-diagonal correlation `ρ`, defined as
`(1 - ρ) • 1 + ρ • Matrix.of (fun _ _ ↦ 1)`. -/
noncomputable def equicorr (ι : Type*) [DecidableEq ι] (ρ : ℝ) : Matrix ι ι ℝ :=
  (1 - ρ) • 1 + ρ • Matrix.of (fun _ _ ↦ 1)

/-- Definitional unfolding of `Matrix.equicorr`. -/
theorem equicorr_def (ι : Type*) [DecidableEq ι] (ρ : ℝ) :
    equicorr ι ρ = (1 - ρ) • 1 + ρ • Matrix.of (fun _ _ ↦ 1) := (rfl)

/-- Entry evaluation of `Matrix.equicorr`. -/
@[simp, grind =]
theorem equicorr_apply {ι : Type*} [DecidableEq ι] (ρ : ℝ) (i j : ι) :
    equicorr ι ρ i j = if i = j then 1 else ρ := by
  by_cases h : i = j <;> simp [equicorr_def, h]

/-- Every equicorrelated real matrix is Hermitian. -/
theorem isHermitian_equicorr (ι : Type*) [DecidableEq ι] (ρ : ℝ) :
    (equicorr ι ρ).IsHermitian := by
  ext i j
  by_cases h : i = j <;> simp [h, eq_comm]

/-- Every equicorrelated real matrix is symmetric. -/
theorem isSymm_equicorr (ι : Type*) [DecidableEq ι] (ρ : ℝ) :
    (equicorr ι ρ).IsSymm :=
  (isHermitian_equicorr ι ρ).eq

private lemma equicorr_mulVec_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (equicorr ι ρ *ᵥ x) = (1 - ρ) * (∑ i, x i ^ 2) + ρ * (∑ i, x i) ^ 2 := by
  have hof : Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) *ᵥ x = fun _ ↦ ∑ j, x j := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [equicorr_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hof, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  have h2 : x ⬝ᵥ (fun _ ↦ ∑ j, x j) = (∑ i, x i) ^ 2 := by
    simp only [dotProduct, ← Finset.sum_mul, sq]
  rw [h1, h2]

/-- Closed-form determinant of an equicorrelated matrix on a nonempty finite index type `ι`:
`(equicorr ι ρ).det = (1 - ρ) ^ (Fintype.card ι - 1) * (1 + ((Fintype.card ι : ℝ) - 1) * ρ)`. -/
theorem det_equicorr {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (ρ : ℝ) :
    (equicorr ι ρ).det =
      (1 - ρ) ^ (Fintype.card ι - 1) * (1 + ((Fintype.card ι : ℝ) - 1) * ρ) := by
  by_cases hρ : ρ = 1
  · subst hρ
    have hmat : equicorr ι 1 = Matrix.of (fun _ _ ↦ 1) := by
      ext i j
      simp
    rw [hmat]
    rcases Nat.eq_or_lt_of_le (Fintype.card_pos (α := ι)) with h1 | hgt
    · have _ : Unique ι := Fintype.card_eq_one_iff_nonempty_unique.mp h1.symm |>.some
      rw [Matrix.det_unique, ← h1]
      norm_num
    · obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hgt
      have hdet0 : (Matrix.of (fun _ _ : ι ↦ (1 : ℝ))).det = 0 :=
        Matrix.det_zero_of_row_eq hab (by ext j; simp)
      have hpow0 : (1 - (1 : ℝ)) ^ (Fintype.card ι - 1) = 0 := by
        rw [sub_self, zero_pow (Nat.sub_ne_zero_of_lt hgt)]
      rw [hdet0, hpow0, zero_mul]
  · have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
    set A : Matrix ι ι ℝ := (1 - ρ) • (1 : Matrix ι ι ℝ)
    have hAdet : A.det = (1 - ρ) ^ Fintype.card ι := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
    have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; exact pow_ne_zero _ h1ρ)
    have hAinv : A⁻¹ = (1 - ρ)⁻¹ • (1 : Matrix ι ι ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      dsimp only [A]
      rw [smul_mul_smul_comm, mul_inv_cancel₀ h1ρ, one_mul, one_smul]
    have hrank1 : ρ • Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) =
        Matrix.replicateCol Unit (fun _ ↦ ρ) * Matrix.replicateRow Unit (fun _ ↦ (1 : ℝ)) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [equicorr_def, hrank1,
      Matrix.det_add_replicateCol_mul_replicateRow hAunit (fun _ ↦ ρ) (fun _ ↦ (1 : ℝ)),
      hAdet, Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc,
      hAinv, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_apply,
      Matrix.replicateRow_mul_replicateCol_apply]
    have hdot : (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (fun _ : ι ↦ ρ) = (Fintype.card ι : ℝ) * ρ := by
      simp [dotProduct]
    rw [hdot, smul_eq_mul]
    have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
    have hpow : (1 - ρ) ^ Fintype.card ι = (1 - ρ) ^ (Fintype.card ι - 1) * (1 - ρ) := by
      nth_rw 1 [← Nat.sub_add_cancel hcard, pow_succ]
    rw [hpow]
    field_simp [h1ρ]
    ring

/-- Positive definiteness of `Matrix.equicorr ι ρ` on a nonempty finite index type `ι`:
`equicorr ι ρ` is positive definite if and only if either `Fintype.card ι = 1`, or `ρ < 1` and
`0 < 1 + (Fintype.card ι - 1) * ρ`. -/
theorem posDef_equicorr_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (ρ : ℝ) :
    (equicorr ι ρ).PosDef ↔
      Fintype.card ι = 1 ∨ (ρ < 1 ∧ 0 < 1 + ((Fintype.card ι : ℝ) - 1) * ρ) := by
  constructor
  · intro h
    by_cases h1 : Fintype.card ι = 1
    · exact Or.inl h1
    · have hgt : 1 < Fintype.card ι :=
        lt_of_le_of_ne Fintype.card_pos (Ne.symm h1)
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hgt
      set x₁ : ι → ℝ := Pi.single a 1 - Pi.single b 1
      have hx₁ : x₁ ≠ 0 := by
        intro hz
        have := congrFun hz a
        simp [x₁, hab] at this
      have hq₁ := h.dotProduct_mulVec_pos hx₁
      simp only [star_trivial, equicorr_mulVec_dotProduct] at hq₁
      have hs1 : ∑ i, x₁ i = 0 := by simp [x₁]
      have hs2 : ∑ i, x₁ i ^ 2 = 2 := by
        have hsq : ∀ i : ι, x₁ i ^ 2 = (if i = a then 1 else 0) + (if i = b then 1 else 0) :=
          fun i ↦ by
            by_cases ha : i = a
            · subst ha; simp [x₁, hab]
            · by_cases hb : i = b
              · subst hb; simp [x₁, hab.symm]
              · simp [x₁, ha, hb]
        simp [hsq, Finset.sum_add_distrib]
        norm_num
      rw [hs1, hs2] at hq₁
      have hρ_lt : ρ < 1 := by linarith
      set x₂ : ι → ℝ := fun _ ↦ 1
      have hx₂ : x₂ ≠ 0 := by
        intro hz
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        have := congrFun hz i₀
        norm_num [x₂] at this
      have hq₂ := h.dotProduct_mulVec_pos hx₂
      simp only [star_trivial, equicorr_mulVec_dotProduct, x₂, one_pow, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one] at hq₂
      have hcard_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
      have hq₂' : (Fintype.card ι : ℝ) * (1 + ((Fintype.card ι : ℝ) - 1) * ρ) > 0 := by
        linarith
      exact Or.inr ⟨hρ_lt, (mul_pos_iff_of_pos_left hcard_pos).mp hq₂'⟩
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_equicorr ι ρ) fun x hx ↦ ?_
    simp only [star_trivial, equicorr_mulVec_dotProduct]
    rcases h with h1 | ⟨hρ_lt, hρ_low⟩
    · have _ : Unique ι := Fintype.card_eq_one_iff_nonempty_unique.mp h1 |>.some
      have hx0 : x default ≠ 0 := by
        intro h
        exact hx (funext fun i ↦ by rw [Unique.eq_default i, h]; rfl)
      simp only [Finset.univ_unique, Finset.sum_singleton]
      have hpos : 0 < x default ^ 2 := sq_pos_of_ne_zero hx0
      linarith
    · have hx_ne : ∃ i, x i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      obtain ⟨i₀, hi₀⟩ := hx_ne
      have hS₂_pos : 0 < ∑ i, x i ^ 2 :=
        Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
      have hcs : (∑ i, x i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, x i ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
      by_cases hρ0 : 0 ≤ ρ
      · have h1 : 0 < (1 - ρ) * ∑ i, x i ^ 2 := mul_pos (sub_pos.mpr hρ_lt) hS₂_pos
        have h2 : 0 ≤ ρ * (∑ i, x i) ^ 2 := mul_nonneg hρ0 (sq_nonneg _)
        linarith
      · have hρ_neg : ρ < 0 := lt_of_not_ge hρ0
        have hmul : ρ * ((Fintype.card ι : ℝ) * ∑ i, x i ^ 2) ≤ ρ * (∑ i, x i) ^ 2 :=
          mul_le_mul_of_nonpos_left hcs hρ_neg.le
        have hpos : 0 < (1 + ((Fintype.card ι : ℝ) - 1) * ρ) * ∑ i, x i ^ 2 :=
          mul_pos hρ_low hS₂_pos
        linarith

/-- Specialization of `Matrix.posDef_equicorr_iff` when `2 ≤ Fintype.card ι` and
`ρ ∈ Set.Ioo (-1 / (Fintype.card ι - 1)) 1`. -/
theorem posDef_equicorr_of_mem_Ioo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 / ((Fintype.card ι : ℝ) - 1)) 1) :
    (equicorr ι ρ).PosDef := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hden : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    linarith
  have hlow : 0 < 1 + ((Fintype.card ι : ℝ) - 1) * ρ := by
    have hlt := (div_lt_iff₀ hden).mp hρ.1
    linarith
  exact (posDef_equicorr_iff ρ).mpr (Or.inr ⟨hρ.2, hlow⟩)

/-- Explicit Sherman–Morrison inverse of a nonsingular equicorrelated matrix `Matrix.equicorr ι ρ`
on a finite index type `ι`. -/
theorem inv_equicorr {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : ℝ}
    (h1 : 1 - ρ ≠ 0) (h2 : 1 + ((Fintype.card ι : ℝ) - 1) * ρ ≠ 0) :
    (equicorr ι ρ)⁻¹ =
      (1 - ρ)⁻¹ • 1 -
        (ρ / ((1 - ρ) * (1 + ((Fintype.card ι : ℝ) - 1) * ρ))) • Matrix.of (fun _ _ ↦ 1) := by
  set J : Matrix ι ι ℝ := Matrix.of (fun _ _ ↦ 1)
  have hJJ : J * J = (Fintype.card ι : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  set c : ℝ := 1 + ((Fintype.card ι : ℝ) - 1) * ρ
  have hc : c ≠ 0 := h2
  have hcard : (Fintype.card ι : ℝ) * ρ = c - (1 - ρ) := by dsimp only [c]; ring
  refine Matrix.inv_eq_right_inv ?_
  rw [equicorr_def, Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, J,
    Matrix.of_apply, smul_eq_mul]
  change _ = if i = j then (1 : ℝ) else 0
  rw [show (ρ * (ρ / ((1 - ρ) * c)) * (Fintype.card ι : ℝ)) =
      (ρ / ((1 - ρ) * c)) * ((Fintype.card ι : ℝ) * ρ) by ring, hcard]
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte, mul_one, mul_zero] <;>
    field_simp [h1, hc] <;> ring

end Equicorr

end Matrix

namespace InformationTheory

section CorrelationAndEquicorrKL

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def singleCoordMatrix (j : ι) : Matrix Unit ι ℝ :=
  Matrix.of fun _ k ↦ if k = j then 1 else 0

private lemma singleCoordMatrix_toEuclideanLin (j : ι) (x : EuclideanSpace ℝ ι) :
    ((singleCoordMatrix j).toEuclideanLin x) () = x j := by
  have hmul : ((singleCoordMatrix j).toEuclideanLin x).ofLp =
      (singleCoordMatrix j).mulVec x.ofLp :=
    Matrix.ofLp_toLpLin (p := 2) (q := 2) (singleCoordMatrix j) x
  change ((singleCoordMatrix j).toEuclideanLin x).ofLp () = x.ofLp j
  rw [hmul, Matrix.mulVec, dotProduct]
  simp [singleCoordMatrix]

private def restCoordMatrix (j : ι) : Matrix {i : ι // i ≠ j} ι ℝ :=
  Matrix.of fun i k ↦ if k = i.val then 1 else 0

private lemma restCoordMatrix_toEuclideanLin (j : ι) (x : EuclideanSpace ℝ ι)
    (i : {i : ι // i ≠ j}) :
    ((restCoordMatrix j).toEuclideanLin x) i = x i.val := by
  have hmul : ((restCoordMatrix j).toEuclideanLin x).ofLp =
      (restCoordMatrix j).mulVec x.ofLp :=
    Matrix.ofLp_toLpLin (p := 2) (q := 2) (restCoordMatrix j) x
  change ((restCoordMatrix j).toEuclideanLin x).ofLp i = x.ofLp i.val
  rw [hmul, Matrix.mulVec, dotProduct]
  simp [restCoordMatrix]

private lemma singleCoordMatrix_mul_mul_transpose (S : Matrix ι ι ℝ) (j : ι) :
    singleCoordMatrix j * S * (restCoordMatrix j).transpose =
      Matrix.of fun _ (i : {i : ι // i ≠ j}) ↦ S j i.val := by
  ext ⟨⟩ i
  simp [singleCoordMatrix, restCoordMatrix, Matrix.mul_apply]

/-- Under a multivariate Gaussian law `multivariateGaussian m S` (`S.PosSemidef`), coordinate
`x j` is independent of all remaining coordinates `fun i : {i : ι // i ≠ j} ↦ x i.1` if and only
if `S i j = 0` for all `i ≠ j`. -/
theorem indepFun_eval_rest_multivariateGaussian_iff (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (j : ι) :
    IndepFun (fun x : EuclideanSpace ℝ ι ↦ x j)
        (fun x (i : {i : ι // i ≠ j}) ↦ x i.val) (multivariateGaussian m S) ↔
      ∀ i ≠ j, S i j = 0 := by
  have hmat := indepFun_matrix_multivariateGaussian_iff m hS (singleCoordMatrix j)
    (restCoordMatrix j)
  rw [singleCoordMatrix_mul_mul_transpose] at hmat
  have hzero : (Matrix.of fun (_ : Unit) (i : {i : ι // i ≠ j}) ↦ S j i.val) = 0 ↔
      ∀ i ≠ j, S i j = 0 := by
    constructor
    · intro h i hij
      have := congrFun (congrFun h ()) ⟨i, hij⟩
      rw [← hS.isHermitian.apply i j]
      simpa using this
    · intro h
      ext ⟨⟩ ⟨i, hij⟩
      simp only [Matrix.of_apply, Matrix.zero_apply]
      have hsym : S j i = S i j := by simpa using (hS.isHermitian.apply j i).symm
      rw [hsym]
      exact h i hij
  rw [hzero] at hmat
  rw [← hmat]
  let e₁ : EuclideanSpace ℝ Unit ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Unit → ℝ)).symm.trans (MeasurableEquiv.funUnique Unit ℝ)
  let e₂ : EuclideanSpace ℝ {i : ι // i ≠ j} ≃ᵐ ({i : ι // i ≠ j} → ℝ) :=
    (MeasurableEquiv.toLp 2 ({i : ι // i ≠ j} → ℝ)).symm
  have he₁ : (fun x : EuclideanSpace ℝ ι ↦ x j) =
      e₁ ∘ (fun x : EuclideanSpace ℝ ι ↦ (singleCoordMatrix j).toEuclideanLin x) :=
    funext fun x ↦ (singleCoordMatrix_toEuclideanLin j x).symm
  have he₂ : (fun x : EuclideanSpace ℝ ι ↦ fun i : {i : ι // i ≠ j} ↦ x i.val) =
      e₂ ∘ (fun x : EuclideanSpace ℝ ι ↦ (restCoordMatrix j).toEuclideanLin x) :=
    funext fun x ↦ funext fun i ↦ (restCoordMatrix_toEuclideanLin j x i).symm
  have he₁s : (fun x : EuclideanSpace ℝ ι ↦ (singleCoordMatrix j).toEuclideanLin x) =
      e₁.symm ∘ (fun x : EuclideanSpace ℝ ι ↦ x j) :=
    funext fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [← singleCoordMatrix_toEuclideanLin j x]
      exact (e₁.symm_apply_apply _).symm
  have he₂s : (fun x : EuclideanSpace ℝ ι ↦ (restCoordMatrix j).toEuclideanLin x) =
      e₂.symm ∘ (fun x : EuclideanSpace ℝ ι ↦ fun i : {i : ι // i ≠ j} ↦ x i.val) :=
    funext fun x ↦ by
      dsimp only [Function.comp_apply]
      have hfun : (fun i : {i : ι // i ≠ j} ↦ x i.val) =
          e₂ ((restCoordMatrix j).toEuclideanLin x) :=
        funext fun i ↦ (restCoordMatrix_toEuclideanLin j x i).symm
      rw [hfun]
      exact (e₂.symm_apply_apply _).symm
  exact ⟨fun h ↦ he₁s ▸ he₂s ▸ h.comp e₁.symm.measurable e₂.symm.measurable,
    fun h ↦ he₁ ▸ he₂ ▸ h.comp e₁.measurable e₂.measurable⟩

/-- Under `multivariateGaussian m (Matrix.diagonal d * R * Matrix.diagonal d)` with `∀ i, d i ≠ 0`
and `R.PosDef`, coordinate `x j` is independent of all remaining coordinates if and only if
`∀ i ≠ j, R i j = 0`. -/
theorem indepFun_eval_rest_multivariateGaussian_diagonal_mul_iff (m : EuclideanSpace ℝ ι)
    {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) {R : Matrix ι ι ℝ} (hR : R.PosDef) (j : ι) :
    IndepFun (fun x : EuclideanSpace ℝ ι ↦ x j) (fun x (i : {i : ι // i ≠ j}) ↦ x i.val)
        (multivariateGaussian m (Matrix.diagonal d * R * Matrix.diagonal d)) ↔
      ∀ i ≠ j, R i j = 0 := by
  have hS : (Matrix.diagonal d * R * Matrix.diagonal d).PosDef :=
    (Matrix.posDef_diagonal_mul_mul_diagonal_iff hd).mpr hR
  rw [indepFun_eval_rest_multivariateGaussian_iff m hS.posSemidef j]
  refine ⟨fun h i hij ↦ ?_, fun h i hij ↦ ?_⟩
  · have := h i hij
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq'] at this
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (hd j))).resolve_left (hd i)
  · simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', h i hij, mul_zero,
      zero_mul]

/-- Precision-diagonal characterization of coordinate independence: for a positive-definite
correlation matrix `R` (`∀ i, R i i = 1`) and any nonzero scale vector `d` (`∀ i, d i ≠ 0`),
`R⁻¹ j j = 1` if and only if coordinate `x j` is independent of all remaining coordinates under
`multivariateGaussian m (Matrix.diagonal d * R * Matrix.diagonal d)`. -/
theorem inv_diag_eq_one_iff_indepFun_eval_rest (m : EuclideanSpace ℝ ι) {d : ι → ℝ}
    (hd : ∀ i, d i ≠ 0) {R : Matrix ι ι ℝ} (hR : R.PosDef) (hdiag : ∀ i, R i i = 1) (j : ι) :
    R⁻¹ j j = 1 ↔
      IndepFun (fun x : EuclideanSpace ℝ ι ↦ x j) (fun x (i : {i : ι // i ≠ j}) ↦ x i.val)
        (multivariateGaussian m (Matrix.diagonal d * R * Matrix.diagonal d)) :=
  (hR.inv_diag_eq_one_iff hdiag j).trans
    (indepFun_eval_rest_multivariateGaussian_diagonal_mul_iff m hd hR j).symm

/-- Bivariate equicorrelated Gaussian KL divergence against the standard normal: for
`ρ ∈ (-1, 1)`, the KL divergence from `multivariateGaussian 0 (Matrix.equicorr (Fin 2) ρ)` to
`multivariateGaussian 0 1` equals `-2⁻¹ * Real.log (1 - ρ ^ 2)`. -/
theorem toReal_klDiv_multivariateGaussian_equicorr_fin_two {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    (klDiv (multivariateGaussian 0 (Matrix.equicorr (Fin 2) ρ))
        (multivariateGaussian 0 1)).toReal =
      -2⁻¹ * Real.log (1 - ρ ^ 2) := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have hρ' : ρ ∈ Set.Ioo (-1 / ((Fintype.card (Fin 2) : ℝ) - 1)) 1 := by
    rw [Fintype.card_fin]
    norm_num
    exact hρ
  have hpd := Matrix.posDef_equicorr_of_mem_Ioo hcard hρ'
  have hdet : (Matrix.equicorr (Fin 2) ρ).det = 1 - ρ ^ 2 := by
    rw [Matrix.det_equicorr]
    simp only [Fintype.card_fin]
    ring
  have htr : (Matrix.equicorr (Fin 2) ρ).trace = 2 := by
    simp [Matrix.trace]
  have hpos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  rw [toReal_klDiv_multivariateGaussian_same_mean 0 hpd Matrix.PosDef.one, Matrix.det_one,
    inv_one, Matrix.one_mul, hdet, htr, Fintype.card_fin, Real.log_div one_ne_zero hpos.ne',
    Real.log_one]
  ring

/-- Reverse bivariate equicorrelated Gaussian KL divergence: for `ρ ∈ (-1, 1)`, the KL divergence
from `multivariateGaussian 0 1` to `multivariateGaussian 0 (Matrix.equicorr (Fin 2) ρ)` equals
`2⁻¹ * Real.log (1 - ρ ^ 2) + ρ ^ 2 / (1 - ρ ^ 2)`. -/
theorem toReal_klDiv_multivariateGaussian_one_equicorr_fin_two {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    (klDiv (multivariateGaussian 0 1)
        (multivariateGaussian 0 (Matrix.equicorr (Fin 2) ρ))).toReal =
      2⁻¹ * Real.log (1 - ρ ^ 2) + ρ ^ 2 / (1 - ρ ^ 2) := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have hρ' : ρ ∈ Set.Ioo (-1 / ((Fintype.card (Fin 2) : ℝ) - 1)) 1 := by
    rw [Fintype.card_fin]
    norm_num
    exact hρ
  have hpd := Matrix.posDef_equicorr_of_mem_Ioo hcard hρ'
  have h1 : 1 - ρ ≠ 0 := by linarith [hρ.2]
  have h2 : 1 + ((Fintype.card (Fin 2) : ℝ) - 1) * ρ ≠ 0 := by
    rw [Fintype.card_fin]
    norm_num
    linarith [hρ.1]
  have hdet : (Matrix.equicorr (Fin 2) ρ).det = 1 - ρ ^ 2 := by
    rw [Matrix.det_equicorr]
    simp only [Fintype.card_fin]
    ring
  have hinv := Matrix.inv_equicorr (ι := Fin 2) h1 h2
  have htr : ((Matrix.equicorr (Fin 2) ρ)⁻¹ * 1).trace =
      2 * (1 - ρ)⁻¹ - 2 * (ρ / ((1 - ρ) * (1 + ρ))) := by
    rw [Matrix.mul_one, hinv]
    simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, ↓reduceIte, mul_one, Fintype.card_fin]
    norm_num
    ring
  rw [toReal_klDiv_multivariateGaussian_same_mean 0 Matrix.PosDef.one hpd, Matrix.det_one,
    div_one, hdet, htr, Fintype.card_fin]
  have h12 : 1 - ρ ^ 2 ≠ 0 := by nlinarith [hρ.1, hρ.2]
  have h1p : 1 + ρ ≠ 0 := by linarith [hρ.1]
  field_simp [h1, h1p, h12]
  ring

/-- `m`-dimensional equicorrelated Gaussian KL divergence against the standard normal: for
`2 ≤ m` and `ρ ∈ (-1 / (m - 1), 1)`, the KL divergence from
`multivariateGaussian 0 (Matrix.equicorr (Fin m) ρ)` to `multivariateGaussian 0 1` equals
`-2⁻¹ * (((m : ℝ) - 1) * Real.log (1 - ρ) + Real.log (1 + ((m : ℝ) - 1) * ρ))`. -/
theorem toReal_klDiv_multivariateGaussian_equicorr_fin {m : ℕ} (hm : 2 ≤ m) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 / ((m : ℝ) - 1)) 1) :
    (klDiv (multivariateGaussian 0 (Matrix.equicorr (Fin m) ρ))
        (multivariateGaussian 0 1)).toReal =
      -2⁻¹ * (((m : ℝ) - 1) * Real.log (1 - ρ) + Real.log (1 + ((m : ℝ) - 1) * ρ)) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hcard : 2 ≤ Fintype.card (Fin m) := by simpa using hm
  have hρ' : ρ ∈ Set.Ioo (-1 / ((Fintype.card (Fin m) : ℝ) - 1)) 1 := by
    rw [Fintype.card_fin]
    exact hρ
  have hpd := Matrix.posDef_equicorr_of_mem_Ioo hcard hρ'
  have h1pos : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have h2pos : 0 < 1 + ((m : ℝ) - 1) * ρ := by
    have hlt := (div_lt_iff₀ hden).mp hρ.1
    linarith
  have hdet : (Matrix.equicorr (Fin m) ρ).det =
      (1 - ρ) ^ (m - 1) * (1 + ((m : ℝ) - 1) * ρ) := by
    simpa using Matrix.det_equicorr (ι := Fin m) ρ
  have htr : (Matrix.equicorr (Fin m) ρ).trace = m := by
    simp [Matrix.trace]
  rw [toReal_klDiv_multivariateGaussian_same_mean 0 hpd Matrix.PosDef.one, Matrix.det_one,
    inv_one, Matrix.one_mul, hdet, htr, Fintype.card_fin,
    Real.log_div one_ne_zero (mul_pos (pow_pos h1pos _) h2pos).ne', Real.log_one, zero_sub,
    Real.log_mul (pow_pos h1pos _).ne' h2pos.ne', Real.log_pow,
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  ring

end CorrelationAndEquicorrKL

end InformationTheory
