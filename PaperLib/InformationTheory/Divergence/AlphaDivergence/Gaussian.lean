module

public import PaperLib.InformationTheory.Divergence.AlphaDivergence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.InformationTheory.Renyi.Gaussian
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Multivariate Gaussian Hellinger Integrals and Delta Information Separations

This module derives the exact closed-form Hellinger overlap integral
$H_\delta(\mathcal{N}(\mu_1, \Sigma_1) \Vert \mathcal{N}(\mu_2, \Sigma_2))$ and Amari
$\delta$-information separation
$D^{(\delta)}(\mathcal{N}(\mu_1, \Sigma_1) \Vert \mathcal{N}(\mu_2, \Sigma_2))$ for nondegenerate
multivariate Gaussian Borel probability measures on `EuclideanSpace ℝ ι` across orders
$\delta \in (0, 1)$, governed by the $\delta$-weighted mixture covariance matrix
$\Sigma_\delta = \delta \Sigma_2 + (1 - \delta) \Sigma_1$.

## Main definitions

* `PaperLib.InformationTheory.gaussianMixtureCov`,
  `PaperLib.InformationTheory.gaussianMixtureCov_def`: $\delta$-weighted mixture covariance matrix
  $\Sigma_\delta = \delta \Sigma_2 + (1 - \delta) \Sigma_1$.
* `PaperLib.InformationTheory.gaussianOverlapCoeff`,
  `PaperLib.InformationTheory.gaussianOverlapCoeff_def`: closed-form Gaussian Hellinger overlap
  coefficient.

## Main results

* `PaperLib.InformationTheory.gaussianMixtureCov_self`,
  `PaperLib.InformationTheory.gaussianMixtureCov_zero`,
  `PaperLib.InformationTheory.gaussianMixtureCov_one`,
  `PaperLib.InformationTheory.gaussianMixtureCov_transpose`,
  `PaperLib.InformationTheory.gaussianMixtureCov_one_sub`,
  `PaperLib.InformationTheory.posDef_gaussianMixtureCov`: algebraic identities and positive
  definiteness of $\Sigma_\delta$ for $\delta \in (0, 1)$.
* `PaperLib.InformationTheory.gaussianOverlapCoeff_same_cov`,
  `PaperLib.InformationTheory.gaussianOverlapCoeff_self`,
  `PaperLib.InformationTheory.gaussianOverlapCoeff_same_mean`,
  `PaperLib.InformationTheory.gaussianOverlapCoeff_pos`,
  `PaperLib.InformationTheory.gaussianOverlapCoeff_le_one`,
  `PaperLib.InformationTheory.gaussianOverlapCoeff_one_sub`: bounds in $(0, 1]$, specializations,
  and $\delta \leftrightarrow 1 - \delta$ skew-symmetry of `gaussianOverlapCoeff`.
* `PaperLib.InformationTheory.integral_multivariateGaussianPDFReal_rpow_mul`: exact Lebesgue
  integral of the weighted geometric-mean density
  $p_{\mu_1, \Sigma_1}(x)^\delta p_{\mu_2, \Sigma_2}(x)^{1-\delta}$ via precision factorization and
  quadratic completion.
* `PaperLib.InformationTheory.hellingerIntegral_multivariateGaussian_of_posDef`: closed-form
  Hellinger integral `ENNReal.ofReal (gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂)` for nondegenerate
  multivariate Gaussian laws.
* `PaperLib.InformationTheory.deltaDiv_multivariateGaussian_of_posDef`,
  `PaperLib.InformationTheory.deltaDiv_multivariateGaussian_same_cov`,
  `PaperLib.InformationTheory.deltaDiv_multivariateGaussian_smul_one`,
  `PaperLib.InformationTheory.deltaDiv_multivariateGaussian_same_mean`,
  `PaperLib.InformationTheory.deltaDiv_half_multivariateGaussian_of_posDef`: closed-form Amari
  $\delta$-information separation for nondegenerate multivariate Gaussian laws together with its
  equal-covariance Mahalanobis, isotropic, equal-mean, and order-$1/2$ specializations.

## References

* L. Pardo, *Statistical Inference Based on Divergence Measures*, Chapman and Hall/CRC, 2010
  (DOI `10.1201/9781420034813`).
* M. Gil, F. Alajaji, and T. Linder, *Rényi divergence measures for commonly used univariate
  continuous distributions*, Information Sciences **249** (2013), 124–131
  (DOI `10.1016/j.ins.2013.06.018`).
* Carlos C. Rodriguez, *Robust Sequential Tracking via Bounded Information Geometry and
  Non-Parametric Field Actions*, arXiv:2603.13613 (2026) (source licensed under CC BY 4.0).
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace PaperLib.InformationTheory

/-! ### Mixture covariance matrix -/

section MixtureCov

variable {ι : Type*}

/-- The $\delta$-weighted mixture covariance matrix
$\Sigma_\delta = \delta \Sigma_2 + (1 - \delta) \Sigma_1$ of two covariance matrices
$\Sigma_1, \Sigma_2$. -/
def gaussianMixtureCov (δ : ℝ) (S₁ S₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  δ • S₂ + (1 - δ) • S₁

/-- Definitional unfolding of `gaussianMixtureCov`. -/
theorem gaussianMixtureCov_def (δ : ℝ) (S₁ S₂ : Matrix ι ι ℝ) :
    gaussianMixtureCov δ S₁ S₂ = δ • S₂ + (1 - δ) • S₁ := by
  rfl

/-- Idempotence of `gaussianMixtureCov` on equal matrices. -/
@[simp, grind =]
theorem gaussianMixtureCov_self (δ : ℝ) (S : Matrix ι ι ℝ) :
    gaussianMixtureCov δ S S = S := by
  rw [gaussianMixtureCov_def, ← add_smul, add_sub_cancel, one_smul]

/-- Evaluation of `gaussianMixtureCov` at $\delta = 0$. -/
@[simp, grind =]
theorem gaussianMixtureCov_zero (S₁ S₂ : Matrix ι ι ℝ) :
    gaussianMixtureCov 0 S₁ S₂ = S₁ := by
  simp [gaussianMixtureCov_def]

/-- Evaluation of `gaussianMixtureCov` at $\delta = 1$. -/
@[simp, grind =]
theorem gaussianMixtureCov_one (S₁ S₂ : Matrix ι ι ℝ) :
    gaussianMixtureCov 1 S₁ S₂ = S₂ := by
  simp [gaussianMixtureCov_def]

/-- Transposition commutes with `gaussianMixtureCov`. -/
@[simp, grind =]
theorem gaussianMixtureCov_transpose (δ : ℝ) (S₁ S₂ : Matrix ι ι ℝ) :
    (gaussianMixtureCov δ S₁ S₂)ᵀ = gaussianMixtureCov δ S₁ᵀ S₂ᵀ := by
  simp [gaussianMixtureCov_def, Matrix.transpose_add, Matrix.transpose_smul]

/-- Skew-symmetry of `gaussianMixtureCov` under $\delta \mapsto 1 - \delta$ and
$(\Sigma_1, \Sigma_2) \mapsto (\Sigma_2, \Sigma_1)$. -/
theorem gaussianMixtureCov_one_sub (δ : ℝ) (S₁ S₂ : Matrix ι ι ℝ) :
    gaussianMixtureCov (1 - δ) S₁ S₂ = gaussianMixtureCov δ S₂ S₁ := by
  rw [gaussianMixtureCov_def, gaussianMixtureCov_def, sub_sub_cancel, add_comm]

/-- Positive definiteness of the mixture covariance matrix `gaussianMixtureCov δ S₁ S₂` for
positive-definite $\Sigma_1, \Sigma_2$ and $\delta \in (0, 1)$. -/
theorem posDef_gaussianMixtureCov {δ : ℝ} {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianMixtureCov δ S₁ S₂).PosDef := by
  rw [gaussianMixtureCov_def]
  exact (hS₂.smul hδ.1).add (hS₁.smul (sub_pos.2 hδ.2))

end MixtureCov

/-! ### Multivariate Gaussian overlap coefficient -/

section OverlapCoeff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form Hellinger overlap coefficient
$\frac{(\det \Sigma_1)^{(1-\delta)/2} (\det \Sigma_2)^{\delta/2}}{\sqrt{\det \Sigma_\delta}}
\exp\!\bigl(-\frac{1}{2}\delta(1 - \delta)
\langle \mu_1 - \mu_2, \Sigma_\delta^{-1}(\mu_1 - \mu_2)\rangle\bigr)$
for multivariate Gaussian parameters $(\mu_1, \Sigma_1)$ and $(\mu_2, \Sigma_2)$. -/
noncomputable def gaussianOverlapCoeff (δ : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    (S₁ S₂ : Matrix ι ι ℝ) : ℝ :=
  ((S₁.det ^ ((1 - δ) / 2) * S₂.det ^ (δ / 2)) /
      Real.sqrt (gaussianMixtureCov δ S₁ S₂).det) *
    Real.exp (-(1 / 2) * δ * (1 - δ) *
      ⟪μ₁ - μ₂, (gaussianMixtureCov δ S₁ S₂)⁻¹.toEuclideanLin (μ₁ - μ₂)⟫)

/-- Definitional unfolding of `gaussianOverlapCoeff`. -/
theorem gaussianOverlapCoeff_def (δ : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    (S₁ S₂ : Matrix ι ι ℝ) :
    gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂ =
      ((S₁.det ^ ((1 - δ) / 2) * S₂.det ^ (δ / 2)) /
          Real.sqrt (gaussianMixtureCov δ S₁ S₂).det) *
        Real.exp (-(1 / 2) * δ * (1 - δ) *
          ⟪μ₁ - μ₂, (gaussianMixtureCov δ S₁ S₂)⁻¹.toEuclideanLin (μ₁ - μ₂)⟫) := by
  rfl

/-- Equal-covariance specialization of `gaussianOverlapCoeff` for a positive-definite covariance
matrix $\Sigma$. -/
theorem gaussianOverlapCoeff_same_cov (δ : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussianOverlapCoeff δ μ₁ μ₂ S S =
      Real.exp (-(1 / 2) * δ * (1 - δ) * ⟪μ₁ - μ₂, S⁻¹.toEuclideanLin (μ₁ - μ₂)⟫) := by
  have hdet : 0 < S.det := hS.det_pos
  have hpow : S.det ^ ((1 - δ) / 2) * S.det ^ (δ / 2) = Real.sqrt S.det := by
    rw [← Real.rpow_add hdet,
      show (1 - δ) / 2 + δ / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
  rw [gaussianOverlapCoeff_def, gaussianMixtureCov_self, hpow,
    div_self (Real.sqrt_pos.2 hdet).ne', one_mul]

/-- Self-evaluation of `gaussianOverlapCoeff` equals $1$ whenever $\Sigma$ is positive definite. -/
@[simp, grind =]
theorem gaussianOverlapCoeff_self (δ : ℝ) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussianOverlapCoeff δ μ μ S S = 1 := by
  rw [gaussianOverlapCoeff_same_cov δ μ μ hS, sub_self, map_zero, inner_zero_left, mul_zero,
    Real.exp_zero]

/-- Equal-mean specialization of `gaussianOverlapCoeff`. -/
theorem gaussianOverlapCoeff_same_mean (δ : ℝ) (μ : EuclideanSpace ℝ ι)
    (S₁ S₂ : Matrix ι ι ℝ) :
    gaussianOverlapCoeff δ μ μ S₁ S₂ =
      (S₁.det ^ ((1 - δ) / 2) * S₂.det ^ (δ / 2)) /
        Real.sqrt (gaussianMixtureCov δ S₁ S₂).det := by
  rw [gaussianOverlapCoeff_def, sub_self, map_zero, inner_zero_left, mul_zero, Real.exp_zero,
    mul_one]

/-- Strict positivity of `gaussianOverlapCoeff` for positive-definite covariances
$\Sigma_1, \Sigma_2$ and $\delta \in (0, 1)$. -/
theorem gaussianOverlapCoeff_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    0 < gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂ := by
  have hdet₁ : 0 < S₁.det := hS₁.det_pos
  have hdet₂ : 0 < S₂.det := hS₂.det_pos
  have hdet_mix : 0 < (gaussianMixtureCov δ S₁ S₂).det :=
    (posDef_gaussianMixtureCov hS₁ hS₂ hδ).det_pos
  rw [gaussianOverlapCoeff_def]
  positivity

/-- Skew-symmetry of `gaussianOverlapCoeff` under $\delta \mapsto 1 - \delta$ and
$(\mu_1, \Sigma_1) \leftrightarrow (\mu_2, \Sigma_2)$. -/
theorem gaussianOverlapCoeff_one_sub (δ : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    (S₁ S₂ : Matrix ι ι ℝ) :
    gaussianOverlapCoeff (1 - δ) μ₂ μ₁ S₂ S₁ = gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂ := by
  rw [gaussianOverlapCoeff_def, gaussianOverlapCoeff_def, gaussianMixtureCov_one_sub,
    sub_sub_cancel, mul_comm (S₂.det ^ (δ / 2))]
  congr 2
  rw [← neg_sub μ₁ μ₂, map_neg, inner_neg_neg]
  ring_nf

end OverlapCoeff

/-! ### Gaussian density power-product integration -/

section DensityIntegral

open TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  rw [real_inner_comm, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]

private lemma inner_toEuclideanLin_mul3 {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (B C : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin u, B.toEuclideanLin (C.toEuclideanLin v)⟫ =
      ⟪u, (A * B * C).toEuclideanLin v⟫ := by
  rw [real_inner_comm, inner_toEuclideanLin_symm hA]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma inner_sub_toEuclideanLin_sub {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u - v, A.toEuclideanLin (u - v)⟫ =
      ⟪u, A.toEuclideanLin u⟫ - 2 * ⟪u, A.toEuclideanLin v⟫ + ⟪v, A.toEuclideanLin v⟫ := by
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_toEuclideanLin_symm hA v u]
  ring

private lemma gaussian_exponent_complete_square {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (x : EuclideanSpace ℝ ι) :
    let Sδ := gaussianMixtureCov δ S₁ S₂
    let P := δ • S₁⁻¹ + (1 - δ) • S₂⁻¹
    let mδ := P⁻¹.toEuclideanLin (δ • S₁⁻¹.toEuclideanLin μ₁ + (1 - δ) • S₂⁻¹.toEuclideanLin μ₂)
    δ * ⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ +
        (1 - δ) * ⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ =
      ⟪x - mδ, P.toEuclideanLin (x - mδ)⟫ +
        δ * (1 - δ) * ⟪μ₁ - μ₂, Sδ⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ := by
  intro Sδ P mδ
  have hP : P.PosDef := (hS₁.inv.smul hδ.1).add (hS₂.inv.smul (sub_pos.2 hδ.2))
  have hSδ : Sδ.PosDef := posDef_gaussianMixtureCov hS₁ hS₂ hδ
  have hu₁ : IsUnit S₁.det := hS₁.det_pos.ne'.isUnit
  have hu₂ : IsUnit S₂.det := hS₂.det_pos.ne'.isUnit
  have huP : IsUnit P.det := hP.det_pos.ne'.isUnit
  have huSδ : IsUnit Sδ.det := hSδ.det_pos.ne'.isUnit
  have hfac₁ : S₁ * P * S₂ = Sδ := by
    dsimp [P, Sδ, gaussianMixtureCov]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv S₁ hu₁, Matrix.nonsing_inv_mul S₂ hu₂,
      Matrix.one_mul, Matrix.mul_one]
  have hfac₂ : S₂ * P * S₁ = Sδ := by
    dsimp [P, Sδ, gaussianMixtureCov]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul S₁ hu₁, Matrix.mul_nonsing_inv S₂ hu₂,
      Matrix.mul_one, Matrix.one_mul]
  have hinv₁ : Sδ⁻¹ = S₂⁻¹ * P⁻¹ * S₁⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      Sδ * (S₂⁻¹ * P⁻¹ * S₁⁻¹)
        = S₁ * (P * ((S₂ * S₂⁻¹) * (P⁻¹ * S₁⁻¹))) := by
          rw [← hfac₁]
          simp only [Matrix.mul_assoc]
      _ = S₁ * ((P * P⁻¹) * S₁⁻¹) := by
          rw [Matrix.mul_nonsing_inv S₂ hu₂, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv P huP, Matrix.one_mul, Matrix.mul_nonsing_inv S₁ hu₁]
  have hinv₂ : Sδ⁻¹ = S₁⁻¹ * P⁻¹ * S₂⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      Sδ * (S₁⁻¹ * P⁻¹ * S₂⁻¹)
        = S₂ * (P * ((S₁ * S₁⁻¹) * (P⁻¹ * S₂⁻¹))) := by
          rw [← hfac₂]
          simp only [Matrix.mul_assoc]
      _ = S₂ * ((P * P⁻¹) * S₂⁻¹) := by
          rw [Matrix.mul_nonsing_inv S₁ hu₁, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv P huP, Matrix.one_mul, Matrix.mul_nonsing_inv S₂ hu₂]
  have hPinv₁ : P⁻¹ * S₁⁻¹ = S₂ * Sδ⁻¹ := by
    calc
      P⁻¹ * S₁⁻¹ = (S₂ * S₂⁻¹) * P⁻¹ * S₁⁻¹ := by rw [Matrix.mul_nonsing_inv S₂ hu₂, Matrix.one_mul]
      _ = S₂ * (S₂⁻¹ * P⁻¹ * S₁⁻¹) := by simp only [Matrix.mul_assoc]
      _ = S₂ * Sδ⁻¹ := by rw [hinv₁]
  have hPinv₂ : P⁻¹ * S₂⁻¹ = S₁ * Sδ⁻¹ := by
    calc
      P⁻¹ * S₂⁻¹ = (S₁ * S₁⁻¹) * P⁻¹ * S₂⁻¹ := by rw [Matrix.mul_nonsing_inv S₁ hu₁, Matrix.one_mul]
      _ = S₁ * (S₁⁻¹ * P⁻¹ * S₂⁻¹) := by simp only [Matrix.mul_assoc]
      _ = S₁ * Sδ⁻¹ := by rw [hinv₂]
  have hM₁ : S₁⁻¹ = δ • (S₁⁻¹ * P⁻¹ * S₁⁻¹) + (1 - δ) • Sδ⁻¹ := by
    calc
      S₁⁻¹ = S₁⁻¹ * (Sδ * Sδ⁻¹) := by rw [Matrix.mul_nonsing_inv Sδ huSδ, Matrix.mul_one]
      _ = S₁⁻¹ * (δ • S₂ + (1 - δ) • S₁) * Sδ⁻¹ := by
        simp only [Sδ, gaussianMixtureCov, Matrix.mul_assoc]
      _ = δ • (S₁⁻¹ * (S₂ * Sδ⁻¹)) + (1 - δ) • ((S₁⁻¹ * S₁) * Sδ⁻¹) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = δ • (S₁⁻¹ * P⁻¹ * S₁⁻¹) + (1 - δ) • Sδ⁻¹ := by
        rw [← hPinv₁, Matrix.nonsing_inv_mul S₁ hu₁, Matrix.one_mul, Matrix.mul_assoc]
  have hM₂ : S₂⁻¹ = (1 - δ) • (S₂⁻¹ * P⁻¹ * S₂⁻¹) + δ • Sδ⁻¹ := by
    calc
      S₂⁻¹ = S₂⁻¹ * (Sδ * Sδ⁻¹) := by rw [Matrix.mul_nonsing_inv Sδ huSδ, Matrix.mul_one]
      _ = S₂⁻¹ * (δ • S₂ + (1 - δ) • S₁) * Sδ⁻¹ := by
        simp only [Sδ, gaussianMixtureCov, Matrix.mul_assoc]
      _ = (1 - δ) • (S₂⁻¹ * (S₁ * Sδ⁻¹)) + δ • ((S₂⁻¹ * S₂) * Sδ⁻¹) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, add_comm]
      _ = (1 - δ) • (S₂⁻¹ * P⁻¹ * S₂⁻¹) + δ • Sδ⁻¹ := by
        rw [← hPinv₂, Matrix.nonsing_inv_mul S₂ hu₂, Matrix.one_mul, Matrix.mul_assoc]
  set w : EuclideanSpace ℝ ι := δ • S₁⁻¹.toEuclideanLin μ₁ + (1 - δ) • S₂⁻¹.toEuclideanLin μ₂
  have hPmδ : P.toEuclideanLin mδ = w := by
    change P.toEuclideanLin (P⁻¹.toEuclideanLin w) = w
    have hmul : P.toEuclideanLin (P⁻¹.toEuclideanLin w) = (P * P⁻¹).toEuclideanLin w := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, Matrix.mul_nonsing_inv P huP]
    simp
  have hPx : P.toEuclideanLin x = δ • S₁⁻¹.toEuclideanLin x + (1 - δ) • S₂⁻¹.toEuclideanLin x := by
    simp [P]
  have hxx : ⟪x, P.toEuclideanLin x⟫ =
      δ * ⟪x, S₁⁻¹.toEuclideanLin x⟫ + (1 - δ) * ⟪x, S₂⁻¹.toEuclideanLin x⟫ := by
    rw [hPx, inner_add_right, inner_smul_right, inner_smul_right]
  have hxm : ⟪x, P.toEuclideanLin mδ⟫ =
      δ * ⟪x, S₁⁻¹.toEuclideanLin μ₁⟫ + (1 - δ) * ⟪x, S₂⁻¹.toEuclideanLin μ₂⟫ := by
    rw [hPmδ, inner_add_right, inner_smul_right, inner_smul_right]
  have hmm : ⟪mδ, P.toEuclideanLin mδ⟫ =
      δ * δ * ⟪S₁⁻¹.toEuclideanLin μ₁, P⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin μ₁)⟫ +
        2 * δ * (1 - δ) * ⟪μ₁, Sδ⁻¹.toEuclideanLin μ₂⟫ +
        (1 - δ) * (1 - δ) *
          ⟪S₂⁻¹.toEuclideanLin μ₂, P⁻¹.toEuclideanLin (S₂⁻¹.toEuclideanLin μ₂)⟫ := by
    rw [hPmδ]
    change ⟪P⁻¹.toEuclideanLin w, w⟫ = _
    rw [real_inner_comm]
    dsimp [w]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    rw [inner_toEuclideanLin_symm hP.inv.isHermitian (S₂⁻¹.toEuclideanLin μ₂),
      inner_toEuclideanLin_mul3 hS₁.inv.isHermitian P⁻¹ S₂⁻¹ μ₁ μ₂, ← hinv₂]
    ring
  have hq₁ : ⟪μ₁, S₁⁻¹.toEuclideanLin μ₁⟫ =
      δ * ⟪S₁⁻¹.toEuclideanLin μ₁, P⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin μ₁)⟫ +
        (1 - δ) * ⟪μ₁, Sδ⁻¹.toEuclideanLin μ₁⟫ := by
    conv_lhs => rw [hM₁]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right]
    rw [inner_toEuclideanLin_mul3 hS₁.inv.isHermitian P⁻¹ S₁⁻¹ μ₁ μ₁]
  have hq₂ : ⟪μ₂, S₂⁻¹.toEuclideanLin μ₂⟫ =
      (1 - δ) * ⟪S₂⁻¹.toEuclideanLin μ₂, P⁻¹.toEuclideanLin (S₂⁻¹.toEuclideanLin μ₂)⟫ +
        δ * ⟪μ₂, Sδ⁻¹.toEuclideanLin μ₂⟫ := by
    conv_lhs => rw [hM₂]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right]
    rw [inner_toEuclideanLin_mul3 hS₂.inv.isHermitian P⁻¹ S₂⁻¹ μ₂ μ₂]
  rw [inner_sub_toEuclideanLin_sub hS₁.inv.isHermitian x μ₁,
    inner_sub_toEuclideanLin_sub hS₂.inv.isHermitian x μ₂,
    inner_sub_toEuclideanLin_sub hP.isHermitian x mδ,
    inner_sub_toEuclideanLin_sub hSδ.inv.isHermitian μ₁ μ₂,
    hxx, hxm, hmm, hq₁, hq₂]
  ring

private lemma multivariateGaussianPDFReal_rpow_mul_eq {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (x : EuclideanSpace ℝ ι) :
    let P := δ • S₁⁻¹ + (1 - δ) • S₂⁻¹
    let mδ := P⁻¹.toEuclideanLin (δ • S₁⁻¹.toEuclideanLin μ₁ + (1 - δ) • S₂⁻¹.toEuclideanLin μ₂)
    multivariateGaussianPDFReal μ₁ S₁ x ^ δ * multivariateGaussianPDFReal μ₂ S₂ x ^ (1 - δ) =
      gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂ * multivariateGaussianPDFReal mδ P⁻¹ x := by
  intro P mδ
  set Sδ := gaussianMixtureCov δ S₁ S₂
  have hP : P.PosDef := (hS₁.inv.smul hδ.1).add (hS₂.inv.smul (sub_pos.2 hδ.2))
  have hdet₁ : 0 < S₁.det := hS₁.det_pos
  have hdet₂ : 0 < S₂.det := hS₂.det_pos
  have hu₁ : IsUnit S₁.det := hdet₁.ne'.isUnit
  have hu₂ : IsUnit S₂.det := hdet₂.ne'.isUnit
  have huP : IsUnit P.det := hP.det_pos.ne'.isUnit
  have hfac : S₁ * P * S₂ = Sδ := by
    dsimp [P, Sδ, gaussianMixtureCov]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv S₁ hu₁, Matrix.nonsing_inv_mul S₂ hu₂,
      Matrix.one_mul, Matrix.mul_one]
  have hdet : Sδ.det = S₁.det * P.det * S₂.det := by
    rw [← hfac, Matrix.det_mul, Matrix.det_mul]
  have hPinv_inv : P⁻¹⁻¹ = P := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul P huP)
  have hdetPinv : (P⁻¹).det ^ (-(1 : ℝ) / 2) = P.det ^ (1 / 2 : ℝ) := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← Real.rpow_neg_one,
      ← Real.rpow_mul hP.det_pos.le]
    congr 1
    ring
  have hsqrt : Real.sqrt Sδ.det =
      S₁.det ^ (1 / 2 : ℝ) * P.det ^ (1 / 2 : ℝ) * S₂.det ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, hdet, Real.mul_rpow (mul_nonneg hdet₁.le hP.det_pos.le)
      hdet₂.le, Real.mul_rpow hdet₁.le hP.det_pos.le]
  have hdet_ratio :
      S₁.det ^ (-(1 : ℝ) / 2 * δ) * S₂.det ^ (-(1 : ℝ) / 2 * (1 - δ)) =
        ((S₁.det ^ ((1 - δ) / 2) * S₂.det ^ (δ / 2)) / Real.sqrt Sδ.det) *
          (P⁻¹).det ^ (-(1 : ℝ) / 2) := by
    rw [hdetPinv, hsqrt]
    have h₁ : S₁.det ^ ((1 - δ) / 2) / S₁.det ^ (1 / 2 : ℝ) =
        S₁.det ^ (-(1 : ℝ) / 2 * δ) := by
      rw [← Real.rpow_sub hdet₁]
      congr 1
      ring
    have h₂ : S₂.det ^ (δ / 2) / S₂.det ^ (1 / 2 : ℝ) =
        S₂.det ^ (-(1 : ℝ) / 2 * (1 - δ)) := by
      rw [← Real.rpow_sub hdet₂]
      congr 1
      ring
    have hPne : P.det ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hP.det_pos _).ne'
    calc
      S₁.det ^ (-(1 : ℝ) / 2 * δ) * S₂.det ^ (-(1 : ℝ) / 2 * (1 - δ))
        = (S₁.det ^ ((1 - δ) / 2) / S₁.det ^ (1 / 2 : ℝ)) *
            (S₂.det ^ (δ / 2) / S₂.det ^ (1 / 2 : ℝ)) *
            (P.det ^ (1 / 2 : ℝ) / P.det ^ (1 / 2 : ℝ)) := by
          rw [h₁, h₂, div_self hPne, mul_one]
      _ = ((S₁.det ^ ((1 - δ) / 2) * S₂.det ^ (δ / 2)) /
            (S₁.det ^ (1 / 2 : ℝ) * P.det ^ (1 / 2 : ℝ) * S₂.det ^ (1 / 2 : ℝ))) *
            P.det ^ (1 / 2 : ℝ) := by ring
  have hexp_eq :
      Real.exp (-⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ / 2) ^ δ *
          Real.exp (-⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ / 2) ^ (1 - δ) =
        Real.exp (-(1 / 2) * δ * (1 - δ) * ⟪μ₁ - μ₂, Sδ⁻¹.toEuclideanLin (μ₁ - μ₂)⟫) *
          Real.exp (-⟪x - mδ, (P⁻¹)⁻¹.toEuclideanLin (x - mδ)⟫ / 2) := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, hPinv_inv]
    congr 1
    have hsq := gaussian_exponent_complete_square hδ μ₁ μ₂ hS₁ hS₂ x
    dsimp only [P, mδ, Sδ] at hsq ⊢
    linear_combination -1 / 2 * hsq
  have h2π :
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ δ *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ (1 - δ) =
        (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def, gaussianOverlapCoeff_def]
  dsimp only
  rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hdet₁.le _),
    Real.mul_rpow (by positivity) (Real.exp_nonneg _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hdet₂.le _),
    ← Real.rpow_mul hdet₁.le, ← Real.rpow_mul hdet₂.le]
  calc
    ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ δ * S₁.det ^ (-(1 : ℝ) / 2 * δ) *
          Real.exp (-⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ / 2) ^ δ *
        (((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ (1 - δ) *
          S₂.det ^ (-(1 : ℝ) / 2 * (1 - δ)) *
          Real.exp (-⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ / 2) ^ (1 - δ))
      = (((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ δ *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ (1 - δ)) *
          (S₁.det ^ (-(1 : ℝ) / 2 * δ) * S₂.det ^ (-(1 : ℝ) / 2 * (1 - δ))) *
          (Real.exp (-⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ / 2) ^ δ *
            Real.exp (-⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ / 2) ^ (1 - δ)) := by ring
    _ = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
          (((S₁.det ^ ((1 - δ) / 2) * S₂.det ^ (δ / 2)) / Real.sqrt Sδ.det) *
            (P⁻¹).det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-(1 / 2) * δ * (1 - δ) * ⟪μ₁ - μ₂, Sδ⁻¹.toEuclideanLin (μ₁ - μ₂)⟫) *
            Real.exp (-⟪x - mδ, (P⁻¹)⁻¹.toEuclideanLin (x - mδ)⟫ / 2)) := by
          rw [h2π, hdet_ratio, hexp_eq]
    _ = ((S₁.det ^ ((1 - δ) / 2) * S₂.det ^ (δ / 2)) / Real.sqrt Sδ.det *
          Real.exp (-(1 / 2) * δ * (1 - δ) * ⟪μ₁ - μ₂, Sδ⁻¹.toEuclideanLin (μ₁ - μ₂)⟫)) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (P⁻¹).det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪x - mδ, (P⁻¹)⁻¹.toEuclideanLin (x - mδ)⟫ / 2)) := by ring

private lemma integrable_multivariateGaussianPDFReal_rpow_mul {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Integrable
      (fun x : EuclideanSpace ℝ ι ↦
        multivariateGaussianPDFReal μ₁ S₁ x ^ δ * multivariateGaussianPDFReal μ₂ S₂ x ^ (1 - δ))
      volume := by
  set P := δ • S₁⁻¹ + (1 - δ) • S₂⁻¹
  set mδ := P⁻¹.toEuclideanLin (δ • S₁⁻¹.toEuclideanLin μ₁ + (1 - δ) • S₂⁻¹.toEuclideanLin μ₂)
  have hP : P.PosDef := (hS₁.inv.smul hδ.1).add (hS₂.inv.smul (sub_pos.2 hδ.2))
  have hlaw : multivariateGaussian mδ P⁻¹ =
      (volume : Measure (EuclideanSpace ℝ ι)).withDensity
        fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal mδ P⁻¹ x) := by
    rw [multivariateGaussian_eq_withDensity hP.inv mδ]
    simp_rw [multivariateGaussianPDF_def]
  have hint_P : Integrable (multivariateGaussianPDFReal mδ P⁻¹) volume :=
    TauCeti.MeasureTheory.integrable_of_eq_withDensity hlaw
      (measurable_multivariateGaussianPDFReal mδ P⁻¹).aemeasurable
      (Filter.Eventually.of_forall (multivariateGaussianPDFReal_nonneg mδ P⁻¹))
  exact (hint_P.const_mul (gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂)).congr
    (Filter.Eventually.of_forall fun x ↦
      (multivariateGaussianPDFReal_rpow_mul_eq hδ μ₁ μ₂ hS₁ hS₂ x).symm)

/-- **Closed-form Gaussian density power-product integral**: for $\delta \in (0, 1)$, mean vectors
$\mu_1, \mu_2$, and positive-definite covariance matrices $\Sigma_1, \Sigma_2$,
$\int p_{\mu_1, \Sigma_1}(x)^\delta p_{\mu_2, \Sigma_2}(x)^{1-\delta} \, dx =
\mathrm{gaussianOverlapCoeff}\,\delta\,\mu_1\,\mu_2\,S_1\,S_2$. -/
theorem integral_multivariateGaussianPDFReal_rpow_mul {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ∫ x : EuclideanSpace ℝ ι,
        multivariateGaussianPDFReal μ₁ S₁ x ^ δ * multivariateGaussianPDFReal μ₂ S₂ x ^ (1 - δ) =
      gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂ := by
  set P := δ • S₁⁻¹ + (1 - δ) • S₂⁻¹
  set mδ := P⁻¹.toEuclideanLin (δ • S₁⁻¹.toEuclideanLin μ₁ + (1 - δ) • S₂⁻¹.toEuclideanLin μ₂)
  have hP : P.PosDef := (hS₁.inv.smul hδ.1).add (hS₂.inv.smul (sub_pos.2 hδ.2))
  have hint_one : ∫ x : EuclideanSpace ℝ ι, multivariateGaussianPDFReal mδ P⁻¹ x = 1 := by
    have hwd := TauCeti.MeasureTheory.integral_withDensity_ofReal
      (μ := (volume : Measure (EuclideanSpace ℝ ι)))
      (measurable_multivariateGaussianPDFReal mδ P⁻¹).aemeasurable
      (Filter.Eventually.of_forall (multivariateGaussianPDFReal_nonneg mδ P⁻¹))
      (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ))
    have hlaw :
        ((volume : Measure (EuclideanSpace ℝ ι)).withDensity
            fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal mδ P⁻¹ x)) =
          multivariateGaussian mδ P⁻¹ := by
      rw [multivariateGaussian_eq_withDensity hP.inv mδ]
      simp_rw [multivariateGaussianPDF_def]
    rw [hlaw, integral_const, probReal_univ, smul_eq_mul, mul_one] at hwd
    simpa using hwd.symm
  calc
    ∫ x : EuclideanSpace ℝ ι,
        multivariateGaussianPDFReal μ₁ S₁ x ^ δ * multivariateGaussianPDFReal μ₂ S₂ x ^ (1 - δ)
      = ∫ x : EuclideanSpace ℝ ι,
          gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂ * multivariateGaussianPDFReal mδ P⁻¹ x :=
        integral_congr_ae
          (Filter.Eventually.of_forall (multivariateGaussianPDFReal_rpow_mul_eq hδ μ₁ μ₂ hS₁ hS₂))
    _ = gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂ *
          ∫ x : EuclideanSpace ℝ ι, multivariateGaussianPDFReal mδ P⁻¹ x :=
        integral_const_mul _ _
    _ = gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂ * 1 := by rw [hint_one]
    _ = gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂ := mul_one _

end DensityIntegral

/-! ### Closed-form Hellinger integral and delta information separation -/

section ClosedForm

open TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Closed-form Hellinger integral for nondegenerate multivariate Gaussian laws**: for
$\delta \in (0, 1)$, mean vectors $\mu_1, \mu_2$, and positive-definite covariance matrices
$\Sigma_1, \Sigma_2$,
`hellingerIntegral δ (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)` equals
`ENNReal.ofReal (gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂)`. -/
theorem hellingerIntegral_multivariateGaussian_of_posDef {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    hellingerIntegral δ (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
      ENNReal.ofReal (gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂) := by
  have hP₂_ac : multivariateGaussian μ₂ S₂ ≪ volume := by
    rw [multivariateGaussian_eq_withDensity hS₂ μ₂]
    exact withDensity_absolutelyContinuous _ _
  rw [hellingerIntegral_eq_lintegral_rnDeriv_mul hP₂_ac hδ.1 hδ.2]
  have hint := integrable_multivariateGaussianPDFReal_rpow_mul hδ μ₁ μ₂ hS₁ hS₂
  have hnn : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ ι)),
      0 ≤ multivariateGaussianPDFReal μ₁ S₁ x ^ δ *
        multivariateGaussianPDFReal μ₂ S₂ x ^ (1 - δ) :=
    Filter.Eventually.of_forall fun x ↦ mul_nonneg
      (Real.rpow_nonneg (multivariateGaussianPDFReal_nonneg μ₁ S₁ x) _)
      (Real.rpow_nonneg (multivariateGaussianPDFReal_nonneg μ₂ S₂ x) _)
  rw [← integral_multivariateGaussianPDFReal_rpow_mul hδ μ₁ μ₂ hS₁ hS₂,
    ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine lintegral_congr_ae ?_
  filter_upwards [rnDeriv_multivariateGaussian hS₁ μ₁, rnDeriv_multivariateGaussian hS₂ μ₂]
    with x hx₁ hx₂
  rw [hx₁, hx₂]
  simp_rw [multivariateGaussianPDF_def]
  rw [ENNReal.ofReal_rpow_of_nonneg (multivariateGaussianPDFReal_nonneg μ₁ S₁ x) hδ.1.le,
    ENNReal.ofReal_rpow_of_nonneg (multivariateGaussianPDFReal_nonneg μ₂ S₂ x)
      (sub_pos.2 hδ.2).le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (multivariateGaussianPDFReal_nonneg μ₁ S₁ x) _)]

/-- Upper bound `gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂ ≤ 1` for positive-definite covariances
$\Sigma_1, \Sigma_2$ and $\delta \in (0, 1)$. -/
theorem gaussianOverlapCoeff_le_one {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂ ≤ 1 := by
  have hle : hellingerIntegral δ (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ≤ 1 :=
    hellingerIntegral_le_one hδ.2.le
  rw [hellingerIntegral_multivariateGaussian_of_posDef hδ μ₁ μ₂ hS₁ hS₂] at hle
  exact ENNReal.ofReal_le_one.1 hle

/-- **Closed-form Amari $\delta$-information separation for nondegenerate multivariate Gaussian
laws**: for $\delta \in (0, 1)$, mean vectors $\mu_1, \mu_2$, and positive-definite covariance
matrices $\Sigma_1, \Sigma_2$,
`deltaDiv δ (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
  (1 - gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂) / (δ * (1 - δ))`. -/
theorem deltaDiv_multivariateGaussian_of_posDef {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    deltaDiv δ (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
      (1 - gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂) / (δ * (1 - δ)) := by
  rw [deltaDiv_eq_one_sub_hellingerIntegral_div hδ,
    hellingerIntegral_multivariateGaussian_of_posDef hδ μ₁ μ₂ hS₁ hS₂,
    ENNReal.toReal_ofReal (gaussianOverlapCoeff_pos hδ μ₁ μ₂ hS₁ hS₂).le]

/-- **Equal-covariance Mahalanobis closed form**: for $\delta \in (0, 1)$, mean vectors
$\mu_1, \mu_2$, and a positive-definite covariance matrix $\Sigma$,
`deltaDiv δ (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) =
  (1 - Real.exp (-(1 / 2) * δ * (1 - δ) * ⟪μ₁ - μ₂, S⁻¹.toEuclideanLin (μ₁ - μ₂)⟫)) /
    (δ * (1 - δ))`. -/
theorem deltaDiv_multivariateGaussian_same_cov {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    deltaDiv δ (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) =
      (1 - Real.exp (-(1 / 2) * δ * (1 - δ) *
        ⟪μ₁ - μ₂, S⁻¹.toEuclideanLin (μ₁ - μ₂)⟫)) / (δ * (1 - δ)) := by
  rw [deltaDiv_multivariateGaussian_of_posDef hδ μ₁ μ₂ hS hS,
    gaussianOverlapCoeff_same_cov δ μ₁ μ₂ hS]

/-- **Isotropic multivariate Gaussian closed form**: for $\delta \in (0, 1)$, mean vectors
$\mu_1, \mu_2$, and nonzero scale $\sigma \ne 0$,
`deltaDiv δ (multivariateGaussian μ₁ ((σ ^ 2) • 1)) (multivariateGaussian μ₂ ((σ ^ 2) • 1)) =
  (1 - Real.exp (-(δ * (1 - δ) * ‖μ₁ - μ₂‖ ^ 2) / (2 * σ ^ 2))) / (δ * (1 - δ))`. -/
theorem deltaDiv_multivariateGaussian_smul_one {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) :
    deltaDiv δ (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) =
      (1 - Real.exp (-(δ * (1 - δ) * ‖μ₁ - μ₂‖ ^ 2) / (2 * σ ^ 2))) / (δ * (1 - δ)) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hpos : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hσ2
  have hinv : ((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ2.ne', Matrix.mul_one, one_smul]
  rw [deltaDiv_multivariateGaussian_same_cov hδ μ₁ μ₂ hpos, hinv, map_smul, LinearMap.smul_apply]
  have h1 : (1 : Matrix ι ι ℝ).toEuclideanLin (μ₁ - μ₂) = μ₁ - μ₂ := by simp
  rw [h1, inner_smul_right, real_inner_self_eq_norm_sq]
  congr 2
  field_simp [hσ]

/-- **Equal-mean pure-covariance specialization**: for $\delta \in (0, 1)$, common mean $\mu$, and
positive-definite covariance matrices $\Sigma_1, \Sigma_2$,
`deltaDiv δ (multivariateGaussian μ S₁) (multivariateGaussian μ S₂) =
  (1 - (S₁.det ^ ((1 - δ) / 2) * S₂.det ^ (δ / 2)) / Real.sqrt (gaussianMixtureCov δ S₁ S₂).det) /
    (δ * (1 - δ))`. -/
theorem deltaDiv_multivariateGaussian_same_mean {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (μ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    deltaDiv δ (multivariateGaussian μ S₁) (multivariateGaussian μ S₂) =
      (1 - (S₁.det ^ ((1 - δ) / 2) * S₂.det ^ (δ / 2)) /
        Real.sqrt (gaussianMixtureCov δ S₁ S₂).det) / (δ * (1 - δ)) := by
  rw [deltaDiv_multivariateGaussian_of_posDef hδ μ μ hS₁ hS₂,
    gaussianOverlapCoeff_same_mean]

/-- **Order-$1/2$ specialization**: at $\delta = 1/2$,
`deltaDiv (1 / 2) (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
  4 * (1 - gaussianOverlapCoeff (1 / 2) μ₁ μ₂ S₁ S₂)`. -/
theorem deltaDiv_half_multivariateGaussian_of_posDef (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    deltaDiv (1 / 2) (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
      4 * (1 - gaussianOverlapCoeff (1 / 2) μ₁ μ₂ S₁ S₂) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [deltaDiv_multivariateGaussian_of_posDef h12 μ₁ μ₂ hS₁ hS₂]
  ring

end ClosedForm

/-! ### Canonical 2D heteroscedastic non-vacuity witness -/

section Witnesses

/-- **Concrete 2D heteroscedastic non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)` with
distinct means $\mu_1 = (1, 1)$, $\mu_2 = (0, 0)$ and unequal diagonal covariances
$\Sigma_1 = \mathrm{diag}(1, 2)$ and $\Sigma_2 = \mathrm{diag}(2, 1)$, the order-$1/2$ Amari
$\delta$-information separation satisfies $D^{(1/2)}(P \Vert P) = 0$ and
$0 < D^{(1/2)}(P \Vert Q) = 4 \bigl(1 - \tfrac{2\sqrt{2}}{3} e^{-1/6}\bigr) < 4$. -/
private theorem deltaDiv_multivariateGaussian_fin2_witness :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let μ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let μ₂ : EuclideanSpace ℝ (Fin 2) := 0
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian μ₁ S₁
    let Q : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian μ₂ S₂
    deltaDiv (1 / 2) P P = 0 ∧
      deltaDiv (1 / 2) P Q = 4 * (1 - 2 * √2 / 3 * Real.exp (-1 / 6)) ∧
      0 < deltaDiv (1 / 2) P Q ∧
      deltaDiv (1 / 2) P Q < 4 := by
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let μ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let μ₂ : EuclideanSpace ℝ (Fin 2) := 0
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian μ₁ S₁
  let Q : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian μ₂ S₂
  have hS₁ : S₁.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS₂ : S₂.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdet₁ : S₁.det = 2 := by simp [S₁]
  have hdet₂ : S₂.det = 2 := by simp [S₂]
  have hSmix : gaussianMixtureCov (1 / 2) S₁ S₂ = Matrix.diagonal ![(3 / 2 : ℝ), 3 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gaussianMixtureCov, S₁, S₂] <;> norm_num
  have hdet_mix : (gaussianMixtureCov (1 / 2) S₁ S₂).det = 9 / 4 := by
    rw [hSmix, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hsqrt_mix : Real.sqrt (gaussianMixtureCov (1 / 2) S₁ S₂).det = 3 / 2 := by
    rw [hdet_mix, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinv_mix :
      (gaussianMixtureCov (1 / 2) S₁ S₂)⁻¹ = Matrix.diagonal ![(2 / 3 : ℝ), 2 / 3] := by
    rw [hSmix]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hquad :
      ⟪μ₁ - μ₂, (gaussianMixtureCov (1 / 2) S₁ S₂)⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ = 4 / 3 := by
    rw [hinv_mix]
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, μ₁, μ₂]
    norm_num
  have hover : gaussianOverlapCoeff (1 / 2) μ₁ μ₂ S₁ S₂ =
      2 * √2 / 3 * Real.exp (-1 / 6) := by
    have hpow : S₁.det ^ ((1 - (1 / 2 : ℝ)) / 2) * S₂.det ^ ((1 / 2 : ℝ) / 2) = √2 := by
      rw [hdet₁, hdet₂, ← Real.rpow_add (by norm_num),
        show (1 - (1 / 2 : ℝ)) / 2 + (1 / 2 : ℝ) / 2 = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    rw [gaussianOverlapCoeff_def, hpow, hsqrt_mix, hquad,
      show -(1 / 2 : ℝ) * (1 / 2) * (1 - 1 / 2) * (4 / 3) = -1 / 6 by norm_num]
    ring
  have hval : deltaDiv (1 / 2) P Q = 4 * (1 - 2 * √2 / 3 * Real.exp (-1 / 6)) := by
    change deltaDiv (1 / 2) (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) = _
    rw [deltaDiv_half_multivariateGaussian_of_posDef μ₁ μ₂ hS₁ hS₂, hover]
  have hlt2 : √2 < 3 / 2 := by
    refine (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)).trans_eq ?_
    exact Real.sqrt_sq (by norm_num)
  have hexp_lt : Real.exp (-1 / 6 : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hprod_lt : 2 * √2 / 3 * Real.exp (-1 / 6) < 1 := by
    have h2 : 0 < 2 * √2 / 3 := by positivity
    nlinarith
  have hpos : 0 < deltaDiv (1 / 2) P Q := by rw [hval]; linarith
  have hlt4 : deltaDiv (1 / 2) P Q < 4 := by
    have hprod_pos : 0 < 2 * √2 / 3 * Real.exp (-1 / 6) := by positivity
    rw [hval]
    linarith
  exact ⟨deltaDiv_self (by norm_num) P, hval, hpos, hlt4⟩

end Witnesses

end PaperLib.InformationTheory
