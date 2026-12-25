/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.MultivariateT.PDF
public import TauCeti.Probability.Distributions.Wishart.Inverse.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Normal--Inverse-Wishart Distribution, Equivariance, Conjugacy, and Student-$t$ Marginalization

Textbook theory of the conjugate Normal--Inverse-Wishart (NIW) model on `EuclideanSpace ℝ (Fin p)`
and the positive-definite cone inside `selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)`:
sample scatter matrices, normalization of `TauCeti.Probability.inverseWishartPDFReal`, the
conditional Gaussian Markov kernel (`normalInverseWishartGaussianKernel`), the joint NIW density
and measure (`niwPDFReal`, `niwPDF`, `niwMeasure`), Radon--Nikodym density presentation, marginal
covariance and regular conditional laws, invertible affine-congruence and permutation equivariance,
NIW posterior hyperparameter updates (`niwUpdateKappa`, `niwUpdateNu`, `niwUpdateMean`,
`niwUpdateScale`), exact batch NIW--Gaussian conjugacy with closed-form marginal likelihood
(`niwMarginalLikelihoodReal`), and multivariate Student-$t$ predictive marginalization
(`bind_niwMeasure_multivariateGaussian`).

## Main definitions

* `ProbabilityTheory.scatterMatrix`: centered sample scatter matrix.
* `ProbabilityTheory.normalInverseWishartGaussianKernel`: conditional Gaussian Markov kernel
  $\Sigma \mapsto \mathcal{N}(\mu_0, \kappa_0^{-1}\Sigma)$.
* `ProbabilityTheory.niwPDFReal`, `ProbabilityTheory.niwPDF`, `ProbabilityTheory.niwMeasure`:
  joint NIW densities and probability measure.
* `ProbabilityTheory.niwUpdateKappa`, `ProbabilityTheory.niwUpdateNu`,
  `ProbabilityTheory.niwUpdateMean`, `ProbabilityTheory.niwUpdateScale`,
  `ProbabilityTheory.niwMarginalLikelihoodReal`: closed-form NIW conjugate updates and batch
  marginal likelihood.

## Main results

* `ProbabilityTheory.posSemidef_scatterMatrix`, `ProbabilityTheory.trace_mul_scatterMatrix`,
  `ProbabilityTheory.sum_mahalanobis_eq_trace_scatterMatrix`: centered sample scatter matrix and
  exact trace--Mahalanobis decomposition.
* `ProbabilityTheory.integral_inverseWishartPDFReal_eq_one`,
  `ProbabilityTheory.integrable_inverseWishartPDFReal`,
  `ProbabilityTheory.integral_unnormalized_inverseWishartPDFReal`: integration of the
  Inverse-Wishart density and its unnormalized kernel against `TauCeti.symmetricLebesgue`.
* `ProbabilityTheory.niwMeasure_eq_map_swap_compProd`,
  `ProbabilityTheory.isProbabilityMeasure_niwMeasure`,
  `ProbabilityTheory.niwMeasure_eq_withDensity`, `ProbabilityTheory.integral_niwPDFReal_eq_one`,
  `ProbabilityTheory.hasPDF_of_hasLaw_niwMeasure`, `ProbabilityTheory.rnDeriv_niwMeasure`:
  composition-product presentation, normalization, and Radon--Nikodym density.
* `ProbabilityTheory.map_snd_niwMeasure`, `ProbabilityTheory.condDistrib_fst_snd_niwMeasure`,
  `ProbabilityTheory.map_affine_niwMeasure`, `ProbabilityTheory.map_perm_niwMeasure`: marginal
  inverse-Wishart law, regular conditional Gaussian law of $\mu$ given $\Sigma$, and invertible
  affine-congruence and permutation equivariance.
* `ProbabilityTheory.niwPDFReal_mul_prod_gaussianPDFReal`,
  `ProbabilityTheory.integral_niwPDFReal_mul_prod_gaussianPDFReal`,
  `ProbabilityTheory.integral_niwMeasure_prod_gaussianPDFReal`: exact batch NIW--Gaussian
  conjugacy and marginal likelihood.
* `ProbabilityTheory.multivariateGamma_div_multivariateGamma_add_half`,
  `ProbabilityTheory.niwMarginalLikelihoodReal_unique`,
  `ProbabilityTheory.integral_niwMeasure_multivariateGaussianPDFReal`,
  `ProbabilityTheory.bind_niwMeasure_multivariateGaussian`: single-observation predictive
  reduction to the multivariate Student-$t$ distribution.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, and D. B. Rubin, *Bayesian Data Analysis*, Chapman &
  Hall/CRC, 1995 (DOI `10.1201/9780429258411`).
* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, John Wiley & Sons, 2003
  (ISBN `978-0-471-36091-9`).
* C. P. Robert, *The Bayesian Choice*, Springer, 1994 (DOI `10.1007/978-1-4757-4314-2`).
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021
  (DOI `10.1007/978-3-030-61871-1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
* Rasmus Rask Kragh Jørgensen, Anne Krogh Nøhr, Jan Reiter Sørensen, Martin Bøgsted, Heidi
  Søgaard Christensen, *A normal-inverse-Wishart (NIW) Bayesian synthesizer for multivariate
  normal data with application to polygenic risk scores*, arXiv:2609.01656 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology Matrix

namespace ProbabilityTheory

/-! ### Scatter matrices and quadratic decompositions -/

section ScatterMatrix

variable {ι κ : Type*} [Fintype ι]

/-- Centered within-sample scatter matrix
$\sum_{i} (x_i - \bar{x})(x_i - \bar{x})^\top$ in `Matrix κ κ ℝ`. -/
noncomputable def scatterMatrix (x : ι → EuclideanSpace ℝ κ) : Matrix κ κ ℝ :=
  ∑ i : ι, Matrix.vecMulVec (x i - finiteMean ℝ x).ofLp (x i - finiteMean ℝ x).ofLp

/-- Defining formula for `ProbabilityTheory.scatterMatrix`. -/
theorem scatterMatrix_def (x : ι → EuclideanSpace ℝ κ) :
    scatterMatrix x =
      ∑ i : ι, Matrix.vecMulVec (x i - finiteMean ℝ x).ofLp (x i - finiteMean ℝ x).ofLp := by
  rfl

/-- `ProbabilityTheory.scatterMatrix` vanishes on an empty index type. -/
theorem scatterMatrix_of_isEmpty [IsEmpty ι] (x : ι → EuclideanSpace ℝ κ) :
    scatterMatrix x = 0 := by
  simp [scatterMatrix_def]

/-- `ProbabilityTheory.scatterMatrix` is symmetric. -/
theorem scatterMatrix_isSymm (x : ι → EuclideanSpace ℝ κ) :
    (scatterMatrix x).IsSymm := by
  rw [scatterMatrix_def, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_vecMulVec]

/-- `ProbabilityTheory.scatterMatrix` is positive semidefinite. -/
theorem posSemidef_scatterMatrix (x : ι → EuclideanSpace ℝ κ) :
    (scatterMatrix x).PosSemidef := by
  rw [scatterMatrix_def]
  refine Finset.sum_induction _ (fun M : Matrix κ κ ℝ ↦ M.PosSemidef)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun i _ ↦ ?_
  simpa using Matrix.posSemidef_vecMulVec_self_star (x i - finiteMean ℝ x).ofLp

private lemma trace_mul_vecMulVec [Fintype κ] (A : Matrix κ κ ℝ) (u v : κ → ℝ) :
    Matrix.trace (A * Matrix.vecMulVec u v) = v ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma toEuclideanLin_apply_ofLp [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (v : EuclideanSpace ℝ κ) :
    (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  ext i
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply]
  simp [Pi.single_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma inner_toEuclideanLin_eq_trace [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (v : EuclideanSpace ℝ κ) :
    ⟪v, A.toEuclideanLin v⟫ = Matrix.trace (A * Matrix.vecMulVec v.ofLp v.ofLp) := by
  rw [trace_mul_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_apply_ofLp]
  simp [dotProduct, mul_comm]

private lemma inner_toEuclideanLin_symm [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ κ) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    toEuclideanLin_apply_ofLp, toEuclideanLin_apply_ofLp]
  simp only [star_trivial]
  rw [dotProduct_comm (A *ᵥ v.ofLp) u.ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hA.eq]

/-- Trace of `A * scatterMatrix x` as the sum of centered quadratic forms
`⟪x i - xbar, A.toEuclideanLin (x i - xbar)⟫`. -/
theorem trace_mul_scatterMatrix [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (x : ι → EuclideanSpace ℝ κ) :
    Matrix.trace (A * scatterMatrix x) =
      ∑ i : ι, ⟪x i - finiteMean ℝ x, A.toEuclideanLin (x i - finiteMean ℝ x)⟫ := by
  rw [scatterMatrix_def, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (inner_toEuclideanLin_eq_trace A (x i - finiteMean ℝ x)).symm

/-- Centered Mahalanobis sum decomposition:
$\sum_i \langle x_i - m, A(x_i - m) \rangle = \mathrm{tr}(A S_x) +
n \langle \bar{x} - m, A(\bar{x} - m) \rangle$, valid for any matrix `A`. -/
theorem sum_mahalanobis_eq_trace_scatterMatrix [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (x : ι → EuclideanSpace ℝ κ) (m : EuclideanSpace ℝ κ) :
    ∑ i : ι, ⟪x i - m, A.toEuclideanLin (x i - m)⟫ =
      Matrix.trace (A * scatterMatrix x) +
        (Fintype.card ι : ℝ) *
          ⟪finiteMean ℝ x - m, A.toEuclideanLin (finiteMean ℝ x - m)⟫ := by
  set xbar : EuclideanSpace ℝ κ := finiteMean ℝ x
  set δ : EuclideanSpace ℝ κ := xbar - m
  have hsum0 : ∑ i : ι, (x i - xbar) = 0 := sum_sub_finiteMean (R := ℝ) x
  have hcross1 : ∑ i : ι, ⟪x i - xbar, A.toEuclideanLin δ⟫ = 0 := by
    rw [← sum_inner, hsum0, inner_zero_left]
  have hcross2 : ∑ i : ι, ⟪δ, A.toEuclideanLin (x i - xbar)⟫ = 0 := by
    rw [← inner_sum, ← map_sum, hsum0, map_zero, inner_zero_right]
  calc ∑ i : ι, ⟪x i - m, A.toEuclideanLin (x i - m)⟫
      = ∑ i : ι, ⟪(x i - xbar) + δ, A.toEuclideanLin ((x i - xbar) + δ)⟫ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show x i - m = (x i - xbar) + δ by simp only [δ]; abel]
    _ = ∑ i : ι, (⟪x i - xbar, A.toEuclideanLin (x i - xbar)⟫ +
          ⟪x i - xbar, A.toEuclideanLin δ⟫ + ⟪δ, A.toEuclideanLin (x i - xbar)⟫ +
          ⟪δ, A.toEuclideanLin δ⟫) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_add, inner_add_left, inner_add_right, inner_add_right]
        ring
    _ = (∑ i : ι, ⟪x i - xbar, A.toEuclideanLin (x i - xbar)⟫) +
          (∑ i : ι, ⟪x i - xbar, A.toEuclideanLin δ⟫) +
          (∑ i : ι, ⟪δ, A.toEuclideanLin (x i - xbar)⟫) +
          ∑ _i : ι, ⟪δ, A.toEuclideanLin δ⟫ := by
        simp only [Finset.sum_add_distrib]
    _ = Matrix.trace (A * scatterMatrix x) +
          (Fintype.card ι : ℝ) * ⟪δ, A.toEuclideanLin δ⟫ := by
        rw [← trace_mul_scatterMatrix A x, hcross1, hcross2, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, add_zero, add_zero]

end ScatterMatrix

/-! ### Normalization of the Inverse-Wishart density -/

section InverseWishartIntegral

/-- The real-valued Inverse-Wishart density integrates to `1` against
`TauCeti.symmetricLebesgue p` for positive-definite scale `Λ` and `(p : ℝ) - 1 < ν`. -/
theorem integral_inverseWishartPDFReal_eq_one {p : ℕ} {ν : ℝ} {Λ : Matrix (Fin p) (Fin p) ℝ}
    (hΛ : Λ.PosDef) (hν : (p : ℝ) - 1 < ν) :
    ∫ S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        inverseWishartPDFReal ν Λ S ∂(symmetricLebesgue p) = 1 := by
  have : IsProbabilityMeasure (inverseWishartMeasure ν Λ) :=
    isProbabilityMeasure_inverseWishartMeasure hΛ hν
  have hlint : ∫⁻ S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      inverseWishartPDF ν Λ S ∂(symmetricLebesgue p) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← inverseWishartMeasure_of_posDef hΛ hν, measure_univ]
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall (inverseWishartPDFReal_nonneg hΛ hν))
    (measurable_inverseWishartPDFReal ν Λ).aestronglyMeasurable]
  simp_rw [← inverseWishartPDF_def]
  rw [hlint, ENNReal.toReal_one]

/-- Integrability of `inverseWishartPDFReal ν Λ` against `symmetricLebesgue p` for
positive-definite `Λ` and `(p : ℝ) - 1 < ν`. -/
theorem integrable_inverseWishartPDFReal {p : ℕ} {ν : ℝ} {Λ : Matrix (Fin p) (Fin p) ℝ}
    (hΛ : Λ.PosDef) (hν : (p : ℝ) - 1 < ν) :
    Integrable (inverseWishartPDFReal ν Λ) (symmetricLebesgue p) :=
  Integrable.of_integral_ne_zero
    (by rw [integral_inverseWishartPDFReal_eq_one hΛ hν]; exact one_ne_zero)

/-- Unnormalized Inverse-Wishart kernel over the positive-definite symmetric cone integrates to
`2 ^ (ν * p / 2) * multivariateGamma p (ν / 2) / Λ.det ^ (ν / 2)`. -/
theorem integral_unnormalized_inverseWishartPDFReal {p : ℕ} {ν : ℝ}
    {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef) (hν : (p : ℝ) - 1 < ν) :
    ∫ S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        ({B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
            (B : Matrix (Fin p) (Fin p) ℝ).PosDef}).indicator
          (fun B ↦ (B : Matrix (Fin p) (Fin p) ℝ).det ^ (-((ν + (p : ℝ) + 1) / 2)) *
            Real.exp (-Matrix.trace (Λ * (B : Matrix (Fin p) (Fin p) ℝ)⁻¹) / 2)) S
        ∂(symmetricLebesgue p) =
      (2 : ℝ) ^ (ν * (p : ℝ) / 2) * multivariateGamma p (ν / 2) / Λ.det ^ (ν / 2) := by
  set C : ℝ := (2 : ℝ) ^ (ν * (p : ℝ) / 2) * multivariateGamma p (ν / 2) / Λ.det ^ (ν / 2)
  have hdet_pos : 0 < Λ.det ^ (ν / 2) := Real.rpow_pos_of_pos hΛ.det_pos _
  have hgam_pos : 0 < multivariateGamma p (ν / 2) := multivariateGamma_pos (by linarith)
  have h2_pos : 0 < (2 : ℝ) ^ (ν * (p : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
  have h_eq :
      ({B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
          (B : Matrix (Fin p) (Fin p) ℝ).PosDef}).indicator
        (fun B ↦ (B : Matrix (Fin p) (Fin p) ℝ).det ^ (-((ν + (p : ℝ) + 1) / 2)) *
          Real.exp (-Matrix.trace (Λ * (B : Matrix (Fin p) (Fin p) ℝ)⁻¹) / 2)) =
        fun S ↦ C * inverseWishartPDFReal ν Λ S := by
    funext S
    by_cases hS : (S : Matrix (Fin p) (Fin p) ℝ).PosDef
    · rw [Set.indicator_of_mem (by exact hS), inverseWishartPDFReal_of_posDef ν Λ hS]
      simp only [C]
      field_simp [hdet_pos.ne', hgam_pos.ne', h2_pos.ne']
    · rw [Set.indicator_of_notMem (by exact hS), inverseWishartPDFReal_of_not_posDef ν Λ hS,
        mul_zero]
  rw [h_eq, integral_const_mul, integral_inverseWishartPDFReal_eq_one hΛ hν, mul_one]

end InverseWishartIntegral

/-! ### Normal--Inverse-Wishart density and probability measure -/

section NIWMeasure

variable {p : ℕ}

/-- Joint Normal--Inverse-Wishart real-valued density on
`EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)`:
$p(\mu, \Sigma \mid \mu_0, \kappa_0, \nu_0, \Lambda_0) =
p_{\mathcal{IW}}(\Sigma; \Lambda_0, \nu_0)\, p_{\mathcal{N}}(\mu; \mu_0, \kappa_0^{-1} \Sigma)$. -/
noncomputable def niwPDFReal (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ ν₀ : ℝ)
    (Λ₀ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) : ℝ :=
  inverseWishartPDFReal ν₀ Λ₀ θ.2 *
    multivariateGaussianPDFReal μ₀ (κ₀⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ)) θ.1

/-- Defining formula for `ProbabilityTheory.niwPDFReal`. -/
theorem niwPDFReal_def (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ ν₀ : ℝ)
    (Λ₀ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    niwPDFReal μ₀ κ₀ ν₀ Λ₀ θ =
      inverseWishartPDFReal ν₀ Λ₀ θ.2 *
        multivariateGaussianPDFReal μ₀ (κ₀⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ)) θ.1 := by
  rfl

/-- `ℝ≥0∞`-valued Normal--Inverse-Wishart density lifting `ProbabilityTheory.niwPDFReal`. -/
noncomputable def niwPDF (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ ν₀ : ℝ)
    (Λ₀ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (niwPDFReal μ₀ κ₀ ν₀ Λ₀ θ)

/-- Defining formula for `ProbabilityTheory.niwPDF`. -/
theorem niwPDF_def (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ ν₀ : ℝ) (Λ₀ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    niwPDF μ₀ κ₀ ν₀ Λ₀ θ = ENNReal.ofReal (niwPDFReal μ₀ κ₀ ν₀ Λ₀ θ) := by
  rfl

/-- Explicit closed-form formula for `ProbabilityTheory.niwPDFReal` on the positive-definite
cone when `0 < κ₀`. -/
@[simp]
theorem niwPDFReal_of_posDef (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (ν₀ : ℝ)
    (Λ₀ : Matrix (Fin p) (Fin p) ℝ)
    {θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hS : (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    niwPDFReal μ₀ κ₀ ν₀ Λ₀ θ =
      (2 * π) ^ (-(p : ℝ) / 2) * κ₀ ^ ((p : ℝ) / 2) * Λ₀.det ^ (ν₀ / 2) /
          ((2 : ℝ) ^ (ν₀ * (p : ℝ) / 2) * multivariateGamma p (ν₀ / 2)) *
        (θ.2 : Matrix (Fin p) (Fin p) ℝ).det ^ (-((ν₀ + (p : ℝ) + 2) / 2)) *
        Real.exp (-(Matrix.trace (Λ₀ * (θ.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹) +
          κ₀ * ⟪θ.1 - μ₀,
            (θ.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (θ.1 - μ₀)⟫) / 2) := by
  set S : Matrix (Fin p) (Fin p) ℝ := (θ.2 : Matrix (Fin p) (Fin p) ℝ)
  have hSdet : 0 < S.det := hS.det_pos
  have hinv : (κ₀⁻¹ • S)⁻¹ = κ₀ • S⁻¹ := by
    simpa [Units.smul_def] using
      Matrix.inv_smul' S (Units.mk0 κ₀⁻¹ (inv_ne_zero hκ₀.ne')) hSdet.ne'.isUnit
  have hdet : (κ₀⁻¹ • S).det ^ (-(1 : ℝ) / 2) =
      κ₀ ^ ((p : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    rw [Matrix.det_smul, Fintype.card_fin, Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hκ₀.le) _)
      hSdet.le, inv_pow, Real.inv_rpow (pow_nonneg hκ₀.le _),
      ← Real.rpow_natCast κ₀ p, ← Real.rpow_mul hκ₀.le, ← Real.rpow_neg hκ₀.le]
    congr 2; ring
  have hSpow : S.det ^ (-((ν₀ + (p : ℝ) + 1) / 2)) * S.det ^ (-(1 : ℝ) / 2) =
      S.det ^ (-((ν₀ + (p : ℝ) + 2) / 2)) := by
    rw [← Real.rpow_add hSdet]; congr 1; ring
  have hq : ⟪θ.1 - μ₀, (κ₀⁻¹ • S)⁻¹.toEuclideanLin (θ.1 - μ₀)⟫ =
      κ₀ * ⟪θ.1 - μ₀, S⁻¹.toEuclideanLin (θ.1 - μ₀)⟫ := by
    rw [hinv, map_smul, LinearMap.smul_apply, inner_smul_right]
  calc niwPDFReal μ₀ κ₀ ν₀ Λ₀ θ
      = inverseWishartPDFReal ν₀ Λ₀ θ.2 * multivariateGaussianPDFReal μ₀ (κ₀⁻¹ • S) θ.1 :=
        niwPDFReal_def μ₀ κ₀ ν₀ Λ₀ θ
    _ = (Λ₀.det ^ (ν₀ / 2) * S.det ^ (-((ν₀ + (p : ℝ) + 1) / 2)) *
            Real.exp (-Matrix.trace (Λ₀ * S⁻¹) / 2) /
          ((2 : ℝ) ^ (ν₀ * (p : ℝ) / 2) * multivariateGamma p (ν₀ / 2))) *
          ((2 * π) ^ (-(p : ℝ) / 2) * (κ₀ ^ ((p : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
            Real.exp (-(κ₀ * ⟪θ.1 - μ₀, S⁻¹.toEuclideanLin (θ.1 - μ₀)⟫) / 2)) := by
        rw [inverseWishartPDFReal_of_posDef ν₀ Λ₀ hS, multivariateGaussianPDFReal_def]
        simp only [Fintype.card_fin]
        rw [hdet, hq]
    _ = ((2 * π) ^ (-(p : ℝ) / 2) * κ₀ ^ ((p : ℝ) / 2) * Λ₀.det ^ (ν₀ / 2) /
            ((2 : ℝ) ^ (ν₀ * (p : ℝ) / 2) * multivariateGamma p (ν₀ / 2))) *
          (S.det ^ (-((ν₀ + (p : ℝ) + 1) / 2)) * S.det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-Matrix.trace (Λ₀ * S⁻¹) / 2) *
            Real.exp (-(κ₀ * ⟪θ.1 - μ₀, S⁻¹.toEuclideanLin (θ.1 - μ₀)⟫) / 2)) := by ring
    _ = _ := by
        rw [hSpow, ← Real.exp_add,
          show -Matrix.trace (Λ₀ * S⁻¹) / 2 +
              -(κ₀ * ⟪θ.1 - μ₀, S⁻¹.toEuclideanLin (θ.1 - μ₀)⟫) / 2 =
            -(Matrix.trace (Λ₀ * S⁻¹) +
              κ₀ * ⟪θ.1 - μ₀, S⁻¹.toEuclideanLin (θ.1 - μ₀)⟫) / 2 by ring]

/-- Off the positive-definite cone, `ProbabilityTheory.niwPDFReal` vanishes. -/
@[simp]
theorem niwPDFReal_of_not_posDef (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ ν₀ : ℝ)
    (Λ₀ : Matrix (Fin p) (Fin p) ℝ)
    {θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hS : ¬ (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    niwPDFReal μ₀ κ₀ ν₀ Λ₀ θ = 0 := by
  rw [niwPDFReal_def, inverseWishartPDFReal_of_not_posDef ν₀ Λ₀ hS, zero_mul]

/-- Nonnegativity of `ProbabilityTheory.niwPDFReal` for positive-definite scale `Λ₀` and
`(p : ℝ) - 1 < ν₀`. -/
theorem niwPDFReal_nonneg (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ : ℝ) {ν₀ : ℝ}
    {Λ₀ : Matrix (Fin p) (Fin p) ℝ} (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    0 ≤ niwPDFReal μ₀ κ₀ ν₀ Λ₀ θ :=
  mul_nonneg (inverseWishartPDFReal_nonneg hΛ₀ hν₀ θ.2)
    (multivariateGaussianPDFReal_nonneg μ₀ _ θ.1)

/-- Positivity characterization of `ProbabilityTheory.niwPDFReal`: positive precisely on the
positive-definite cone when `0 < κ₀`, `(p : ℝ) - 1 < ν₀`, and `Λ₀.PosDef`. -/
theorem niwPDFReal_pos_iff (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ ν₀ : ℝ} (hκ₀ : 0 < κ₀)
    {Λ₀ : Matrix (Fin p) (Fin p) ℝ} (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀)
    {θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)} :
    0 < niwPDFReal μ₀ κ₀ ν₀ Λ₀ θ ↔ (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef := by
  refine ⟨fun h ↦ ?_, fun hS ↦ ?_⟩
  · by_contra hS
    rw [niwPDFReal_of_not_posDef μ₀ κ₀ ν₀ Λ₀ hS] at h
    exact lt_irrefl 0 h
  · rw [niwPDFReal_def]
    refine mul_pos ((inverseWishartPDFReal_pos_iff hΛ₀ hν₀).mpr hS) ?_
    exact multivariateGaussianPDFReal_pos (hS.smul (inv_pos.mpr hκ₀)).det_pos μ₀ θ.1

private lemma measurable_matrix_inv (p : ℕ) :
    Measurable fun M : Matrix (Fin p) (Fin p) ℝ ↦ M⁻¹ := by
  have hmeq : (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M⁻¹) =
      fun M ↦ M.det⁻¹ • M.adjugate := by
    funext M
    change Ring.inverse M.det • M.adjugate = M.det⁻¹ • M.adjugate
    rw [Ring.inverse_eq_inv']
  rw [hmeq]
  exact (Continuous.matrix_det continuous_id).measurable.inv.smul
    continuous_id.matrix_adjugate.measurable

private lemma continuous_toEuclideanLin_apply (p : ℕ) :
    Continuous fun q : Matrix (Fin p) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) ↦
      q.1.toEuclideanLin q.2 := by
  have hco : (fun q : Matrix (Fin p) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) ↦
      q.1.toEuclideanLin q.2) =
      fun q ↦ WithLp.toLp 2 (q.1 *ᵥ q.2.ofLp) := by
    funext r
    ext i
    rw [toEuclideanLin_apply_ofLp]
  rw [hco]
  fun_prop

/-- Measurability of `ProbabilityTheory.niwPDFReal`. -/
@[fun_prop]
theorem measurable_niwPDFReal (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ ν₀ : ℝ)
    (Λ₀ : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (niwPDFReal μ₀ κ₀ ν₀ Λ₀) := by
  have hdef : niwPDFReal μ₀ κ₀ ν₀ Λ₀ = fun θ ↦ inverseWishartPDFReal ν₀ Λ₀ θ.2 *
      multivariateGaussianPDFReal μ₀ (κ₀⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ)) θ.1 := rfl
  rw [hdef]
  refine ((measurable_inverseWishartPDFReal ν₀ Λ₀).comp measurable_snd).mul ?_
  have hS : Measurable fun θ :
      EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      κ₀⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ) :=
    (measurable_subtypeVal.comp measurable_snd).const_smul κ₀⁻¹
  have hSdet : Measurable fun θ :
      EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (κ₀⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ)).det :=
    (Continuous.matrix_det continuous_id).measurable.comp hS
  have hSinv : Measurable fun θ :
      EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (κ₀⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹ :=
    (measurable_matrix_inv p).comp hS
  have hquad : Measurable fun θ :
      EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ⟪θ.1 - μ₀, (κ₀⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin (θ.1 - μ₀)⟫ :=
    continuous_inner.measurable.comp ((measurable_fst.sub measurable_const).prodMk
      ((continuous_toEuclideanLin_apply p).measurable.comp
        (hSinv.prodMk (measurable_fst.sub measurable_const))))
  have hgauss : (fun θ :
      EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      multivariateGaussianPDFReal μ₀ (κ₀⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ)) θ.1) =
      fun θ ↦ (2 * π) ^ (-(Fintype.card (Fin p) : ℝ) / 2) *
        (κ₀⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ)).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪θ.1 - μ₀,
          (κ₀⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin (θ.1 - μ₀)⟫ / 2) := by
    funext θ
    rw [multivariateGaussianPDFReal_def]
  rw [hgauss]
  fun_prop

/-- Measurability of `ProbabilityTheory.niwPDF`. -/
@[fun_prop]
theorem measurable_niwPDF (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ ν₀ : ℝ)
    (Λ₀ : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (niwPDF μ₀ κ₀ ν₀ Λ₀) := by
  have hdef : niwPDF μ₀ κ₀ ν₀ Λ₀ = fun θ ↦ ENNReal.ofReal (niwPDFReal μ₀ κ₀ ν₀ Λ₀ θ) := rfl
  rw [hdef]
  exact (measurable_niwPDFReal μ₀ κ₀ ν₀ Λ₀).ennreal_ofReal

/-- The conditional Gaussian Markov kernel $S \mapsto \mathcal{N}(\mu_0, \tau^{-1} S)$
of the Normal--Inverse-Wishart hierarchy on `EuclideanSpace ℝ (Fin p)`. -/
@[expose]
noncomputable def normalInverseWishartGaussianKernel (μ₀ : EuclideanSpace ℝ (Fin p)) (τ : ℝ) :
    Kernel (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) (EuclideanSpace ℝ (Fin p)) where
  toFun S := multivariateGaussian μ₀ (τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ))
  measurable' :=
    measurable_multivariateGaussian.comp
      (measurable_const.prodMk (measurable_subtypeVal.const_smul τ⁻¹))

/-- Definitional unfolding for `ProbabilityTheory.normalInverseWishartGaussianKernel`. -/
theorem normalInverseWishartGaussianKernel_def (μ₀ : EuclideanSpace ℝ (Fin p)) (τ : ℝ) :
    normalInverseWishartGaussianKernel μ₀ τ =
      ⟨fun S ↦ multivariateGaussian μ₀ (τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ)),
        measurable_multivariateGaussian.comp
          (measurable_const.prodMk (measurable_subtypeVal.const_smul τ⁻¹))⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.normalInverseWishartGaussianKernel`. -/
@[simp, grind =]
theorem normalInverseWishartGaussianKernel_apply (μ₀ : EuclideanSpace ℝ (Fin p)) (τ : ℝ)
    (S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    normalInverseWishartGaussianKernel μ₀ τ S =
      multivariateGaussian μ₀ (τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ)) := rfl

/-- For every location `μ₀` and precision factor `τ`,
`normalInverseWishartGaussianKernel μ₀ τ` is a Markov kernel. -/
instance instIsMarkovKernelNormalInverseWishartGaussianKernel (μ₀ : EuclideanSpace ℝ (Fin p))
    (τ : ℝ) : IsMarkovKernel (normalInverseWishartGaussianKernel μ₀ τ) where
  isProbabilityMeasure S := by
    rw [normalInverseWishartGaussianKernel_apply]
    infer_instance

/-- The joint Normal--Inverse-Wishart probability measure on
`EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)` defined as the
Markov kernel composition of `S ~ inverseWishartMeasure ν₀ Λ₀` and
`μ | S ~ multivariateGaussian μ₀ (κ₀⁻¹ • S)`. -/
noncomputable def niwMeasure (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ ν₀ : ℝ)
    (Λ₀ : Matrix (Fin p) (Fin p) ℝ) :
    Measure (EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
  (inverseWishartMeasure ν₀ Λ₀).bind fun S ↦
    (multivariateGaussian μ₀ (κ₀⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ))).map (·, S)

/-- Defining formula for `ProbabilityTheory.niwMeasure`. -/
theorem niwMeasure_def (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ ν₀ : ℝ) (Λ₀ : Matrix (Fin p) (Fin p) ℝ) :
    niwMeasure μ₀ κ₀ ν₀ Λ₀ =
      (inverseWishartMeasure ν₀ Λ₀).bind fun S ↦
        (multivariateGaussian μ₀ (κ₀⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ))).map (·, S) := by
  rfl

private lemma measurable_niwKernel (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ : ℝ) :
    Measurable fun S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (multivariateGaussian μ₀ (κ₀⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ))).map (·, S) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hmap : (fun S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((multivariateGaussian μ₀ (κ₀⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ))).map (·, S)) s) =
      fun S ↦ ∫⁻ μ, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (μ, S)
        ∂normalInverseWishartGaussianKernel μ₀ κ₀ S := by
    funext S
    have hmap_meas : Measurable (fun x : EuclideanSpace ℝ (Fin p) ↦ (x, S)) := by fun_prop
    rw [Measure.map_apply hmap_meas hs, ← lintegral_indicator_one (hs.preimage hmap_meas)]
    rfl
  rw [hmap]
  exact Measurable.lintegral_kernel_prod_right' (κ := normalInverseWishartGaussianKernel μ₀ κ₀)
    ((measurable_const.indicator hs).comp (measurable_snd.prodMk measurable_fst))

private lemma isFiniteMeasure_inverseWishartMeasure (p : ℕ) (m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) :
    IsFiniteMeasure (inverseWishartMeasure m Λ) := by
  by_cases hp : (p : ℝ) - 1 < m ∧ Λ.PosDef
  · have := isProbabilityMeasure_inverseWishartMeasure hp.2 hp.1; infer_instance
  · rw [not_and_or] at hp
    rcases hp with hm | hΛ
    · rw [inverseWishartMeasure_of_le Λ (not_lt.mp hm)]; infer_instance
    · rw [inverseWishartMeasure_of_not_posDef m hΛ]; infer_instance

/-- `ProbabilityTheory.niwMeasure` coincides with the coordinate-swapped composition-product of
`inverseWishartMeasure` and `normalInverseWishartGaussianKernel`. -/
theorem niwMeasure_eq_map_swap_compProd (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ ν₀ : ℝ)
    (Λ₀ : Matrix (Fin p) (Fin p) ℝ) :
    niwMeasure μ₀ κ₀ ν₀ Λ₀ =
      (inverseWishartMeasure ν₀ Λ₀ ⊗ₘ normalInverseWishartGaussianKernel μ₀ κ₀).map Prod.swap := by
  have := isFiniteMeasure_inverseWishartMeasure p ν₀ Λ₀
  ext A hA
  rw [niwMeasure_def, Measure.bind_apply hA (measurable_niwKernel μ₀ κ₀).aemeasurable,
    Measure.map_apply measurable_swap hA, Measure.compProd_apply (measurable_swap hA)]
  refine lintegral_congr fun S ↦ ?_
  rw [Measure.map_apply (by fun_prop) hA, normalInverseWishartGaussianKernel_apply]
  rfl

/-- When `Λ₀` is not positive definite, `ProbabilityTheory.niwMeasure` vanishes. -/
@[simp]
theorem niwMeasure_of_not_posDef (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ ν₀ : ℝ)
    {Λ₀ : Matrix (Fin p) (Fin p) ℝ} (hΛ₀ : ¬ Λ₀.PosDef) :
    niwMeasure μ₀ κ₀ ν₀ Λ₀ = 0 := by
  rw [niwMeasure_eq_map_swap_compProd, inverseWishartMeasure_of_not_posDef ν₀ hΛ₀,
    Measure.compProd_zero_left, Measure.map_zero]

/-- When `ν₀ ≤ (p : ℝ) - 1`, `ProbabilityTheory.niwMeasure` vanishes. -/
@[simp]
theorem niwMeasure_of_le (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ : ℝ) {ν₀ : ℝ}
    (Λ₀ : Matrix (Fin p) (Fin p) ℝ) (hν₀ : ν₀ ≤ (p : ℝ) - 1) :
    niwMeasure μ₀ κ₀ ν₀ Λ₀ = 0 := by
  rw [niwMeasure_eq_map_swap_compProd, inverseWishartMeasure_of_le Λ₀ hν₀,
    Measure.compProd_zero_left, Measure.map_zero]

/-- `ProbabilityTheory.niwMeasure` is a probability measure whenever `Λ₀` is positive definite
and `(p : ℝ) - 1 < ν₀`. -/
theorem isProbabilityMeasure_niwMeasure (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ : ℝ)
    {ν₀ : ℝ} {Λ₀ : Matrix (Fin p) (Fin p) ℝ} (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀) :
    IsProbabilityMeasure (niwMeasure μ₀ κ₀ ν₀ Λ₀) := by
  have : IsProbabilityMeasure (inverseWishartMeasure ν₀ Λ₀) :=
    isProbabilityMeasure_inverseWishartMeasure hΛ₀ hν₀
  rw [niwMeasure_eq_map_swap_compProd]
  infer_instance

/-- `ProbabilityTheory.niwMeasure` has density `ProbabilityTheory.niwPDF` against the product
measure `volume.prod (symmetricLebesgue p)`. -/
theorem niwMeasure_eq_withDensity (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ ν₀ : ℝ} (hκ₀ : 0 < κ₀)
    {Λ₀ : Matrix (Fin p) (Fin p) ℝ} (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀) :
    niwMeasure μ₀ κ₀ ν₀ Λ₀ =
      (volume.prod (symmetricLebesgue p)).withDensity (niwPDF μ₀ κ₀ ν₀ Λ₀) := by
  ext s hs
  rw [niwMeasure_def, Measure.bind_apply hs (measurable_niwKernel μ₀ κ₀).aemeasurable,
    withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ ((measurable_niwPDF μ₀ κ₀ ν₀ Λ₀).indicator hs).aemeasurable,
    lintegral_lintegral_swap, inverseWishartMeasure_of_posDef hΛ₀ hν₀,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_inverseWishartPDF ν₀ Λ₀).aemeasurable]
  · refine lintegral_congr fun S ↦ ?_
    rw [Pi.mul_apply]
    by_cases hS : (S : Matrix (Fin p) (Fin p) ℝ).PosDef
    · have hmap : Measurable (fun x : EuclideanSpace ℝ (Fin p) ↦ (x, S)) := by fun_prop
      have hs' : MeasurableSet ((fun x : EuclideanSpace ℝ (Fin p) ↦ (x, S)) ⁻¹' s) :=
        hs.preimage hmap
      rw [Measure.map_apply hmap hs,
        multivariateGaussian_eq_withDensity (hS.smul (inv_pos.mpr hκ₀)) μ₀,
        withDensity_apply _ hs', ← lintegral_indicator hs',
        ← lintegral_const_mul _ ((measurable_multivariateGaussianPDF _ _).indicator hs')]
      refine lintegral_congr fun μ ↦ ?_
      by_cases hμS : (μ, S) ∈ s
      · have hmem : μ ∈ (fun x : EuclideanSpace ℝ (Fin p) ↦ (x, S)) ⁻¹' s := hμS
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hμS, niwPDF_def,
          niwPDFReal_def, inverseWishartPDF_def, multivariateGaussianPDF_def,
          ENNReal.ofReal_mul (inverseWishartPDFReal_nonneg hΛ₀ hν₀ S)]
      · simp [hμS]
    · rw [inverseWishartPDF_of_not_posDef ν₀ Λ₀ hS, zero_mul]
      have h0 : ∀ μ, s.indicator (niwPDF μ₀ κ₀ ν₀ Λ₀) (μ, S) = 0 := fun μ ↦ by
        by_cases hμS : (μ, S) ∈ s
        · simp [hμS, niwPDF_def, niwPDFReal_of_not_posDef _ _ _ _ (θ := (μ, S)) hS]
        · simp [hμS]
      simp_rw [h0]
      simp
  · exact ((Measure.measurable_coe hs).comp (measurable_niwKernel μ₀ κ₀)).aemeasurable
  · exact ((measurable_niwPDF μ₀ κ₀ ν₀ Λ₀).indicator hs).aemeasurable

/-- The `ℝ≥0∞`-valued NIW density integrates to `1` against the product base measure
`(volume : Measure (EuclideanSpace ℝ (Fin p))).prod (symmetricLebesgue p)`. -/
theorem lintegral_niwPDF_eq_one (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ ν₀ : ℝ} (hκ₀ : 0 < κ₀)
    {Λ₀ : Matrix (Fin p) (Fin p) ℝ} (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀) :
    ∫⁻ θ, niwPDF μ₀ κ₀ ν₀ Λ₀ θ ∂(volume.prod (symmetricLebesgue p)) = 1 := by
  have : IsProbabilityMeasure (niwMeasure μ₀ κ₀ ν₀ Λ₀) :=
    isProbabilityMeasure_niwMeasure μ₀ κ₀ hΛ₀ hν₀
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← niwMeasure_eq_withDensity μ₀ hκ₀ hΛ₀ hν₀, measure_univ]

/-- The real-valued NIW density integrates to `1` against the product base measure
`volume.prod (symmetricLebesgue p)`. -/
theorem integral_niwPDFReal_eq_one (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ ν₀ : ℝ} (hκ₀ : 0 < κ₀)
    {Λ₀ : Matrix (Fin p) (Fin p) ℝ} (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀) :
    ∫ θ, niwPDFReal μ₀ κ₀ ν₀ Λ₀ θ ∂(volume.prod (symmetricLebesgue p)) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall (niwPDFReal_nonneg μ₀ κ₀ hΛ₀ hν₀))
    (measurable_niwPDFReal μ₀ κ₀ ν₀ Λ₀).aestronglyMeasurable]
  simp_rw [← niwPDF_def]
  rw [lintegral_niwPDF_eq_one μ₀ hκ₀ hΛ₀ hν₀, ENNReal.toReal_one]

/-- Integrability of `niwPDFReal μ₀ κ₀ ν₀ Λ₀` against `volume.prod (symmetricLebesgue p)`. -/
theorem integrable_niwPDFReal (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ ν₀ : ℝ} (hκ₀ : 0 < κ₀)
    {Λ₀ : Matrix (Fin p) (Fin p) ℝ} (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀) :
    Integrable (niwPDFReal μ₀ κ₀ ν₀ Λ₀) (volume.prod (symmetricLebesgue p)) :=
  Integrable.of_integral_ne_zero
    (by rw [integral_niwPDFReal_eq_one μ₀ hκ₀ hΛ₀ hν₀]; exact one_ne_zero)

/-- A random pair `(μ, S)` distributed according to `niwMeasure` on the valid hyperparameter domain
has a joint probability density against `volume.prod (symmetricLebesgue p)`. -/
theorem hasPDF_of_hasLaw_niwMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    {μ₀ : EuclideanSpace ℝ (Fin p)} {κ₀ ν₀ : ℝ} (hκ₀ : 0 < κ₀)
    {Λ₀ : Matrix (Fin p) (Fin p) ℝ} (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀)
    (hX : HasLaw X (niwMeasure μ₀ κ₀ ν₀ Λ₀) P) :
    HasPDF X P ((volume : Measure (EuclideanSpace ℝ (Fin p))).prod (symmetricLebesgue p)) :=
  HasLaw.hasPDF
    (by rwa [← niwMeasure_eq_withDensity μ₀ hκ₀ hΛ₀ hν₀])
    (measurable_niwPDF μ₀ κ₀ ν₀ Λ₀).aemeasurable

/-- The Radon--Nikodym derivative of `niwMeasure` against `volume.prod (symmetricLebesgue p)`
equals `niwPDF` almost everywhere. -/
theorem rnDeriv_niwMeasure (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ ν₀ : ℝ} (hκ₀ : 0 < κ₀)
    {Λ₀ : Matrix (Fin p) (Fin p) ℝ} (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀) :
    (niwMeasure μ₀ κ₀ ν₀ Λ₀).rnDeriv
        ((volume : Measure (EuclideanSpace ℝ (Fin p))).prod (symmetricLebesgue p)) =ᵐ[
          (volume : Measure (EuclideanSpace ℝ (Fin p))).prod (symmetricLebesgue p)]
      niwPDF μ₀ κ₀ ν₀ Λ₀ := by
  rw [niwMeasure_eq_withDensity μ₀ hκ₀ hΛ₀ hν₀]
  exact Measure.rnDeriv_withDensity _ (measurable_niwPDF μ₀ κ₀ ν₀ Λ₀)

/-- Expresses expectations of `f : _ → ℝ` under `niwMeasure` as a Bochner integral against
`niwPDFReal` over `volume.prod (symmetricLebesgue p)`. -/
theorem integral_niwMeasure_eq_integral_prod (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ ν₀ : ℝ}
    (hκ₀ : 0 < κ₀) {Λ₀ : Matrix (Fin p) (Fin p) ℝ} (hΛ₀ : Λ₀.PosDef)
    (hν₀ : (p : ℝ) - 1 < ν₀)
    (f : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) → ℝ) :
    ∫ θ, f θ ∂(niwMeasure μ₀ κ₀ ν₀ Λ₀) =
      ∫ θ, niwPDFReal μ₀ κ₀ ν₀ Λ₀ θ * f θ ∂(volume.prod (symmetricLebesgue p)) := by
  have hlt : ∀ᵐ θ ∂(volume.prod (symmetricLebesgue p)), niwPDF μ₀ κ₀ ν₀ Λ₀ θ < ⊤ :=
    ae_of_all _ fun θ ↦ by rw [niwPDF_def]; exact ENNReal.ofReal_lt_top
  rw [niwMeasure_eq_withDensity μ₀ hκ₀ hΛ₀ hν₀,
    integral_withDensity_eq_integral_toReal_smul (measurable_niwPDF _ _ _ _) hlt]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [niwPDF_def, ENNReal.toReal_ofReal (niwPDFReal_nonneg μ₀ κ₀ hΛ₀ hν₀ θ), smul_eq_mul]

/-- **Marginal covariance law**: under `niwMeasure μ₀ κ₀ ν₀ Λ₀`, the marginal distribution of `S`
is `inverseWishartMeasure ν₀ Λ₀`. -/
theorem map_snd_niwMeasure (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ ν₀ : ℝ)
    (Λ₀ : Matrix (Fin p) (Fin p) ℝ) :
    (niwMeasure μ₀ κ₀ ν₀ Λ₀).map Prod.snd = inverseWishartMeasure ν₀ Λ₀ := by
  have := isFiniteMeasure_inverseWishartMeasure p ν₀ Λ₀
  rw [niwMeasure_eq_map_swap_compProd, Measure.map_map measurable_snd measurable_swap]
  exact Measure.fst_compProd (μ := inverseWishartMeasure ν₀ Λ₀)
    (κ := normalInverseWishartGaussianKernel μ₀ κ₀)

/-- **Conditional mean given covariance**: under `niwMeasure μ₀ κ₀ ν₀ Λ₀`, the regular
conditional distribution of `μ` given `S` is `S ↦ N(μ₀, κ₀⁻¹ • S)`. -/
theorem condDistrib_fst_snd_niwMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    (X : Ω → EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))
    (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ : ℝ) {ν₀ : ℝ} {Λ₀ : Matrix (Fin p) (Fin p) ℝ}
    (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀)
    (hX : HasLaw X (niwMeasure μ₀ κ₀ ν₀ Λ₀) P) :
    condDistrib (fun ω ↦ (X ω).1) (fun ω ↦ (X ω).2) P =ᵐ[P.map (fun ω ↦ (X ω).2)]
      normalInverseWishartGaussianKernel μ₀ κ₀ := by
  have : IsProbabilityMeasure (inverseWishartMeasure ν₀ Λ₀) :=
    isProbabilityMeasure_inverseWishartMeasure hΛ₀ hν₀
  have hXm := hX.aemeasurable
  have hX1 : AEMeasurable (fun ω ↦ (X ω).1) P := measurable_fst.comp_aemeasurable hXm
  have hX2 : AEMeasurable (fun ω ↦ (X ω).2) P := measurable_snd.comp_aemeasurable hXm
  have hjoint : P.map (fun ω ↦ ((X ω).2, (X ω).1)) =
      inverseWishartMeasure ν₀ Λ₀ ⊗ₘ normalInverseWishartGaussianKernel μ₀ κ₀ := by
    change P.map (Prod.swap ∘ X) = _
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hXm, hX.map_eq,
      niwMeasure_eq_map_swap_compProd, Measure.map_map measurable_swap measurable_swap]
    simp
  refine condDistrib_ae_eq_of_measure_eq_compProd hX2 hX1 ?_
  rw [hjoint, ← Measure.fst_map_prodMk₀ hX2 hX1, hjoint, Measure.fst_compProd]

/-- **Invertible affine congruence equivariance** of the Normal--Inverse-Wishart family: mapping
`(μ, S) ↦ (C μ + b, C S Cᵀ)` sends `NIW(μ₀, κ₀, ν₀, Λ₀)` to `NIW(C μ₀ + b, κ₀, ν₀, C Λ₀ Cᵀ)`
whenever `0 < κ₀`. -/
theorem map_affine_niwMeasure (μ₀ b : EuclideanSpace ℝ (Fin p))
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (ν₀ : ℝ) (Λ₀ : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix.GeneralLinearGroup (Fin p) ℝ) :
    (niwMeasure μ₀ κ₀ ν₀ Λ₀).map
        (fun θ ↦ ((C : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin θ.1 + b,
          Matrix.GeneralLinearGroup.symmetricCongruence C θ.2)) =
      niwMeasure ((C : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin μ₀ + b) κ₀ ν₀
        ((C : Matrix (Fin p) (Fin p) ℝ) * Λ₀ * (C : Matrix (Fin p) (Fin p) ℝ)ᵀ) := by
  let M : Matrix (Fin p) (Fin p) ℝ := (C : Matrix (Fin p) (Fin p) ℝ)
  let Φ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) →
      EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    fun θ ↦ (M.toEuclideanLin θ.1 + b, Matrix.GeneralLinearGroup.symmetricCongruence C θ.2)
  have hΦ : Measurable Φ := by
    refine Measurable.prodMk ?_
      ((Matrix.GeneralLinearGroup.symmetricCongruence C).continuous.measurable.comp measurable_snd)
    exact ((LinearMap.continuous_of_finiteDimensional _).measurable.comp measurable_fst).add
      measurable_const
  rw [niwMeasure_eq_map_swap_compProd, niwMeasure_eq_map_swap_compProd]
  have := isFiniteMeasure_inverseWishartMeasure p ν₀ Λ₀
  have hmap_iw := map_symmetricCongruence_inverseWishartMeasure ν₀ Λ₀ C
  have : IsFiniteMeasure (inverseWishartMeasure ν₀ (M * Λ₀ * Mᵀ)) := by
    change IsFiniteMeasure (inverseWishartMeasure ν₀
      ((C : Matrix (Fin p) (Fin p) ℝ) * Λ₀ * (C : Matrix (Fin p) (Fin p) ℝ)ᵀ))
    rw [← hmap_iw]; infer_instance
  have hC_meas : Measurable (Matrix.GeneralLinearGroup.symmetricCongruence C) :=
    (Matrix.GeneralLinearGroup.symmetricCongruence C).continuous.measurable
  ext A hA
  rw [Measure.map_apply hΦ hA, Measure.map_apply measurable_swap (hΦ hA),
    Measure.compProd_apply (measurable_swap (hΦ hA)),
    Measure.map_apply measurable_swap hA, Measure.compProd_apply (measurable_swap hA),
    ← hmap_iw, lintegral_map _ hC_meas]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_posDef_inverseWishartMeasure ν₀ Λ₀] with S hS
    have haff : (multivariateGaussian μ₀ (κ₀⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ))).map
          (fun x ↦ M.toEuclideanLin x + b) =
        multivariateGaussian (M.toEuclideanLin μ₀ + b)
          (κ₀⁻¹ • ((Matrix.GeneralLinearGroup.symmetricCongruence C S :
            selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
            Matrix (Fin p) (Fin p) ℝ)) := by
      rw [map_affine_multivariateGaussian μ₀ (hS.posSemidef.smul (inv_pos.mpr hκ₀).le) M b,
        Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply]
      dsimp [M]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [normalInverseWishartGaussianKernel_apply, normalInverseWishartGaussianKernel_apply,
      ← haff, Measure.map_apply (by fun_prop) (measurable_prodMk_left (measurable_swap hA))]
    rfl
  · exact Kernel.measurable_kernel_prodMk_left (measurable_swap hA)

/-- **Permutation equivariance** of the Normal--Inverse-Wishart family: simultaneously permuting
coordinates of `μ` and rows/columns of `S` transforms `(μ₀, Λ₀)` by the same permutation whenever
`0 < κ₀`. -/
theorem map_perm_niwMeasure (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (ν₀ : ℝ)
    (Λ₀ : Matrix (Fin p) (Fin p) ℝ) (σ : Equiv.Perm (Fin p)) :
    (niwMeasure μ₀ κ₀ ν₀ Λ₀).map
        (fun θ ↦ (WithLp.toLp 2 (fun i ↦ θ.1 (σ.symm i)),
          ⟨(θ.2 : Matrix (Fin p) (Fin p) ℝ).submatrix σ.symm σ.symm,
            (selfAdjoint.isHermitian_coe θ.2).submatrix σ.symm⟩)) =
      niwMeasure (WithLp.toLp 2 (fun i ↦ μ₀ (σ.symm i))) κ₀ ν₀
        (Λ₀.submatrix σ.symm σ.symm) := by
  let P : Matrix.GeneralLinearGroup (Fin p) ℝ :=
    ⟨(σ⁻¹ : Equiv.Perm (Fin p)).permMatrix ℝ, σ.permMatrix ℝ, by
      ext i j
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.toMatrix_apply,
        Matrix.one_apply], by
      ext i j
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.toMatrix_apply,
        Matrix.one_apply]⟩
  have hP_lin : ∀ v : EuclideanSpace ℝ (Fin p),
      (P : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v =
        WithLp.toLp 2 (fun i ↦ v (σ.symm i)) := fun v ↦ by
    ext i
    simp [P, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply]
  have hP_cong : ∀ (A : Matrix (Fin p) (Fin p) ℝ),
      (P : Matrix (Fin p) (Fin p) ℝ) * A * (P : Matrix (Fin p) (Fin p) ℝ)ᵀ =
        A.submatrix σ.symm σ.symm := fun A ↦ by
    have hPT : (P : Matrix (Fin p) (Fin p) ℝ)ᵀ = σ.permMatrix ℝ := by
      ext i j
      simp only [P, Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.Perm.inv_def, Equiv.toPEquiv_apply]
      have hiff : (σ.symm j = i) ↔ (σ i = j) := ⟨fun h ↦ by rw [← h, σ.apply_symm_apply],
        fun h ↦ by rw [← h, σ.symm_apply_apply]⟩
      simp [hiff]
    rw [hPT]
    change (σ⁻¹ : Equiv.Perm (Fin p)).permMatrix ℝ * A * σ.permMatrix ℝ = A.submatrix σ.symm σ.symm
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
      Equiv.Perm.inv_def]
  have hP_symm : ∀ S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      Matrix.GeneralLinearGroup.symmetricCongruence P S =
        ⟨(S : Matrix (Fin p) (Fin p) ℝ).submatrix σ.symm σ.symm,
          (selfAdjoint.isHermitian_coe S).submatrix σ.symm⟩ := fun S ↦ by
    ext i j
    have := hP_cong (S : Matrix (Fin p) (Fin p) ℝ)
    simpa [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply] using
      congr_fun (congr_fun this i) j
  have hmap := map_affine_niwMeasure μ₀ 0 hκ₀ ν₀ Λ₀ P
  simpa [hP_lin, hP_cong, hP_symm, add_zero] using hmap

end NIWMeasure

/-! ### Normal--Inverse-Wishart conjugacy and batch marginal likelihood -/

section NIWConjugacy

/-- Conjugate NIW posterior update of the mean precision weight $\kappa_x = \kappa_0 + n$. -/
def niwUpdateKappa (κ₀ : ℝ) (n : ℕ) : ℝ := κ₀ + n

/-- Defining formula for `ProbabilityTheory.niwUpdateKappa`. -/
theorem niwUpdateKappa_def (κ₀ : ℝ) (n : ℕ) : niwUpdateKappa κ₀ n = κ₀ + n := by rfl

/-- Positivity of `niwUpdateKappa κ₀ n` whenever `0 < κ₀`. -/
theorem niwUpdateKappa_pos {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (n : ℕ) : 0 < niwUpdateKappa κ₀ n := by
  rw [niwUpdateKappa_def]; positivity

/-- Conjugate NIW posterior update of the degrees of freedom $\nu_x = \nu_0 + n$. -/
def niwUpdateNu (ν₀ : ℝ) (n : ℕ) : ℝ := ν₀ + n

/-- Defining formula for `ProbabilityTheory.niwUpdateNu`. -/
theorem niwUpdateNu_def (ν₀ : ℝ) (n : ℕ) : niwUpdateNu ν₀ n = ν₀ + n := by rfl

/-- Preserves the Inverse-Wishart degree threshold `(p : ℝ) - 1 < niwUpdateNu ν₀ n`. -/
theorem niwUpdateNu_gt {p : ℕ} {ν₀ : ℝ} (hν₀ : (p : ℝ) - 1 < ν₀) (n : ℕ) :
    (p : ℝ) - 1 < niwUpdateNu ν₀ n := by
  rw [niwUpdateNu_def]; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Conjugate NIW posterior update of the location vector
$\mu_x = \frac{\kappa_0}{\kappa_0 + n} \mu_0 + \frac{n}{\kappa_0 + n} \bar{x}$. -/
noncomputable def niwUpdateMean {ι κ : Type*} [Fintype ι]
    (μ₀ : EuclideanSpace ℝ κ) (κ₀ : ℝ) (x : ι → EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  (κ₀ / (κ₀ + Fintype.card ι)) • μ₀ +
    ((Fintype.card ι : ℝ) / (κ₀ + Fintype.card ι)) • finiteMean ℝ x

/-- Defining formula for `ProbabilityTheory.niwUpdateMean`. -/
theorem niwUpdateMean_def {ι κ : Type*} [Fintype ι]
    (μ₀ : EuclideanSpace ℝ κ) (κ₀ : ℝ) (x : ι → EuclideanSpace ℝ κ) :
    niwUpdateMean μ₀ κ₀ x =
      (κ₀ / (κ₀ + Fintype.card ι)) • μ₀ +
        ((Fintype.card ι : ℝ) / (κ₀ + Fintype.card ι)) • finiteMean ℝ x := by
  rfl

/-- Conjugate NIW posterior update of the scale matrix
$\Lambda_x = \Lambda_0 + S_x + \frac{\kappa_0 n}{\kappa_0 + n}(\bar{x}-\mu_0)(\bar{x}-\mu_0)^\top$.
-/
noncomputable def niwUpdateScale {ι κ : Type*} [Fintype ι]
    (μ₀ : EuclideanSpace ℝ κ) (κ₀ : ℝ) (Λ₀ : Matrix κ κ ℝ) (x : ι → EuclideanSpace ℝ κ) :
    Matrix κ κ ℝ :=
  Λ₀ + scatterMatrix x +
    (κ₀ * Fintype.card ι / (κ₀ + Fintype.card ι)) •
      Matrix.vecMulVec (finiteMean ℝ x - μ₀).ofLp (finiteMean ℝ x - μ₀).ofLp

/-- Defining formula for `ProbabilityTheory.niwUpdateScale`. -/
theorem niwUpdateScale_def {ι κ : Type*} [Fintype ι]
    (μ₀ : EuclideanSpace ℝ κ) (κ₀ : ℝ) (Λ₀ : Matrix κ κ ℝ) (x : ι → EuclideanSpace ℝ κ) :
    niwUpdateScale μ₀ κ₀ Λ₀ x =
      Λ₀ + scatterMatrix x +
        (κ₀ * Fintype.card ι / (κ₀ + Fintype.card ι)) •
          Matrix.vecMulVec (finiteMean ℝ x - μ₀).ofLp (finiteMean ℝ x - μ₀).ofLp := by
  rfl

/-- `ProbabilityTheory.niwUpdateScale` is symmetric whenever `Λ₀` is symmetric. -/
theorem niwUpdateScale_isSymm {ι κ : Type*} [Fintype ι]
    {μ₀ : EuclideanSpace ℝ κ} {κ₀ : ℝ} {Λ₀ : Matrix κ κ ℝ} (hΛ₀ : Λ₀.IsSymm)
    (x : ι → EuclideanSpace ℝ κ) :
    (niwUpdateScale μ₀ κ₀ Λ₀ x).IsSymm := by
  rw [niwUpdateScale_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, hΛ₀.eq,
    (scatterMatrix_isSymm x).eq, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

/-- `ProbabilityTheory.niwUpdateScale` is positive definite whenever `Λ₀` is positive definite
and `0 ≤ κ₀`. -/
theorem posDef_niwUpdateScale {ι κ : Type*} [Fintype ι]
    (μ₀ : EuclideanSpace ℝ κ) {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀) {Λ₀ : Matrix κ κ ℝ} (hΛ₀ : Λ₀.PosDef)
    (x : ι → EuclideanSpace ℝ κ) :
    (niwUpdateScale μ₀ κ₀ Λ₀ x).PosDef := by
  rw [niwUpdateScale_def]
  have hS : (scatterMatrix x).PosSemidef := posSemidef_scatterMatrix x
  have hc : 0 ≤ κ₀ * (Fintype.card ι : ℝ) / (κ₀ + (Fintype.card ι : ℝ)) := by positivity
  have hR : ((κ₀ * Fintype.card ι / (κ₀ + Fintype.card ι)) •
      Matrix.vecMulVec (finiteMean ℝ x - μ₀).ofLp (finiteMean ℝ x - μ₀).ofLp).PosSemidef := by
    simpa using (Matrix.posSemidef_vecMulVec_self_star (finiteMean ℝ x - μ₀).ofLp).smul hc
  exact (hΛ₀.add_posSemidef hS).add_posSemidef hR

/-- Exact closed-form NIW batch marginal likelihood for `n` i.i.d. observations in `ℝᵖ`:
$\pi^{-np/2} (\kappa_0 / \kappa_x)^{p/2}
\frac{|\Lambda_0|^{\nu_0/2}}{|\Lambda_x|^{\nu_x/2}}
\frac{\Gamma_p(\nu_x/2)}{\Gamma_p(\nu_0/2)}$. -/
noncomputable def niwMarginalLikelihoodReal {ι : Type*} [Fintype ι] {p : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ ν₀ : ℝ) (Λ₀ : Matrix (Fin p) (Fin p) ℝ)
    (x : ι → EuclideanSpace ℝ (Fin p)) : ℝ :=
  let κx := niwUpdateKappa κ₀ (Fintype.card ι)
  let νx := niwUpdateNu ν₀ (Fintype.card ι)
  let Λx := niwUpdateScale μ₀ κ₀ Λ₀ x
  π ^ (-((Fintype.card ι : ℝ) * (p : ℝ) / 2)) * (κ₀ / κx) ^ ((p : ℝ) / 2) *
    (Λ₀.det ^ (ν₀ / 2) / Λx.det ^ (νx / 2)) *
    (multivariateGamma p (νx / 2) / multivariateGamma p (ν₀ / 2))

/-- Defining formula for `ProbabilityTheory.niwMarginalLikelihoodReal`. -/
theorem niwMarginalLikelihoodReal_def {ι : Type*} [Fintype ι] {p : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin p)) (κ₀ ν₀ : ℝ) (Λ₀ : Matrix (Fin p) (Fin p) ℝ)
    (x : ι → EuclideanSpace ℝ (Fin p)) :
    niwMarginalLikelihoodReal μ₀ κ₀ ν₀ Λ₀ x =
      π ^ (-((Fintype.card ι : ℝ) * (p : ℝ) / 2)) *
        (κ₀ / niwUpdateKappa κ₀ (Fintype.card ι)) ^ ((p : ℝ) / 2) *
        (Λ₀.det ^ (ν₀ / 2) / (niwUpdateScale μ₀ κ₀ Λ₀ x).det ^
          (niwUpdateNu ν₀ (Fintype.card ι) / 2)) *
        (multivariateGamma p (niwUpdateNu ν₀ (Fintype.card ι) / 2) /
          multivariateGamma p (ν₀ / 2)) := by
  rfl

/-- Strict positivity of `ProbabilityTheory.niwMarginalLikelihoodReal` under standard prior
hypotheses. -/
theorem niwMarginalLikelihoodReal_pos {ι : Type*} [Fintype ι] {p : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ ν₀ : ℝ} (hκ₀ : 0 < κ₀) {Λ₀ : Matrix (Fin p) (Fin p) ℝ}
    (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀) (x : ι → EuclideanSpace ℝ (Fin p)) :
    0 < niwMarginalLikelihoodReal μ₀ κ₀ ν₀ Λ₀ x := by
  rw [niwMarginalLikelihoodReal_def]
  have hκx := niwUpdateKappa_pos hκ₀ (Fintype.card ι)
  have hνx := niwUpdateNu_gt hν₀ (Fintype.card ι)
  have hΛx := posDef_niwUpdateScale μ₀ hκ₀.le hΛ₀ x
  have hgam0 : 0 < multivariateGamma p (ν₀ / 2) := multivariateGamma_pos (by linarith)
  have hgamx : 0 < multivariateGamma p (niwUpdateNu ν₀ (Fintype.card ι) / 2) :=
    multivariateGamma_pos (by linarith)
  have hpi : 0 < π := pi_pos
  have hdet0 : 0 < Λ₀.det := hΛ₀.det_pos
  have hdetx : 0 < (niwUpdateScale μ₀ κ₀ Λ₀ x).det := hΛx.det_pos
  positivity

/-- Exact complete-the-square identity in `μ` for the NIW quadratic exponent:
$\kappa_0 \langle \mu - \mu_0, A(\mu - \mu_0)\rangle +
\sum_i \langle x_i - \mu, A(x_i - \mu)\rangle =
\kappa_x \langle \mu - \mu_x, A(\mu - \mu_x)\rangle +
\mathrm{tr}\!\left(A\left(S_x +
\frac{\kappa_0 n}{\kappa_x}(\bar{x}-\mu_0)(\bar{x}-\mu_0)^\top\right)\right)$. -/
theorem niw_quadForm_add_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.IsSymm) (μ₀ μ : EuclideanSpace ℝ κ) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (x : ι → EuclideanSpace ℝ κ) :
    κ₀ * ⟪μ - μ₀, A.toEuclideanLin (μ - μ₀)⟫ +
        ∑ i : ι, ⟪x i - μ, A.toEuclideanLin (x i - μ)⟫ =
      niwUpdateKappa κ₀ (Fintype.card ι) *
          ⟪μ - niwUpdateMean μ₀ κ₀ x, A.toEuclideanLin (μ - niwUpdateMean μ₀ κ₀ x)⟫ +
        Matrix.trace (A * (scatterMatrix x +
          (κ₀ * Fintype.card ι / niwUpdateKappa κ₀ (Fintype.card ι)) •
            Matrix.vecMulVec (finiteMean ℝ x - μ₀).ofLp (finiteMean ℝ x - μ₀).ofLp)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set κx : ℝ := niwUpdateKappa κ₀ (Fintype.card ι)
  have hκx_pos : 0 < κx := niwUpdateKappa_pos hκ₀ (Fintype.card ι)
  have hκx_ne : κx ≠ 0 := hκx_pos.ne'
  set xbar : EuclideanSpace ℝ κ := finiteMean ℝ x
  set μx : EuclideanSpace ℝ κ := niwUpdateMean μ₀ κ₀ x
  set d : EuclideanSpace ℝ κ := μ - μx
  set δ : EuclideanSpace ℝ κ := xbar - μ₀
  have hκx_eq : κx = κ₀ + n := by dsimp only [κx, n]; exact niwUpdateKappa_def _ _
  have hsum_coef : κ₀ / κx + n / κx = 1 := by
    rw [hκx_eq]; field_simp [show κ₀ + n ≠ 0 by linarith [hκx_eq ▸ hκx_pos]]
  have hd₀ : μ - μ₀ = d + (n / κx) • δ := by
    have h₁ : μ₀ = (κ₀ / κx) • μ₀ + (n / κx) • μ₀ := by
      rw [← add_smul, hsum_coef, one_smul]
    simp only [d, δ, μx, niwUpdateMean_def]
    rw [show κ₀ / (κ₀ + ↑(Fintype.card ι)) = κ₀ / κx from by rw [hκx_eq],
      show (Fintype.card ι : ℝ) / (κ₀ + ↑(Fintype.card ι)) = n / κx from by rw [hκx_eq],
      smul_sub]
    conv_lhs => rw [h₁]
    abel
  have hdx : xbar - μ = (κ₀ / κx) • δ - d := by
    have h₁ : xbar = (κ₀ / κx) • xbar + (n / κx) • xbar := by
      rw [← add_smul, hsum_coef, one_smul]
    simp only [d, δ, μx, niwUpdateMean_def]
    rw [show κ₀ / (κ₀ + ↑(Fintype.card ι)) = κ₀ / κx from by rw [hκx_eq],
      show (Fintype.card ι : ℝ) / (κ₀ + ↑(Fintype.card ι)) = n / κx from by rw [hκx_eq],
      smul_sub]
    conv_lhs => rw [h₁]
    abel
  have hsymm : ⟪d, A.toEuclideanLin δ⟫ = ⟪δ, A.toEuclideanLin d⟫ :=
    inner_toEuclideanLin_symm hA d δ
  have hq₁ : ⟪μ - μ₀, A.toEuclideanLin (μ - μ₀)⟫ =
      ⟪d, A.toEuclideanLin d⟫ + 2 * (n / κx) * ⟪d, A.toEuclideanLin δ⟫ +
        (n / κx) ^ 2 * ⟪δ, A.toEuclideanLin δ⟫ := by
    rw [hd₀, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, ← hsymm]
    ring
  have hq₂ : ⟪xbar - μ, A.toEuclideanLin (xbar - μ)⟫ =
      (κ₀ / κx) ^ 2 * ⟪δ, A.toEuclideanLin δ⟫ - 2 * (κ₀ / κx) * ⟪d, A.toEuclideanLin δ⟫ +
        ⟪d, A.toEuclideanLin d⟫ := by
    rw [hdx, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, ← hsymm]
    ring
  have htr : Matrix.trace (A * ((κ₀ * n / κx) • Matrix.vecMulVec δ.ofLp δ.ofLp)) =
      (κ₀ * n / κx) * ⟪δ, A.toEuclideanLin δ⟫ := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, inner_toEuclideanLin_eq_trace]
  have hcoef1 : κ₀ * ((Fintype.card ι : ℝ) / (κ₀ + (Fintype.card ι : ℝ))) ^ 2 +
      (Fintype.card ι : ℝ) * (κ₀ / (κ₀ + (Fintype.card ι : ℝ))) ^ 2 =
      κ₀ * (Fintype.card ι : ℝ) / (κ₀ + (Fintype.card ι : ℝ)) := by
    field_simp
      [show κ₀ + (Fintype.card ι : ℝ) ≠ 0 by
        linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]]
    ring
  rw [sum_mahalanobis_eq_trace_scatterMatrix A x μ, Matrix.mul_add, Matrix.trace_add, htr,
    hq₁, hq₂]
  dsimp only [κx, n]
  rw [niwUpdateKappa_def]
  linear_combination ⟪δ, A.toEuclideanLin δ⟫ * hcoef1

/-- **Pointwise NIW--Gaussian product factorization**: multiplying the NIW prior density by the
product of $n$ i.i.d.\ multivariate Gaussian densities equals the exact marginal likelihood times
the conjugate posterior NIW density. Holds for all `(μ, S)` (both sides vanish off `S.PosDef`). -/
theorem niwPDFReal_mul_prod_gaussianPDFReal {ι : Type*} [Fintype ι] {p : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ ν₀ : ℝ} (hκ₀ : 0 < κ₀) {Λ₀ : Matrix (Fin p) (Fin p) ℝ}
    (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀) (x : ι → EuclideanSpace ℝ (Fin p))
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    niwPDFReal μ₀ κ₀ ν₀ Λ₀ θ *
        ∏ i : ι, multivariateGaussianPDFReal θ.1 (θ.2 : Matrix (Fin p) (Fin p) ℝ) (x i) =
      niwMarginalLikelihoodReal μ₀ κ₀ ν₀ Λ₀ x *
        niwPDFReal (niwUpdateMean μ₀ κ₀ x) (niwUpdateKappa κ₀ (Fintype.card ι))
          (niwUpdateNu ν₀ (Fintype.card ι)) (niwUpdateScale μ₀ κ₀ Λ₀ x) θ := by
  by_cases hS : (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef
  · set S : Matrix (Fin p) (Fin p) ℝ := (θ.2 : Matrix (Fin p) (Fin p) ℝ)
    set n : ℕ := Fintype.card ι
    have hκx : 0 < niwUpdateKappa κ₀ n := niwUpdateKappa_pos hκ₀ n
    have hνx : (p : ℝ) - 1 < niwUpdateNu ν₀ n := niwUpdateNu_gt hν₀ n
    have hΛx : (niwUpdateScale μ₀ κ₀ Λ₀ x).PosDef := posDef_niwUpdateScale μ₀ hκ₀.le hΛ₀ x
    have hSdet : 0 < S.det := hS.det_pos
    have hSinv_symm : S⁻¹.IsSymm := hS.inv.isHermitian.isSymm
    have hprod_gauss :
        (∏ i : ι, multivariateGaussianPDFReal θ.1 S (x i)) =
          (2 * π) ^ (-((n : ℝ) * (p : ℝ) / 2)) * S.det ^ (-((n : ℝ) / 2)) *
            Real.exp (-(∑ i : ι, ⟪x i - θ.1, S⁻¹.toEuclideanLin (x i - θ.1)⟫) / 2) := by
      simp_rw [multivariateGaussianPDFReal_def, Fintype.card_fin]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
        ← Real.rpow_natCast ((2 * π) ^ (-(p : ℝ) / 2)),
        ← Real.rpow_natCast (S.det ^ (-(1 : ℝ) / 2)),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hSdet.le]
      congr 2
      · congr 1; ring
      · congr 1; ring
      · simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
    rw [niwPDFReal_of_posDef μ₀ hκ₀ ν₀ Λ₀ hS,
      niwPDFReal_of_posDef (niwUpdateMean μ₀ κ₀ x) hκx (niwUpdateNu ν₀ n)
        (niwUpdateScale μ₀ κ₀ Λ₀ x) hS,
      niwMarginalLikelihoodReal_def, hprod_gauss]
    have hquad := niw_quadForm_add_eq hSinv_symm μ₀ θ.1 hκ₀ x
    have hexp_eq :
        -(Matrix.trace (Λ₀ * S⁻¹) + κ₀ * ⟪θ.1 - μ₀, S⁻¹.toEuclideanLin (θ.1 - μ₀)⟫) / 2 +
          -(∑ i : ι, ⟪x i - θ.1, S⁻¹.toEuclideanLin (x i - θ.1)⟫) / 2 =
        -(Matrix.trace (niwUpdateScale μ₀ κ₀ Λ₀ x * S⁻¹) +
          niwUpdateKappa κ₀ n * ⟪θ.1 - niwUpdateMean μ₀ κ₀ x,
            S⁻¹.toEuclideanLin (θ.1 - niwUpdateMean μ₀ κ₀ x)⟫) / 2 := by
      rw [Matrix.trace_mul_comm Λ₀ S⁻¹, Matrix.trace_mul_comm (niwUpdateScale μ₀ κ₀ Λ₀ x) S⁻¹,
        niwUpdateScale_def]
      simp only [Matrix.mul_add, Matrix.trace_add] at hquad ⊢
      dsimp only [n]
      rw [niwUpdateKappa_def] at hquad ⊢
      linarith [hquad]
    have hSpow : S.det ^ (-((ν₀ + (p : ℝ) + 2) / 2)) * S.det ^ (-((n : ℝ) / 2)) =
        S.det ^ (-((niwUpdateNu ν₀ n + (p : ℝ) + 2) / 2)) := by
      rw [← Real.rpow_add hSdet, niwUpdateNu_def]; congr 1; ring
    have h2pi : (2 * π) ^ (-((n : ℝ) * (p : ℝ) / 2)) =
        π ^ (-((n : ℝ) * (p : ℝ) / 2)) * ((2 : ℝ) ^ ((n : ℝ) * (p : ℝ) / 2))⁻¹ := by
      rw [mul_comm (2 : ℝ) π, Real.mul_rpow pi_pos.le two_pos.le, Real.rpow_neg zero_le_two]
    have h2nu : (2 : ℝ) ^ (ν₀ * (p : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) * (p : ℝ) / 2) =
        (2 : ℝ) ^ (niwUpdateNu ν₀ n * (p : ℝ) / 2) := by
      rw [← Real.rpow_add two_pos, niwUpdateNu_def]; congr 1; ring
    have hκdiv : (κ₀ / niwUpdateKappa κ₀ n) ^ ((p : ℝ) / 2) *
        (niwUpdateKappa κ₀ n) ^ ((p : ℝ) / 2) = κ₀ ^ ((p : ℝ) / 2) := by
      rw [Real.div_rpow hκ₀.le hκx.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hκx _).ne']
    have hgam0 : multivariateGamma p (ν₀ / 2) ≠ 0 := (multivariateGamma_pos (by linarith)).ne'
    have hgamx : multivariateGamma p (niwUpdateNu ν₀ n / 2) ≠ 0 :=
      (multivariateGamma_pos (by linarith)).ne'
    have hΛx_det : (niwUpdateScale μ₀ κ₀ Λ₀ x).det ^ (niwUpdateNu ν₀ n / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hΛx.det_pos _).ne'
    have h2nu_ne : (2 : ℝ) ^ (ν₀ * (p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have h2nux_ne : (2 : ℝ) ^ (niwUpdateNu ν₀ n * (p : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos two_pos _).ne'
    have hexp_mul :
        Real.exp (-(Matrix.trace (Λ₀ * S⁻¹) +
            κ₀ * ⟪θ.1 - μ₀, S⁻¹.toEuclideanLin (θ.1 - μ₀)⟫) / 2) *
          Real.exp (-(∑ i : ι, ⟪x i - θ.1, S⁻¹.toEuclideanLin (x i - θ.1)⟫) / 2) =
        Real.exp (-(Matrix.trace (niwUpdateScale μ₀ κ₀ Λ₀ x * S⁻¹) +
          niwUpdateKappa κ₀ n * ⟪θ.1 - niwUpdateMean μ₀ κ₀ x,
            S⁻¹.toEuclideanLin (θ.1 - niwUpdateMean μ₀ κ₀ x)⟫) / 2) := by
      rw [← Real.exp_add, hexp_eq]
    calc _ = ((2 * π) ^ (-(p : ℝ) / 2) * κ₀ ^ ((p : ℝ) / 2) * Λ₀.det ^ (ν₀ / 2) /
              ((2 : ℝ) ^ (ν₀ * (p : ℝ) / 2) * multivariateGamma p (ν₀ / 2)) *
              (2 * π) ^ (-((n : ℝ) * (p : ℝ) / 2))) *
            (S.det ^ (-((ν₀ + (p : ℝ) + 2) / 2)) * S.det ^ (-((n : ℝ) / 2))) *
            (Real.exp (-(Matrix.trace (Λ₀ * S⁻¹) +
                κ₀ * ⟪θ.1 - μ₀, S⁻¹.toEuclideanLin (θ.1 - μ₀)⟫) / 2) *
              Real.exp (-(∑ i : ι, ⟪x i - θ.1, S⁻¹.toEuclideanLin (x i - θ.1)⟫) / 2)) := by
          dsimp only [S, n]; ring
      _ = (π ^ (-((n : ℝ) * (p : ℝ) / 2)) * (κ₀ / niwUpdateKappa κ₀ n) ^ ((p : ℝ) / 2) *
              (Λ₀.det ^ (ν₀ / 2) / (niwUpdateScale μ₀ κ₀ Λ₀ x).det ^ (niwUpdateNu ν₀ n / 2)) *
              (multivariateGamma p (niwUpdateNu ν₀ n / 2) / multivariateGamma p (ν₀ / 2)) *
            ((2 * π) ^ (-(p : ℝ) / 2) * (niwUpdateKappa κ₀ n) ^ ((p : ℝ) / 2) *
              (niwUpdateScale μ₀ κ₀ Λ₀ x).det ^ (niwUpdateNu ν₀ n / 2) /
              ((2 : ℝ) ^ (niwUpdateNu ν₀ n * (p : ℝ) / 2) *
                multivariateGamma p (niwUpdateNu ν₀ n / 2)))) *
            S.det ^ (-((niwUpdateNu ν₀ n + (p : ℝ) + 2) / 2)) *
            Real.exp (-(Matrix.trace (niwUpdateScale μ₀ κ₀ Λ₀ x * S⁻¹) +
              niwUpdateKappa κ₀ n * ⟪θ.1 - niwUpdateMean μ₀ κ₀ x,
                S⁻¹.toEuclideanLin (θ.1 - niwUpdateMean μ₀ κ₀ x)⟫) / 2) := by
          rw [hSpow, hexp_mul]; congr 2
          rw [h2pi, ← hκdiv, ← h2nu]
          field_simp [hgam0, hgamx, hΛx_det, h2nu_ne, (Real.rpow_pos_of_pos two_pos _).ne']
      _ = _ := by dsimp only [S, n]; ring
  · rw [niwPDFReal_of_not_posDef _ _ _ _ hS, niwPDFReal_of_not_posDef _ _ _ _ hS,
      zero_mul, mul_zero]

/-- **NIW batch marginal likelihood (product-measure Bochner integral)**: integrating the product
of the NIW prior density and $n$ i.i.d.\ Gaussian likelihoods over `(μ, Σ)` yields
`niwMarginalLikelihoodReal μ₀ κ₀ ν₀ Λ₀ x`. -/
theorem integral_niwPDFReal_mul_prod_gaussianPDFReal {ι : Type*} [Fintype ι] {p : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ ν₀ : ℝ} (hκ₀ : 0 < κ₀) {Λ₀ : Matrix (Fin p) (Fin p) ℝ}
    (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀) (x : ι → EuclideanSpace ℝ (Fin p)) :
    ∫ θ, niwPDFReal μ₀ κ₀ ν₀ Λ₀ θ *
        ∏ i : ι, multivariateGaussianPDFReal θ.1 (θ.2 : Matrix (Fin p) (Fin p) ℝ) (x i)
        ∂(volume.prod (symmetricLebesgue p)) =
      niwMarginalLikelihoodReal μ₀ κ₀ ν₀ Λ₀ x := by
  simp_rw [niwPDFReal_mul_prod_gaussianPDFReal μ₀ hκ₀ hΛ₀ hν₀ x]
  rw [integral_const_mul,
    integral_niwPDFReal_eq_one (niwUpdateMean μ₀ κ₀ x) (niwUpdateKappa_pos hκ₀ _)
      (posDef_niwUpdateScale μ₀ hκ₀.le hΛ₀ x) (niwUpdateNu_gt hν₀ _),
    mul_one]

/-- **NIW batch marginal likelihood (expectation under `niwMeasure`)**:
$\mathbb{E}_{(\mu, \Sigma) \sim \mathcal{NIW}}[\prod_i p_{\mathcal{N}}(x_i \mid \mu, \Sigma)]
= \mathrm{niwMarginalLikelihoodReal}(\mu_0, \kappa_0, \nu_0, \Lambda_0; x)$. -/
theorem integral_niwMeasure_prod_gaussianPDFReal {ι : Type*} [Fintype ι] {p : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ ν₀ : ℝ} (hκ₀ : 0 < κ₀) {Λ₀ : Matrix (Fin p) (Fin p) ℝ}
    (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀) (x : ι → EuclideanSpace ℝ (Fin p)) :
    ∫ θ, ∏ i : ι, multivariateGaussianPDFReal θ.1 (θ.2 : Matrix (Fin p) (Fin p) ℝ) (x i)
        ∂(niwMeasure μ₀ κ₀ ν₀ Λ₀) =
      niwMarginalLikelihoodReal μ₀ κ₀ ν₀ Λ₀ x := by
  rw [integral_niwMeasure_eq_integral_prod μ₀ hκ₀ hΛ₀ hν₀,
    integral_niwPDFReal_mul_prod_gaussianPDFReal μ₀ hκ₀ hΛ₀ hν₀ x]

end NIWConjugacy

/-! ### Multivariate Student-$t$ predictive marginalization -/

section NIWPredictive

/-- Telescoping ratio of multivariate Gamma functions for one additional observation:
$\Gamma_p((\nu + 1)/2) / \Gamma_p(\nu / 2) = \Gamma((\nu + 1)/2) / \Gamma((\nu - p + 1)/2)$
whenever `(p : ℝ) - 1 < ν`. -/
theorem multivariateGamma_div_multivariateGamma_add_half {p : ℕ} {ν : ℝ}
    (hν : (p : ℝ) - 1 < ν) :
    multivariateGamma p ((ν + 1) / 2) / multivariateGamma p (ν / 2) =
      Real.Gamma ((ν + 1) / 2) / Real.Gamma ((ν - (p : ℝ) + 1) / 2) := by
  induction p with
  | zero =>
    have hpos : 0 < (ν + 1) / 2 := by norm_num at hν; linarith
    simp [div_self (Real.Gamma_pos_of_pos hpos).ne']
  | succ p ih =>
    have hp : (p : ℝ) - 1 < ν := by push_cast at hν; linarith
    have ih' := ih hp
    have hpos_mid : 0 < (ν - (p : ℝ) + 1) / 2 := by push_cast at hν; linarith
    have hpos_last : 0 < (ν - ((p + 1 : ℕ) : ℝ) + 1) / 2 := by push_cast at hν ⊢; linarith
    have hgam_mid : Real.Gamma ((ν - (p : ℝ) + 1) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos hpos_mid).ne'
    have hgam_last : Real.Gamma ((ν - ((p + 1 : ℕ) : ℝ) + 1) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos hpos_last).ne'
    have hgam_p : multivariateGamma p (ν / 2) ≠ 0 := (multivariateGamma_pos (by linarith)).ne'
    have hpi : π ^ ((p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
    rw [multivariateGamma_succ, multivariateGamma_succ,
      show (ν + 1) / 2 - (p : ℝ) / 2 = (ν - (p : ℝ) + 1) / 2 by ring,
      show ν / 2 - (p : ℝ) / 2 = (ν - ((p + 1 : ℕ) : ℝ) + 1) / 2 by push_cast; ring]
    calc π ^ ((p : ℝ) / 2) * multivariateGamma p ((ν + 1) / 2) *
            Real.Gamma ((ν - (p : ℝ) + 1) / 2) /
          (π ^ ((p : ℝ) / 2) * multivariateGamma p (ν / 2) *
            Real.Gamma ((ν - ((p + 1 : ℕ) : ℝ) + 1) / 2))
        = (multivariateGamma p ((ν + 1) / 2) / multivariateGamma p (ν / 2)) *
            (Real.Gamma ((ν - (p : ℝ) + 1) / 2) /
              Real.Gamma ((ν - ((p + 1 : ℕ) : ℝ) + 1) / 2)) := by
          field_simp [hpi, hgam_p, hgam_last]
      _ = _ := by rw [ih']; field_simp [hgam_mid, hgam_last]

private lemma det_add_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A.det) (u v : n → ℝ) :
    (A + Matrix.vecMulVec u v).det = A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  have hmul : A + Matrix.vecMulVec u v =
      A * (1 + Matrix.replicateCol Unit (A⁻¹ *ᵥ u) * Matrix.replicateRow Unit v) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.vecMulVec_eq (ι := Unit), Matrix.mul_vecMulVec,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  rw [hmul, Matrix.det_mul]
  congr 1
  rw [Matrix.det_one_add_mul_comm, Matrix.det_unique]
  simp [Matrix.replicateRow_mul_replicateCol]

/-- **Single-observation NIW predictive equals Student-$t$ density**: when `ι` has a unique
element, `niwMarginalLikelihoodReal μ₀ κ₀ ν₀ Λ₀ x` equals
`multivariateTPDFReal μ₀ (((κ₀ + 1) / (κ₀ * (ν₀ - p + 1))) • Λ₀) (ν₀ - p + 1) (x default)`. -/
theorem niwMarginalLikelihoodReal_unique {ι : Type*} [Unique ι] {p : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ ν₀ : ℝ} (hκ₀ : 0 < κ₀) {Λ₀ : Matrix (Fin p) (Fin p) ℝ}
    (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀) (x : ι → EuclideanSpace ℝ (Fin p)) :
    niwMarginalLikelihoodReal μ₀ κ₀ ν₀ Λ₀ x =
      multivariateTPDFReal μ₀ (((κ₀ + 1) / (κ₀ * (ν₀ - (p : ℝ) + 1))) • Λ₀)
        (ν₀ - (p : ℝ) + 1) (x default) := by
  set z : EuclideanSpace ℝ (Fin p) := x default
  set δ : ℝ := ν₀ - (p : ℝ) + 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set c : ℝ := (κ₀ + 1) / (κ₀ * δ)
  have hc : 0 < c := div_pos (by linarith) (mul_pos hκ₀ hδ)
  set V : Matrix (Fin p) (Fin p) ℝ := c • Λ₀
  have hV : V.PosDef := hΛ₀.smul hc
  have hmean : finiteMean ℝ x = z := by
    rw [finiteMean_eq_inv_smul_sum, Fintype.card_unique, Finset.univ_unique,
      Finset.sum_singleton]
    simp [z]
  have hscat : scatterMatrix x = 0 := by
    rw [scatterMatrix_def, Finset.univ_unique, Finset.sum_singleton, hmean]
    simp [z]
  have hscale : niwUpdateScale μ₀ κ₀ Λ₀ x =
      Λ₀ + Matrix.vecMulVec ((κ₀ / (κ₀ + 1)) • (z - μ₀).ofLp) (z - μ₀).ofLp := by
    rw [niwUpdateScale_def, Fintype.card_unique, hmean, hscat, add_zero]
    ext i j
    simp [Matrix.vecMulVec_apply]
  have hdet_upd : (niwUpdateScale μ₀ κ₀ Λ₀ x).det =
      Λ₀.det * (1 + (κ₀ / (κ₀ + 1)) * ⟪z - μ₀, Λ₀⁻¹.toEuclideanLin (z - μ₀)⟫) := by
    rw [hscale, det_add_vecMulVec hΛ₀.det_pos.ne'.isUnit]
    have hdot : (z - μ₀).ofLp ⬝ᵥ Λ₀⁻¹ *ᵥ ((κ₀ / (κ₀ + 1)) • (z - μ₀).ofLp) =
        (κ₀ / (κ₀ + 1)) * ⟪z - μ₀, Λ₀⁻¹.toEuclideanLin (z - μ₀)⟫ := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_apply_ofLp]
      simp [dotProduct_comm]
    rw [hdot]
  have hVinv : V⁻¹ = c⁻¹ • Λ₀⁻¹ := by
    simpa [Units.smul_def, V] using
      Matrix.inv_smul' Λ₀ (Units.mk0 c hc.ne') hΛ₀.det_pos.ne'.isUnit
  have hq_V : ⟪z - μ₀, V⁻¹.toEuclideanLin (z - μ₀)⟫ / δ =
      (κ₀ / (κ₀ + 1)) * ⟪z - μ₀, Λ₀⁻¹.toEuclideanLin (z - μ₀)⟫ := by
    rw [hVinv, map_smul, LinearMap.smul_apply, inner_smul_right]
    simp only [c]; field_simp [hκ₀.ne', hδ.ne']
  set q : ℝ := (κ₀ / (κ₀ + 1)) * ⟪z - μ₀, Λ₀⁻¹.toEuclideanLin (z - μ₀)⟫
  have hq0 : 0 ≤ q := by
    have hnn := (Matrix.isPositive_toEuclideanLin_iff.mpr hΛ₀.inv.posSemidef).inner_nonneg_right
      (z - μ₀)
    exact mul_nonneg (by positivity) hnn
  have h1q : 0 < 1 + q := by linarith
  have hdet_V : √V.det = c ^ ((p : ℝ) / 2) * √Λ₀.det := by
    rw [show V = c • Λ₀ from rfl, Matrix.det_smul, Fintype.card_fin,
      Real.sqrt_mul (pow_nonneg hc.le _), Real.sqrt_eq_rpow, ← Real.rpow_natCast c p,
      ← Real.rpow_mul hc.le]
    congr 2; ring
  have hΛ_pow : Λ₀.det ^ (ν₀ / 2) / (Λ₀.det * (1 + q)) ^ ((ν₀ + 1) / 2) =
      (√Λ₀.det)⁻¹ * (1 + q) ^ (-((ν₀ + 1) / 2)) := by
    rw [Real.mul_rpow hΛ₀.det_pos.le h1q.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hΛ₀.det_pos.le,
      Real.rpow_neg h1q.le]
    have hdiv : Λ₀.det ^ (ν₀ / 2) / Λ₀.det ^ ((ν₀ + 1) / 2) = Λ₀.det ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_sub hΛ₀.det_pos]; congr 1; ring
    rw [div_mul_eq_div_div, div_eq_mul_inv (Λ₀.det ^ (ν₀ / 2) / Λ₀.det ^ ((ν₀ + 1) / 2)), hdiv]
    congr 2; ring
  have hconst_pow : π ^ (-((p : ℝ) / 2)) * (κ₀ / (κ₀ + 1)) ^ ((p : ℝ) / 2) =
      ((δ * π) ^ ((p : ℝ) / 2) * c ^ ((p : ℝ) / 2))⁻¹ := by
    rw [← Real.mul_rpow (mul_pos hδ pi_pos).le hc.le,
      show δ * π * c = π * ((κ₀ + 1) / κ₀) by simp only [c]; field_simp [hκ₀.ne', hδ.ne'],
      Real.mul_rpow pi_pos.le (by positivity), mul_inv,
      ← Real.rpow_neg pi_pos.le,
      ← Real.inv_rpow (by positivity : 0 ≤ (κ₀ + 1) / κ₀), inv_div]
  rw [niwMarginalLikelihoodReal_def, Fintype.card_unique, niwUpdateKappa_def, niwUpdateNu_def,
    Nat.cast_one, one_mul, hdet_upd,
    multivariateGamma_div_multivariateGamma_add_half hν₀,
    multivariateTPDFReal_of_posDef μ₀ hδ hV z, hdet_V, hq_V]
  simp only [Fintype.card_fin]
  change π ^ (-((p : ℝ) / 2)) * (κ₀ / (κ₀ + 1)) ^ ((p : ℝ) / 2) *
      (Λ₀.det ^ (ν₀ / 2) / (Λ₀.det * (1 + q)) ^ ((ν₀ + 1) / 2)) *
      (Real.Gamma ((ν₀ + 1) / 2) / Real.Gamma (δ / 2)) =
    Real.Gamma ((δ + (p : ℝ)) / 2) /
      (Real.Gamma (δ / 2) * (δ * π) ^ ((p : ℝ) / 2) * (c ^ ((p : ℝ) / 2) * √Λ₀.det)) *
      (1 + q) ^ (-((δ + (p : ℝ)) / 2))
  rw [hΛ_pow, hconst_pow, show (δ + (p : ℝ)) / 2 = (ν₀ + 1) / 2 by dsimp [δ]; ring]
  have hgam_δ : Real.Gamma (δ / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hc_ne : c ^ ((p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hδπ_ne : (δ * π) ^ ((p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hδ pi_pos) _).ne'
  have hsqΛ_ne : √Λ₀.det ≠ 0 := (Real.sqrt_pos.mpr hΛ₀.det_pos).ne'
  field_simp [hgam_δ, hc_ne, hδπ_ne, hsqΛ_ne]

/-- **Student-$t$ predictive density marginalization**: integrating the multivariate Gaussian
density `N(z; μ, Σ)` against `niwMeasure μ₀ κ₀ ν₀ Λ₀` yields the multivariate Student-$t$
density with `ν₀ - p + 1` degrees of freedom, location `μ₀`, and scale
`((κ₀ + 1) / (κ₀ * (ν₀ - p + 1))) • Λ₀`. -/
theorem integral_niwMeasure_multivariateGaussianPDFReal {p : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ ν₀ : ℝ} (hκ₀ : 0 < κ₀) {Λ₀ : Matrix (Fin p) (Fin p) ℝ}
    (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀) (z : EuclideanSpace ℝ (Fin p)) :
    ∫ θ, multivariateGaussianPDFReal θ.1 (θ.2 : Matrix (Fin p) (Fin p) ℝ) z
        ∂(niwMeasure μ₀ κ₀ ν₀ Λ₀) =
      multivariateTPDFReal μ₀ (((κ₀ + 1) / (κ₀ * (ν₀ - (p : ℝ) + 1))) • Λ₀)
        (ν₀ - (p : ℝ) + 1) z := by
  have h1 := integral_niwMeasure_prod_gaussianPDFReal (ι := Unit) μ₀ hκ₀ hΛ₀ hν₀ (fun _ ↦ z)
  have h2 := niwMarginalLikelihoodReal_unique (ι := Unit) μ₀ hκ₀ hΛ₀ hν₀ (fun _ ↦ z)
  simpa using h1.trans h2

/-- **Measure-level NIW Student-$t$ marginalization**: drawing `(μ, Σ) ~ niwMeasure μ₀ κ₀ ν₀ Λ₀`
and then `z ~ multivariateGaussian μ Σ` has exact marginal distribution
`multivariateTMeasure μ₀ (((κ₀ + 1) / (κ₀ * (ν₀ - p + 1))) • Λ₀) (ν₀ - p + 1)`. -/
theorem bind_niwMeasure_multivariateGaussian {p : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin p)) {κ₀ ν₀ : ℝ} (hκ₀ : 0 < κ₀) {Λ₀ : Matrix (Fin p) (Fin p) ℝ}
    (hΛ₀ : Λ₀.PosDef) (hν₀ : (p : ℝ) - 1 < ν₀) :
    (niwMeasure μ₀ κ₀ ν₀ Λ₀).bind
        (fun θ ↦ multivariateGaussian θ.1 (θ.2 : Matrix (Fin p) (Fin p) ℝ)) =
      multivariateTMeasure μ₀ (((κ₀ + 1) / (κ₀ * (ν₀ - (p : ℝ) + 1))) • Λ₀)
        (ν₀ - (p : ℝ) + 1) := by
  have : IsProbabilityMeasure (niwMeasure μ₀ κ₀ ν₀ Λ₀) :=
    isProbabilityMeasure_niwMeasure μ₀ κ₀ hΛ₀ hν₀
  have hδ : 0 < ν₀ - (p : ℝ) + 1 := by linarith
  have hc : 0 < (κ₀ + 1) / (κ₀ * (ν₀ - (p : ℝ) + 1)) :=
    div_pos (by linarith) (mul_pos hκ₀ hδ)
  have hV : (((κ₀ + 1) / (κ₀ * (ν₀ - (p : ℝ) + 1))) • Λ₀).PosDef := hΛ₀.smul hc
  have hmeas_g : Measurable (fun θ :
      EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      multivariateGaussian θ.1 (θ.2 : Matrix (Fin p) (Fin p) ℝ)) :=
    measurable_multivariateGaussian.comp
      (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))
  have hmeas_pdf : Measurable (fun p_ :
      (EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) ×
        EuclideanSpace ℝ (Fin p) ↦
      multivariateGaussianPDF p_.1.1 (p_.1.2 : Matrix (Fin p) (Fin p) ℝ) p_.2) := by
    have hco : (fun p_ :
        (EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) ×
          EuclideanSpace ℝ (Fin p) ↦
        multivariateGaussianPDF p_.1.1 (p_.1.2 : Matrix (Fin p) (Fin p) ℝ) p_.2) =
        fun p_ ↦ ENNReal.ofReal ((2 * π) ^ (-(Fintype.card (Fin p) : ℝ) / 2) *
          (p_.1.2 : Matrix (Fin p) (Fin p) ℝ).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪p_.2 - p_.1.1,
            (p_.1.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (p_.2 - p_.1.1)⟫ / 2)) := by
      funext p_
      rw [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]
    have hdet : Measurable fun p_ :
        (EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) ×
          EuclideanSpace ℝ (Fin p) ↦ (p_.1.2 : Matrix (Fin p) (Fin p) ℝ).det :=
      (Continuous.matrix_det continuous_id).measurable.comp
        (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst))
    have hinvp : Measurable fun p_ :
        (EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) ×
          EuclideanSpace ℝ (Fin p) ↦ (p_.1.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ :=
      (measurable_matrix_inv p).comp
        (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst))
    have hquad : Measurable fun p_ :
        (EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) ×
          EuclideanSpace ℝ (Fin p) ↦
        ⟪p_.2 - p_.1.1, (p_.1.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (p_.2 - p_.1.1)⟫ :=
      continuous_inner.measurable.comp
        ((measurable_snd.sub (measurable_fst.comp measurable_fst)).prodMk
          ((continuous_toEuclideanLin_apply p).measurable.comp
            (hinvp.prodMk (measurable_snd.sub (measurable_fst.comp measurable_fst)))))
    rw [hco]
    fun_prop
  have hae_pd : ∀ᵐ θ ∂(niwMeasure μ₀ κ₀ ν₀ Λ₀), (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef := by
    have hset : MeasurableSet
        {θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
          ¬ (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef} :=
      ((measurableSet_posDefMatrix p).preimage measurable_snd).compl
    rw [ae_iff, niwMeasure_def, Measure.bind_apply hset (measurable_niwKernel μ₀ κ₀).aemeasurable]
    have hzero : (fun S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((multivariateGaussian μ₀ (κ₀⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ))).map (·, S))
          {θ | ¬ (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef}) =ᵐ[inverseWishartMeasure ν₀ Λ₀]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [ae_posDef_inverseWishartMeasure ν₀ Λ₀] with S hS
      rw [Measure.map_apply (by fun_prop) hset]
      have hempty : (Prod.mk · S) ⁻¹'
          {θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
            ¬ (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef} = ∅ := by
        ext μ; simp [hS]
      rw [hempty, measure_empty]
    rw [lintegral_congr_ae hzero, lintegral_zero]
  ext A hA
  rw [Measure.bind_apply hA hmeas_g.aemeasurable, multivariateTMeasure_eq_withDensity μ₀ hδ hV,
    withDensity_apply _ hA, ← lintegral_indicator hA]
  have h1 : (fun θ :
      EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      multivariateGaussian θ.1 (θ.2 : Matrix (Fin p) (Fin p) ℝ) A) =ᵐ[niwMeasure μ₀ κ₀ ν₀ Λ₀]
      fun θ ↦ ∫⁻ z, A.indicator (fun z ↦
        multivariateGaussianPDF θ.1 (θ.2 : Matrix (Fin p) (Fin p) ℝ) z) z ∂volume := by
    filter_upwards [hae_pd] with θ hθ
    rw [multivariateGaussian_eq_withDensity hθ θ.1, withDensity_apply _ hA,
      ← lintegral_indicator hA]
  rw [lintegral_congr_ae h1, lintegral_lintegral_swap]
  · refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ A
    · simp only [Set.indicator_of_mem hz]
      have hnonneg : ∀ θ :
          EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          0 ≤ multivariateGaussianPDFReal θ.1 (θ.2 : Matrix (Fin p) (Fin p) ℝ) z := fun θ ↦
        multivariateGaussianPDFReal_nonneg θ.1 _ z
      have hint_z : Integrable (fun θ :
          EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          multivariateGaussianPDFReal θ.1 (θ.2 : Matrix (Fin p) (Fin p) ℝ) z)
          (niwMeasure μ₀ κ₀ ν₀ Λ₀) := by
        have hpos : ∫ θ, multivariateGaussianPDFReal θ.1 (θ.2 : Matrix (Fin p) (Fin p) ℝ) z
            ∂(niwMeasure μ₀ κ₀ ν₀ Λ₀) ≠ 0 := by
          rw [integral_niwMeasure_multivariateGaussianPDFReal μ₀ hκ₀ hΛ₀ hν₀ z]
          exact (multivariateTPDFReal_pos μ₀ hδ hV z).ne'
        exact Integrable.of_integral_ne_zero hpos
      have hlint : ∫⁻ θ, multivariateGaussianPDF θ.1 (θ.2 : Matrix (Fin p) (Fin p) ℝ) z
          ∂(niwMeasure μ₀ κ₀ ν₀ Λ₀) = ENNReal.ofReal
            (∫ θ, multivariateGaussianPDFReal θ.1 (θ.2 : Matrix (Fin p) (Fin p) ℝ) z
              ∂(niwMeasure μ₀ κ₀ ν₀ Λ₀)) := by
        simp_rw [multivariateGaussianPDF_def]
        exact (ofReal_integral_eq_lintegral_ofReal hint_z (.of_forall hnonneg)).symm
      rw [hlint, integral_niwMeasure_multivariateGaussianPDFReal μ₀ hκ₀ hΛ₀ hν₀ z,
        multivariateTPDF_eq_ofReal]
    · simp [hz]
  · exact (hmeas_pdf.indicator (hA.preimage measurable_snd)).aemeasurable

end NIWPredictive

/-! ### Non-degenerate witness -/

section Witness

example :
    ∃ (μ₀ : EuclideanSpace ℝ (Fin 2)) (κ₀ ν₀ : ℝ) (Λ₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)),
      Λ₀ 0 1 ≠ 0 ∧ 0 < κ₀ ∧ (2 : ℝ) - 1 < ν₀ ∧ Λ₀.PosDef ∧
        (niwUpdateScale μ₀ κ₀ Λ₀ x).PosDef ∧
        0 < niwMarginalLikelihoodReal μ₀ κ₀ ν₀ Λ₀ x ∧
        ∫ θ, multivariateGaussianPDFReal θ.1 (θ.2 : Matrix (Fin 2) (Fin 2) ℝ) z
            ∂(niwMeasure μ₀ κ₀ ν₀ Λ₀) =
          multivariateTPDFReal μ₀ (((κ₀ + 1) / (κ₀ * (ν₀ - 1))) • Λ₀) (ν₀ - 1) z := by
  let μ₀ : EuclideanSpace ℝ (Fin 2) := 0
  let Λ₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then 2 else 3 else 1
  have hΛ₀ : Λ₀.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Λ₀], fun v hv ↦ ?_⟩
    have h01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Λ₀, Matrix.of_apply,
      star_trivial, Fin.isValue]
    norm_num
    rcases h01 with h0 | h1
    · have : 0 < v 0 ^ 2 := sq_pos_iff.mpr h0
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · have : 0 < v 1 ^ 2 := sq_pos_iff.mpr h1
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₁, x₂]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  refine ⟨μ₀, 1, 3, Λ₀, x, z, by norm_num [Λ₀], one_pos, by norm_num, hΛ₀,
    posDef_niwUpdateScale μ₀ zero_le_one hΛ₀ x,
    niwMarginalLikelihoodReal_pos μ₀ one_pos hΛ₀ (by norm_num) x, ?_⟩
  have h := integral_niwMeasure_multivariateGaussianPDFReal (ν₀ := 3) μ₀ one_pos hΛ₀
    (by norm_num) z
  simp only [Nat.cast_ofNat] at h
  rw [show (3 : ℝ) - 2 + 1 = 3 - 1 by norm_num] at h
  exact h

end Witness

end ProbabilityTheory
