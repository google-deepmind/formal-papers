module

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import TauCeti.Probability.Distributions.FisherSnedecor.Cdf
public import TauCeti.Probability.Distributions.MultivariateT.Moments

import TauCeti.Probability.Distributions.FisherSnedecor.ChiSquared
import TauCeti.Probability.Quantile

/-!
# Linear Covariance Shrinkage, Mahalanobis Calibration, and Intersection–Union Testing

This module develops linear covariance shrinkage, Mahalanobis distance geometry, exact
finite-sample Fisher–Snedecor calibration of multivariate-$t$ Mahalanobis forms and distances,
Fisher–Snedecor upper-tail $p$-values, and intersection–union (IUT) Type I error control:

1. **Linear covariance shrinkage (`covShrinkage`)**: convex combinations `(1 - lam) • S + lam • T`
   preserving symmetry, Hermitian structure, positive semidefiniteness, and strict positive
   definiteness when shrinking singular empirical covariances toward positive-definite baselines.
2. **Mahalanobis squared distance and distance (`mahalanobisSq`, `mahalanobisDist`)**:
   `mahalanobisSq μ S x = ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫_ℝ` and
   `mahalanobisDist S m x = √(mahalanobisForm S (x - m))` with reflexivity, symmetry,
   nonnegativity (`S.PosSemidef`), strict definiteness (`S.PosDef`), Euclidean specialization at
   `S = 1`, translation invariance, matrix-scaling homogeneity, and affine invariance under
   invertible `L`.
3. **Exact multivariate-$t$ Fisher–Snedecor calibration**: pushforward and `HasLaw` identifications
   of scale-normalized and covariance-normalized multivariate-$t$ Mahalanobis statistics with
   `TauCeti.Probability.fisherSnedecorMeasure`, alongside the multivariate Gaussian chi-squared
   baseline.
4. **Fisher–Snedecor upper-tail $p$-values and intersection–union testing**: general atomless
   calibration (`measureReal_one_sub_cdf_lt_eq`, `measureReal_one_sub_cdf_lt_le`), exact uniform
   `[0, 1]` calibration of `fisherSnedecorUpperTail` and `multivariateTMahalanobisPVal`, and
   penalty-free intersection–union Type I error control via `maxPValue` and
   `iut_max_pval_typeI_error_le`.
5. **Nontrivial `Fin 2` witnesses**: rank-1 singular PSD matrix stabilized into `PosDef` by
   `covShrinkage`, positive/negative Mahalanobis separation on `EuclideanSpace ℝ (Fin 2)`, and a
   `Fin 2` IUT witness showing `P.real {ω | maxPValue p ω < δ} ≤ δ` even when one component fails
   calibration.

## Main declarations

* `ProbabilityTheory.covShrinkage`, `ProbabilityTheory.isSymm_covShrinkage`,
  `ProbabilityTheory.isHermitian_covShrinkage`, `ProbabilityTheory.PosSemidef.covShrinkage`,
  `ProbabilityTheory.PosSemidef.posDef_covShrinkage_right`,
  `ProbabilityTheory.PosDef.posDef_covShrinkage_left`,
  `ProbabilityTheory.PosSemidef.isUnit_det_covShrinkage_right`,
  `ProbabilityTheory.PosDef.isUnit_det_covShrinkage_left`.
* `ProbabilityTheory.mahalanobisSq`, `ProbabilityTheory.mahalanobisSq_nonneg`,
  `ProbabilityTheory.mahalanobisSq_eq_zero_iff`, `ProbabilityTheory.mahalanobisSq_translate`,
  `ProbabilityTheory.mahalanobisSq_affine`, `ProbabilityTheory.mahalanobisDist`,
  `ProbabilityTheory.mahalanobisDist_eq_zero_iff`, `ProbabilityTheory.sq_mahalanobisDist`,
  `ProbabilityTheory.mahalanobisDist_translate`, `ProbabilityTheory.mahalanobisDist_affine`,
  `ProbabilityTheory.mahalanobisForm_smul_left`, `ProbabilityTheory.mahalanobisDist_smul_left`.
* `ProbabilityTheory.map_mahalanobisDist_sq_multivariateGaussian`,
  `ProbabilityTheory.hasLaw_mahalanobisDist_sq_multivariateGaussian`,
  `ProbabilityTheory.map_div_card_mahalanobisForm_multivariateTMeasure`,
  `ProbabilityTheory.hasLaw_div_card_mahalanobisForm_multivariateT`,
  `ProbabilityTheory.covMatrix_multivariateTMeasure_covScale`,
  `ProbabilityTheory.map_covScaled_mahalanobisForm_multivariateTMeasure`,
  `ProbabilityTheory.map_covScaled_mahalanobisDist_sq_multivariateTMeasure`,
  `ProbabilityTheory.hasLaw_covScaled_mahalanobisForm_multivariateT`,
  `ProbabilityTheory.hasLaw_covScaled_mahalanobisDist_sq_multivariateT`,
  `ProbabilityTheory.hasLaw_cov_mahalanobisSq_multivariateT`.
* `ProbabilityTheory.measureReal_one_sub_cdf_lt_eq`,
  `ProbabilityTheory.measureReal_one_sub_cdf_lt_le`,
  `ProbabilityTheory.fisherSnedecorUpperTail`, `ProbabilityTheory.multivariateTMahalanobisPVal`,
  `ProbabilityTheory.measureReal_fisherSnedecorUpperTail_lt_eq`,
  `ProbabilityTheory.measureReal_fisherSnedecorUpperTail_lt_le`,
  `ProbabilityTheory.measureReal_fisherSnedecorUpperTail_covScaled_multivariateT_lt_eq`,
  `ProbabilityTheory.measureReal_fisherSnedecorUpperTail_covScaled_multivariateT_lt_le`,
  `ProbabilityTheory.measureReal_multivariateTMahalanobisPVal_lt_eq`,
  `ProbabilityTheory.measureReal_multivariateTMahalanobisPVal_lt_le`,
  `ProbabilityTheory.measureReal_multivariateTMahalanobisPVal_cov_lt_eq`,
  `ProbabilityTheory.measureReal_multivariateTMahalanobisPVal_cov_lt_le`,
  `ProbabilityTheory.maxPValue`, `ProbabilityTheory.measureReal_maxPValue_lt_le`,
  `ProbabilityTheory.measureReal_maxPValue_lt_le_level`,
  `ProbabilityTheory.iut_max_pval_typeI_error_le`,
  `ProbabilityTheory.iut_max_pval_typeI_error_le_measurable`.
* `ProbabilityTheory.exists_fin2_covShrinkage_and_mahalanobisDist_witness`,
  `ProbabilityTheory.exists_fin2_iut_positive_and_negative_witness`.

## References

* Madhuparna Das, Soumya Banerjee, *Proof Perplexity: A Probabilistic Approach to Measuring
  non-triviality in Machine Generated Proofs*, arXiv:2610.22612 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Linear (Ledoit–Wolf-Type) Covariance Shrinkage -/

section CovShrinkage

variable {ι : Type*}

/-- Linear (Ledoit–Wolf-type) covariance shrinkage `(1 - lam) • S + lam • T` interpolating between
an empirical covariance matrix `S` and a target baseline matrix `T` with weight `lam : ℝ`. -/
def covShrinkage (lam : ℝ) (S T : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 - lam) • S + lam • T

/-- Unfolding lemma for `covShrinkage`. -/
theorem covShrinkage_def (lam : ℝ) (S T : Matrix ι ι ℝ) :
    covShrinkage lam S T = (1 - lam) • S + lam • T := rfl

/-- Entrywise evaluation of `covShrinkage`. -/
@[simp, grind =]
theorem covShrinkage_apply (lam : ℝ) (S T : Matrix ι ι ℝ) (i j : ι) :
    covShrinkage lam S T i j = (1 - lam) * S i j + lam * T i j := by
  simp [covShrinkage]

/-- At shrinkage weight `0`, `covShrinkage` returns `S`. -/
@[simp, grind =]
theorem covShrinkage_zero (S T : Matrix ι ι ℝ) : covShrinkage 0 S T = S := by
  simp [covShrinkage]

/-- At shrinkage weight `1`, `covShrinkage` returns the target `T`. -/
@[simp, grind =]
theorem covShrinkage_one (S T : Matrix ι ι ℝ) : covShrinkage 1 S T = T := by
  simp [covShrinkage]

/-- Shrinking `S` toward itself returns `S` for any weight `lam`. -/
@[simp, grind =]
theorem covShrinkage_self (lam : ℝ) (S : Matrix ι ι ℝ) : covShrinkage lam S S = S := by
  ext i j
  simp [covShrinkage]
  ring

/-- Linear covariance shrinkage preserves matrix symmetry for every real weight `lam`. -/
theorem isSymm_covShrinkage {S T : Matrix ι ι ℝ} (lam : ℝ) (hS : S.IsSymm) (hT : T.IsSymm) :
    (covShrinkage lam S T).IsSymm := by
  rw [covShrinkage_def]
  exact (hS.smul (1 - lam)).add (hT.smul lam)

/-- Linear covariance shrinkage preserves Hermitian symmetry for every real weight `lam`. -/
theorem isHermitian_covShrinkage {S T : Matrix ι ι ℝ} (lam : ℝ) (hS : S.IsHermitian)
    (hT : T.IsHermitian) : (covShrinkage lam S T).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm] at hS hT ⊢
  exact isSymm_covShrinkage lam hS hT

/-- Convex covariance shrinkage with `0 ≤ lam ≤ 1` preserves positive semidefiniteness. -/
theorem PosSemidef.covShrinkage {lam : ℝ} {S T : Matrix ι ι ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hS : S.PosSemidef) (hT : T.PosSemidef) :
    (ProbabilityTheory.covShrinkage lam S T).PosSemidef := by
  rw [covShrinkage_def]
  exact Matrix.PosSemidef.add (hS.smul (sub_nonneg.mpr h1)) (hT.smul h0)

/-- Shrinking a positive semidefinite matrix `S` toward a positive definite target `T` with weight
`0 < lam ≤ 1` yields a strictly positive definite matrix. -/
theorem PosSemidef.posDef_covShrinkage_right {lam : ℝ} {S T : Matrix ι ι ℝ} (h0 : 0 < lam)
    (h1 : lam ≤ 1) (hS : S.PosSemidef) (hT : T.PosDef) :
    (ProbabilityTheory.covShrinkage lam S T).PosDef := by
  rw [covShrinkage_def]
  exact Matrix.PosDef.posSemidef_add (hS.smul (sub_nonneg.mpr h1)) (hT.smul h0)

/-- Shrinking a positive definite matrix `S` toward a positive semidefinite target `T` with weight
`0 ≤ lam < 1` yields a strictly positive definite matrix. -/
theorem PosDef.posDef_covShrinkage_left {lam : ℝ} {S T : Matrix ι ι ℝ} (h0 : 0 ≤ lam)
    (h1 : lam < 1) (hS : S.PosDef) (hT : T.PosSemidef) :
    (ProbabilityTheory.covShrinkage lam S T).PosDef := by
  rw [covShrinkage_def]
  exact Matrix.PosDef.add_posSemidef (hS.smul (sub_pos.mpr h1)) (hT.smul h0)

section DetUnit

variable [Fintype ι] [DecidableEq ι]

/-- Positive-weight shrinkage toward a positive definite target has invertible determinant. -/
theorem PosSemidef.isUnit_det_covShrinkage_right {lam : ℝ} {S T : Matrix ι ι ℝ} (h0 : 0 < lam)
    (h1 : lam ≤ 1) (hS : S.PosSemidef) (hT : T.PosDef) :
    IsUnit (ProbabilityTheory.covShrinkage lam S T).det :=
  isUnit_iff_ne_zero.mpr (PosSemidef.posDef_covShrinkage_right h0 h1 hS hT).det_pos.ne'

/-- Sub-unit shrinkage of a positive definite matrix toward a positive semidefinite target has
invertible determinant. -/
theorem PosDef.isUnit_det_covShrinkage_left {lam : ℝ} {S T : Matrix ι ι ℝ} (h0 : 0 ≤ lam)
    (h1 : lam < 1) (hS : S.PosDef) (hT : T.PosSemidef) :
    IsUnit (ProbabilityTheory.covShrinkage lam S T).det :=
  isUnit_iff_ne_zero.mpr (PosDef.posDef_covShrinkage_left h0 h1 hS hT).det_pos.ne'

end DetUnit

end CovShrinkage

/-! ### 2. Mahalanobis Distance and Matrix-Scaling Laws -/

section MahalanobisDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **squared Mahalanobis distance** `⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫` between `μ` and
`x` on `EuclideanSpace ℝ ι` with respect to `S : Matrix ι ι ℝ`. -/
def mahalanobisSq (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫

/-- Unfolding lemma for `mahalanobisSq`. -/
theorem mahalanobisSq_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    mahalanobisSq μ S x = ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ := rfl

/-- Expresses `mahalanobisSq μ S x` as `mahalanobisForm S (x - μ)`. -/
theorem mahalanobisSq_eq_mahalanobisForm (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    mahalanobisSq μ S x = mahalanobisForm S (x - μ) := rfl

/-- At `x = μ`, `mahalanobisSq` evaluates to `0`. -/
@[simp, grind =]
theorem mahalanobisSq_self (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    mahalanobisSq μ S μ = 0 := by
  simp [mahalanobisSq]

/-- Symmetry of `mahalanobisSq` in `μ` and `x`. -/
theorem mahalanobisSq_symm (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    mahalanobisSq μ S x = mahalanobisSq x S μ := by
  rw [mahalanobisSq_eq_mahalanobisForm, mahalanobisSq_eq_mahalanobisForm, ← neg_sub x μ,
    mahalanobisForm_neg]

/-- At `S = 1`, `mahalanobisSq` equals `‖x - μ‖ ^ 2`. -/
@[simp, grind =]
theorem mahalanobisSq_one (μ x : EuclideanSpace ℝ ι) :
    mahalanobisSq μ (1 : Matrix ι ι ℝ) x = ‖x - μ‖ ^ 2 := by
  simp [mahalanobisSq_eq_mahalanobisForm]

/-- Nonnegativity of `mahalanobisSq` for any positive semidefinite matrix `S`. -/
theorem mahalanobisSq_nonneg {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (μ x : EuclideanSpace ℝ ι) : 0 ≤ mahalanobisSq μ S x :=
  inner_toEuclideanLin_nonneg_of_posSemidef hS.inv (x - μ)

/-- For positive definite `S`, `mahalanobisSq μ S x = 0` holds if and only if `x = μ`. -/
@[simp, grind =]
theorem mahalanobisSq_eq_zero_iff {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ x : EuclideanSpace ℝ ι) : mahalanobisSq μ S x = 0 ↔ x = μ := by
  rw [mahalanobisSq_eq_mahalanobisForm, mahalanobisForm_eq_zero_iff hS, sub_eq_zero]

/-- Translation invariance of `mahalanobisSq`. -/
@[simp, grind =]
theorem mahalanobisSq_translate (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (a x : EuclideanSpace ℝ ι) :
    mahalanobisSq (μ + a) S (x + a) = mahalanobisSq μ S x := by
  simp [mahalanobisSq_def, add_sub_add_right_eq_sub]

/-- The **Mahalanobis distance** `√(mahalanobisForm S (x - m))` from `m` to `x` on
`EuclideanSpace ℝ ι` with respect to `S : Matrix ι ι ℝ`. -/
def mahalanobisDist (S : Matrix ι ι ℝ) (m x : EuclideanSpace ℝ ι) : ℝ :=
  √(mahalanobisForm S (x - m))

/-- Unfolding lemma for `mahalanobisDist`. -/
theorem mahalanobisDist_def (S : Matrix ι ι ℝ) (m x : EuclideanSpace ℝ ι) :
    mahalanobisDist S m x = √(mahalanobisForm S (x - m)) := rfl

/-- Expresses `mahalanobisDist S m x` as `√(mahalanobisSq m S x)`. -/
theorem mahalanobisDist_eq_sqrt_mahalanobisSq (S : Matrix ι ι ℝ) (m x : EuclideanSpace ℝ ι) :
    mahalanobisDist S m x = √(mahalanobisSq m S x) := rfl

/-- The Mahalanobis distance from any point `m` to itself is `0`. -/
@[simp, grind =]
theorem mahalanobisDist_self (S : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    mahalanobisDist S m m = 0 := by
  simp [mahalanobisDist]

/-- Symmetry of the Mahalanobis distance: `mahalanobisDist S m x = mahalanobisDist S x m`. -/
theorem mahalanobisDist_symm (S : Matrix ι ι ℝ) (m x : EuclideanSpace ℝ ι) :
    mahalanobisDist S m x = mahalanobisDist S x m := by
  rw [mahalanobisDist_def, mahalanobisDist_def, ← neg_sub x m, mahalanobisForm_neg]

/-- Nonnegativity of `mahalanobisDist`. -/
theorem mahalanobisDist_nonneg (S : Matrix ι ι ℝ) (m x : EuclideanSpace ℝ ι) :
    0 ≤ mahalanobisDist S m x :=
  Real.sqrt_nonneg _

/-- For positive definite `S`, `mahalanobisDist S m x = 0` holds if and only if `x = m`. -/
@[simp, grind =]
theorem mahalanobisDist_eq_zero_iff {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m x : EuclideanSpace ℝ ι) : mahalanobisDist S m x = 0 ↔ x = m := by
  rw [mahalanobisDist_def, Real.sqrt_eq_zero (mahalanobisForm_nonneg hS (x - m)),
    mahalanobisForm_eq_zero_iff hS, sub_eq_zero]

/-- For positive definite `S` and `x ≠ m`, `0 < mahalanobisDist S m x`. -/
theorem mahalanobisDist_pos_of_ne {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {m x : EuclideanSpace ℝ ι} (hx : x ≠ m) : 0 < mahalanobisDist S m x :=
  lt_of_le_of_ne (mahalanobisDist_nonneg S m x)
    (Ne.symm ((mahalanobisDist_eq_zero_iff hS m x).not.mpr hx))

/-- For positive semidefinite `S`, squaring `mahalanobisDist S m x` recovers
`mahalanobisForm S (x - m)`. -/
theorem sq_mahalanobisDist_of_posSemidef {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (m x : EuclideanSpace ℝ ι) : mahalanobisDist S m x ^ 2 = mahalanobisForm S (x - m) :=
  Real.sq_sqrt (mahalanobisSq_nonneg hS m x)

/-- For positive definite `S`, squaring `mahalanobisDist S m x` recovers
`mahalanobisForm S (x - m)`. -/
theorem sq_mahalanobisDist {S : Matrix ι ι ℝ} (hS : S.PosDef) (m x : EuclideanSpace ℝ ι) :
    mahalanobisDist S m x ^ 2 = mahalanobisForm S (x - m) :=
  sq_mahalanobisDist_of_posSemidef hS.posSemidef m x

/-- At the identity matrix `S = 1`, `mahalanobisDist` reduces to the Euclidean norm `‖x - m‖`. -/
@[simp, grind =]
theorem mahalanobisDist_one (m x : EuclideanSpace ℝ ι) :
    mahalanobisDist (1 : Matrix ι ι ℝ) m x = ‖x - m‖ := by
  rw [mahalanobisDist_def, mahalanobisForm_one, Real.sqrt_sq (norm_nonneg _)]

/-- Translation invariance of `mahalanobisDist`. -/
@[simp, grind =]
theorem mahalanobisDist_translate (S : Matrix ι ι ℝ) (m a x : EuclideanSpace ℝ ι) :
    mahalanobisDist S (m + a) (x + a) = mahalanobisDist S m x := by
  simp [mahalanobisDist_def, add_sub_add_right_eq_sub]

/-- Positive scalar scaling of `S` scales `mahalanobisForm` by the reciprocal `c⁻¹`. -/
theorem mahalanobisForm_smul_left {c : ℝ} (hc : 0 < c) (S : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) :
    mahalanobisForm (c • S) y = c⁻¹ * mahalanobisForm S y := by
  have hinv : (c • S)⁻¹ = c⁻¹ • S⁻¹ := by
    by_cases hS : IsUnit S.det
    · refine Matrix.inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hc.ne', one_smul, Matrix.nonsing_inv_mul _ hS]
    · have hcS : ¬ IsUnit (c • S).det := by
        rw [Matrix.det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff, not_and_or]
        exact Or.inr fun h ↦ hS (isUnit_iff_ne_zero.mpr h)
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hcS, Matrix.nonsing_inv_apply_not_isUnit _ hS,
        smul_zero]
  have hlin : (c⁻¹ • S⁻¹).toEuclideanLin y = c⁻¹ • S⁻¹.toEuclideanLin y := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [mahalanobisForm_def, hinv, hlin, real_inner_smul_right, ← mahalanobisForm_def]

/-- Positive scalar scaling of `S` scales `mahalanobisSq` by `c⁻¹`. -/
theorem mahalanobisSq_smul_left {c : ℝ} (hc : 0 < c) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    mahalanobisSq μ (c • S) x = c⁻¹ * mahalanobisSq μ S x :=
  mahalanobisForm_smul_left hc S (x - μ)

/-- Positive scalar scaling of `S` scales `mahalanobisDist` by `(√c)⁻¹`. -/
theorem mahalanobisDist_smul_left {c : ℝ} (hc : 0 < c) (S : Matrix ι ι ℝ)
    (m x : EuclideanSpace ℝ ι) :
    mahalanobisDist (c • S) m x = (√c)⁻¹ * mahalanobisDist S m x := by
  rw [mahalanobisDist_def, mahalanobisForm_smul_left hc,
    Real.sqrt_mul (inv_nonneg.mpr hc.le), Real.sqrt_inv, ← mahalanobisDist_def]

/-- **Affine invariance of `mahalanobisSq`**: for any invertible matrix `L` (`IsUnit L.det`) and
translation `b`, transforming `x ↦ L x + b`, `μ ↦ L μ + b`, and `S ↦ L * S * L.transpose`
preserves `mahalanobisSq`. -/
theorem mahalanobisSq_affine {L S : Matrix ι ι ℝ} (hL : IsUnit L.det)
    (μ b x : EuclideanSpace ℝ ι) :
    mahalanobisSq (L.toEuclideanLin μ + b) (L * S * L.transpose) (L.toEuclideanLin x + b) =
      mahalanobisSq μ S x := by
  have hLT : IsUnit L.transpose.det := by simpa only [Matrix.det_transpose] using hL
  have hsub : (L.toEuclideanLin x + b) - (L.toEuclideanLin μ + b) = L.toEuclideanLin (x - μ) := by
    rw [map_sub]
    abel
  have hinv_aux : (L * S * L.transpose)⁻¹ = L.transpose⁻¹ * S⁻¹ * L⁻¹ := by
    by_cases hS : IsUnit S.det
    · refine Matrix.inv_eq_left_inv ?_
      calc
        (L.transpose⁻¹ * S⁻¹ * L⁻¹) * (L * S * L.transpose) =
            L.transpose⁻¹ * (S⁻¹ * (L⁻¹ * L) * S) * L.transpose := by
          simp only [Matrix.mul_assoc]
        _ = L.transpose⁻¹ * (S⁻¹ * S) * L.transpose := by
          rw [Matrix.nonsing_inv_mul _ hL, Matrix.mul_one]
        _ = L.transpose⁻¹ * L.transpose := by
          rw [Matrix.nonsing_inv_mul _ hS, Matrix.mul_one]
        _ = 1 := Matrix.nonsing_inv_mul _ hLT
    · have hLSL : ¬ IsUnit (L * S * L.transpose).det := by
        simp only [Matrix.det_mul, Matrix.det_transpose, isUnit_iff_ne_zero, mul_ne_zero_iff,
          not_and_or]
        exact Or.inl (Or.inr fun h ↦ hS (isUnit_iff_ne_zero.mpr h))
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hLSL,
        Matrix.nonsing_inv_apply_not_isUnit _ hS, Matrix.mul_zero, Matrix.zero_mul]
  have hinv : (L * S * L.transpose)⁻¹ = L⁻¹.transpose * S⁻¹ * L⁻¹ := by
    rwa [Matrix.transpose_nonsing_inv]
  rw [mahalanobisSq_def, hsub, hinv]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.inner_toEuclideanLin_toEuclideanLin L (L⁻¹.transpose * S⁻¹ * L⁻¹) (x - μ)).trans (by
      have hmul : L.transpose * (L⁻¹.transpose * S⁻¹ * L⁻¹) * L = S⁻¹ := by
        have h1 : L.transpose * L⁻¹.transpose = 1 := by
          rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hL, Matrix.transpose_one]
        calc
          L.transpose * (L⁻¹.transpose * S⁻¹ * L⁻¹) * L =
              (L.transpose * L⁻¹.transpose) * S⁻¹ * (L⁻¹ * L) := by
            simp only [Matrix.mul_assoc]
          _ = S⁻¹ := by
            rw [h1, Matrix.one_mul, Matrix.nonsing_inv_mul _ hL, Matrix.mul_one]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hmul]
      rfl)

/-- **Affine invariance of `mahalanobisDist`**: for any invertible matrix `L` (`IsUnit L.det`) and
translation `b`, transforming `x ↦ L x + b`, `m ↦ L m + b`, and `S ↦ L * S * L.transpose`
preserves `mahalanobisDist`. -/
theorem mahalanobisDist_affine {L S : Matrix ι ι ℝ} (hL : IsUnit L.det)
    (m b x : EuclideanSpace ℝ ι) :
    mahalanobisDist (L * S * L.transpose) (L.toEuclideanLin m + b) (L.toEuclideanLin x + b) =
      mahalanobisDist S m x := by
  rw [mahalanobisDist_eq_sqrt_mahalanobisSq, mahalanobisDist_eq_sqrt_mahalanobisSq,
    mahalanobisSq_affine hL]

end MahalanobisDist

/-! ### 3. Exact Multivariate-$t$ Calibration to Fisher–Snedecor $F_{q, \nu}$ Laws -/

section MultivariateTCalibration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma measurable_mahalanobisForm_sub {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ ι) :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ mahalanobisForm S (x - m)) := by
  have hm : Measurable (mahalanobisForm S) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]
    fun_prop
  exact hm.comp (measurable_id.sub measurable_const)

private lemma measurable_mahalanobisDist_sq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ ι) :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ mahalanobisDist S m x ^ 2) := by
  rw [funext (sq_mahalanobisDist hS m)]
  exact measurable_mahalanobisForm_sub hS m

/-- **Gaussian Mahalanobis distance-squared baseline**: pushing `multivariateGaussian m V`
(`V.PosDef`) forward along `x ↦ mahalanobisDist V m x ^ 2` yields
`chiSquaredMeasure (Fintype.card ι)`. -/
theorem map_mahalanobisDist_sq_multivariateGaussian {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (m : EuclideanSpace ℝ ι) :
    (multivariateGaussian m V).map (fun x ↦ mahalanobisDist V m x ^ 2) =
      chiSquaredMeasure (Fintype.card ι) := by
  have hshift : (multivariateGaussian m V).map (fun x ↦ x - m) = multivariateGaussian 0 V := by
    simpa [sub_eq_add_neg] using map_affine_multivariateGaussian m hV.posSemidef 1 (-m)
  have hcomp : (fun x ↦ mahalanobisDist V m x ^ 2) =
      mahalanobisForm V ∘ (fun x : EuclideanSpace ℝ ι ↦ x - m) :=
    funext (sq_mahalanobisDist hV m)
  have hm : Measurable (mahalanobisForm V) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hV)]
    fun_prop
  rw [hcomp, ← Measure.map_map hm (by fun_prop), hshift,
    map_mahalanobisForm_multivariateGaussian_zero hV]

/-- Random-vector `HasLaw` form of
`ProbabilityTheory.map_mahalanobisDist_sq_multivariateGaussian`. -/
theorem hasLaw_mahalanobisDist_sq_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ}
    (hV : V.PosDef) (hX : HasLaw X (multivariateGaussian m V) P) :
    HasLaw (fun ω ↦ mahalanobisDist V m (X ω) ^ 2) (chiSquaredMeasure (Fintype.card ι)) P :=
  (HasLaw.mk (measurable_mahalanobisDist_sq hV m).aemeasurable
    (map_mahalanobisDist_sq_multivariateGaussian hV m)).fun_comp hX

/-- **Exact scale-matrix Fisher–Snedecor calibration of a multivariate-$t$ law**: for `0 < ν`,
positive definite `S`, and nonempty `ι`, pushing `multivariateTMeasure m S ν` forward along
`x ↦ mahalanobisForm S (x - m) / (Fintype.card ι : ℝ)` yields
`fisherSnedecorMeasure (Fintype.card ι) ν`. -/
theorem map_div_card_mahalanobisForm_multivariateTMeasure [Nonempty ι] {ν : ℝ} (hν : 0 < ν)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    (multivariateTMeasure m S ν).map
        (fun x ↦ mahalanobisForm S (x - m) / (Fintype.card ι : ℝ)) =
      fisherSnedecorMeasure (Fintype.card ι) ν := by
  have hq : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmeasG : Measurable (mahalanobisForm S) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]
    fun_prop
  have hmeasF : Measurable (fun x : EuclideanSpace ℝ ι ↦
      mahalanobisForm S (x - m) / (Fintype.card ι : ℝ)) :=
    (hmeasG.comp (measurable_id.sub measurable_const)).div_const _
  have _ : IsProbabilityMeasure (chiSquaredMeasure ν) :=
    isProbabilityMeasure_chiSquaredMeasure hν.le
  rw [multivariateTMeasure_of_posSemidef m hν hS.posSemidef,
    Measure.map_map hmeasF (by fun_prop)]
  have hae : ((fun x : EuclideanSpace ℝ ι ↦ mahalanobisForm S (x - m) / (Fintype.card ι : ℝ)) ∘
        fun z : EuclideanSpace ℝ ι × ℝ ↦ m + √(ν / z.2) • z.1)
      =ᵐ[(multivariateGaussian 0 S).prod (chiSquaredMeasure ν)]
      (fun z : EuclideanSpace ℝ ι × ℝ ↦
        mahalanobisForm S z.1 / (Fintype.card ι : ℝ) / (z.2 / ν)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_pos_chiSquaredMeasure hν)] with z hz
    have hdiv : 0 ≤ ν / z.2 := (div_pos hν hz).le
    simp only [Function.comp_apply, add_sub_cancel_left, mahalanobisForm_smul, Real.sq_sqrt hdiv]
    field_simp [hq.ne', hν.ne', hz.ne']
  rw [Measure.map_congr hae]
  have hprod : ((multivariateGaussian 0 S).map (mahalanobisForm S)).prod (chiSquaredMeasure ν) =
      ((multivariateGaussian 0 S).prod (chiSquaredMeasure ν)).map
        (Prod.map (mahalanobisForm S) id) := by
    rw [← Measure.map_id (μ := chiSquaredMeasure ν),
      Measure.map_prod_map _ _ hmeasG measurable_id, Measure.map_id]
  have hcomp : (fun z : EuclideanSpace ℝ ι × ℝ ↦
        mahalanobisForm S z.1 / (Fintype.card ι : ℝ) / (z.2 / ν)) =
      (fun w : ℝ × ℝ ↦ w.1 / (Fintype.card ι : ℝ) / (w.2 / ν)) ∘
        Prod.map (mahalanobisForm S) id := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (hmeasG.prodMap measurable_id), ← hprod,
    map_mahalanobisForm_multivariateGaussian_zero hS, map_scaled_div_chiSquaredMeasure hq hν]

/-- Random-vector `HasLaw` form of
`ProbabilityTheory.map_div_card_mahalanobisForm_multivariateTMeasure`. -/
theorem hasLaw_div_card_mahalanobisForm_multivariateT [Nonempty ι] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {ν : ℝ} (hν : 0 < ν) (hS : S.PosDef)
    (hX : HasLaw X (multivariateTMeasure m S ν) P) :
    HasLaw (fun ω ↦ mahalanobisForm S (X ω - m) / (Fintype.card ι : ℝ))
      (fisherSnedecorMeasure (Fintype.card ι) ν) P :=
  (HasLaw.mk ((measurable_mahalanobisForm_sub hS m).div_const _).aemeasurable
    (map_div_card_mahalanobisForm_multivariateTMeasure hν hS m)).fun_comp hX

/-- **Covariance-matched scale parametrization**: for `2 < ν` and positive semidefinite `V`,
choosing scale matrix `S = ((ν - 2) / ν) • V` yields `covMatrix (multivariateTMeasure m S ν) = V`.
-/
@[simp, grind =]
theorem covMatrix_multivariateTMeasure_covScale {ν : ℝ} (hν : 2 < ν) {V : Matrix ι ι ℝ}
    (hV : V.PosSemidef) (m : EuclideanSpace ℝ ι) :
    covMatrix (multivariateTMeasure m (((ν - 2) / ν) • V) ν) = V := by
  have hν0 : 0 < ν := lt_trans zero_lt_two hν
  have hν2 : 0 < ν - 2 := sub_pos.mpr hν
  rw [covMatrix_multivariateTMeasure hν (hV.smul (div_pos hν2 hν0).le), smul_smul]
  have hmul : ν / (ν - 2) * ((ν - 2) / ν) = 1 := by
    field_simp [hν0.ne', hν2.ne']
  rw [hmul, one_smul]

/-- **Exact covariance-matrix Fisher–Snedecor calibration of a multivariate-$t$ Mahalanobis form**:
for `2 < ν`, positive definite covariance `V`, and nonempty `ι`, pushing
`multivariateTMeasure m (((ν - 2) / ν) • V) ν` forward along
`x ↦ (ν / ((Fintype.card ι : ℝ) * (ν - 2))) * mahalanobisForm V (x - m)` yields
`fisherSnedecorMeasure (Fintype.card ι) ν`. -/
theorem map_covScaled_mahalanobisForm_multivariateTMeasure [Nonempty ι] {ν : ℝ} (hν : 2 < ν)
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (m : EuclideanSpace ℝ ι) :
    (multivariateTMeasure m (((ν - 2) / ν) • V) ν).map
        (fun x ↦ (ν / ((Fintype.card ι : ℝ) * (ν - 2))) * mahalanobisForm V (x - m)) =
      fisherSnedecorMeasure (Fintype.card ι) ν := by
  have hν0 : 0 < ν := lt_trans zero_lt_two hν
  have hν2 : 0 < ν - 2 := sub_pos.mpr hν
  have hc : 0 < (ν - 2) / ν := div_pos hν2 hν0
  have hq : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS : (((ν - 2) / ν) • V).PosDef := hV.smul hc
  have hfun : (fun x ↦ (ν / ((Fintype.card ι : ℝ) * (ν - 2))) * mahalanobisForm V (x - m)) =
      (fun x ↦ mahalanobisForm (((ν - 2) / ν) • V) (x - m) / (Fintype.card ι : ℝ)) := by
    funext x
    rw [mahalanobisForm_smul_left hc]
    field_simp [hν0.ne', hν2.ne', hq.ne']
  rw [hfun]
  exact map_div_card_mahalanobisForm_multivariateTMeasure hν0 hS m

/-- Distance-squared form of
`ProbabilityTheory.map_covScaled_mahalanobisForm_multivariateTMeasure`. -/
theorem map_covScaled_mahalanobisDist_sq_multivariateTMeasure [Nonempty ι] {ν : ℝ} (hν : 2 < ν)
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (m : EuclideanSpace ℝ ι) :
    (multivariateTMeasure m (((ν - 2) / ν) • V) ν).map
        (fun x ↦ (ν / ((Fintype.card ι : ℝ) * (ν - 2))) * mahalanobisDist V m x ^ 2) =
      fisherSnedecorMeasure (Fintype.card ι) ν := by
  have hfun : (fun x ↦ (ν / ((Fintype.card ι : ℝ) * (ν - 2))) * mahalanobisDist V m x ^ 2) =
      (fun x ↦ (ν / ((Fintype.card ι : ℝ) * (ν - 2))) * mahalanobisForm V (x - m)) := by
    funext x
    rw [sq_mahalanobisDist hV]
  rw [hfun]
  exact map_covScaled_mahalanobisForm_multivariateTMeasure hν hV m

/-- Random-vector `HasLaw` form of
`ProbabilityTheory.map_covScaled_mahalanobisForm_multivariateTMeasure`. -/
theorem hasLaw_covScaled_mahalanobisForm_multivariateT [Nonempty ι] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι}
    {V : Matrix ι ι ℝ} {ν : ℝ} (hν : 2 < ν) (hV : V.PosDef)
    (hX : HasLaw X (multivariateTMeasure m (((ν - 2) / ν) • V) ν) P) :
    HasLaw (fun ω ↦ (ν / ((Fintype.card ι : ℝ) * (ν - 2))) * mahalanobisForm V (X ω - m))
      (fisherSnedecorMeasure (Fintype.card ι) ν) P :=
  (HasLaw.mk ((measurable_mahalanobisForm_sub hV m).const_mul _).aemeasurable
    (map_covScaled_mahalanobisForm_multivariateTMeasure hν hV m)).fun_comp hX

/-- Random-vector `HasLaw` form of
`ProbabilityTheory.map_covScaled_mahalanobisDist_sq_multivariateTMeasure`. -/
theorem hasLaw_covScaled_mahalanobisDist_sq_multivariateT [Nonempty ι] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι}
    {V : Matrix ι ι ℝ} {ν : ℝ} (hν : 2 < ν) (hV : V.PosDef)
    (hX : HasLaw X (multivariateTMeasure m (((ν - 2) / ν) • V) ν) P) :
    HasLaw (fun ω ↦ (ν / ((Fintype.card ι : ℝ) * (ν - 2))) * mahalanobisDist V m (X ω) ^ 2)
      (fisherSnedecorMeasure (Fintype.card ι) ν) P :=
  (HasLaw.mk ((measurable_mahalanobisDist_sq hV m).const_mul _).aemeasurable
    (map_covScaled_mahalanobisDist_sq_multivariateTMeasure hν hV m)).fun_comp hX

/-- **Covariance-parameterized multivariate-$t$ Fisher–Snedecor calibration**: if `X` has law
`multivariateTMeasure μ S ν` (`2 < ν`, `S.PosDef`, `[Nonempty ι]`) and
`V = (ν / (ν - 2)) • S` is its covariance matrix, then
`ν / ((Fintype.card ι : ℝ) * (ν - 2)) * mahalanobisSq μ V (X ω)` has law
`fisherSnedecorMeasure (Fintype.card ι) ν`. -/
theorem hasLaw_cov_mahalanobisSq_multivariateT [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι}
    {S V : Matrix ι ι ℝ} {ν : ℝ} (hν : 2 < ν) (hS : S.PosDef)
    (hV : V = (ν / (ν - 2)) • S) (hX : HasLaw X (multivariateTMeasure μ S ν) P) :
    HasLaw (fun ω ↦ (ν / ((Fintype.card ι : ℝ) * (ν - 2))) * mahalanobisSq μ V (X ω))
      (fisherSnedecorMeasure (Fintype.card ι) ν) P := by
  have hν0 : 0 < ν := lt_trans zero_lt_two hν
  have hν2 : 0 < ν - 2 := sub_pos.mpr hν
  have hq : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlaw : HasLaw (fun ω ↦ mahalanobisForm S (X ω - μ) / (Fintype.card ι : ℝ))
      (fisherSnedecorMeasure (Fintype.card ι) ν) P :=
    hasLaw_div_card_mahalanobisForm_multivariateT hν0 hS hX
  have hfun : (fun ω ↦ (ν / ((Fintype.card ι : ℝ) * (ν - 2))) * mahalanobisSq μ V (X ω)) =
      (fun ω ↦ mahalanobisForm S (X ω - μ) / (Fintype.card ι : ℝ)) := by
    funext ω
    rw [hV, mahalanobisSq_smul_left (div_pos hν0 hν2), mahalanobisSq_eq_mahalanobisForm]
    field_simp [hν0.ne', hν2.ne', hq.ne']
  rwa [hfun]

end MultivariateTCalibration

/-! ### 4. Fisher–Snedecor Upper-Tail $p$-Values and Intersection–Union (IUT) Control -/

section PValuesAndIUT

/-- **Exact uniform calibration for atomless probability laws on `ℝ`**: for any atomless
probability measure `μ : Measure ℝ` (`[IsProbabilityMeasure μ] [NullSingletonClass μ]`) and any
level `δ ∈ [0, 1]`, `μ.real {t | 1 - cdf μ t < δ} = δ`. -/
theorem measureReal_one_sub_cdf_lt_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {t : ℝ | 1 - cdf μ t < δ} = δ := by
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ0
  · have hempty : {t : ℝ | 1 - cdf μ t < 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht ↦
        not_lt_of_ge (sub_nonneg.mpr (cdf_le_one μ t)) ht
    rw [hempty, measureReal_empty]
  · have hset : {t : ℝ | 1 - cdf μ t < δ} = ({t : ℝ | cdf μ t ≤ 1 - δ})ᶜ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      constructor <;> intro h <;> linarith
    have h1 : 1 - δ < 1 := by linarith
    have hsub : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
    have hcl : MeasurableSet {t : ℝ | cdf μ t ≤ 1 - δ} :=
      (isClosed_Iic.preimage (Measure.continuous_cdf_of_noAtoms μ)).measurableSet
    rw [hset, probReal_compl_eq_one_sub hcl, measureReal_def,
      Measure.cdf_sublevel_measure μ (1 - δ) h1, ENNReal.toReal_ofReal hsub]
    ring

/-- **Type I error bound for upper-tail `1 - cdf μ` under an atomless probability law**: for any
`μ : Measure ℝ` (`[IsProbabilityMeasure μ] [NullSingletonClass μ]`), random variable `T` with law
`μ`, and `0 ≤ δ`, `P.real {ω | 1 - cdf μ (T ω) < δ} ≤ δ` (with equality for `δ ∈ [0, 1]`). -/
theorem measureReal_one_sub_cdf_lt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hT : HasLaw T μ P) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | 1 - cdf μ (T ω) < δ} ≤ δ := by
  have _ : IsProbabilityMeasure P := hT.isProbabilityMeasure
  rcases le_or_gt δ 1 with hδ1 | hδ1
  · have hmeas : MeasurableSet {t : ℝ | 1 - cdf μ t < δ} :=
      measurableSet_lt (measurable_const.sub (monotone_cdf μ).measurable) measurable_const
    rw [show {ω | 1 - cdf μ (T ω) < δ} = T ⁻¹' {t : ℝ | 1 - cdf μ t < δ} from rfl,
      ← map_measureReal_apply_of_aemeasurable hT.aemeasurable hmeas, hT.map_eq]
    exact (measureReal_one_sub_cdf_lt_eq μ ⟨hδ, hδ1⟩).le
  · calc
      P.real {ω | 1 - cdf μ (T ω) < δ} ≤ P.real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ δ := hδ1.le

/-- The **Fisher–Snedecor upper-tail survival (or $p$-value) function**
`1 - cdf (fisherSnedecorMeasure q ν) t`. -/
def fisherSnedecorUpperTail (q ν t : ℝ) : ℝ :=
  1 - cdf (fisherSnedecorMeasure q ν) t

/-- Unfolding lemma for `fisherSnedecorUpperTail`. -/
theorem fisherSnedecorUpperTail_def (q ν t : ℝ) :
    fisherSnedecorUpperTail q ν t = 1 - cdf (fisherSnedecorMeasure q ν) t := rfl

/-- Measurability of `fisherSnedecorUpperTail q ν`. -/
@[fun_prop]
theorem measurable_fisherSnedecorUpperTail (q ν : ℝ) :
    Measurable (fisherSnedecorUpperTail q ν) :=
  measurable_const.sub (monotone_cdf (fisherSnedecorMeasure q ν)).measurable

/-- The Fisher–Snedecor upper-tail function takes values in `[0, 1]` for all parameters. -/
theorem fisherSnedecorUpperTail_mem_Icc (q ν t : ℝ) :
    fisherSnedecorUpperTail q ν t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (cdf_le_one _ t), sub_le_self 1 (cdf_nonneg _ t)⟩

/-- `fisherSnedecorUpperTail q ν` is antitone in the threshold `t`. -/
theorem antitone_fisherSnedecorUpperTail (q ν : ℝ) :
    Antitone (fisherSnedecorUpperTail q ν) :=
  fun _ _ h ↦ sub_le_sub_left (monotone_cdf _ h) 1

/-- On the nonpositive half-line `t ≤ 0`, `fisherSnedecorUpperTail q ν t = 1` when `0 < q` and
`0 < ν`. -/
@[simp, grind =]
theorem fisherSnedecorUpperTail_of_nonpos {q ν t : ℝ} (hq : 0 < q) (hν : 0 < ν) (ht : t ≤ 0) :
    fisherSnedecorUpperTail q ν t = 1 := by
  rw [fisherSnedecorUpperTail_def, cdf_fisherSnedecorMeasure_eq hq hν t, ite_eq_left ht, sub_zero]

/-- **Calibrated multivariate-$t$ Mahalanobis $p$-value**:
`fisherSnedecorUpperTail q ν (ν / (q * (ν - 2)) * mahalanobisSq μ S x)`. -/
def multivariateTMahalanobisPVal {ι : Type*} [Fintype ι] [DecidableEq ι] (q ν : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  fisherSnedecorUpperTail q ν (ν / (q * (ν - 2)) * mahalanobisSq μ S x)

/-- Unfolding lemma for `multivariateTMahalanobisPVal`. -/
theorem multivariateTMahalanobisPVal_def {ι : Type*} [Fintype ι] [DecidableEq ι] (q ν : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateTMahalanobisPVal q ν μ S x =
      fisherSnedecorUpperTail q ν (ν / (q * (ν - 2)) * mahalanobisSq μ S x) := rfl

/-- `multivariateTMahalanobisPVal` takes values in `[0, 1]` for all parameters. -/
theorem multivariateTMahalanobisPVal_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] (q ν : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateTMahalanobisPVal q ν μ S x ∈ Set.Icc (0 : ℝ) 1 :=
  fisherSnedecorUpperTail_mem_Icc q ν _

/-- At `x = μ` with `0 < q` and `0 < ν`, `multivariateTMahalanobisPVal` equals `1`. -/
@[simp, grind =]
theorem multivariateTMahalanobisPVal_self {ι : Type*} [Fintype ι] [DecidableEq ι] {q ν : ℝ}
    (hq : 0 < q) (hν : 0 < ν) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateTMahalanobisPVal q ν μ S μ = 1 := by
  rw [multivariateTMahalanobisPVal_def, mahalanobisSq_self, mul_zero]
  exact fisherSnedecorUpperTail_of_nonpos hq hν le_rfl

/-- Antitonicity of `multivariateTMahalanobisPVal` in `mahalanobisSq`. -/
theorem multivariateTMahalanobisPVal_le_of_mahalanobisSq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q ν : ℝ} (hq : 0 < q) (hν : 2 < ν) {μ₁ μ₂ x₁ x₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ}
    (hle : mahalanobisSq μ₁ S₁ x₁ ≤ mahalanobisSq μ₂ S₂ x₂) :
    multivariateTMahalanobisPVal q ν μ₂ S₂ x₂ ≤ multivariateTMahalanobisPVal q ν μ₁ S₁ x₁ := by
  have hc : 0 ≤ ν / (q * (ν - 2)) :=
    div_nonneg (lt_trans zero_lt_two hν).le (mul_nonneg hq.le (sub_pos.mpr hν).le)
  exact antitone_fisherSnedecorUpperTail q ν (mul_le_mul_of_nonneg_left hle hc)

/-- Measurability of `multivariateTMahalanobisPVal q ν μ S` when `S.PosDef`. -/
@[fun_prop]
theorem measurable_multivariateTMahalanobisPVal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q ν : ℝ) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Measurable (multivariateTMahalanobisPVal q ν μ S) :=
  (measurable_fisherSnedecorUpperTail q ν).comp
    ((measurable_mahalanobisForm_sub hS μ).const_mul _)

/-- Measurability of `multivariateTMahalanobisPVal q ν μ S` for general `S` (finite-dimensional
quadratic form). -/
theorem measurable_multivariateTMahalanobisPVal_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q ν : ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable (multivariateTMahalanobisPVal q ν μ S) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦
      ν / (q * (ν - 2)) * mahalanobisSq μ S x) := by
    have hlin : Continuous (fun x : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin (x - μ)) :=
      S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
    exact continuous_const.mul ((continuous_id.sub continuous_const).inner hlin)
  exact (measurable_fisherSnedecorUpperTail q ν).comp hcont.measurable

private lemma nullSingletonClass_fisherSnedecorMeasure (q ν : ℝ) :
    NullSingletonClass (fisherSnedecorMeasure q ν) := by
  rw [fisherSnedecorMeasure_eq_withDensity]
  infer_instance

/-- **Exact uniform calibration of Fisher–Snedecor upper-tail $p$-values**: if `T` has law
`fisherSnedecorMeasure q ν` (`0 < q`, `0 < ν`), then for every level `δ ∈ [0, 1]`,
`P.real {ω | fisherSnedecorUpperTail q ν (T ω) < δ} = δ`. -/
theorem measureReal_fisherSnedecorUpperTail_lt_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℝ} {q ν δ : ℝ} (hq : 0 < q) (hν : 0 < ν)
    (hT : HasLaw T (fisherSnedecorMeasure q ν) P) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | fisherSnedecorUpperTail q ν (T ω) < δ} = δ := by
  have _ : IsProbabilityMeasure (fisherSnedecorMeasure q ν) :=
    isProbabilityMeasure_fisherSnedecorMeasure hq hν
  have _ : IsProbabilityMeasure P := hT.isProbabilityMeasure
  have _ : NullSingletonClass (fisherSnedecorMeasure q ν) :=
    nullSingletonClass_fisherSnedecorMeasure q ν
  have hmeas : MeasurableSet {t : ℝ | fisherSnedecorUpperTail q ν t < δ} :=
    measurableSet_lt (measurable_fisherSnedecorUpperTail q ν) measurable_const
  rw [show {ω | fisherSnedecorUpperTail q ν (T ω) < δ} =
        T ⁻¹' {t : ℝ | fisherSnedecorUpperTail q ν t < δ} from rfl,
    ← map_measureReal_apply_of_aemeasurable hT.aemeasurable hmeas, hT.map_eq]
  exact measureReal_one_sub_cdf_lt_eq (fisherSnedecorMeasure q ν) hδ

/-- **Fisher–Snedecor upper-tail Type I error bound**: if `T` has law `fisherSnedecorMeasure q ν`
(`0 < q`, `0 < ν`) and `0 ≤ δ`, then `P.real {ω | fisherSnedecorUpperTail q ν (T ω) < δ} ≤ δ`. -/
theorem measureReal_fisherSnedecorUpperTail_lt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℝ} {q ν δ : ℝ} (hq : 0 < q) (hν : 0 < ν)
    (hT : HasLaw T (fisherSnedecorMeasure q ν) P) (hδ : 0 ≤ δ) :
    P.real {ω | fisherSnedecorUpperTail q ν (T ω) < δ} ≤ δ := by
  have _ : IsProbabilityMeasure (fisherSnedecorMeasure q ν) :=
    isProbabilityMeasure_fisherSnedecorMeasure hq hν
  have _ : NullSingletonClass (fisherSnedecorMeasure q ν) :=
    nullSingletonClass_fisherSnedecorMeasure q ν
  exact measureReal_one_sub_cdf_lt_le hT hδ

/-- **Exact null calibration of covariance-scaled multivariate-$t$ Mahalanobis $p$-values**:
under `HasLaw X (multivariateTMeasure m (((ν - 2) / ν) • V) ν) P` (`2 < ν`, `V.PosDef`,
`[Nonempty ι]`), for every `δ ∈ [0, 1]`, the calibrated Fisher–Snedecor $p$-value rejects with
exact probability `δ`. -/
theorem measureReal_fisherSnedecorUpperTail_covScaled_multivariateT_lt_eq
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ} {ν δ : ℝ}
    (hν : 2 < ν) (hV : V.PosDef)
    (hX : HasLaw X (multivariateTMeasure m (((ν - 2) / ν) • V) ν) P)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | fisherSnedecorUpperTail (Fintype.card ι) ν
        ((ν / ((Fintype.card ι : ℝ) * (ν - 2))) * mahalanobisDist V m (X ω) ^ 2) < δ} = δ :=
  measureReal_fisherSnedecorUpperTail_lt_eq (Nat.cast_pos.mpr Fintype.card_pos)
    (lt_trans zero_lt_two hν) (hasLaw_covScaled_mahalanobisDist_sq_multivariateT hν hV hX) hδ

/-- **Type I error bound for covariance-scaled multivariate-$t$ Mahalanobis $p$-values**:
under `HasLaw X (multivariateTMeasure m (((ν - 2) / ν) • V) ν) P` (`2 < ν`, `V.PosDef`,
`[Nonempty ι]`), for every `0 ≤ δ`, the calibrated Fisher–Snedecor $p$-value rejects with
probability at most `δ`. -/
theorem measureReal_fisherSnedecorUpperTail_covScaled_multivariateT_lt_le
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ} {ν δ : ℝ}
    (hν : 2 < ν) (hV : V.PosDef)
    (hX : HasLaw X (multivariateTMeasure m (((ν - 2) / ν) • V) ν) P) (hδ : 0 ≤ δ) :
    P.real {ω | fisherSnedecorUpperTail (Fintype.card ι) ν
        ((ν / ((Fintype.card ι : ℝ) * (ν - 2))) * mahalanobisDist V m (X ω) ^ 2) < δ} ≤ δ :=
  measureReal_fisherSnedecorUpperTail_lt_le (Nat.cast_pos.mpr Fintype.card_pos)
    (lt_trans zero_lt_two hν) (hasLaw_covScaled_mahalanobisDist_sq_multivariateT hν hV hX) hδ

/-- **Exact null calibration for `multivariateTMahalanobisPVal`**: under
`HasLaw X (multivariateTMeasure μ (((ν - 2) / ν) • S) ν) P` (`2 < ν`, `S.PosDef`,
`[Nonempty ι]`), for every `δ ∈ [0, 1]`,
`P.real {ω | multivariateTMahalanobisPVal (Fintype.card ι) ν μ S (X ω) < δ} = δ`. -/
theorem measureReal_multivariateTMahalanobisPVal_lt_eq
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {ν δ : ℝ}
    (hν : 2 < ν) (hS : S.PosDef)
    (hX : HasLaw X (multivariateTMeasure μ (((ν - 2) / ν) • S) ν) P)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | multivariateTMahalanobisPVal (Fintype.card ι) ν μ S (X ω) < δ} = δ :=
  measureReal_fisherSnedecorUpperTail_lt_eq (Nat.cast_pos.mpr Fintype.card_pos)
    (lt_trans zero_lt_two hν) (hasLaw_covScaled_mahalanobisForm_multivariateT hν hS hX) hδ

/-- **Type I error bound for `multivariateTMahalanobisPVal`**: under
`HasLaw X (multivariateTMeasure μ (((ν - 2) / ν) • S) ν) P` (`2 < ν`, `S.PosDef`,
`[Nonempty ι]`), for every `0 ≤ δ`,
`P.real {ω | multivariateTMahalanobisPVal (Fintype.card ι) ν μ S (X ω) < δ} ≤ δ`. -/
theorem measureReal_multivariateTMahalanobisPVal_lt_le
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {ν δ : ℝ}
    (hν : 2 < ν) (hS : S.PosDef)
    (hX : HasLaw X (multivariateTMeasure μ (((ν - 2) / ν) • S) ν) P) (hδ : 0 ≤ δ) :
    P.real {ω | multivariateTMahalanobisPVal (Fintype.card ι) ν μ S (X ω) < δ} ≤ δ :=
  measureReal_fisherSnedecorUpperTail_lt_le (Nat.cast_pos.mpr Fintype.card_pos)
    (lt_trans zero_lt_two hν) (hasLaw_covScaled_mahalanobisForm_multivariateT hν hS hX) hδ

/-- **Exact null calibration for covariance-parameterized `multivariateTMahalanobisPVal`**: if `X`
has law `multivariateTMeasure μ S ν` (`2 < ν`, `S.PosDef`, `[Nonempty ι]`) with covariance
`V = (ν / (ν - 2)) • S`, then for every `δ ∈ [0, 1]`,
`P.real {ω | multivariateTMahalanobisPVal (Fintype.card ι) ν μ V (X ω) < δ} = δ`. -/
theorem measureReal_multivariateTMahalanobisPVal_cov_lt_eq
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S V : Matrix ι ι ℝ} {ν δ : ℝ}
    (hν : 2 < ν) (hS : S.PosDef) (hV : V = (ν / (ν - 2)) • S)
    (hX : HasLaw X (multivariateTMeasure μ S ν) P) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | multivariateTMahalanobisPVal (Fintype.card ι) ν μ V (X ω) < δ} = δ :=
  measureReal_fisherSnedecorUpperTail_lt_eq (Nat.cast_pos.mpr Fintype.card_pos)
    (lt_trans zero_lt_two hν) (hasLaw_cov_mahalanobisSq_multivariateT hν hS hV hX) hδ

/-- **Type I error bound for covariance-parameterized `multivariateTMahalanobisPVal`**: if `X` has
law `multivariateTMeasure μ S ν` (`2 < ν`, `S.PosDef`, `[Nonempty ι]`) with covariance
`V = (ν / (ν - 2)) • S`, then for every `0 ≤ δ`,
`P.real {ω | multivariateTMahalanobisPVal (Fintype.card ι) ν μ V (X ω) < δ} ≤ δ`. -/
theorem measureReal_multivariateTMahalanobisPVal_cov_lt_le
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S V : Matrix ι ι ℝ} {ν δ : ℝ}
    (hν : 2 < ν) (hS : S.PosDef) (hV : V = (ν / (ν - 2)) • S)
    (hX : HasLaw X (multivariateTMeasure μ S ν) P) (hδ : 0 ≤ δ) :
    P.real {ω | multivariateTMahalanobisPVal (Fintype.card ι) ν μ V (X ω) < δ} ≤ δ :=
  measureReal_fisherSnedecorUpperTail_lt_le (Nat.cast_pos.mpr Fintype.card_pos)
    (lt_trans zero_lt_two hν) (hasLaw_cov_mahalanobisSq_multivariateT hν hS hV hX) hδ

section IntersectionUnion

variable {C : Type*} [Fintype C] [Nonempty C]

/-- **Intersection–Union (IUT) maximum $p$-value aggregator** over a nonempty finite index set `C`:
`Finset.univ.sup' Finset.univ_nonempty p`. -/
def maxPValue (p : C → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty p

/-- Unfolding lemma for `maxPValue`. -/
theorem maxPValue_def (p : C → ℝ) :
    maxPValue p = Finset.univ.sup' Finset.univ_nonempty p := rfl

/-- Every component $p$-value `p c` is bounded above by `maxPValue p`. -/
theorem le_maxPValue (p : C → ℝ) (c : C) : p c ≤ maxPValue p :=
  Finset.le_sup' p (Finset.mem_univ c)

/-- `maxPValue p` is strictly below a threshold `δ` if and only if every component `p c` is
strictly below `δ` (intersection rejection region). -/
@[simp, grind =]
theorem maxPValue_lt_iff (p : C → ℝ) (δ : ℝ) :
    maxPValue p < δ ↔ ∀ c, p c < δ := by
  rw [maxPValue_def, Finset.sup'_lt_iff]
  simp

/-- `maxPValue p` is at most `δ` if and only if every component `p c` is at most `δ`. -/
@[simp, grind =]
theorem maxPValue_le_iff (p : C → ℝ) (δ : ℝ) :
    maxPValue p ≤ δ ↔ ∀ c, p c ≤ δ := by
  rw [maxPValue_def, Finset.sup'_le_iff]
  simp

/-- **Intersection–Union (IUT) monotonicity bound**: for any finite measure `P`, family of
component $p$-values `p : C → Ω → ℝ`, and true-null component `c₀ : C`, the probability that
`maxPValue` falls below `δ` never exceeds the marginal rejection probability of component `c₀`
alone. -/
theorem measureReal_maxPValue_lt_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (p : C → Ω → ℝ) (c₀ : C) (δ : ℝ) :
    P.real {ω | maxPValue (fun c ↦ p c ω) < δ} ≤ P.real {ω | p c₀ ω < δ} :=
  measureReal_mono fun ω hω ↦ (maxPValue_lt_iff (fun c ↦ p c ω) δ).mp hω c₀

/-- **Penalty-free Intersection–Union (IUT) Type I error control**: under any finite measure `P` for
which at least one component `c₀ : C` satisfies `P.real {ω | p c₀ ω < δ} ≤ δ`, rejecting the union
null when `maxPValue (fun c ↦ p c ω) < δ` controls the Type I error rate at level `δ` with zero
multiplicity or Bonferroni penalty. -/
theorem measureReal_maxPValue_lt_le_level {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : C → Ω → ℝ} {c₀ : C} {δ : ℝ}
    (hc₀ : P.real {ω | p c₀ ω < δ} ≤ δ) :
    P.real {ω | maxPValue (fun c ↦ p c ω) < δ} ≤ δ :=
  (measureReal_maxPValue_lt_le P p c₀ δ).trans hc₀

/-- **Intersection–Union Test (IUT) Type I error theorem**: if there exists at least one cluster
`c₀ : C` whose component $p$-value satisfies `P.real {ω | p c₀ ω < δ} ≤ δ`, then
`P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun c ↦ p c ω) < δ} ≤ δ`. -/
theorem iut_max_pval_typeI_error_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : C → Ω → ℝ} {δ : ℝ} (hne : (Finset.univ : Finset C).Nonempty)
    (hnull : ∃ c₀ : C, P.real {ω | p c₀ ω < δ} ≤ δ) :
    P.real {ω | Finset.univ.sup' hne (fun c ↦ p c ω) < δ} ≤ δ := by
  obtain ⟨c₀, hc₀⟩ := hnull
  exact (measureReal_maxPValue_lt_le P p c₀ δ).trans hc₀

/-- **Measurable Intersection–Union Test (IUT) Type I error theorem**: explicit measurability
certificate for `{ω | Finset.univ.sup' hne (fun c ↦ p c ω) < δ}` together with the Type I error
bound `P.real {ω | Finset.univ.sup' hne (fun c ↦ p c ω) < δ} ≤ δ`. -/
theorem iut_max_pval_typeI_error_le_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : C → Ω → ℝ} {δ : ℝ} (hne : (Finset.univ : Finset C).Nonempty)
    (hp : ∀ c, Measurable (p c))
    (hnull : ∃ c₀ : C, P.real {ω | p c₀ ω < δ} ≤ δ) :
    MeasurableSet {ω | Finset.univ.sup' hne (fun c ↦ p c ω) < δ} ∧
      P.real {ω | Finset.univ.sup' hne (fun c ↦ p c ω) < δ} ≤ δ := by
  have hset : {ω | Finset.univ.sup' hne (fun c ↦ p c ω) < δ} =
      ⋂ c : C, {ω | p c ω < δ} := by
    ext ω
    simp [Finset.sup'_lt_iff]
  have hmeas : MeasurableSet {ω | Finset.univ.sup' hne (fun c ↦ p c ω) < δ} := by
    rw [hset]
    exact MeasurableSet.iInter fun c ↦ measurableSet_lt (hp c) measurable_const
  exact ⟨hmeas, iut_max_pval_typeI_error_le hne hnull⟩

end IntersectionUnion

end PValuesAndIUT

/-! ### 5. Nontrivial `Fin 2` Covariance-Shrinkage, Mahalanobis, and IUT Witnesses -/

section NonVacuityWitnesses

/-- Concrete two-dimensional witness on `EuclideanSpace ℝ (Fin 2)`: exhibits a rank-1 positive
semidefinite empirical covariance matrix `S = diag(1, 0)` that is singular (`S.det = 0`,
`¬ S.PosDef`), stabilized by `covShrinkage (1 / 2) S 1` into a strictly positive definite matrix
with positive determinant, together with distinct points attaining Mahalanobis distances `0` and
strictly positive value. -/
theorem exists_fin2_covShrinkage_and_mahalanobisDist_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (m x : EuclideanSpace ℝ (Fin 2)),
        S.PosSemidef ∧ S.det = 0 ∧ ¬ S.PosDef ∧
        (covShrinkage (1 / 2 : ℝ) S 1).PosDef ∧
        0 < (covShrinkage (1 / 2 : ℝ) S 1).det ∧
        x ≠ m ∧
        mahalanobisDist (covShrinkage (1 / 2 : ℝ) S 1) m m = 0 ∧
        0 < mahalanobisDist (covShrinkage (1 / 2 : ℝ) S 1) m x := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, toLp 2 ![1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let m : EuclideanSpace ℝ (Fin 2) := 0
  let x : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 1]
  have hS_psd : S.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS_det : S.det = 0 := by
    simp [S, Matrix.det_diagonal, Fin.prod_univ_two]
  have hS_not_pd : ¬ S.PosDef := fun hpd ↦ (ne_of_gt hpd.det_pos) hS_det
  have h_sh_pd : (covShrinkage (1 / 2 : ℝ) S 1).PosDef :=
    PosSemidef.posDef_covShrinkage_right (by norm_num) (by norm_num) hS_psd Matrix.PosDef.one
  have hx_ne : x ≠ m := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [x, m] at h0
  exact ⟨hnt, S, m, x, hS_psd, hS_det, hS_not_pd, h_sh_pd, h_sh_pd.det_pos, hx_ne,
    mahalanobisDist_self _ m, mahalanobisDist_pos_of_ne h_sh_pd hx_ne⟩

/-- Concrete two-cluster IUT positive and negative witness on `Fin 2`: under a nontrivial Bernoulli
probability measure (`Measure.dirac false / 2 + Measure.dirac true / 2`), exhibits a calibrated
null cluster `c = 0` (`P.real {ω | p 0 ω < 1 / 4} = 0 ≤ 1 / 4`), an uncalibrated alternative
cluster `c = 1` (`P.real {ω | p 1 ω < 1 / 4} = 1 > 1 / 4`, negative witness showing marginal
violation), and confirms that `maxPValue` controls Type I error (`P.real {ω | maxPValue p ω < 1 / 4}
≤ 1 / 4`). -/
theorem exists_fin2_iut_positive_and_negative_witness :
    Nontrivial (Fin 2) ∧
      ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (p : Fin 2 → Bool → ℝ),
        P.real {ω | p 0 ω < 1 / 4} ≤ 1 / 4 ∧
        1 / 4 < P.real {ω | p 1 ω < 1 / 4} ∧
        P.real {ω | maxPValue (fun c ↦ p c ω) < 1 / 4} ≤ 1 / 4 := by
  let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let p : Fin 2 → Bool → ℝ := fun c _ ↦ if c = 0 then 1 / 2 else 0
  have h0_set : {ω : Bool | p 0 ω < 1 / 4} = ∅ := by
    ext ω
    norm_num [p]
  have h1_set : {ω : Bool | p 1 ω < 1 / 4} = Set.univ := by
    ext ω
    norm_num [p]
  have h0 : P.real {ω | p 0 ω < 1 / 4} ≤ 1 / 4 := by
    rw [h0_set, measureReal_empty]
    norm_num
  have h1 : 1 / 4 < P.real {ω | p 1 ω < 1 / 4} := by
    rw [h1_set, probReal_univ]
    norm_num
  have hmax : P.real {ω | maxPValue (fun c ↦ p c ω) < 1 / 4} ≤ 1 / 4 :=
    measureReal_maxPValue_lt_le_level h0
  exact ⟨inferInstance, P, hP_prob, p, h0, h1, hmax⟩

end NonVacuityWitnesses

end ProbabilityTheory

end
