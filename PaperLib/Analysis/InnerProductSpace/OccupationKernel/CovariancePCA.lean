module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Matrix.PosDef

/-!
# Finite-Rank Empirical Covariance Operators, Centered Gram KPCA, and Reconstruction Error

This module develops finite-rank empirical covariance operators, centered Gram kernel PCA (KPCA)
spectral reduction, and Hoffman reconstruction error in real inner product and Hilbert spaces,
verified in Lean under standard Lean axioms.

## Main declarations

* `PaperLib.Matrix.uniformAveragingMatrix`, `PaperLib.Matrix.centerGram`,
  `PaperLib.Matrix.centerGram_eq_one_sub_mul`, `PaperLib.Matrix.centerGram_eq_sub_one_mul`,
  `PaperLib.Matrix.IsHermitian.centerGram`, `PaperLib.Matrix.PosSemidef.centerGram`,
  `PaperLib.Matrix.uniformAveragingMatrix_mul_centerGram`,
  `PaperLib.Matrix.sum_eq_zero_of_centerGram_mulVec_eq`: uniform averaging and double-centering
  operators on real matrices, symmetry, positive semidefiniteness preservation, and zero-sum
  eigenvector property.
* `PaperLib.InnerProductSpace.familyMean`, `PaperLib.InnerProductSpace.centeredFeature`,
  `PaperLib.InnerProductSpace.sum_centeredFeature_eq_zero`,
  `PaperLib.InnerProductSpace.gram_centeredFeature_eq_centerGram`: empirical feature means,
  centered features, and equality between the centered Gram matrix and the Gram matrix of centered
  features.
* `PaperLib.InnerProductSpace.featureCovOp`,
  `PaperLib.InnerProductSpace.isSelfAdjoint_featureCovOp`,
  `PaperLib.InnerProductSpace.isPositive_featureCovOp`,
  `PaperLib.InnerProductSpace.range_featureCovOp_le_span`,
  `PaperLib.InnerProductSpace.finrank_range_featureCovOp_le`,
  `PaperLib.InnerProductSpace.finrank_range_featureCovOp_le_sub_one`,
  `PaperLib.InnerProductSpace.mem_span_of_featureCovOp_apply_eq`,
  `PaperLib.InnerProductSpace.featureCovOpRestrict`,
  `PaperLib.InnerProductSpace.featureCovOpRestrictEigenbasis`,
  `PaperLib.InnerProductSpace.featureCovOpRestrictEigenvalues`: finite-rank empirical covariance
  operator, self-adjointness, positivity, range bounds, nonzero-eigenvector span, and
  finite-dimensional spectral diagonalization on `Submodule.span ℝ (Set.range φ)`.
* `PaperLib.InnerProductSpace.norm_sum_smul_sq_eq_dotProduct_gram`,
  `PaperLib.InnerProductSpace.gram_mulVec_eq_zero_iff_sum_smul_eq_zero`,
  `PaperLib.InnerProductSpace.mulVec_matrixForm_of_featureCovOp_apply_eq`,
  `PaperLib.InnerProductSpace.featureCovOp_sum_smul_eq_of_gram_mulVec_eq`,
  `PaperLib.InnerProductSpace.exists_gram_eigenvector_decomp_of_mulVec_sq_eq`,
  `PaperLib.InnerProductSpace.sum_smul_centeredFeature_eq_of_centerGram_mulVec_eq`,
  `PaperLib.InnerProductSpace.orthonormal_sum_smul_of_gram_eigenvectors`,
  `PaperLib.InnerProductSpace.orthonormal_sum_smul_of_centerGram_eigenvectors`,
  `PaperLib.InnerProductSpace.spectralEigenfunctions`,
  `PaperLib.InnerProductSpace.orthonormal_spectralEigenfunctions`: exact Gram-matrix spectral
  reduction and canonical orthonormal KPCA eigenfunction construction.
* `PaperLib.InnerProductSpace.finiteSpan`, `PaperLib.InnerProductSpace.hoffmanRecError`,
  `PaperLib.InnerProductSpace.hoffmanRecError_eq_inner`,
  `PaperLib.InnerProductSpace.hoffmanRecError_eq_norm_sq_sub_starProjection`,
  `PaperLib.InnerProductSpace.hoffmanRecError_nonneg`,
  `PaperLib.InnerProductSpace.hoffmanRecError_eq_zero_iff`,
  `PaperLib.InnerProductSpace.norm_sq_sub_familyMean_eq`,
  `PaperLib.InnerProductSpace.inner_sub_familyMean_sum_smul_eq`: finite-span submodule with
  unconditional orthogonal projection, Hoffman reconstruction error, orthogonal projection distance
  formula, and four-term centered Gram inner-product expansion.
* `PaperLib.InnerProductSpace.positive_witness_featureCovOp_finTwo`,
  `PaperLib.InnerProductSpace.negative_witness_featureCovOp_zero_eigenvalue_not_mem_span`: concrete
  positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Springer US, 2004, https://doi.org/10.1007/978-1-4419-9096-9.
* G. Blanchard, O. Bousquet, and L. Zwald, *Statistical properties of kernel principal component
  analysis*, Machine Learning 66 (2006), no. 2–3, 259–294,
  https://doi.org/10.1007/s10994-006-6895-9.
* J. B. Conway, *A Course in Functional Analysis*, Springer New York, 1985,
  https://doi.org/10.1007/978-1-4757-3828-5.
* V. I. Paulsen and M. Raghupathi, *An Introduction to the Theory of Reproducing Kernel Hilbert
  Spaces*, Cambridge University Press, 2016, https://doi.org/10.1017/cbo9781316219232.
* B. Schölkopf, A. Smola, and K.-R. Müller, *Nonlinear Component Analysis as a Kernel Eigenvalue
  Problem*, Neural Computation 10 (1998), no. 5, 1299–1319,
  https://doi.org/10.1162/089976698300017467.
* Zachary Morrison, Benjamin P. Russo, Yingzhao Lian, Rushikesh Kamalapurkar, *Fault Detection
  via Occupation Kernel Principal Component Analysis*, arXiv:2303.11138 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Matrix

open _root_.Matrix

/-- The uniform `ι × ι` averaging matrix `J` with every entry equal to `(Fintype.card ι : ℝ)⁻¹`. -/
def uniformAveragingMatrix (ι : Type*) [Fintype ι] : _root_.Matrix ι ι ℝ :=
  _root_.Matrix.of fun _ _ ↦ ((Fintype.card ι : ℝ)⁻¹)

section AveragingAndCentering

variable {ι : Type*} [Fintype ι]

/-- Definitional expansion of `PaperLib.Matrix.uniformAveragingMatrix`. -/
theorem uniformAveragingMatrix_def :
    uniformAveragingMatrix ι = _root_.Matrix.of fun _ _ ↦ ((Fintype.card ι : ℝ)⁻¹) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.uniformAveragingMatrix`. -/
@[simp, grind =]
theorem uniformAveragingMatrix_apply (i j : ι) :
    uniformAveragingMatrix ι i j = (Fintype.card ι : ℝ)⁻¹ := by
  rfl

/-- Entrywise evaluation of `uniformAveragingMatrix ι *ᵥ α`. -/
theorem uniformAveragingMatrix_mulVec (α : ι → ℝ) (i : ι) :
    (uniformAveragingMatrix ι *ᵥ α) i = (Fintype.card ι : ℝ)⁻¹ * ∑ j, α j := by
  simp [mulVec, dotProduct, uniformAveragingMatrix_apply, ← Finset.mul_sum]

/-- `uniformAveragingMatrix ι` is symmetric. -/
theorem isSymm_uniformAveragingMatrix : (uniformAveragingMatrix ι).IsSymm := by
  ext i j
  simp

/-- `uniformAveragingMatrix ι` is Hermitian. -/
theorem isHermitian_uniformAveragingMatrix : (uniformAveragingMatrix ι).IsHermitian :=
  isHermitian_iff_isSymm.mpr isSymm_uniformAveragingMatrix

section Nonempty

variable [Nonempty ι]

/-- When `ι` is nonempty, `uniformAveragingMatrix ι` is idempotent (`J * J = J`). -/
theorem uniformAveragingMatrix_mul_self :
    uniformAveragingMatrix ι * uniformAveragingMatrix ι = uniformAveragingMatrix ι := by
  ext i j
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [_root_.Matrix.mul_apply]
  simp only [uniformAveragingMatrix_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- When `ι` is nonempty, `1 - uniformAveragingMatrix ι` is idempotent. -/
theorem one_sub_uniformAveragingMatrix_mul_self [DecidableEq ι] :
    (1 - uniformAveragingMatrix ι) * (1 - uniformAveragingMatrix ι) =
      1 - uniformAveragingMatrix ι := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, uniformAveragingMatrix_mul_self]
  abel

/-- When `ι` is nonempty, `(uniformAveragingMatrix ι - 1) * (uniformAveragingMatrix ι - 1)`
equals `1 - uniformAveragingMatrix ι`. -/
theorem uniformAveragingMatrix_sub_one_mul_self [DecidableEq ι] :
    (uniformAveragingMatrix ι - 1) * (uniformAveragingMatrix ι - 1) =
      1 - uniformAveragingMatrix ι := by
  rw [← neg_sub (1 : _root_.Matrix ι ι ℝ) (uniformAveragingMatrix ι), neg_mul_neg]
  exact one_sub_uniformAveragingMatrix_mul_self

/-- When `ι` is nonempty, `J * (1 - J) = 0`. -/
theorem uniformAveragingMatrix_mul_one_sub [DecidableEq ι] :
    uniformAveragingMatrix ι * (1 - uniformAveragingMatrix ι) = 0 := by
  rw [mul_sub, mul_one, uniformAveragingMatrix_mul_self, sub_self]

/-- When `ι` is nonempty, `(1 - J) * J = 0`. -/
theorem one_sub_uniformAveragingMatrix_mul [DecidableEq ι] :
    (1 - uniformAveragingMatrix ι) * uniformAveragingMatrix ι = 0 := by
  rw [sub_mul, one_mul, uniformAveragingMatrix_mul_self, sub_self]

end Nonempty

/-- The double-centered Gram matrix `K - J * K - K * J + J * K * J`, where `J` is
`uniformAveragingMatrix ι`. -/
def centerGram (K : _root_.Matrix ι ι ℝ) : _root_.Matrix ι ι ℝ :=
  K - uniformAveragingMatrix ι * K - K * uniformAveragingMatrix ι +
    uniformAveragingMatrix ι * K * uniformAveragingMatrix ι

/-- Definitional expansion of `PaperLib.Matrix.centerGram`. -/
theorem centerGram_def (K : _root_.Matrix ι ι ℝ) :
    centerGram K = K - uniformAveragingMatrix ι * K - K * uniformAveragingMatrix ι +
      uniformAveragingMatrix ι * K * uniformAveragingMatrix ι := by
  rfl

/-- Entrywise double-sum formula for `PaperLib.Matrix.centerGram`. -/
theorem centerGram_apply (K : _root_.Matrix ι ι ℝ) (i j : ι) :
    centerGram K i j =
      K i j - (Fintype.card ι : ℝ)⁻¹ * ∑ k, K k j -
        (Fintype.card ι : ℝ)⁻¹ * ∑ l, K i l +
        ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ∑ k, ∑ l, K k l := by
  simp only [centerGram_def, _root_.Matrix.add_apply, _root_.Matrix.sub_apply,
    _root_.Matrix.mul_apply, uniformAveragingMatrix_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k l ↦ K l k)]
  ring

/-- `centerGram K` factors as `(1 - J) * K * (1 - J)`. -/
theorem centerGram_eq_one_sub_mul [DecidableEq ι] (K : _root_.Matrix ι ι ℝ) :
    centerGram K = (1 - uniformAveragingMatrix ι) * K * (1 - uniformAveragingMatrix ι) := by
  simp only [centerGram_def, sub_mul, mul_sub, one_mul, mul_one]
  abel

/-- `centerGram K` factors as `(J - 1) * K * (J - 1)`. -/
theorem centerGram_eq_sub_one_mul [DecidableEq ι] (K : _root_.Matrix ι ι ℝ) :
    centerGram K = (uniformAveragingMatrix ι - 1) * K * (uniformAveragingMatrix ι - 1) := by
  simp only [centerGram_eq_one_sub_mul, sub_mul, mul_sub, one_mul, mul_one]
  abel

/-- Double-centering preserves Hermitian symmetry. -/
theorem IsHermitian.centerGram {K : _root_.Matrix ι ι ℝ} (hK : K.IsHermitian) :
    (centerGram K).IsHermitian := by
  classical
  rw [centerGram_eq_one_sub_mul]
  have hJ : (1 - uniformAveragingMatrix ι).IsHermitian :=
    isHermitian_one.sub isHermitian_uniformAveragingMatrix
  have hconj := isHermitian_conjTranspose_mul_mul (1 - uniformAveragingMatrix ι) hK
  rwa [hJ.eq] at hconj

/-- Double-centering preserves positive semidefiniteness. -/
theorem PosSemidef.centerGram {K : _root_.Matrix ι ι ℝ} (hK : K.PosSemidef) :
    (centerGram K).PosSemidef := by
  classical
  rw [centerGram_eq_one_sub_mul]
  have hJ : (1 - uniformAveragingMatrix ι).IsHermitian :=
    isHermitian_one.sub isHermitian_uniformAveragingMatrix
  have hpsd := hK.conjTranspose_mul_mul_same (1 - uniformAveragingMatrix ι)
  rwa [hJ.eq] at hpsd

section NonemptyCenterGram

variable [Nonempty ι]

/-- When `ι` is nonempty, `uniformAveragingMatrix ι * centerGram K = 0`. -/
theorem uniformAveragingMatrix_mul_centerGram (K : _root_.Matrix ι ι ℝ) :
    uniformAveragingMatrix ι * centerGram K = 0 := by
  classical
  rw [centerGram_eq_one_sub_mul, ← _root_.Matrix.mul_assoc, ← _root_.Matrix.mul_assoc,
    uniformAveragingMatrix_mul_one_sub, _root_.Matrix.zero_mul, _root_.Matrix.zero_mul]

/-- When `ι` is nonempty, `centerGram K * uniformAveragingMatrix ι = 0`. -/
theorem centerGram_mul_uniformAveragingMatrix (K : _root_.Matrix ι ι ℝ) :
    centerGram K * uniformAveragingMatrix ι = 0 := by
  classical
  rw [centerGram_eq_one_sub_mul, _root_.Matrix.mul_assoc, one_sub_uniformAveragingMatrix_mul,
    _root_.Matrix.mul_zero]

/-- Any eigenvector of `centerGram K` with a nonzero eigenvalue has zero coordinate sum. -/
theorem sum_eq_zero_of_centerGram_mulVec_eq {K : _root_.Matrix ι ι ℝ} {α : ι → ℝ} {lam : ℝ}
    (h : centerGram K *ᵥ α = lam • α) (hlam : lam ≠ 0) : ∑ i, α i = 0 := by
  have hmul := congrArg (uniformAveragingMatrix ι *ᵥ ·) h
  rw [mulVec_mulVec, uniformAveragingMatrix_mul_centerGram, zero_mulVec, mulVec_smul] at hmul
  have hzero : uniformAveragingMatrix ι *ᵥ α = 0 :=
    (smul_eq_zero.mp hmul.symm).resolve_left hlam
  have hi₀ := congrFun hzero (Classical.arbitrary ι)
  rw [uniformAveragingMatrix_mulVec, Pi.zero_apply] at hi₀
  have hcard : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact (mul_eq_zero.mp hi₀).resolve_left hcard

end NonemptyCenterGram

end AveragingAndCentering

end PaperLib.Matrix

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace
open scoped _root_.InnerProductSpace _root_.Matrix

section EmpiricalFeatures

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [_root_.InnerProductSpace ℝ H]

/-- The empirical mean `((Fintype.card ι : ℝ)⁻¹) • ∑ i, φ i` of a finite feature family. -/
def familyMean (φ : ι → H) : H :=
  ((Fintype.card ι : ℝ)⁻¹) • ∑ i, φ i

/-- Definitional expansion of `PaperLib.InnerProductSpace.familyMean`. -/
theorem familyMean_def (φ : ι → H) :
    familyMean φ = ((Fintype.card ι : ℝ)⁻¹) • ∑ i, φ i := by
  rfl

/-- The centered feature vector `φ i - familyMean φ`. -/
def centeredFeature (φ : ι → H) (i : ι) : H :=
  φ i - familyMean φ

/-- Definitional expansion of `PaperLib.InnerProductSpace.centeredFeature`. -/
theorem centeredFeature_def (φ : ι → H) :
    centeredFeature φ = fun i ↦ φ i - familyMean φ := by
  rfl

/-- Entrywise evaluation of `PaperLib.InnerProductSpace.centeredFeature`. -/
@[simp, grind =]
theorem centeredFeature_apply (φ : ι → H) (i : ι) :
    centeredFeature φ i = φ i - familyMean φ := by
  rfl

/-- When `ι` is nonempty, the centered feature vectors sum to zero. -/
theorem sum_centeredFeature_eq_zero [Nonempty ι] (φ : ι → H) :
    ∑ i, centeredFeature φ i = 0 := by
  simp only [centeredFeature_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    familyMean_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_inv_cancel₀ hcard, one_smul, sub_self]

/-- Zero-sum linear combinations of centered features coincide with the corresponding uncentered
linear combinations. -/
theorem sum_smul_centeredFeature_eq_of_sum_eq_zero (φ : ι → H) {α : ι → ℝ}
    (hsum : ∑ i, α i = 0) : ∑ i, α i • centeredFeature φ i = ∑ i, α i • φ i := by
  simp_rw [centeredFeature_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum,
    zero_smul, sub_zero]

/-- The Gram matrix of the centered feature family equals
`PaperLib.Matrix.centerGram (Matrix.gram ℝ φ)`. -/
theorem gram_centeredFeature_eq_centerGram (φ : ι → H) :
    _root_.Matrix.gram ℝ (centeredFeature φ) =
      PaperLib.Matrix.centerGram (_root_.Matrix.gram ℝ φ) := by
  ext i j
  rw [_root_.Matrix.gram_apply, centeredFeature_apply, centeredFeature_apply,
    PaperLib.Matrix.centerGram_apply, familyMean_def]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  simp only [sum_inner, inner_sum, _root_.Matrix.gram_apply, real_inner_comm (φ j) (φ _)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x i ↦ ⟪φ i, φ x⟫_ℝ)]
  ring

end EmpiricalFeatures

section CovarianceOperator

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [_root_.InnerProductSpace ℝ H]

/-- The finite-rank empirical covariance operator
`((Fintype.card ι : ℝ)⁻¹) • ∑ i, rankOne ℝ (φ i) (φ i)`. -/
def featureCovOp (φ : ι → H) : H →L[ℝ] H :=
  ((Fintype.card ι : ℝ)⁻¹) • ∑ i, (rankOne ℝ (φ i) (φ i) : H →L[ℝ] H)

/-- Definitional expansion of `PaperLib.InnerProductSpace.featureCovOp`. -/
theorem featureCovOp_def (φ : ι → H) :
    featureCovOp φ = ((Fintype.card ι : ℝ)⁻¹) • ∑ i, (rankOne ℝ (φ i) (φ i) : H →L[ℝ] H) := by
  rfl

/-- Pointwise evaluation of `PaperLib.InnerProductSpace.featureCovOp`. -/
@[simp, grind =]
theorem featureCovOp_apply (φ : ι → H) (v : H) :
    featureCovOp φ v = ((Fintype.card ι : ℝ)⁻¹) • ∑ i, ⟪φ i, v⟫_ℝ • φ i := by
  simp [featureCovOp_def]

/-- Bilinear pairing `⟪featureCovOp φ v, w⟫_ℝ`. -/
theorem inner_featureCovOp_left (φ : ι → H) (v w : H) :
    ⟪featureCovOp φ v, w⟫_ℝ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ⟪φ i, v⟫_ℝ * ⟪φ i, w⟫_ℝ := by
  rw [featureCovOp_apply, real_inner_smul_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]

/-- Bilinear pairing `⟪v, featureCovOp φ w⟫_ℝ`. -/
theorem inner_featureCovOp_right (φ : ι → H) (v w : H) :
    ⟪v, featureCovOp φ w⟫_ℝ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ⟪φ i, v⟫_ℝ * ⟪φ i, w⟫_ℝ := by
  rw [featureCovOp_apply, real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm v (φ i), mul_comm]

/-- Quadratic form `⟪featureCovOp φ v, v⟫_ℝ` expressed as an averaged sum of squares. -/
theorem inner_featureCovOp_self (φ : ι → H) (v : H) :
    ⟪featureCovOp φ v, v⟫_ℝ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ⟪φ i, v⟫_ℝ ^ 2 := by
  rw [inner_featureCovOp_left]
  simp_rw [sq]

/-- `featureCovOp φ` is a symmetric operator on `H`. -/
theorem isSymmetric_featureCovOp (φ : ι → H) :
    (featureCovOp φ : H →ₗ[ℝ] H).IsSymmetric := fun v w ↦ by
  rw [ContinuousLinearMap.coe_coe, inner_featureCovOp_left, inner_featureCovOp_right]

/-- On a complete real Hilbert space, `featureCovOp φ` is self-adjoint. -/
theorem isSelfAdjoint_featureCovOp [CompleteSpace H] (φ : ι → H) :
    IsSelfAdjoint (featureCovOp φ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_featureCovOp φ)

/-- `featureCovOp φ` is a positive continuous linear operator on `H`. -/
theorem isPositive_featureCovOp (φ : ι → H) : (featureCovOp φ).IsPositive := by
  rw [featureCovOp_def]
  exact (ContinuousLinearMap.isPositive_sum Finset.univ fun i _ ↦
    isPositive_rankOne_self (φ i)).smul_of_nonneg (by positivity)

/-- The quadratic form `⟪featureCovOp φ v, v⟫_ℝ` is nonnegative for every `v : H`. -/
theorem inner_featureCovOp_nonneg (φ : ι → H) (v : H) : 0 ≤ ⟪featureCovOp φ v, v⟫_ℝ :=
  (isPositive_featureCovOp φ).inner_nonneg_left v

/-- Every value `featureCovOp φ v` lies in the finite-dimensional span of `Set.range φ`. -/
theorem featureCovOp_mem_span (φ : ι → H) (v : H) :
    featureCovOp φ v ∈ Submodule.span ℝ (Set.range φ) := by
  rw [featureCovOp_apply]
  exact Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The range of `featureCovOp φ` is contained in `Submodule.span ℝ (Set.range φ)`. -/
theorem range_featureCovOp_le_span (φ : ι → H) :
    LinearMap.range (featureCovOp φ).toLinearMap ≤ Submodule.span ℝ (Set.range φ) := by
  rintro _ ⟨v, rfl⟩
  exact featureCovOp_mem_span φ v

/-- The rank of `featureCovOp φ` is at most `Fintype.card ι`. -/
theorem finrank_range_featureCovOp_le (φ : ι → H) :
    Module.finrank ℝ (LinearMap.range (featureCovOp φ).toLinearMap) ≤ Fintype.card ι := by
  have hfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  exact (Submodule.finrank_mono (range_featureCovOp_le_span φ)).trans (finrank_range_le_card φ)

/-- When `ι` is nonempty and `∑ i, φ i = 0`, the rank of `featureCovOp φ` is at most
`Fintype.card ι - 1`. -/
theorem finrank_range_featureCovOp_le_sub_one [Nonempty ι] (φ : ι → H)
    (hsum : ∑ i, φ i = 0) :
    Module.finrank ℝ (LinearMap.range (featureCovOp φ).toLinearMap) ≤ Fintype.card ι - 1 := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let ι' : Type _ := {i : ι // i ≠ i₀}
  let ψ : ι' → H := fun i ↦ φ i.val
  have hcard : Fintype.card ι' = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl]
    simp
  have hφ₀ : φ i₀ = - ∑ i : ι', ψ i := by
    have hsplit : φ i₀ + ∑ i ∈ Finset.univ.erase i₀, φ i = 0 := by
      rwa [Finset.add_sum_erase Finset.univ φ (Finset.mem_univ i₀)]
    have hsub : ∑ i : ι', ψ i = ∑ i ∈ Finset.univ.erase i₀, φ i := by
      rw [← Finset.sum_subtype (Finset.univ.erase i₀) (fun _ ↦ by simp)]
    rw [← hsub] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit
  have hspan : Submodule.span ℝ (Set.range φ) ≤ Submodule.span ℝ (Set.range ψ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = i₀
    · rw [hi, hφ₀]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩)
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hfdφ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  have hfdψ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range ψ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ)
  exact ((Submodule.finrank_mono (range_featureCovOp_le_span φ)).trans
    (Submodule.finrank_mono hspan)).trans ((finrank_range_le_card ψ).trans hcard.le)

/-- Explicit feature expansion for any eigenvector of `featureCovOp φ` with nonzero eigenvalue. -/
theorem eq_sum_of_featureCovOp_apply_eq (φ : ι → H) {v : H} {lam : ℝ}
    (hv : featureCovOp φ v = lam • v) (hlam : lam ≠ 0) :
    v = ∑ i, ((lam * (Fintype.card ι : ℝ))⁻¹ * ⟪φ i, v⟫_ℝ) • φ i := by
  calc
    v = lam⁻¹ • (lam • v) := (inv_smul_smul₀ hlam v).symm
    _ = lam⁻¹ • featureCovOp φ v := by rw [← hv]
    _ = (lam⁻¹ * (Fintype.card ι : ℝ)⁻¹) • ∑ i, ⟪φ i, v⟫_ℝ • φ i := by
      rw [featureCovOp_apply, smul_smul]
    _ = ∑ i, ((lam * (Fintype.card ι : ℝ))⁻¹ * ⟪φ i, v⟫_ℝ) • φ i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_inv_rev, mul_comm (Fintype.card ι : ℝ)⁻¹ lam⁻¹]

/-- Every eigenvector of `featureCovOp φ` with nonzero eigenvalue lies in
`Submodule.span ℝ (Set.range φ)`. -/
theorem mem_span_of_featureCovOp_apply_eq (φ : ι → H) {v : H} {lam : ℝ}
    (hv : featureCovOp φ v = lam • v) (hlam : lam ≠ 0) :
    v ∈ Submodule.span ℝ (Set.range φ) := by
  rw [eq_sum_of_featureCovOp_apply_eq φ hv hlam]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Combined span membership and explicit feature expansion for nonzero-eigenvalue eigenvectors of
`featureCovOp φ`. -/
theorem mem_span_and_eq_of_featureCovOp_apply_eq (φ : ι → H) {v : H} {lam : ℝ}
    (hv : featureCovOp φ v = lam • v) (hlam : lam ≠ 0) :
    v ∈ Submodule.span ℝ (Set.range φ) ∧
      v = ∑ i, ((lam * (Fintype.card ι : ℝ))⁻¹ * ⟪φ i, v⟫_ℝ) • φ i :=
  ⟨mem_span_of_featureCovOp_apply_eq φ hv hlam, eq_sum_of_featureCovOp_apply_eq φ hv hlam⟩

/-- `featureCovOp φ` vanishes on the orthogonal complement `(Submodule.span ℝ (Set.range φ))ᗮ`. -/
theorem featureCovOp_apply_eq_zero_of_mem_orthogonal (φ : ι → H) {v : H}
    (hv : v ∈ (Submodule.span ℝ (Set.range φ))ᗮ) : featureCovOp φ v = 0 := by
  have hzero : ∀ i, ⟪φ i, v⟫_ℝ = 0 := fun i ↦
    (Submodule.mem_orthogonal _ _).mp hv (φ i) (Submodule.subset_span ⟨i, rfl⟩)
  simp [featureCovOp_apply, hzero]

/-- `Submodule.span ℝ (Set.range φ)` is invariant under `featureCovOp φ`. -/
theorem featureCovOp_mapsTo_span (φ : ι → H) :
    ∀ v ∈ Submodule.span ℝ (Set.range φ), featureCovOp φ v ∈ Submodule.span ℝ (Set.range φ) :=
  fun v _ ↦ featureCovOp_mem_span φ v

/-- The invariant restriction of `featureCovOp φ` to the finite-dimensional submodule
`Submodule.span ℝ (Set.range φ)`. -/
def featureCovOpRestrict (φ : ι → H) :
    (Submodule.span ℝ (Set.range φ)) →ₗ[ℝ] (Submodule.span ℝ (Set.range φ)) :=
  (featureCovOp φ).toLinearMap.restrict (featureCovOp_mapsTo_span φ)

/-- Definitional expansion of `PaperLib.InnerProductSpace.featureCovOpRestrict`. -/
theorem featureCovOpRestrict_def (φ : ι → H) :
    featureCovOpRestrict φ =
      (featureCovOp φ).toLinearMap.restrict (featureCovOp_mapsTo_span φ) := by
  rfl

/-- Coercion of `featureCovOpRestrict φ v` into `H` equals `featureCovOp φ (v : H)`. -/
@[simp, grind =]
theorem featureCovOpRestrict_apply (φ : ι → H) (v : Submodule.span ℝ (Set.range φ)) :
    (featureCovOpRestrict φ v : H) = featureCovOp φ v := by
  rfl

/-- `featureCovOpRestrict φ` is a symmetric linear endomorphism of `Submodule.span ℝ (Set.range φ)`.
-/
theorem isSymmetric_featureCovOpRestrict (φ : ι → H) :
    (featureCovOpRestrict φ).IsSymmetric :=
  (isSymmetric_featureCovOp φ).restrict_invariant (featureCovOp_mapsTo_span φ)

/-- `featureCovOpRestrict φ` is a positive linear endomorphism of `Submodule.span ℝ (Set.range φ)`.
-/
theorem isPositive_featureCovOpRestrict (φ : ι → H) :
    (featureCovOpRestrict φ).IsPositive :=
  ⟨isSymmetric_featureCovOpRestrict φ, fun v ↦ inner_featureCovOp_nonneg φ v⟩

/-- An orthonormal eigenbasis of `Submodule.span ℝ (Set.range φ)` for `featureCovOpRestrict φ`,
ordered by decreasing eigenvalues. -/
def featureCovOpRestrictEigenbasis (φ : ι → H) :
    OrthonormalBasis (Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range φ)))) ℝ
      (Submodule.span ℝ (Set.range φ)) :=
  let _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  (isSymmetric_featureCovOpRestrict φ).eigenvectorBasis rfl

/-- Definitional expansion of `PaperLib.InnerProductSpace.featureCovOpRestrictEigenbasis`. -/
theorem featureCovOpRestrictEigenbasis_def (φ : ι → H)
    [FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ))] :
    featureCovOpRestrictEigenbasis φ =
      (isSymmetric_featureCovOpRestrict φ).eigenvectorBasis rfl := by
  rfl

/-- The eigenvalues of `featureCovOpRestrict φ` on `Submodule.span ℝ (Set.range φ)`, sorted in
decreasing order. -/
def featureCovOpRestrictEigenvalues (φ : ι → H) :
    Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range φ))) → ℝ :=
  let _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  (isSymmetric_featureCovOpRestrict φ).eigenvalues rfl

/-- Definitional expansion of `PaperLib.InnerProductSpace.featureCovOpRestrictEigenvalues`. -/
theorem featureCovOpRestrictEigenvalues_def (φ : ι → H)
    [FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ))] :
    featureCovOpRestrictEigenvalues φ =
      (isSymmetric_featureCovOpRestrict φ).eigenvalues rfl := by
  rfl

/-- All eigenvalues of `featureCovOpRestrict φ` are nonnegative. -/
theorem featureCovOpRestrictEigenvalues_nonneg (φ : ι → H)
    (k : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range φ)))) :
    0 ≤ featureCovOpRestrictEigenvalues φ k := by
  have hfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  exact (isPositive_featureCovOpRestrict φ).nonneg_eigenvalues rfl k

/-- The eigenvalues of `featureCovOpRestrict φ` are sorted in nonincreasing order. -/
theorem featureCovOpRestrictEigenvalues_antitone (φ : ι → H) :
    Antitone (featureCovOpRestrictEigenvalues φ) := by
  have hfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  exact (isSymmetric_featureCovOpRestrict φ).eigenvalues_antitone rfl

/-- Eigenvalue equation for `featureCovOpRestrictEigenbasis φ` inside
`Submodule.span ℝ (Set.range φ)`. -/
theorem featureCovOpRestrict_apply_eigenbasis (φ : ι → H)
    (k : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range φ)))) :
    featureCovOpRestrict φ (featureCovOpRestrictEigenbasis φ k) =
      featureCovOpRestrictEigenvalues φ k • featureCovOpRestrictEigenbasis φ k := by
  have hfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  exact (isSymmetric_featureCovOpRestrict φ).apply_eigenvectorBasis rfl k

/-- Eigenvalue equation for the ambient images of `featureCovOpRestrictEigenbasis φ` under
`featureCovOp φ`. -/
theorem featureCovOp_apply_restrictEigenbasis (φ : ι → H)
    (k : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range φ)))) :
    featureCovOp φ (featureCovOpRestrictEigenbasis φ k : H) =
      featureCovOpRestrictEigenvalues φ k • (featureCovOpRestrictEigenbasis φ k : H) := by
  have h := congrArg Subtype.val (featureCovOpRestrict_apply_eigenbasis φ k)
  simpa only [featureCovOpRestrict_apply, SetLike.val_smul] using h

/-- The ambient vectors `(featureCovOpRestrictEigenbasis φ k : H)` form an orthonormal family in
`H` spanning `Submodule.span ℝ (Set.range φ)`. -/
theorem orthonormal_coe_featureCovOpRestrictEigenbasis (φ : ι → H) :
    Orthonormal ℝ (fun k ↦ (featureCovOpRestrictEigenbasis φ k : H)) :=
  (featureCovOpRestrictEigenbasis φ).orthonormal.comp_linearIsometry
    (Submodule.span ℝ (Set.range φ)).subtypeₗᵢ

end CovarianceOperator

section GramReduction

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [_root_.InnerProductSpace ℝ H]

/-- The squared norm of `∑ i, β i • φ i` equals the Gram quadratic form
`β ⬝ᵥ (Matrix.gram ℝ φ *ᵥ β)`. -/
theorem norm_sum_smul_sq_eq_dotProduct_gram (φ : ι → H) (β : ι → ℝ) :
    ‖∑ i, β i • φ i‖ ^ 2 = β ⬝ᵥ (_root_.Matrix.gram ℝ φ *ᵥ β) := by
  have h := _root_.Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) φ β β
  simpa [real_inner_self_eq_norm_sq] using h.symm

/-- `Matrix.gram ℝ φ *ᵥ β = 0` if and only if `∑ i, β i • φ i = 0`. -/
theorem gram_mulVec_eq_zero_iff_sum_smul_eq_zero (φ : ι → H) (β : ι → ℝ) :
    _root_.Matrix.gram ℝ φ *ᵥ β = 0 ↔ ∑ i, β i • φ i = 0 := by
  constructor
  · intro h
    have hsq : ‖∑ i, β i • φ i‖ ^ 2 = 0 := by
      rw [norm_sum_smul_sq_eq_dotProduct_gram, h, dotProduct_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    ext k
    simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.gram_apply, Pi.zero_apply]
    have hk : ⟪φ k, ∑ j, β j • φ j⟫_ℝ = 0 := by rw [h, inner_zero_right]
    rw [inner_sum] at hk
    simpa [real_inner_smul_right, mul_comm] using hk

/-- Action of `featureCovOp φ` on a linear combination `∑ i, α i • φ i` expressed via
`Matrix.gram ℝ φ *ᵥ α`. -/
theorem featureCovOp_sum_smul (φ : ι → H) (α : ι → ℝ) :
    featureCovOp φ (∑ i, α i • φ i) =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((_root_.Matrix.gram ℝ φ *ᵥ α) i) • φ i := by
  rw [featureCovOp_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [inner_sum]
  simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.gram_apply, real_inner_smul_right,
    mul_comm]

/-- If `v = ∑ i, α i • φ i` satisfies `featureCovOp φ v = lam • v`, then
`((Fintype.card ι : ℝ) * lam) • (K *ᵥ α) = (K * K) *ᵥ α` where `K = Matrix.gram ℝ φ`. -/
theorem mulVec_matrixForm_of_featureCovOp_apply_eq [Nonempty ι] (φ : ι → H) {α : ι → ℝ}
    {v : H} {lam : ℝ} (hv_sum : v = ∑ i, α i • φ i) (hv_eig : featureCovOp φ v = lam • v) :
    ((Fintype.card ι : ℝ) * lam) • (_root_.Matrix.gram ℝ φ *ᵥ α) =
      (_root_.Matrix.gram ℝ φ * _root_.Matrix.gram ℝ φ) *ᵥ α := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext k
  have hk := congrArg (⟪φ k, ·⟫_ℝ) hv_eig
  rw [hv_sum, featureCovOp_sum_smul, real_inner_smul_right, real_inner_smul_right, inner_sum,
    inner_sum] at hk
  simp only [real_inner_smul_right] at hk
  have hmul : (_root_.Matrix.gram ℝ φ *ᵥ (_root_.Matrix.gram ℝ φ *ᵥ α)) k =
      ∑ i, (_root_.Matrix.gram ℝ φ *ᵥ α) i * ⟪φ k, φ i⟫_ℝ := by
    simp [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.gram_apply, mul_comm]
  have hleft : (_root_.Matrix.gram ℝ φ *ᵥ α) k = ∑ i, α i * ⟪φ k, φ i⟫_ℝ := by
    simp [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.gram_apply, mul_comm]
  rw [← hmul, ← hleft] at hk
  simp only [Pi.smul_apply, smul_eq_mul, ← _root_.Matrix.mulVec_mulVec]
  calc
    (Fintype.card ι : ℝ) * lam * (_root_.Matrix.gram ℝ φ *ᵥ α) k
      = (Fintype.card ι : ℝ) * (lam * (_root_.Matrix.gram ℝ φ *ᵥ α) k) := by ring
    _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)⁻¹ *
          (_root_.Matrix.gram ℝ φ *ᵥ (_root_.Matrix.gram ℝ φ *ᵥ α)) k) := by rw [hk]
    _ = (_root_.Matrix.gram ℝ φ *ᵥ (_root_.Matrix.gram ℝ φ *ᵥ α)) k := by
      rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

/-- Every Gram eigenvector `K *ᵥ α = (lam * Fintype.card ι) • α` lifts to an eigenvector
`∑ i, α i • φ i` of `featureCovOp φ` with eigenvalue `lam`. -/
theorem featureCovOp_sum_smul_eq_of_gram_mulVec_eq [Nonempty ι] (φ : ι → H) {α : ι → ℝ}
    {lam : ℝ} (h : _root_.Matrix.gram ℝ φ *ᵥ α = (lam * (Fintype.card ι : ℝ)) • α) :
    featureCovOp φ (∑ i, α i • φ i) = lam • ∑ i, α i • φ i := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [featureCovOp_sum_smul, h]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ i, (lam * (Fintype.card ι : ℝ) * α i) • φ i) =
      (lam * (Fintype.card ι : ℝ)) • ∑ i, α i • φ i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
  rw [hsum, smul_smul, show (Fintype.card ι : ℝ)⁻¹ * (lam * (Fintype.card ι : ℝ)) = lam by
    field_simp [hcard]]

/-- Converse Gram eigenvector reduction for nonzero eigenvalues: if
`((Fintype.card ι : ℝ) * lam) • (K *ᵥ α) = (K * K) *ᵥ α` with `lam ≠ 0`, then `α` decomposes as
`α = α₁ + α₀` where `K *ᵥ α₁ = (lam * Fintype.card ι) • α₁`, `K *ᵥ α₀ = 0`, and
`∑ i, α i • φ i = ∑ i, α₁ i • φ i`. -/
theorem exists_gram_eigenvector_decomp_of_mulVec_sq_eq [Nonempty ι] (φ : ι → H)
    {α : ι → ℝ} {lam : ℝ}
    (h : ((Fintype.card ι : ℝ) * lam) • (_root_.Matrix.gram ℝ φ *ᵥ α) =
      (_root_.Matrix.gram ℝ φ * _root_.Matrix.gram ℝ φ) *ᵥ α)
    (hlam : lam ≠ 0) :
    ∃ α₁ α₀ : ι → ℝ, α = α₁ + α₀ ∧
      _root_.Matrix.gram ℝ φ *ᵥ α₁ = (lam * (Fintype.card ι : ℝ)) • α₁ ∧
      _root_.Matrix.gram ℝ φ *ᵥ α₀ = 0 ∧
      ∑ i, α i • φ i = ∑ i, α₁ i • φ i := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hml : (Fintype.card ι : ℝ) * lam ≠ 0 := mul_ne_zero hcard hlam
  let α₁ : ι → ℝ := ((Fintype.card ι : ℝ) * lam)⁻¹ • (_root_.Matrix.gram ℝ φ *ᵥ α)
  let α₀ : ι → ℝ := α - α₁
  have hKα₁ : _root_.Matrix.gram ℝ φ *ᵥ α₁ = _root_.Matrix.gram ℝ φ *ᵥ α := by
    dsimp only [α₁]
    rw [_root_.Matrix.mulVec_smul, _root_.Matrix.mulVec_mulVec, ← h, smul_smul,
      inv_mul_cancel₀ hml, one_smul]
  have hα₁_eig : _root_.Matrix.gram ℝ φ *ᵥ α₁ = (lam * (Fintype.card ι : ℝ)) • α₁ := by
    rw [hKα₁]
    dsimp only [α₁]
    rw [smul_smul, mul_comm lam (Fintype.card ι : ℝ), mul_inv_cancel₀ hml, one_smul]
  have hα₀_ker : _root_.Matrix.gram ℝ φ *ᵥ α₀ = 0 := by
    dsimp only [α₀]
    rw [_root_.Matrix.mulVec_sub, hKα₁, sub_self]
  have hsum_eq : ∑ i, α i • φ i = ∑ i, α₁ i • φ i := by
    have hzero : ∑ i, α₀ i • φ i = 0 :=
      (gram_mulVec_eq_zero_iff_sum_smul_eq_zero φ α₀).mp hα₀_ker
    have hdiff : (∑ i, α i • φ i) - ∑ i, α₁ i • φ i = 0 := by
      simpa only [α₀, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib] using hzero
    exact sub_eq_zero.mp hdiff
  exact ⟨α₁, α₀, (add_sub_cancel α₁ α).symm, hα₁_eig, hα₀_ker, hsum_eq⟩

/-- Every eigenvector `α` of `PaperLib.Matrix.centerGram (Matrix.gram ℝ φ)` with nonzero eigenvalue
`lamK ≠ 0` gives `∑ i, α i • centeredFeature φ i = ∑ i, α i • φ i`. -/
theorem sum_smul_centeredFeature_eq_of_centerGram_mulVec_eq [Nonempty ι] (φ : ι → H)
    {α : ι → ℝ} {lamK : ℝ}
    (h : PaperLib.Matrix.centerGram (_root_.Matrix.gram ℝ φ) *ᵥ α = lamK • α)
    (hlamK : lamK ≠ 0) :
    ∑ i, α i • centeredFeature φ i = ∑ i, α i • φ i :=
  sum_smul_centeredFeature_eq_of_sum_eq_zero φ
    (PaperLib.Matrix.sum_eq_zero_of_centerGram_mulVec_eq h hlamK)

/-- Every eigenvector `α` of `PaperLib.Matrix.centerGram (Matrix.gram ℝ φ)` with nonzero eigenvalue
`lamK ≠ 0` yields an eigenvector `∑ i, α i • φ i` of `featureCovOp (centeredFeature φ)` with
eigenvalue `lamK / Fintype.card ι`. -/
theorem featureCovOp_centeredFeature_sum_smul_eq_of_centerGram_mulVec_eq [Nonempty ι]
    (φ : ι → H) {α : ι → ℝ} {lamK : ℝ}
    (h : PaperLib.Matrix.centerGram (_root_.Matrix.gram ℝ φ) *ᵥ α = lamK • α)
    (hlamK : lamK ≠ 0) :
    featureCovOp (centeredFeature φ) (∑ i, α i • φ i) =
      (lamK / (Fintype.card ι : ℝ)) • ∑ i, α i • φ i := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hvc : ∑ i, α i • centeredFeature φ i = ∑ i, α i • φ i :=
    sum_smul_centeredFeature_eq_of_centerGram_mulVec_eq φ h hlamK
  have hgram : _root_.Matrix.gram ℝ (centeredFeature φ) *ᵥ α =
      ((lamK / (Fintype.card ι : ℝ)) * (Fintype.card ι : ℝ)) • α := by
    rw [gram_centeredFeature_eq_centerGram, h, div_mul_cancel₀ lamK hcard]
  rw [← hvc]
  exact featureCovOp_sum_smul_eq_of_gram_mulVec_eq (centeredFeature φ) hgram

/-- Pairwise orthogonal eigenvectors `α k` of `Matrix.gram ℝ φ` with eigenvalues `lamK k`
normalized by `lamK k * (α k ⬝ᵥ α k) = 1` reconstruct an orthonormal family
`v k = ∑ i, α k i • φ i` in `H`. -/
theorem orthonormal_sum_smul_of_gram_eigenvectors {N : ℕ} (φ : ι → H) (α : Fin N → ι → ℝ)
    (lamK : Fin N → ℝ) (heig : ∀ k, _root_.Matrix.gram ℝ φ *ᵥ α k = lamK k • α k)
    (horth : Pairwise fun j k ↦ α j ⬝ᵥ α k = 0)
    (hnorm : ∀ k, lamK k * (α k ⬝ᵥ α k) = 1) :
    Orthonormal ℝ (fun k ↦ ∑ i, α k i • φ i) := by
  rw [orthonormal_iff_ite]
  intro j k
  have hinner : ⟪∑ i, α j i • φ i, ∑ i, α k i • φ i⟫_ℝ =
      lamK k * (α j ⬝ᵥ α k) := by
    have hgram := _root_.Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) φ (α j) (α k)
    simp only [star_trivial] at hgram
    rw [← hgram, heig k, dotProduct_smul, smul_eq_mul]
  rw [hinner]
  split_ifs with hjk
  · subst hjk
    exact hnorm j
  · rw [horth hjk, mul_zero]

/-- When `ι` is nonempty, the orthonormal family reconstructed from eigenvectors of
`Matrix.gram ℝ φ` consists of eigenvectors of `featureCovOp φ` with eigenvalues
`lamK k / Fintype.card ι`. -/
theorem featureCovOp_sum_smul_of_gram_eigenvectors [Nonempty ι] {N : ℕ} (φ : ι → H)
    (α : Fin N → ι → ℝ) (lamK : Fin N → ℝ)
    (heig : ∀ k, _root_.Matrix.gram ℝ φ *ᵥ α k = lamK k • α k) (k : Fin N) :
    featureCovOp φ (∑ i, α k i • φ i) =
      (lamK k / (Fintype.card ι : ℝ)) • ∑ i, α k i • φ i := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply featureCovOp_sum_smul_eq_of_gram_mulVec_eq
  rw [heig k, div_mul_cancel₀ _ hcard]

/-- Pairwise orthogonal eigenvectors `α k` of `PaperLib.Matrix.centerGram (Matrix.gram ℝ φ)`
normalized by `lamK k * (α k ⬝ᵥ α k) = 1` reconstruct an orthonormal family
`v k = ∑ i, α k i • φ i` in `H`. -/
theorem orthonormal_sum_smul_of_centerGram_eigenvectors [Nonempty ι] {N : ℕ} (φ : ι → H)
    (α : Fin N → ι → ℝ) (lamK : Fin N → ℝ)
    (heig : ∀ k, PaperLib.Matrix.centerGram (_root_.Matrix.gram ℝ φ) *ᵥ α k = lamK k • α k)
    (horth : Pairwise fun j k ↦ α j ⬝ᵥ α k = 0)
    (hnorm : ∀ k, lamK k * (α k ⬝ᵥ α k) = 1) :
    Orthonormal ℝ (fun k ↦ ∑ i, α k i • φ i) := by
  have hlam_ne : ∀ k, lamK k ≠ 0 := fun k ↦ left_ne_zero_of_mul_eq_one (hnorm k)
  have hv_eq : (fun k ↦ ∑ i, α k i • φ i) = fun k ↦ ∑ i, α k i • centeredFeature φ i := by
    ext1 k
    exact (sum_smul_centeredFeature_eq_of_centerGram_mulVec_eq φ (heig k) (hlam_ne k)).symm
  rw [hv_eq]
  refine orthonormal_sum_smul_of_gram_eigenvectors (centeredFeature φ) α lamK ?_ horth hnorm
  intro k
  rw [gram_centeredFeature_eq_centerGram, heig k]

/-- When `ι` is nonempty, the orthonormal family reconstructed from nonzero-eigenvalue
eigenvectors of `PaperLib.Matrix.centerGram (Matrix.gram ℝ φ)` consists of eigenfunctions of
`featureCovOp (centeredFeature φ)` with eigenvalues `lamK k / Fintype.card ι`. -/
theorem featureCovOp_centeredFeature_sum_smul_of_centerGram_eigenvectors [Nonempty ι] {N : ℕ}
    (φ : ι → H) (α : Fin N → ι → ℝ) (lamK : Fin N → ℝ)
    (heig : ∀ k, PaperLib.Matrix.centerGram (_root_.Matrix.gram ℝ φ) *ᵥ α k = lamK k • α k)
    (hnorm : ∀ k, lamK k * (α k ⬝ᵥ α k) = 1) (k : Fin N) :
    featureCovOp (centeredFeature φ) (∑ i, α k i • φ i) =
      (lamK k / (Fintype.card ι : ℝ)) • ∑ i, α k i • φ i :=
  featureCovOp_centeredFeature_sum_smul_eq_of_centerGram_mulVec_eq φ (heig k)
    (left_ne_zero_of_mul_eq_one (hnorm k))

section SpectralEigenfunctions

variable [DecidableEq ι]

/-- Canonical KPCA spectral eigenfunctions `v_j = (√λ_j)⁻¹ • ∑ i, u_j(i) • φ_i` built from
`PaperLib.Matrix.IsHermitian.centerGram (Matrix.isHermitian_gram ℝ φ)` (vanishing when `λ_j = 0`).
-/
def spectralEigenfunctions (φ : ι → H) (j : ι) : H :=
  (Real.sqrt ((PaperLib.Matrix.IsHermitian.centerGram
    (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvalues j))⁻¹ •
    ∑ i, (PaperLib.Matrix.IsHermitian.centerGram
      (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvectorBasis j i • φ i

/-- Definitional expansion of `PaperLib.InnerProductSpace.spectralEigenfunctions`. -/
theorem spectralEigenfunctions_def (φ : ι → H) (j : ι) :
    spectralEigenfunctions φ j =
      (Real.sqrt ((PaperLib.Matrix.IsHermitian.centerGram
        (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvalues j))⁻¹ •
        ∑ i, (PaperLib.Matrix.IsHermitian.centerGram
          (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvectorBasis j i • φ i := by
  rfl

/-- The eigenvalues of `PaperLib.Matrix.centerGram (Matrix.gram ℝ φ)` are nonnegative. -/
theorem centerGram_eigenvalues_nonneg (φ : ι → H) (j : ι) :
    0 ≤ (PaperLib.Matrix.IsHermitian.centerGram
      (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvalues j :=
  (PaperLib.Matrix.PosSemidef.centerGram (_root_.Matrix.posSemidef_gram ℝ φ)).eigenvalues_nonneg j

/-- Every `spectralEigenfunctions φ j` lies in `Submodule.span ℝ (Set.range φ)`. -/
theorem spectralEigenfunctions_mem_span (φ : ι → H) (j : ι) :
    spectralEigenfunctions φ j ∈ Submodule.span ℝ (Set.range φ) := by
  rw [spectralEigenfunctions_def]
  exact Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- For a positive centered-Gram eigenvalue `λ_j > 0`, `spectralEigenfunctions φ j` equals the
corresponding linear combination of the centered features `centeredFeature φ`. -/
theorem spectralEigenfunctions_eq_sum_centeredFeature [Nonempty ι] (φ : ι → H) {j : ι}
    (hpos : 0 < (PaperLib.Matrix.IsHermitian.centerGram
      (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvalues j) :
    spectralEigenfunctions φ j =
      (Real.sqrt ((PaperLib.Matrix.IsHermitian.centerGram
        (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvalues j))⁻¹ •
        ∑ i, (PaperLib.Matrix.IsHermitian.centerGram
          (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvectorBasis j i •
          centeredFeature φ i := by
  have hK := PaperLib.Matrix.IsHermitian.centerGram (_root_.Matrix.isHermitian_gram ℝ φ)
  have heig : PaperLib.Matrix.centerGram (_root_.Matrix.gram ℝ φ) *ᵥ
      ⇑(hK.eigenvectorBasis j) = hK.eigenvalues j • ⇑(hK.eigenvectorBasis j) :=
    hK.mulVec_eigenvectorBasis j
  have hsum : ∑ i, hK.eigenvectorBasis j i • centeredFeature φ i =
      ∑ i, hK.eigenvectorBasis j i • φ i :=
    sum_smul_centeredFeature_eq_of_centerGram_mulVec_eq φ heig hpos.ne'
  rw [spectralEigenfunctions_def, hsum]

/-- When `ι` is nonempty, `spectralEigenfunctions φ j` is an eigenfunction of
`featureCovOp (centeredFeature φ)` with eigenvalue `λ_j / Fintype.card ι`. -/
theorem featureCovOp_centeredFeature_spectralEigenfunctions [Nonempty ι] (φ : ι → H) (j : ι) :
    featureCovOp (centeredFeature φ) (spectralEigenfunctions φ j) =
      ((PaperLib.Matrix.IsHermitian.centerGram
        (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvalues j / (Fintype.card ι : ℝ)) •
        spectralEigenfunctions φ j := by
  let hK := PaperLib.Matrix.IsHermitian.centerGram (_root_.Matrix.isHermitian_gram ℝ φ)
  by_cases hzero : hK.eigenvalues j = 0
  · simp [spectralEigenfunctions_def, hzero]
  · have hpos : 0 < hK.eigenvalues j :=
      lt_of_le_of_ne (centerGram_eigenvalues_nonneg φ j) (Ne.symm hzero)
    let α : ι → ℝ := (Real.sqrt (hK.eigenvalues j))⁻¹ • ⇑(hK.eigenvectorBasis j)
    have heig : PaperLib.Matrix.centerGram (_root_.Matrix.gram ℝ φ) *ᵥ α =
        hK.eigenvalues j • α := by
      dsimp only [α]
      rw [_root_.Matrix.mulVec_smul, hK.mulVec_eigenvectorBasis j, smul_comm]
    have hsp : spectralEigenfunctions φ j = ∑ i, α i • φ i := by
      rw [spectralEigenfunctions_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [α, smul_smul]
    rw [hsp]
    exact featureCovOp_centeredFeature_sum_smul_eq_of_centerGram_mulVec_eq φ heig hpos.ne'

private theorem dotProduct_eigenvectorBasis_centerGram (φ : ι → H) (j k : ι) :
    ⇑((PaperLib.Matrix.IsHermitian.centerGram
      (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvectorBasis j) ⬝ᵥ
      ⇑((PaperLib.Matrix.IsHermitian.centerGram
        (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvectorBasis k) =
      if j = k then 1 else 0 := by
  let b := (PaperLib.Matrix.IsHermitian.centerGram
    (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvectorBasis
  have hinner : ⇑(b j) ⬝ᵥ ⇑(b k) = ⟪b j, b k⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hinner]
  exact b.inner_eq_ite j k

/-- Distinct spectral eigenfunctions are orthogonal for every `j ≠ k`. -/
theorem inner_spectralEigenfunctions_eq_zero_of_ne [Nonempty ι] (φ : ι → H) {j k : ι}
    (hjk : j ≠ k) :
    ⟪spectralEigenfunctions φ j, spectralEigenfunctions φ k⟫_ℝ = 0 := by
  let hK := PaperLib.Matrix.IsHermitian.centerGram (_root_.Matrix.isHermitian_gram ℝ φ)
  by_cases hlam : hK.eigenvalues k = 0
  · simp [spectralEigenfunctions_def, hlam]
  · have hpos : 0 < hK.eigenvalues k :=
      lt_of_le_of_ne (centerGram_eigenvalues_nonneg φ k) (Ne.symm hlam)
    by_cases hlamj : hK.eigenvalues j = 0
    · simp [spectralEigenfunctions_def, hlamj]
    · have hposj : 0 < hK.eigenvalues j :=
        lt_of_le_of_ne (centerGram_eigenvalues_nonneg φ j) (Ne.symm hlamj)
      rw [spectralEigenfunctions_eq_sum_centeredFeature φ hposj,
        spectralEigenfunctions_eq_sum_centeredFeature φ hpos,
        real_inner_smul_left, real_inner_smul_right]
      have hgram := _root_.Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) (centeredFeature φ)
        ⇑(hK.eigenvectorBasis j) ⇑(hK.eigenvectorBasis k)
      simp only [star_trivial, gram_centeredFeature_eq_centerGram] at hgram
      have hdot : ⇑(hK.eigenvectorBasis j) ⬝ᵥ ⇑(hK.eigenvectorBasis k) = 0 := by
        rw [dotProduct_eigenvectorBasis_centerGram φ j k]
        split_ifs
        · contradiction
        · rfl
      rw [← hgram, hK.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hdot, mul_zero,
        mul_zero, mul_zero]

/-- For every positive eigenvalue `λ_j > 0`, `spectralEigenfunctions φ j` has unit norm. -/
theorem norm_spectralEigenfunctions_eq_one [Nonempty ι] (φ : ι → H) {j : ι}
    (hpos : 0 < (PaperLib.Matrix.IsHermitian.centerGram
      (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvalues j) :
    ‖spectralEigenfunctions φ j‖ = 1 := by
  let hK := PaperLib.Matrix.IsHermitian.centerGram (_root_.Matrix.isHermitian_gram ℝ φ)
  have hsq : ‖spectralEigenfunctions φ j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, spectralEigenfunctions_eq_sum_centeredFeature φ hpos,
      real_inner_smul_left, real_inner_smul_right]
    have hgram := _root_.Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) (centeredFeature φ)
      ⇑(hK.eigenvectorBasis j) ⇑(hK.eigenvectorBasis j)
    simp only [star_trivial, gram_centeredFeature_eq_centerGram] at hgram
    have hdot : ⇑(hK.eigenvectorBasis j) ⬝ᵥ ⇑(hK.eigenvectorBasis j) = 1 := by
      rw [dotProduct_eigenvectorBasis_centerGram φ j j]
      simp
    rw [← hgram, hK.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hdot, mul_one]
    calc
      (Real.sqrt (hK.eigenvalues j))⁻¹ * ((Real.sqrt (hK.eigenvalues j))⁻¹ * hK.eigenvalues j)
        = (Real.sqrt (hK.eigenvalues j) * Real.sqrt (hK.eigenvalues j))⁻¹ *
            hK.eigenvalues j := by ring
      _ = (hK.eigenvalues j)⁻¹ * hK.eigenvalues j := by rw [Real.mul_self_sqrt hpos.le]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (spectralEigenfunctions φ j)])

/-- The positive-eigenvalue subfamily of `spectralEigenfunctions φ` is orthonormal in `H`. -/
theorem orthonormal_spectralEigenfunctions [Nonempty ι] (φ : ι → H) :
    Orthonormal ℝ (fun j : {j : ι // 0 < (PaperLib.Matrix.IsHermitian.centerGram
      (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvalues j} ↦
      spectralEigenfunctions φ j.val) := by
  refine ⟨fun j ↦ norm_spectralEigenfunctions_eq_one φ j.property, fun j k hjk ↦ ?_⟩
  exact inner_spectralEigenfunctions_eq_zero_of_ne φ (fun h ↦ hjk (Subtype.ext h))

/-- Any injective selection `f : Fin N → ι` of positive-eigenvalue spectral indices produces an
orthonormal `Fin N`-family `fun k ↦ spectralEigenfunctions φ (f k)`. -/
theorem orthonormal_spectralEigenfunctions_comp [Nonempty ι] {N : ℕ} (φ : ι → H)
    {f : Fin N → ι} (hf : Function.Injective f)
    (hpos : ∀ k, 0 < (PaperLib.Matrix.IsHermitian.centerGram
      (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvalues (f k)) :
    Orthonormal ℝ (fun k ↦ spectralEigenfunctions φ (f k)) :=
  (orthonormal_spectralEigenfunctions φ).comp (fun k ↦ ⟨f k, hpos k⟩)
    fun _ _ h ↦ hf (congrArg Subtype.val h)

/-- Every centered feature vector `centeredFeature φ i` expands in the positive-eigenvalue
`spectralEigenfunctions φ`. -/
theorem centeredFeature_eq_sum_spectralEigenfunctions [Nonempty ι] (φ : ι → H) (i : ι) :
    centeredFeature φ i =
      ∑ j : {j : ι // 0 < (PaperLib.Matrix.IsHermitian.centerGram
        (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvalues j},
        (Real.sqrt ((PaperLib.Matrix.IsHermitian.centerGram
          (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvalues j.val) *
          (PaperLib.Matrix.IsHermitian.centerGram
            (_root_.Matrix.isHermitian_gram ℝ φ)).eigenvectorBasis j.val i) •
          spectralEigenfunctions φ j.val := by
  let hK := PaperLib.Matrix.IsHermitian.centerGram (_root_.Matrix.isHermitian_gram ℝ φ)
  let b := hK.eigenvectorBasis
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] H :=
    { toFun := fun x ↦ ∑ l, x l • centeredFeature φ l
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply] }
  have hsingle : L (EuclideanSpace.single i 1) = centeredFeature φ i := by
    simp [L, PiLp.single_apply]
  have hrepr : EuclideanSpace.single i (1 : ℝ) = ∑ j : ι, b j i • b j := by
    have hsum := (b.sum_repr' (EuclideanSpace.single i (1 : ℝ))).symm
    refine hsum.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [EuclideanSpace.inner_single_right]
  have hdecomp : centeredFeature φ i = ∑ j : ι, b j i • L (b j) := by
    rw [← hsingle, hrepr, map_sum]
    simp [map_smul]
  rw [hdecomp,
    ← Fintype.sum_subtype_add_sum_subtype (fun j : ι ↦ 0 < hK.eigenvalues j)]
  have hzero_part : ∑ j : {j : ι // ¬ 0 < hK.eigenvalues j}, b j.val i • L (b j.val) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj_le : hK.eigenvalues j.val ≤ 0 := not_lt.mp j.property
    have hj_eq : hK.eigenvalues j.val = 0 :=
      le_antisymm hj_le (centerGram_eigenvalues_nonneg φ j.val)
    have hker : _root_.Matrix.gram ℝ (centeredFeature φ) *ᵥ ⇑(b j.val) = 0 := by
      rw [gram_centeredFeature_eq_centerGram, hK.mulVec_eigenvectorBasis j.val, hj_eq, zero_smul]
    have hLb : L (b j.val) = 0 := (gram_mulVec_eq_zero_iff_sum_smul_eq_zero _ _).mp hker
    rw [hLb, smul_zero]
  rw [hzero_part, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hL_pos : L (b j.val) =
    Real.sqrt (hK.eigenvalues j.val) • spectralEigenfunctions φ j.val := by
    rw [spectralEigenfunctions_eq_sum_centeredFeature φ j.property, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr j.property).ne', one_smul]
    rfl
  rw [hL_pos, smul_smul, mul_comm]

end SpectralEigenfunctions

end GramReduction

section HoffmanReconstructionError

variable {H : Type*} [NormedAddCommGroup H] [_root_.InnerProductSpace ℝ H]

/-- The linear span `Submodule.span ℝ (Set.range v)` of an indexed family `v : ι → H`. -/
def finiteSpan {ι : Type*} (v : ι → H) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range v)

/-- Definitional expansion of `PaperLib.InnerProductSpace.finiteSpan`. -/
theorem finiteSpan_def {ι : Type*} (v : ι → H) :
    finiteSpan v = Submodule.span ℝ (Set.range v) := by
  rfl

/-- Membership in `PaperLib.InnerProductSpace.finiteSpan v` unfolds to
`Submodule.span ℝ (Set.range v)`. -/
@[simp, grind =]
theorem mem_finiteSpan_iff {ι : Type*} (v : ι → H) (z : H) :
    z ∈ finiteSpan v ↔ z ∈ Submodule.span ℝ (Set.range v) := Iff.rfl

/-- Every vector `v i` belongs to `PaperLib.InnerProductSpace.finiteSpan v`. -/
theorem apply_mem_finiteSpan {ι : Type*} (v : ι → H) (i : ι) :
    v i ∈ finiteSpan v :=
  Submodule.subset_span ⟨i, rfl⟩

/-- For a finite index type `ι`, `PaperLib.InnerProductSpace.finiteSpan v` is finite-dimensional
over `ℝ`. -/
instance instFiniteDimensionalFiniteSpan {ι : Type*} [Finite ι] (v : ι → H) :
    FiniteDimensional ℝ (finiteSpan v) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range v)

/-- For a finite index type `ι`, `PaperLib.InnerProductSpace.finiteSpan v` is complete. -/
instance instCompleteSpaceFiniteSpan {ι : Type*} [Finite ι] (v : ι → H) :
    CompleteSpace (finiteSpan v) :=
  FiniteDimensional.completeSpace ℝ (finiteSpan v)

/-- For a finite index type `ι`, `PaperLib.InnerProductSpace.finiteSpan v` admits an orthogonal
projection without assuming completeness of `H`. -/
instance instHasOrthogonalProjectionFiniteSpan {ι : Type*} [Finite ι] (v : ι → H) :
    (finiteSpan v).HasOrthogonalProjection :=
  inferInstance

/-- The Hoffman reconstruction error `‖z‖ ^ 2 - ∑ j : Fin N, ⟪z, v j⟫_ℝ ^ 2` of `z : H`
relative to `v : Fin N → H`. -/
def hoffmanRecError {N : ℕ} (v : Fin N → H) (z : H) : ℝ :=
  ‖z‖ ^ 2 - ∑ j : Fin N, ⟪z, v j⟫_ℝ ^ 2

/-- Definitional expansion of `PaperLib.InnerProductSpace.hoffmanRecError`. -/
theorem hoffmanRecError_def {N : ℕ} (v : Fin N → H) (z : H) :
    hoffmanRecError v z = ‖z‖ ^ 2 - ∑ j : Fin N, ⟪z, v j⟫_ℝ ^ 2 := by
  rfl

/-- Algebraic inner-product factorization of `hoffmanRecError`. -/
theorem hoffmanRecError_eq_inner {N : ℕ} (v : Fin N → H) (z : H) :
    hoffmanRecError v z = ⟪z, z - ∑ j : Fin N, ⟪z, v j⟫_ℝ • v j⟫_ℝ := by
  rw [hoffmanRecError_def, inner_sub_right, real_inner_self_eq_norm_sq, inner_sum]
  simp_rw [real_inner_smul_right, sq]

/-- For an orthonormal family `v : Fin N → H`, the orthogonal projection onto
`PaperLib.InnerProductSpace.finiteSpan v` is `∑ j : Fin N, ⟪z, v j⟫_ℝ • v j`. -/
theorem starProjection_finiteSpan_eq_sum_of_orthonormal {N : ℕ} {v : Fin N → H}
    (hv : Orthonormal ℝ v) (z : H) :
    (finiteSpan v).starProjection z = ∑ j : Fin N, ⟪z, v j⟫_ℝ • v j := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (apply_mem_finiteSpan v j))
    fun w hw ↦ ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  rw [inner_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [real_inner_smul_right, inner_sub_left, hv.inner_left_fintype]
  simp

/-- When `v : Fin N → H` is orthonormal, `hoffmanRecError v z` equals the squared orthogonal
projection residual `‖z - (PaperLib.InnerProductSpace.finiteSpan v).starProjection z‖ ^ 2`. -/
theorem hoffmanRecError_eq_norm_sq_sub_starProjection {N : ℕ} {v : Fin N → H}
    (hv : Orthonormal ℝ v) (z : H) :
    hoffmanRecError v z =
      ‖z - (finiteSpan v).starProjection z‖ ^ 2 := by
  let S : Submodule ℝ H := finiteSpan v
  rw [hoffmanRecError_eq_inner, ← starProjection_finiteSpan_eq_sum_of_orthonormal hv z]
  have hp : ⟪S.starProjection z, z - S.starProjection z⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero z _ (S.starProjection_apply_mem z)
  calc
    ⟪z, z - S.starProjection z⟫_ℝ
      = ⟪(z - S.starProjection z) + S.starProjection z, z - S.starProjection z⟫_ℝ := by
        rw [sub_add_cancel]
    _ = ⟪z - S.starProjection z, z - S.starProjection z⟫_ℝ +
          ⟪S.starProjection z, z - S.starProjection z⟫_ℝ := inner_add_left _ _ _
    _ = ‖z - S.starProjection z‖ ^ 2 := by rw [hp, add_zero, real_inner_self_eq_norm_sq]

/-- For an orthonormal family `v : Fin N → H`, `hoffmanRecError v z` is nonnegative. -/
theorem hoffmanRecError_nonneg {N : ℕ} {v : Fin N → H} (hv : Orthonormal ℝ v) (z : H) :
    0 ≤ hoffmanRecError v z := by
  rw [hoffmanRecError_eq_norm_sq_sub_starProjection hv z]
  positivity

/-- For an orthonormal family `v : Fin N → H`, `hoffmanRecError v z = 0` if and only if
`z ∈ Submodule.span ℝ (Set.range v)`. -/
theorem hoffmanRecError_eq_zero_iff {N : ℕ} {v : Fin N → H} (hv : Orthonormal ℝ v) (z : H) :
    hoffmanRecError v z = 0 ↔ z ∈ Submodule.span ℝ (Set.range v) := by
  rw [hoffmanRecError_eq_norm_sq_sub_starProjection hv z, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff, mem_finiteSpan_iff]

section CenteredExpansion

variable {ι : Type*} [Fintype ι]

/-- Centered squared-norm expansion `‖y - familyMean φ‖ ^ 2` in terms of `⟪y, φ j⟫_ℝ` and
`⟪φ i, φ j⟫_ℝ`. -/
theorem norm_sq_sub_familyMean_eq (φ : ι → H) (y : H) :
    ‖y - familyMean φ‖ ^ 2 =
      ⟪y, y⟫_ℝ - 2 * (Fintype.card ι : ℝ)⁻¹ * ∑ j, ⟪y, φ j⟫_ℝ +
        ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ∑ i, ∑ j, ⟪φ i, φ j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, familyMean_def]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  simp only [sum_inner, inner_sum, real_inner_comm (φ _) y]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x i ↦ ⟪φ i, φ x⟫_ℝ)]
  ring

/-- Four-term centered Gram expansion of `⟪y - familyMean φ, centeredFeature φ j⟫_ℝ`. -/
theorem inner_sub_familyMean_centeredFeature (φ : ι → H) (y : H) (j : ι) :
    ⟪y - familyMean φ, centeredFeature φ j⟫_ℝ =
      ⟪y, φ j⟫_ℝ - (Fintype.card ι : ℝ)⁻¹ * ∑ n, ⟪φ n, φ j⟫_ℝ -
        (Fintype.card ι : ℝ)⁻¹ * ∑ l, ⟪y, φ l⟫_ℝ +
        ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ∑ n, ∑ l, ⟪φ n, φ l⟫_ℝ := by
  rw [centeredFeature_apply, familyMean_def]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  simp only [sum_inner, inner_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x i ↦ ⟪φ i, φ x⟫_ℝ)]
  ring

/-- Four-term centered Gram expansion of `⟪y - familyMean φ, ∑ j, α j • centeredFeature φ j⟫_ℝ`.
-/
theorem inner_sub_familyMean_sum_smul_centeredFeature_eq (φ : ι → H) (y : H) (α : ι → ℝ) :
    ⟪y - familyMean φ, ∑ j, α j • centeredFeature φ j⟫_ℝ =
      ∑ j, α j * (⟪y, φ j⟫_ℝ - (Fintype.card ι : ℝ)⁻¹ * ∑ n, ⟪φ n, φ j⟫_ℝ -
        (Fintype.card ι : ℝ)⁻¹ * ∑ l, ⟪y, φ l⟫_ℝ +
        ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ∑ n, ∑ l, ⟪φ n, φ l⟫_ℝ) := by
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, inner_sub_familyMean_centeredFeature]

/-- Four-term centered Gram expansion of `⟪y - familyMean φ, ∑ j, α j • φ j⟫_ℝ` whenever
`∑ j, α j = 0`. -/
theorem inner_sub_familyMean_sum_smul_eq (φ : ι → H) (y : H) {α : ι → ℝ}
    (hsum : ∑ j, α j = 0) :
    ⟪y - familyMean φ, ∑ j, α j • φ j⟫_ℝ =
      ∑ j, α j * (⟪y, φ j⟫_ℝ - (Fintype.card ι : ℝ)⁻¹ * ∑ n, ⟪φ n, φ j⟫_ℝ -
        (Fintype.card ι : ℝ)⁻¹ * ∑ l, ⟪y, φ l⟫_ℝ +
        ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ∑ n, ∑ l, ⟪φ n, φ l⟫_ℝ) := by
  rw [← sum_smul_centeredFeature_eq_of_sum_eq_zero φ hsum]
  exact inner_sub_familyMean_sum_smul_centeredFeature_eq φ y α

end CenteredExpansion

end HoffmanReconstructionError

section Witnesses

/-- Positive witness in `EuclideanSpace ℝ (Fin 2)` for `φ = ![e₀, -e₀]`: `e₀` is a unit
eigenvector of `featureCovOp φ` with positive eigenvalue `1`, `hoffmanRecError ![e₀] (e₀ + e₁) = 1`,
and `hoffmanRecError ![e₀] e₀ = 0`. -/
theorem positive_witness_featureCovOp_finTwo :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
    ‖e₀‖ = 1 ∧
      featureCovOp φ e₀ = (1 : ℝ) • e₀ ∧
      hoffmanRecError ![e₀] (e₀ + e₁) = 1 ∧
      0 < hoffmanRecError ![e₀] (e₀ + e₁) ∧
      hoffmanRecError ![e₀] e₀ = 0 := by
  intro e₀ e₁ φ
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  have he₀₀ : ⟪e₀, e₀⟫_ℝ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_one 0
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_one 1
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)
  have hcov : featureCovOp φ e₀ = (1 : ℝ) • e₀ := by
    rw [featureCovOp_apply, Fintype.card_fin, Fin.sum_univ_two]
    simp only [φ, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, inner_neg_left, smul_neg,
      neg_smul, neg_neg]
    rw [he₀₀, one_smul, ← two_smul ℝ e₀, smul_smul]
    norm_num
  have hrec_pos : hoffmanRecError ![e₀] (e₀ + e₁) = 1 := by
    rw [hoffmanRecError_def, Fin.sum_univ_one, _root_.Matrix.cons_val_zero,
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_add_left, he₀₀, he₁₁, he₀₁, he₁₀]
    norm_num
  have hrec_zero : hoffmanRecError ![e₀] e₀ = 0 := by
    rw [hoffmanRecError_def, Fin.sum_univ_one, _root_.Matrix.cons_val_zero,
      ← real_inner_self_eq_norm_sq, he₀₀]
    norm_num
  exact ⟨he₀_norm, hcov, hrec_pos, by linarith, hrec_zero⟩

/-- Negative witness in `EuclideanSpace ℝ (Fin 2)` for `φ = ![e₀, -e₀]`: `e₁` is a nonzero
eigenvector of `featureCovOp φ` with eigenvalue `0` that does not lie in
`Submodule.span ℝ (Set.range φ)`. -/
theorem negative_witness_featureCovOp_zero_eigenvalue_not_mem_span :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
    e₁ ≠ 0 ∧
      featureCovOp φ e₁ = (0 : ℝ) • e₁ ∧
      e₁ ∉ Submodule.span ℝ (Set.range φ) := by
  intro e₀ e₁ φ
  have he₁_ne : e₁ ≠ 0 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 1
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have hcov : featureCovOp φ e₁ = (0 : ℝ) • e₁ := by
    rw [featureCovOp_apply, Fin.sum_univ_two]
    simp [φ, inner_neg_left, he₀₁]
  have hnot_mem : e₁ ∉ Submodule.span ℝ (Set.range φ) := by
    intro hmem
    have hperp : e₁ ∈ (Submodule.span ℝ (Set.range φ))ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨i, rfl⟩
        fin_cases i
        · simpa [φ] using he₀₁
        · simp [φ, inner_neg_left, he₀₁]
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]
    exact he₁_ne ((Submodule.orthogonal_disjoint _).eq_bot.le ⟨hmem, hperp⟩)
  exact ⟨he₁_ne, hcov, hnot_mem⟩

end Witnesses

end PaperLib.InnerProductSpace
