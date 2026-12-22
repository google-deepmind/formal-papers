module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Finite-Dimensional Riesz Systems, Gram Matrices, and Singular Systems

This module develops Riesz representation, Gram-matrix spectral factorization, orthonormalized
Riesz functions, singular systems, and spectral Moore–Penrose expansions for continuous linear
operators `K : H →L[ℝ] EuclideanSpace ℝ (Fin N)` on a real Hilbert space `H`.

## Main declarations

* Riesz representers, adjoint, and Gram matrix:
  `ContinuousLinearMap.isClosed_range_fin`, `ContinuousLinearMap.rieszRepresenter`,
  `ContinuousLinearMap.inner_rieszRepresenter_eq`,
  `ContinuousLinearMap.inner_rieszRepresenter_right`,
  `ContinuousLinearMap.adjoint_apply_eq_sum_rieszRepresenter`,
  `ContinuousLinearMap.ker_orthogonal_eq_range_adjoint`,
  `ContinuousLinearMap.ker_orthogonal_eq_span_rieszRepresenters`,
  `ContinuousLinearMap.moorePenrose_mem_span_rieszRepresenters`,
  `ContinuousLinearMap.exists_moorePenrose_eq_sum_rieszRepresenter`,
  `ContinuousLinearMap.gramMatrix`, `ContinuousLinearMap.isHermitian_gramMatrix`,
  `ContinuousLinearMap.posSemidef_gramMatrix`,
  `ContinuousLinearMap.apply_sum_rieszRepresenter`,
  `ContinuousLinearMap.norm_sum_rieszRepresenter_sq`,
  `ContinuousLinearMap.eq_moorePenrose_of_gramMatrix_mulVec`,
  `ContinuousLinearMap.posDef_gramMatrix_iff_linearIndependent`,
  `ContinuousLinearMap.posDef_gramMatrix_iff_surjective`,
  `ContinuousLinearMap.exists_nonzero_ker_of_not_mem_span_rieszRepresenters`.
* Spectral factorization and singular system:
  `ContinuousLinearMap.eigMatrix`, `ContinuousLinearMap.eigMatrix_apply`,
  `ContinuousLinearMap.transpose_mul_eigMatrix`, `ContinuousLinearMap.eigMatrix_mul_transpose`,
  `ContinuousLinearMap.gramMatrix_mulVec_iff_spectral_factorization`,
  `ContinuousLinearMap.gramEigval`, `ContinuousLinearMap.gramEigvec`,
  `ContinuousLinearMap.gramEigval_antitone`, `ContinuousLinearMap.gramMatrix_mulVec_gramEigvec`,
  `ContinuousLinearMap.gramEigval_nonneg`, `ContinuousLinearMap.gramEigval_pos_of_posDef`,
  `ContinuousLinearMap.orthoRiesz`, `ContinuousLinearMap.orthoCoeff`,
  `ContinuousLinearMap.inner_orthoRiesz_eq`, `ContinuousLinearMap.apply_orthoRiesz`,
  `ContinuousLinearMap.adjoint_eigvec_eq`, `ContinuousLinearMap.adjoint_apply_orthoRiesz`,
  `ContinuousLinearMap.apply_adjoint_eigvec`, `ContinuousLinearMap.orthoRiesz_orthonormal`,
  `ContinuousLinearMap.span_orthoRiesz_eq_ker_orthogonal`,
  `ContinuousLinearMap.spectralCoeff`, `ContinuousLinearMap.gramMatrix_mulVec_spectralCoeff`,
  `ContinuousLinearMap.moorePenrose_eq_sum_orthoRiesz`,
  `ContinuousLinearMap.moorePenrose_eq_sum_spectralCoeff`,
  `ContinuousLinearMap.spectralSqrtFactor`,
  `ContinuousLinearMap.spectralSqrtFactor_mulVec_spectralCoeff`,
  `ContinuousLinearMap.norm_moorePenrose_eq_norm_orthoCoeff`,
  `ContinuousLinearMap.norm_moorePenrose_eq_norm_spectralSqrtFactor`.

## References

* Patricia Díaz de Alba, Luisa Fermo, Federica Pes, Giuseppe Rodriguez, *Regularized
  minimal-norm solution of an overdetermined system of first kind integral equations*,
  arXiv:2201.12054 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProduct InnerProductSpace Matrix

namespace ContinuousLinearMap

/-! ### Riesz representers, adjoint, orthogonal kernel, and Gram matrix -/

section RieszGram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-- Every continuous linear operator into `EuclideanSpace ℝ (Fin N)` has closed range. -/
theorem isClosed_range_fin (K : H →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    IsClosed (K.range : Set (EuclideanSpace ℝ (Fin N))) :=
  Submodule.isClosed_of_finiteDimensional _

variable [CompleteSpace H] (K : H →L[ℝ] EuclideanSpace ℝ (Fin N))

/-- The `j`-th Riesz representer of `K : H →L[ℝ] EuclideanSpace ℝ (Fin N)`. -/
@[expose]
noncomputable def rieszRepresenter (j : Fin N) : H :=
  K.adjoint (EuclideanSpace.single j 1)

/-- The inner product against `K.rieszRepresenter j` recovers the `j`-th coordinate of `K f`. -/
@[simp]
theorem inner_rieszRepresenter_eq (j : Fin N) (f : H) :
    ⟪K.rieszRepresenter j, f⟫_ℝ = K f j := by
  rw [rieszRepresenter, adjoint_inner_left, EuclideanSpace.inner_single_left]; simp

/-- Symmetric form of `inner_rieszRepresenter_eq`. -/
theorem inner_rieszRepresenter_right (j : Fin N) (f : H) :
    ⟪f, K.rieszRepresenter j⟫_ℝ = K f j := by
  rw [real_inner_comm, inner_rieszRepresenter_eq]

/-- The adjoint `K.adjoint g` is the linear combination of Riesz representers with coefficients
`g j`. -/
theorem adjoint_apply_eq_sum_rieszRepresenter (g : EuclideanSpace ℝ (Fin N)) :
    K.adjoint g = ∑ j : Fin N, g j • K.rieszRepresenter j := by
  have hg : g = ∑ j : Fin N, g j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  conv_lhs => rw [hg]
  simp [rieszRepresenter]

/-- The orthogonal complement of `ker K` coincides with the range of `K.adjoint`. -/
theorem ker_orthogonal_eq_range_adjoint :
    (LinearMap.ker (K : H →ₗ[ℝ] EuclideanSpace ℝ (Fin N)))ᗮ =
      LinearMap.range (K.adjoint : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] H) :=
  (K.range_adjoint_eq_orthogonal_ker_of_isClosed_range K.isClosed_range_fin).symm

/-- The orthogonal complement of `ker K` is spanned by the Riesz representers of `K`. -/
theorem ker_orthogonal_eq_span_rieszRepresenters :
    (LinearMap.ker (K : H →ₗ[ℝ] EuclideanSpace ℝ (Fin N)))ᗮ =
      Submodule.span ℝ (Set.range K.rieszRepresenter) := by
  rw [K.ker_orthogonal_eq_range_adjoint]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨g, rfl⟩
    change K.adjoint g ∈ Submodule.span ℝ (Set.range K.rieszRepresenter)
    rw [K.adjoint_apply_eq_sum_rieszRepresenter g]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩; exact ⟨EuclideanSpace.single j (1 : ℝ), rfl⟩

/-- The Moore–Penrose pseudoinverse lies in the linear span of the Riesz representers. -/
theorem moorePenrose_mem_span_rieszRepresenters (g : EuclideanSpace ℝ (Fin N)) :
    K.moorePenrose K.isClosed_range_fin g ∈ Submodule.span ℝ (Set.range K.rieszRepresenter) := by
  rw [← K.ker_orthogonal_eq_span_rieszRepresenters]
  exact K.moorePenrose_apply_mem_ker_orthogonal K.isClosed_range_fin g

/-- The Moore–Penrose minimal-norm solution is a linear combination of the Riesz representers. -/
theorem exists_moorePenrose_eq_sum_rieszRepresenter (g : EuclideanSpace ℝ (Fin N)) :
    ∃ c : Fin N → ℝ, K.moorePenrose K.isClosed_range_fin g =
      ∑ j : Fin N, c j • K.rieszRepresenter j := by
  have hmem : K.moorePenrose K.isClosed_range_fin g ∈
      LinearMap.range (K.adjoint : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] H) := by
    rw [← K.ker_orthogonal_eq_range_adjoint]
    exact K.moorePenrose_apply_mem_ker_orthogonal K.isClosed_range_fin g
  rcases hmem with ⟨c, hc⟩
  exact ⟨fun j ↦ c j, by rw [← hc]; exact K.adjoint_apply_eq_sum_rieszRepresenter c⟩

/-- The Gram matrix `G_{ij} = ⟪K.rieszRepresenter i, K.rieszRepresenter j⟫_ℝ`. -/
@[expose]
noncomputable def gramMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.gram ℝ K.rieszRepresenter

/-- The Gram matrix of `K` is symmetric (Hermitian). -/
theorem isHermitian_gramMatrix : K.gramMatrix.IsHermitian :=
  Matrix.isHermitian_gram ℝ K.rieszRepresenter

/-- Entrywise inner-product formula for `K.gramMatrix`. -/
@[simp]
theorem gramMatrix_apply (i j : Fin N) :
    K.gramMatrix i j = ⟪K.rieszRepresenter i, K.rieszRepresenter j⟫_ℝ := rfl

/-- The Gram matrix of `K` is positive semidefinite. -/
theorem posSemidef_gramMatrix : K.gramMatrix.PosSemidef :=
  Matrix.posSemidef_gram ℝ K.rieszRepresenter

/-- Applying `K` to a linear combination of its Riesz representers multiplies by `K.gramMatrix`. -/
theorem apply_sum_rieszRepresenter (c : Fin N → ℝ) :
    K (∑ j : Fin N, c j • K.rieszRepresenter j) = WithLp.toLp 2 (K.gramMatrix *ᵥ c) := by
  ext i
  rw [← K.inner_rieszRepresenter_eq i, inner_sum]
  simp only [inner_smul_right, Matrix.mulVec, dotProduct, gramMatrix, Matrix.gram_apply, mul_comm]

/-- The squared norm of a linear combination of Riesz representers is the Gram quadratic form. -/
theorem norm_sum_rieszRepresenter_sq (c : Fin N → ℝ) :
    ‖∑ j : Fin N, c j • K.rieszRepresenter j‖ ^ 2 = c ⬝ᵥ (K.gramMatrix *ᵥ c) := by
  have h := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) K.rieszRepresenter c c
  rw [star_trivial, real_inner_self_eq_norm_sq] at h
  exact h.symm

/-- Any Riesz-span vector whose coefficients solve `K.gramMatrix *ᵥ c = g.ofLp` coincides with
`K.moorePenrose K.isClosed_range_fin g`. -/
theorem eq_moorePenrose_of_gramMatrix_mulVec {c : Fin N → ℝ} {g : EuclideanSpace ℝ (Fin N)}
    (hc : K.gramMatrix *ᵥ c = g.ofLp) :
    ∑ j : Fin N, c j • K.rieszRepresenter j = K.moorePenrose K.isClosed_range_fin g := by
  have hKx : K (∑ j : Fin N, c j • K.rieszRepresenter j) = g := by
    rw [K.apply_sum_rieszRepresenter, hc]
  have hx_mem : (∑ j : Fin N, c j • K.rieszRepresenter j) ∈
      (LinearMap.ker (K : H →ₗ[ℝ] EuclideanSpace ℝ (Fin N)))ᗮ := by
    rw [K.ker_orthogonal_eq_span_rieszRepresenters]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hcomp := DFunLike.congr_fun
    (K.moorePenrose_comp_eq_starProjection_ker_orthogonal K.isClosed_range_fin)
    (∑ j : Fin N, c j • K.rieszRepresenter j)
  simp only [comp_apply, Submodule.starProjection_eq_self_iff.mpr hx_mem, hKx] at hcomp
  exact hcomp.symm

/-- `K.gramMatrix` is positive definite iff the Riesz representers are linearly independent. -/
theorem posDef_gramMatrix_iff_linearIndependent :
    K.gramMatrix.PosDef ↔ LinearIndependent ℝ K.rieszRepresenter :=
  Matrix.posDef_gram_iff_linearIndependent

/-- `K.gramMatrix` is positive definite iff `K` is surjective. -/
theorem posDef_gramMatrix_iff_surjective : K.gramMatrix.PosDef ↔ Function.Surjective K := by
  rw [K.posDef_gramMatrix_iff_linearIndependent]
  refine ⟨fun hli g ↦ ?_, fun hsurj ↦ ?_⟩
  · have hpos := K.posDef_gramMatrix_iff_linearIndependent.mpr hli
    have hunit : IsUnit K.gramMatrix.det := isUnit_iff_ne_zero.mpr hpos.det_pos.ne'
    refine ⟨∑ j : Fin N, (K.gramMatrix⁻¹ *ᵥ g.ofLp) j • K.rieszRepresenter j, ?_⟩
    rw [K.apply_sum_rieszRepresenter, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
  · rw [Fintype.linearIndependent_iff]; intro c hc j
    have hzero : K.adjoint (WithLp.toLp 2 c) = 0 := by
      rw [K.adjoint_apply_eq_sum_rieszRepresenter]; exact hc
    obtain ⟨f, hf⟩ := hsurj (EuclideanSpace.single j (1 : ℝ))
    have hinner : ⟪K f, WithLp.toLp 2 c⟫_ℝ = 0 := by
      rw [← adjoint_inner_right, hzero, inner_zero_right]
    rw [hf, EuclideanSpace.inner_single_left] at hinner; simpa using hinner

/-- Finite-data underdetermination: any `ψ` outside `span (range K.rieszRepresenter)` yields a
nonzero vector `φ ∈ K.ker` such that `K (f + α • φ) = K f` for all `f` and `α`. -/
theorem exists_nonzero_ker_of_not_mem_span_rieszRepresenters {ψ : H}
    (hψ : ψ ∉ Submodule.span ℝ (Set.range K.rieszRepresenter)) :
    ∃ φ : H, φ ≠ 0 ∧ φ ∈ LinearMap.ker (K : H →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) ∧
      ∀ (f : H) (α : ℝ), K (f + α • φ) = K f := by
  set S : Submodule ℝ H := Submodule.span ℝ (Set.range K.rieszRepresenter)
  have : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range K.rieszRepresenter)
  have : CompleteSpace S := (Submodule.isClosed_of_finiteDimensional S).completeSpace_coe
  set φ : H := ψ - S.starProjection ψ
  have hφ_ker : φ ∈ LinearMap.ker (K : H →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) := by
    rw [LinearMap.mem_ker, coe_coe]; ext j; rw [← K.inner_rieszRepresenter_eq j]
    exact (Submodule.mem_orthogonal S φ).mp (S.sub_starProjection_mem_orthogonal ψ) _
      (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨φ, fun h0 ↦ hψ ((sub_eq_zero.mp h0).symm ▸ S.starProjection_apply_mem ψ), hφ_ker,
    fun f α ↦ ?_⟩
  rw [LinearMap.mem_ker, coe_coe] at hφ_ker
  rw [map_add, map_smul, hφ_ker, smul_zero, add_zero]

end RieszGram

/-! ### Spectral factorization, orthonormalized Riesz functions, and singular system -/

section SpectralBasis

variable {N : ℕ}

/-- The orthogonal matrix `U` whose `j`-th column is `u j`. -/
@[expose]
noncomputable def eigMatrix (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) :
    Matrix (Fin N) (Fin N) ℝ :=
  (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.toMatrix u.toBasis

/-- Entrywise formula: `(eigMatrix u) i j = u j i`. -/
@[simp]
theorem eigMatrix_apply (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) (i j : Fin N) :
    eigMatrix u i j = u j i := rfl

/-- Orthogonality of `eigMatrix u`: `Uᵀ * U = 1`. -/
theorem transpose_mul_eigMatrix (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) :
    (eigMatrix u)ᵀ * eigMatrix u = 1 := by
  simpa [eigMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (EuclideanSpace.basisFun (Fin N) ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self u

/-- Orthogonality of `eigMatrix u`: `U * Uᵀ = 1`. -/
theorem eigMatrix_mul_transpose (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) :
    eigMatrix u * (eigMatrix u)ᵀ = 1 := by
  simpa [eigMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (EuclideanSpace.basisFun (Fin N) ℝ).toMatrix_orthonormalBasis_self_mul_conjTranspose u

/-- Multiplying `(eigMatrix u)ᵀ` by `g.ofLp` yields the inner-product coordinates `⟪u ℓ, g⟫_ℝ`. -/
theorem transpose_eigMatrix_mulVec (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N)) (ℓ : Fin N) :
    ((eigMatrix u)ᵀ *ᵥ g.ofLp) ℓ = ⟪u ℓ, g⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.transpose_apply, eigMatrix_apply, mul_comm]

/-- Multiplying `eigMatrix u` by `a` yields `∑ ℓ, a ℓ • u ℓ`. -/
theorem eigMatrix_mulVec_eq_sum (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (a : Fin N → ℝ) : WithLp.toLp 2 (eigMatrix u *ᵥ a) = ∑ ℓ : Fin N, a ℓ • u ℓ := by
  ext i; simp [Matrix.mulVec, dotProduct, eigMatrix_apply, mul_comm]

/-- The `ℓ`-th orthonormal expansion coefficient `⟪u ℓ, g⟫_ℝ / √(lam ℓ)`. -/
@[expose]
noncomputable def orthoCoeff (lam : Fin N → ℝ)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N)) (ℓ : Fin N) : ℝ :=
  ⟪u ℓ, g⟫_ℝ / Real.sqrt (lam ℓ)

/-- Evaluation formula for `orthoCoeff`. -/
@[simp]
theorem orthoCoeff_apply (lam : Fin N → ℝ)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N)) (ℓ : Fin N) :
    orthoCoeff lam u g ℓ = ⟪u ℓ, g⟫_ℝ / Real.sqrt (lam ℓ) := rfl

/-- Spectral solution coefficient vector `∑ ℓ, (⟪u ℓ, g⟫_ℝ / lam ℓ) • u ℓ`. -/
@[expose]
noncomputable def spectralCoeff (lam : Fin N → ℝ)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ∑ ℓ : Fin N, (⟪u ℓ, g⟫_ℝ / lam ℓ) • u ℓ

/-- Spectral square-root factor `L = diag(√lam) * Uᵀ`. -/
@[expose]
noncomputable def spectralSqrtFactor (lam : Fin N → ℝ)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (Real.sqrt ∘ lam) * (eigMatrix u)ᵀ

/-- Entrywise formula `(spectralSqrtFactor lam u *ᵥ c) ℓ = √(lam ℓ) * ⟪u ℓ, toLp 2 c⟫_ℝ`. -/
theorem spectralSqrtFactor_mulVec_apply (lam : Fin N → ℝ)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) (c : Fin N → ℝ) (ℓ : Fin N) :
    (spectralSqrtFactor lam u *ᵥ c) ℓ = Real.sqrt (lam ℓ) * ⟪u ℓ, WithLp.toLp 2 c⟫_ℝ := by
  rw [spectralSqrtFactor, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Function.comp_apply, transpose_eigMatrix_mulVec]

/-- Applying `L = diag(√lam) * Uᵀ` to `spectralCoeff lam u g` recovers `orthoCoeff lam u g`. -/
theorem spectralSqrtFactor_mulVec_spectralCoeff {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    spectralSqrtFactor lam u *ᵥ (spectralCoeff lam u g).ofLp = orthoCoeff lam u g := by
  ext ℓ; rw [spectralSqrtFactor_mulVec_apply]
  have hinner : ⟪u ℓ, spectralCoeff lam u g⟫_ℝ = ⟪u ℓ, g⟫_ℝ / lam ℓ := by
    rw [spectralCoeff, inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp u.orthonormal]; simp
  change Real.sqrt (lam ℓ) * ⟪u ℓ, spectralCoeff lam u g⟫_ℝ = orthoCoeff lam u g ℓ
  rw [hinner, orthoCoeff]
  have hs : Real.sqrt (lam ℓ) ≠ 0 := (Real.sqrt_pos.mpr (hpos ℓ)).ne'
  have hsq : Real.sqrt (lam ℓ) * Real.sqrt (lam ℓ) = lam ℓ := Real.mul_self_sqrt (hpos ℓ).le
  calc Real.sqrt (lam ℓ) * (⟪u ℓ, g⟫_ℝ / lam ℓ)
      = Real.sqrt (lam ℓ) * (⟪u ℓ, g⟫_ℝ / (Real.sqrt (lam ℓ) * Real.sqrt (lam ℓ))) := by rw [hsq]
    _ = ⟪u ℓ, g⟫_ℝ / Real.sqrt (lam ℓ) := by field_simp [hs]

end SpectralBasis

section SpectralSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {N : ℕ}
variable (K : H →L[ℝ] EuclideanSpace ℝ (Fin N))

/-- Column-eigenvector relations for an orthonormal basis `u` are equivalent to the spectral
factorization `K.gramMatrix = U * diagonal lam * Uᵀ`. -/
theorem gramMatrix_mulVec_iff_spectral_factorization
    (lam : Fin N → ℝ) (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) :
    (∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp) ↔
      K.gramMatrix = eigMatrix u * Matrix.diagonal lam * (eigMatrix u)ᵀ := by
  constructor
  · intro hspec
    have hmul : K.gramMatrix * eigMatrix u = eigMatrix u * Matrix.diagonal lam := by
      ext i ℓ
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, eigMatrix_apply,
        Matrix.diagonal_apply, mul_comm] using congrFun (hspec ℓ) i
    calc
      K.gramMatrix = K.gramMatrix * (eigMatrix u * (eigMatrix u)ᵀ) := by
        rw [eigMatrix_mul_transpose, Matrix.mul_one]
      _ = (K.gramMatrix * eigMatrix u) * (eigMatrix u)ᵀ := by rw [Matrix.mul_assoc]
      _ = eigMatrix u * Matrix.diagonal lam * (eigMatrix u)ᵀ := by rw [hmul]
  · intro hfac ℓ
    have hcol : (eigMatrix u)ᵀ *ᵥ (u ℓ).ofLp = Pi.single ℓ 1 := by
      ext k; rw [transpose_eigMatrix_mulVec, orthonormal_iff_ite.mp u.orthonormal, Pi.single_apply]
    rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol,
      Matrix.diagonal_mulVec_single, mul_one]
    ext i; simp [Matrix.mulVec_single, eigMatrix_apply, mul_comm]

/-- Canonical nonincreasing eigenvalues of `K.gramMatrix`, indexed by `Fin N`. -/
@[expose]
noncomputable def gramEigval : Fin N → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr K.isHermitian_gramMatrix).eigenvalues
    finrank_euclideanSpace_fin

/-- Canonical orthonormal eigenbasis of `K.gramMatrix`, ordered consistently with `gramEigval`. -/
@[expose]
noncomputable def gramEigvec : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr K.isHermitian_gramMatrix).eigenvectorBasis
    finrank_euclideanSpace_fin

/-- The canonical eigenvalues `K.gramEigval` are antitone (nonincreasing). -/
theorem gramEigval_antitone : Antitone K.gramEigval :=
  LinearMap.IsSymmetric.eigenvalues_antitone _ _

/-- The canonical eigenvector relation `K.gramMatrix *ᵥ (K.gramEigvec ℓ).ofLp =
K.gramEigval ℓ • (K.gramEigvec ℓ).ofLp`. -/
theorem gramMatrix_mulVec_gramEigvec (ℓ : Fin N) :
    K.gramMatrix *ᵥ (K.gramEigvec ℓ).ofLp = K.gramEigval ℓ • (K.gramEigvec ℓ).ofLp :=
  congrArg WithLp.ofLp ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
    K.isHermitian_gramMatrix).apply_eigenvectorBasis finrank_euclideanSpace_fin ℓ)

private lemma dotProduct_gramEigvec_self (ℓ : Fin N) :
    (K.gramEigvec ℓ).ofLp ⬝ᵥ (K.gramEigvec ℓ).ofLp = 1 := by
  have hnorm := K.gramEigvec.orthonormal.1 ℓ
  rw [← sq_eq_one_iff.mpr (Or.inl hnorm), ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Every canonical eigenvalue of `K.gramMatrix` is nonnegative. -/
theorem gramEigval_nonneg (ℓ : Fin N) : 0 ≤ K.gramEigval ℓ := by
  have hpsd := K.posSemidef_gramMatrix.dotProduct_mulVec_nonneg (K.gramEigvec ℓ).ofLp
  rw [star_trivial, K.gramMatrix_mulVec_gramEigvec, dotProduct_smul, smul_eq_mul,
    K.dotProduct_gramEigvec_self, mul_one] at hpsd
  exact hpsd

/-- If `K.gramMatrix` is positive definite, every canonical eigenvalue is strictly positive. -/
theorem gramEigval_pos_of_posDef (hpos : K.gramMatrix.PosDef) (ℓ : Fin N) : 0 < K.gramEigval ℓ := by
  have hne : (K.gramEigvec ℓ).ofLp ≠ 0 := fun h0 ↦
    K.gramEigvec.orthonormal.ne_zero ℓ (by ext i; exact congrFun h0 i)
  have hpd := hpos.dotProduct_mulVec_pos hne
  rw [star_trivial, K.gramMatrix_mulVec_gramEigvec, dotProduct_smul, smul_eq_mul,
    K.dotProduct_gramEigvec_self, mul_one] at hpd
  exact hpd

/-- The `ℓ`-th orthonormalized Riesz function (right singular vector of `K`). -/
@[expose]
noncomputable def orthoRiesz (lam : Fin N → ℝ)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) (ℓ : Fin N) : H :=
  ∑ j : Fin N, (u ℓ j / Real.sqrt (lam ℓ)) • K.rieszRepresenter j

/-- Definitional unfolding of `K.orthoRiesz`. -/
theorem orthoRiesz_def (lam : Fin N → ℝ)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) (ℓ : Fin N) :
    K.orthoRiesz lam u ℓ = ∑ j : Fin N, (u ℓ j / Real.sqrt (lam ℓ)) • K.rieszRepresenter j := rfl

/-- Pairwise inner products of orthonormalized Riesz functions satisfy `δ_{kh}`. -/
theorem inner_orthoRiesz_eq {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    {k h : Fin N} (hk : 0 < lam k) (hh : 0 < lam h) :
    ⟪K.orthoRiesz lam u k, K.orthoRiesz lam u h⟫_ℝ = if k = h then 1 else 0 := by
  have hgram := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) K.rieszRepresenter
    (fun j ↦ u k j / Real.sqrt (lam k)) (fun j ↦ u h j / Real.sqrt (lam h))
  rw [star_trivial] at hgram
  change ⟪∑ j : Fin N, (u k j / Real.sqrt (lam k)) • K.rieszRepresenter j,
      ∑ j : Fin N, (u h j / Real.sqrt (lam h)) • K.rieszRepresenter j⟫_ℝ = _
  rw [← hgram]
  have hmul : Matrix.gram ℝ K.rieszRepresenter *ᵥ (fun j ↦ u h j / Real.sqrt (lam h)) =
      (lam h / Real.sqrt (lam h)) • (u h).ofLp := by
    have hsmul : (fun j ↦ u h j / Real.sqrt (lam h)) = (Real.sqrt (lam h))⁻¹ • (u h).ofLp := by
      ext j; simp [div_eq_inv_mul]
    rw [hsmul, Matrix.mulVec_smul, show Matrix.gram ℝ K.rieszRepresenter = K.gramMatrix from rfl,
      hspec h, smul_smul, div_eq_inv_mul, mul_comm]
  have hdot : (fun j ↦ u k j / Real.sqrt (lam k)) ⬝ᵥ
      ((lam h / Real.sqrt (lam h)) • (u h).ofLp) =
      (lam h / (Real.sqrt (lam k) * Real.sqrt (lam h))) * ⟪u k, u h⟫_ℝ := by
    rw [dotProduct_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hvec : (fun j ↦ u k j / Real.sqrt (lam k)) = (Real.sqrt (lam k))⁻¹ • (u k).ofLp := by
      ext j; simp [div_eq_inv_mul]
    rw [hvec, smul_dotProduct, smul_eq_mul, dotProduct_comm]; ring
  rw [hmul, hdot, orthonormal_iff_ite.mp u.orthonormal]
  split_ifs with hkh
  · subst hkh; rw [Real.mul_self_sqrt hk.le, div_self hk.ne', mul_one]
  · rw [mul_zero]

/-- Forward singular-vector equation: `K (K.orthoRiesz lam u ℓ) = √(lam ℓ) • u ℓ`. -/
theorem apply_orthoRiesz {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    {ℓ : Fin N} (hℓ : 0 < lam ℓ) :
    K (K.orthoRiesz lam u ℓ) = Real.sqrt (lam ℓ) • u ℓ := by
  rw [orthoRiesz, K.apply_sum_rieszRepresenter]
  have hvec : (fun j ↦ u ℓ j / Real.sqrt (lam ℓ)) = (Real.sqrt (lam ℓ))⁻¹ • (u ℓ).ofLp := by
    ext j; simp [div_eq_inv_mul]
  rw [hvec, Matrix.mulVec_smul, hspec ℓ, smul_smul]
  have hcoeff : (Real.sqrt (lam ℓ))⁻¹ * lam ℓ = Real.sqrt (lam ℓ) := by
    have hs : Real.sqrt (lam ℓ) ≠ 0 := (Real.sqrt_pos.mpr hℓ).ne'
    have hsq : Real.sqrt (lam ℓ) * Real.sqrt (lam ℓ) = lam ℓ := Real.mul_self_sqrt hℓ.le
    calc (Real.sqrt (lam ℓ))⁻¹ * lam ℓ
        = (Real.sqrt (lam ℓ))⁻¹ * (Real.sqrt (lam ℓ) * Real.sqrt (lam ℓ)) := by rw [hsq]
      _ = ((Real.sqrt (lam ℓ))⁻¹ * Real.sqrt (lam ℓ)) * Real.sqrt (lam ℓ) := by rw [mul_assoc]
      _ = Real.sqrt (lam ℓ) := by rw [inv_mul_cancel₀ hs, one_mul]
  rw [hcoeff]; rfl

/-- Adjoint singular-vector equation: `K.adjoint (u ℓ) = √(lam ℓ) • K.orthoRiesz lam u ℓ`. -/
theorem adjoint_eigvec_eq {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    {ℓ : Fin N} (hℓ : 0 < lam ℓ) :
    K.adjoint (u ℓ) = Real.sqrt (lam ℓ) • K.orthoRiesz lam u ℓ := by
  rw [K.adjoint_apply_eq_sum_rieszRepresenter, orthoRiesz, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [smul_smul, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hℓ).ne']

/-- Normal-equation eigenvector identity for `K* K`. -/
theorem adjoint_apply_orthoRiesz {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    {ℓ : Fin N} (hℓ : 0 < lam ℓ) :
    K.adjoint (K (K.orthoRiesz lam u ℓ)) = lam ℓ • K.orthoRiesz lam u ℓ := by
  rw [K.apply_orthoRiesz hspec hℓ, map_smul, K.adjoint_eigvec_eq hℓ, smul_smul,
    Real.mul_self_sqrt hℓ.le]

/-- Normal-equation eigenvector identity for `K K*`. -/
theorem apply_adjoint_eigvec {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp) (ℓ : Fin N) :
    K (K.adjoint (u ℓ)) = lam ℓ • u ℓ := by
  rw [K.adjoint_apply_eq_sum_rieszRepresenter, K.apply_sum_rieszRepresenter, hspec ℓ]; rfl

/-- Under positive eigenvalues, `K.orthoRiesz lam u` is an orthonormal family in `H`. -/
theorem orthoRiesz_orthonormal {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) : Orthonormal ℝ (K.orthoRiesz lam u) :=
  orthonormal_iff_ite.mpr fun k h ↦ K.inner_orthoRiesz_eq hspec (hpos k) (hpos h)

/-- Under positive eigenvalues, `K.orthoRiesz lam u` spans `(ker K)ᗮ`. -/
theorem span_orthoRiesz_eq_ker_orthogonal {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) :
    Submodule.span ℝ (Set.range (K.orthoRiesz lam u)) =
      (LinearMap.ker (K : H →ₗ[ℝ] EuclideanSpace ℝ (Fin N)))ᗮ := by
  rw [K.ker_orthogonal_eq_range_adjoint]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨ℓ, rfl⟩
    refine ⟨(Real.sqrt (lam ℓ))⁻¹ • u ℓ, ?_⟩
    change K.adjoint ((Real.sqrt (lam ℓ))⁻¹ • u ℓ) = K.orthoRiesz lam u ℓ
    rw [map_smul, K.adjoint_eigvec_eq (hpos ℓ), smul_smul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos ℓ)).ne', one_smul]
  · rintro _ ⟨g, rfl⟩
    change K.adjoint g ∈ Submodule.span ℝ (Set.range (K.orthoRiesz lam u))
    rw [← u.sum_repr' g, map_sum]
    refine Submodule.sum_mem _ fun ℓ _ ↦ ?_
    rw [map_smul, K.adjoint_eigvec_eq (hpos ℓ), smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ℓ, rfl⟩)

/-- The spectral coefficient vector solves `K.gramMatrix *ᵥ c = g.ofLp`. -/
theorem gramMatrix_mulVec_spectralCoeff {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    K.gramMatrix *ᵥ (spectralCoeff lam u g).ofLp = g.ofLp := by
  have hsum : (spectralCoeff lam u g).ofLp =
      ∑ ℓ : Fin N, (⟪u ℓ, g⟫_ℝ / lam ℓ) • (u ℓ).ofLp := by ext i; simp [spectralCoeff]
  rw [hsum, Matrix.mulVec_sum]
  have hterm : ∀ ℓ : Fin N, K.gramMatrix *ᵥ ((⟪u ℓ, g⟫_ℝ / lam ℓ) • (u ℓ).ofLp) =
      ⟪u ℓ, g⟫_ℝ • (u ℓ).ofLp := fun ℓ ↦ by
    rw [Matrix.mulVec_smul, hspec ℓ, smul_smul, div_mul_cancel₀ _ (hpos ℓ).ne']
  simp_rw [hterm]
  ext i; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) (u.sum_repr' g)

/-- Orthonormal Riesz expansion of `K.moorePenrose K.isClosed_range_fin g`. -/
theorem moorePenrose_eq_sum_orthoRiesz {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    K.moorePenrose K.isClosed_range_fin g =
      ∑ ℓ : Fin N, orthoCoeff lam u g ℓ • K.orthoRiesz lam u ℓ := by
  rw [← K.eq_moorePenrose_of_gramMatrix_mulVec (K.gramMatrix_mulVec_spectralCoeff hspec hpos g)]
  calc
    ∑ j : Fin N, (spectralCoeff lam u g) j • K.rieszRepresenter j
      = ∑ j : Fin N, ∑ ℓ : Fin N, ((⟪u ℓ, g⟫_ℝ / lam ℓ) * u ℓ j) • K.rieszRepresenter j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [spectralCoeff, Finset.sum_smul]
    _ = ∑ ℓ : Fin N, ∑ j : Fin N, ((⟪u ℓ, g⟫_ℝ / lam ℓ) * u ℓ j) • K.rieszRepresenter j :=
        Finset.sum_comm
    _ = ∑ ℓ : Fin N, orthoCoeff lam u g ℓ • K.orthoRiesz lam u ℓ := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [orthoRiesz, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [smul_smul, orthoCoeff, div_mul_div_comm, Real.mul_self_sqrt (hpos ℓ).le,
            div_mul_eq_mul_div]

/-- Expansion of `K.moorePenrose K.isClosed_range_fin g` via `spectralCoeff`. -/
theorem moorePenrose_eq_sum_spectralCoeff {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    K.moorePenrose K.isClosed_range_fin g =
      ∑ j : Fin N, (spectralCoeff lam u g) j • K.rieszRepresenter j :=
  (K.eq_moorePenrose_of_gramMatrix_mulVec (K.gramMatrix_mulVec_spectralCoeff hspec hpos g)).symm

/-- The Hilbert-space norm of `∑ j, c j • K.rieszRepresenter j` equals `‖L c‖₂`. -/
theorem norm_sum_rieszRepresenter_eq_norm_spectralSqrtFactor {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hnn : ∀ ℓ : Fin N, 0 ≤ lam ℓ) (c : Fin N → ℝ) :
    ‖∑ j : Fin N, c j • K.rieszRepresenter j‖ =
      ‖WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ c)‖ := by
  have hsq : ‖∑ j : Fin N, c j • K.rieszRepresenter j‖ ^ 2 =
      ‖WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ c)‖ ^ 2 := by
    rw [K.norm_sum_rieszRepresenter_sq,
      (K.gramMatrix_mulVec_iff_spectral_factorization lam u).mp hspec]
    have hdiag : Matrix.diagonal (Real.sqrt ∘ lam) * Matrix.diagonal (Real.sqrt ∘ lam) =
        Matrix.diagonal lam := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext ℓ; exact Real.mul_self_sqrt (hnn ℓ)
    have hL : (spectralSqrtFactor lam u)ᵀ * spectralSqrtFactor lam u =
        eigMatrix u * Matrix.diagonal lam * (eigMatrix u)ᵀ := by
      rw [spectralSqrtFactor, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _),
        hdiag, ← Matrix.mul_assoc]
    rw [← hL, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  nlinarith [norm_nonneg (∑ j : Fin N, c j • K.rieszRepresenter j),
    norm_nonneg (WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ c))]

/-- The norm of `K.moorePenrose K.isClosed_range_fin g` equals `‖orthoCoeff lam u g‖₂`. -/
theorem norm_moorePenrose_eq_norm_orthoCoeff {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    ‖K.moorePenrose K.isClosed_range_fin g‖ = ‖WithLp.toLp 2 (orthoCoeff lam u g)‖ := by
  rw [K.moorePenrose_eq_sum_spectralCoeff hspec hpos g,
    K.norm_sum_rieszRepresenter_eq_norm_spectralSqrtFactor hspec (fun ℓ ↦ (hpos ℓ).le),
    spectralSqrtFactor_mulVec_spectralCoeff hpos g]

/-- The norm of `K.moorePenrose K.isClosed_range_fin g` equals `‖L c‖₂`. -/
theorem norm_moorePenrose_eq_norm_spectralSqrtFactor {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    ‖K.moorePenrose K.isClosed_range_fin g‖ =
      ‖WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ (spectralCoeff lam u g).ofLp)‖ := by
  rw [K.norm_moorePenrose_eq_norm_orthoCoeff hspec hpos g,
    spectralSqrtFactor_mulVec_spectralCoeff hpos g]

end SpectralSystem

end ContinuousLinearMap
