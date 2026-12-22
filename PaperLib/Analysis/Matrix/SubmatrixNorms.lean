module

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Submatrix Norm Monotonicity, Reindexing Invariance, and Centering Gram Bounds

For finite matrices over `[Norm α]`, `[SeminormedAddCommGroup α]`, `[RCLike 𝕜]`, and `ℝ`, this
module establishes reindexing invariance and submatrix monotonicity complementing
`Matrix.frobenius_norm_submatrix_le` and `Matrix.l2_opNorm_submatrix_le` (in
`PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius`), together with Euclidean
spectral, Frobenius, singular-value, and Loewner Gram bounds under the centering projection
`Matrix.consensusProjMatrix`:

1. **Equivalence invariance (`e₁ : m' ≃ m`, `e₂ : n' ≃ n`)**: exact preservation of
   `Matrix.rowL1Norm`, `Matrix.colL1Norm`, `Matrix.maxRowL1Norm`, `Matrix.maxColL1Norm`, the
   Frobenius norm (`Matrix.Norms.Frobenius`), the Euclidean spectral operator norm
   (`Matrix.Norms.L2Operator`), and all singular values `(A.toEuclideanLin).singularValues`.
2. **Submatrix contractions**: monotonicity of `Matrix.rowL1Norm` and `Matrix.maxRowL1Norm` under
   column-injective extraction, `Matrix.colL1Norm` and `Matrix.maxColL1Norm` under row-injective
   extraction, and rectangular singular-value submatrix interlacing
   `σ_k(A.submatrix f g) ≤ σ_k(A)` for injective `f, g` over `[RCLike 𝕜]`.
3. **Centering projection contractions and Loewner Gram bounds**: spectral contraction
   `‖consensusProjMatrix n‖ ≤ 1` (with equality for `2 ≤ Fintype.card n`), exact Frobenius norm
   `‖consensusProjMatrix n‖ = √(card n - 1)` for nonempty `n`, the exact rank-one Loewner Gram
   identity `A * Aᵀ - (A * Π) * (A * Π)ᵀ = vecMulVec (A *ᵥ r) (A *ᵥ r) ≥ 0`, and singular-value,
   spectral, and Frobenius contractions (with exact Pythagorean identity) under right multiplication
   by `Matrix.consensusProjMatrix n`.
4. **Concrete `Fin 2` witnesses**: strict singular-value submatrix contraction, non-injective
   submatrix operator-norm inflation counterexample, and strict centering annihilation in both
   `Matrix.Norms.L2Operator` and `Matrix.Norms.Frobenius` norms.

## Main declarations

- **Equivalence invariance & `ℓ¹` submatrix contractions**:
  `Matrix.rowL1Norm_submatrix_equiv`, `Matrix.colL1Norm_submatrix_equiv`,
  `Matrix.maxRowL1Norm_submatrix_equiv`, `Matrix.maxColL1Norm_submatrix_equiv`,
  `Matrix.frobenius_norm_submatrix_equiv`, `Matrix.l2_opNorm_submatrix_equiv`,
  `Matrix.singularValues_toEuclideanLin_submatrix_equiv`, `Matrix.rowL1Norm_submatrix_le`,
  `Matrix.colL1Norm_submatrix_le`, `Matrix.maxRowL1Norm_submatrix_le`,
  `Matrix.maxColL1Norm_submatrix_le`.
- **Rectangular singular-value interlacing**:
  `Matrix.singularValues_toEuclideanLin_submatrix_le_id`,
  `Matrix.singularValues_toEuclideanLin_submatrix_id_le`,
  `Matrix.singularValues_toEuclideanLin_submatrix_le`.
- **Centering projection & Loewner Gram contractions**:
  `Matrix.norm_toEuclideanLin_consensusProjMatrix_le`,
  `Matrix.l2_opNorm_consensusProjMatrix_le_one`,
  `Matrix.l2_opNorm_consensusProjMatrix_eq_one`, `Matrix.frobenius_norm_consensusProjMatrix_sq`,
  `Matrix.frobenius_norm_consensusProjMatrix`, `Matrix.mul_transpose_sub_mul_consensusProjMatrix`,
  `Matrix.posSemidef_mul_transpose_sub_mul_consensusProjMatrix`,
  `Matrix.norm_toEuclideanLin_transpose_mul_consensusProjMatrix_le`,
  `Matrix.singularValues_toEuclideanLin_mul_consensusProjMatrix_le`,
  `Matrix.l2_opNorm_mul_consensusProjMatrix_le`,
  `Matrix.frobenius_norm_mul_consensusProjMatrix_sq_add`,
  `Matrix.frobenius_norm_mul_consensusProjMatrix_le`.
- **Witnesses**:
  `Matrix.singularValues_submatrix_strict_witness_fin_two`,
  `Matrix.l2_opNorm_submatrix_noninjective_counterexample_fin_two`,
  `Matrix.l2_opNorm_mul_consensusProjMatrix_strict_witness_fin_two`,
  `Matrix.frobenius_mul_consensusProjMatrix_strict_witness_fin_two`.

## References

* Sam Cole, Steve Kirkland, *Clusters in Markov Chains via Singular Vectors of Laplacian
  Matrices*, arXiv:2108.12658 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Equivalence Invariance and Submatrix `ℓ¹` Contractions -/

section L1Submatrix

variable {m n m' n' α : Type*}

/-- Reindexing rows and columns along equivalences preserves `Matrix.rowL1Norm` at the
corresponding row index. -/
theorem rowL1Norm_submatrix_equiv [Fintype n] [Fintype n'] [Norm α] (A : Matrix m n α)
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (i' : m') :
    rowL1Norm (A.submatrix e₁ e₂) i' = rowL1Norm A (e₁ i') := by
  rw [rowL1Norm_def, rowL1Norm_def]
  exact Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl

/-- Reindexing rows and columns along equivalences preserves `Matrix.colL1Norm` at the
corresponding column index. -/
theorem colL1Norm_submatrix_equiv [Fintype m] [Fintype m'] [Norm α] (A : Matrix m n α)
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (j' : n') :
    colL1Norm (A.submatrix e₁ e₂) j' = colL1Norm A (e₂ j') := by
  rw [colL1Norm_eq_rowL1Norm_transpose, transpose_submatrix, rowL1Norm_submatrix_equiv,
    colL1Norm_eq_rowL1Norm_transpose]

/-- Extracting a submatrix with injective column map `g : n' → n` never increases
`Matrix.rowL1Norm`. -/
theorem rowL1Norm_submatrix_le [Fintype n] [Fintype n'] [SeminormedAddCommGroup α]
    (A : Matrix m n α) (f : m' → m) {g : n' → n} (hg : Function.Injective g) (i' : m') :
    rowL1Norm (A.submatrix f g) i' ≤ rowL1Norm A (f i') := by
  classical
  rw [rowL1Norm_def, rowL1Norm_def]
  calc
    ∑ j' : n', ‖A (f i') (g j')‖
      = ∑ j ∈ Finset.univ.image g, ‖A (f i') j‖ :=
        (Finset.sum_image (f := fun j ↦ ‖A (f i') j‖) fun _ _ _ _ hab ↦ hg hab).symm
    _ ≤ ∑ j : n, ‖A (f i') j‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ norm_nonneg _

/-- Extracting a submatrix with injective row map `f : m' → m` never increases
`Matrix.colL1Norm`. -/
theorem colL1Norm_submatrix_le [Fintype m] [Fintype m'] [SeminormedAddCommGroup α]
    (A : Matrix m n α) {f : m' → m} (hf : Function.Injective f) (g : n' → n) (j' : n') :
    colL1Norm (A.submatrix f g) j' ≤ colL1Norm A (g j') := by
  rw [colL1Norm_eq_rowL1Norm_transpose, transpose_submatrix, colL1Norm_eq_rowL1Norm_transpose]
  exact rowL1Norm_submatrix_le Aᵀ g hf j'

variable [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [SeminormedAddCommGroup α]

/-- Reindexing rows and columns along equivalences preserves `Matrix.maxRowL1Norm`. -/
theorem maxRowL1Norm_submatrix_equiv (A : Matrix m n α) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    maxRowL1Norm (A.submatrix e₁ e₂) = maxRowL1Norm A := by
  refine le_antisymm ?_ ?_
  · refine (maxRowL1Norm_le_iff _).mpr ⟨maxRowL1Norm_nonneg A, fun i' ↦ ?_⟩
    rw [rowL1Norm_submatrix_equiv]
    exact rowL1Norm_le_maxRowL1Norm A (e₁ i')
  · refine (maxRowL1Norm_le_iff _).mpr ⟨maxRowL1Norm_nonneg _, fun i ↦ ?_⟩
    rw [← e₁.apply_symm_apply i, ← rowL1Norm_submatrix_equiv A e₁ e₂ (e₁.symm i)]
    exact rowL1Norm_le_maxRowL1Norm _ _

/-- Reindexing rows and columns along equivalences preserves `Matrix.maxColL1Norm`. -/
theorem maxColL1Norm_submatrix_equiv (A : Matrix m n α) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    maxColL1Norm (A.submatrix e₁ e₂) = maxColL1Norm A := by
  rw [maxColL1Norm_eq_maxRowL1Norm_transpose, transpose_submatrix, maxRowL1Norm_submatrix_equiv,
    maxColL1Norm_eq_maxRowL1Norm_transpose]

/-- Extracting a submatrix with injective column map `g : n' → n` never increases
`Matrix.maxRowL1Norm` (even for empty row index types or non-injective row maps). -/
theorem maxRowL1Norm_submatrix_le (A : Matrix m n α) (f : m' → m) {g : n' → n}
    (hg : Function.Injective g) :
    maxRowL1Norm (A.submatrix f g) ≤ maxRowL1Norm A :=
  (maxRowL1Norm_le_iff _).mpr ⟨maxRowL1Norm_nonneg A, fun i' ↦
    (rowL1Norm_submatrix_le A f hg i').trans (rowL1Norm_le_maxRowL1Norm A (f i'))⟩

/-- Extracting a submatrix with injective row map `f : m' → m` never increases
`Matrix.maxColL1Norm` (even for empty column index types or non-injective column maps). -/
theorem maxColL1Norm_submatrix_le (A : Matrix m n α) {f : m' → m} (hf : Function.Injective f)
    (g : n' → n) :
    maxColL1Norm (A.submatrix f g) ≤ maxColL1Norm A := by
  rw [maxColL1Norm_eq_maxRowL1Norm_transpose, transpose_submatrix,
    maxColL1Norm_eq_maxRowL1Norm_transpose]
  exact maxRowL1Norm_submatrix_le Aᵀ g hf

end L1Submatrix

/-! ### 2. Frobenius Equivalence Invariance and Rectangular Singular-Value Interlacing -/

section FrobeniusSubmatrixEquiv

open scoped Matrix.Norms.Frobenius

/-- Reindexing rows and columns along equivalences preserves the Frobenius norm over any
seminormed additive commutative group. -/
theorem frobenius_norm_submatrix_equiv {m n m' n' α : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [SeminormedAddCommGroup α] (A : Matrix m n α)
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    ‖A.submatrix e₁ e₂‖ = ‖A‖ := by
  rw [frobenius_norm_def, frobenius_norm_def]
  congr 1
  exact Fintype.sum_equiv e₁ _ _ fun i' ↦ Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl

end FrobeniusSubmatrixEquiv

section SingularValuesSubmatrix

variable {m n m' n' 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

/-- Reindexing rows and columns along equivalences preserves all singular values of
`Matrix.toEuclideanLin` over `[RCLike 𝕜]`. -/
theorem singularValues_toEuclideanLin_submatrix_equiv [DecidableEq n] [DecidableEq n']
    (A : Matrix m n 𝕜) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  let U : EuclideanSpace 𝕜 m ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 m' :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e₁.symm
  let V : EuclideanSpace 𝕜 n' ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 n :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e₂
  have hU (y : EuclideanSpace 𝕜 m) :
      (U : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m') y = U y := rfl
  have hV (x : EuclideanSpace 𝕜 n') :
      (V : EuclideanSpace 𝕜 n' →ₗ[𝕜] EuclideanSpace 𝕜 n) x = V x := rfl
  have hcomp : (A.submatrix e₁ e₂).toEuclideanLin =
      (U : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m') ∘ₗ A.toEuclideanLin ∘ₗ
        (V : EuclideanSpace 𝕜 n' →ₗ[𝕜] EuclideanSpace 𝕜 n) := by
    ext x i'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hU, hV]
    simp only [U, V, toEuclideanLin, toLpLin_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, Equiv.symm_symm, mulVec, dotProduct, submatrix_apply,
      WithLp.ofLp_toLp]
    exact Fintype.sum_equiv e₂ (fun j' ↦ A (e₁ i') (e₂ j') * x.ofLp j')
      (fun j ↦ A (e₁ i') j * x.ofLp (e₂.symm j)) fun j' ↦ by simp
  rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

/-- **Row-restriction singular-value interlacing**: restricting rows along an injective map
`f : m' → m` never increases any singular value `σ_k`. -/
theorem singularValues_toEuclideanLin_submatrix_le_id [DecidableEq n]
    (A : Matrix m n 𝕜) {f : m' → m} (hf : Function.Injective f) (k : ℕ) :
    (A.submatrix f id).toEuclideanLin.singularValues k ≤ A.toEuclideanLin.singularValues k := by
  classical
  have hnorm : ∀ x : EuclideanSpace 𝕜 n,
      ‖(A.submatrix f id).toEuclideanLin x‖ ≤ 1 * ‖A.toEuclideanLin x‖ := fun x ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum :
        (∑ i' : m', ‖((A.submatrix f id).toEuclideanLin x).ofLp i'‖ ^ 2) =
          ∑ i ∈ Finset.univ.image f, ‖(A.toEuclideanLin x).ofLp i‖ ^ 2 := by
      rw [Finset.sum_image fun a _ b _ hab ↦ hf hab]
      refine Finset.sum_congr rfl fun i' _ ↦ rfl
    rw [hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  simpa only [one_mul] using LinearMap.singularValues_le_mul_of_norm_apply_le hnorm k

/-- **Column-restriction singular-value interlacing**: restricting columns along an injective map
`g : n' → n` never increases any singular value `σ_k`. -/
theorem singularValues_toEuclideanLin_submatrix_id_le [DecidableEq n] [DecidableEq n']
    (A : Matrix m n 𝕜) {g : n' → n} (hg : Function.Injective g) (k : ℕ) :
    (A.submatrix id g).toEuclideanLin.singularValues k ≤ A.toEuclideanLin.singularValues k := by
  classical
  have hconj : (A.submatrix id g)ᴴ = Aᴴ.submatrix g id := by
    ext i' j; simp [Matrix.conjTranspose_apply]
  rw [← LinearMap.singularValues_adjoint, ← LinearMap.singularValues_adjoint A.toEuclideanLin,
    ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_conjTranspose_eq_adjoint, hconj]
  exact singularValues_toEuclideanLin_submatrix_le_id Aᴴ hg k

/-- **Rectangular singular-value submatrix interlacing**: extracting a submatrix along injective
maps `f : m' → m` and `g : n' → n` never increases any singular value `σ_k`. -/
theorem singularValues_toEuclideanLin_submatrix_le [DecidableEq n] [DecidableEq n']
    (A : Matrix m n 𝕜) {f : m' → m} {g : n' → n}
    (hf : Function.Injective f) (hg : Function.Injective g) (k : ℕ) :
    (A.submatrix f g).toEuclideanLin.singularValues k ≤ A.toEuclideanLin.singularValues k := by
  have hfac : A.submatrix f g = (A.submatrix id g).submatrix f id := rfl
  rw [hfac]
  exact (singularValues_toEuclideanLin_submatrix_le_id (A.submatrix id g) hf k).trans
    (singularValues_toEuclideanLin_submatrix_id_le A hg k)

end SingularValuesSubmatrix

section L2OpSubmatrixEquiv

open scoped Matrix.Norms.L2Operator

/-- Reindexing rows and columns along equivalences preserves the Euclidean spectral operator norm
over `[RCLike 𝕜]`. -/
theorem l2_opNorm_submatrix_equiv {m n m' n' 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (A : Matrix m n 𝕜) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    ‖A.submatrix e₁ e₂‖ = ‖A‖ := by
  rw [l2_opNorm_def, l2_opNorm_def]
  change ‖LinearMap.toContinuousLinearMap (A.submatrix e₁ e₂).toEuclideanLin‖ =
    ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    singularValues_toEuclideanLin_submatrix_equiv]

end L2OpSubmatrixEquiv

/-! ### 3. Centering Projection Contractions and Gram Loewner Bounds -/

section CenteringGramLoewner

/-- Pointwise Euclidean contraction of `Matrix.consensusProjMatrix n`: for every
`x : EuclideanSpace ℝ n`, `‖(consensusProjMatrix n).toEuclideanLin x‖ ≤ ‖x‖`. -/
theorem norm_toEuclideanLin_consensusProjMatrix_le (n : Type*) [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    ‖(consensusProjMatrix n).toEuclideanLin x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hl :
      ‖(consensusProjMatrix n).toEuclideanLin x‖ ^ 2 =
        x.ofLp ⬝ᵥ (consensusProjMatrix n *ᵥ x.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : n, ‖((consensusProjMatrix n).toEuclideanLin x).ofLp i‖ ^ 2
        = (consensusProjMatrix n *ᵥ x.ofLp) ⬝ᵥ (consensusProjMatrix n *ᵥ x.ofLp) := by
          simp only [dotProduct, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp,
            Real.norm_eq_abs, sq_abs, ← sq]
      _ = ((consensusProjMatrix n)ᵀ * consensusProjMatrix n) *ᵥ x.ofLp ⬝ᵥ x.ofLp := by
          rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
      _ = x.ofLp ⬝ᵥ (consensusProjMatrix n *ᵥ x.ofLp) := by
          rw [transpose_consensusProjMatrix, consensusProjMatrix_mul_self, dotProduct_comm]
  have hr : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  rw [hl, hr, dotProduct_consensusProjMatrix_mulVec_eq_sub]
  exact sub_le_self _ (sq_nonneg _)

/-- Exact rank-one Gram difference identity under right centering:
`A * Aᵀ - (A * Π) * (A * Π)ᵀ = vecMulVec (A *ᵥ r) (A *ᵥ r)`. -/
theorem mul_transpose_sub_mul_consensusProjMatrix {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    A * Aᵀ - (A * consensusProjMatrix n) * (A * consensusProjMatrix n)ᵀ =
      vecMulVec (A *ᵥ consensusUnitVec n) (A *ᵥ consensusUnitVec n) := by
  have hprod :
      (A * consensusProjMatrix n) * (A * consensusProjMatrix n)ᵀ =
        A * consensusProjMatrix n * Aᵀ := by
    rw [transpose_mul, transpose_consensusProjMatrix, ← Matrix.mul_assoc,
      Matrix.mul_assoc A (consensusProjMatrix n), consensusProjMatrix_mul_self]
  rw [hprod]
  have hdiff :
      A * Aᵀ - A * consensusProjMatrix n * Aᵀ =
        A * vecMulVec (consensusUnitVec n) (consensusUnitVec n) * Aᵀ := by
    calc
      A * Aᵀ - A * consensusProjMatrix n * Aᵀ
        = (A * (1 : Matrix n n ℝ) - A * consensusProjMatrix n) * Aᵀ := by
          rw [Matrix.sub_mul, Matrix.mul_one]
      _ = A * (1 - consensusProjMatrix n) * Aᵀ := by rw [← Matrix.mul_sub]
      _ = A * vecMulVec (consensusUnitVec n) (consensusUnitVec n) * Aᵀ := by
          rw [consensusProjMatrix_eq_one_sub_vecMulVec, sub_sub_cancel]
  rw [hdiff]
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- **Loewner Gram domination under right centering**: `A * Aᵀ - (A * Π) * (A * Π)ᵀ` is positive
semidefinite for every `A : Matrix m n ℝ`. -/
theorem posSemidef_mul_transpose_sub_mul_consensusProjMatrix {m n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    (A * Aᵀ - (A * consensusProjMatrix n) * (A * consensusProjMatrix n)ᵀ).PosSemidef := by
  rw [mul_transpose_sub_mul_consensusProjMatrix]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [vecMulVec_apply, mul_comm]
  · simp only [star_trivial, vecMulVec_apply]
    have hsq :
        (x.sum fun i xi ↦ x.sum fun j xj ↦
          xi * ((A *ᵥ consensusUnitVec n) i * (A *ᵥ consensusUnitVec n) j) * xj) =
          (x.sum fun i xi ↦ xi * (A *ᵥ consensusUnitVec n) i) ^ 2 := by
      rw [sq, Finsupp.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only
      rw [Finsupp.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      ring
    rw [hsq]
    exact sq_nonneg _

/-- Pointwise adjoint norm contraction under right centering:
`‖((A * consensusProjMatrix n)ᵀ).toEuclideanLin y‖ ≤ ‖Aᵀ.toEuclideanLin y‖`. -/
theorem norm_toEuclideanLin_transpose_mul_consensusProjMatrix_le {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    ‖((A * consensusProjMatrix n)ᵀ).toEuclideanLin y‖ ≤ ‖Aᵀ.toEuclideanLin y‖ := by
  have hcomp :
      ((A * consensusProjMatrix n)ᵀ).toEuclideanLin y =
        (consensusProjMatrix n).toEuclideanLin (Aᵀ.toEuclideanLin y) := by
    rw [transpose_mul, transpose_consensusProjMatrix, toEuclideanLin, toLpLin_mul_same,
      LinearMap.comp_apply]
  rw [hcomp]
  exact norm_toEuclideanLin_consensusProjMatrix_le n (Aᵀ.toEuclideanLin y)

/-- **Singular-value centering contraction**: right multiplication by `Matrix.consensusProjMatrix n`
never increases any singular value `σ_k`. -/
theorem singularValues_toEuclideanLin_mul_consensusProjMatrix_le {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (k : ℕ) :
    (A * consensusProjMatrix n).toEuclideanLin.singularValues k ≤
      A.toEuclideanLin.singularValues k := by
  classical
  rw [← LinearMap.singularValues_adjoint, ← LinearMap.singularValues_adjoint A.toEuclideanLin,
    ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial]
  have hle := LinearMap.singularValues_le_mul_of_norm_apply_le (c := 1)
    (fun y ↦
      (norm_toEuclideanLin_transpose_mul_consensusProjMatrix_le A y).trans_eq (one_mul _).symm)
    k
  rwa [one_mul] at hle

end CenteringGramLoewner

section CenteringL2Op

open scoped Matrix.Norms.L2Operator

/-- Under `Matrix.Norms.L2Operator`, the centering projection satisfies
`‖consensusProjMatrix n‖ ≤ 1` (including empty and singleton index types). -/
theorem l2_opNorm_consensusProjMatrix_le_one (n : Type*) [Fintype n] [DecidableEq n] :
    ‖consensusProjMatrix n‖ ≤ 1 := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖(consensusProjMatrix n).toEuclideanLin x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact norm_toEuclideanLin_consensusProjMatrix_le n x

/-- Under `Matrix.Norms.L2Operator`, when `2 ≤ Fintype.card n`, `‖consensusProjMatrix n‖ = 1`. -/
theorem l2_opNorm_consensusProjMatrix_eq_one (n : Type*) [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) :
    ‖consensusProjMatrix n‖ = 1 := by
  refine le_antisymm (l2_opNorm_consensusProjMatrix_le_one n) ?_
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hcard
  let x : EuclideanSpace ℝ n := EuclideanSpace.single a 1 - EuclideanSpace.single b 1
  have hx_ne : x ≠ 0 := by
    intro hx0
    have ha := congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp a) hx0
    simp [x, hab] at ha
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hsum : ∑ j : n, x.ofLp j = 0 := by
    simp [x, EuclideanSpace.single]
  have hfixed : (consensusProjMatrix n).toEuclideanLin x = x := by
    ext i
    simp [toEuclideanLin, toLpLin_apply, consensusProjMatrix_mulVec_apply, hsum]
  have hle := (consensusProjMatrix n).l2_opNorm_mulVec x
  have heq : ‖WithLp.toLp 2 (consensusProjMatrix n *ᵥ x.ofLp)‖ = ‖x‖ := by
    simpa [toEuclideanLin, toLpLin_apply] using congrArg norm hfixed
  rw [heq] at hle
  exact (le_mul_iff_one_le_left hx_pos).mp hle

/-- **Spectral centering contraction**: under `Matrix.Norms.L2Operator`,
`‖A * consensusProjMatrix n‖ ≤ ‖A‖`. -/
theorem l2_opNorm_mul_consensusProjMatrix_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A * consensusProjMatrix n‖ ≤ ‖A‖ :=
  (l2_opNorm_mul A (consensusProjMatrix n)).trans <|
    (mul_le_mul_of_nonneg_left (l2_opNorm_consensusProjMatrix_le_one n) (norm_nonneg A)).trans_eq
      (mul_one _)

end CenteringL2Op

section CenteringFrobenius

open scoped Matrix.Norms.Frobenius

/-- Under `Matrix.Norms.Frobenius` on a nonempty index type `n`,
`‖consensusProjMatrix n‖ ^ 2 = (Fintype.card n : ℝ) - 1`. -/
theorem frobenius_norm_consensusProjMatrix_sq (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] :
    ‖consensusProjMatrix n‖ ^ 2 = (Fintype.card n : ℝ) - 1 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, transpose_consensusProjMatrix,
    consensusProjMatrix_mul_self, trace_consensusProjMatrix]

/-- Under `Matrix.Norms.Frobenius` on a nonempty index type `n`,
`‖consensusProjMatrix n‖ = Real.sqrt ((Fintype.card n : ℝ) - 1)`. -/
theorem frobenius_norm_consensusProjMatrix (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    ‖consensusProjMatrix n‖ = Real.sqrt ((Fintype.card n : ℝ) - 1) := by
  rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_consensusProjMatrix_sq]

/-- Exact Frobenius Pythagorean identity under right centering:
`‖A * consensusProjMatrix n‖ ^ 2 + ∑ i, (A *ᵥ consensusUnitVec n) i ^ 2 = ‖A‖ ^ 2`. -/
theorem frobenius_norm_mul_consensusProjMatrix_sq_add {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A * consensusProjMatrix n‖ ^ 2 + ∑ i : m, (A *ᵥ consensusUnitVec n) i ^ 2 = ‖A‖ ^ 2 := by
  have hnorm_sq (B : Matrix m n ℝ) : ‖B‖ ^ 2 = (B * Bᵀ).trace := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, trace_mul_comm]
  have htr :
      (A * Aᵀ - (A * consensusProjMatrix n) * (A * consensusProjMatrix n)ᵀ).trace =
        ‖A‖ ^ 2 - ‖A * consensusProjMatrix n‖ ^ 2 := by
    rw [trace_sub, hnorm_sq A, hnorm_sq (A * consensusProjMatrix n)]
  have hrhs :
      (vecMulVec (A *ᵥ consensusUnitVec n) (A *ᵥ consensusUnitVec n)).trace =
        ∑ i : m, (A *ᵥ consensusUnitVec n) i ^ 2 := by
    simp [trace, vecMulVec_apply, sq]
  have heq := congrArg Matrix.trace (mul_transpose_sub_mul_consensusProjMatrix A)
  rw [htr, hrhs] at heq
  linarith

/-- **Frobenius centering contraction**: under `Matrix.Norms.Frobenius`,
`‖A * consensusProjMatrix n‖ ≤ ‖A‖`. -/
theorem frobenius_norm_mul_consensusProjMatrix_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A * consensusProjMatrix n‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hnonneg : 0 ≤ ∑ i : m, (A *ᵥ consensusUnitVec n) i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [frobenius_norm_mul_consensusProjMatrix_sq_add A]

end CenteringFrobenius

/-! ### 4. Concrete `Fin 2` Strict Contraction and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness for strict singular-value submatrix contraction: restricting
`diagonal ![3, 1]` to index `1` reduces `σ₀` from `3` to `1`. -/
theorem singularValues_submatrix_strict_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
    let f : Fin 1 → Fin 2 := fun _ ↦ 1
    Function.Injective f ∧
      (A.submatrix f f).toEuclideanLin.singularValues 0 = 1 ∧
      A.toEuclideanLin.singularValues 0 = 3 ∧
      (A.submatrix f f).toEuclideanLin.singularValues 0 < A.toEuclideanLin.singularValues 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
  let f : Fin 1 → Fin 2 := fun _ ↦ 1
  have hf : Function.Injective f := fun a b _ ↦ Subsingleton.elim a b
  have hA_sub : A.submatrix f f = diagonal ![1] := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, f]
  have hsub_val : (A.submatrix f f).toEuclideanLin.singularValues 0 = 1 := by
    rw [hA_sub, toEuclideanLin_eq_toLin_orthonormal]
    have hanti : Antitone fun k : Fin 1 ↦ ‖(![1] : Fin 1 → ℝ) (Equiv.refl (Fin 1) k)‖ :=
      fun a b _ ↦ by fin_cases a; fin_cases b; simp
    simpa using Matrix.singularValues_toLin_diagonal
      (EuclideanSpace.basisFun (Fin 1) ℝ) (![1] : Fin 1 → ℝ) (Equiv.refl _) hanti 0
  have hA_val : A.toEuclideanLin.singularValues 0 = 3 := by
    rw [show A = diagonal ![3, 1] from rfl, toEuclideanLin_eq_toLin_orthonormal]
    have hanti : Antitone fun k : Fin 2 ↦ ‖(![3, 1] : Fin 2 → ℝ) (Equiv.refl (Fin 2) k)‖ :=
      fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢
    simpa using Matrix.singularValues_toLin_diagonal
      (EuclideanSpace.basisFun (Fin 2) ℝ) (![3, 1] : Fin 2 → ℝ) (Equiv.refl _) hanti 0
  exact ⟨hf, hsub_val, hA_val, by linarith⟩

section WitnessesL2Op

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_allOnes_fin_two :
    ‖(Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ))‖ = 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  refine le_antisymm ?_ ?_
  · exact l2_opNorm_le_of_rowL1_of_colL1 M (by norm_num)
      (fun i ↦ by simp [M, rowL1Norm_def])
      (fun j ↦ by simp [M, colL1Norm_def])
  · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1
    have hx : ‖x‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x]
      norm_num
    have hMx : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (M *ᵥ x.ofLp)‖ ^ 2 = 8 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [M, x, mulVec, dotProduct]
      norm_num
    have hsq : 8 ≤ ‖M‖ ^ 2 * 2 := by
      calc
        (8 : ℝ) = ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (M *ᵥ x.ofLp)‖ ^ 2 := hMx.symm
        _ ≤ (‖M‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec x) 2
        _ = ‖M‖ ^ 2 * 2 := by rw [mul_pow, hx]
    nlinarith [norm_nonneg M]

/-- Sharpness counterexample showing injectivity cannot be dropped in submatrix norm bounds:
for `B = diagonal ![1, 0]` and the constant map `f := fun _ ↦ 0` on `Fin 2`,
`‖B‖ = 1 < 2 = ‖B.submatrix f f‖` under `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_submatrix_noninjective_counterexample_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let f : Fin 2 → Fin 2 := fun _ ↦ 0
    ¬ Function.Injective f ∧ ‖B‖ = 1 ∧ ‖B.submatrix f f‖ = 2 ∧ ‖B‖ < ‖B.submatrix f f‖ := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let f : Fin 2 → Fin 2 := fun _ ↦ 0
  have hnot : ¬ Function.Injective f := fun h ↦ by
    have h01 : (0 : Fin 2) = 1 := h rfl
    exact absurd h01 (by decide)
  have hB : ‖B‖ = 1 := by
    rw [show B = diagonal ![1, 0] from rfl, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0
  have hsub : B.submatrix f f = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := by
    ext i j
    simp [B, f]
  have hBsub : ‖B.submatrix f f‖ = 2 := by
    rw [hsub]
    exact l2_opNorm_allOnes_fin_two
  exact ⟨hnot, hB, hBsub, by linarith⟩

/-- Concrete `Fin 2` strict centering-contraction witness under `Matrix.Norms.L2Operator`: for the
all-ones matrix `M`, `M * consensusProjMatrix (Fin 2) = 0`, giving `‖M * Π‖ = 0 < 2 = ‖M‖`. -/
theorem l2_opNorm_mul_consensusProjMatrix_strict_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    M * consensusProjMatrix (Fin 2) = 0 ∧
      ‖M * consensusProjMatrix (Fin 2)‖ = 0 ∧ ‖M‖ = 2 ∧
      ‖M * consensusProjMatrix (Fin 2)‖ < ‖M‖ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hzero : M * consensusProjMatrix (Fin 2) = 0 := by
    ext i j
    simp [M, Matrix.mul_apply, consensusProjMatrix_apply]
  have hM : ‖M‖ = 2 := l2_opNorm_allOnes_fin_two
  have hnorm0 : ‖M * consensusProjMatrix (Fin 2)‖ = 0 := by
    rw [hzero, norm_zero]
  exact ⟨hzero, hnorm0, hM, by linarith⟩

end WitnessesL2Op

section WitnessesFrobenius

open scoped Matrix.Norms.Frobenius

/-- Concrete `Fin 2` strict centering-contraction witness under `Matrix.Norms.Frobenius`: for the
all-ones matrix `M`, `M * consensusProjMatrix (Fin 2) = 0`, giving `‖M * Π‖ = 0 < 2 = ‖M‖`. -/
theorem frobenius_mul_consensusProjMatrix_strict_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    M * consensusProjMatrix (Fin 2) = 0 ∧
      ‖M * consensusProjMatrix (Fin 2)‖ = 0 ∧ ‖M‖ = 2 ∧
      ‖M * consensusProjMatrix (Fin 2)‖ < ‖M‖ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hzero : M * consensusProjMatrix (Fin 2) = 0 := by
    ext i j
    simp [M, Matrix.mul_apply, consensusProjMatrix_apply]
  have hM : ‖M‖ = 2 := by
    rw [frobenius_norm_def]
    simp [M]
    norm_num
  have hnorm0 : ‖M * consensusProjMatrix (Fin 2)‖ = 0 := by
    rw [hzero, norm_zero]
  exact ⟨hzero, hnorm0, hM, by linarith⟩

end WitnessesFrobenius

end Witnesses

end Matrix
