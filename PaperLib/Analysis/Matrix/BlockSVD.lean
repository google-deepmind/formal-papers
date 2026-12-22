module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rank-Partitioned Singular Value Decomposition and Generalized Inverse Blocks

Connects Penrose generalized inverses (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`) with
Euclidean inner-product optimality and rank-partitioned real singular value decompositions:
Euclidean least-squares (`{1,3}`) and minimum-norm (`{1,4}`) optimality over `[RCLike 𝕜]`;
column-block projections and four-block orthogonal conjugation (`Matrix.blockConjLinearEquiv`);
rank-partitioned real SVD (`Matrix.IsBlockSVD`, existence, transpose duality, rank, and SVD
pseudoinverse formulas); complete Penrose block characterizations and `{1,2,3}`/`{1,2,4}` affine
parametrizations around `A.pinv`; and `Fin 2` non-vacuity and sharpness witnesses.

## Main declarations

- `Matrix.IsLeastSquaresInverse.norm_toEuclideanLin_sub_sq_add`,
  `Matrix.IsLeastSquaresInverse.norm_toEuclideanLin_sub_le`,
  `Matrix.IsLeastSquaresInverse.isLeast_norm_toEuclideanLin_sub`,
  `Matrix.IsLeastSquaresInverse.norm_toEuclideanLin_sub_eq_iff`,
  `Matrix.IsMinNormInverse.norm_toEuclideanLin_sq_add`,
  `Matrix.IsMinNormInverse.norm_toEuclideanLin_le`,
  `Matrix.IsMinNormInverse.isLeast_norm_of_isMinNormInverse`,
  `Matrix.IsMinNormInverse.norm_eq_norm_toEuclideanLin_iff`.
- `Matrix.colBlockLeft`, `Matrix.colBlockRight`, `Matrix.blockX`, `Matrix.blockY`, `Matrix.blockZ`,
  `Matrix.blockW`, `Matrix.blockReconstruct`, `Matrix.blockReconstruct_eq_sum`,
  `Matrix.blockConjLinearEquiv`.
- `Matrix.IsBlockSVD`, `Matrix.exists_isBlockSVD`, `Matrix.IsBlockSVD.transpose`,
  `Matrix.IsBlockSVD.rank_eq`, `Matrix.IsBlockSVD.pinv_eq`,
  `Matrix.IsBlockSVD.pinv_eq_colBlockLeft`.
- `Matrix.IsBlockSVD.isInnerInverse_iff_blockX`,
  `Matrix.IsBlockSVD.isOuterInverse_iff_blockW_of_isInnerInverse`,
  `Matrix.IsBlockSVD.isReflexiveInverse_iff_blocks`,
  `Matrix.IsBlockSVD.transpose_mul_eq_iff_blockY_of_isInnerInverse`,
  `Matrix.IsBlockSVD.isLeastSquaresInverse_iff_blocks`,
  `Matrix.IsBlockSVD.transpose_mul_self_eq_iff_blockZ_of_isInnerInverse`,
  `Matrix.IsBlockSVD.isMinNormInverse_iff_blocks`,
  `Matrix.IsBlockSVD.isReflexive_and_isLeastSquares_iff_exists_add_pinv`,
  `Matrix.IsBlockSVD.isReflexive_and_isMinNorm_iff_exists_add_pinv`,
  `Matrix.IsBlockSVD.isMoorePenroseInverse_iff_blocks`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### Euclidean Least-Squares and Minimum-Norm Optimality -/

section EuclideanOptimality

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Pythagorean residual decomposition for least-squares `{1,3}`-inverses**:
`‖A (H b) - b‖ ^ 2 + ‖A x - A (H b)‖ ^ 2 = ‖A x - b‖ ^ 2`. -/
theorem IsLeastSquaresInverse.norm_toEuclideanLin_sub_sq_add
    {A : Matrix m n 𝕜} {H : Matrix n m 𝕜} (h : A.IsLeastSquaresInverse H)
    (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin (H.toEuclideanLin b) - b‖ ^ 2 +
        ‖A.toEuclideanLin x - A.toEuclideanLin (H.toEuclideanLin b)‖ ^ 2 =
      ‖A.toEuclideanLin x - b‖ ^ 2 := by
  have horth : ⟪A.toEuclideanLin (H.toEuclideanLin b) - b,
      A.toEuclideanLin x - A.toEuclideanLin (H.toEuclideanLin b)⟫_𝕜 = 0 := by
    rw [← map_sub, ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      map_sub]
    have hmul : Aᴴ.toEuclideanLin (A.toEuclideanLin (H.toEuclideanLin b)) =
        (Aᴴ * A * H).toEuclideanLin b := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
    rw [hmul, h.conjTranspose_mul_self_mul, sub_self, inner_zero_left]
  have hsplit : (A.toEuclideanLin (H.toEuclideanLin b) - b) +
      (A.toEuclideanLin x - A.toEuclideanLin (H.toEuclideanLin b)) =
        A.toEuclideanLin x - b := by abel
  rw [← hsplit]
  simpa only [sq] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth).symm

/-- **Least-squares optimality of `{1,3}`-inverses**: `H b` globally minimizes `x ↦ ‖A x - b‖`. -/
theorem IsLeastSquaresInverse.norm_toEuclideanLin_sub_le
    {A : Matrix m n 𝕜} {H : Matrix n m 𝕜} (h : A.IsLeastSquaresInverse H)
    (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin (H.toEuclideanLin b) - b‖ ≤ ‖A.toEuclideanLin x - b‖ :=
  le_of_sq_le_sq (by
    have := h.norm_toEuclideanLin_sub_sq_add b x
    nlinarith [sq_nonneg ‖A.toEuclideanLin x - A.toEuclideanLin (H.toEuclideanLin b)‖])
    (norm_nonneg _)

/-- `IsLeast` formulation of Euclidean least-squares optimality for a `{1,3}`-inverse `H` of `A`. -/
theorem IsLeastSquaresInverse.isLeast_norm_toEuclideanLin_sub
    {A : Matrix m n 𝕜} {H : Matrix n m 𝕜} (h : A.IsLeastSquaresInverse H)
    (b : EuclideanSpace 𝕜 m) :
    IsLeast (Set.range fun x : EuclideanSpace 𝕜 n ↦ ‖A.toEuclideanLin x - b‖)
      ‖A.toEuclideanLin (H.toEuclideanLin b) - b‖ :=
  ⟨⟨H.toEuclideanLin b, rfl⟩, by rintro _ ⟨x, rfl⟩; exact h.norm_toEuclideanLin_sub_le b x⟩

/-- **Characterization of all least-squares minimizers**: `‖A x - b‖ = ‖A (H b) - b‖` holds if and
only if `A x = A (H b)`. -/
theorem IsLeastSquaresInverse.norm_toEuclideanLin_sub_eq_iff
    {A : Matrix m n 𝕜} {H : Matrix n m 𝕜} (h : A.IsLeastSquaresInverse H)
    (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin x - b‖ = ‖A.toEuclideanLin (H.toEuclideanLin b) - b‖ ↔
      A.toEuclideanLin x = A.toEuclideanLin (H.toEuclideanLin b) :=
  ⟨fun heq ↦ sub_eq_zero.mp <| norm_eq_zero.mp <| by
      have hsq := h.norm_toEuclideanLin_sub_sq_add b x
      rw [heq] at hsq
      nlinarith [norm_nonneg (A.toEuclideanLin x - A.toEuclideanLin (H.toEuclideanLin b))],
    fun hAx ↦ by rw [hAx]⟩

/-- **Pythagorean decomposition for minimum-norm `{1,4}`-inverses**: if `A x = b`, then
`‖H b‖ ^ 2 + ‖x - H b‖ ^ 2 = ‖x‖ ^ 2`. -/
theorem IsMinNormInverse.norm_toEuclideanLin_sq_add
    {A : Matrix m n 𝕜} {H : Matrix n m 𝕜} (h : A.IsMinNormInverse H)
    {b : EuclideanSpace 𝕜 m} {x : EuclideanSpace 𝕜 n} (hx : A.toEuclideanLin x = b) :
    ‖H.toEuclideanLin b‖ ^ 2 + ‖x - H.toEuclideanLin b‖ ^ 2 = ‖x‖ ^ 2 := by
  have hHb : H.toEuclideanLin b = (H * A).toEuclideanLin x := by
    rw [← hx]; simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  have horth : ⟪H.toEuclideanLin b, x - H.toEuclideanLin b⟫_𝕜 = 0 := by
    rw [hHb, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      h.isHermitian_mul_right.eq, map_sub]
    have hidem : (H * A).toEuclideanLin ((H * A).toEuclideanLin x) = (H * A).toEuclideanLin x := by
      have hmul : (H * A).toEuclideanLin ((H * A).toEuclideanLin x) =
          ((H * A) * (H * A)).toEuclideanLin x := by
        simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      rw [hmul, h.isInnerInverse.isIdempotentElem_mul_right.eq]
    rw [hidem, sub_self, inner_zero_right]
  conv_rhs => rw [← add_sub_cancel (H.toEuclideanLin b) x]
  simpa only [sq] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth).symm

/-- **Minimum-norm optimality of `{1,4}`-inverses**: if `A x = b`, then `‖H b‖ ≤ ‖x‖`. -/
theorem IsMinNormInverse.norm_toEuclideanLin_le
    {A : Matrix m n 𝕜} {H : Matrix n m 𝕜} (h : A.IsMinNormInverse H)
    {b : EuclideanSpace 𝕜 m} {x : EuclideanSpace 𝕜 n} (hx : A.toEuclideanLin x = b) :
    ‖H.toEuclideanLin b‖ ≤ ‖x‖ :=
  le_of_sq_le_sq
    (by have := h.norm_toEuclideanLin_sq_add hx; nlinarith [sq_nonneg ‖x - H.toEuclideanLin b‖])
    (norm_nonneg _)

/-- `IsLeast` formulation of minimum-norm optimality for a `{1,4}`-inverse `H` on any consistent
system `A x = b`. -/
theorem IsMinNormInverse.isLeast_norm_of_isMinNormInverse
    {A : Matrix m n 𝕜} {H : Matrix n m 𝕜} (h : A.IsMinNormInverse H)
    {b : EuclideanSpace 𝕜 m} (hb : ∃ x : EuclideanSpace 𝕜 n, A.toEuclideanLin x = b) :
    IsLeast (norm '' {x : EuclideanSpace 𝕜 n | A.toEuclideanLin x = b})
      ‖H.toEuclideanLin b‖ := by
  refine ⟨⟨H.toEuclideanLin b, ?_, rfl⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact h.norm_toEuclideanLin_le hx⟩
  obtain ⟨x, rfl⟩ := hb
  change A.toEuclideanLin (H.toEuclideanLin (A.toEuclideanLin x)) = A.toEuclideanLin x
  have hmul : A.toEuclideanLin (H.toEuclideanLin (A.toEuclideanLin x)) =
      (A * H * A).toEuclideanLin x := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
  rw [hmul, h.isInnerInverse.mul_mul_eq_self]

/-- **Uniqueness of the minimum-norm solution**: for any solution `x` to `A x = b`, one has
`‖x‖ = ‖H b‖` if and only if `x = H b`. -/
theorem IsMinNormInverse.norm_eq_norm_toEuclideanLin_iff
    {A : Matrix m n 𝕜} {H : Matrix n m 𝕜} (h : A.IsMinNormInverse H)
    {b : EuclideanSpace 𝕜 m} {x : EuclideanSpace 𝕜 n} (hx : A.toEuclideanLin x = b) :
    ‖x‖ = ‖H.toEuclideanLin b‖ ↔ x = H.toEuclideanLin b :=
  ⟨fun heq ↦ sub_eq_zero.mp <| norm_eq_zero.mp <| by
      have hsq := h.norm_toEuclideanLin_sq_add hx
      rw [heq] at hsq
      nlinarith [norm_nonneg (x - H.toEuclideanLin b)],
    fun hxeq ↦ by rw [hxeq]⟩

end EuclideanOptimality

/-! ### Column-Block Projections and Four-Block Orthogonal Conjugation -/

section ColBlocks

variable {m n r n₂ α : Type*}

/-- Left column block of `V : Matrix m n α` indexed by `r` along `eCol : r ⊕ n₂ ≃ n`. -/
def colBlockLeft (eCol : r ⊕ n₂ ≃ n) (V : Matrix m n α) : Matrix m r α :=
  V.submatrix id (eCol ∘ Sum.inl)

theorem colBlockLeft_def (eCol : r ⊕ n₂ ≃ n) (V : Matrix m n α) :
    colBlockLeft eCol V = V.submatrix id (eCol ∘ Sum.inl) := rfl

@[simp, grind =] theorem colBlockLeft_apply (eCol : r ⊕ n₂ ≃ n) (V : Matrix m n α) (i : m)
    (j : r) : colBlockLeft eCol V i j = V i (eCol (Sum.inl j)) := rfl

/-- Right column block of `V : Matrix m n α` indexed by `n₂` along `eCol : r ⊕ n₂ ≃ n`. -/
def colBlockRight (eCol : r ⊕ n₂ ≃ n) (V : Matrix m n α) : Matrix m n₂ α :=
  V.submatrix id (eCol ∘ Sum.inr)

theorem colBlockRight_def (eCol : r ⊕ n₂ ≃ n) (V : Matrix m n α) :
    colBlockRight eCol V = V.submatrix id (eCol ∘ Sum.inr) := rfl

@[simp, grind =] theorem colBlockRight_apply (eCol : r ⊕ n₂ ≃ n) (V : Matrix m n α) (i : m)
    (j : n₂) : colBlockRight eCol V i j = V i (eCol (Sum.inr j)) := rfl

end ColBlocks

section BlockConjugation

variable {m n r m₂ n₂ R : Type*} [Semiring R] [Fintype m] [Fintype n]
  (eRow : r ⊕ m₂ ≃ m) (eCol : r ⊕ n₂ ≃ n) (U : Matrix m m R) (V : Matrix n n R)

/-- Top-left `r × r` block of `(Vᵀ * H * U).submatrix eCol eRow`. -/
def blockX (H : Matrix n m R) : Matrix r r R := toBlocks₁₁ ((Vᵀ * H * U).submatrix eCol eRow)

theorem blockX_def (H : Matrix n m R) :
    blockX eRow eCol U V H = toBlocks₁₁ ((Vᵀ * H * U).submatrix eCol eRow) := rfl

@[simp, grind =] theorem blockX_apply (H : Matrix n m R) (i j : r) :
    blockX eRow eCol U V H i j = (Vᵀ * H * U) (eCol (Sum.inl i)) (eRow (Sum.inl j)) := rfl

/-- Top-right `r × m₂` block of `(Vᵀ * H * U).submatrix eCol eRow`. -/
def blockY (H : Matrix n m R) : Matrix r m₂ R := toBlocks₁₂ ((Vᵀ * H * U).submatrix eCol eRow)

theorem blockY_def (H : Matrix n m R) :
    blockY eRow eCol U V H = toBlocks₁₂ ((Vᵀ * H * U).submatrix eCol eRow) := rfl

@[simp, grind =] theorem blockY_apply (H : Matrix n m R) (i : r) (j : m₂) :
    blockY eRow eCol U V H i j = (Vᵀ * H * U) (eCol (Sum.inl i)) (eRow (Sum.inr j)) := rfl

/-- Bottom-left `n₂ × r` block of `(Vᵀ * H * U).submatrix eCol eRow`. -/
def blockZ (H : Matrix n m R) : Matrix n₂ r R := toBlocks₂₁ ((Vᵀ * H * U).submatrix eCol eRow)

theorem blockZ_def (H : Matrix n m R) :
    blockZ eRow eCol U V H = toBlocks₂₁ ((Vᵀ * H * U).submatrix eCol eRow) := rfl

@[simp, grind =] theorem blockZ_apply (H : Matrix n m R) (i : n₂) (j : r) :
    blockZ eRow eCol U V H i j = (Vᵀ * H * U) (eCol (Sum.inr i)) (eRow (Sum.inl j)) := rfl

/-- Bottom-right `n₂ × m₂` block of `(Vᵀ * H * U).submatrix eCol eRow`. -/
def blockW (H : Matrix n m R) : Matrix n₂ m₂ R := toBlocks₂₂ ((Vᵀ * H * U).submatrix eCol eRow)

theorem blockW_def (H : Matrix n m R) :
    blockW eRow eCol U V H = toBlocks₂₂ ((Vᵀ * H * U).submatrix eCol eRow) := rfl

@[simp, grind =] theorem blockW_apply (H : Matrix n m R) (i : n₂) (j : m₂) :
    blockW eRow eCol U V H i j = (Vᵀ * H * U) (eCol (Sum.inr i)) (eRow (Sum.inr j)) := rfl

/-- Reconstructs an `n × m` matrix from four blocks `(X, Y, Z, W)` via
`V * reindex eCol eRow (fromBlocks X Y Z W) * Uᵀ`. -/
def blockReconstruct (X : Matrix r r R) (Y : Matrix r m₂ R)
    (Z : Matrix n₂ r R) (W : Matrix n₂ m₂ R) : Matrix n m R :=
  V * reindex eCol eRow (fromBlocks X Y Z W) * Uᵀ

theorem blockReconstruct_def (X : Matrix r r R) (Y : Matrix r m₂ R)
    (Z : Matrix n₂ r R) (W : Matrix n₂ m₂ R) :
    blockReconstruct eRow eCol U V X Y Z W =
      V * reindex eCol eRow (fromBlocks X Y Z W) * Uᵀ := rfl

/-- Column-block expansion of `Matrix.blockReconstruct` as a sum of four outer-block products. -/
theorem blockReconstruct_eq_sum [Fintype r] [Fintype m₂] [Fintype n₂]
    (X : Matrix r r R) (Y : Matrix r m₂ R) (Z : Matrix n₂ r R) (W : Matrix n₂ m₂ R) :
    blockReconstruct eRow eCol U V X Y Z W =
      colBlockLeft eCol V * X * (colBlockLeft eRow U)ᵀ +
      colBlockLeft eCol V * Y * (colBlockRight eRow U)ᵀ +
      colBlockRight eCol V * Z * (colBlockLeft eRow U)ᵀ +
      colBlockRight eCol V * W * (colBlockRight eRow U)ᵀ := by
  ext i j
  simp only [blockReconstruct_def, Matrix.add_apply, Matrix.mul_apply, reindex_apply,
    submatrix_apply, transpose_apply, colBlockLeft_apply, colBlockRight_apply]
  rw [← eRow.sum_comp]
  have hinner : ∀ b : r ⊕ m₂,
      (∑ a : n, V i a * fromBlocks X Y Z W (eCol.symm a) b) * U j (eRow b) =
        (∑ a : r ⊕ n₂, V i (eCol a) * fromBlocks X Y Z W a b) * U j (eRow b) := fun b ↦ by
    congr 1; rw [← eCol.sum_comp]; exact Finset.sum_congr rfl fun a _ ↦ by simp
  simp_rw [Equiv.symm_apply_apply, hinner, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, add_mul, Finset.sum_add_distrib]
  ac_rfl

end BlockConjugation

section BlockConjugationComm

variable {m n r m₂ n₂ R : Type*} [CommSemiring R] [Fintype m] [Fintype n]
  (eRow : r ⊕ m₂ ≃ m) (eCol : r ⊕ n₂ ≃ n) (U : Matrix m m R) (V : Matrix n n R)

private lemma transpose_conj_eq (H : Matrix n m R) : Uᵀ * Hᵀ * V = (Vᵀ * H * U)ᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

@[simp, grind =] theorem blockX_transpose (H : Matrix n m R) :
    blockX eCol eRow V U Hᵀ = (blockX eRow eCol U V H)ᵀ := by
  ext i j; simp [blockX_apply, transpose_conj_eq]

@[simp, grind =] theorem blockY_transpose (H : Matrix n m R) :
    blockY eCol eRow V U Hᵀ = (blockZ eRow eCol U V H)ᵀ := by
  ext i j; simp [blockY_apply, blockZ_apply, transpose_conj_eq]

@[simp, grind =] theorem blockZ_transpose (H : Matrix n m R) :
    blockZ eCol eRow V U Hᵀ = (blockY eRow eCol U V H)ᵀ := by
  ext i j; simp [blockY_apply, blockZ_apply, transpose_conj_eq]

@[simp, grind =] theorem blockW_transpose (H : Matrix n m R) :
    blockW eCol eRow V U Hᵀ = (blockW eRow eCol U V H)ᵀ := by
  ext i j; simp [blockW_apply, transpose_conj_eq]

end BlockConjugationComm

section BlockConjugationOrthogonal

variable {m n r m₂ n₂ R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]
  {eRow : r ⊕ m₂ ≃ m} {eCol : r ⊕ n₂ ≃ n} {U : Matrix m m R} {V : Matrix n n R}

private lemma submatrix_conj_blockReconstruct
    (hU : U ∈ orthogonalGroup m R) (hV : V ∈ orthogonalGroup n R)
    (X : Matrix r r R) (Y : Matrix r m₂ R) (Z : Matrix n₂ r R) (W : Matrix n₂ m₂ R) :
    (Vᵀ * blockReconstruct eRow eCol U V X Y Z W * U).submatrix eCol eRow =
      fromBlocks X Y Z W := by
  have hmid : Vᵀ * blockReconstruct eRow eCol U V X Y Z W * U =
      reindex eCol eRow (fromBlocks X Y Z W) := by
    calc Vᵀ * (V * reindex eCol eRow (fromBlocks X Y Z W) * Uᵀ) * U
        = (Vᵀ * V) * reindex eCol eRow (fromBlocks X Y Z W) * (Uᵀ * U) := by
            simp only [Matrix.mul_assoc]
      _ = reindex eCol eRow (fromBlocks X Y Z W) := by
            rw [(mem_orthogonalGroup_iff' _ _).mp hV, (mem_orthogonalGroup_iff' _ _).mp hU,
              Matrix.one_mul, Matrix.mul_one]
  rw [hmid]; ext a b; simp

@[simp, grind =] theorem blockX_blockReconstruct (hU : U ∈ orthogonalGroup m R)
    (hV : V ∈ orthogonalGroup n R) (X : Matrix r r R) (Y : Matrix r m₂ R)
    (Z : Matrix n₂ r R) (W : Matrix n₂ m₂ R) :
    blockX eRow eCol U V (blockReconstruct eRow eCol U V X Y Z W) = X := by
  rw [blockX_def, submatrix_conj_blockReconstruct hU hV]; rfl

@[simp, grind =] theorem blockY_blockReconstruct (hU : U ∈ orthogonalGroup m R)
    (hV : V ∈ orthogonalGroup n R) (X : Matrix r r R) (Y : Matrix r m₂ R)
    (Z : Matrix n₂ r R) (W : Matrix n₂ m₂ R) :
    blockY eRow eCol U V (blockReconstruct eRow eCol U V X Y Z W) = Y := by
  rw [blockY_def, submatrix_conj_blockReconstruct hU hV]; rfl

@[simp, grind =] theorem blockZ_blockReconstruct (hU : U ∈ orthogonalGroup m R)
    (hV : V ∈ orthogonalGroup n R) (X : Matrix r r R) (Y : Matrix r m₂ R)
    (Z : Matrix n₂ r R) (W : Matrix n₂ m₂ R) :
    blockZ eRow eCol U V (blockReconstruct eRow eCol U V X Y Z W) = Z := by
  rw [blockZ_def, submatrix_conj_blockReconstruct hU hV]; rfl

@[simp, grind =] theorem blockW_blockReconstruct (hU : U ∈ orthogonalGroup m R)
    (hV : V ∈ orthogonalGroup n R) (X : Matrix r r R) (Y : Matrix r m₂ R)
    (Z : Matrix n₂ r R) (W : Matrix n₂ m₂ R) :
    blockW eRow eCol U V (blockReconstruct eRow eCol U V X Y Z W) = W := by
  rw [blockW_def, submatrix_conj_blockReconstruct hU hV]; rfl

@[simp, grind =] theorem blockReconstruct_blocks (hU : U ∈ orthogonalGroup m R)
    (hV : V ∈ orthogonalGroup n R) (H : Matrix n m R) :
    blockReconstruct eRow eCol U V
      (blockX eRow eCol U V H) (blockY eRow eCol U V H)
      (blockZ eRow eCol U V H) (blockW eRow eCol U V H) = H := by
  rw [blockReconstruct_def, blockX_def, blockY_def, blockZ_def, blockW_def, fromBlocks_toBlocks]
  have hre : reindex eCol eRow ((Vᵀ * H * U).submatrix eCol eRow) = Vᵀ * H * U := by ext i j; simp
  rw [hre]
  calc V * (Vᵀ * H * U) * Uᵀ = (V * Vᵀ) * H * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = H := by
        rw [(mem_orthogonalGroup_iff _ _).mp hV, (mem_orthogonalGroup_iff _ _).mp hU,
          Matrix.one_mul, Matrix.mul_one]

/-- Equality with `Matrix.blockReconstruct` is equivalent to equality on each of the four blocks. -/
theorem eq_blockReconstruct_iff (hU : U ∈ orthogonalGroup m R) (hV : V ∈ orthogonalGroup n R)
    {H : Matrix n m R}
    {X : Matrix r r R} {Y : Matrix r m₂ R} {Z : Matrix n₂ r R} {W : Matrix n₂ m₂ R} :
    H = blockReconstruct eRow eCol U V X Y Z W ↔
      blockX eRow eCol U V H = X ∧ blockY eRow eCol U V H = Y ∧
        blockZ eRow eCol U V H = Z ∧ blockW eRow eCol U V H = W :=
  ⟨by rintro rfl; exact ⟨blockX_blockReconstruct hU hV .., blockY_blockReconstruct hU hV ..,
      blockZ_blockReconstruct hU hV .., blockW_blockReconstruct hU hV ..⟩,
    fun ⟨rfl, rfl, rfl, rfl⟩ ↦ (blockReconstruct_blocks hU hV H).symm⟩

/-- Explicit `R`-linear equivalence identifying `Matrix n m R` with
`Matrix r r R × Matrix r m₂ R × Matrix n₂ r R × Matrix n₂ m₂ R` via orthogonal conjugation. -/
def blockConjLinearEquiv (eRow : r ⊕ m₂ ≃ m) (eCol : r ⊕ n₂ ≃ n)
    (hU : U ∈ orthogonalGroup m R) (hV : V ∈ orthogonalGroup n R) :
    Matrix n m R ≃ₗ[R]
      (Matrix r r R × Matrix r m₂ R × Matrix n₂ r R × Matrix n₂ m₂ R) where
  toFun H := (blockX eRow eCol U V H, blockY eRow eCol U V H,
    blockZ eRow eCol U V H, blockW eRow eCol U V H)
  map_add' H₁ H₂ := by ext i j <;> simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c H := by ext i j <;> simp
  invFun p := blockReconstruct eRow eCol U V p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv H := blockReconstruct_blocks hU hV H
  right_inv := fun ⟨X, Y, Z, W⟩ ↦ by
    simp [blockX_blockReconstruct hU hV, blockY_blockReconstruct hU hV,
      blockZ_blockReconstruct hU hV, blockW_blockReconstruct hU hV]

@[simp] theorem blockConjLinearEquiv_apply (eRow : r ⊕ m₂ ≃ m) (eCol : r ⊕ n₂ ≃ n)
    (hU : U ∈ orthogonalGroup m R) (hV : V ∈ orthogonalGroup n R) (H : Matrix n m R) :
    blockConjLinearEquiv eRow eCol hU hV H =
      (blockX eRow eCol U V H, blockY eRow eCol U V H,
        blockZ eRow eCol U V H, blockW eRow eCol U V H) := rfl

@[simp] theorem blockConjLinearEquiv_symm_apply (eRow : r ⊕ m₂ ≃ m) (eCol : r ⊕ n₂ ≃ n)
    (hU : U ∈ orthogonalGroup m R) (hV : V ∈ orthogonalGroup n R)
    (p : Matrix r r R × Matrix r m₂ R × Matrix n₂ r R × Matrix n₂ m₂ R) :
    (blockConjLinearEquiv eRow eCol hU hV).symm p =
      blockReconstruct eRow eCol U V p.1 p.2.1 p.2.2.1 p.2.2.2 := rfl

end BlockConjugationOrthogonal

/-! ### Rank-Partitioned Real SVD -/

section BlockSVDDefs

variable {m n r m₂ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [DecidableEq r]

/-- **Rank-partitioned real singular value decomposition**: `(U, d, V)` is a block SVD of
`A : Matrix m n ℝ` along `eRow : r ⊕ m₂ ≃ m` and `eCol : r ⊕ n₂ ≃ n` if `U` and `V` are
orthogonal, `∀ i, 0 < d i`, and
`A = U * reindex eRow eCol (fromBlocks (diagonal d) 0 0 0) * Vᵀ`. -/
def IsBlockSVD (eRow : r ⊕ m₂ ≃ m) (eCol : r ⊕ n₂ ≃ n)
    (A : Matrix m n ℝ) (U : Matrix m m ℝ) (d : r → ℝ) (V : Matrix n n ℝ) : Prop :=
  U ∈ orthogonalGroup m ℝ ∧ V ∈ orthogonalGroup n ℝ ∧ (∀ i, 0 < d i) ∧
    A = U * reindex eRow eCol (fromBlocks (diagonal d) 0 0 0) * Vᵀ

theorem isBlockSVD_def (eRow : r ⊕ m₂ ≃ m) (eCol : r ⊕ n₂ ≃ n)
    (A : Matrix m n ℝ) (U : Matrix m m ℝ) (d : r → ℝ) (V : Matrix n n ℝ) :
    IsBlockSVD eRow eCol A U d V ↔
      U ∈ orthogonalGroup m ℝ ∧ V ∈ orthogonalGroup n ℝ ∧ (∀ i, 0 < d i) ∧
        A = U * reindex eRow eCol (fromBlocks (diagonal d) 0 0 0) * Vᵀ := Iff.rfl

@[simp, grind =] theorem isBlockSVD_iff {eRow : r ⊕ m₂ ≃ m} {eCol : r ⊕ n₂ ≃ n}
    {A : Matrix m n ℝ} {U : Matrix m m ℝ} {d : r → ℝ} {V : Matrix n n ℝ} :
    IsBlockSVD eRow eCol A U d V ↔
      U ∈ orthogonalGroup m ℝ ∧ V ∈ orthogonalGroup n ℝ ∧ (∀ i, 0 < d i) ∧
        A = U * reindex eRow eCol (fromBlocks (diagonal d) 0 0 0) * Vᵀ := Iff.rfl

variable {eRow : r ⊕ m₂ ≃ m} {eCol : r ⊕ n₂ ≃ n}
  {A : Matrix m n ℝ} {U : Matrix m m ℝ} {d : r → ℝ} {V : Matrix n n ℝ}

/-- The left factor `U` in a rank-partitioned SVD is orthogonal. -/
theorem IsBlockSVD.mem_orthogonalGroup_left (h : IsBlockSVD eRow eCol A U d V) :
    U ∈ orthogonalGroup m ℝ := h.1

/-- The right factor `V` in a rank-partitioned SVD is orthogonal. -/
theorem IsBlockSVD.mem_orthogonalGroup_right (h : IsBlockSVD eRow eCol A U d V) :
    V ∈ orthogonalGroup n ℝ := h.2.1

/-- Every retained singular value `d i` in a rank-partitioned SVD is strictly positive. -/
theorem IsBlockSVD.pos (h : IsBlockSVD eRow eCol A U d V) (i : r) : 0 < d i := h.2.2.1 i

/-- Matrix reconstruction identity `A = U * Σ * Vᵀ` of a rank-partitioned SVD. -/
theorem IsBlockSVD.eq_mul (h : IsBlockSVD eRow eCol A U d V) :
    A = U * reindex eRow eCol (fromBlocks (diagonal d) 0 0 0) * Vᵀ := h.2.2.2

/-- Left orthogonal factor satisfies `U * Uᵀ = 1`. -/
theorem IsBlockSVD.mul_transpose_left (h : IsBlockSVD eRow eCol A U d V) : U * Uᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).mp h.mem_orthogonalGroup_left

/-- Left orthogonal factor satisfies `Uᵀ * U = 1`. -/
theorem IsBlockSVD.transpose_mul_left (h : IsBlockSVD eRow eCol A U d V) : Uᵀ * U = 1 :=
  (mem_orthogonalGroup_iff' _ _).mp h.mem_orthogonalGroup_left

/-- Right orthogonal factor satisfies `V * Vᵀ = 1`. -/
theorem IsBlockSVD.mul_transpose_right (h : IsBlockSVD eRow eCol A U d V) : V * Vᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).mp h.mem_orthogonalGroup_right

/-- Right orthogonal factor satisfies `Vᵀ * V = 1`. -/
theorem IsBlockSVD.transpose_mul_right (h : IsBlockSVD eRow eCol A U d V) : Vᵀ * V = 1 :=
  (mem_orthogonalGroup_iff' _ _).mp h.mem_orthogonalGroup_right

private lemma diagonal_mul_diagonal_inv_of_pos [Fintype r] {d : r → ℝ} (hd : ∀ i, 0 < d i) :
    diagonal d * diagonal d⁻¹ = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hd i).ne'

private lemma diagonal_inv_mul_diagonal_of_pos [Fintype r] {d : r → ℝ} (hd : ∀ i, 0 < d i) :
    diagonal d⁻¹ * diagonal d = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hd i).ne'

private lemma reindex_mul_reindex {a b c a' b' c' : Type*} [Fintype b] [Fintype b']
    (e₁ : a ≃ a') (e₂ : b ≃ b') (e₃ : c ≃ c') (M : Matrix a b ℝ) (N : Matrix b c ℝ) :
    reindex e₁ e₂ M * reindex e₂ e₃ N = reindex e₁ e₃ (M * N) := by
  ext i j; simp only [Matrix.mul_apply, reindex_apply, submatrix_apply]
  rw [← e₂.sum_comp]; exact Finset.sum_congr rfl fun k _ ↦ by simp

private lemma transpose_reindex_fromBlocks {a₁ a₂ b₁ b₂ a b : Type*}
    (e₁ : a₁ ⊕ a₂ ≃ a) (e₂ : b₁ ⊕ b₂ ≃ b)
    (A₁₁ : Matrix a₁ b₁ ℝ) (A₁₂ : Matrix a₁ b₂ ℝ)
    (A₂₁ : Matrix a₂ b₁ ℝ) (A₂₂ : Matrix a₂ b₂ ℝ) :
    (reindex e₁ e₂ (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂))ᵀ =
      reindex e₂ e₁ (fromBlocks A₁₁ᵀ A₂₁ᵀ A₁₂ᵀ A₂₂ᵀ) := by
  ext i j; rcases hi : e₂.symm i with i₁ | i₂ <;> rcases hj : e₁.symm j with j₁ | j₂ <;>
    simp [hi, hj]

/-- Transpose duality for rank-partitioned SVDs: `IsBlockSVD eRow eCol A U d V` implies
`IsBlockSVD eCol eRow Aᵀ V d U`. -/
theorem IsBlockSVD.transpose (h : IsBlockSVD eRow eCol A U d V) :
    IsBlockSVD eCol eRow Aᵀ V d U := by
  refine ⟨h.mem_orthogonalGroup_right, h.mem_orthogonalGroup_left, h.pos, ?_⟩
  rw [h.eq_mul, transpose_mul, transpose_mul, transpose_transpose, transpose_reindex_fromBlocks,
    diagonal_transpose, Matrix.mul_assoc]
  simp only [transpose_zero]

/-- Under a rank-partitioned SVD `IsBlockSVD eRow eCol A U d V`, `A.rank = Fintype.card r`. -/
theorem IsBlockSVD.rank_eq [Fintype r] (h : IsBlockSVD eRow eCol A U d V) :
    A.rank = Fintype.card r := by
  let _ : Fintype m₂ := Fintype.ofInjective (eRow ∘ Sum.inr) (eRow.injective.comp Sum.inr_injective)
  let _ : Fintype n₂ := Fintype.ofInjective (eCol ∘ Sum.inr) (eCol.injective.comp Sum.inr_injective)
  let S : Matrix (r ⊕ m₂) (r ⊕ n₂) ℝ := fromBlocks (diagonal d) 0 0 0
  have hA : A.rank = (reindex eRow eCol S).rank := by
    rw [h.eq_mul]
    have h1 := le_antisymm (rank_mul_le_left (U * reindex eRow eCol S) Vᵀ) <| by
      simpa only [Matrix.mul_assoc, h.transpose_mul_right, Matrix.mul_one] using
        rank_mul_le_left (U * reindex eRow eCol S * Vᵀ) V
    have h2 := le_antisymm (rank_mul_le_right U (reindex eRow eCol S)) <| by
      simpa only [← Matrix.mul_assoc, h.transpose_mul_left, Matrix.one_mul] using
        rank_mul_le_right Uᵀ (U * reindex eRow eCol S)
    exact h1.trans h2
  have hre : (reindex eRow eCol S).rank = S.rank := rank_reindex eRow eCol S
  let emb : (r → ℝ) →ₗ[ℝ] (r ⊕ m₂ → ℝ) :=
    { toFun := fun u ↦ Sum.elim u 0
      map_add' := fun u v ↦ by ext (i | j) <;> simp
      map_smul' := fun c u ↦ by ext (i | j) <;> simp }
  have hrange : LinearMap.range S.mulVecLin = LinearMap.range (emb ∘ₗ (diagonal d).mulVecLin) := by
    ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, mulVecLin_apply, emb,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨fun i ↦ x (Sum.inl i), hx ▸ by
        ext (i | j) <;> simp [S, mulVec, dotProduct, Fintype.sum_sum_type]⟩,
      fun ⟨u, hu⟩ ↦ ⟨Sum.elim u 0, hu ▸ by
        ext (i | j) <;> simp [S, mulVec, dotProduct, Fintype.sum_sum_type]⟩⟩
  have hinj : Function.Injective (emb ∘ₗ (diagonal d).mulVecLin) := fun u₁ u₂ hu ↦ funext fun i ↦ by
    have hi := congrFun hu (Sum.inl i)
    simp only [LinearMap.comp_apply, emb, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
      mulVecLin_apply, mulVec_diagonal] at hi
    exact mul_left_cancel₀ (h.pos i).ne' hi
  rw [hA, hre, ← finrank_range_mulVecLin, hrange, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_pi]

end BlockSVDDefs

section BlockSVDExistence

/-- **Existence of a rank-partitioned real SVD**: every real matrix `A : Matrix m n ℝ` admits index
equivalences `eRow : Fin A.rank ⊕ Fin (card m - A.rank) ≃ m`,
`eCol : Fin A.rank ⊕ Fin (card n - A.rank) ≃ n`, orthogonal matrices `U`, `V`, and strictly
positive singular values `d : Fin A.rank → ℝ` satisfying `Matrix.IsBlockSVD eRow eCol A U d V`. -/
theorem exists_isBlockSVD {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    ∃ (eRow : Fin A.rank ⊕ Fin (Fintype.card m - A.rank) ≃ m)
      (eCol : Fin A.rank ⊕ Fin (Fintype.card n - A.rank) ≃ n)
      (U : Matrix m m ℝ) (d : Fin A.rank → ℝ) (V : Matrix n n ℝ),
      IsBlockSVD eRow eCol A U d V := by
  have hrm := Nat.add_sub_of_le A.rank_le_card_height
  have hrn := Nat.add_sub_of_le A.rank_le_card_width
  let em : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let en : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let eRow : Fin A.rank ⊕ Fin (Fintype.card m - A.rank) ≃ m :=
    (finSumFinEquiv.trans (finCongr hrm)).trans em
  let eCol : Fin A.rank ⊕ Fin (Fintype.card n - A.rank) ≃ n :=
    (finSumFinEquiv.trans (finCongr hrn)).trans en
  let b₀_m := EuclideanSpace.basisFun m ℝ
  let b₀_n := EuclideanSpace.basisFun n ℝ
  let b_m := b₀_m.reindex em.symm
  let b_n := b₀_n.reindex en.symm
  obtain ⟨U₀, V₀, hA⟩ := (toEuclideanLin A).exists_linearIsometryEquiv_eq_comp_toLin_comp b_n b_m
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hA
  let d : Fin A.rank → ℝ := fun i ↦ (toEuclideanLin A).singularValues i
  have hd_pos : ∀ i : Fin A.rank, 0 < d i := fun i ↦
    lt_of_le_of_ne ((toEuclideanLin A).singularValues_nonneg i) (Ne.symm fun h0 ↦ by
      have hle := (toEuclideanLin A).singularValues_eq_zero_iff_le_finrank_range.mp h0
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin] at hle
      exact (Nat.not_le_of_gt i.isLt) hle)
  let D : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
    Matrix.of fun j i ↦ if (j : ℕ) = i then (toEuclideanLin A).singularValues i else 0
  let M : Matrix m n ℝ := reindex eRow eCol (fromBlocks (diagonal d) 0 0 0)
  have hMD : M = D.submatrix em.symm en.symm := by
    ext y x
    have hval_row : ∀ a : Fin A.rank ⊕ Fin (Fintype.card m - A.rank),
        (em.symm (eRow a) : ℕ) =
            match a with | Sum.inl i => i.val | Sum.inr j => A.rank + j.val := by
      rintro (i | j) <;> simp [eRow]
    have hval_col : ∀ b : Fin A.rank ⊕ Fin (Fintype.card n - A.rank),
        (en.symm (eCol b) : ℕ) =
            match b with | Sum.inl i => i.val | Sum.inr j => A.rank + j.val := by
      rintro (i | j) <;> simp [eCol]
    have hσ0 : ∀ k : ℕ, A.rank ≤ k → (toEuclideanLin A).singularValues k = 0 := fun k hk ↦ by
      rw [(toEuclideanLin A).singularValues_eq_zero_iff_le_finrank_range,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact hk
    have hyv := hval_row (eRow.symm y); rw [Equiv.apply_symm_apply] at hyv
    have hxv := hval_col (eCol.symm x); rw [Equiv.apply_symm_apply] at hxv
    simp only [M, D, reindex_apply, submatrix_apply, Matrix.of_apply]
    rcases hr : eRow.symm y with i₁ | i₂ <;> rcases hc : eCol.symm x with j₁ | j₂ <;>
      simp only [hr, hc] at hyv hxv ⊢
    · simp only [fromBlocks_apply₁₁, diagonal_apply, hyv, hxv, Fin.ext_iff, d]
      split_ifs with h <;> [rw [h]; rfl]
    · simp only [fromBlocks_apply₁₂, Matrix.zero_apply, hyv, hxv]
      split_ifs with h <;> [omega; rfl]
    · simp only [fromBlocks_apply₂₁, Matrix.zero_apply, hyv, hxv]
      split_ifs with h <;> [omega; rfl]
    · simp only [fromBlocks_apply₂₂, Matrix.zero_apply, hyv, hxv]
      split_ifs with h
      · exact (hσ0 _ (Nat.le_add_right _ _)).symm
      · rfl
  have hD_eq : Matrix.toLin b_n.toBasis b_m.toBasis D = toEuclideanLin M := by
    refine b₀_n.toBasis.ext fun x ↦ ?_
    have hbx : b₀_n.toBasis x = b_n (en.symm x) := by simp [b_n]
    rw [toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_self, hbx, ← b_n.coe_toBasis,
      Matrix.toLin_self, ← em.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [b_m, b₀_m, hMD]
  have hcU : (U₀ : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m) =
      U₀.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (V₀ : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
      V₀.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [show Matrix.toLin b_n.toBasis b_m.toBasis D = toEuclideanLin M from hD_eq, hcU, hcV] at hA
  let U : Matrix m m ℝ := U₀.toMatrix b₀_m.toBasis b₀_m.toBasis
  let V₁ : Matrix n n ℝ := V₀.toMatrix b₀_n.toBasis b₀_n.toBasis
  have hU_mem : U ∈ orthogonalGroup m ℝ := (mem_orthogonalGroup_iff _ _).mpr <| by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff.mp (U₀.toMatrix_mem_unitaryGroup b₀_m b₀_m))
  have hV_mem : V₁ᵀ ∈ orthogonalGroup n ℝ := (mem_orthogonalGroup_iff _ _).mpr <| by
    rw [transpose_transpose]
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff'.mp (V₀.toMatrix_mem_unitaryGroup b₀_n b₀_n))
  refine ⟨eRow, eCol, U, d, V₁ᵀ, hU_mem, hV_mem, hd_pos, ?_⟩
  rw [transpose_transpose]
  have hmat := congrArg (LinearMap.toMatrix b₀_n.toBasis b₀_m.toBasis) hA
  simpa only [b₀_m, b₀_n, U, V₁, M, toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_comp b₀_n.toBasis b₀_n.toBasis b₀_m.toBasis,
    LinearMap.toMatrix_comp b₀_n.toBasis b₀_m.toBasis b₀_m.toBasis,
    LinearMap.toMatrix_toLin, Matrix.mul_assoc] using hmat

end BlockSVDExistence

/-! ### Penrose Generalized Inverse Block Characterizations and SVD Pseudoinverse -/

section PenroseBlockCharacterizations

variable {m n r m₂ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [DecidableEq r]
  {eRow : r ⊕ m₂ ≃ m} {eCol : r ⊕ n₂ ≃ n}
  {A : Matrix m n ℝ} {U : Matrix m m ℝ} {d : r → ℝ} {V : Matrix n n ℝ}

private lemma reindex_fromBlocks_eq_iff {a₁ a₂ b₁ b₂ a b : Type*}
    (e₁ : a₁ ⊕ a₂ ≃ a) (e₂ : b₁ ⊕ b₂ ≃ b)
    (A₁₁ A₁₁' : Matrix a₁ b₁ ℝ) (A₁₂ A₁₂' : Matrix a₁ b₂ ℝ)
    (A₂₁ A₂₁' : Matrix a₂ b₁ ℝ) (A₂₂ A₂₂' : Matrix a₂ b₂ ℝ) :
    reindex e₁ e₂ (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) =
        reindex e₁ e₂ (fromBlocks A₁₁' A₁₂' A₂₁' A₂₂') ↔
      A₁₁ = A₁₁' ∧ A₁₂ = A₁₂' ∧ A₂₁ = A₂₁' ∧ A₂₂ = A₂₂' :=
  ⟨fun h ↦ let hf := (reindex e₁ e₂).injective h
      ⟨congrArg toBlocks₁₁ hf, congrArg toBlocks₁₂ hf,
        congrArg toBlocks₂₁ hf, congrArg toBlocks₂₂ hf⟩,
    by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩

private lemma IsBlockSVD.mul_blockReconstruct [Fintype r]
    (h : IsBlockSVD eRow eCol A U d V)
    (X : Matrix r r ℝ) (Y : Matrix r m₂ ℝ) (Z : Matrix n₂ r ℝ) (W : Matrix n₂ m₂ ℝ) :
    A * blockReconstruct eRow eCol U V X Y Z W =
      U * reindex eRow eRow (fromBlocks (diagonal d * X) (diagonal d * Y) 0 0) * Uᵀ := by
  let _ : Fintype m₂ := Fintype.ofInjective (eRow ∘ Sum.inr) (eRow.injective.comp Sum.inr_injective)
  let _ : Fintype n₂ := Fintype.ofInjective (eCol ∘ Sum.inr) (eCol.injective.comp Sum.inr_injective)
  calc A * blockReconstruct eRow eCol U V X Y Z W
      = U * (reindex eRow eCol (fromBlocks (diagonal d) 0 0 0) * (Vᵀ * V) *
          reindex eCol eRow (fromBlocks X Y Z W)) * Uᵀ := by
          rw [h.eq_mul, blockReconstruct_def]; simp only [Matrix.mul_assoc]
    _ = U * reindex eRow eRow (fromBlocks (diagonal d * X) (diagonal d * Y) 0 0) * Uᵀ := by
          rw [h.transpose_mul_right, Matrix.mul_one, reindex_mul_reindex]
          simp [fromBlocks_multiply]

private lemma IsBlockSVD.blockReconstruct_mul [Fintype r]
    (h : IsBlockSVD eRow eCol A U d V)
    (X : Matrix r r ℝ) (Y : Matrix r m₂ ℝ) (Z : Matrix n₂ r ℝ) (W : Matrix n₂ m₂ ℝ) :
    blockReconstruct eRow eCol U V X Y Z W * A =
      V * reindex eCol eCol (fromBlocks (X * diagonal d) 0 (Z * diagonal d) 0) * Vᵀ := by
  have hT := congrArg (·ᵀ) (h.transpose.mul_blockReconstruct Xᵀ Zᵀ Yᵀ Wᵀ)
  have hrecT : (blockReconstruct eCol eRow V U Xᵀ Zᵀ Yᵀ Wᵀ)ᵀ =
      blockReconstruct eRow eCol U V X Y Z W := by
    rw [blockReconstruct_def, blockReconstruct_def, transpose_mul, transpose_mul,
      transpose_transpose, transpose_reindex_fromBlocks, Matrix.mul_assoc]
    simp only [transpose_transpose]
  rw [transpose_mul, transpose_transpose, hrecT, transpose_mul, transpose_mul, transpose_transpose,
    transpose_reindex_fromBlocks] at hT
  simpa only [transpose_mul, diagonal_transpose, transpose_transpose, transpose_zero,
    Matrix.mul_assoc] using hT

private lemma conj_eq_conj_iff_of_orthogonal
    {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {P : Matrix a a ℝ} {Q : Matrix b b ℝ}
    (hP : P ∈ orthogonalGroup a ℝ) (hQ : Q ∈ orthogonalGroup b ℝ) {M N : Matrix a b ℝ} :
    P * M * Qᵀ = P * N * Qᵀ ↔ M = N := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hPl := (mem_orthogonalGroup_iff' _ _).mp hP
  have hQl := (mem_orthogonalGroup_iff' _ _).mp hQ
  calc M = (Pᵀ * P) * M * (Qᵀ * Q) := by rw [hPl, hQl, Matrix.one_mul, Matrix.mul_one]
    _ = Pᵀ * (P * N * Qᵀ) * Q := by rw [← h]; simp only [Matrix.mul_assoc]
    _ = N := by
        simp only [Matrix.mul_assoc, hQl, Matrix.mul_one]
        rw [← Matrix.mul_assoc, hPl, Matrix.one_mul]

/-- **Penrose `{1}`-inverse block characterization (reconstructed form).** -/
theorem IsBlockSVD.isInnerInverse_blockReconstruct_iff (h : IsBlockSVD eRow eCol A U d V)
    (X : Matrix r r ℝ) (Y : Matrix r m₂ ℝ) (Z : Matrix n₂ r ℝ) (W : Matrix n₂ m₂ ℝ) :
    A.IsInnerInverse (blockReconstruct eRow eCol U V X Y Z W) ↔ X = diagonal d⁻¹ := by
  let _ : Fintype r := Fintype.ofInjective (eRow ∘ Sum.inl) (eRow.injective.comp Sum.inl_injective)
  let _ : Fintype m₂ := Fintype.ofInjective (eRow ∘ Sum.inr) (eRow.injective.comp Sum.inr_injective)
  let _ : Fintype n₂ := Fintype.ofInjective (eCol ∘ Sum.inr) (eCol.injective.comp Sum.inr_injective)
  have hAHA : A * blockReconstruct eRow eCol U V X Y Z W * A =
      U * reindex eRow eCol (fromBlocks (diagonal d * X * diagonal d) 0 0 0) * Vᵀ := by
    calc A * blockReconstruct eRow eCol U V X Y Z W * A
        = U * (reindex eRow eRow (fromBlocks (diagonal d * X) (diagonal d * Y) 0 0) *
            (Uᵀ * U) * reindex eRow eCol (fromBlocks (diagonal d) 0 0 0)) * Vᵀ := by
            rw [h.mul_blockReconstruct, h.eq_mul]; simp only [Matrix.mul_assoc]
      _ = U * reindex eRow eCol (fromBlocks (diagonal d * X * diagonal d) 0 0 0) * Vᵀ := by
            rw [h.transpose_mul_left, Matrix.mul_one, reindex_mul_reindex]
            simp [fromBlocks_multiply]
  rw [isInnerInverse_iff, hAHA]
  conv_lhs => rw [h.eq_mul]
  rw [conj_eq_conj_iff_of_orthogonal h.mem_orthogonalGroup_left h.mem_orthogonalGroup_right,
    reindex_fromBlocks_eq_iff]
  simp only [and_true]
  have hdd' := diagonal_mul_diagonal_inv_of_pos h.pos
  have hd'd := diagonal_inv_mul_diagonal_of_pos h.pos
  refine ⟨fun hX ↦ ?_, fun hX ↦ by rw [hX, hdd', Matrix.one_mul]⟩
  calc X = diagonal d⁻¹ * (diagonal d * X * diagonal d) * diagonal d⁻¹ := by
          simp only [Matrix.mul_assoc, hdd', Matrix.mul_one]
          rw [← Matrix.mul_assoc, hd'd, Matrix.one_mul]
    _ = diagonal d⁻¹ := by rw [hX, hd'd, Matrix.one_mul]

/-- **Penrose `{1}`-inverse block characterization**: `A.IsInnerInverse H` holds if and only if
`blockX eRow eCol U V H = diagonal d⁻¹`. -/
theorem IsBlockSVD.isInnerInverse_iff_blockX (h : IsBlockSVD eRow eCol A U d V)
    (H : Matrix n m ℝ) :
    A.IsInnerInverse H ↔ blockX eRow eCol U V H = diagonal d⁻¹ := by
  have hH := blockReconstruct_blocks (eRow := eRow) (eCol := eCol)
    h.mem_orthogonalGroup_left h.mem_orthogonalGroup_right H
  conv_lhs => rw [← hH]
  exact h.isInnerInverse_blockReconstruct_iff _ _ _ _

/-- **Penrose `{2}`-inverse block characterization given `{1}`**: for an inner `{1}`-inverse `H`,
`A.IsOuterInverse H` holds if and only if `blockZ * diagonal d * blockY = blockW`. -/
theorem IsBlockSVD.isOuterInverse_iff_blockW_of_isInnerInverse [Fintype r]
    (h : IsBlockSVD eRow eCol A U d V) {H : Matrix n m ℝ} (hIn : A.IsInnerInverse H) :
    A.IsOuterInverse H ↔
      blockZ eRow eCol U V H * diagonal d * blockY eRow eCol U V H = blockW eRow eCol U V H := by
  let _ : Fintype m₂ := Fintype.ofInjective (eRow ∘ Sum.inr) (eRow.injective.comp Sum.inr_injective)
  let _ : Fintype n₂ := Fintype.ofInjective (eCol ∘ Sum.inr) (eCol.injective.comp Sum.inr_injective)
  set X := blockX eRow eCol U V H; set Y := blockY eRow eCol U V H
  set Z := blockZ eRow eCol U V H; set W := blockW eRow eCol U V H
  have hX : X = diagonal d⁻¹ := (h.isInnerInverse_iff_blockX H).mp hIn
  have hH : H = blockReconstruct eRow eCol U V X Y Z W :=
    (blockReconstruct_blocks h.mem_orthogonalGroup_left h.mem_orthogonalGroup_right H).symm
  have hHAH : H * A * H =
      V * reindex eCol eRow (fromBlocks (diagonal d⁻¹) Y Z (Z * diagonal d * Y)) * Uᵀ := by
    calc H * A * H
        = V * (reindex eCol eCol (fromBlocks (X * diagonal d) 0 (Z * diagonal d) 0) *
            (Vᵀ * V) * reindex eCol eRow (fromBlocks X Y Z W)) * Uᵀ := by
            conv_lhs => rw [hH]
            rw [h.blockReconstruct_mul, blockReconstruct_def]; simp only [Matrix.mul_assoc]
      _ = V * reindex eCol eRow (fromBlocks (diagonal d⁻¹) Y Z (Z * diagonal d * Y)) * Uᵀ := by
            rw [h.transpose_mul_right, Matrix.mul_one, reindex_mul_reindex, hX]
            simp [fromBlocks_multiply, diagonal_inv_mul_diagonal_of_pos h.pos, Matrix.mul_assoc,
              diagonal_mul_diagonal_inv_of_pos h.pos]
  rw [isOuterInverse_iff, hHAH]
  conv_lhs => rw [hH, blockReconstruct_def, hX]
  rw [conj_eq_conj_iff_of_orthogonal h.mem_orthogonalGroup_right h.mem_orthogonalGroup_left,
    reindex_fromBlocks_eq_iff]
  simp

/-- **Penrose `{1,2}`-inverse block characterization.** -/
theorem IsBlockSVD.isReflexiveInverse_iff_blocks [Fintype r]
    (h : IsBlockSVD eRow eCol A U d V) (H : Matrix n m ℝ) :
    A.IsReflexiveInverse H ↔
      blockX eRow eCol U V H = diagonal d⁻¹ ∧
        blockZ eRow eCol U V H * diagonal d * blockY eRow eCol U V H = blockW eRow eCol U V H := by
  rw [isReflexiveInverse_iff_inner_and_outer]
  exact ⟨fun ⟨hIn, hOut⟩ ↦ ⟨(h.isInnerInverse_iff_blockX H).mp hIn,
      (h.isOuterInverse_iff_blockW_of_isInnerInverse hIn).mp hOut⟩,
    fun ⟨hX, hW⟩ ↦ let hIn := (h.isInnerInverse_iff_blockX H).mpr hX
      ⟨hIn, (h.isOuterInverse_iff_blockW_of_isInnerInverse hIn).mpr hW⟩⟩

/-- **Penrose `{1,2}`-inverse block characterization (reconstructed form).** -/
theorem IsBlockSVD.isReflexiveInverse_blockReconstruct_iff [Fintype r]
    (h : IsBlockSVD eRow eCol A U d V)
    (X : Matrix r r ℝ) (Y : Matrix r m₂ ℝ) (Z : Matrix n₂ r ℝ) (W : Matrix n₂ m₂ ℝ) :
    A.IsReflexiveInverse (blockReconstruct eRow eCol U V X Y Z W) ↔
      X = diagonal d⁻¹ ∧ Z * diagonal d * Y = W := by
  simp [h.isReflexiveInverse_iff_blocks, h.mem_orthogonalGroup_left, h.mem_orthogonalGroup_right]

/-- **Penrose `{3}`-condition block characterization given `{1}`**: for an inner `{1}`-inverse `H`,
`(A * H)ᵀ = A * H` holds if and only if `blockY eRow eCol U V H = 0`. -/
theorem IsBlockSVD.transpose_mul_eq_iff_blockY_of_isInnerInverse
    (h : IsBlockSVD eRow eCol A U d V) {H : Matrix n m ℝ} (hIn : A.IsInnerInverse H) :
    (A * H)ᵀ = A * H ↔ blockY eRow eCol U V H = 0 := by
  let _ : Fintype r := Fintype.ofInjective (eRow ∘ Sum.inl) (eRow.injective.comp Sum.inl_injective)
  set X := blockX eRow eCol U V H; set Y := blockY eRow eCol U V H
  set Z := blockZ eRow eCol U V H; set W := blockW eRow eCol U V H
  have hAH : A * H =
      U * reindex eRow eRow (fromBlocks (1 : Matrix r r ℝ) (diagonal d * Y) 0 0) * Uᵀ := by
    rw [← blockReconstruct_blocks (eRow := eRow) (eCol := eCol) h.mem_orthogonalGroup_left
        h.mem_orthogonalGroup_right H,
      h.mul_blockReconstruct, (h.isInnerInverse_iff_blockX H).mp hIn,
      diagonal_mul_diagonal_inv_of_pos h.pos]
  have hAHT : (A * H)ᵀ =
      U * reindex eRow eRow (fromBlocks (1 : Matrix r r ℝ) 0 (diagonal d * Y)ᵀ 0) * Uᵀ := by
    rw [hAH, transpose_mul, transpose_mul, transpose_transpose, transpose_reindex_fromBlocks,
      Matrix.mul_assoc]
    simp only [transpose_one, transpose_zero]
  rw [hAHT, hAH,
    conj_eq_conj_iff_of_orthogonal h.mem_orthogonalGroup_left h.mem_orthogonalGroup_left,
    reindex_fromBlocks_eq_iff]
  refine ⟨fun hblk ↦ ?_, fun hY ↦ by simp [hY]⟩
  calc Y = diagonal d⁻¹ * (diagonal d * Y) := by
          rw [← Matrix.mul_assoc, diagonal_inv_mul_diagonal_of_pos h.pos, Matrix.one_mul]
    _ = 0 := by rw [hblk.2.1.symm, Matrix.mul_zero]

/-- **Penrose `{1,3}`-inverse block characterization.** -/
theorem IsBlockSVD.isLeastSquaresInverse_iff_blocks
    (h : IsBlockSVD eRow eCol A U d V) (H : Matrix n m ℝ) :
    A.IsLeastSquaresInverse H ↔
      blockX eRow eCol U V H = diagonal d⁻¹ ∧ blockY eRow eCol U V H = 0 := by
  rw [isLeastSquaresInverse_iff_inner_and_isHermitian]
  exact ⟨fun ⟨hIn, hHerm⟩ ↦ ⟨(h.isInnerInverse_iff_blockX H).mp hIn,
      (h.transpose_mul_eq_iff_blockY_of_isInnerInverse hIn).mp
        (by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hHerm)⟩,
    fun ⟨hX, hY⟩ ↦ let hIn := (h.isInnerInverse_iff_blockX H).mpr hX
      ⟨hIn, by
        simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
          (h.transpose_mul_eq_iff_blockY_of_isInnerInverse hIn).mpr hY⟩⟩

/-- **Penrose `{1,3}`-inverse block characterization (reconstructed form).** -/
theorem IsBlockSVD.isLeastSquaresInverse_blockReconstruct_iff
    (h : IsBlockSVD eRow eCol A U d V)
    (X : Matrix r r ℝ) (Y : Matrix r m₂ ℝ) (Z : Matrix n₂ r ℝ) (W : Matrix n₂ m₂ ℝ) :
    A.IsLeastSquaresInverse (blockReconstruct eRow eCol U V X Y Z W) ↔
      X = diagonal d⁻¹ ∧ Y = 0 := by
  simp [h.isLeastSquaresInverse_iff_blocks, h.mem_orthogonalGroup_left, h.mem_orthogonalGroup_right]

/-- **Penrose `{4}`-condition block characterization given `{1}`**: for an inner `{1}`-inverse `H`,
`(H * A)ᵀ = H * A` holds if and only if `blockZ eRow eCol U V H = 0`. -/
theorem IsBlockSVD.transpose_mul_self_eq_iff_blockZ_of_isInnerInverse
    (h : IsBlockSVD eRow eCol A U d V) {H : Matrix n m ℝ} (hIn : A.IsInnerInverse H) :
    (H * A)ᵀ = H * A ↔ blockZ eRow eCol U V H = 0 := by
  have h1 := h.transpose.transpose_mul_eq_iff_blockY_of_isInnerInverse hIn.transpose
  rw [← transpose_mul, blockY_transpose, transpose_eq_zero] at h1
  simpa only [transpose_inj] using h1

/-- **Penrose `{1,4}`-inverse block characterization.** -/
theorem IsBlockSVD.isMinNormInverse_iff_blocks
    (h : IsBlockSVD eRow eCol A U d V) (H : Matrix n m ℝ) :
    A.IsMinNormInverse H ↔
      blockX eRow eCol U V H = diagonal d⁻¹ ∧ blockZ eRow eCol U V H = 0 := by
  rw [← isLeastSquaresInverse_conjTranspose_iff, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial, h.transpose.isLeastSquaresInverse_iff_blocks,
    blockX_transpose, blockY_transpose, transpose_eq_zero, ← diagonal_transpose, transpose_inj,
    diagonal_transpose]

/-- **Penrose `{1,4}`-inverse block characterization (reconstructed form).** -/
theorem IsBlockSVD.isMinNormInverse_blockReconstruct_iff
    (h : IsBlockSVD eRow eCol A U d V)
    (X : Matrix r r ℝ) (Y : Matrix r m₂ ℝ) (Z : Matrix n₂ r ℝ) (W : Matrix n₂ m₂ ℝ) :
    A.IsMinNormInverse (blockReconstruct eRow eCol U V X Y Z W) ↔
      X = diagonal d⁻¹ ∧ Z = 0 := by
  simp [h.isMinNormInverse_iff_blocks, h.mem_orthogonalGroup_left, h.mem_orthogonalGroup_right]

/-- **Penrose `{1,2,3}`-inverse block characterization.** -/
theorem IsBlockSVD.isReflexive_and_isLeastSquares_iff_blocks
    (h : IsBlockSVD eRow eCol A U d V) (H : Matrix n m ℝ) :
    (A.IsReflexiveInverse H ∧ A.IsLeastSquaresInverse H) ↔
      blockX eRow eCol U V H = diagonal d⁻¹ ∧
        blockY eRow eCol U V H = 0 ∧ blockW eRow eCol U V H = 0 := by
  let _ : Fintype r := Fintype.ofInjective (eRow ∘ Sum.inl) (eRow.injective.comp Sum.inl_injective)
  rw [h.isReflexiveInverse_iff_blocks, h.isLeastSquaresInverse_iff_blocks]
  exact ⟨fun ⟨⟨hX, hW⟩, ⟨_, hY⟩⟩ ↦ ⟨hX, hY, by rw [hY, Matrix.mul_zero] at hW; exact hW.symm⟩,
    fun ⟨hX, hY, hW⟩ ↦ ⟨⟨hX, by rw [hY, hW, Matrix.mul_zero]⟩, ⟨hX, hY⟩⟩⟩

/-- **Penrose `{1,2,4}`-inverse block characterization.** -/
theorem IsBlockSVD.isReflexive_and_isMinNorm_iff_blocks
    (h : IsBlockSVD eRow eCol A U d V) (H : Matrix n m ℝ) :
    (A.IsReflexiveInverse H ∧ A.IsMinNormInverse H) ↔
      blockX eRow eCol U V H = diagonal d⁻¹ ∧
        blockZ eRow eCol U V H = 0 ∧ blockW eRow eCol U V H = 0 := by
  rw [← isReflexiveInverse_transpose_iff, ← isLeastSquaresInverse_conjTranspose_iff,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
    h.transpose.isReflexive_and_isLeastSquares_iff_blocks,
    blockX_transpose, blockY_transpose, blockW_transpose,
    transpose_eq_zero, transpose_eq_zero, ← diagonal_transpose, transpose_inj, diagonal_transpose]

/-- **Penrose `{1,2,3,4}`-inverse block characterization.** -/
theorem IsBlockSVD.isMoorePenroseInverse_iff_blocks
    (h : IsBlockSVD eRow eCol A U d V) (H : Matrix n m ℝ) :
    A.IsMoorePenroseInverse H ↔
      blockX eRow eCol U V H = diagonal d⁻¹ ∧ blockY eRow eCol U V H = 0 ∧
        blockZ eRow eCol U V H = 0 ∧ blockW eRow eCol U V H = 0 := by
  rw [isMoorePenroseInverse_iff_reflexive_leastSquares_minNorm,
    ← and_assoc, h.isReflexive_and_isLeastSquares_iff_blocks, h.isMinNormInverse_iff_blocks]
  tauto

/-- **Penrose `{1,2,3,4}`-inverse block characterization (reconstructed form).** -/
theorem IsBlockSVD.isMoorePenroseInverse_blockReconstruct_iff
    (h : IsBlockSVD eRow eCol A U d V)
    (X : Matrix r r ℝ) (Y : Matrix r m₂ ℝ) (Z : Matrix n₂ r ℝ) (W : Matrix n₂ m₂ ℝ) :
    A.IsMoorePenroseInverse (blockReconstruct eRow eCol U V X Y Z W) ↔
      X = diagonal d⁻¹ ∧ Y = 0 ∧ Z = 0 ∧ W = 0 := by
  simp [h.isMoorePenroseInverse_iff_blocks, h.mem_orthogonalGroup_left, h.mem_orthogonalGroup_right]

/-- **SVD closed form of the Moore–Penrose pseudoinverse**: under `IsBlockSVD`,
`A.pinv = V * reindex eCol eRow (fromBlocks (diagonal d⁻¹) 0 0 0) * Uᵀ`. -/
theorem IsBlockSVD.pinv_eq (h : IsBlockSVD eRow eCol A U d V) :
    A.pinv = V * reindex eCol eRow (fromBlocks (diagonal d⁻¹) 0 0 0) * Uᵀ :=
  pinv_eq_iff_isMoorePenroseInverse.mpr <|
    (h.isMoorePenroseInverse_blockReconstruct_iff (diagonal d⁻¹) 0 0 0).mpr ⟨rfl, rfl, rfl, rfl⟩

/-- Thin column-block form of the Moore–Penrose pseudoinverse under `IsBlockSVD`:
`A.pinv = colBlockLeft eCol V * diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ`. -/
theorem IsBlockSVD.pinv_eq_colBlockLeft [Fintype r] (h : IsBlockSVD eRow eCol A U d V) :
    A.pinv = colBlockLeft eCol V * diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ := by
  let _ : Fintype m₂ := Fintype.ofInjective (eRow ∘ Sum.inr) (eRow.injective.comp Sum.inr_injective)
  let _ : Fintype n₂ := Fintype.ofInjective (eCol ∘ Sum.inr) (eCol.injective.comp Sum.inr_injective)
  rw [h.pinv_eq, ← blockReconstruct_def, blockReconstruct_eq_sum]; simp

/-- **Affine parametrization of `{1,2,3}`-inverses around `A.pinv`**: `H` is both a reflexive
`{1,2}`-inverse and a least-squares `{1,3}`-inverse of `A` if and only if
`H = A.pinv + colBlockRight eCol V * Z * (colBlockLeft eRow U)ᵀ` for some `Z : Matrix n₂ r ℝ`. -/
theorem IsBlockSVD.isReflexive_and_isLeastSquares_iff_exists_add_pinv
    [Fintype r] [Fintype n₂] (h : IsBlockSVD eRow eCol A U d V) (H : Matrix n m ℝ) :
    (A.IsReflexiveInverse H ∧ A.IsLeastSquaresInverse H) ↔
      ∃ Z : Matrix n₂ r ℝ, H = A.pinv + colBlockRight eCol V * Z * (colBlockLeft eRow U)ᵀ := by
  let _ : Fintype m₂ := Fintype.ofInjective (eRow ∘ Sum.inr) (eRow.injective.comp Sum.inr_injective)
  rw [h.isReflexive_and_isLeastSquares_iff_blocks]
  refine ⟨fun ⟨hX, hY, hW⟩ ↦ ?_, ?_⟩
  · set Z := blockZ eRow eCol U V H
    refine ⟨Z, ?_⟩
    have hH : H = blockReconstruct eRow eCol U V (diagonal d⁻¹) 0 Z 0 := by
      rw [← hX, ← hY, ← hW]
      exact (blockReconstruct_blocks h.mem_orthogonalGroup_left h.mem_orthogonalGroup_right H).symm
    rw [hH, blockReconstruct_eq_sum, h.pinv_eq_colBlockLeft]; simp
  · rintro ⟨Z, rfl⟩
    have hrec : A.pinv + colBlockRight eCol V * Z * (colBlockLeft eRow U)ᵀ =
        blockReconstruct eRow eCol U V (diagonal d⁻¹) 0 Z 0 := by
      rw [blockReconstruct_eq_sum, h.pinv_eq_colBlockLeft]; simp
    simp [hrec, h.mem_orthogonalGroup_left, h.mem_orthogonalGroup_right]

/-- **Affine parametrization of `{1,2,4}`-inverses around `A.pinv`**: `H` is both a reflexive
`{1,2}`-inverse and a minimum-norm `{1,4}`-inverse of `A` if and only if
`H = A.pinv + colBlockLeft eCol V * Y * (colBlockRight eRow U)ᵀ` for some `Y : Matrix r m₂ ℝ`. -/
theorem IsBlockSVD.isReflexive_and_isMinNorm_iff_exists_add_pinv
    [Fintype r] [Fintype m₂] (h : IsBlockSVD eRow eCol A U d V) (H : Matrix n m ℝ) :
    (A.IsReflexiveInverse H ∧ A.IsMinNormInverse H) ↔
      ∃ Y : Matrix r m₂ ℝ, H = A.pinv + colBlockLeft eCol V * Y * (colBlockRight eRow U)ᵀ := by
  rw [← isReflexiveInverse_transpose_iff, ← isLeastSquaresInverse_conjTranspose_iff,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
    h.transpose.isReflexive_and_isLeastSquares_iff_exists_add_pinv]
  have hpinvT : Aᵀ.pinv = A.pinvᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_conjTranspose A
  refine ⟨fun ⟨Z, hZ⟩ ↦ ⟨Zᵀ, ?_⟩, fun ⟨Y, hY⟩ ↦ ⟨Yᵀ, ?_⟩⟩
  · simpa only [transpose_transpose, transpose_add, transpose_mul, hpinvT, Matrix.mul_assoc]
      using congrArg (·ᵀ) hZ
  · rw [hY, hpinvT, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      Matrix.mul_assoc]

end PenroseBlockCharacterizations

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private lemma finSumFinEquiv_symm_zero :
    (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 := rfl

private lemma finSumFinEquiv_symm_one :
    (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 := rfl

/-- Positive witness of `Matrix.IsBlockSVD` on a nontrivial rank-1 `2 × 2` real matrix, together
with its rank and Moore–Penrose pseudoinverse. -/
theorem isBlockSVD_fin_two_rank_one_witness :
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 0]]
    let d : Fin 1 → ℝ := fun _ ↦ 2
    IsBlockSVD e e A 1 d 1 ∧ A.rank = 1 ∧
      A.pinv = Matrix.of ![![(2 : ℝ)⁻¹, 0], ![0, 0]] := by
  intro e A d
  have hSVD : IsBlockSVD e e A 1 d 1 := by
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _, fun _ ↦ two_pos, ?_⟩
    rw [Matrix.one_mul, transpose_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, e, d, finSumFinEquiv_symm_zero, finSumFinEquiv_symm_one]
  refine ⟨hSVD, by simpa using hSVD.rank_eq, ?_⟩
  rw [hSVD.pinv_eq, Matrix.one_mul, transpose_one, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e, d, finSumFinEquiv_symm_zero, finSumFinEquiv_symm_one]

/-- Negative sharpness witness on `Fin 2`: the factorization
`A = U * reindex e e (fromBlocks (diagonal d) 0 0 0) * Vᵀ` with `V ∈ orthogonalGroup (Fin 2) ℝ`
and `∀ i, 0 < d i` holds for `U = diag(2, 1)`, yet `IsBlockSVD` fails because `U` is not
orthogonal. -/
theorem not_isBlockSVD_of_not_orthogonal_fin_two :
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 0]]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let d : Fin 1 → ℝ := fun _ ↦ 1
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ ∧
      (∀ i, 0 < d i) ∧
      A = U * reindex e e (fromBlocks (diagonal d) 0 0 0) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ∧
      ¬ IsBlockSVD e e A U d 1 := by
  intro e A U d
  refine ⟨Submonoid.one_mem _, fun _ ↦ one_pos, ?_, ?_⟩
  · rw [transpose_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, U, e, d, Matrix.mul_apply, Fin.sum_univ_two, finSumFinEquiv_symm_zero,
        finSumFinEquiv_symm_one]
  · intro hSVD
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hSVD.mul_transpose_left
    simp [U, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00

end Witnesses

end Matrix
