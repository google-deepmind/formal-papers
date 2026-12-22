module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm

/-!
# Partitioned and Block-Diagonal Moore–Penrose Pseudoinverses

This module develops the Moore–Penrose pseudoinverse calculus for block-diagonal, indexed
multi-block row- and column-partitioned, and two-block row- and column-partitioned matrices in
`namespace Matrix`:

1. **Dependent and uniform block-diagonal pseudoinverses**:
   `(blockDiagonal' M).pinv = blockDiagonal' (fun i ↦ (M i).pinv)` and
   `(blockDiagonal M).pinv = blockDiagonal (fun i ↦ (M i).pinv)` over any star-ordered field.
2. **Indexed multi-block row and column concatenations (`sigmaFromRows`, `sigmaFromCols`)**:
   dependently indexed vertical and horizontal block concatenations with algebraic, transpose,
   conjugate-transpose, and bilinear product expansions (`sigmaFromCols_mul_sigmaFromRows`,
   `sigmaFromCols_mul_mul_sigmaFromRows`), pairwise-orthogonality characterizations of Gram block
   diagonality (`sigmaFromRows_mul_conjTranspose_eq_blockDiagonal'_iff`,
   `conjTranspose_sigmaFromCols_mul_eq_blockDiagonal'_iff`), and blockwise Moore–Penrose
   pseudoinverse formulas (`pinv_sigmaFromRows_of_ortho`, `pinv_sigmaFromCols_of_ortho`).
3. **Baksalary–Baksalary two-block partitioned pseudoinverse characterizations**:
   equivalences between `(fromRows R₁ R₂).pinv = fromCols R₁.pinv R₂.pinv`, inner
   `{1}`-invertibility `IsInnerInverse (fromRows R₁ R₂) (fromCols R₁.pinv R₂.pinv)`, cross-block
   row orthogonality `R₁ * R₂ᴴ = 0` (`R₂ * R₁ᴴ = 0`), coordinate range-kernel inclusions,
   Euclidean orthogonal complement inclusions
   `(LinearMap.ker R₂.toEuclideanLin)ᗮ ≤ LinearMap.ker R₁.toEuclideanLin` over `[RCLike 𝕜]`, and
   dual two-block column-partitioned characterizations for `fromCols B₁ B₂`.
4. **Elementary `2 × 2` block orthogonalization shears (`rowOrthoShear`, `colOrthoShear`)**:
   explicit nonsingular two-sided inverses, unitriangular invertibility, residual projection
   factorizations `rowOrthoShear R₁ R₂ * fromRows R₁ R₂ = fromRows R₁ (R₂ * (1 - R₁.pinv * R₁))`
   and `fromCols B₁ B₂ * colOrthoShear B₁ B₂ = fromCols B₁ ((1 - B₁ * B₁.pinv) * B₂)`, residual
   orthogonality, and decoupled pseudoinverses of sheared block matrices.
5. **Non-orthogonal sharpness and shear-recovery witness**:
   concrete `1 × 2` blocks over any star-ordered field `R` with `(fromRows R₁ R₂).pinv ≠
   fromCols R₁.pinv R₂.pinv` where `rowOrthoShear R₁ R₂` restores blockwise decoupling.

## Main declarations

- `Matrix.isMoorePenroseInverse_blockDiagonal'`, `Matrix.pinv_blockDiagonal'`,
  `Matrix.isMoorePenroseInverse_blockDiagonal`, `Matrix.pinv_blockDiagonal`.
- `Matrix.sigmaFromRows`, `Matrix.sigmaFromCols`, `Matrix.sigmaFromCols_mul_sigmaFromRows`,
  `Matrix.sigmaFromCols_mul_mul_sigmaFromRows`,
  `Matrix.sigmaFromRows_mul_conjTranspose_eq_blockDiagonal'_iff`,
  `Matrix.conjTranspose_sigmaFromCols_mul_eq_blockDiagonal'_iff`,
  `Matrix.pinv_sigmaFromRows_of_ortho`, `Matrix.pinv_sigmaFromCols_of_ortho`.
- `Matrix.pinv_fromRows_eq_fromCols_iff`, `Matrix.isInnerInverse_fromRows_fromCols_pinv_iff`,
  `Matrix.range_conjTranspose_mulVecLin_le_ker_iff`,
  `Matrix.orthogonal_ker_toEuclideanLin_le_ker_iff`,
  `Matrix.range_conjTranspose_toEuclideanLin_le_ker_iff`, `Matrix.pinv_fromRows_eq_fromCols_tfae`,
  `Matrix.pinv_fromCols_eq_fromRows_iff`, `Matrix.isInnerInverse_fromCols_fromRows_pinv_iff`,
  `Matrix.pinv_fromCols_eq_fromRows_tfae`.
- `Matrix.rowOrthoShear`, `Matrix.rowOrthoShearInv`, `Matrix.isUnit_rowOrthoShear`,
  `Matrix.rowOrthoShear_mul_fromRows`, `Matrix.pinv_rowOrthoShear_mul_fromRows`,
  `Matrix.colOrthoShear`, `Matrix.colOrthoShearInv`, `Matrix.isUnit_colOrthoShear`,
  `Matrix.fromCols_mul_colOrthoShear`, `Matrix.pinv_fromCols_mul_colOrthoShear`.
- `Matrix.pinv_fromRows_ne_fromCols_fin_two_witness`.

## References

* Phil Howlett, Anatoli Torokhti, *Optimal approximation of a large matrix by a sum of projected
  linear mappings on prescribed subspaces*, arXiv:2412.10614 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace Matrix

/-! ### 1. Dependent and uniform block-diagonal Moore–Penrose pseudoinverses -/

section BlockDiagonalMP

variable {o m n R : Type*} {m' n' : o → Type*} [Semiring R] [StarRing R]

/-- If `G i` is a Moore–Penrose `{1,2,3,4}`-inverse of `M i` for every `i : o`, then
`blockDiagonal' G` is a Moore–Penrose inverse of `blockDiagonal' M`. -/
theorem isMoorePenroseInverse_blockDiagonal' [Fintype o] [DecidableEq o]
    [∀ i, Fintype (m' i)] [∀ i, Fintype (n' i)]
    {M : ∀ i, Matrix (m' i) (n' i) R} {G : ∀ i, Matrix (n' i) (m' i) R}
    (h : ∀ i, IsMoorePenroseInverse (M i) (G i)) :
    IsMoorePenroseInverse (blockDiagonal' M) (blockDiagonal' G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
    exact congrArg blockDiagonal' (funext fun i ↦ (h i).1)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
    exact congrArg blockDiagonal' (funext fun i ↦ (h i).2.1)
  · rw [IsHermitian, ← blockDiagonal'_mul, blockDiagonal'_conjTranspose]
    exact congrArg blockDiagonal' (funext fun i ↦ (h i).2.2.1.eq)
  · rw [IsHermitian, ← blockDiagonal'_mul, blockDiagonal'_conjTranspose]
    exact congrArg blockDiagonal' (funext fun i ↦ (h i).2.2.2.eq)

/-- If `G i` is a Moore–Penrose `{1,2,3,4}`-inverse of `M i` for every `i : o`, then
`blockDiagonal G` is a Moore–Penrose inverse of `blockDiagonal M`. -/
theorem isMoorePenroseInverse_blockDiagonal [Fintype o] [DecidableEq o] [Fintype m] [Fintype n]
    {M : o → Matrix m n R} {G : o → Matrix n m R}
    (h : ∀ i, IsMoorePenroseInverse (M i) (G i)) :
    IsMoorePenroseInverse (blockDiagonal M) (blockDiagonal G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← blockDiagonal_mul, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun i ↦ (h i).1)
  · rw [← blockDiagonal_mul, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun i ↦ (h i).2.1)
  · rw [IsHermitian, ← blockDiagonal_mul, blockDiagonal_conjTranspose]
    exact congrArg blockDiagonal (funext fun i ↦ (h i).2.2.1.eq)
  · rw [IsHermitian, ← blockDiagonal_mul, blockDiagonal_conjTranspose]
    exact congrArg blockDiagonal (funext fun i ↦ (h i).2.2.2.eq)

end BlockDiagonalMP

section BlockDiagonalPinv

variable {o m n R : Type*} {m' n' : o → Type*}
  [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- **Moore–Penrose pseudoinverse of a dependently indexed block-diagonal matrix**:
`(blockDiagonal' M).pinv = blockDiagonal' (fun i ↦ (M i).pinv)`. -/
@[simp, grind =] theorem pinv_blockDiagonal' [Fintype o] [DecidableEq o]
    [∀ i, Fintype (m' i)] [∀ i, Fintype (n' i)] (M : ∀ i, Matrix (m' i) (n' i) R) :
    (blockDiagonal' M).pinv = blockDiagonal' (fun i ↦ (M i).pinv) :=
  pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_blockDiagonal' fun i ↦ isMoorePenroseInverse_pinv (M i))

/-- **Moore–Penrose pseudoinverse of a uniformly sized block-diagonal matrix**:
`(blockDiagonal M).pinv = blockDiagonal (fun i ↦ (M i).pinv)`. -/
@[simp, grind =] theorem pinv_blockDiagonal [Fintype o] [DecidableEq o] [Fintype m] [Fintype n]
    (M : o → Matrix m n R) :
    (blockDiagonal M).pinv = blockDiagonal (fun i ↦ (M i).pinv) :=
  pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_blockDiagonal fun i ↦ isMoorePenroseInverse_pinv (M i))

end BlockDiagonalPinv

/-! ### 2. Indexed multi-block row and column concatenations (`sigmaFromRows`, `sigmaFromCols`) -/

section SigmaPartitionedDefs

variable {ι m n α β : Type*} {h g : ι → Type*}

/-- Dependently indexed vertical concatenation stacking a family of row blocks
`C : ∀ j, Matrix (h j) n α` into a `(Σ j, h j) × n` matrix. -/
def sigmaFromRows (C : ∀ j, Matrix (h j) n α) : Matrix (Σ j, h j) n α :=
  Matrix.of fun ⟨j, r⟩ c ↦ C j r c

/-- Definitional formula for `Matrix.sigmaFromRows`. -/
theorem sigmaFromRows_def (C : ∀ j, Matrix (h j) n α) :
    sigmaFromRows C = Matrix.of fun ⟨j, r⟩ c ↦ C j r c := rfl

@[simp, grind =] theorem sigmaFromRows_apply (C : ∀ j, Matrix (h j) n α) (p : Σ j, h j) (c : n) :
    sigmaFromRows C p c = C p.1 p.2 c := rfl

/-- Dependently indexed horizontal concatenation stacking a family of column blocks
`B : ∀ i, Matrix m (g i) α` into an `m × (Σ i, g i)` matrix. -/
def sigmaFromCols (B : ∀ i, Matrix m (g i) α) : Matrix m (Σ i, g i) α :=
  Matrix.of fun r ⟨i, c⟩ ↦ B i r c

/-- Definitional formula for `Matrix.sigmaFromCols`. -/
theorem sigmaFromCols_def (B : ∀ i, Matrix m (g i) α) :
    sigmaFromCols B = Matrix.of fun r ⟨i, c⟩ ↦ B i r c := rfl

@[simp, grind =] theorem sigmaFromCols_apply (B : ∀ i, Matrix m (g i) α) (r : m) (q : Σ i, g i) :
    sigmaFromCols B r q = B q.1 r q.2 := rfl

@[simp] theorem sigmaFromRows_zero [Zero α] :
    sigmaFromRows (0 : ∀ j, Matrix (h j) n α) = 0 := by ext ⟨j, r⟩ c; rfl

@[simp] theorem sigmaFromCols_zero [Zero α] :
    sigmaFromCols (0 : ∀ i, Matrix m (g i) α) = 0 := by ext r ⟨i, c⟩; rfl

@[simp] theorem sigmaFromRows_add [Add α] (C₁ C₂ : ∀ j, Matrix (h j) n α) :
    sigmaFromRows (C₁ + C₂) = sigmaFromRows C₁ + sigmaFromRows C₂ := by ext ⟨j, r⟩ c; rfl

@[simp] theorem sigmaFromCols_add [Add α] (B₁ B₂ : ∀ i, Matrix m (g i) α) :
    sigmaFromCols (B₁ + B₂) = sigmaFromCols B₁ + sigmaFromCols B₂ := by ext r ⟨i, c⟩; rfl

@[simp] theorem sigmaFromRows_neg [Neg α] (C : ∀ j, Matrix (h j) n α) :
    sigmaFromRows (-C) = -sigmaFromRows C := by ext ⟨j, r⟩ c; rfl

@[simp] theorem sigmaFromCols_neg [Neg α] (B : ∀ i, Matrix m (g i) α) :
    sigmaFromCols (-B) = -sigmaFromCols B := by ext r ⟨i, c⟩; rfl

@[simp] theorem sigmaFromRows_sub [Sub α] (C₁ C₂ : ∀ j, Matrix (h j) n α) :
    sigmaFromRows (C₁ - C₂) = sigmaFromRows C₁ - sigmaFromRows C₂ := by ext ⟨j, r⟩ c; rfl

@[simp] theorem sigmaFromCols_sub [Sub α] (B₁ B₂ : ∀ i, Matrix m (g i) α) :
    sigmaFromCols (B₁ - B₂) = sigmaFromCols B₁ - sigmaFromCols B₂ := by ext r ⟨i, c⟩; rfl

@[simp] theorem sigmaFromRows_smul [SMul β α] (s : β) (C : ∀ j, Matrix (h j) n α) :
    sigmaFromRows (s • C) = s • sigmaFromRows C := by ext ⟨j, r⟩ c; rfl

@[simp] theorem sigmaFromCols_smul [SMul β α] (s : β) (B : ∀ i, Matrix m (g i) α) :
    sigmaFromCols (s • B) = s • sigmaFromCols B := by ext r ⟨i, c⟩; rfl

/-- Transposing `sigmaFromRows C` gives `sigmaFromCols (fun j ↦ (C j)ᵀ)`. -/
@[simp, grind =] theorem transpose_sigmaFromRows (C : ∀ j, Matrix (h j) n α) :
    (sigmaFromRows C)ᵀ = sigmaFromCols (fun j ↦ (C j)ᵀ) := by ext c ⟨j, r⟩; rfl

/-- Transposing `sigmaFromCols B` gives `sigmaFromRows (fun i ↦ (B i)ᵀ)`. -/
@[simp, grind =] theorem transpose_sigmaFromCols (B : ∀ i, Matrix m (g i) α) :
    (sigmaFromCols B)ᵀ = sigmaFromRows (fun i ↦ (B i)ᵀ) := by ext ⟨i, c⟩ r; rfl

/-- Conjugate-transposing `sigmaFromRows C` gives `sigmaFromCols (fun j ↦ (C j)ᴴ)`. -/
@[simp, grind =] theorem conjTranspose_sigmaFromRows [Star α] (C : ∀ j, Matrix (h j) n α) :
    (sigmaFromRows C)ᴴ = sigmaFromCols (fun j ↦ (C j)ᴴ) := by ext c ⟨j, r⟩; rfl

/-- Conjugate-transposing `sigmaFromCols B` gives `sigmaFromRows (fun i ↦ (B i)ᴴ)`. -/
@[simp, grind =] theorem conjTranspose_sigmaFromCols [Star α] (B : ∀ i, Matrix m (g i) α) :
    (sigmaFromCols B)ᴴ = sigmaFromRows (fun i ↦ (B i)ᴴ) := by ext ⟨i, c⟩ r; rfl

end SigmaPartitionedDefs

section SigmaPartitionedMul

variable {ι κ m n p α : Type*} {g : ι → Type*} {h : κ → Type*} [Semiring α]

/-- Right-multiplying `sigmaFromRows C` by `A` multiplies each row block on the right by `A`. -/
@[simp] theorem sigmaFromRows_mul [Fintype n] (C : ∀ j, Matrix (h j) n α) (A : Matrix n p α) :
    sigmaFromRows C * A = sigmaFromRows (fun j ↦ C j * A) := by
  ext ⟨j, r⟩ c; simp [Matrix.mul_apply]

/-- Left-multiplying `sigmaFromCols B` by `A` multiplies each column block on the left by `A`. -/
@[simp] theorem mul_sigmaFromCols [Fintype m] (A : Matrix p m α) (B : ∀ i, Matrix m (g i) α) :
    A * sigmaFromCols B = sigmaFromCols (fun i ↦ A * B i) := by
  ext r ⟨i, c⟩; simp [Matrix.mul_apply]

/-- Multiplying `sigmaFromCols B` by `sigmaFromRows C` expands as `∑ k, B k * C k`. -/
theorem sigmaFromCols_mul_sigmaFromRows [Fintype ι] [∀ i, Fintype (g i)]
    (B : ∀ i, Matrix m (g i) α) (C : ∀ i, Matrix (g i) n α) :
    sigmaFromCols B * sigmaFromRows C = ∑ k, B k * C k := by
  ext r c
  simp [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Matrix.sum_apply]

/-- Bilinear expansion of `sigmaFromCols B * X * sigmaFromRows C` into the double block sum
`∑ i, ∑ j, B i * X.submatrix (Sigma.mk i) (Sigma.mk j) * C j`. -/
theorem sigmaFromCols_mul_mul_sigmaFromRows
    [Fintype ι] [Fintype κ] [∀ i, Fintype (g i)] [∀ j, Fintype (h j)]
    (B : ∀ i, Matrix m (g i) α) (X : Matrix (Σ i, g i) (Σ j, h j) α)
    (C : ∀ j, Matrix (h j) n α) :
    sigmaFromCols B * X * sigmaFromRows C =
      ∑ i, ∑ j, B i * X.submatrix (Sigma.mk i) (Sigma.mk j) * C j := by
  have hX : X * sigmaFromRows C =
      sigmaFromRows (fun i ↦ ∑ j, X.submatrix (Sigma.mk i) (Sigma.mk j) * C j) := by
    ext ⟨i, r⟩ c
    simp [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Matrix.sum_apply]
  rw [Matrix.mul_assoc, hX, sigmaFromCols_mul_sigmaFromRows]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (Matrix.mul_assoc _ _ _).symm

/-- Right-multiplying `sigmaFromCols B` by `blockDiagonal' D` scales each column block `B i` by
`D i`. -/
@[simp] theorem sigmaFromCols_mul_blockDiagonal' {g' : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (g i)]
    (B : ∀ i, Matrix m (g i) α) (D : ∀ i, Matrix (g i) (g' i) α) :
    sigmaFromCols B * blockDiagonal' D = sigmaFromCols (fun i ↦ B i * D i) := by
  ext r ⟨j, c⟩
  simp only [Matrix.mul_apply, sigmaFromCols_apply, blockDiagonal'_apply,
    ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single j]
  · simp
  · intro i hij
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [dite_eq_right hij, mul_zero]

/-- Left-multiplying `sigmaFromRows C` by `blockDiagonal' D` scales each row block `C j` by
`D j`. -/
@[simp] theorem blockDiagonal'_mul_sigmaFromRows {h' : κ → Type*}
    [Fintype κ] [DecidableEq κ] [∀ j, Fintype (h j)]
    (D : ∀ j, Matrix (h' j) (h j) α) (C : ∀ j, Matrix (h j) n α) :
    blockDiagonal' D * sigmaFromRows C = sigmaFromRows (fun j ↦ D j * C j) := by
  ext ⟨i, r⟩ c
  simp only [Matrix.mul_apply, blockDiagonal'_apply, sigmaFromRows_apply,
    ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hji
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [dite_eq_right hji.symm, zero_mul]

end SigmaPartitionedMul

section SigmaPartitionedOrthoPinv

/-- Over a star-semiring, `sigmaFromRows C * (sigmaFromRows C)ᴴ = blockDiagonal' (fun j ↦ C j *
(C j)ᴴ)` holds if and only if `∀ i j, i ≠ j → C i * (C j)ᴴ = 0`. -/
theorem sigmaFromRows_mul_conjTranspose_eq_blockDiagonal'_iff
    {ι n R : Type*} {h : ι → Type*} [Semiring R] [StarRing R] [DecidableEq ι] [Fintype n]
    (C : ∀ j, Matrix (h j) n R) :
    sigmaFromRows C * (sigmaFromRows C)ᴴ = blockDiagonal' (fun j ↦ C j * (C j)ᴴ) ↔
      ∀ i j, i ≠ j → C i * (C j)ᴴ = 0 := by
  refine ⟨fun hEq i j hij ↦ ?_, fun hortho ↦ ?_⟩
  · ext r s
    have hentry := congrFun (congrFun hEq ⟨i, r⟩) ⟨j, s⟩
    rw [blockDiagonal'_apply_ne _ _ _ hij, Matrix.mul_apply] at hentry
    simpa [Matrix.mul_apply] using hentry
  · ext ⟨i, r⟩ ⟨j, s⟩
    by_cases hij : i = j
    · subst hij; simp [Matrix.mul_apply]
    · rw [blockDiagonal'_apply_ne _ _ _ hij]
      simpa [Matrix.mul_apply] using congrFun (congrFun (hortho i j hij) r) s

/-- Over a star-semiring, `(sigmaFromCols B)ᴴ * sigmaFromCols B = blockDiagonal' (fun i ↦ (B i)ᴴ *
B i)` holds if and only if `∀ i j, i ≠ j → (B i)ᴴ * B j = 0`. -/
theorem conjTranspose_sigmaFromCols_mul_eq_blockDiagonal'_iff
    {ι m R : Type*} {g : ι → Type*} [Semiring R] [StarRing R] [DecidableEq ι] [Fintype m]
    (B : ∀ i, Matrix m (g i) R) :
    (sigmaFromCols B)ᴴ * sigmaFromCols B = blockDiagonal' (fun i ↦ (B i)ᴴ * B i) ↔
      ∀ i j, i ≠ j → (B i)ᴴ * B j = 0 := by
  have hB : sigmaFromCols B = (sigmaFromRows fun i ↦ (B i)ᴴ)ᴴ := by ext r ⟨i, c⟩; simp
  rw [conjTranspose_sigmaFromCols]
  nth_rw 1 [hB]
  simpa only [conjTranspose_conjTranspose] using
    sigmaFromRows_mul_conjTranspose_eq_blockDiagonal'_iff (fun i ↦ (B i)ᴴ)

section StarOrderedField

variable {ι m n R : Type*} {h g : ι → Type*}
  [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- Dual normal-equation pseudoinverse identity `Aᴴ * (A * Aᴴ).pinv = A.pinv` over a star-ordered
field. -/
theorem conjTranspose_mul_pinv_mul_conjTranspose [Fintype m] [Fintype n] (A : Matrix m n R) :
    Aᴴ * (A * Aᴴ).pinv = A.pinv := by
  have h := congrArg conjTranspose (pinv_conjTranspose_mul_self_mul_conjTranspose Aᴴ)
  have hH : ((A * Aᴴ).pinv)ᴴ = (A * Aᴴ).pinv := by
    rw [← pinv_conjTranspose, (isHermitian_mul_conjTranspose_self A).eq]
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, pinv_conjTranspose, hH] using h

/-- **Multi-block row-orthogonal Moore–Penrose pseudoinverse**: if `C i * (C j)ᴴ = 0` for all
`i ≠ j`, then `(sigmaFromRows C).pinv = sigmaFromCols (fun j ↦ (C j).pinv)` and
`(sigmaFromRows C)ᴴ * blockDiagonal' (fun j ↦ (C j * (C j)ᴴ).pinv) = (sigmaFromRows C).pinv`. -/
theorem pinv_sigmaFromRows_of_ortho [Fintype ι] [DecidableEq ι] [∀ j, Fintype (h j)] [Fintype n]
    {C : ∀ j, Matrix (h j) n R} (hortho : ∀ i j, i ≠ j → C i * (C j)ᴴ = 0) :
    (sigmaFromRows C).pinv = sigmaFromCols (fun j ↦ (C j).pinv) ∧
      (sigmaFromRows C)ᴴ * blockDiagonal' (fun j ↦ (C j * (C j)ᴴ).pinv) =
        (sigmaFromRows C).pinv := by
  have hGram : sigmaFromRows C * (sigmaFromRows C)ᴴ = blockDiagonal' (fun j ↦ C j * (C j)ᴴ) :=
    (sigmaFromRows_mul_conjTranspose_eq_blockDiagonal'_iff C).mpr hortho
  have hFactor :
      (sigmaFromRows C)ᴴ * blockDiagonal' (fun j ↦ (C j * (C j)ᴴ).pinv) =
        (sigmaFromRows C).pinv := by
    rw [← pinv_blockDiagonal' (fun j ↦ C j * (C j)ᴴ), ← hGram,
      conjTranspose_mul_pinv_mul_conjTranspose]
  have hBlocks :
      (sigmaFromRows C)ᴴ * blockDiagonal' (fun j ↦ (C j * (C j)ᴴ).pinv) =
        sigmaFromCols (fun j ↦ (C j).pinv) := by
    rw [conjTranspose_sigmaFromRows, sigmaFromCols_mul_blockDiagonal']
    exact congrArg sigmaFromCols (funext fun j ↦ conjTranspose_mul_pinv_mul_conjTranspose (C j))
  exact ⟨hFactor.symm.trans hBlocks, hFactor⟩

/-- **Multi-block column-orthogonal Moore–Penrose pseudoinverse**: if `(B i)ᴴ * B j = 0` for all
`i ≠ j`, then `(sigmaFromCols B).pinv = sigmaFromRows (fun i ↦ (B i).pinv)` and
`blockDiagonal' (fun i ↦ ((B i)ᴴ * B i).pinv) * (sigmaFromCols B)ᴴ = (sigmaFromCols B).pinv`. -/
theorem pinv_sigmaFromCols_of_ortho [Fintype ι] [DecidableEq ι] [Fintype m] [∀ i, Fintype (g i)]
    {B : ∀ i, Matrix m (g i) R} (hortho : ∀ i j, i ≠ j → (B i)ᴴ * B j = 0) :
    (sigmaFromCols B).pinv = sigmaFromRows (fun i ↦ (B i).pinv) ∧
      blockDiagonal' (fun i ↦ ((B i)ᴴ * B i).pinv) * (sigmaFromCols B)ᴴ =
        (sigmaFromCols B).pinv := by
  have hGram : (sigmaFromCols B)ᴴ * sigmaFromCols B = blockDiagonal' (fun i ↦ (B i)ᴴ * B i) :=
    (conjTranspose_sigmaFromCols_mul_eq_blockDiagonal'_iff B).mpr hortho
  have hFactor :
      blockDiagonal' (fun i ↦ ((B i)ᴴ * B i).pinv) * (sigmaFromCols B)ᴴ =
        (sigmaFromCols B).pinv := by
    rw [← pinv_blockDiagonal' (fun i ↦ (B i)ᴴ * B i), ← hGram,
      pinv_conjTranspose_mul_self_mul_conjTranspose]
  have hBlocks :
      blockDiagonal' (fun i ↦ ((B i)ᴴ * B i).pinv) * (sigmaFromCols B)ᴴ =
        sigmaFromRows (fun i ↦ (B i).pinv) := by
    rw [conjTranspose_sigmaFromCols, blockDiagonal'_mul_sigmaFromRows]
    exact congrArg sigmaFromRows
      (funext fun i ↦ pinv_conjTranspose_mul_self_mul_conjTranspose (B i))
  exact ⟨hFactor.symm.trans hBlocks, hFactor⟩

end StarOrderedField

end SigmaPartitionedOrthoPinv

/-! ### 3. Baksalary–Baksalary two-block partitioned pseudoinverse theorem -/

section OrthoSymmAndRangeKer

/-- Symmetry of row-block orthogonality: `R₁ * R₂ᴴ = 0 ↔ R₂ * R₁ᴴ = 0`. -/
theorem mul_conjTranspose_eq_zero_comm {R m₁ m₂ n : Type*} [Semiring R] [StarRing R] [Fintype n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    R₁ * R₂ᴴ = 0 ↔ R₂ * R₁ᴴ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg conjTranspose h

/-- Symmetry of column-block orthogonality: `B₁ᴴ * B₂ = 0 ↔ B₂ᴴ * B₁ = 0`. -/
theorem conjTranspose_mul_eq_zero_comm {R m g₁ g₂ : Type*} [Semiring R] [StarRing R] [Fintype m]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    B₁ᴴ * B₂ = 0 ↔ B₂ᴴ * B₁ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg conjTranspose h

/-- Coordinate range-kernel characterization of cross-block row orthogonality:
`LinearMap.range R₂ᴴ.mulVecLin ≤ LinearMap.ker R₁.mulVecLin ↔ R₁ * R₂ᴴ = 0`. -/
theorem range_conjTranspose_mulVecLin_le_ker_iff {R m₁ m₂ n : Type*}
    [CommSemiring R] [StarRing R] [Fintype m₂] [Fintype n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    LinearMap.range R₂ᴴ.mulVecLin ≤ LinearMap.ker R₁.mulVecLin ↔ R₁ * R₂ᴴ = 0 := by
  refine ⟨fun hle ↦ ?_, fun hzero ↦ ?_⟩
  · refine Matrix.mulVecLin_injective (LinearMap.ext fun y ↦ ?_)
    have hy : R₂ᴴ *ᵥ y ∈ LinearMap.range R₂ᴴ.mulVecLin := ⟨y, rfl⟩
    have hker := hle hy
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec] at hker
    simpa only [mulVecLin_apply, zero_mulVec] using hker
  · rintro _ ⟨y, rfl⟩
    simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hzero, zero_mulVec]

/-- Coordinate range-kernel characterization of cross-block column orthogonality:
`LinearMap.range B₂.mulVecLin ≤ LinearMap.ker B₁ᴴ.mulVecLin ↔ B₁ᴴ * B₂ = 0`. -/
theorem range_mulVecLin_le_ker_conjTranspose_iff {R m g₁ g₂ : Type*}
    [CommSemiring R] [StarRing R] [Fintype m] [Fintype g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    LinearMap.range B₂.mulVecLin ≤ LinearMap.ker B₁ᴴ.mulVecLin ↔ B₁ᴴ * B₂ = 0 := by
  simpa only [conjTranspose_conjTranspose] using
    range_conjTranspose_mulVecLin_le_ker_iff B₁ᴴ B₂ᴴ

end OrthoSymmAndRangeKer

section BaksalaryTwoBlockField

variable {R m₁ m₂ m g₁ g₂ n : Type*}
  [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- Over a star-ordered field, `A.pinv * A * Aᴴ = Aᴴ` for every rectangular matrix `A`. -/
@[simp, grind =] theorem pinv_mul_self_mul_conjTranspose [Fintype m] [Fintype n]
    (A : Matrix m n R) :
    A.pinv * A * Aᴴ = Aᴴ := by
  calc A.pinv * A * Aᴴ
      = (A.pinv * A)ᴴ * Aᴴ := by rw [(isHermitian_pinv_mul A).eq]
    _ = (A * (A.pinv * A))ᴴ := (conjTranspose_mul A (A.pinv * A)).symm
    _ = (A * A.pinv * A)ᴴ := by rw [← Matrix.mul_assoc]
    _ = Aᴴ := by rw [mul_pinv_mul_self]

private lemma mul_pinv_eq_zero_of_ortho [Fintype m₂] [Fintype n]
    {R₁ : Matrix m₁ n R} {R₂ : Matrix m₂ n R} (h : R₁ * R₂ᴴ = 0) :
    R₁ * R₂.pinv = 0 := by
  rw [← conjTranspose_mul_pinv_mul_conjTranspose R₂, ← Matrix.mul_assoc, h, Matrix.zero_mul]

/-- **Baksalary–Baksalary inner-inverse criterion (row-partitioned)**:
`fromCols R₁.pinv R₂.pinv` is an inner `{1}`-inverse of `fromRows R₁ R₂` if and only if
`R₁ * R₂ᴴ = 0`. -/
theorem isInnerInverse_fromRows_fromCols_pinv_iff [Fintype m₁] [Fintype m₂] [Fintype n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    IsInnerInverse (fromRows R₁ R₂) (fromCols R₁.pinv R₂.pinv) ↔ R₁ * R₂ᴴ = 0 := by
  refine ⟨fun h ↦ ?_, fun hortho ↦ ?_⟩
  · rw [isInnerInverse_iff, Matrix.mul_assoc, fromCols_mul_fromRows, fromRows_mul,
      fromRows_ext_iff] at h
    have h₁ := h.1
    rw [Matrix.mul_add, ← Matrix.mul_assoc R₁ R₁.pinv R₁, mul_pinv_mul_self, add_eq_left] at h₁
    have hmul := congrArg (· * R₂ᴴ) h₁
    simpa only [Matrix.zero_mul, Matrix.mul_assoc R₁ (R₂.pinv * R₂) R₂ᴴ,
      Matrix.mul_assoc R₁ R₂.pinv (R₂ * R₂ᴴ), ← Matrix.mul_assoc R₂.pinv R₂ R₂ᴴ,
      pinv_mul_self_mul_conjTranspose] using hmul
  · have h₂₁ : R₂ * R₁ᴴ = 0 := (mul_conjTranspose_eq_zero_comm R₁ R₂).mp hortho
    rw [isInnerInverse_iff, Matrix.mul_assoc, fromCols_mul_fromRows, fromRows_mul,
      Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc R₁ R₁.pinv R₁,
      ← Matrix.mul_assoc R₁ R₂.pinv R₂, ← Matrix.mul_assoc R₂ R₁.pinv R₁,
      ← Matrix.mul_assoc R₂ R₂.pinv R₂, mul_pinv_eq_zero_of_ortho hortho,
      mul_pinv_eq_zero_of_ortho h₂₁, Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add,
      mul_pinv_mul_self, mul_pinv_mul_self]

/-- **Baksalary–Baksalary two-block row-partitioned Moore–Penrose characterization**:
`(fromRows R₁ R₂).pinv = fromCols R₁.pinv R₂.pinv ↔ R₁ * R₂ᴴ = 0`. -/
theorem pinv_fromRows_eq_fromCols_iff [Fintype m₁] [Fintype m₂] [Fintype n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    (fromRows R₁ R₂).pinv = fromCols R₁.pinv R₂.pinv ↔ R₁ * R₂ᴴ = 0 := by
  refine ⟨fun h ↦ (isInnerInverse_fromRows_fromCols_pinv_iff R₁ R₂).mp ?_, fun hortho ↦ ?_⟩
  · rw [← h]
    exact (isMoorePenroseInverse_pinv (fromRows R₁ R₂)).isInnerInverse
  · have h₂₁ : R₂ * R₁ᴴ = 0 := (mul_conjTranspose_eq_zero_comm R₁ R₂).mp hortho
    have hRS : fromRows R₁ R₂ * fromCols R₁.pinv R₂.pinv =
        fromBlocks (R₁ * R₁.pinv) 0 0 (R₂ * R₂.pinv) := by
      rw [fromRows_mul_fromCols, mul_pinv_eq_zero_of_ortho hortho, mul_pinv_eq_zero_of_ortho h₂₁]
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · exact (isInnerInverse_fromRows_fromCols_pinv_iff R₁ R₂).mpr hortho
    · rw [Matrix.mul_assoc, hRS, fromCols_mul_fromBlocks]
      simp only [Matrix.mul_zero, add_zero, zero_add, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
    · rw [hRS]
      exact IsHermitian.fromBlocks (isHermitian_mul_pinv R₁) (by simp) (isHermitian_mul_pinv R₂)
    · rw [fromCols_mul_fromRows]
      exact (isHermitian_pinv_mul R₁).add (isHermitian_pinv_mul R₂)

/-- Symmetric form `fromCols R₁.pinv R₂.pinv = (fromRows R₁ R₂).pinv ↔ R₁ * R₂ᴴ = 0`. -/
theorem fromCols_pinv_eq_pinv_fromRows_iff [Fintype m₁] [Fintype m₂] [Fintype n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    fromCols R₁.pinv R₂.pinv = (fromRows R₁ R₂).pinv ↔ R₁ * R₂ᴴ = 0 := by
  rw [eq_comm, pinv_fromRows_eq_fromCols_iff]

/-- `(fromRows R₁ R₂).pinv = fromCols R₁.pinv R₂.pinv` holds if and only if
`fromCols R₁.pinv R₂.pinv` is an inner `{1}`-inverse of `fromRows R₁ R₂`. -/
theorem pinv_fromRows_eq_fromCols_iff_isInnerInverse [Fintype m₁] [Fintype m₂] [Fintype n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    (fromRows R₁ R₂).pinv = fromCols R₁.pinv R₂.pinv ↔
      IsInnerInverse (fromRows R₁ R₂) (fromCols R₁.pinv R₂.pinv) := by
  rw [pinv_fromRows_eq_fromCols_iff, isInnerInverse_fromRows_fromCols_pinv_iff]

/-- **Dual Baksalary–Baksalary two-block column-partitioned Moore–Penrose characterization**:
`(fromCols B₁ B₂).pinv = fromRows B₁.pinv B₂.pinv ↔ B₁ᴴ * B₂ = 0`. -/
theorem pinv_fromCols_eq_fromRows_iff [Fintype m] [Fintype g₁] [Fintype g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    (fromCols B₁ B₂).pinv = fromRows B₁.pinv B₂.pinv ↔ B₁ᴴ * B₂ = 0 := by
  have h := pinv_fromRows_eq_fromCols_iff B₁ᴴ B₂ᴴ
  rw [conjTranspose_conjTranspose, ← conjTranspose_fromCols_eq_fromRows_conjTranspose,
    pinv_conjTranspose, pinv_conjTranspose, pinv_conjTranspose,
    ← conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_inj] at h
  exact h

/-- Symmetric form `fromRows B₁.pinv B₂.pinv = (fromCols B₁ B₂).pinv ↔ B₁ᴴ * B₂ = 0`. -/
theorem fromRows_pinv_eq_pinv_fromCols_iff [Fintype m] [Fintype g₁] [Fintype g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    fromRows B₁.pinv B₂.pinv = (fromCols B₁ B₂).pinv ↔ B₁ᴴ * B₂ = 0 := by
  rw [eq_comm, pinv_fromCols_eq_fromRows_iff]

/-- **Dual Baksalary–Baksalary inner-inverse criterion (column-partitioned)**:
`IsInnerInverse (fromCols B₁ B₂) (fromRows B₁.pinv B₂.pinv) ↔ B₁ᴴ * B₂ = 0`. -/
theorem isInnerInverse_fromCols_fromRows_pinv_iff [Fintype m] [Fintype g₁] [Fintype g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    IsInnerInverse (fromCols B₁ B₂) (fromRows B₁.pinv B₂.pinv) ↔ B₁ᴴ * B₂ = 0 := by
  rw [← isInnerInverse_conjTranspose_iff, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, ← pinv_conjTranspose, ← pinv_conjTranspose,
    isInnerInverse_fromRows_fromCols_pinv_iff, conjTranspose_conjTranspose]

/-- `(fromCols B₁ B₂).pinv = fromRows B₁.pinv B₂.pinv` holds if and only if
`fromRows B₁.pinv B₂.pinv` is an inner `{1}`-inverse of `fromCols B₁ B₂`. -/
theorem pinv_fromCols_eq_fromRows_iff_isInnerInverse [Fintype m] [Fintype g₁] [Fintype g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    (fromCols B₁ B₂).pinv = fromRows B₁.pinv B₂.pinv ↔
      IsInnerInverse (fromCols B₁ B₂) (fromRows B₁.pinv B₂.pinv) := by
  rw [pinv_fromCols_eq_fromRows_iff, isInnerInverse_fromCols_fromRows_pinv_iff]

end BaksalaryTwoBlockField

section BaksalaryTwoBlockEuclidean

variable {𝕜 m₁ m₂ m g₁ g₂ n : Type*} [RCLike 𝕜]

/-- Over `[RCLike 𝕜]`, `LinearMap.range R₂ᴴ.toEuclideanLin ≤ LinearMap.ker R₁.toEuclideanLin`
holds if and only if `R₁ * R₂ᴴ = 0`. -/
theorem range_conjTranspose_toEuclideanLin_le_ker_iff
    [Fintype m₂] [Fintype n] [DecidableEq m₂] [DecidableEq n]
    (R₁ : Matrix m₁ n 𝕜) (R₂ : Matrix m₂ n 𝕜) :
    LinearMap.range R₂ᴴ.toEuclideanLin ≤ LinearMap.ker R₁.toEuclideanLin ↔ R₁ * R₂ᴴ = 0 := by
  rw [← range_conjTranspose_mulVecLin_le_ker_iff]
  constructor
  · intro hle x hx
    rcases hx with ⟨y, rfl⟩
    have hy : R₂ᴴ.toEuclideanLin (WithLp.toLp 2 y) ∈ LinearMap.range R₂ᴴ.toEuclideanLin :=
      ⟨WithLp.toLp 2 y, rfl⟩
    have hker := hle hy
    rw [LinearMap.mem_ker, toEuclideanLin, toLpLin_apply, toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.toLp_eq_zero] at hker
    simpa only [LinearMap.mem_ker, mulVecLin_apply] using hker
  · intro hle x hx
    rcases hx with ⟨y, rfl⟩
    have hy : R₂ᴴ *ᵥ y.ofLp ∈ LinearMap.range R₂ᴴ.mulVecLin := ⟨y.ofLp, rfl⟩
    have hker := hle hy
    rw [LinearMap.mem_ker, mulVecLin_apply] at hker
    simp only [LinearMap.mem_ker, toEuclideanLin, toLpLin_apply, WithLp.toLp_eq_zero, hker]

/-- Over `[RCLike 𝕜]`, `(LinearMap.ker R₂.toEuclideanLin)ᗮ ≤ LinearMap.ker R₁.toEuclideanLin`
holds if and only if `R₁ * R₂ᴴ = 0`. -/
theorem orthogonal_ker_toEuclideanLin_le_ker_iff [Finite m₂] [Fintype n] [DecidableEq n]
    (R₁ : Matrix m₁ n 𝕜) (R₂ : Matrix m₂ n 𝕜) :
    (LinearMap.ker R₂.toEuclideanLin)ᗮ ≤ LinearMap.ker R₁.toEuclideanLin ↔ R₁ * R₂ᴴ = 0 := by
  classical
  have := Fintype.ofFinite m₂
  rw [LinearMap.orthogonal_ker, ← toEuclideanLin_conjTranspose_eq_adjoint,
    range_conjTranspose_toEuclideanLin_le_ker_iff]

/-- **Full Baksalary–Baksalary `TFAE` characterization for two-block row-partitioned matrices**
over `[RCLike 𝕜]`. -/
theorem pinv_fromRows_eq_fromCols_tfae
    [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n]
    (R₁ : Matrix m₁ n 𝕜) (R₂ : Matrix m₂ n 𝕜) :
    List.TFAE
      [(fromRows R₁ R₂).pinv = fromCols R₁.pinv R₂.pinv,
       IsInnerInverse (fromRows R₁ R₂) (fromCols R₁.pinv R₂.pinv),
       R₁ * R₂ᴴ = 0, R₂ * R₁ᴴ = 0,
       LinearMap.range R₂ᴴ.mulVecLin ≤ LinearMap.ker R₁.mulVecLin,
       LinearMap.range R₁ᴴ.mulVecLin ≤ LinearMap.ker R₂.mulVecLin,
       (LinearMap.ker R₂.toEuclideanLin)ᗮ ≤ LinearMap.ker R₁.toEuclideanLin,
       LinearMap.range R₂ᴴ.toEuclideanLin ≤ LinearMap.ker R₁.toEuclideanLin,
       (LinearMap.ker R₁.toEuclideanLin)ᗮ ≤ LinearMap.ker R₂.toEuclideanLin,
       LinearMap.range R₁ᴴ.toEuclideanLin ≤ LinearMap.ker R₂.toEuclideanLin] := by
  refine List.tfae_of_forall (b := (R₁ * R₂ᴴ = 0)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pinv_fromRows_eq_fromCols_iff R₁ R₂
  · exact isInnerInverse_fromRows_fromCols_pinv_iff R₁ R₂
  · exact Iff.rfl
  · exact (mul_conjTranspose_eq_zero_comm R₁ R₂).symm
  · exact range_conjTranspose_mulVecLin_le_ker_iff R₁ R₂
  · exact (range_conjTranspose_mulVecLin_le_ker_iff R₂ R₁).trans
      (mul_conjTranspose_eq_zero_comm R₁ R₂).symm
  · exact orthogonal_ker_toEuclideanLin_le_ker_iff R₁ R₂
  · exact range_conjTranspose_toEuclideanLin_le_ker_iff R₁ R₂
  · exact (orthogonal_ker_toEuclideanLin_le_ker_iff R₂ R₁).trans
      (mul_conjTranspose_eq_zero_comm R₁ R₂).symm
  · exact (range_conjTranspose_toEuclideanLin_le_ker_iff R₂ R₁).trans
      (mul_conjTranspose_eq_zero_comm R₁ R₂).symm

/-- Over `[RCLike 𝕜]`, `LinearMap.range B₂.toEuclideanLin ≤ LinearMap.ker B₁ᴴ.toEuclideanLin`
holds if and only if `B₁ᴴ * B₂ = 0`. -/
theorem range_toEuclideanLin_le_ker_conjTranspose_iff
    [Fintype m] [Fintype g₂] [DecidableEq m] [DecidableEq g₂]
    (B₁ : Matrix m g₁ 𝕜) (B₂ : Matrix m g₂ 𝕜) :
    LinearMap.range B₂.toEuclideanLin ≤ LinearMap.ker B₁ᴴ.toEuclideanLin ↔ B₁ᴴ * B₂ = 0 := by
  simpa only [conjTranspose_conjTranspose] using
    range_conjTranspose_toEuclideanLin_le_ker_iff B₁ᴴ B₂ᴴ

/-- Over `[RCLike 𝕜]`, `(LinearMap.ker B₂ᴴ.toEuclideanLin)ᗮ ≤ LinearMap.ker B₁ᴴ.toEuclideanLin`
holds if and only if `B₁ᴴ * B₂ = 0`. -/
theorem orthogonal_ker_conjTranspose_toEuclideanLin_le_ker_conjTranspose_iff
    [Fintype m] [Finite g₂] [DecidableEq m] (B₁ : Matrix m g₁ 𝕜) (B₂ : Matrix m g₂ 𝕜) :
    (LinearMap.ker B₂ᴴ.toEuclideanLin)ᗮ ≤ LinearMap.ker B₁ᴴ.toEuclideanLin ↔ B₁ᴴ * B₂ = 0 := by
  simpa only [conjTranspose_conjTranspose] using
    orthogonal_ker_toEuclideanLin_le_ker_iff B₁ᴴ B₂ᴴ

/-- **Full dual Baksalary–Baksalary `TFAE` characterization for two-block column-partitioned
matrices** over `[RCLike 𝕜]`. -/
theorem pinv_fromCols_eq_fromRows_tfae
    [Fintype m] [Fintype g₁] [Fintype g₂] [DecidableEq m] [DecidableEq g₁] [DecidableEq g₂]
    (B₁ : Matrix m g₁ 𝕜) (B₂ : Matrix m g₂ 𝕜) :
    List.TFAE
      [(fromCols B₁ B₂).pinv = fromRows B₁.pinv B₂.pinv,
       IsInnerInverse (fromCols B₁ B₂) (fromRows B₁.pinv B₂.pinv),
       B₁ᴴ * B₂ = 0, B₂ᴴ * B₁ = 0,
       LinearMap.range B₂.mulVecLin ≤ LinearMap.ker B₁ᴴ.mulVecLin,
       LinearMap.range B₁.mulVecLin ≤ LinearMap.ker B₂ᴴ.mulVecLin,
       (LinearMap.ker B₂ᴴ.toEuclideanLin)ᗮ ≤ LinearMap.ker B₁ᴴ.toEuclideanLin,
       LinearMap.range B₂.toEuclideanLin ≤ LinearMap.ker B₁ᴴ.toEuclideanLin,
       (LinearMap.ker B₁ᴴ.toEuclideanLin)ᗮ ≤ LinearMap.ker B₂ᴴ.toEuclideanLin,
       LinearMap.range B₁.toEuclideanLin ≤ LinearMap.ker B₂ᴴ.toEuclideanLin] := by
  refine List.tfae_of_forall (b := (B₁ᴴ * B₂ = 0)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pinv_fromCols_eq_fromRows_iff B₁ B₂
  · exact isInnerInverse_fromCols_fromRows_pinv_iff B₁ B₂
  · exact Iff.rfl
  · exact (conjTranspose_mul_eq_zero_comm B₁ B₂).symm
  · exact range_mulVecLin_le_ker_conjTranspose_iff B₁ B₂
  · exact (range_mulVecLin_le_ker_conjTranspose_iff B₂ B₁).trans
      (conjTranspose_mul_eq_zero_comm B₁ B₂).symm
  · exact orthogonal_ker_conjTranspose_toEuclideanLin_le_ker_conjTranspose_iff B₁ B₂
  · exact range_toEuclideanLin_le_ker_conjTranspose_iff B₁ B₂
  · exact (orthogonal_ker_conjTranspose_toEuclideanLin_le_ker_conjTranspose_iff B₂ B₁).trans
      (conjTranspose_mul_eq_zero_comm B₁ B₂).symm
  · exact (range_toEuclideanLin_le_ker_conjTranspose_iff B₂ B₁).trans
      (conjTranspose_mul_eq_zero_comm B₁ B₂).symm

end BaksalaryTwoBlockEuclidean

/-! ### 4. Elementary `2 × 2` block row and column orthogonalization shears -/

section OrthoShears

variable {R m₁ m₂ m g₁ g₂ n : Type*}
  [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- Elementary `2 × 2` block lower-unitriangular row orthogonalization shear
`fromBlocks 1 0 (-R₂ * R₁.pinv) 1`. -/
noncomputable def rowOrthoShear [Fintype m₁] [DecidableEq m₁] [DecidableEq m₂] [Fintype n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R :=
  fromBlocks 1 0 (-R₂ * R₁.pinv) 1

/-- Definitional expansion of `Matrix.rowOrthoShear`. -/
theorem rowOrthoShear_def [Fintype m₁] [DecidableEq m₁] [DecidableEq m₂] [Fintype n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    rowOrthoShear R₁ R₂ = fromBlocks 1 0 (-R₂ * R₁.pinv) 1 := rfl

/-- Explicit two-sided inverse `fromBlocks 1 0 (R₂ * R₁.pinv) 1` of `Matrix.rowOrthoShear`. -/
noncomputable def rowOrthoShearInv [Fintype m₁] [DecidableEq m₁] [DecidableEq m₂] [Fintype n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R :=
  fromBlocks 1 0 (R₂ * R₁.pinv) 1

/-- Definitional expansion of `Matrix.rowOrthoShearInv`. -/
theorem rowOrthoShearInv_def [Fintype m₁] [DecidableEq m₁] [DecidableEq m₂] [Fintype n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    rowOrthoShearInv R₁ R₂ = fromBlocks 1 0 (R₂ * R₁.pinv) 1 := rfl

/-- Right-inverse identity `rowOrthoShear R₁ R₂ * rowOrthoShearInv R₁ R₂ = 1`. -/
@[simp, grind =] theorem rowOrthoShear_mul_rowOrthoShearInv
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂] [Fintype n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    rowOrthoShear R₁ R₂ * rowOrthoShearInv R₁ R₂ = 1 := by
  rw [rowOrthoShear_def, rowOrthoShearInv_def, fromBlocks_multiply]
  simp [Matrix.neg_mul, ← fromBlocks_one]

/-- Left-inverse identity `rowOrthoShearInv R₁ R₂ * rowOrthoShear R₁ R₂ = 1`. -/
@[simp, grind =] theorem rowOrthoShearInv_mul_rowOrthoShear
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂] [Fintype n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    rowOrthoShearInv R₁ R₂ * rowOrthoShear R₁ R₂ = 1 := by
  rw [rowOrthoShear_def, rowOrthoShearInv_def, fromBlocks_multiply]
  simp [Matrix.neg_mul, ← fromBlocks_one]

/-- `rowOrthoShear R₁ R₂` is a unit in `Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R`. -/
theorem isUnit_rowOrthoShear
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂] [Fintype n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    IsUnit (rowOrthoShear R₁ R₂) :=
  ⟨⟨rowOrthoShear R₁ R₂, rowOrthoShearInv R₁ R₂,
    rowOrthoShear_mul_rowOrthoShearInv R₁ R₂, rowOrthoShearInv_mul_rowOrthoShear R₁ R₂⟩, rfl⟩

/-- Explicit nonsingular inverse formula `(rowOrthoShear R₁ R₂)⁻¹ = rowOrthoShearInv R₁ R₂`. -/
@[simp, grind =] theorem inv_rowOrthoShear
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂] [Fintype n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    (rowOrthoShear R₁ R₂)⁻¹ = rowOrthoShearInv R₁ R₂ :=
  inv_eq_right_inv (rowOrthoShear_mul_rowOrthoShearInv R₁ R₂)

/-- Left-multiplying `fromRows R₁ R₂` by `rowOrthoShear R₁ R₂` replaces `R₂` by
`R₂ * (1 - R₁.pinv * R₁)`. -/
@[simp] theorem rowOrthoShear_mul_fromRows
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂] [Fintype n] [DecidableEq n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    rowOrthoShear R₁ R₂ * fromRows R₁ R₂ = fromRows R₁ (R₂ * (1 - R₁.pinv * R₁)) := by
  rw [rowOrthoShear_def, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
    Matrix.one_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc R₂ R₁.pinv R₁,
    Matrix.mul_sub, Matrix.mul_one, neg_add_eq_sub]

/-- Cross-block row orthogonality `(R₂ * (1 - R₁.pinv * R₁)) * R₁ᴴ = 0`. -/
@[simp, grind =] theorem mul_one_sub_pinv_mul_mul_conjTranspose
    [Fintype m₁] [Fintype n] [DecidableEq n] (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    (R₂ * (1 - R₁.pinv * R₁)) * R₁ᴴ = 0 := by
  rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, pinv_mul_self_mul_conjTranspose, sub_self,
    Matrix.mul_zero]

/-- Pseudoinverse annihilation `(R₂ * (1 - R₁.pinv * R₁)) * R₁.pinv = 0`. -/
@[simp, grind =] theorem mul_one_sub_pinv_mul_mul_pinv
    [Fintype m₁] [Fintype n] [DecidableEq n] (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    (R₂ * (1 - R₁.pinv * R₁)) * R₁.pinv = 0 := by
  rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, pinv_mul_self_mul_pinv, sub_self,
    Matrix.mul_zero]

/-- **Moore–Penrose pseudoinverse of the row-sheared two-block matrix**:
`(rowOrthoShear R₁ R₂ * fromRows R₁ R₂).pinv = fromCols R₁.pinv (R₂ * (1 - R₁.pinv * R₁)).pinv`. -/
theorem pinv_rowOrthoShear_mul_fromRows
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂] [Fintype n] [DecidableEq n]
    (R₁ : Matrix m₁ n R) (R₂ : Matrix m₂ n R) :
    (rowOrthoShear R₁ R₂ * fromRows R₁ R₂).pinv =
      fromCols R₁.pinv (R₂ * (1 - R₁.pinv * R₁)).pinv := by
  rw [rowOrthoShear_mul_fromRows, pinv_fromRows_eq_fromCols_iff, mul_conjTranspose_eq_zero_comm]
  exact mul_one_sub_pinv_mul_mul_conjTranspose R₁ R₂

/-- Dual elementary `2 × 2` block upper-unitriangular column orthogonalization shear
`fromBlocks 1 (-B₁.pinv * B₂) 0 1`. -/
noncomputable def colOrthoShear [Fintype m] [Fintype g₁] [DecidableEq g₁] [DecidableEq g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) : Matrix (g₁ ⊕ g₂) (g₁ ⊕ g₂) R :=
  fromBlocks 1 (-B₁.pinv * B₂) 0 1

/-- Definitional expansion of `Matrix.colOrthoShear`. -/
theorem colOrthoShear_def [Fintype m] [Fintype g₁] [DecidableEq g₁] [DecidableEq g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    colOrthoShear B₁ B₂ = fromBlocks 1 (-B₁.pinv * B₂) 0 1 := rfl

/-- Explicit two-sided inverse `fromBlocks 1 (B₁.pinv * B₂) 0 1` of `Matrix.colOrthoShear`. -/
noncomputable def colOrthoShearInv [Fintype m] [Fintype g₁] [DecidableEq g₁] [DecidableEq g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) : Matrix (g₁ ⊕ g₂) (g₁ ⊕ g₂) R :=
  fromBlocks 1 (B₁.pinv * B₂) 0 1

/-- Definitional expansion of `Matrix.colOrthoShearInv`. -/
theorem colOrthoShearInv_def [Fintype m] [Fintype g₁] [DecidableEq g₁] [DecidableEq g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    colOrthoShearInv B₁ B₂ = fromBlocks 1 (B₁.pinv * B₂) 0 1 := rfl

/-- Right-inverse identity `colOrthoShear B₁ B₂ * colOrthoShearInv B₁ B₂ = 1`. -/
@[simp, grind =] theorem colOrthoShear_mul_colOrthoShearInv
    [Fintype m] [Fintype g₁] [Fintype g₂] [DecidableEq g₁] [DecidableEq g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    colOrthoShear B₁ B₂ * colOrthoShearInv B₁ B₂ = 1 := by
  rw [colOrthoShear_def, colOrthoShearInv_def, fromBlocks_multiply]
  simp [Matrix.neg_mul, ← fromBlocks_one]

/-- Left-inverse identity `colOrthoShearInv B₁ B₂ * colOrthoShear B₁ B₂ = 1`. -/
@[simp, grind =] theorem colOrthoShearInv_mul_colOrthoShear
    [Fintype m] [Fintype g₁] [Fintype g₂] [DecidableEq g₁] [DecidableEq g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    colOrthoShearInv B₁ B₂ * colOrthoShear B₁ B₂ = 1 := by
  rw [colOrthoShear_def, colOrthoShearInv_def, fromBlocks_multiply]
  simp [Matrix.neg_mul, ← fromBlocks_one]

/-- `colOrthoShear B₁ B₂` is a unit in `Matrix (g₁ ⊕ g₂) (g₁ ⊕ g₂) R`. -/
theorem isUnit_colOrthoShear
    [Fintype m] [Fintype g₁] [Fintype g₂] [DecidableEq g₁] [DecidableEq g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    IsUnit (colOrthoShear B₁ B₂) :=
  ⟨⟨colOrthoShear B₁ B₂, colOrthoShearInv B₁ B₂,
    colOrthoShear_mul_colOrthoShearInv B₁ B₂, colOrthoShearInv_mul_colOrthoShear B₁ B₂⟩, rfl⟩

/-- Explicit nonsingular inverse formula `(colOrthoShear B₁ B₂)⁻¹ = colOrthoShearInv B₁ B₂`. -/
@[simp, grind =] theorem inv_colOrthoShear
    [Fintype m] [Fintype g₁] [Fintype g₂] [DecidableEq g₁] [DecidableEq g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    (colOrthoShear B₁ B₂)⁻¹ = colOrthoShearInv B₁ B₂ :=
  inv_eq_right_inv (colOrthoShear_mul_colOrthoShearInv B₁ B₂)

/-- Right-multiplying `fromCols B₁ B₂` by `colOrthoShear B₁ B₂` replaces `B₂` by
`(1 - B₁ * B₁.pinv) * B₂`. -/
@[simp] theorem fromCols_mul_colOrthoShear
    [Fintype m] [DecidableEq m] [Fintype g₁] [Fintype g₂] [DecidableEq g₁] [DecidableEq g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    fromCols B₁ B₂ * colOrthoShear B₁ B₂ = fromCols B₁ ((1 - B₁ * B₁.pinv) * B₂) := by
  rw [colOrthoShear_def, fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero,
    Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc B₁ B₁.pinv B₂,
    Matrix.sub_mul, Matrix.one_mul, neg_add_eq_sub]

/-- Cross-block column orthogonality `B₁ᴴ * ((1 - B₁ * B₁.pinv) * B₂) = 0`. -/
@[simp, grind =] theorem conjTranspose_mul_one_sub_mul_pinv_mul
    [Fintype m] [DecidableEq m] [Fintype g₁] (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    B₁ᴴ * ((1 - B₁ * B₁.pinv) * B₂) = 0 := by
  have hB : B₁ᴴ * (B₁ * B₁.pinv) = B₁ᴴ := by
    rw [← Matrix.mul_assoc, conjTranspose_mul_self_mul_pinv]
  rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hB, sub_self, Matrix.zero_mul]

/-- Pseudoinverse annihilation `B₁.pinv * ((1 - B₁ * B₁.pinv) * B₂) = 0`. -/
@[simp, grind =] theorem pinv_mul_one_sub_mul_pinv_mul
    [Fintype m] [DecidableEq m] [Fintype g₁] (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    B₁.pinv * ((1 - B₁ * B₁.pinv) * B₂) = 0 := by
  rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc B₁.pinv B₁ B₁.pinv,
    pinv_mul_self_mul_pinv, sub_self, Matrix.zero_mul]

/-- **Moore–Penrose pseudoinverse of the column-sheared two-block matrix**:
`(fromCols B₁ B₂ * colOrthoShear B₁ B₂).pinv = fromRows B₁.pinv ((1 - B₁ * B₁.pinv) * B₂).pinv`. -/
theorem pinv_fromCols_mul_colOrthoShear
    [Fintype m] [DecidableEq m] [Fintype g₁] [Fintype g₂] [DecidableEq g₁] [DecidableEq g₂]
    (B₁ : Matrix m g₁ R) (B₂ : Matrix m g₂ R) :
    (fromCols B₁ B₂ * colOrthoShear B₁ B₂).pinv =
      fromRows B₁.pinv ((1 - B₁ * B₁.pinv) * B₂).pinv := by
  rw [fromCols_mul_colOrthoShear, pinv_fromCols_eq_fromRows_iff]
  exact conjTranspose_mul_one_sub_mul_pinv_mul B₁ B₂

end OrthoShears

/-! ### 5. Concrete `Fin 2` non-orthogonal sharpness and shear-recovery witness -/

section Witnesses

/-- Over any star-ordered field `R`, the `1 × 2` blocks `R₁ = ![![1, 0]]` and `R₂ = ![![1, 1]]`
have `R₁ * R₂ᴴ ≠ 0`, `(fromRows R₁ R₂).pinv ≠ fromCols R₁.pinv R₂.pinv`, and
`¬ IsInnerInverse (fromRows R₁ R₂) (fromCols R₁.pinv R₂.pinv)`, whereas applying
`rowOrthoShear R₁ R₂` yields `R₂ * (1 - R₁.pinv * R₁) = ![![0, 1]]` and restores blockwise
pseudoinverse decoupling `(rowOrthoShear R₁ R₂ * fromRows R₁ R₂).pinv =
fromCols R₁.pinv (R₂ * (1 - R₁.pinv * R₁)).pinv`. -/
theorem pinv_fromRows_ne_fromCols_fin_two_witness
    {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] :
    let R₁ : Matrix (Fin 1) (Fin 2) R := Matrix.of ![![1, 0]]
    let R₂ : Matrix (Fin 1) (Fin 2) R := Matrix.of ![![1, 1]]
    R₁ * R₂ᴴ ≠ 0 ∧
      (fromRows R₁ R₂).pinv ≠ fromCols R₁.pinv R₂.pinv ∧
      ¬ IsInnerInverse (fromRows R₁ R₂) (fromCols R₁.pinv R₂.pinv) ∧
      R₂ * (1 - R₁.pinv * R₁) = Matrix.of ![![0, 1]] ∧
      (rowOrthoShear R₁ R₂ * fromRows R₁ R₂).pinv =
        fromCols R₁.pinv (R₂ * (1 - R₁.pinv * R₁)).pinv := by
  intro R₁ R₂
  have hne : R₁ * R₂ᴴ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [R₁, R₂, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hR₁pinv : R₁.pinv = Matrix.of ![![(1 : R)], ![0]] := by
    let G : Matrix (Fin 2) (Fin 1) R := Matrix.of ![![(1 : R)], ![0]]
    have hR₁G : R₁ * G = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [R₁, G, Matrix.mul_apply, Fin.sum_univ_two]
    have hGR₁ : G * R₁ = Matrix.of ![![(1 : R), 0], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R₁, G, Matrix.mul_apply]
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hR₁G, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hR₁G, Matrix.mul_one]
    · rw [hR₁G]; exact isHermitian_one
    · rw [hGR₁]
      refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
  have hres : R₂ * (1 - R₁.pinv * R₁) = Matrix.of ![![(0 : R), 1]] := by
    rw [hR₁pinv]
    ext i j; fin_cases i; fin_cases j <;> simp [R₁, R₂, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hne, mt (pinv_fromRows_eq_fromCols_iff R₁ R₂).mp hne,
    mt (isInnerInverse_fromRows_fromCols_pinv_iff R₁ R₂).mp hne,
    hres, pinv_rowOrthoShear_mul_fromRows R₁ R₂⟩

end Witnesses

end Matrix
