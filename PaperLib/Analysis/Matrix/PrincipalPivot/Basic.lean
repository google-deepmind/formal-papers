module

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generalized Principal Pivot Transforms, Aitken Diagonalization, and Passivity

This module develops the generalized Schur complement and generalized principal pivot transform
with respect to a potentially singular `(2,2)` block over any `RCLike` scalar field `𝕜`
($\mathbb{R}$ or $\mathbb{C}$):

1. **Core definitions & algebraic calculus**: `Matrix.schurComplement₂₂`,
   `Matrix.principalPivot`, `Matrix.blockSignature`, `Matrix.signedPrincipalPivot`, `Matrix.IsEP`,
   `Matrix.imagPart`, and `Matrix.principalPivotLift`.
2. **Projection, kernel/range, and spectral-pseudoinverse bridges**: agreement of `Matrix.pinv`
   and `Matrix.hermitianPseudoInverse` on Hermitian matrices, orthogonal projection
   identifications via `Submodule.starProjection`, algebraic kernel/range inclusion criteria,
   block adjoint dualities, projector equality under equal kernel/range, and `cplxEmbed 𝕜`.
3. **Main structural theorems**: generalized Aitken block diagonalization
   (`Matrix.genAitken_eq_fromBlocks_iff`), lifted Schur-complement realization of
   $J\,\mathrm{ppt}(A)$ (`Matrix.signedPrincipalPivot_eq_schurComplement₂₂_principalPivotLift`),
   imaginary-part congruence and passivity preservation (`0 ≤ imagPart A`), and the non-Hermitian
   difference Schur-complement identity.
4. **Non-vacuity and sharpness witnesses**: a non-Hermitian dissipative complex `Fin 1 ⊕ Fin 1`
   matrix with positive-definite imaginary part and active off-diagonal coupling, plus the
   `Fin 2` nilpotent non-EP sharpness witness.

## Main declarations

- `Matrix.pinv_neg`, `Matrix.pinv_smul`, `Matrix.pinv_real_smul`.
- `Matrix.schurComplement₂₂`, `Matrix.principalPivot`, `Matrix.blockSignature`,
  `Matrix.signedPrincipalPivot`, `Matrix.IsEP`, `Matrix.imagPart`, `Matrix.principalPivotLift`.
- `Matrix.IsHermitian.pinv_eq_hermitianPseudoInverse`,
  `Matrix.toEuclideanLin_mul_pinv_eq_starProjection`,
  `Matrix.toEuclideanLin_pinv_mul_eq_starProjection`,
  `Matrix.ker_mulVecLin_le_iff_mul_one_sub_pinv_mul_eq_zero`,
  `Matrix.range_mulVecLin_le_iff_one_sub_mul_pinv_mul_eq_zero`,
  `Matrix.ker_toBlocks₂₂_le_ker_toBlocks₁₂_iff_range_conjTranspose`,
  `Matrix.range_toBlocks₂₁_le_range_toBlocks₂₂_iff_ker_conjTranspose`,
  `Matrix.mul_pinv_eq_of_range_eq`, `Matrix.pinv_mul_eq_of_ker_eq`, `Matrix.pinv_map_cplxEmbed`.
- `Matrix.genAitken_eq_fromBlocks_iff`,
  `Matrix.signedPrincipalPivot_eq_schurComplement₂₂_principalPivotLift`,
  `Matrix.IsEP.schurComplement₂₂_eq_conj`, `Matrix.IsEP.imagPart_schurComplement₂₂`,
  `Matrix.IsEP.signedPrincipalPivot_eq_conj`, `Matrix.IsEP.imagPart_signedPrincipalPivot`,
  `Matrix.IsEP.of_imagPart_posSemidef`,
  `Matrix.schurComplement₂₂_imagPart_posSemidef_of_posSemidef`,
  `Matrix.signedPrincipalPivot_imagPart_posSemidef_of_posSemidef`,
  `Matrix.ker_pinv_sub_pinv_le_of_ker_eq`, `Matrix.range_pinv_mul_sub_le_of_range_eq`,
  `Matrix.quad_pinv_sub_pinv_eq`, `Matrix.schurComplement₂₂_sub_eq_sub_schurComplement₂₂`.
- `Matrix.exists_passive_nonHermitian_principalPivot_witness`,
  `Matrix.exists_not_isEP_fin_two_witness`.

## References

* Kenneth Beard, Aaron Welters, *Matrix monotonicity and concavity of the principal pivot
  transform*, arXiv:2302.04293 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Pseudoinverse Scaling -/

section PinvScaling

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Negating a matrix negates its Moore–Penrose pseudoinverse. -/
@[simp, grind =] theorem pinv_neg (M : Matrix m n 𝕜) : (-M).pinv = -M.pinv := by
  rw [pinv_eq_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
  simp [Matrix.mul_neg, Matrix.neg_mul]

/-- Scaling a matrix by `c : 𝕜` scales its Moore–Penrose pseudoinverse by `c⁻¹`. -/
theorem pinv_smul (c : 𝕜) (M : Matrix m n 𝕜) : (c • M).pinv = c⁻¹ • M.pinv := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [pinv_eq_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
    have hLR : (c • M) * (c⁻¹ • M.pinv) = M * M.pinv := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hRL : (c⁻¹ • M.pinv) * (c • M) = M.pinv * M := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hLR, Matrix.mul_smul, mul_pinv_mul_self]
    · rw [hRL, Matrix.mul_smul, pinv_mul_self_mul_pinv]
    · rw [hLR]; exact isHermitian_mul_pinv M
    · rw [hRL]; exact isHermitian_pinv_mul M

/-- Scaling a matrix over `𝕜` by `c : ℝ` scales its Moore–Penrose pseudoinverse by `c⁻¹`. -/
theorem pinv_real_smul (c : ℝ) (M : Matrix m n 𝕜) : (c • M).pinv = c⁻¹ • M.pinv := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
    pinv_smul, RCLike.ofReal_inv]

end PinvScaling

/-! ### 2. Generalized Schur Complement, Principal Pivot, Signature, EP, and Imaginary Part -/

section SchurComplementDefs

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]

/-- Generalized `(2,2)` Schur complement
`A.toBlocks₁₁ - A.toBlocks₁₂ * A.toBlocks₂₂.pinv * A.toBlocks₂₁`. -/
def schurComplement₂₂ (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) : Matrix m m 𝕜 :=
  A.toBlocks₁₁ - A.toBlocks₁₂ * A.toBlocks₂₂.pinv * A.toBlocks₂₁

theorem schurComplement₂₂_def (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.schurComplement₂₂ = A.toBlocks₁₁ - A.toBlocks₁₂ * A.toBlocks₂₂.pinv * A.toBlocks₂₁ := rfl

/-- `Matrix.schurComplement₂₂` specializes `Matrix.genSchurComplement₂₂` to `A.toBlocks₂₂.pinv`.
-/
theorem schurComplement₂₂_eq_genSchurComplement₂₂ (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.schurComplement₂₂ =
      genSchurComplement₂₂ A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂.pinv := rfl

@[simp, grind =] theorem schurComplement₂₂_fromBlocks (A₁₁ : Matrix m m 𝕜) (A₁₂ : Matrix m n 𝕜)
    (A₂₁ : Matrix n m 𝕜) (A₂₂ : Matrix n n 𝕜) :
    (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).schurComplement₂₂ = A₁₁ - A₁₂ * A₂₂.pinv * A₂₁ := rfl

@[simp, grind =] theorem schurComplement₂₂_zero :
    (0 : Matrix (m ⊕ n) (m ⊕ n) 𝕜).schurComplement₂₂ = 0 := by
  rw [schurComplement₂₂_def]
  change (0 : Matrix m m 𝕜) - (0 : Matrix m n 𝕜) * (0 : Matrix n n 𝕜).pinv * 0 = 0; simp

/-- Negating a block matrix negates its generalized `(2,2)` Schur complement. -/
theorem schurComplement₂₂_neg (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    (-A).schurComplement₂₂ = -A.schurComplement₂₂ := by
  rw [schurComplement₂₂_def, schurComplement₂₂_def]
  change -A.toBlocks₁₁ - (-A.toBlocks₁₂) * (-A.toBlocks₂₂).pinv * (-A.toBlocks₂₁) = _
  rw [pinv_neg]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel

/-- Scaling a block matrix by `c : 𝕜` scales its generalized `(2,2)` Schur complement by `c`. -/
theorem schurComplement₂₂_smul (c : 𝕜) (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    (c • A).schurComplement₂₂ = c • A.schurComplement₂₂ := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [schurComplement₂₂_def, schurComplement₂₂_def]
    change c • A.toBlocks₁₁ - (c • A.toBlocks₁₂) * (c • A.toBlocks₂₂).pinv * (c • A.toBlocks₂₁) = _
    have h12 : (c • A.toBlocks₁₂) * (c • A.toBlocks₂₂).pinv = A.toBlocks₁₂ * A.toBlocks₂₂.pinv := by
      rw [pinv_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [h12, Matrix.mul_smul, smul_sub]

/-- Scaling a block matrix by `c : ℝ` scales its generalized `(2,2)` Schur complement by `c`. -/
theorem schurComplement₂₂_real_smul (c : ℝ) (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    (c • A).schurComplement₂₂ = c • A.schurComplement₂₂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
    schurComplement₂₂_smul]

/-- Conjugate transposition commutes with `Matrix.schurComplement₂₂`. -/
theorem conjTranspose_schurComplement₂₂ (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.schurComplement₂₂ᴴ = Aᴴ.schurComplement₂₂ := by
  rw [schurComplement₂₂_def, schurComplement₂₂_def]
  change (A.toBlocks₁₁ - A.toBlocks₁₂ * A.toBlocks₂₂.pinv * A.toBlocks₂₁)ᴴ =
    A.toBlocks₁₁ᴴ - A.toBlocks₂₁ᴴ * A.toBlocks₂₂ᴴ.pinv * A.toBlocks₁₂ᴴ
  rw [pinv_conjTranspose]; simp [conjTranspose_sub, conjTranspose_mul, Matrix.mul_assoc]

/-- The generalized `(2,2)` Schur complement of a Hermitian block matrix is Hermitian. -/
theorem IsHermitian.schurComplement₂₂ {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) :
    A.schurComplement₂₂.IsHermitian := by rw [IsHermitian, conjTranspose_schurComplement₂₂, hA.eq]

end SchurComplementDefs

section PrincipalPivotDefs

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]

/-- **Generalized principal pivot transform** $\mathrm{ppt}(A)$ of `A` w.r.t. `A.toBlocks₂₂`. -/
def principalPivot (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
  fromBlocks A.schurComplement₂₂ (A.toBlocks₁₂ * A.toBlocks₂₂.pinv)
    (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) A.toBlocks₂₂.pinv

theorem principalPivot_def (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.principalPivot = fromBlocks A.schurComplement₂₂ (A.toBlocks₁₂ * A.toBlocks₂₂.pinv)
      (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) A.toBlocks₂₂.pinv := rfl

@[simp, grind =] theorem toBlocks₁₁_principalPivot (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.principalPivot.toBlocks₁₁ = A.schurComplement₂₂ := rfl

@[simp, grind =] theorem toBlocks₁₂_principalPivot (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.principalPivot.toBlocks₁₂ = A.toBlocks₁₂ * A.toBlocks₂₂.pinv := rfl

@[simp, grind =] theorem toBlocks₂₁_principalPivot (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.principalPivot.toBlocks₂₁ = -(A.toBlocks₂₂.pinv * A.toBlocks₂₁) := rfl

@[simp, grind =] theorem toBlocks₂₂_principalPivot (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.principalPivot.toBlocks₂₂ = A.toBlocks₂₂.pinv := rfl

@[simp, grind =] theorem principalPivot_zero :
    (0 : Matrix (m ⊕ n) (m ⊕ n) 𝕜).principalPivot = 0 := by
  rw [principalPivot_def, schurComplement₂₂_zero]
  change fromBlocks 0 ((0 : Matrix m n 𝕜) * (0 : Matrix n n 𝕜).pinv)
    (-((0 : Matrix n n 𝕜).pinv * (0 : Matrix n m 𝕜))) (0 : Matrix n n 𝕜).pinv = 0; simp

end PrincipalPivotDefs

section BlockSignature

/-- Conformal block signature matrix `fromBlocks 1 0 0 (-1)` on `m ⊕ n`. -/
def blockSignature (m n : Type*) [DecidableEq m] [DecidableEq n] (R : Type*) [Ring R] :
    Matrix (m ⊕ n) (m ⊕ n) R := fromBlocks 1 0 0 (-1)

theorem blockSignature_def (m n : Type*) [DecidableEq m] [DecidableEq n] (R : Type*) [Ring R] :
    blockSignature m n R = fromBlocks 1 0 0 (-1) := rfl

@[simp, grind =] theorem blockSignature_mul_self (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (R : Type*) [Ring R] :
    blockSignature m n R * blockSignature m n R = 1 := by
  rw [blockSignature_def, fromBlocks_multiply]; simp

@[simp, grind =] theorem blockSignature_sq (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (R : Type*) [Ring R] : (blockSignature m n R) ^ 2 = 1 := by
  rw [sq, blockSignature_mul_self]

/-- Over any star ring, `blockSignature m n R` is Hermitian. -/
theorem isHermitian_blockSignature (m n : Type*) [DecidableEq m] [DecidableEq n]
    (R : Type*) [Ring R] [StarRing R] : (blockSignature m n R).IsHermitian := by
  simp [IsHermitian, blockSignature_def, fromBlocks_conjTranspose]

/-- `blockSignature m n R` is an invertible unit in `Matrix (m ⊕ n) (m ⊕ n) R`. -/
theorem isUnit_blockSignature (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (R : Type*) [Ring R] : IsUnit (blockSignature m n R) :=
  ⟨⟨blockSignature m n R, blockSignature m n R, blockSignature_mul_self m n R,
    blockSignature_mul_self m n R⟩, rfl⟩

end BlockSignature

section SignedPrincipalPivotDefs

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]

/-- **Signed principal pivot transform** $\mathrm{PPT}(A) = J\,\mathrm{ppt}(A)$ of `A`. -/
def signedPrincipalPivot (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
  fromBlocks A.schurComplement₂₂ (A.toBlocks₁₂ * A.toBlocks₂₂.pinv)
    (A.toBlocks₂₂.pinv * A.toBlocks₂₁) (-A.toBlocks₂₂.pinv)

theorem signedPrincipalPivot_def (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.signedPrincipalPivot = fromBlocks A.schurComplement₂₂ (A.toBlocks₁₂ * A.toBlocks₂₂.pinv)
      (A.toBlocks₂₂.pinv * A.toBlocks₂₁) (-A.toBlocks₂₂.pinv) := rfl

@[simp, grind =] theorem blockSignature_mul_principalPivot [Fintype m] [DecidableEq m]
    [DecidableEq n] (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    blockSignature m n 𝕜 * A.principalPivot = A.signedPrincipalPivot := by
  rw [blockSignature_def, principalPivot_def, signedPrincipalPivot_def, fromBlocks_multiply]; simp

@[simp, grind =] theorem toBlocks₁₁_signedPrincipalPivot (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.signedPrincipalPivot.toBlocks₁₁ = A.schurComplement₂₂ := rfl

@[simp, grind =] theorem toBlocks₁₂_signedPrincipalPivot (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.signedPrincipalPivot.toBlocks₁₂ = A.toBlocks₁₂ * A.toBlocks₂₂.pinv := rfl

@[simp, grind =] theorem toBlocks₂₁_signedPrincipalPivot (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.signedPrincipalPivot.toBlocks₂₁ = A.toBlocks₂₂.pinv * A.toBlocks₂₁ := rfl

@[simp, grind =] theorem toBlocks₂₂_signedPrincipalPivot (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.signedPrincipalPivot.toBlocks₂₂ = -A.toBlocks₂₂.pinv := rfl

@[simp, grind =] theorem signedPrincipalPivot_zero :
    (0 : Matrix (m ⊕ n) (m ⊕ n) 𝕜).signedPrincipalPivot = 0 := by
  rw [signedPrincipalPivot_def, schurComplement₂₂_zero]
  change fromBlocks 0 ((0 : Matrix m n 𝕜) * (0 : Matrix n n 𝕜).pinv)
    ((0 : Matrix n n 𝕜).pinv * (0 : Matrix n m 𝕜)) (-(0 : Matrix n n 𝕜).pinv) = 0; simp

/-- Negating `A` negates the diagonal blocks of `A.signedPrincipalPivot`. -/
theorem signedPrincipalPivot_neg (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    (-A).signedPrincipalPivot =
      fromBlocks (-A.schurComplement₂₂) (A.toBlocks₁₂ * A.toBlocks₂₂.pinv)
        (A.toBlocks₂₂.pinv * A.toBlocks₂₁) A.toBlocks₂₂.pinv := by
  rw [signedPrincipalPivot_def, schurComplement₂₂_neg]
  change fromBlocks (-A.schurComplement₂₂) ((-A.toBlocks₁₂) * (-A.toBlocks₂₂).pinv)
    ((-A.toBlocks₂₂).pinv * (-A.toBlocks₂₁)) (-(-A.toBlocks₂₂).pinv) = _
  rw [pinv_neg]; simp

/-- Scaling `A` by `c ≠ 0` scales `(1,1)` by `c`, leaves off-diagonals fixed, and `(2,2)` by `c⁻¹`.
-/
theorem signedPrincipalPivot_real_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    (c • A).signedPrincipalPivot =
      fromBlocks (c • A.schurComplement₂₂) (A.toBlocks₁₂ * A.toBlocks₂₂.pinv)
        (A.toBlocks₂₂.pinv * A.toBlocks₂₁) (c⁻¹ • (-A.toBlocks₂₂.pinv)) := by
  rw [signedPrincipalPivot_def, schurComplement₂₂_real_smul]
  change fromBlocks (c • A.schurComplement₂₂) ((c • A.toBlocks₁₂) * (c • A.toBlocks₂₂).pinv)
    ((c • A.toBlocks₂₂).pinv * (c • A.toBlocks₂₁)) (-(c • A.toBlocks₂₂).pinv) = _
  have h12 : (c • A.toBlocks₁₂) * (c • A.toBlocks₂₂).pinv = A.toBlocks₁₂ * A.toBlocks₂₂.pinv := by
    rw [pinv_real_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜) c,
      RCLike.real_smul_eq_coe_smul (K := 𝕜) c⁻¹, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← RCLike.ofReal_mul, mul_inv_cancel₀ hc, RCLike.ofReal_one, one_smul]
  have h21 : (c • A.toBlocks₂₂).pinv * (c • A.toBlocks₂₁) = A.toBlocks₂₂.pinv * A.toBlocks₂₁ := by
    rw [pinv_real_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜) c,
      RCLike.real_smul_eq_coe_smul (K := 𝕜) c⁻¹, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← RCLike.ofReal_mul, inv_mul_cancel₀ hc, RCLike.ofReal_one, one_smul]
  rw [h12, h21, pinv_real_smul, smul_neg]

/-- Conjugate transposition commutes with `Matrix.signedPrincipalPivot`. -/
theorem conjTranspose_signedPrincipalPivot (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.signedPrincipalPivotᴴ = Aᴴ.signedPrincipalPivot := by
  rw [signedPrincipalPivot_def, signedPrincipalPivot_def, fromBlocks_conjTranspose,
    conjTranspose_schurComplement₂₂, conjTranspose_mul, conjTranspose_mul, conjTranspose_neg,
    ← pinv_conjTranspose]; rfl

/-- The signed principal pivot transform of a Hermitian block matrix is Hermitian. -/
theorem IsHermitian.signedPrincipalPivot {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) :
    A.signedPrincipalPivot.IsHermitian := by
  rw [IsHermitian, conjTranspose_signedPrincipalPivot, hA.eq]

end SignedPrincipalPivotDefs

section ImagPartDefs

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- The **imaginary part** of `M : Matrix m m 𝕜`, viewed in `Matrix m m ℂ` via `cplxEmbed 𝕜`. -/
def imagPart (M : Matrix m m 𝕜) : Matrix m m ℂ :=
  ((2 * Complex.I)⁻¹ : ℂ) • (M.map (cplxEmbed 𝕜) - (M.map (cplxEmbed 𝕜))ᴴ)

theorem imagPart_def (M : Matrix m m 𝕜) :
    M.imagPart = ((2 * Complex.I)⁻¹ : ℂ) • (M.map (cplxEmbed 𝕜) - (M.map (cplxEmbed 𝕜))ᴴ) := rfl

private theorem cplxEmbed_star (c : 𝕜) : cplxEmbed 𝕜 (star c) = star (cplxEmbed 𝕜 c) := by
  apply Complex.ext <;> simp [RCLike.star_def]

private theorem map_cplxEmbed_conjTranspose (M : Matrix m n 𝕜) :
    (M.map (cplxEmbed 𝕜))ᴴ = Mᴴ.map (cplxEmbed 𝕜) := by
  ext i j
  rw [conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, conjTranspose_apply, cplxEmbed_star]

/-- The imaginary part `M.imagPart` is always Hermitian. -/
theorem isHermitian_imagPart (M : Matrix m m 𝕜) : M.imagPart.IsHermitian := by
  rw [IsHermitian, imagPart_def, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_conjTranspose, star_inv₀, star_mul']
  have hstar : star (2 : ℂ) = 2 := by simp
  have hstarI : star Complex.I = -Complex.I := by simp
  rw [hstarI, hstar, mul_neg, inv_neg, neg_smul, ← smul_neg, neg_sub]

@[simp, grind =] theorem imagPart_zero : (0 : Matrix m m 𝕜).imagPart = 0 := by
  rw [imagPart_def]; simp

/-- `Matrix.imagPart` is additive. -/
theorem imagPart_add (M N : Matrix m m 𝕜) : (M + N).imagPart = M.imagPart + N.imagPart := by
  rw [imagPart_def, imagPart_def, imagPart_def]
  have hmap : (M + N).map (cplxEmbed 𝕜) = M.map (cplxEmbed 𝕜) + N.map (cplxEmbed 𝕜) := by
    ext i j; simp
  rw [hmap, conjTranspose_add, ← smul_add]; congr 1; abel

/-- `Matrix.imagPart` preserves subtraction. -/
theorem imagPart_sub (M N : Matrix m m 𝕜) : (M - N).imagPart = M.imagPart - N.imagPart := by
  rw [imagPart_def, imagPart_def, imagPart_def]
  have hmap : (M - N).map (cplxEmbed 𝕜) = M.map (cplxEmbed 𝕜) - N.map (cplxEmbed 𝕜) := by
    ext i j; simp
  rw [hmap, conjTranspose_sub, ← smul_sub]; congr 1; abel

/-- `Matrix.imagPart` preserves negation. -/
theorem imagPart_neg (M : Matrix m m 𝕜) : (-M).imagPart = -M.imagPart := by
  rw [imagPart_def, imagPart_def]
  have hmap : (-M).map (cplxEmbed 𝕜) = -M.map (cplxEmbed 𝕜) := by ext i j; simp
  rw [hmap, conjTranspose_neg, ← smul_neg, neg_sub, sub_eq_add_neg, neg_add_eq_sub]; congr 1; abel

/-- `Matrix.imagPart` is `ℝ`-homogeneous. -/
theorem imagPart_real_smul (r : ℝ) (M : Matrix m m 𝕜) : (r • M).imagPart = r • M.imagPart := by
  rw [imagPart_def, imagPart_def]
  have hmap : (r • M).map (cplxEmbed 𝕜) = r • M.map (cplxEmbed 𝕜) := by
    ext i j; simp [RCLike.real_smul_eq_coe_mul]
  rw [hmap, conjTranspose_smul, star_trivial, ← smul_sub, smul_comm]

/-- `Matrix.imagPart` of a Hermitian matrix is zero. -/
theorem IsHermitian.imagPart_eq_zero {M : Matrix m m 𝕜} (hM : M.IsHermitian) : M.imagPart = 0 := by
  rw [imagPart_def, map_cplxEmbed_conjTranspose, hM.eq, sub_self, smul_zero]

/-- Congruence identity for `Matrix.imagPart`. -/
theorem imagPart_conjTranspose_mul_mul [Fintype m] (C : Matrix m n 𝕜) (M : Matrix m m 𝕜) :
    (Cᴴ * M * C).imagPart = (C.map (cplxEmbed 𝕜))ᴴ * M.imagPart * C.map (cplxEmbed 𝕜) := by
  rw [imagPart_def, imagPart_def]
  have hmul : (Cᴴ * M * C).map (cplxEmbed 𝕜) =
      (C.map (cplxEmbed 𝕜))ᴴ * M.map (cplxEmbed 𝕜) * C.map (cplxEmbed 𝕜) := by
    rw [Matrix.map_mul, Matrix.map_mul, map_cplxEmbed_conjTranspose]
  rw [hmul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]
  congr 1; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- `imagPart` commutes with extracting the `(1,1)` block. -/
theorem imagPart_toBlocks₁₁ (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.toBlocks₁₁.imagPart = A.imagPart.toBlocks₁₁ := by
  rw [imagPart_def, imagPart_def]; ext i j; simp [toBlocks₁₁, conjTranspose_apply]

/-- `imagPart` commutes with extracting the `(2,2)` block. -/
theorem imagPart_toBlocks₂₂ (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.toBlocks₂₂.imagPart = A.imagPart.toBlocks₂₂ := by
  rw [imagPart_def, imagPart_def]; ext i j; simp [toBlocks₂₂, conjTranspose_apply]

/-- If `A.imagPart.PosSemidef`, then `A.toBlocks₂₂.imagPart.PosSemidef`. -/
theorem PosSemidef.imagPart_toBlocks₂₂ {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.imagPart.PosSemidef) : A.toBlocks₂₂.imagPart.PosSemidef := by
  rw [Matrix.imagPart_toBlocks₂₂]; exact hA.toBlocks₂₂

end ImagPartDefs

section PrincipalPivotLiftDefs

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]

/-- Augmented `((m ⊕ n) ⊕ n) × ((m ⊕ n) ⊕ n)` block matrix whose generalized `(2,2)` Schur
complement equals `A.signedPrincipalPivot`. -/
def principalPivotLift (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) : Matrix ((m ⊕ n) ⊕ n) ((m ⊕ n) ⊕ n) 𝕜 :=
  fromBlocks (fromBlocks A.toBlocks₁₁ 0 0 0)
    (fromRows A.toBlocks₁₂ (-(A.toBlocks₂₂.pinv * A.toBlocks₂₂)))
    (fromCols A.toBlocks₂₁ (-(A.toBlocks₂₂ * A.toBlocks₂₂.pinv))) A.toBlocks₂₂

theorem principalPivotLift_def (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.principalPivotLift = fromBlocks (fromBlocks A.toBlocks₁₁ 0 0 0)
      (fromRows A.toBlocks₁₂ (-(A.toBlocks₂₂.pinv * A.toBlocks₂₂)))
      (fromCols A.toBlocks₂₁ (-(A.toBlocks₂₂ * A.toBlocks₂₂.pinv))) A.toBlocks₂₂ := rfl

@[simp, grind =] theorem principalPivotLift_toBlocks₁₁ (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.principalPivotLift.toBlocks₁₁ = fromBlocks A.toBlocks₁₁ 0 0 0 := rfl

@[simp, grind =] theorem principalPivotLift_toBlocks₁₂ (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.principalPivotLift.toBlocks₁₂ =
      fromRows A.toBlocks₁₂ (-(A.toBlocks₂₂.pinv * A.toBlocks₂₂)) := rfl

@[simp, grind =] theorem principalPivotLift_toBlocks₂₁ (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.principalPivotLift.toBlocks₂₁ =
      fromCols A.toBlocks₂₁ (-(A.toBlocks₂₂ * A.toBlocks₂₂.pinv)) := rfl

@[simp, grind =] theorem principalPivotLift_toBlocks₂₂ (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.principalPivotLift.toBlocks₂₂ = A.toBlocks₂₂ := rfl

/-- Conjugate transposition commutes with `Matrix.principalPivotLift`. -/
theorem conjTranspose_principalPivotLift (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.principalPivotLiftᴴ = Aᴴ.principalPivotLift := by
  rw [principalPivotLift_def, principalPivotLift_def, fromBlocks_conjTranspose,
    fromBlocks_conjTranspose, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_zero, conjTranspose_zero,
    conjTranspose_zero, conjTranspose_neg, conjTranspose_neg,
    (isHermitian_mul_pinv A.toBlocks₂₂).eq, (isHermitian_pinv_mul A.toBlocks₂₂).eq]
  have h1 : A.toBlocks₂₂ * A.toBlocks₂₂.pinv = A.toBlocks₂₂ᴴ.pinv * A.toBlocks₂₂ᴴ := by
    rw [pinv_conjTranspose, ← conjTranspose_mul, (isHermitian_mul_pinv A.toBlocks₂₂).eq]
  have h2 : A.toBlocks₂₂.pinv * A.toBlocks₂₂ = A.toBlocks₂₂ᴴ * A.toBlocks₂₂ᴴ.pinv := by
    rw [pinv_conjTranspose, ← conjTranspose_mul, (isHermitian_pinv_mul A.toBlocks₂₂).eq]
  rw [h1, h2]; rfl

/-- The augmented matrix `A.principalPivotLift` is Hermitian whenever `A` is Hermitian. -/
theorem IsHermitian.principalPivotLift {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) :
    A.principalPivotLift.IsHermitian := by rw [IsHermitian, conjTranspose_principalPivotLift, hA.eq]

end PrincipalPivotLiftDefs

/-! ### 3. Projection, Kernel/Range, and `hermitianPseudoInverse` Bridges -/

section ProjectionAndKernelRange

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- For a Hermitian matrix, `M.pinv` agrees with `M.hermitianPseudoInverse`. -/
theorem IsHermitian.pinv_eq_hermitianPseudoInverse [DecidableEq m] {M : Matrix m m 𝕜}
    (hM : M.IsHermitian) : M.pinv = M.hermitianPseudoInverse :=
  eq_hermitianPseudoInverse_of_penrose hM (mul_pinv_mul_self M) (pinv_mul_self_mul_pinv M)
    (isHermitian_mul_pinv M) (isHermitian_pinv_mul M)

/-- The Euclidean linear map of `A * A.pinv` is `(LinearMap.range A.toEuclideanLin).starProjection`.
-/
theorem toEuclideanLin_mul_pinv_eq_starProjection [DecidableEq m] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    (A * A.pinv).toEuclideanLin = (LinearMap.range A.toEuclideanLin).starProjection := by
  let f := A.toEuclideanLin; let g := A.pinv.toEuclideanLin
  have hpen := isMoorePenroseInverse_toEuclideanLin_of_penrose (mul_pinv_mul_self A)
    (pinv_mul_self_mul_pinv A) (isHermitian_mul_pinv A) (isHermitian_pinv_mul A)
  have hp : (f ∘ₗ g).IsSymmetricProjection :=
    ⟨LinearMap.ext fun x ↦ hpen.apply_apply_apply (g x), hpen.isSymmetric_comp⟩
  have hr : LinearMap.range (f ∘ₗ g) = LinearMap.range f :=
    le_antisymm (LinearMap.range_comp_le_range _ _) fun _ ⟨x, hx⟩ ↦
      ⟨f x, hx ▸ hpen.apply_apply_apply x⟩
  rw [toLpLin_mul_same]
  exact hp.ext (Submodule.isSymmetricProjection_starProjection (LinearMap.range f))
    (by simpa using hr)

/-- The Euclidean linear map of `A.pinv * A` is
`(LinearMap.range Aᴴ.toEuclideanLin).starProjection`. -/
theorem toEuclideanLin_pinv_mul_eq_starProjection [DecidableEq m] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    (A.pinv * A).toEuclideanLin = (LinearMap.range Aᴴ.toEuclideanLin).starProjection := by
  have h : Aᴴ * Aᴴ.pinv = A.pinv * A := by
    rw [pinv_conjTranspose, ← conjTranspose_mul, (isHermitian_pinv_mul A).eq]
  rw [← h]; exact toEuclideanLin_mul_pinv_eq_starProjection Aᴴ

/-- `LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin` iff `B * A.pinv * A = B`. -/
theorem ker_mulVecLin_le_iff_mul_pinv_mul_eq_self {p : Type*} {A : Matrix m n 𝕜}
    {B : Matrix p n 𝕜} :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔ B * A.pinv * A = B := by
  classical
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · ext i j
    have hmem : (Pi.single j (1 : 𝕜) - (A.pinv * A) *ᵥ Pi.single j 1) ∈
        LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
        mul_pinv_mul_self, sub_self]
    have hB := h hmem
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
      sub_eq_zero] at hB
    simpa [mulVec_single_one] using (congrFun hB i).symm
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    rw [← h, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hx, mulVec_zero, mulVec_zero]

/-- `LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin` iff `B * (1 - A.pinv * A) = 0`. -/
theorem ker_mulVecLin_le_iff_mul_one_sub_pinv_mul_eq_zero [DecidableEq n] {p : Type*}
    {A : Matrix m n 𝕜} {B : Matrix p n 𝕜} :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔ B * (1 - A.pinv * A) = 0 := by
  rw [ker_mulVecLin_le_iff_mul_pinv_mul_eq_self, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero,
    eq_comm, Matrix.mul_assoc]

/-- `LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin` iff `A * A.pinv * B = B`. -/
theorem range_mulVecLin_le_iff_mul_pinv_mul_eq_self {p : Type*} [Fintype p] {A : Matrix m n 𝕜}
    {B : Matrix m p 𝕜} :
    LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin ↔ A * A.pinv * B = B := by
  classical
  refine ⟨fun h ↦ ?_, fun h y ⟨x, hx⟩ ↦ ?_⟩
  · ext i j; obtain ⟨y, hy⟩ := h ⟨Pi.single j 1, rfl⟩
    have hy' : B *ᵥ Pi.single j (1 : 𝕜) = A *ᵥ y := hy.symm
    have hA : (A * A.pinv * B) *ᵥ Pi.single j (1 : 𝕜) = B *ᵥ Pi.single j (1 : 𝕜) := by
      rw [← mulVec_mulVec, hy', mulVec_mulVec, mul_pinv_mul_self]
    simpa [mulVec_single_one] using congrFun hA i
  · rw [← hx, mulVecLin_apply, ← h, Matrix.mul_assoc, ← mulVec_mulVec]
    exact ⟨(A.pinv * B) *ᵥ x, rfl⟩

/-- `LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin` iff `(1 - A * A.pinv) * B = 0`. -/
theorem range_mulVecLin_le_iff_one_sub_mul_pinv_mul_eq_zero [DecidableEq m] {p : Type*}
    [Fintype p] {A : Matrix m n 𝕜} {B : Matrix m p 𝕜} :
    LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin ↔ (1 - A * A.pinv) * B = 0 := by
  rw [range_mulVecLin_le_iff_mul_pinv_mul_eq_self, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero,
    eq_comm]

/-- Kernel inclusion `ker A ≤ ker B` is dual to range inclusion `range Bᴴ ≤ range Aᴴ`. -/
theorem ker_mulVecLin_le_iff_range_conjTranspose_le {p : Type*} [Fintype p] {A : Matrix m n 𝕜}
    {B : Matrix p n 𝕜} :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔
      LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin := by
  rw [ker_mulVecLin_le_iff_mul_pinv_mul_eq_self, range_mulVecLin_le_iff_mul_pinv_mul_eq_self,
    show Aᴴ * Aᴴ.pinv = A.pinv * A by
      rw [pinv_conjTranspose, ← conjTranspose_mul, (isHermitian_pinv_mul A).eq]]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg Matrix.conjTranspose h
    rwa [conjTranspose_mul, conjTranspose_mul, ← Matrix.mul_assoc, ← conjTranspose_mul A.pinv A,
      (isHermitian_pinv_mul A).eq] at h'
  · have h' := congrArg Matrix.conjTranspose h
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, (isHermitian_pinv_mul A).eq,
      ← Matrix.mul_assoc] at h'

/-- Range inclusion `range B ≤ range A` is dual to kernel inclusion `ker Aᴴ ≤ ker Bᴴ`. -/
theorem range_mulVecLin_le_iff_ker_conjTranspose_le {p : Type*} [Fintype p] {A : Matrix m n 𝕜}
    {B : Matrix m p 𝕜} :
    LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin ↔
      LinearMap.ker Aᴴ.mulVecLin ≤ LinearMap.ker Bᴴ.mulVecLin := by
  have h := ker_mulVecLin_le_iff_range_conjTranspose_le (A := Aᴴ) (B := Bᴴ)
  simpa only [conjTranspose_conjTranspose] using h.symm

/-- Block duality: `ker A₂₂ ≤ ker A₁₂` iff `ran (Aᴴ)₂₁ ≤ ran (Aᴴ)₂₂`. -/
theorem ker_toBlocks₂₂_le_ker_toBlocks₁₂_iff_range_conjTranspose (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin ↔
      LinearMap.range Aᴴ.toBlocks₂₁.mulVecLin ≤ LinearMap.range Aᴴ.toBlocks₂₂.mulVecLin :=
  ker_mulVecLin_le_iff_range_conjTranspose_le

/-- Block duality: `ran A₂₁ ≤ ran A₂₂` iff `ker (Aᴴ)₂₂ ≤ ker (Aᴴ)₁₂`. -/
theorem range_toBlocks₂₁_le_range_toBlocks₂₂_iff_ker_conjTranspose (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    LinearMap.range A.toBlocks₂₁.mulVecLin ≤ LinearMap.range A.toBlocks₂₂.mulVecLin ↔
      LinearMap.ker Aᴴ.toBlocks₂₂.mulVecLin ≤ LinearMap.ker Aᴴ.toBlocks₁₂.mulVecLin :=
  range_mulVecLin_le_iff_ker_conjTranspose_le

/-- Equal column ranges imply equal range projectors `A * A.pinv = B * B.pinv`. -/
theorem mul_pinv_eq_of_range_eq {p : Type*} [Fintype p] {A : Matrix m n 𝕜} {B : Matrix m p 𝕜}
    (h : LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin) : A * A.pinv = B * B.pinv := by
  have h1 : B * B.pinv * (A * A.pinv) = A * A.pinv := by
    rw [← Matrix.mul_assoc, range_mulVecLin_le_iff_mul_pinv_mul_eq_self.mp h.le]
  have h2 : A * A.pinv * (B * B.pinv) = B * B.pinv := by
    rw [← Matrix.mul_assoc, range_mulVecLin_le_iff_mul_pinv_mul_eq_self.mp h.symm.le]
  calc A * A.pinv = (B * B.pinv * (A * A.pinv))ᴴ := by rw [h1, (isHermitian_mul_pinv A).eq]
    _ = A * A.pinv * (B * B.pinv) := by
        rw [conjTranspose_mul, (isHermitian_mul_pinv A).eq, (isHermitian_mul_pinv B).eq]
    _ = B * B.pinv := h2

/-- Equal kernels imply equal row-space projectors `A.pinv * A = B.pinv * B`. -/
theorem pinv_mul_eq_of_ker_eq {p : Type*} [Fintype p] {A : Matrix m n 𝕜} {B : Matrix p n 𝕜}
    (h : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin) : A.pinv * A = B.pinv * B := by
  have hrange : LinearMap.range Aᴴ.mulVecLin = LinearMap.range Bᴴ.mulVecLin := le_antisymm
    ((ker_mulVecLin_le_iff_range_conjTranspose_le (A := B) (B := A)).mp h.symm.le)
    ((ker_mulVecLin_le_iff_range_conjTranspose_le (A := A) (B := B)).mp h.le)
  simpa only [pinv_conjTranspose, ← conjTranspose_mul, (isHermitian_pinv_mul A).eq,
    (isHermitian_pinv_mul B).eq] using mul_pinv_eq_of_range_eq hrange

/-- Compatibility of `Matrix.pinv` with `cplxEmbed 𝕜`. -/
theorem pinv_map_cplxEmbed (M : Matrix m n 𝕜) :
    (M.map (cplxEmbed 𝕜)).pinv = M.pinv.map (cplxEmbed 𝕜) := by
  rw [pinv_eq_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, ← Matrix.map_mul, mul_pinv_mul_self]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, pinv_mul_self_mul_pinv]
  · rw [← Matrix.map_mul, IsHermitian, map_cplxEmbed_conjTranspose, (isHermitian_mul_pinv M).eq]
  · rw [← Matrix.map_mul, IsHermitian, map_cplxEmbed_conjTranspose, (isHermitian_pinv_mul M).eq]

end ProjectionAndKernelRange

/-! ### 4. EP Matrices and Equivalences -/

section EPMatrices

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

/-- A square matrix `M : Matrix m m 𝕜` is an **EP matrix** if `M * M.pinv = M.pinv * M`. -/
def IsEP (M : Matrix m m 𝕜) : Prop := M * M.pinv = M.pinv * M

theorem isEP_def (M : Matrix m m 𝕜) : M.IsEP ↔ M * M.pinv = M.pinv * M := Iff.rfl

@[grind =] theorem isEP_iff {M : Matrix m m 𝕜} : M.IsEP ↔ M * M.pinv = M.pinv * M := Iff.rfl

/-- Unpacks `IsEP M` to `M * M.pinv = M.pinv * M`. -/
theorem IsEP.eq {M : Matrix m m 𝕜} (hM : M.IsEP) : M * M.pinv = M.pinv * M := hM

/-- Every Hermitian matrix is EP. -/
theorem IsHermitian.isEP {M : Matrix m m 𝕜} (hM : M.IsHermitian) : M.IsEP := by
  rw [isEP_iff]
  calc M * M.pinv = (M * M.pinv)ᴴ := (isHermitian_mul_pinv M).eq.symm
    _ = M.pinvᴴ * Mᴴ := conjTranspose_mul M M.pinv
    _ = M.pinv * M := by rw [← pinv_conjTranspose, hM.eq]

/-- Every invertible square matrix is EP. -/
theorem IsUnit.isEP [DecidableEq m] {M : Matrix m m 𝕜} (hM : IsUnit M) : M.IsEP := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  rw [isEP_iff, Matrix.IsUnit.pinv_eq_inv hM, mul_nonsing_inv M hdet, nonsing_inv_mul M hdet]

@[simp] theorem isEP_zero : (0 : Matrix m m 𝕜).IsEP := by simp [isEP_iff]

@[simp] theorem isEP_one [DecidableEq m] : (1 : Matrix m m 𝕜).IsEP := Matrix.IsUnit.isEP isUnit_one

private theorem ker_mul_pinv_eq_ker_conjTranspose (M : Matrix m m 𝕜) :
    LinearMap.ker (M * M.pinv).mulVecLin = LinearMap.ker Mᴴ.mulVecLin := by
  ext x; simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : ((M * M.pinv) * M)ᴴ *ᵥ x = 0 := by
      rw [conjTranspose_mul, (isHermitian_mul_pinv M).eq, ← mulVec_mulVec, h, mulVec_zero]
    simpa [mul_pinv_mul_self] using h1
  · have h2 : (M.pinvᴴ * Mᴴ) *ᵥ x = 0 := by rw [← mulVec_mulVec, h, mulVec_zero]
    rwa [← conjTranspose_mul, (isHermitian_mul_pinv M).eq] at h2

private theorem ker_pinv_mul_eq_ker (M : Matrix m m 𝕜) :
    LinearMap.ker (M.pinv * M).mulVecLin = LinearMap.ker M.mulVecLin := by
  have h : M.pinv * M = Mᴴ * Mᴴ.pinv := by
    rw [pinv_conjTranspose, ← conjTranspose_mul, (isHermitian_pinv_mul M).eq]
  rw [h]; simpa only [conjTranspose_conjTranspose] using ker_mul_pinv_eq_ker_conjTranspose Mᴴ

/-- A square matrix `M` is EP if and only if `ker M = ker Mᴴ`. -/
theorem isEP_iff_ker_eq_ker_conjTranspose (M : Matrix m m 𝕜) :
    M.IsEP ↔ LinearMap.ker M.mulVecLin = LinearMap.ker Mᴴ.mulVecLin := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← ker_pinv_mul_eq_ker M, ← ker_mul_pinv_eq_ker_conjTranspose M, h.eq]
  · classical
    have hr1 : LinearMap.range (M * M.pinv).toEuclideanLin = LinearMap.range M.toEuclideanLin := by
      rw [toEuclideanLin_mul_pinv_eq_starProjection, Submodule.range_starProjection]
    have hr2 :
        LinearMap.range (M.pinv * M).toEuclideanLin = LinearMap.range Mᴴ.toEuclideanLin := by
      rw [toEuclideanLin_pinv_mul_eq_starProjection, Submodule.range_starProjection]
    have hsp1 : (M * M.pinv).toEuclideanLin.IsSymmetricProjection := by
      rw [toEuclideanLin_mul_pinv_eq_starProjection]
      exact Submodule.isSymmetricProjection_starProjection _
    have hsp2 : (M.pinv * M).toEuclideanLin.IsSymmetricProjection := by
      rw [toEuclideanLin_pinv_mul_eq_starProjection]
      exact Submodule.isSymmetricProjection_starProjection _
    have h1_le : LinearMap.range M.mulVecLin ≤ LinearMap.range Mᴴ.mulVecLin := by
      simpa only [conjTranspose_conjTranspose] using
        (ker_mulVecLin_le_iff_range_conjTranspose_le (A := M) (B := Mᴴ)).mp h.le
    have h2_le : LinearMap.range Mᴴ.mulVecLin ≤ LinearMap.range M.mulVecLin := by
      simpa only [conjTranspose_conjTranspose] using
        (ker_mulVecLin_le_iff_range_conjTranspose_le (A := Mᴴ) (B := M)).mp h.symm.le
    have h1 : LinearMap.range M.mulVecLin = LinearMap.range Mᴴ.mulVecLin :=
      le_antisymm h1_le h2_le
    have hrange : LinearMap.range M.toEuclideanLin = LinearMap.range Mᴴ.toEuclideanLin := by
      ext x
      have hx := SetLike.ext_iff.mp h1 x.ofLp
      refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
      · obtain ⟨z, hz⟩ := hx.mp ⟨y.ofLp, by simpa [toLpLin_apply] using congrArg WithLp.ofLp hy⟩
        exact ⟨WithLp.toLp 2 z, WithLp.ofLp_injective 2 (by simpa [toLpLin_apply] using hz)⟩
      · obtain ⟨z, hz⟩ := hx.mpr ⟨y.ofLp, by simpa [toLpLin_apply] using congrArg WithLp.ofLp hy⟩
        exact ⟨WithLp.toLp 2 z, WithLp.ofLp_injective 2 (by simpa [toLpLin_apply] using hz)⟩
    exact toEuclideanLin.injective (hsp1.ext hsp2 (by rw [hr1, hr2, hrange]))

/-- A square matrix `M` is EP if and only if `ran M = ran Mᴴ`. -/
theorem isEP_iff_range_eq_range_conjTranspose (M : Matrix m m 𝕜) :
    M.IsEP ↔ LinearMap.range M.mulVecLin = LinearMap.range Mᴴ.mulVecLin := by
  rw [isEP_iff_ker_eq_ker_conjTranspose]
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h ↦ le_antisymm ?_ ?_⟩
  · simpa only [conjTranspose_conjTranspose] using
      (range_mulVecLin_le_iff_ker_conjTranspose_le (A := Mᴴ) (B := M)).mpr
        (by simpa only [conjTranspose_conjTranspose] using h.le)
  · simpa only [conjTranspose_conjTranspose] using
      (range_mulVecLin_le_iff_ker_conjTranspose_le (A := M) (B := Mᴴ)).mpr
        (by simpa only [conjTranspose_conjTranspose] using h.symm.le)
  · simpa only [conjTranspose_conjTranspose] using
      (ker_mulVecLin_le_iff_range_conjTranspose_le (A := M) (B := Mᴴ)).mpr
        (by simpa only [conjTranspose_conjTranspose] using h.le)
  · simpa only [conjTranspose_conjTranspose] using
      (ker_mulVecLin_le_iff_range_conjTranspose_le (A := Mᴴ) (B := M)).mpr
        (by simpa only [conjTranspose_conjTranspose] using h.symm.le)

/-- For any matrix `M`, `(1 - M.pinv * M) * M.pinv = 0`. -/
theorem one_sub_pinv_mul_self_mul_pinv [DecidableEq m] (M : Matrix m m 𝕜) :
    (1 - M.pinv * M) * M.pinv = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, pinv_mul_self_mul_pinv, sub_self]

/-- For an EP matrix `M`, `M.pinv * (M.pinv * M) = M.pinv`. -/
theorem IsEP.pinv_mul_self_pinv_eq {M : Matrix m m 𝕜} (hM : M.IsEP) :
    M.pinv * (M.pinv * M) = M.pinv := by
  rw [← hM.eq, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]

/-- For an EP matrix `M`, `(1 - M * M.pinv) * M.pinv = 0`. -/
theorem IsEP.one_sub_mul_pinv_mul_pinv [DecidableEq m] {M : Matrix m m 𝕜} (hM : M.IsEP) :
    (1 - M * M.pinv) * M.pinv = 0 := by rw [hM.eq, one_sub_pinv_mul_self_mul_pinv]

/-- For an EP matrix `M`, `M.pinv * (1 - M.pinv * M) = 0`. -/
theorem IsEP.pinv_mul_one_sub_pinv_mul [DecidableEq m] {M : Matrix m m 𝕜} (hM : M.IsEP) :
    M.pinv * (1 - M.pinv * M) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, hM.pinv_mul_self_pinv_eq, sub_self]

/-- For an EP matrix `M`, `M.pinvᴴ * M * M.pinv = M.pinvᴴ`. -/
theorem IsEP.conjTranspose_pinv_mul_self_mul_pinv {M : Matrix m m 𝕜} (hM : M.IsEP) :
    M.pinvᴴ * M * M.pinv = M.pinvᴴ := by
  calc M.pinvᴴ * M * M.pinv = M.pinvᴴ * (M * M.pinv) := Matrix.mul_assoc _ _ _
    _ = M.pinvᴴ * (M.pinv * M)ᴴ := by rw [hM.eq, (isHermitian_pinv_mul M).eq]
    _ = (M.pinv * M * M.pinv)ᴴ := (conjTranspose_mul (M.pinv * M) M.pinv).symm
    _ = M.pinvᴴ := by rw [pinv_mul_self_mul_pinv]

end EPMatrices

/-! ### 5. Generalized Aitken Block Diagonalization (`lem:an-pp-aitken`) -/

section Aitken

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Unconditional generalized Aitken identity with `X = A₁₂ * A₂₂.pinv`, `Y = A₂₂.pinv * A₂₁`. -/
theorem blockUpperShear_mul_mul_blockLowerShear_pinv [DecidableEq m] [DecidableEq n]
    (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    blockUpperShear (-(A.toBlocks₁₂ * A.toBlocks₂₂.pinv)) * A *
        blockLowerShear (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) =
      fromBlocks A.schurComplement₂₂
        (A.toBlocks₁₂ * (1 - A.toBlocks₂₂.pinv * A.toBlocks₂₂))
        ((1 - A.toBlocks₂₂ * A.toBlocks₂₂.pinv) * A.toBlocks₂₁) A.toBlocks₂₂ := by
  conv_lhs => enter [1, 2]; rw [← fromBlocks_toBlocks A]
  rw [blockUpperShear_def, blockLowerShear_def, fromBlocks_multiply, fromBlocks_multiply,
    schurComplement₂₂_def]
  congr 1
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
    have hpinv : A.toBlocks₂₂.pinv * (A.toBlocks₂₂ * (A.toBlocks₂₂.pinv * A.toBlocks₂₁)) =
        A.toBlocks₂₂.pinv * A.toBlocks₂₁ := by
      simp only [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
    rw [hpinv]; abel
  · simp [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  · simp [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  · simp

/-- Under `ker A₂₂ ≤ ker A₁₂` and `ran A₂₁ ≤ ran A₂₂`, unitriangular shears using
`X = A₁₂ * A₂₂.pinv` and `Y = A₂₂.pinv * A₂₁` block-diagonalize `A`. -/
theorem blockUpperShear_mul_mul_blockLowerShear_pinv_of_ker_le_of_range_le
    [DecidableEq m] [DecidableEq n] {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin)
    (hrange : LinearMap.range A.toBlocks₂₁.mulVecLin ≤ LinearMap.range A.toBlocks₂₂.mulVecLin) :
    blockUpperShear (-(A.toBlocks₁₂ * A.toBlocks₂₂.pinv)) * A *
        blockLowerShear (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) =
      fromBlocks A.schurComplement₂₂ 0 0 A.toBlocks₂₂ := by
  rw [blockUpperShear_mul_mul_blockLowerShear_pinv,
    ker_mulVecLin_le_iff_mul_one_sub_pinv_mul_eq_zero.mp hker,
    range_mulVecLin_le_iff_one_sub_mul_pinv_mul_eq_zero.mp hrange]

/-- Reconstruction (`UDL` factorization) from generalized Aitken block diagonalization. -/
theorem eq_blockUpperShear_mul_fromBlocks_mul_blockLowerShear_of_ker_le_of_range_le
    [DecidableEq m] [DecidableEq n] {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin)
    (hrange : LinearMap.range A.toBlocks₂₁.mulVecLin ≤ LinearMap.range A.toBlocks₂₂.mulVecLin) :
    A = blockUpperShear (A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *
        fromBlocks A.schurComplement₂₂ 0 0 A.toBlocks₂₂ *
        blockLowerShear (A.toBlocks₂₂.pinv * A.toBlocks₂₁) := by
  conv_lhs => rw [← fromBlocks_toBlocks A]
  rw [schurComplement₂₂_eq_genSchurComplement₂₂]
  exact fromBlocks_eq_blockUpperShear_mul_blockLowerShear₂₂ A.toBlocks₁₁
    (ker_mulVecLin_le_iff_mul_pinv_mul_eq_self.mp hker)
    (range_mulVecLin_le_iff_mul_pinv_mul_eq_self.mp hrange)

/-- Uniqueness of diagonal blocks in generalized Aitken block diagonalization. -/
theorem eq_of_blockUpperShear_mul_mul_blockLowerShear [DecidableEq m] [DecidableEq n]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} {X : Matrix m n 𝕜} {Y : Matrix n m 𝕜}
    {W : Matrix m m 𝕜} {Z : Matrix n n 𝕜}
    (h : blockUpperShear (-X) * A * blockLowerShear (-Y) = fromBlocks W 0 0 Z) :
    Z = A.toBlocks₂₂ ∧ W = A.schurComplement₂₂ ∧
      A.toBlocks₁₂ = X * A.toBlocks₂₂ ∧ A.toBlocks₂₁ = A.toBlocks₂₂ * Y := by
  have hmul : A = blockUpperShear X * fromBlocks W 0 0 Z * blockLowerShear Y := by
    calc A = (blockUpperShear X * blockUpperShear (-X)) * A *
          (blockLowerShear (-Y) * blockLowerShear Y) := by
          rw [← blockUpperShear_add, add_neg_cancel, blockUpperShear_zero,
            ← blockLowerShear_add, neg_add_cancel, blockLowerShear_zero, Matrix.one_mul,
            Matrix.mul_one]
      _ = blockUpperShear X * (blockUpperShear (-X) * A * blockLowerShear (-Y)) *
          blockLowerShear Y := by simp only [Matrix.mul_assoc]
      _ = blockUpperShear X * fromBlocks W 0 0 Z * blockLowerShear Y := by rw [h]
  have hblk : A = fromBlocks (W + X * Z * Y) (X * Z) (Z * Y) Z := by
    rw [hmul, blockUpperShear_def, blockLowerShear_def, fromBlocks_multiply, fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  rcases ext_iff_blocks.mp hblk with ⟨h11, h12, h21, h22⟩
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂] at h11 h12 h21 h22
  refine ⟨h22.symm, ?_, h22 ▸ h12, h22 ▸ h21⟩
  rw [schurComplement₂₂_def, h11, h12, h21, h22]
  calc W = W + X * Z * Y - X * Z * Y := by abel
    _ = W + X * Z * Y - X * (Z * Z.pinv * Z) * Y := by rw [mul_pinv_mul_self]
    _ = W + X * Z * Y - X * Z * Z.pinv * (Z * Y) := by simp only [Matrix.mul_assoc]

/-- **Generalized Aitken block diagonalization**: unitriangular block diagonalization exists
if and only if `ker A.toBlocks₂₂ ≤ ker A.toBlocks₁₂` and `ran A.toBlocks₂₁ ≤ ran A.toBlocks₂₂`.
-/
theorem genAitken_eq_fromBlocks_iff [DecidableEq m] [DecidableEq n]
    (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    (∃ (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜) (W : Matrix m m 𝕜) (Z : Matrix n n 𝕜),
      blockUpperShear (-X) * A * blockLowerShear (-Y) = fromBlocks W 0 0 Z) ↔
      LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin ∧
        LinearMap.range A.toBlocks₂₁.mulVecLin ≤ LinearMap.range A.toBlocks₂₂.mulVecLin := by
  refine ⟨?_, fun ⟨hker, hrange⟩ ↦ ⟨_, _, _, _,
    blockUpperShear_mul_mul_blockLowerShear_pinv_of_ker_le_of_range_le hker hrange⟩⟩
  rintro ⟨X, Y, W, Z, h⟩
  obtain ⟨_, _, h12, h21⟩ := eq_of_blockUpperShear_mul_mul_blockLowerShear h
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢; rw [h12, ← mulVec_mulVec, hx, mulVec_zero]
  · rintro _ ⟨x, rfl⟩; rw [mulVecLin_apply, h21, ← mulVec_mulVec]; exact ⟨Y *ᵥ x, rfl⟩

end Aitken

/-! ### 6. Lifted Schur-Complement Realization (`prop:an-pp-schur-lift`) -/

section SchurLift

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]

/-- **Schur-complement realization of the signed principal pivot transform**:
`A.signedPrincipalPivot = A.principalPivotLift.schurComplement₂₂`. -/
theorem signedPrincipalPivot_eq_schurComplement₂₂_principalPivotLift
    (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    A.signedPrincipalPivot = A.principalPivotLift.schurComplement₂₂ := by
  rw [signedPrincipalPivot_def]
  conv_rhs =>
    rw [schurComplement₂₂_def, principalPivotLift_toBlocks₁₁, principalPivotLift_toBlocks₁₂,
      principalPivotLift_toBlocks₂₁, principalPivotLift_toBlocks₂₂, fromRows_mul,
      fromRows_mul_fromCols, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, zero_add]
  rw [schurComplement₂₂_def]
  simp only [sub_eq_add_neg, fromBlocks_inj, Matrix.mul_assoc, true_and]
  simp only [← Matrix.mul_assoc, pinv_mul_self_mul_pinv, and_self]

end SchurLift

/-! ### 7. Imaginary-Part Congruence and Passivity Preservation (`lem:an-pp-im-part`) -/

section PassivityPreservation

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- When `A.toBlocks₂₂` is EP, `A.schurComplement₂₂` is the congruence of `A` by
`fromRows 1 (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁))`. -/
theorem IsEP.schurComplement₂₂_eq_conj [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hEP : A.toBlocks₂₂.IsEP) :
    A.schurComplement₂₂ =
      (fromRows (1 : Matrix m m 𝕜) (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)))ᴴ * A *
        fromRows 1 (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) := by
  let Y := A.toBlocks₂₂.pinv * A.toBlocks₂₁
  have hcancel : Yᴴ * A.toBlocks₂₁ - Yᴴ * A.toBlocks₂₂ * Y = 0 := by
    calc Yᴴ * A.toBlocks₂₁ - Yᴴ * A.toBlocks₂₂ * Y
        = A.toBlocks₂₁ᴴ * A.toBlocks₂₂.pinvᴴ * A.toBlocks₂₁ -
            A.toBlocks₂₁ᴴ * (A.toBlocks₂₂.pinvᴴ * A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *
              A.toBlocks₂₁ := by simp only [Y, conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hEP.conjTranspose_pinv_mul_self_mul_pinv, sub_self]
  have hY : Yᴴ * A.toBlocks₂₂ * Y = Yᴴ * A.toBlocks₂₁ := (sub_eq_zero.mp hcancel).symm
  conv_rhs => enter [1, 2]; rw [← fromBlocks_toBlocks A]
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one, conjTranspose_neg,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  dsimp only [Y] at hY ⊢; simp only [Matrix.mul_assoc] at hY ⊢
  rw [← hY, schurComplement₂₂_def, Matrix.mul_assoc]; abel

/-- When `A.toBlocks₂₂` is EP, `A.schurComplement₂₂.imagPart` is congruent to `A.imagPart`. -/
theorem IsEP.imagPart_schurComplement₂₂ [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hEP : A.toBlocks₂₂.IsEP) :
    A.schurComplement₂₂.imagPart =
      ((fromRows (1 : Matrix m m 𝕜) (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁))).map
        (cplxEmbed 𝕜))ᴴ * A.imagPart *
        (fromRows (1 : Matrix m m 𝕜) (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁))).map (cplxEmbed 𝕜) := by
  rw [hEP.schurComplement₂₂_eq_conj, imagPart_conjTranspose_mul_mul]

/-- When `A.toBlocks₂₂` is EP, `A.signedPrincipalPivot` equals the congruence of
`A.principalPivotLift` by
`fromRows 1 (fromCols (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) A.toBlocks₂₂.pinv)`. -/
theorem IsEP.signedPrincipalPivot_eq_conj [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hEP : A.toBlocks₂₂.IsEP) :
    A.signedPrincipalPivot =
      (fromRows (1 : Matrix (m ⊕ n) (m ⊕ n) 𝕜)
        (fromCols (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) A.toBlocks₂₂.pinv))ᴴ *
        A.principalPivotLift *
        fromRows (1 : Matrix (m ⊕ n) (m ⊕ n) 𝕜)
          (fromCols (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) A.toBlocks₂₂.pinv) := by
  rw [signedPrincipalPivot_eq_schurComplement₂₂_principalPivotLift]
  have hEP' : A.principalPivotLift.toBlocks₂₂.IsEP := by rwa [principalPivotLift_toBlocks₂₂]
  have hY : -(A.principalPivotLift.toBlocks₂₂.pinv * A.principalPivotLift.toBlocks₂₁) =
      fromCols (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) A.toBlocks₂₂.pinv := by
    rw [principalPivotLift_toBlocks₂₂, principalPivotLift_toBlocks₂₁, Matrix.mul_fromCols,
      fromCols_neg, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
  simpa only [hY] using hEP'.schurComplement₂₂_eq_conj

/-- When `A.toBlocks₂₂` is EP, `A.signedPrincipalPivot.imagPart` is congruent to `A.imagPart`. -/
theorem IsEP.imagPart_signedPrincipalPivot [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hEP : A.toBlocks₂₂.IsEP) :
    A.signedPrincipalPivot.imagPart =
      ((fromBlocks (1 : Matrix m m 𝕜) 0 (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁))
        A.toBlocks₂₂.pinv).map (cplxEmbed 𝕜))ᴴ * A.imagPart *
        (fromBlocks (1 : Matrix m m 𝕜) 0 (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁))
          A.toBlocks₂₂.pinv).map (cplxEmbed 𝕜) := by
  classical
  let C₁ : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks 1 0 0 0
  let C₂ : Matrix (m ⊕ n) n 𝕜 := fromRows 0 1
  let C : Matrix (m ⊕ n) ((m ⊕ n) ⊕ n) 𝕜 := fromCols C₁ C₂
  let Y : Matrix n (m ⊕ n) 𝕜 := fromCols (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) A.toBlocks₂₂.pinv
  let X : Matrix ((m ⊕ n) ⊕ n) (m ⊕ n) 𝕜 := fromRows 1 Y
  let E : Matrix ((m ⊕ n) ⊕ n) ((m ⊕ n) ⊕ n) 𝕜 :=
    fromBlocks 0 (fromRows 0 (-(A.toBlocks₂₂.pinv * A.toBlocks₂₂)))
      (fromCols 0 (-(A.toBlocks₂₂ * A.toBlocks₂₂.pinv))) 0
  have hlift : A.principalPivotLift = Cᴴ * A * C + E := by
    have hC1 : C₁ᴴ * A * C₁ = fromBlocks A.toBlocks₁₁ 0 0 0 := by
      conv_lhs => enter [1, 2]; rw [← fromBlocks_toBlocks A]
      simp [C₁, fromBlocks_conjTranspose, fromBlocks_multiply]
    have hC12 : C₁ᴴ * A * C₂ = fromRows A.toBlocks₁₂ 0 := by
      conv_lhs => enter [1, 2]; rw [← fromBlocks_toBlocks A]
      simp [C₁, C₂, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_mul_fromRows]
    have hC21 : C₂ᴴ * A * C₁ = fromCols A.toBlocks₂₁ 0 := by
      conv_lhs => enter [1, 2]; rw [← fromBlocks_toBlocks A]
      simp [C₁, C₂, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks]
    have hC22 : C₂ᴴ * A * C₂ = A.toBlocks₂₂ := by
      conv_lhs => enter [1, 2]; rw [← fromBlocks_toBlocks A]
      simp [C₂, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
    rw [show Cᴴ = fromRows C₁ᴴ C₂ᴴ from conjTranspose_fromCols_eq_fromRows_conjTranspose C₁ C₂,
      fromRows_mul, fromRows_mul_fromCols, hC1, hC12, hC21, hC22, principalPivotLift_def,
      fromBlocks_add]
    simp only [add_zero, fromBlocks_inj, true_and]
    exact ⟨by ext (_ | _) _ <;> simp, by ext _ (_ | _) <;> simp, trivial⟩
  have hE_herm : E.IsHermitian := by
    rw [IsHermitian]
    simp only [E, fromBlocks_conjTranspose, conjTranspose_zero,
      conjTranspose_fromCols_eq_fromRows_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_neg,
      (isHermitian_pinv_mul A.toBlocks₂₂).eq, hEP.eq]
  have hCX : C * X =
      fromBlocks (1 : Matrix m m 𝕜) 0 (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) A.toBlocks₂₂.pinv := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, show C₁ = fromBlocks 1 0 0 0 from rfl,
      show C₂ * Y = fromBlocks 0 0 (-(A.toBlocks₂₂.pinv * A.toBlocks₂₁)) A.toBlocks₂₂.pinv from by
        simp [C₂, Y],
      fromBlocks_add]
    simp
  have hIm_lift : A.principalPivotLift.imagPart =
      (C.map (cplxEmbed 𝕜))ᴴ * A.imagPart * C.map (cplxEmbed 𝕜) := by
    rw [hlift, imagPart_add, hE_herm.imagPart_eq_zero, add_zero, imagPart_conjTranspose_mul_mul]
  have hEP' : A.principalPivotLift.toBlocks₂₂.IsEP := by rwa [principalPivotLift_toBlocks₂₂]
  have hY' : -(A.principalPivotLift.toBlocks₂₂.pinv * A.principalPivotLift.toBlocks₂₁) = Y := by
    rw [principalPivotLift_toBlocks₂₂, principalPivotLift_toBlocks₂₁, Matrix.mul_fromCols,
      fromCols_neg, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
  calc A.signedPrincipalPivot.imagPart
      = A.principalPivotLift.schurComplement₂₂.imagPart := by
        rw [signedPrincipalPivot_eq_schurComplement₂₂_principalPivotLift]
    _ = (X.map (cplxEmbed 𝕜))ᴴ * ((C.map (cplxEmbed 𝕜))ᴴ * A.imagPart * C.map (cplxEmbed 𝕜)) *
          X.map (cplxEmbed 𝕜) := by
        rw [hEP'.imagPart_schurComplement₂₂, hY', ← show X = fromRows 1 Y from rfl, hIm_lift]
    _ = ((C * X).map (cplxEmbed 𝕜))ᴴ * A.imagPart * (C * X).map (cplxEmbed 𝕜) := by
        rw [Matrix.map_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hCX]

/-- Any square matrix with positive-semidefinite imaginary part is an EP matrix. -/
theorem IsEP.of_imagPart_posSemidef [Fintype m] {M : Matrix m m 𝕜} (hM : 0 ≤ M.imagPart) :
    M.IsEP := by
  have hM_psd : M.imagPart.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hM
  let M_C : Matrix m m ℂ := M.map (cplxEmbed 𝕜)
  let H : Matrix m m ℂ := ((2 : ℂ)⁻¹) • (M_C + M_Cᴴ)
  have hH : H.IsHermitian := by
    rw [IsHermitian]; simp [H, conjTranspose_smul, conjTranspose_add, add_comm]
  have hdecomp : M_C = H + Complex.I • M.imagPart := by
    ext i j
    simp only [H, M_C, imagPart_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      conjTranspose_apply, smul_eq_mul]
    field_simp [Complex.I_ne_zero]; ring
  have hker_le : LinearMap.ker M.mulVecLin ≤ LinearMap.ker Mᴴ.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    let vC : m → ℂ := fun i ↦ cplxEmbed 𝕜 (v i)
    have hvC : M_C *ᵥ vC = 0 := by
      ext i
      have h0 : cplxEmbed 𝕜 ((M *ᵥ v) i) = 0 := by rw [hv, Pi.zero_apply, map_zero]
      simpa only [M_C, vC, mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
        Pi.zero_apply] using h0
    have hdot' : star vC ⬝ᵥ (H *ᵥ vC) + Complex.I * (star vC ⬝ᵥ (M.imagPart *ᵥ vC)) = 0 := by
      have hdot : star vC ⬝ᵥ (M_C *ᵥ vC) = 0 := by rw [hvC, dotProduct_zero]
      simpa only [hdecomp, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul] using hdot
    have hH_im : (star vC ⬝ᵥ (H *ᵥ vC)).im = 0 := hH.im_star_dotProduct_mulVec_self vC
    have hK_im : (star vC ⬝ᵥ (M.imagPart *ᵥ vC)).im = 0 :=
      (Complex.nonneg_iff.mp (hM_psd.dotProduct_mulVec_nonneg vC)).2.symm
    have hK_re : (star vC ⬝ᵥ (M.imagPart *ᵥ vC)).re = 0 := by
      have him0 := congrArg Complex.im hdot'
      rwa [Complex.add_im, hH_im, zero_add, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add] at him0
    have hK_mul : M.imagPart *ᵥ vC = 0 :=
      hM_psd.dotProduct_mulVec_zero_iff.mp (Complex.ext hK_re hK_im)
    have hH_mul : H *ᵥ vC = 0 := by
      have h' : H *ᵥ vC + Complex.I • (M.imagPart *ᵥ vC) = 0 := by
        simpa only [hdecomp, add_mulVec, smul_mulVec] using hvC
      rwa [hK_mul, smul_zero, add_zero] at h'
    have hconj : M_Cᴴ = H - Complex.I • M.imagPart := by
      ext i j; simp [H, M_C, imagPart_def, conjTranspose_apply]
      field_simp [Complex.I_ne_zero]; rw [sq, Complex.I_mul_I]; ring
    have hM_star_mul : M_Cᴴ *ᵥ vC = 0 := by
      rw [hconj, sub_mulVec, smul_mulVec Complex.I M.imagPart vC, hH_mul, hK_mul, smul_zero,
        sub_zero]
    ext i; apply cplxEmbed_injective 𝕜
    simpa only [M_C, vC, map_cplxEmbed_conjTranspose, mulVec, dotProduct, Matrix.map_apply,
      map_sum, map_mul, Pi.zero_apply, map_zero] using congrFun hM_star_mul i
  have hrank : Module.finrank 𝕜 (LinearMap.ker M.mulVecLin) =
      Module.finrank 𝕜 (LinearMap.ker Mᴴ.mulVecLin) := by
    have h1 := M.mulVecLin.finrank_range_add_finrank_ker
    have h2 := Mᴴ.mulVecLin.finrank_range_add_finrank_ker
    have hr : Module.finrank 𝕜 (LinearMap.range Mᴴ.mulVecLin) =
        Module.finrank 𝕜 (LinearMap.range M.mulVecLin) := by
      rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, Matrix.finrank_span_range_col,
        Matrix.finrank_span_range_col, M.rank_conjTranspose_of_field]
    omega
  exact (isEP_iff_ker_eq_ker_conjTranspose M).mpr (Submodule.eq_of_le_of_finrank_eq hker_le hrank)

/-- If `0 ≤ A.imagPart`, then `0 ≤ A.schurComplement₂₂.imagPart`. -/
theorem schurComplement₂₂_imagPart_posSemidef_of_posSemidef [Finite m] [Fintype n]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : 0 ≤ A.imagPart) : 0 ≤ A.schurComplement₂₂.imagPart := by
  classical
  let _ := Fintype.ofFinite m
  have h22 : 0 ≤ A.toBlocks₂₂.imagPart :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.nonneg_iff_posSemidef.mp hA).imagPart_toBlocks₂₂
  rw [(IsEP.of_imagPart_posSemidef h22).imagPart_schurComplement₂₂]
  exact Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hA).conjTranspose_mul_mul_same _)

/-- If `0 ≤ A.imagPart`, then `0 ≤ A.signedPrincipalPivot.imagPart`. -/
theorem signedPrincipalPivot_imagPart_posSemidef_of_posSemidef [Finite m] [Fintype n]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : 0 ≤ A.imagPart) :
    0 ≤ A.signedPrincipalPivot.imagPart := by
  classical
  let _ := Fintype.ofFinite m
  have h22 : 0 ≤ A.toBlocks₂₂.imagPart :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.nonneg_iff_posSemidef.mp hA).imagPart_toBlocks₂₂
  rw [(IsEP.of_imagPart_posSemidef h22).imagPart_signedPrincipalPivot]
  exact Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hA).conjTranspose_mul_mul_same _)

end PassivityPreservation

/-! ### 8. Difference Schur-Complement Identity (`prop:an-pp-diff-schur`) -/

section DiffSchur

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]

/-- First inclusion of `prop:an-pp-diff-schur`: under `ran A₂₂ = ran B₂₂` and
`ker (B₂₂ - A₂₂) ≤ ker (B₁₂ - A₁₂)`, one has
`ker (A₂₂⁺ - B₂₂⁺) ≤ ker (B₁₂ B₂₂⁺ - A₁₂ A₂₂⁺)`. -/
theorem ker_pinv_sub_pinv_le_of_ker_eq {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hrange : LinearMap.range A.toBlocks₂₂.mulVecLin = LinearMap.range B.toBlocks₂₂.mulVecLin)
    (hker_diff : LinearMap.ker (B.toBlocks₂₂ - A.toBlocks₂₂).mulVecLin ≤
      LinearMap.ker (B.toBlocks₁₂ - A.toBlocks₁₂).mulVecLin) :
    LinearMap.ker (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv).mulVecLin ≤
      LinearMap.ker (B.toBlocks₁₂ * B.toBlocks₂₂.pinv -
        A.toBlocks₁₂ * A.toBlocks₂₂.pinv).mulVecLin := by
  have hP := mul_pinv_eq_of_range_eq hrange
  intro x hx
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, sub_eq_zero] at hx
  have hker_mem : A.toBlocks₂₂.pinv *ᵥ x ∈
      LinearMap.ker (B.toBlocks₂₂ - A.toBlocks₂₂).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    calc (B.toBlocks₂₂ - A.toBlocks₂₂) *ᵥ (A.toBlocks₂₂.pinv *ᵥ x)
        = B.toBlocks₂₂ *ᵥ (B.toBlocks₂₂.pinv *ᵥ x) -
            A.toBlocks₂₂ *ᵥ (A.toBlocks₂₂.pinv *ᵥ x) := by rw [sub_mulVec, hx]
      _ = (B.toBlocks₂₂ * B.toBlocks₂₂.pinv) *ᵥ x -
            (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x := by rw [mulVec_mulVec, mulVec_mulVec]
      _ = 0 := by rw [hP, sub_self]
  have hB12 := hker_diff hker_mem
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec] at hB12 ⊢
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← hx]; exact hB12

variable [Fintype m]

/-- Second inclusion of `prop:an-pp-diff-schur`: under `ker A₂₂ = ker B₂₂` and
`ran (B₂₁ - A₂₁) ≤ ran (B₂₂ - A₂₂)`, one has
`ran (B₂₂⁺ B₂₁ - A₂₂⁺ A₂₁) ≤ ran (A₂₂⁺ - B₂₂⁺)`. -/
theorem range_pinv_mul_sub_le_of_range_eq {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin)
    (hrange_diff : LinearMap.range (B.toBlocks₂₁ - A.toBlocks₂₁).mulVecLin ≤
      LinearMap.range (B.toBlocks₂₂ - A.toBlocks₂₂).mulVecLin) :
    LinearMap.range (B.toBlocks₂₂.pinv * B.toBlocks₂₁ -
        A.toBlocks₂₂.pinv * A.toBlocks₂₁).mulVecLin ≤
      LinearMap.range (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv).mulVecLin := by
  have hrange_adj :
      LinearMap.range Aᴴ.toBlocks₂₂.mulVecLin = LinearMap.range Bᴴ.toBlocks₂₂.mulVecLin := by
    change LinearMap.range A.toBlocks₂₂ᴴ.mulVecLin = LinearMap.range B.toBlocks₂₂ᴴ.mulVecLin
    exact le_antisymm
      ((ker_mulVecLin_le_iff_range_conjTranspose_le (A := B.toBlocks₂₂)
        (B := A.toBlocks₂₂)).mp hker.symm.le)
      ((ker_mulVecLin_le_iff_range_conjTranspose_le (A := A.toBlocks₂₂)
        (B := B.toBlocks₂₂)).mp hker.le)
  have hker_adj :
      LinearMap.ker (Bᴴ.toBlocks₂₂ - Aᴴ.toBlocks₂₂).mulVecLin ≤
        LinearMap.ker (Bᴴ.toBlocks₁₂ - Aᴴ.toBlocks₁₂).mulVecLin := by
    change LinearMap.ker (B.toBlocks₂₂ᴴ - A.toBlocks₂₂ᴴ).mulVecLin ≤
      LinearMap.ker (B.toBlocks₂₁ᴴ - A.toBlocks₂₁ᴴ).mulVecLin
    rw [← conjTranspose_sub, ← conjTranspose_sub]
    exact range_mulVecLin_le_iff_ker_conjTranspose_le.mp hrange_diff
  have hk := ker_pinv_sub_pinv_le_of_ker_eq hrange_adj hker_adj
  change LinearMap.ker (A.toBlocks₂₂ᴴ.pinv - B.toBlocks₂₂ᴴ.pinv).mulVecLin ≤
    LinearMap.ker (B.toBlocks₂₁ᴴ * B.toBlocks₂₂ᴴ.pinv -
      A.toBlocks₂₁ᴴ * A.toBlocks₂₂ᴴ.pinv).mulVecLin at hk
  rw [pinv_conjTranspose, pinv_conjTranspose, ← conjTranspose_sub, ← conjTranspose_mul,
    ← conjTranspose_mul, ← conjTranspose_sub] at hk
  exact range_mulVecLin_le_iff_ker_conjTranspose_le.mpr hk

private lemma pinv_mul_sub_pinv_absorption {A₂₂ B₂₂ : Matrix n n 𝕜}
    (hker : LinearMap.ker A₂₂.mulVecLin = LinearMap.ker B₂₂.mulVecLin)
    (hrange : LinearMap.range A₂₂.mulVecLin = LinearMap.range B₂₂.mulVecLin) :
    B₂₂.pinv * B₂₂ * (B₂₂ - A₂₂).pinv = (B₂₂ - A₂₂).pinv ∧
      (B₂₂ - A₂₂).pinv * B₂₂ * B₂₂.pinv = (B₂₂ - A₂₂).pinv := by
  let P := A₂₂.pinv; let Q := B₂₂.pinv; let D := B₂₂ - A₂₂
  have hPQ_r : P * A₂₂ = Q * B₂₂ := pinv_mul_eq_of_ker_eq hker
  have hPQ_l : A₂₂ * P = B₂₂ * Q := mul_pinv_eq_of_range_eq hrange
  have hDl : B₂₂ * Q * D = D := by
    calc B₂₂ * Q * (B₂₂ - A₂₂) = B₂₂ * Q * B₂₂ - B₂₂ * Q * A₂₂ := Matrix.mul_sub _ _ _
      _ = B₂₂ - A₂₂ * P * A₂₂ := by rw [mul_pinv_mul_self, ← hPQ_l]
      _ = D := by rw [mul_pinv_mul_self]
  have hDr : D * Q * B₂₂ = D := by
    calc (B₂₂ - A₂₂) * Q * B₂₂ = B₂₂ * Q * B₂₂ - A₂₂ * (Q * B₂₂) := by
          rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc A₂₂ Q B₂₂]
      _ = B₂₂ - A₂₂ * (P * A₂₂) := by rw [mul_pinv_mul_self, ← hPQ_r]
      _ = D := by rw [← Matrix.mul_assoc, mul_pinv_mul_self]
  refine ⟨?_, ?_⟩
  · have hD_adj : (Q * B₂₂) * Dᴴ = Dᴴ := by
      have ht := congrArg Matrix.conjTranspose hDr
      rwa [conjTranspose_mul, conjTranspose_mul, ← Matrix.mul_assoc,
        ← conjTranspose_mul Q B₂₂, (isHermitian_pinv_mul B₂₂).eq] at ht
    have hD_left : D.pinv = (D.pinv * D)ᴴ * D.pinv := by
      rw [(isHermitian_pinv_mul D).eq, pinv_mul_self_mul_pinv]
    calc Q * B₂₂ * D.pinv
        = (Q * B₂₂) * ((D.pinv * D)ᴴ * D.pinv) := by conv_lhs => rw [hD_left]
      _ = ((Q * B₂₂) * Dᴴ) * D.pinvᴴ * D.pinv := by rw [conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = (D.pinv * D)ᴴ * D.pinv := by rw [hD_adj, conjTranspose_mul]
      _ = D.pinv := hD_left.symm
  · have hD_adj : Dᴴ * (B₂₂ * Q) = Dᴴ := by
      have ht := congrArg Matrix.conjTranspose hDl
      rwa [conjTranspose_mul, (isHermitian_mul_pinv B₂₂).eq] at ht
    have hD_right : D.pinv = D.pinv * (D * D.pinv)ᴴ := by
      rw [(isHermitian_mul_pinv D).eq, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
    calc D.pinv * B₂₂ * Q
        = D.pinv * D.pinvᴴ * (Dᴴ * (B₂₂ * Q)) := by
          (conv_lhs => rw [hD_right, conjTranspose_mul]); simp only [Matrix.mul_assoc]
      _ = D.pinv * (D * D.pinv)ᴴ := by rw [hD_adj, Matrix.mul_assoc, ← conjTranspose_mul]
      _ = D.pinv := hD_right.symm

/-- Quadratic pseudoinverse difference identity (`prop:an-pp-diff-schur`(2)). -/
theorem quad_pinv_sub_pinv_eq {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin)
    (hrange : LinearMap.range A.toBlocks₂₂.mulVecLin = LinearMap.range B.toBlocks₂₂.mulVecLin)
    (hker_diff : LinearMap.ker (B.toBlocks₂₂ - A.toBlocks₂₂).mulVecLin ≤
      LinearMap.ker (B.toBlocks₁₂ - A.toBlocks₁₂).mulVecLin)
    (hrange_diff : LinearMap.range (B.toBlocks₂₁ - A.toBlocks₂₁).mulVecLin ≤
      LinearMap.range (B.toBlocks₂₂ - A.toBlocks₂₂).mulVecLin) :
    (A.toBlocks₁₂ * A.toBlocks₂₂.pinv - B.toBlocks₁₂ * B.toBlocks₂₂.pinv) *
        (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv).pinv *
        (A.toBlocks₂₂.pinv * A.toBlocks₂₁ - B.toBlocks₂₂.pinv * B.toBlocks₂₁) =
      (A.toBlocks₁₂ * A.toBlocks₂₂.pinv - B.toBlocks₁₂ * B.toBlocks₂₂.pinv) *
        (A.toBlocks₂₂ + A.toBlocks₂₂ * (B.toBlocks₂₂ - A.toBlocks₂₂).pinv * A.toBlocks₂₂) *
        (A.toBlocks₂₂.pinv * A.toBlocks₂₁ - B.toBlocks₂₂.pinv * B.toBlocks₂₁) := by
  let P := A.toBlocks₂₂.pinv; let Q := B.toBlocks₂₂.pinv; let D := B.toBlocks₂₂ - A.toBlocks₂₂
  have hPQ_r : P * A.toBlocks₂₂ = Q * B.toBlocks₂₂ := pinv_mul_eq_of_ker_eq hker
  have hPQ_l : A.toBlocks₂₂ * P = B.toBlocks₂₂ * Q := mul_pinv_eq_of_range_eq hrange
  have hmid : (P - Q) * (A.toBlocks₂₂ + A.toBlocks₂₂ * D.pinv * A.toBlocks₂₂) * (P - Q) =
      P - Q := by
    have ht1 : (P - Q) * A.toBlocks₂₂ * (P - Q) = P - Q - Q + Q * A.toBlocks₂₂ * Q := by
      have hP1 : P * A.toBlocks₂₂ * P = P := pinv_mul_self_mul_pinv _
      have hQ1 : Q * A.toBlocks₂₂ * P = Q := by
        rw [Matrix.mul_assoc, hPQ_l, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
      have hQ2 : P * A.toBlocks₂₂ * Q = Q := by rw [hPQ_r, pinv_mul_self_mul_pinv]
      simp only [Matrix.sub_mul, Matrix.mul_sub, hP1, hQ1, hQ2]; abel
    have ht2 : (P - Q) * (A.toBlocks₂₂ * D.pinv * A.toBlocks₂₂) * (P - Q) =
        Q - Q * A.toBlocks₂₂ * Q := by
      have hQD : (P - Q) * A.toBlocks₂₂ = Q * D := by rw [Matrix.sub_mul, hPQ_r, Matrix.mul_sub]
      have hDQ : A.toBlocks₂₂ * (P - Q) = D * Q := by rw [Matrix.mul_sub, hPQ_l, Matrix.sub_mul]
      calc (P - Q) * (A.toBlocks₂₂ * D.pinv * A.toBlocks₂₂) * (P - Q)
          = ((P - Q) * A.toBlocks₂₂) * D.pinv * (A.toBlocks₂₂ * (P - Q)) := by
            simp only [Matrix.mul_assoc]
        _ = Q * (D * D.pinv * D) * Q := by rw [hQD, hDQ]; simp only [Matrix.mul_assoc]
        _ = Q - Q * A.toBlocks₂₂ * Q := by
            rw [mul_pinv_mul_self, Matrix.mul_sub, Matrix.sub_mul, pinv_mul_self_mul_pinv]
    rw [Matrix.mul_add, Matrix.add_mul, ht1, ht2]; abel
  have hk_inc : LinearMap.ker (P - Q).mulVecLin ≤
      LinearMap.ker (A.toBlocks₁₂ * P - B.toBlocks₁₂ * Q).mulVecLin := by
    have hk0 := ker_pinv_sub_pinv_le_of_ker_eq hrange hker_diff; intro x hx
    rw [← neg_sub (B.toBlocks₁₂ * Q) (A.toBlocks₁₂ * P), LinearMap.mem_ker, mulVecLin_apply,
      neg_mulVec, neg_eq_zero]
    exact hk0 hx
  have hr_inc : LinearMap.range (P * A.toBlocks₂₁ - Q * B.toBlocks₂₁).mulVecLin ≤
      LinearMap.range (P - Q).mulVecLin := by
    have hr0 := range_pinv_mul_sub_le_of_range_eq hker hrange_diff; rintro _ ⟨x, rfl⟩
    rw [← neg_sub (Q * B.toBlocks₂₁) (P * A.toBlocks₂₁), mulVecLin_apply, neg_mulVec]
    exact Submodule.neg_mem _ (hr0 ⟨x, rfl⟩)
  have hL := ker_mulVecLin_le_iff_mul_pinv_mul_eq_self.mp hk_inc
  have hR := range_mulVecLin_le_iff_mul_pinv_mul_eq_self.mp hr_inc
  have hmid' : P - Q = (P - Q) * (A.toBlocks₂₂ + A.toBlocks₂₂ * D.pinv * A.toBlocks₂₂) * (P - Q) :=
    hmid.symm
  calc (A.toBlocks₁₂ * P - B.toBlocks₁₂ * Q) * (P - Q).pinv * (P * A.toBlocks₂₁ - Q * B.toBlocks₂₁)
      = ((A.toBlocks₁₂ * P - B.toBlocks₁₂ * Q) * (P - Q).pinv) * (P - Q) *
          ((P - Q).pinv * (P * A.toBlocks₂₁ - Q * B.toBlocks₂₁)) := by
        have hp := (P - Q).pinv_mul_self_mul_pinv
        (conv_lhs => enter [1, 2]; rw [← hp]); simp only [Matrix.mul_assoc]
    _ = ((A.toBlocks₁₂ * P - B.toBlocks₁₂ * Q) * (P - Q).pinv * (P - Q)) *
          (A.toBlocks₂₂ + A.toBlocks₂₂ * D.pinv * A.toBlocks₂₂) *
          ((P - Q) * (P - Q).pinv * (P * A.toBlocks₂₁ - Q * B.toBlocks₂₁)) := by
        (conv_lhs => enter [1, 2]; rw [hmid']); simp only [Matrix.mul_assoc]
    _ = (A.toBlocks₁₂ * P - B.toBlocks₁₂ * Q) *
          (A.toBlocks₂₂ + A.toBlocks₂₂ * D.pinv * A.toBlocks₂₂) *
          (P * A.toBlocks₂₁ - Q * B.toBlocks₂₁) := by rw [hL, hR]

/-- **Difference Schur-complement identity** (`prop:an-pp-diff-schur`). -/
theorem schurComplement₂₂_sub_eq_sub_schurComplement₂₂ {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin)
    (hrange : LinearMap.range A.toBlocks₂₂.mulVecLin = LinearMap.range B.toBlocks₂₂.mulVecLin)
    (hker_diff : LinearMap.ker (B.toBlocks₂₂ - A.toBlocks₂₂).mulVecLin ≤
      LinearMap.ker (B.toBlocks₁₂ - A.toBlocks₁₂).mulVecLin)
    (hrange_diff : LinearMap.range (B.toBlocks₂₁ - A.toBlocks₂₁).mulVecLin ≤
      LinearMap.range (B.toBlocks₂₂ - A.toBlocks₂₂).mulVecLin) :
    (B - A).schurComplement₂₂ = B.schurComplement₂₂ - A.schurComplement₂₂ -
      (B.toBlocks₁₂ * B.toBlocks₂₂.pinv - A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *
        (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv).pinv *
        (B.toBlocks₂₂.pinv * B.toBlocks₂₁ - A.toBlocks₂₂.pinv * A.toBlocks₂₁) := by
  let P := A.toBlocks₂₂.pinv; let Q := B.toBlocks₂₂.pinv; let D := B.toBlocks₂₂ - A.toBlocks₂₂
  have hPQ_r : P * A.toBlocks₂₂ = Q * B.toBlocks₂₂ := pinv_mul_eq_of_ker_eq hker
  have hPQ_l : A.toBlocks₂₂ * P = B.toBlocks₂₂ * Q := mul_pinv_eq_of_range_eq hrange
  obtain ⟨hQBD, hDBQ⟩ := pinv_mul_sub_pinv_absorption hker hrange
  have hPD : P * A.toBlocks₂₂ * D.pinv = D.pinv := by rw [hPQ_r, hQBD]
  have hDP : D.pinv * A.toBlocks₂₂ * P = D.pinv := by
    rw [Matrix.mul_assoc, hPQ_l, ← Matrix.mul_assoc, hDBQ]
  have hker_abs := ker_mulVecLin_le_iff_mul_pinv_mul_eq_self.mp hker_diff
  have hrange_abs := range_mulVecLin_le_iff_mul_pinv_mul_eq_self.mp hrange_diff
  have hQ : Q * A.toBlocks₂₂ * D.pinv = D.pinv - Q * (D * D.pinv) := by
    calc Q * A.toBlocks₂₂ * D.pinv = Q * (B.toBlocks₂₂ - D) * D.pinv := by rw [sub_sub_cancel]
      _ = D.pinv - Q * (D * D.pinv) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, hQBD, Matrix.mul_assoc Q]
  have hQ' : D.pinv * A.toBlocks₂₂ * Q = D.pinv - D.pinv * D * Q := by
    calc D.pinv * A.toBlocks₂₂ * Q = D.pinv * (B.toBlocks₂₂ - D) * Q := by rw [sub_sub_cancel]
      _ = D.pinv - D.pinv * D * Q := by rw [Matrix.mul_sub, Matrix.sub_mul, hDBQ]
  have hLD : (B.toBlocks₁₂ * Q - A.toBlocks₁₂ * P) * A.toBlocks₂₂ * D.pinv * D =
      (B.toBlocks₁₂ - A.toBlocks₁₂) - B.toBlocks₁₂ * Q * D := by
    have h_in : (B.toBlocks₁₂ * Q - A.toBlocks₁₂ * P) * A.toBlocks₂₂ * D.pinv =
        (B.toBlocks₁₂ - A.toBlocks₁₂) * D.pinv - B.toBlocks₁₂ * Q * (D * D.pinv) := by
      calc (B.toBlocks₁₂ * Q - A.toBlocks₁₂ * P) * A.toBlocks₂₂ * D.pinv
          = B.toBlocks₁₂ * (Q * A.toBlocks₂₂ * D.pinv) -
              A.toBlocks₁₂ * (P * A.toBlocks₂₂ * D.pinv) := by
            simp [Matrix.sub_mul, Matrix.mul_assoc]
        _ = (B.toBlocks₁₂ - A.toBlocks₁₂) * D.pinv - B.toBlocks₁₂ * Q * (D * D.pinv) := by
            rw [hQ, hPD]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [h_in, Matrix.sub_mul, hker_abs, Matrix.mul_assoc B.toBlocks₁₂ Q,
      Matrix.mul_assoc B.toBlocks₁₂ (Q * (D * D.pinv)), Matrix.mul_assoc Q, mul_pinv_mul_self,
      ← Matrix.mul_assoc]
  have hDR : D * D.pinv * A.toBlocks₂₂ * (Q * B.toBlocks₂₁ - P * A.toBlocks₂₁) =
      (B.toBlocks₂₁ - A.toBlocks₂₁) - D * Q * B.toBlocks₂₁ := by
    have h_in : D.pinv * A.toBlocks₂₂ * (Q * B.toBlocks₂₁ - P * A.toBlocks₂₁) =
        D.pinv * (B.toBlocks₂₁ - A.toBlocks₂₁) - (D.pinv * D) * Q * B.toBlocks₂₁ := by
      calc D.pinv * A.toBlocks₂₂ * (Q * B.toBlocks₂₁ - P * A.toBlocks₂₁)
          = (D.pinv * A.toBlocks₂₂ * Q) * B.toBlocks₂₁ -
              (D.pinv * A.toBlocks₂₂ * P) * A.toBlocks₂₁ := by
            simp [Matrix.mul_sub, Matrix.mul_assoc]
        _ = D.pinv * (B.toBlocks₂₁ - A.toBlocks₂₁) - (D.pinv * D) * Q * B.toBlocks₂₁ := by
            rw [hQ', hDP]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [Matrix.mul_assoc D, Matrix.mul_assoc D (D.pinv * A.toBlocks₂₂), h_in, Matrix.mul_sub]
    simp only [← Matrix.mul_assoc]; rw [hrange_abs, mul_pinv_mul_self]
  have hterm2 : (B.toBlocks₁₂ * Q - A.toBlocks₁₂ * P) * (A.toBlocks₂₂ * D.pinv * A.toBlocks₂₂) *
      (Q * B.toBlocks₂₁ - P * A.toBlocks₂₁) =
      (B.toBlocks₁₂ - A.toBlocks₁₂) * D.pinv * (B.toBlocks₂₁ - A.toBlocks₂₁) -
        (B.toBlocks₁₂ - A.toBlocks₁₂) * Q * B.toBlocks₂₁ -
        B.toBlocks₁₂ * Q * (B.toBlocks₂₁ - A.toBlocks₂₁) +
        B.toBlocks₁₂ * Q * B.toBlocks₂₁ - B.toBlocks₁₂ * Q * A.toBlocks₂₂ * Q * B.toBlocks₂₁ := by
    have hp' : D.pinv = (D.pinv * D) * D.pinv * (D * D.pinv) := by
      calc D.pinv = D.pinv * (D * D.pinv) := by rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
        _ = (D.pinv * D) * D.pinv * (D * D.pinv) := by rw [pinv_mul_self_mul_pinv]
    have hmid_d : (B.toBlocks₁₂ * Q - A.toBlocks₁₂ * P) * (A.toBlocks₂₂ * D.pinv * A.toBlocks₂₂) *
        (Q * B.toBlocks₂₁ - P * A.toBlocks₂₁) =
        ((B.toBlocks₁₂ * Q - A.toBlocks₁₂ * P) * A.toBlocks₂₂ * D.pinv * D) * D.pinv *
          (D * D.pinv * A.toBlocks₂₂ * (Q * B.toBlocks₂₁ - P * A.toBlocks₂₁)) := by
      (conv_lhs => enter [1, 2, 1, 2]; rw [hp']); simp only [Matrix.mul_assoc]
    rw [hmid_d, hLD, hDR]
    let L₁ := (B.toBlocks₁₂ - A.toBlocks₁₂) * D.pinv; let L₂ := B.toBlocks₁₂ * Q * D * D.pinv
    let R₁ := B.toBlocks₂₁ - A.toBlocks₂₁; let R₂ := D * Q * B.toBlocks₂₁
    have hsplit : ((B.toBlocks₁₂ - A.toBlocks₁₂) - B.toBlocks₁₂ * Q * D) * D.pinv * (R₁ - R₂) =
        L₁ * R₁ - L₁ * R₂ - (L₂ * R₁ - L₂ * R₂) := by
      dsimp only [L₁, L₂, R₁, R₂]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    have hl1r2 : L₁ * R₂ = (B.toBlocks₁₂ - A.toBlocks₁₂) * Q * B.toBlocks₂₁ := by
      dsimp only [L₁, R₂]; simp only [← Matrix.mul_assoc]; rw [hker_abs]
    have hl2r1 : L₂ * R₁ = B.toBlocks₁₂ * Q * (B.toBlocks₂₁ - A.toBlocks₂₁) := by
      dsimp only [L₂, R₁]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D D.pinv, hrange_abs]
    have hl2r2 : L₂ * R₂ =
        B.toBlocks₁₂ * Q * B.toBlocks₂₁ - B.toBlocks₁₂ * Q * A.toBlocks₂₂ * Q * B.toBlocks₂₁ := by
      calc L₂ * R₂ = B.toBlocks₁₂ * Q * (D * D.pinv * D) * Q * B.toBlocks₂₁ := by
            simp only [L₂, R₂, Matrix.mul_assoc]
        _ = B.toBlocks₁₂ * (Q * B.toBlocks₂₂ * Q) * B.toBlocks₂₁ -
              B.toBlocks₁₂ * Q * A.toBlocks₂₂ * Q * B.toBlocks₂₁ := by
            rw [mul_pinv_mul_self, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
        _ = B.toBlocks₁₂ * Q * B.toBlocks₂₁ -
              B.toBlocks₁₂ * Q * A.toBlocks₂₂ * Q * B.toBlocks₂₁ := by rw [pinv_mul_self_mul_pinv]
    rw [hsplit, hl1r2, hl2r1, hl2r2]; dsimp only [L₁, R₁]; simp only [Matrix.mul_assoc]; abel
  have hterm1 : (B.toBlocks₁₂ * Q - A.toBlocks₁₂ * P) * A.toBlocks₂₂ *
      (Q * B.toBlocks₂₁ - P * A.toBlocks₂₁) =
      B.toBlocks₁₂ * Q * A.toBlocks₂₂ * Q * B.toBlocks₂₁ - A.toBlocks₁₂ * Q * B.toBlocks₂₁ -
        B.toBlocks₁₂ * Q * A.toBlocks₂₁ + A.toBlocks₁₂ * P * A.toBlocks₂₁ := by
    have hP1 : P * A.toBlocks₂₂ * P = P := pinv_mul_self_mul_pinv _
    have hP2 : P * A.toBlocks₂₂ * Q = Q := by rw [hPQ_r, pinv_mul_self_mul_pinv]
    have hQ1 : Q * A.toBlocks₂₂ * P = Q := by
      rw [Matrix.mul_assoc, hPQ_l, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
    calc (B.toBlocks₁₂ * Q - A.toBlocks₁₂ * P) * A.toBlocks₂₂ *
            (Q * B.toBlocks₂₁ - P * A.toBlocks₂₁)
        = B.toBlocks₁₂ * Q * A.toBlocks₂₂ * Q * B.toBlocks₂₁ -
            A.toBlocks₁₂ * (P * A.toBlocks₂₂ * Q) * B.toBlocks₂₁ -
            B.toBlocks₁₂ * (Q * A.toBlocks₂₂ * P) * A.toBlocks₂₁ +
            A.toBlocks₁₂ * (P * A.toBlocks₂₂ * P) * A.toBlocks₂₁ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = _ := by rw [hP1, hP2, hQ1]
  have hquad_pos : (B.toBlocks₁₂ * Q - A.toBlocks₁₂ * P) * (P - Q).pinv *
      (Q * B.toBlocks₂₁ - P * A.toBlocks₂₁) =
      (B.toBlocks₁₂ * Q - A.toBlocks₁₂ * P) *
          (A.toBlocks₂₂ + A.toBlocks₂₂ * D.pinv * A.toBlocks₂₂) *
        (Q * B.toBlocks₂₁ - P * A.toBlocks₂₁) := by
    rw [← neg_sub (A.toBlocks₁₂ * P) (B.toBlocks₁₂ * Q),
      ← neg_sub (P * A.toBlocks₂₁) (Q * B.toBlocks₂₁)]
    simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_neg] using
      quad_pinv_sub_pinv_eq hker hrange hker_diff hrange_diff
  have hquad_simp : (B.toBlocks₁₂ * Q - A.toBlocks₁₂ * P) * (P - Q).pinv *
      (Q * B.toBlocks₂₁ - P * A.toBlocks₂₁) =
      (B.toBlocks₁₂ - A.toBlocks₁₂) * D.pinv * (B.toBlocks₂₁ - A.toBlocks₂₁) -
        B.toBlocks₁₂ * Q * B.toBlocks₂₁ + A.toBlocks₁₂ * P * A.toBlocks₂₁ := by
    rw [hquad_pos, Matrix.mul_add, Matrix.add_mul, hterm1, hterm2]
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  change (B.toBlocks₁₁ - A.toBlocks₁₁) -
      (B.toBlocks₁₂ - A.toBlocks₁₂) * D.pinv * (B.toBlocks₂₁ - A.toBlocks₂₁) = _
  rw [schurComplement₂₂_def, schurComplement₂₂_def, hquad_simp]; abel

/-- Corollary of `Matrix.schurComplement₂₂_sub_eq_sub_schurComplement₂₂`:
`(B - A).schurComplement₂₂` equals
`(B.signedPrincipalPivot - A.signedPrincipalPivot).schurComplement₂₂`. -/
theorem schurComplement₂₂_sub_eq_schurComplement₂₂_signedPrincipalPivot_sub
    {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin)
    (hrange : LinearMap.range A.toBlocks₂₂.mulVecLin = LinearMap.range B.toBlocks₂₂.mulVecLin)
    (hker_diff : LinearMap.ker (B.toBlocks₂₂ - A.toBlocks₂₂).mulVecLin ≤
      LinearMap.ker (B.toBlocks₁₂ - A.toBlocks₁₂).mulVecLin)
    (hrange_diff : LinearMap.range (B.toBlocks₂₁ - A.toBlocks₂₁).mulVecLin ≤
      LinearMap.range (B.toBlocks₂₂ - A.toBlocks₂₂).mulVecLin) :
    (B - A).schurComplement₂₂ =
      (B.signedPrincipalPivot - A.signedPrincipalPivot).schurComplement₂₂ := by
  rw [schurComplement₂₂_sub_eq_sub_schurComplement₂₂ hker hrange hker_diff hrange_diff]
  have h22 : (B.signedPrincipalPivot - A.signedPrincipalPivot).toBlocks₂₂ =
      A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv := by
    ext i j
    change B.signedPrincipalPivot.toBlocks₂₂ i j - A.signedPrincipalPivot.toBlocks₂₂ i j = _
    simp [sub_eq_add_neg, add_comm]
  conv_rhs => rw [schurComplement₂₂_def, h22]
  rfl

end DiffSchur

/-! ### 9. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem cplxEmbed_complex (z : ℂ) : cplxEmbed ℂ z = z := by
  rw [cplxEmbed_apply]; simpa [mul_comm] using Complex.re_add_im z

/-- **Non-Hermitian dissipative complex witness on `Fin 1 ⊕ Fin 1`**:
`A = fromBlocks [[2i]] [[1 + i]] [[1 + i]] [[2i]]` is non-Hermitian with active off-diagonal
coupling (`A.schurComplement₂₂ ≠ A.toBlocks₁₁`) and `0 ≤ A.imagPart`, giving `A.toBlocks₂₂.IsEP`,
`0 ≤ A.schurComplement₂₂.imagPart`, and `0 ≤ A.signedPrincipalPivot.imagPart`. -/
theorem exists_passive_nonHermitian_principalPivot_witness :
    ∃ A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ,
      ¬ A.IsHermitian ∧ ¬ A.toBlocks₂₂.IsHermitian ∧
        A.toBlocks₁₂ ≠ 0 ∧ A.toBlocks₂₁ ≠ 0 ∧ A.schurComplement₂₂ ≠ A.toBlocks₁₁ ∧
        0 ≤ A.imagPart ∧ A.toBlocks₂₂.IsEP ∧
        0 ≤ A.schurComplement₂₂.imagPart ∧ 0 ≤ A.signedPrincipalPivot.imagPart := by
  let a : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 2 * Complex.I
  let b : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1 + Complex.I
  let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := fromBlocks a b b a
  have ha_eq : a = (2 * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [a]
  have ha_not_herm : ¬ a.IsHermitian := fun h ↦ by
    have h00 := congrArg Complex.im (congrFun (congrFun h 0) 0)
    simp [a, conjTranspose_apply] at h00; norm_num at h00
  have hsub : A.submatrix Sum.inr Sum.inr = a := by ext i j; rfl
  have hA_not_herm : ¬ A.IsHermitian := fun h ↦ ha_not_herm (hsub ▸ h.submatrix Sum.inr)
  have hb_ne : b ≠ 0 := fun h ↦ by
    have h00 := congrArg Complex.re (congrFun (congrFun h 0) 0); simp [b] at h00
  have hpinv_a : a.pinv = ((2 * Complex.I)⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [ha_eq, pinv_smul, pinv_one]
  have hschur_ne : A.schurComplement₂₂ ≠ A.toBlocks₁₁ := by
    rw [schurComplement₂₂_fromBlocks]; intro h
    change a - b * a.pinv * b = a at h
    have h00 := congrArg Complex.re (congrFun (congrFun (sub_eq_self.mp h) 0) 0)
    rw [hpinv_a] at h00; simp [b, Matrix.mul_apply] at h00
  have hIm_eq : A.imagPart =
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) +
        (fromCols (1 : Matrix (Fin 1) (Fin 1) ℂ) 1)ᴴ *
          fromCols (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_one,
      fromRows_mul_fromCols, Matrix.one_mul, ← fromBlocks_one, fromBlocks_add]
    ext (i | i) (j | j) <;>
      · fin_cases i; fin_cases j; apply Complex.ext
        · simp [A, a, b, imagPart_def, conjTranspose_apply, cplxEmbed_complex]; norm_num
        · simp [A, a, b, imagPart_def, conjTranspose_apply, cplxEmbed_complex]
  have hIm_nonneg : 0 ≤ A.imagPart := by
    rw [hIm_eq]; exact Matrix.nonneg_iff_posSemidef.mpr
      (PosSemidef.one.add (posSemidef_conjTranspose_mul_self _))
  have h22_nonneg : 0 ≤ A.toBlocks₂₂.imagPart := Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.nonneg_iff_posSemidef.mp hIm_nonneg).imagPart_toBlocks₂₂
  exact ⟨A, hA_not_herm, ha_not_herm, hb_ne, hb_ne, hschur_ne, hIm_nonneg,
    IsEP.of_imagPart_posSemidef h22_nonneg,
    schurComplement₂₂_imagPart_posSemidef_of_posSemidef hIm_nonneg,
    signedPrincipalPivot_imagPart_posSemidef_of_posSemidef hIm_nonneg⟩

/-- **Non-EP nilpotent `Fin 2` sharpness witness**:
the Jordan nilpotent block `N = [[0, 1], [0, 0]]` has `N.pinv = [[0, 0], [1, 0]]`, fails
`N.IsEP`, fails `0 ≤ N.imagPart`, and witnesses sharpness of `IsEP` in
`IsEP.schurComplement₂₂_eq_conj`. -/
theorem exists_not_isEP_fin_two_witness {𝕜 : Type*} [RCLike 𝕜] :
    ∃ N : Matrix (Fin 2) (Fin 2) 𝕜,
      N.pinv = Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 : 𝕜) else 0) ∧
        ¬ N.IsEP ∧ ¬ (0 ≤ N.imagPart) ∧
        (fromBlocks (0 : Matrix (Fin 2) (Fin 2) 𝕜) 1 1 N).schurComplement₂₂ ≠
          (fromRows (1 : Matrix (Fin 2) (Fin 2) 𝕜)
              (-(N.pinv * (1 : Matrix (Fin 2) (Fin 2) 𝕜))))ᴴ *
            fromBlocks 0 1 1 N *
            fromRows (1 : Matrix (Fin 2) (Fin 2) 𝕜)
              (-(N.pinv * (1 : Matrix (Fin 2) (Fin 2) 𝕜))) := by
  let N : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  let G : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hNG : N * G = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, G, Matrix.mul_apply]
  have hGN : G * N = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, G, Matrix.mul_apply]
  have hpinv : N.pinv = G := pinv_eq_iff_isMoorePenroseInverse.mpr ⟨
    by rw [hNG]; ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply],
    by rw [hGN]; ext i j; fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply],
    by rw [hNG]; refine IsHermitian.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp,
    by rw [hGN]; refine IsHermitian.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp⟩
  have hnotEP : ¬ N.IsEP := fun hEP ↦ by
    rw [isEP_iff, hpinv, hNG, hGN] at hEP
    have h00 := congrFun (congrFun hEP 0) 0; simp at h00
  refine ⟨N, hpinv, hnotEP, fun hIm ↦ hnotEP (IsEP.of_imagPart_posSemidef hIm), fun h ↦ ?_⟩
  rw [schurComplement₂₂_fromBlocks, hpinv, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_one, conjTranspose_neg, fromCols_mul_fromBlocks, fromCols_mul_fromRows] at h
  have h01 := congrFun (congrFun h 0) 1
  simp [N, G, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] at h01

end Witnesses

end Matrix
