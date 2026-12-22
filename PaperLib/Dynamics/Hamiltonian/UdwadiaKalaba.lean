module

public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Udwadia–Kalaba Constrained Mechanics and Gauss's Principle

This module develops the finite-dimensional Udwadia–Kalaba theory of constrained mechanical
systems over `RCLike` scalar fields `𝕜` (including both `ℝ` and `ℂ`), together with ring-level
unconstrained acceleration and block-inverse lemmas over `CommRing R`, norm-based Gauss compulsion
over ordered fields, holomorphic/real second-order differentiation of linearized holonomic
constraints over `NontriviallyNormedField 𝕜`, and block-decoupled mass invariance.

## Main declarations

- **Matrix square-root Gram & block-diagonal helpers (`namespace Matrix`)**:
  `Matrix.cfcSqrt_mul_pinv_mul_inv_cfcSqrt_conjTranspose`,
  `Matrix.inv_cfcSqrt_mul_pinv_mul_inv_cfcSqrt_conjTranspose`,
  `Matrix.cfcSqrt_mul_pinv_mul_inv_cfcSqrt`,
  `Matrix.inv_cfcSqrt_mul_pinv_mul_inv_cfcSqrt`,
  `Matrix.posDef_fromBlocks_diagonal`,
  `Matrix.inv_fromBlocks_diagonal_of_isUnit`,
  `Matrix.inv_fromBlocks_diagonal`.
- **Udwadia–Kalaba operators & Gauss compulsion (`namespace Dynamics`)**:
  `Dynamics.unconstrainedAccel`, `Dynamics.unconstrainedAccel_def`,
  `Dynamics.unconstrainedAccel_zero`, `Dynamics.unconstrainedAccel_add`,
  `Dynamics.unconstrainedAccel_smul`, `Dynamics.unconstrainedAccel_one`,
  `Dynamics.mulVec_unconstrainedAccel_of_isUnit`, `Dynamics.mulVec_unconstrainedAccel`,
  `Dynamics.udwadiaForce`, `Dynamics.udwadiaForce_def`,
  `Dynamics.udwadiaForce_zero_constraint`, `Dynamics.udwadiaForce_zero_zero`,
  `Dynamics.udwadiaAccel`, `Dynamics.udwadiaAccel_def`,
  `Dynamics.udwadiaAccel_zero_constraint`,
  `Dynamics.udwadiaMultiplierH`, `Dynamics.udwadiaMultiplierH_def`,
  `Dynamics.udwadiaMultiplierH_zero_constraint`, `Dynamics.udwadiaMultiplierH_zero_zero`,
  `Dynamics.udwadiaMultiplier`, `Dynamics.udwadiaMultiplier_def`,
  `Dynamics.udwadiaMultiplier_zero_constraint`, `Dynamics.udwadiaMultiplier_zero_zero`,
  `Dynamics.gaussCompulsionH`, `Dynamics.gaussCompulsionH_def`,
  `Dynamics.gaussCompulsionH_unconstrainedAccel`,
  `Dynamics.gaussCompulsionH_nonneg`, `Dynamics.gaussCompulsionH_eq_zero_iff`,
  `Dynamics.gaussCompulsion`, `Dynamics.gaussCompulsion_def`,
  `Dynamics.gaussCompulsion_unconstrainedAccel`,
  `Dynamics.gaussCompulsion_nonneg`, `Dynamics.gaussCompulsion_eq_zero_iff`,
  `Dynamics.udwadiaAccel_eq_unconstrainedAccel_add_weightedMinNormSolPinv`.
- **Core Udwadia–Kalaba theorems & full-rank specialization**:
  `Dynamics.mulVec_udwadiaAccel`,
  `Dynamics.udwadiaAccel_eq_unconstrainedAccel_add_inv_mulVec_udwadiaForce`,
  `Dynamics.udwadiaForce_eq_conjTranspose_mulVec_udwadiaMultiplierH`,
  `Dynamics.udwadiaForce_eq_transpose_mulVec_udwadiaMultiplier`,
  `Dynamics.dotProduct_star_udwadiaForce_eq_zero_of_mulVec_eq_zero`,
  `Dynamics.dotProduct_udwadiaForce_eq_zero_of_mulVec_eq_zero`,
  `Dynamics.udwadiaForce_eq_zero_of_mulVec_unconstrainedAccel`,
  `Dynamics.constraint_udwadiaAccel_of_mem_range`,
  `Dynamics.constraint_udwadiaAccel_iff_mem_range`,
  `Dynamics.udwadiaMultiplierH_eq_inv_of_injective`,
  `Dynamics.udwadiaForce_eq_inv_of_injective_conjTranspose`,
  `Dynamics.udwadiaAccel_eq_inv_of_injective_conjTranspose`,
  `Dynamics.udwadiaMultiplier_eq_inv_of_injective`,
  `Dynamics.udwadiaForce_eq_inv_of_injective`,
  `Dynamics.udwadiaAccel_eq_inv_of_injective`.
- **Gauss's principle of least constraint**:
  `Dynamics.gaussCompulsionH_eq_gaussCompulsionH_udwadiaAccel_add`,
  `Dynamics.gaussCompulsionH_udwadiaAccel_lt_of_ne`,
  `Dynamics.isLeast_gaussCompulsionH_udwadiaAccel`,
  `Dynamics.gaussCompulsionH_le_udwadiaAccel_iff`,
  `Dynamics.gaussCompulsionH_eq_udwadiaAccel_iff`,
  `Dynamics.gaussCompulsion_eq_gaussCompulsion_udwadiaAccel_add`,
  `Dynamics.gaussCompulsion_udwadiaAccel_lt_of_ne`,
  `Dynamics.isLeast_gaussCompulsion_udwadiaAccel`,
  `Dynamics.gaussCompulsion_le_udwadiaAccel_iff`,
  `Dynamics.gaussCompulsion_eq_udwadiaAccel_iff`.
- **Holonomic differentiation & block-decoupled mass invariance**:
  `Dynamics.mulVec_deriv_eq_neg_of_eventually_mulVec_eq_zero`,
  `Dynamics.mulVec_second_deriv_eq_neg_of_mulVec_eq_zero`,
  `Dynamics.const_mulVec_second_deriv_eq_zero`,
  `Dynamics.udwadiaMultiplierH_fromBlocks_fromCols`,
  `Dynamics.udwadiaMultiplier_fromBlocks_fromCols`,
  `Dynamics.udwadiaForce_fromBlocks_fromCols`,
  `Dynamics.udwadiaAccel_fromBlocks_fromCols`,
  `Dynamics.udwadiaForce_fromBlocks_fromCols_eq_of_posDef`.
- **Concrete `Fin 3` witnesses**:
  `Dynamics.udwadia_rank_deficient_witness`,
  `Dynamics.udwadia_inconsistent_constraint_witness`,
  `Dynamics.udwadia_rank_deficient_fin_three_witness`,
  `Dynamics.udwadia_inconsistent_constraint_fin_three_witness`.

## References

* Mohamed A. Shabara, Ossama Abdelkhalik, *On The Dynamics Of Variable-Shape Wave Energy
  Converters*, arXiv:2201.08942 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Matrix Square-Root Gram Identities and Block-Diagonal Helpers -/

namespace Matrix

open scoped ComplexOrder MatrixOrder

section MatrixInvSqrtGram

private lemma conjTranspose_cfcSqrt_aux {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n 𝕜) IsSelfAdjoint]
    (M : Matrix n n 𝕜) : (CFC.sqrt M)ᴴ = CFC.sqrt M :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq

private lemma cfcSqrt_mul_cfcSqrt_aux {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n 𝕜) IsSelfAdjoint]
    {M : Matrix n n 𝕜} (hM : M.PosDef) :
    CFC.sqrt M * CFC.sqrt M = M :=
  CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

private lemma conjTranspose_inv_cfcSqrt_aux (M : Matrix n n 𝕜) :
    ((CFC.sqrt M)⁻¹)ᴴ = (CFC.sqrt M)⁻¹ := by
  rw [Matrix.conjTranspose_nonsing_inv, conjTranspose_cfcSqrt_aux M]

private lemma isUnit_cfcSqrt_aux {M : Matrix n n 𝕜} (hM : M.PosDef) : IsUnit (CFC.sqrt M) :=
  hM.isStrictlyPositive.isUnit_cfcSqrt M

private lemma cfcSqrt_mul_inv_cfcSqrt_aux {M : Matrix n n 𝕜} (hM : M.PosDef) :
    CFC.sqrt M * (CFC.sqrt M)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt_aux hM))

private lemma inv_cfcSqrt_mul_cfcSqrt_aux {M : Matrix n n 𝕜} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt_aux hM))

private lemma inv_cfcSqrt_mul_self_aux {M : Matrix n n 𝕜} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc M * ((CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹)
      = CFC.sqrt M * (CFC.sqrt M * (CFC.sqrt M)⁻¹) * (CFC.sqrt M)⁻¹ := by
          nth_rw 1 [← cfcSqrt_mul_cfcSqrt_aux hM]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [cfcSqrt_mul_inv_cfcSqrt_aux hM, Matrix.mul_one, cfcSqrt_mul_inv_cfcSqrt_aux hM]

private lemma inv_mul_cfcSqrt_eq_inv_cfcSqrt_aux {M : Matrix n n 𝕜} (hM : M.PosDef) :
    M⁻¹ * CFC.sqrt M = (CFC.sqrt M)⁻¹ := by
  rw [← inv_cfcSqrt_mul_self_aux hM, Matrix.mul_assoc, inv_cfcSqrt_mul_cfcSqrt_aux hM,
    Matrix.mul_one]

private lemma pinv_eq_conjTranspose_mul_pinv_self_mul_conjTranspose
    {p q : Type*} [Fintype p] [Fintype q] (X : Matrix p q 𝕜) :
    X.pinv = Xᴴ * (X * Xᴴ).pinv := by
  have h1 : (X * Xᴴ).pinv * X = X.pinvᴴ := by
    have h0 := Matrix.pinv_conjTranspose_mul_self_mul_conjTranspose Xᴴ
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.pinv_conjTranspose] using h0
  have h2 : ((X * Xᴴ).pinv)ᴴ = (X * Xᴴ).pinv := by
    have h3 : (X * Xᴴ)ᴴ.pinv = (X * Xᴴ).pinvᴴ := Matrix.pinv_conjTranspose (X * Xᴴ)
    have hherm : (X * Xᴴ)ᴴ = X * Xᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simpa only [hherm] using h3.symm
  have h4 := congrArg Matrix.conjTranspose h1
  simpa only [Matrix.conjTranspose_mul, h2, Matrix.conjTranspose_conjTranspose] using h4.symm

/-- **Fundamental conjugate-transpose weighted Moore–Penrose Gram identity**: for positive-definite
`M : Matrix n n 𝕜` over `[RCLike 𝕜]`,
`CFC.sqrt M * (A * (CFC.sqrt M)⁻¹).pinv = Aᴴ * (A * M⁻¹ * Aᴴ).pinv`. -/
theorem cfcSqrt_mul_pinv_mul_inv_cfcSqrt_conjTranspose {M : Matrix n n 𝕜} (hM : M.PosDef)
    (A : Matrix m n 𝕜) :
    CFC.sqrt M * (A * (CFC.sqrt M)⁻¹).pinv = Aᴴ * (A * M⁻¹ * Aᴴ).pinv := by
  let X : Matrix m n 𝕜 := A * (CFC.sqrt M)⁻¹
  have hXH : Xᴴ = (CFC.sqrt M)⁻¹ * Aᴴ := by
    simp only [X, Matrix.conjTranspose_mul, conjTranspose_inv_cfcSqrt_aux]
  have hXXH : X * Xᴴ = A * M⁻¹ * Aᴴ := by
    calc X * Xᴴ
        = A * ((CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹) * Aᴴ := by
          simp only [X, hXH, Matrix.mul_assoc]
      _ = A * M⁻¹ * Aᴴ := by rw [inv_cfcSqrt_mul_self_aux hM]
  calc CFC.sqrt M * (A * (CFC.sqrt M)⁻¹).pinv
      = CFC.sqrt M * (Xᴴ * (X * Xᴴ).pinv) := by
        rw [pinv_eq_conjTranspose_mul_pinv_self_mul_conjTranspose X]
    _ = (CFC.sqrt M * (CFC.sqrt M)⁻¹) * Aᴴ * (A * M⁻¹ * Aᴴ).pinv := by
        rw [hXXH, hXH]; simp only [Matrix.mul_assoc]
    _ = Aᴴ * (A * M⁻¹ * Aᴴ).pinv := by
        rw [cfcSqrt_mul_inv_cfcSqrt_aux hM, Matrix.one_mul]

/-- Conjugate-transpose weighted Gram pseudoinverse form of
`(CFC.sqrt M)⁻¹ * (A * (CFC.sqrt M)⁻¹).pinv` over `[RCLike 𝕜]`. -/
theorem inv_cfcSqrt_mul_pinv_mul_inv_cfcSqrt_conjTranspose {M : Matrix n n 𝕜} (hM : M.PosDef)
    (A : Matrix m n 𝕜) :
    (CFC.sqrt M)⁻¹ * (A * (CFC.sqrt M)⁻¹).pinv = M⁻¹ * Aᴴ * (A * M⁻¹ * Aᴴ).pinv := by
  calc (CFC.sqrt M)⁻¹ * (A * (CFC.sqrt M)⁻¹).pinv
      = (M⁻¹ * CFC.sqrt M) * (A * (CFC.sqrt M)⁻¹).pinv := by
        rw [inv_mul_cfcSqrt_eq_inv_cfcSqrt_aux hM]
    _ = M⁻¹ * (CFC.sqrt M * (A * (CFC.sqrt M)⁻¹).pinv) := Matrix.mul_assoc _ _ _
    _ = M⁻¹ * Aᴴ * (A * M⁻¹ * Aᴴ).pinv := by
        rw [cfcSqrt_mul_pinv_mul_inv_cfcSqrt_conjTranspose hM]; simp only [Matrix.mul_assoc]

/-- **Fundamental real weighted Moore–Penrose Gram identity**: for positive-definite
`M : Matrix n n ℝ`, `CFC.sqrt M * (A * (CFC.sqrt M)⁻¹).pinv = Aᵀ * (A * M⁻¹ * Aᵀ).pinv`. -/
theorem cfcSqrt_mul_pinv_mul_inv_cfcSqrt {M : Matrix n n ℝ} (hM : M.PosDef)
    (A : Matrix m n ℝ) :
    CFC.sqrt M * (A * (CFC.sqrt M)⁻¹).pinv = Aᵀ * (A * M⁻¹ * Aᵀ).pinv := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    cfcSqrt_mul_pinv_mul_inv_cfcSqrt_conjTranspose hM A

/-- Real weighted Gram pseudoinverse form of `(CFC.sqrt M)⁻¹ * (A * (CFC.sqrt M)⁻¹).pinv`. -/
theorem inv_cfcSqrt_mul_pinv_mul_inv_cfcSqrt {M : Matrix n n ℝ} (hM : M.PosDef)
    (A : Matrix m n ℝ) :
    (CFC.sqrt M)⁻¹ * (A * (CFC.sqrt M)⁻¹).pinv = M⁻¹ * Aᵀ * (A * M⁻¹ * Aᵀ).pinv := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    inv_cfcSqrt_mul_pinv_mul_inv_cfcSqrt_conjTranspose hM A

end MatrixInvSqrtGram

section BlockPosDef

/-- The block-diagonal matrix `fromBlocks M₁ 0 0 M₂` over `[RCLike 𝕜]` is positive definite
whenever `M₁` and `M₂` are positive definite. -/
theorem posDef_fromBlocks_diagonal {𝕜 n₁ n₂ : Type*} [RCLike 𝕜] [Finite n₁] [Finite n₂]
    {M₁ : Matrix n₁ n₁ 𝕜} {M₂ : Matrix n₂ n₂ 𝕜}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) :
    (fromBlocks M₁ (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) M₂).PosDef := by
  let _ : Fintype n₁ := Fintype.ofFinite n₁
  let _ : Fintype n₂ := Fintype.ofFinite n₂
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · simp only [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero,
      hM₁.isHermitian.eq, hM₂.isHermitian.eq]
  · simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, dotProduct_block,
      Pi.star_apply, Function.comp_def]
    have h1 : 0 ≤ star (x ∘ Sum.inl) ⬝ᵥ (M₁ *ᵥ (x ∘ Sum.inl)) :=
      hM₁.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have h2 : 0 ≤ star (x ∘ Sum.inr) ⬝ᵥ (M₂ *ᵥ (x ∘ Sum.inr)) :=
      hM₂.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    by_cases hxl : x ∘ Sum.inl = 0
    · have hxr : x ∘ Sum.inr ≠ 0 := by
        intro hxr0
        apply hx
        ext (i | i)
        · exact congrFun hxl i
        · exact congrFun hxr0 i
      exact add_pos_of_nonneg_of_pos h1 (hM₂.dotProduct_mulVec_pos hxr)
    · exact add_pos_of_pos_of_nonneg (hM₁.dotProduct_mulVec_pos hxl) h2

/-- Nonsingular inverse of an invertible block-diagonal matrix over a commutative ring `R`:
`(fromBlocks M₁ 0 0 M₂)⁻¹ = fromBlocks M₁⁻¹ 0 0 M₂⁻¹`. -/
theorem inv_fromBlocks_diagonal_of_isUnit {R n₁ n₂ : Type*} [CommRing R]
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {M₁ : Matrix n₁ n₁ R} {M₂ : Matrix n₂ n₂ R}
    (hM₁ : IsUnit M₁) (hM₂ : IsUnit M₂) :
    (fromBlocks M₁ (0 : Matrix n₁ n₂ R) (0 : Matrix n₂ n₁ R) M₂)⁻¹ =
      fromBlocks M₁⁻¹ 0 0 M₂⁻¹ := by
  simpa only [Matrix.mul_zero, Matrix.zero_mul, neg_zero] using
    Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff M₁ (0 : Matrix n₁ n₂ R) M₂
      (iff_of_true hM₁ hM₂)

/-- Nonsingular inverse of a positive-definite block-diagonal matrix over `[RCLike 𝕜]`:
`(fromBlocks M₁ 0 0 M₂)⁻¹ = fromBlocks M₁⁻¹ 0 0 M₂⁻¹`. -/
theorem inv_fromBlocks_diagonal {𝕜 n₁ n₂ : Type*} [RCLike 𝕜] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    {M₁ : Matrix n₁ n₁ 𝕜} {M₂ : Matrix n₂ n₂ 𝕜}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) :
    (fromBlocks M₁ (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) M₂)⁻¹ =
      fromBlocks M₁⁻¹ 0 0 M₂⁻¹ :=
  inv_fromBlocks_diagonal_of_isUnit hM₁.isUnit hM₂.isUnit

end BlockPosDef

end Matrix

namespace Dynamics

open Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 2. Udwadia–Kalaba Operators, Gauss Compulsion, and Weighted Minimum-Norm Bridge -/

section UnconstrainedRing

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Unconstrained acceleration `M⁻¹ *ᵥ Q` of a mechanical system with mass matrix `M` and
impressed generalized force `Q`. -/
noncomputable def unconstrainedAccel (M : Matrix n n R) (Q : n → R) : n → R :=
  M⁻¹ *ᵥ Q

/-- Definitional formula for `Dynamics.unconstrainedAccel`. -/
theorem unconstrainedAccel_def (M : Matrix n n R) (Q : n → R) :
    unconstrainedAccel M Q = M⁻¹ *ᵥ Q := rfl

@[simp, grind =]
theorem unconstrainedAccel_zero (M : Matrix n n R) : unconstrainedAccel M 0 = 0 := by
  simp [unconstrainedAccel_def]

@[simp, grind =]
theorem unconstrainedAccel_add (M : Matrix n n R) (Q₁ Q₂ : n → R) :
    unconstrainedAccel M (Q₁ + Q₂) = unconstrainedAccel M Q₁ + unconstrainedAccel M Q₂ := by
  simp [unconstrainedAccel_def, Matrix.mulVec_add]

@[simp, grind =]
theorem unconstrainedAccel_smul (M : Matrix n n R) (c : R) (Q : n → R) :
    unconstrainedAccel M (c • Q) = c • unconstrainedAccel M Q := by
  simp [unconstrainedAccel_def, Matrix.mulVec_smul]

@[simp, grind =]
theorem unconstrainedAccel_one (Q : n → R) : unconstrainedAccel (1 : Matrix n n R) Q = Q := by
  simp [unconstrainedAccel_def]

/-- For invertible `M` over a commutative ring `R`, `M *ᵥ unconstrainedAccel M Q = Q`. -/
theorem mulVec_unconstrainedAccel_of_isUnit {M : Matrix n n R} (hM : IsUnit M) (Q : n → R) :
    M *ᵥ unconstrainedAccel M Q = Q := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  rw [unconstrainedAccel_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

end UnconstrainedRing

section UdwadiaOperators

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- For positive-definite `M`, `M *ᵥ unconstrainedAccel M Q = Q`. -/
theorem mulVec_unconstrainedAccel {M : Matrix n n 𝕜} (hM : M.PosDef) (Q : n → 𝕜) :
    M *ᵥ unconstrainedAccel M Q = Q :=
  mulVec_unconstrainedAccel_of_isUnit hM.isUnit Q

/-- Udwadia–Kalaba constraint force
`CFC.sqrt M * (A * (CFC.sqrt M)⁻¹).pinv *ᵥ (b - (A * M⁻¹) *ᵥ Q)`
enforcing the second-order acceleration constraint `A *ᵥ a = b`. -/
noncomputable def udwadiaForce (M : Matrix n n 𝕜) (A : Matrix m n 𝕜) (Q : n → 𝕜) (b : m → 𝕜) :
    n → 𝕜 :=
  (CFC.sqrt M * (A * (CFC.sqrt M)⁻¹).pinv) *ᵥ (b - (A * M⁻¹) *ᵥ Q)

/-- Definitional formula for `Dynamics.udwadiaForce`. -/
theorem udwadiaForce_def (M : Matrix n n 𝕜) (A : Matrix m n 𝕜) (Q : n → 𝕜) (b : m → 𝕜) :
    udwadiaForce M A Q b = (CFC.sqrt M * (A * (CFC.sqrt M)⁻¹).pinv) *ᵥ (b - (A * M⁻¹) *ᵥ Q) :=
  rfl

@[simp, grind =]
theorem udwadiaForce_zero_constraint (M : Matrix n n 𝕜) (Q : n → 𝕜) (b : m → 𝕜) :
    udwadiaForce M (0 : Matrix m n 𝕜) Q b = 0 := by
  simp [udwadiaForce_def]

@[simp, grind =]
theorem udwadiaForce_zero_zero (M : Matrix n n 𝕜) (A : Matrix m n 𝕜) :
    udwadiaForce M A 0 0 = 0 := by
  simp [udwadiaForce_def]

/-- Udwadia–Kalaba constrained acceleration
`M⁻¹ *ᵥ Q + ((CFC.sqrt M)⁻¹ * (A * (CFC.sqrt M)⁻¹).pinv) *ᵥ (b - (A * M⁻¹) *ᵥ Q)`. -/
noncomputable def udwadiaAccel (M : Matrix n n 𝕜) (A : Matrix m n 𝕜) (Q : n → 𝕜) (b : m → 𝕜) :
    n → 𝕜 :=
  M⁻¹ *ᵥ Q + ((CFC.sqrt M)⁻¹ * (A * (CFC.sqrt M)⁻¹).pinv) *ᵥ (b - (A * M⁻¹) *ᵥ Q)

/-- Definitional formula for `Dynamics.udwadiaAccel`. -/
theorem udwadiaAccel_def (M : Matrix n n 𝕜) (A : Matrix m n 𝕜) (Q : n → 𝕜) (b : m → 𝕜) :
    udwadiaAccel M A Q b =
      M⁻¹ *ᵥ Q + ((CFC.sqrt M)⁻¹ * (A * (CFC.sqrt M)⁻¹).pinv) *ᵥ (b - (A * M⁻¹) *ᵥ Q) := rfl

@[simp, grind =]
theorem udwadiaAccel_zero_constraint (M : Matrix n n 𝕜) (Q : n → 𝕜) (b : m → 𝕜) :
    udwadiaAccel M (0 : Matrix m n 𝕜) Q b = unconstrainedAccel M Q := by
  simp [udwadiaAccel_def, unconstrainedAccel_def]

/-- Conjugate-transpose Udwadia–Kalaba Lagrange multiplier
`(A * M⁻¹ * Aᴴ).pinv *ᵥ (b - (A * M⁻¹) *ᵥ Q)` over `[RCLike 𝕜]`. -/
noncomputable def udwadiaMultiplierH (M : Matrix n n 𝕜) (A : Matrix m n 𝕜) (Q : n → 𝕜)
    (b : m → 𝕜) : m → 𝕜 :=
  (A * M⁻¹ * Aᴴ).pinv *ᵥ (b - (A * M⁻¹) *ᵥ Q)

/-- Definitional formula for `Dynamics.udwadiaMultiplierH`. -/
theorem udwadiaMultiplierH_def (M : Matrix n n 𝕜) (A : Matrix m n 𝕜) (Q : n → 𝕜) (b : m → 𝕜) :
    udwadiaMultiplierH M A Q b = (A * M⁻¹ * Aᴴ).pinv *ᵥ (b - (A * M⁻¹) *ᵥ Q) := rfl

@[simp, grind =]
theorem udwadiaMultiplierH_zero_constraint (M : Matrix n n 𝕜) (Q : n → 𝕜) (b : m → 𝕜) :
    udwadiaMultiplierH M (0 : Matrix m n 𝕜) Q b = 0 := by
  simp [udwadiaMultiplierH_def]

@[simp, grind =]
theorem udwadiaMultiplierH_zero_zero (M : Matrix n n 𝕜) (A : Matrix m n 𝕜) :
    udwadiaMultiplierH M A 0 0 = 0 := by
  simp [udwadiaMultiplierH_def]

/-- Real Udwadia–Kalaba Lagrange multiplier `(A * M⁻¹ * Aᵀ).pinv *ᵥ (b - (A * M⁻¹) *ᵥ Q)`. -/
noncomputable def udwadiaMultiplier (M : Matrix n n ℝ) (A : Matrix m n ℝ) (Q : n → ℝ)
    (b : m → ℝ) : m → ℝ :=
  (A * M⁻¹ * Aᵀ).pinv *ᵥ (b - (A * M⁻¹) *ᵥ Q)

/-- Definitional formula for `Dynamics.udwadiaMultiplier`. -/
theorem udwadiaMultiplier_def (M : Matrix n n ℝ) (A : Matrix m n ℝ) (Q : n → ℝ) (b : m → ℝ) :
    udwadiaMultiplier M A Q b = (A * M⁻¹ * Aᵀ).pinv *ᵥ (b - (A * M⁻¹) *ᵥ Q) := rfl

private lemma udwadiaMultiplier_eq_udwadiaMultiplierH (M : Matrix n n ℝ) (A : Matrix m n ℝ)
    (Q : n → ℝ) (b : m → ℝ) :
    udwadiaMultiplier M A Q b = udwadiaMultiplierH M A Q b := by
  simp only [udwadiaMultiplier_def, udwadiaMultiplierH_def,
    Matrix.conjTranspose_eq_transpose_of_trivial]

@[simp, grind =]
theorem udwadiaMultiplier_zero_constraint (M : Matrix n n ℝ) (Q : n → ℝ) (b : m → ℝ) :
    udwadiaMultiplier M (0 : Matrix m n ℝ) Q b = 0 := by
  simp [udwadiaMultiplier_def]

@[simp, grind =]
theorem udwadiaMultiplier_zero_zero (M : Matrix n n ℝ) (A : Matrix m n ℝ) :
    udwadiaMultiplier M A 0 0 = 0 := by
  simp [udwadiaMultiplier_def]

/-- Hermitian Gauss compulsion function over `[RCLike 𝕜]`:
`gaussCompulsionH M Q a = (1 / 2) * RCLike.re (star (a - M⁻¹ *ᵥ Q) ⬝ᵥ (M *ᵥ (a - M⁻¹ *ᵥ Q)))`. -/
noncomputable def gaussCompulsionH (M : Matrix n n 𝕜) (Q a : n → 𝕜) : ℝ :=
  (1 / 2 : ℝ) * RCLike.re (dotProduct (star (a - M⁻¹ *ᵥ Q)) (M *ᵥ (a - M⁻¹ *ᵥ Q)))

/-- Definitional formula for `Dynamics.gaussCompulsionH`. -/
theorem gaussCompulsionH_def (M : Matrix n n 𝕜) (Q a : n → 𝕜) :
    gaussCompulsionH M Q a =
      (1 / 2 : ℝ) * RCLike.re (dotProduct (star (a - M⁻¹ *ᵥ Q)) (M *ᵥ (a - M⁻¹ *ᵥ Q))) := rfl

@[simp, grind =]
theorem gaussCompulsionH_unconstrainedAccel (M : Matrix n n 𝕜) (Q : n → 𝕜) :
    gaussCompulsionH M Q (unconstrainedAccel M Q) = 0 := by
  simp [gaussCompulsionH_def, unconstrainedAccel_def]

/-- For positive-definite `M : Matrix n n 𝕜`, Hermitian Gauss compulsion is everywhere
nonnegative. -/
theorem gaussCompulsionH_nonneg {M : Matrix n n 𝕜} (hM : M.PosDef) (Q a : n → 𝕜) :
    0 ≤ gaussCompulsionH M Q a := by
  rw [gaussCompulsionH_def]
  exact mul_nonneg (by positivity)
    (RCLike.nonneg_iff.mp (hM.posSemidef.dotProduct_mulVec_nonneg (a - M⁻¹ *ᵥ Q))).1

/-- For positive-definite `M : Matrix n n 𝕜`, Hermitian Gauss compulsion vanishes if and only if
`a` equals the unconstrained acceleration `M⁻¹ *ᵥ Q`. -/
theorem gaussCompulsionH_eq_zero_iff {M : Matrix n n 𝕜} (hM : M.PosDef) (Q a : n → 𝕜) :
    gaussCompulsionH M Q a = 0 ↔ a = unconstrainedAccel M Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ gaussCompulsionH_unconstrainedAccel M Q⟩
  rw [gaussCompulsionH_def, mul_eq_zero] at h
  have hre : RCLike.re (dotProduct (star (a - M⁻¹ *ᵥ Q)) (M *ᵥ (a - M⁻¹ *ᵥ Q))) = 0 :=
    h.resolve_left (by norm_num)
  by_contra hne
  have hpos : 0 < RCLike.re (dotProduct (star (a - M⁻¹ *ᵥ Q)) (M *ᵥ (a - M⁻¹ *ᵥ Q))) :=
    (RCLike.pos_iff.mp (hM.dotProduct_mulVec_pos (sub_ne_zero.mpr hne))).1
  exact hpos.ne' hre

end UdwadiaOperators

section GaussOrderedDefs

variable {R n : Type*} [Field R] [Fintype n] [DecidableEq n]

/-- Ordered-field Gauss compulsion function
`gaussCompulsion M Q a = (1 / 2) * (a - M⁻¹ *ᵥ Q) ⬝ᵥ (M *ᵥ (a - M⁻¹ *ᵥ Q))`. -/
noncomputable def gaussCompulsion (M : Matrix n n R) (Q a : n → R) : R :=
  (1 / 2 : R) * dotProduct (a - M⁻¹ *ᵥ Q) (M *ᵥ (a - M⁻¹ *ᵥ Q))

/-- Definitional formula for `Dynamics.gaussCompulsion`. -/
theorem gaussCompulsion_def (M : Matrix n n R) (Q a : n → R) :
    gaussCompulsion M Q a = (1 / 2 : R) * dotProduct (a - M⁻¹ *ᵥ Q) (M *ᵥ (a - M⁻¹ *ᵥ Q)) := rfl

@[simp, grind =]
theorem gaussCompulsion_unconstrainedAccel (M : Matrix n n R) (Q : n → R) :
    gaussCompulsion M Q (unconstrainedAccel M Q) = 0 := by
  simp [gaussCompulsion_def, unconstrainedAccel_def]

/-- For positive-definite `M` over a trivially starred ordered field `R`, Gauss's compulsion
function is everywhere nonnegative. -/
theorem gaussCompulsion_nonneg [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R]
    {M : Matrix n n R} (hM : M.PosDef) (Q a : n → R) :
    0 ≤ gaussCompulsion M Q a := by
  rw [gaussCompulsion_def]
  exact mul_nonneg (by positivity)
    (by simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (a - M⁻¹ *ᵥ Q))

/-- For positive-definite `M` over a trivially starred ordered field `R`, Gauss's compulsion
vanishes if and only if `a` equals the unconstrained acceleration `M⁻¹ *ᵥ Q`. -/
theorem gaussCompulsion_eq_zero_iff [LinearOrder R] [IsStrictOrderedRing R]
    [StarRing R] [TrivialStar R] {M : Matrix n n R} (hM : M.PosDef) (Q a : n → R) :
    gaussCompulsion M Q a = 0 ↔ a = unconstrainedAccel M Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ gaussCompulsion_unconstrainedAccel M Q⟩
  rw [gaussCompulsion_def, mul_eq_zero] at h
  have hzero : dotProduct (a - M⁻¹ *ᵥ Q) (M *ᵥ (a - M⁻¹ *ᵥ Q)) = 0 :=
    h.resolve_left (by norm_num)
  by_contra hne
  have hpos : 0 < dotProduct (a - M⁻¹ *ᵥ Q) (M *ᵥ (a - M⁻¹ *ᵥ Q)) := by
    simpa only [star_trivial, unconstrainedAccel_def] using
      hM.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  exact hpos.ne' hzero

end GaussOrderedDefs

section WeightedMinNormBridge

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Expresses `udwadiaAccel` over `ℝ` as the unconstrained acceleration shifted by the
`M⁻¹`-weighted minimum-norm correction
`Matrix.weightedMinNormSolPinv M⁻¹ A (b - (A * M⁻¹) *ᵥ Q)`. -/
theorem udwadiaAccel_eq_unconstrainedAccel_add_weightedMinNormSolPinv {M : Matrix n n ℝ}
    (hM : M.PosDef) (A : Matrix m n ℝ) (Q : n → ℝ) (b : m → ℝ) :
    udwadiaAccel M A Q b =
      unconstrainedAccel M Q + Matrix.weightedMinNormSolPinv M⁻¹ A (b - (A * M⁻¹) *ᵥ Q) := by
  rw [udwadiaAccel_def, unconstrainedAccel_def, Matrix.weightedMinNormSolPinv_def,
    Matrix.inv_cfcSqrt_mul_pinv_mul_inv_cfcSqrt hM]

end WeightedMinNormBridge

/-! ### 3. Core Udwadia–Kalaba Theorems and Full-Row-Rank Specialization -/

section CoreTheorems

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Udwadia–Kalaba equation of motion**: for positive-definite `M`,
`M *ᵥ udwadiaAccel M A Q b = Q + udwadiaForce M A Q b`. -/
theorem mulVec_udwadiaAccel {M : Matrix n n 𝕜} (hM : M.PosDef) (A : Matrix m n 𝕜)
    (Q : n → 𝕜) (b : m → 𝕜) :
    M *ᵥ udwadiaAccel M A Q b = Q + udwadiaForce M A Q b := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hmul : M * (CFC.sqrt M)⁻¹ = CFC.sqrt M := by
    have hsqrt : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
    have hdet_s : IsUnit (CFC.sqrt M).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hM.isStrictlyPositive.isUnit_cfcSqrt M)
    nth_rw 1 [← hsqrt]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet_s, Matrix.mul_one]
  rw [udwadiaAccel_def, udwadiaForce_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc M (CFC.sqrt M)⁻¹, hmul]

/-- Acceleration decomposition `udwadiaAccel M A Q b = unconstrainedAccel M Q + M⁻¹ *ᵥ udwadiaForce`
for positive-definite `M`. -/
theorem udwadiaAccel_eq_unconstrainedAccel_add_inv_mulVec_udwadiaForce {M : Matrix n n 𝕜}
    (hM : M.PosDef) (A : Matrix m n 𝕜) (Q : n → 𝕜) (b : m → 𝕜) :
    udwadiaAccel M A Q b = unconstrainedAccel M Q + M⁻¹ *ᵥ udwadiaForce M A Q b := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have h := congrArg (M⁻¹ *ᵥ ·) (mulVec_udwadiaAccel hM A Q b)
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_add, ← unconstrainedAccel_def] at h

/-- **D'Alembert / conjugate-transpose Lagrange multiplier form**:
`udwadiaForce M A Q b = Aᴴ *ᵥ udwadiaMultiplierH M A Q b` for positive-definite `M`. -/
theorem udwadiaForce_eq_conjTranspose_mulVec_udwadiaMultiplierH {M : Matrix n n 𝕜} (hM : M.PosDef)
    (A : Matrix m n 𝕜) (Q : n → 𝕜) (b : m → 𝕜) :
    udwadiaForce M A Q b = Aᴴ *ᵥ udwadiaMultiplierH M A Q b := by
  rw [udwadiaForce_def, Matrix.cfcSqrt_mul_pinv_mul_inv_cfcSqrt_conjTranspose hM,
    ← Matrix.mulVec_mulVec, udwadiaMultiplierH_def]

/-- **D'Alembert's principle of zero virtual work (Hermitian form)**: for any virtual
displacement `v` satisfying `A *ᵥ v = 0`, one has `star v ⬝ᵥ udwadiaForce M A Q b = 0`. -/
theorem dotProduct_star_udwadiaForce_eq_zero_of_mulVec_eq_zero {M : Matrix n n 𝕜} (hM : M.PosDef)
    {A : Matrix m n 𝕜} (Q : n → 𝕜) (b : m → 𝕜) {v : n → 𝕜} (hv : A *ᵥ v = 0) :
    dotProduct (star v) (udwadiaForce M A Q b) = 0 := by
  rw [udwadiaForce_eq_conjTranspose_mulVec_udwadiaMultiplierH hM, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, star_star, hv, star_zero, zero_dotProduct]

/-- If the unconstrained acceleration `M⁻¹ *ᵥ Q` already satisfies `A *ᵥ (M⁻¹ *ᵥ Q) = b`, then
the Udwadia–Kalaba constraint force vanishes. -/
theorem udwadiaForce_eq_zero_of_mulVec_unconstrainedAccel (M : Matrix n n 𝕜) (A : Matrix m n 𝕜)
    {Q : n → 𝕜} {b : m → 𝕜} (hb : A *ᵥ unconstrainedAccel M Q = b) :
    udwadiaForce M A Q b = 0 := by
  have hsub : b - (A * M⁻¹) *ᵥ Q = 0 := by
    rw [← Matrix.mulVec_mulVec Q A M⁻¹, ← unconstrainedAccel_def, hb, sub_self]
  rw [udwadiaForce_def, hsub, Matrix.mulVec_zero]

/-- **Constraint satisfaction**: if `M` is positive definite and `b ∈ Set.range A.mulVec`, then
`A *ᵥ udwadiaAccel M A Q b = b`. -/
theorem constraint_udwadiaAccel_of_mem_range {M : Matrix n n 𝕜} (hM : M.PosDef)
    {A : Matrix m n 𝕜} (Q : n → 𝕜) {b : m → 𝕜} (hb : b ∈ Set.range A.mulVec) :
    A *ᵥ udwadiaAccel M A Q b = b := by
  obtain ⟨v, rfl⟩ := hb
  let X : Matrix m n 𝕜 := A * (CFC.sqrt M)⁻¹
  let w : n → 𝕜 := CFC.sqrt M *ᵥ (v - M⁻¹ *ᵥ Q)
  have hsqrt_unit : IsUnit (CFC.sqrt M) := hM.isStrictlyPositive.isUnit_cfcSqrt M
  have hsqrt_inv : (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hsqrt_unit)
  have hXw : X *ᵥ w = A *ᵥ v - (A * M⁻¹) *ᵥ Q := by
    dsimp only [X, w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc A (CFC.sqrt M)⁻¹ (CFC.sqrt M),
      hsqrt_inv, Matrix.mul_one, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  have hproj : (X * X.pinv) *ᵥ (X *ᵥ w) = X *ᵥ w := by
    rw [← Matrix.mul_pinv_conjTranspose_mul_self_mul_conjTranspose, Matrix.mulVec_mulVec,
      Matrix.mul_assoc X (Xᴴ * X).pinv Xᴴ, Matrix.mul_assoc X ((Xᴴ * X).pinv * Xᴴ) X,
      Matrix.pinv_conjTranspose_mul_self_mul_conjTranspose, ← Matrix.mul_assoc X X.pinv X,
      Matrix.mul_pinv_mul_self]
  dsimp only [X] at hproj
  rw [udwadiaAccel_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc A (CFC.sqrt M)⁻¹ (A * (CFC.sqrt M)⁻¹).pinv, ← hXw, hproj, hXw,
    add_sub_cancel]

/-- **Exact constraint-satisfaction characterization**: for positive-definite `M`,
`A *ᵥ udwadiaAccel M A Q b = b ↔ b ∈ Set.range A.mulVec`. -/
theorem constraint_udwadiaAccel_iff_mem_range {M : Matrix n n 𝕜} (hM : M.PosDef)
    (A : Matrix m n 𝕜) (Q : n → 𝕜) (b : m → 𝕜) :
    A *ᵥ udwadiaAccel M A Q b = b ↔ b ∈ Set.range A.mulVec :=
  ⟨fun h ↦ ⟨udwadiaAccel M A Q b, h⟩, constraint_udwadiaAccel_of_mem_range hM Q⟩

private lemma posDef_mul_inv_mul_conjTranspose_of_injective {M : Matrix n n 𝕜} (hM : M.PosDef)
    {A : Matrix m n 𝕜} (hA : Function.Injective Aᴴ.mulVec) :
    (A * M⁻¹ * Aᴴ).PosDef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using hM.inv.conjTranspose_mul_mul_same hA

/-- **Full-row-rank conjugate-transpose multiplier formula**: when `M` is positive definite and
`Aᴴ.mulVec` is injective, `udwadiaMultiplierH M A Q b =
  (A * M⁻¹ * Aᴴ)⁻¹ *ᵥ (b - (A * M⁻¹) *ᵥ Q)`. -/
theorem udwadiaMultiplierH_eq_inv_of_injective [DecidableEq m] {M : Matrix n n 𝕜} (hM : M.PosDef)
    {A : Matrix m n 𝕜} (hA : Function.Injective Aᴴ.mulVec) (Q : n → 𝕜) (b : m → 𝕜) :
    udwadiaMultiplierH M A Q b = (A * M⁻¹ * Aᴴ)⁻¹ *ᵥ (b - (A * M⁻¹) *ᵥ Q) := by
  rw [udwadiaMultiplierH_def,
    (posDef_mul_inv_mul_conjTranspose_of_injective hM hA).isUnit.pinv_eq_inv]

/-- **Full-row-rank conjugate-transpose Udwadia–Kalaba force**: when `M` is positive definite and
`Aᴴ.mulVec` is injective, `udwadiaForce M A Q b =
  (Aᴴ * (A * M⁻¹ * Aᴴ)⁻¹) *ᵥ (b - (A * M⁻¹) *ᵥ Q)`. -/
theorem udwadiaForce_eq_inv_of_injective_conjTranspose [DecidableEq m] {M : Matrix n n 𝕜}
    (hM : M.PosDef) {A : Matrix m n 𝕜} (hA : Function.Injective Aᴴ.mulVec)
    (Q : n → 𝕜) (b : m → 𝕜) :
    udwadiaForce M A Q b = (Aᴴ * (A * M⁻¹ * Aᴴ)⁻¹) *ᵥ (b - (A * M⁻¹) *ᵥ Q) := by
  rw [udwadiaForce_eq_conjTranspose_mulVec_udwadiaMultiplierH hM,
    udwadiaMultiplierH_eq_inv_of_injective hM hA, Matrix.mulVec_mulVec]

/-- **Full-row-rank conjugate-transpose Udwadia–Kalaba acceleration**: when `M` is positive
definite and `Aᴴ.mulVec` is injective,
`udwadiaAccel M A Q b = M⁻¹ *ᵥ Q + (M⁻¹ * Aᴴ * (A * M⁻¹ * Aᴴ)⁻¹) *ᵥ (b - (A * M⁻¹) *ᵥ Q)`. -/
theorem udwadiaAccel_eq_inv_of_injective_conjTranspose [DecidableEq m] {M : Matrix n n 𝕜}
    (hM : M.PosDef) {A : Matrix m n 𝕜} (hA : Function.Injective Aᴴ.mulVec)
    (Q : n → 𝕜) (b : m → 𝕜) :
    udwadiaAccel M A Q b =
      M⁻¹ *ᵥ Q + (M⁻¹ * Aᴴ * (A * M⁻¹ * Aᴴ)⁻¹) *ᵥ (b - (A * M⁻¹) *ᵥ Q) := by
  rw [udwadiaAccel_def, Matrix.inv_cfcSqrt_mul_pinv_mul_inv_cfcSqrt_conjTranspose hM,
    (posDef_mul_inv_mul_conjTranspose_of_injective hM hA).isUnit.pinv_eq_inv]

end CoreTheorems

section RealCoreSpecialization

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Real D'Alembert / Lagrange multiplier form**: `udwadiaForce M A Q b = Aᵀ *ᵥ udwadiaMultiplier`
for positive-definite `M : Matrix n n ℝ`. -/
theorem udwadiaForce_eq_transpose_mulVec_udwadiaMultiplier {M : Matrix n n ℝ} (hM : M.PosDef)
    (A : Matrix m n ℝ) (Q : n → ℝ) (b : m → ℝ) :
    udwadiaForce M A Q b = Aᵀ *ᵥ udwadiaMultiplier M A Q b := by
  rw [udwadiaForce_eq_conjTranspose_mulVec_udwadiaMultiplierH hM,
    udwadiaMultiplier_eq_udwadiaMultiplierH, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- **Real D'Alembert's principle of zero virtual work**: for any virtual displacement `v`
satisfying `A *ᵥ v = 0`, one has `v ⬝ᵥ udwadiaForce M A Q b = 0`. -/
theorem dotProduct_udwadiaForce_eq_zero_of_mulVec_eq_zero {M : Matrix n n ℝ} (hM : M.PosDef)
    {A : Matrix m n ℝ} (Q : n → ℝ) (b : m → ℝ) {v : n → ℝ} (hv : A *ᵥ v = 0) :
    dotProduct v (udwadiaForce M A Q b) = 0 := by
  simpa only [star_trivial] using
    dotProduct_star_udwadiaForce_eq_zero_of_mulVec_eq_zero hM Q b hv

/-- **Real full-row-rank multiplier formula**: when `M` is positive definite and `Aᵀ.mulVec` is
injective, `udwadiaMultiplier M A Q b = (A * M⁻¹ * Aᵀ)⁻¹ *ᵥ (b - (A * M⁻¹) *ᵥ Q)`. -/
theorem udwadiaMultiplier_eq_inv_of_injective [DecidableEq m] {M : Matrix n n ℝ} (hM : M.PosDef)
    {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec) (Q : n → ℝ) (b : m → ℝ) :
    udwadiaMultiplier M A Q b = (A * M⁻¹ * Aᵀ)⁻¹ *ᵥ (b - (A * M⁻¹) *ᵥ Q) := by
  have hAH : Function.Injective Aᴴ.mulVec := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  rw [udwadiaMultiplier_eq_udwadiaMultiplierH,
    udwadiaMultiplierH_eq_inv_of_injective hM hAH,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- **Real full-row-rank Udwadia–Kalaba force**: when `M` is positive definite and `Aᵀ.mulVec` is
injective, `udwadiaForce M A Q b = (Aᵀ * (A * M⁻¹ * Aᵀ)⁻¹) *ᵥ (b - (A * M⁻¹) *ᵥ Q)`. -/
theorem udwadiaForce_eq_inv_of_injective [DecidableEq m] {M : Matrix n n ℝ} (hM : M.PosDef)
    {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec) (Q : n → ℝ) (b : m → ℝ) :
    udwadiaForce M A Q b = (Aᵀ * (A * M⁻¹ * Aᵀ)⁻¹) *ᵥ (b - (A * M⁻¹) *ᵥ Q) := by
  have hAH : Function.Injective Aᴴ.mulVec := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    udwadiaForce_eq_inv_of_injective_conjTranspose hM hAH Q b

/-- **Real full-row-rank Udwadia–Kalaba acceleration**: when `M` is positive definite and
`Aᵀ.mulVec` is injective,
`udwadiaAccel M A Q b = M⁻¹ *ᵥ Q + (M⁻¹ * Aᵀ * (A * M⁻¹ * Aᵀ)⁻¹) *ᵥ (b - (A * M⁻¹) *ᵥ Q)`. -/
theorem udwadiaAccel_eq_inv_of_injective [DecidableEq m] {M : Matrix n n ℝ} (hM : M.PosDef)
    {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec) (Q : n → ℝ) (b : m → ℝ) :
    udwadiaAccel M A Q b =
      M⁻¹ *ᵥ Q + (M⁻¹ * Aᵀ * (A * M⁻¹ * Aᵀ)⁻¹) *ᵥ (b - (A * M⁻¹) *ᵥ Q) := by
  have hAH : Function.Injective Aᴴ.mulVec := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    udwadiaAccel_eq_inv_of_injective_conjTranspose hM hAH Q b

end RealCoreSpecialization

/-! ### 4. Gauss's Principle of Least Constraint -/

section GaussPrincipleH

private lemma star_dotProduct_star_mulVec_of_isHermitian {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) (u v : n → 𝕜) :
    dotProduct (star u) (M *ᵥ v) = star (dotProduct (star v) (M *ᵥ u)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hMij : star (M j i) = M i j := congrFun (congrFun hM.eq i) j
  rw [hMij]
  ring

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Hermitian Pythagorean splitting of Gauss's compulsion**: for positive-definite
`M : Matrix n n 𝕜` over `[RCLike 𝕜]` and any feasible acceleration `a` with `A *ᵥ a = b`, writing
`a_c := udwadiaAccel M A Q b`, one has
`gaussCompulsionH M Q a =
  gaussCompulsionH M Q a_c + (1 / 2) * RCLike.re (star (a - a_c) ⬝ᵥ (M *ᵥ (a - a_c)))`. -/
theorem gaussCompulsionH_eq_gaussCompulsionH_udwadiaAccel_add {M : Matrix n n 𝕜} (hM : M.PosDef)
    {A : Matrix m n 𝕜} (Q : n → 𝕜) {b : m → 𝕜} {a : n → 𝕜} (ha : A *ᵥ a = b) :
    gaussCompulsionH M Q a =
      gaussCompulsionH M Q (udwadiaAccel M A Q b) +
        (1 / 2 : ℝ) *
          RCLike.re (dotProduct (star (a - udwadiaAccel M A Q b))
            (M *ᵥ (a - udwadiaAccel M A Q b))) := by
  let aC := udwadiaAccel M A Q b
  let u := aC - M⁻¹ *ᵥ Q
  let v := a - aC
  have hb : b ∈ Set.range A.mulVec := ⟨a, ha⟩
  have hAv : A *ᵥ v = 0 := by
    rw [Matrix.mulVec_sub, ha, constraint_udwadiaAccel_of_mem_range hM Q hb, sub_self]
  have hMu : M *ᵥ u = udwadiaForce M A Q b := by
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
    rw [Matrix.mulVec_sub, mulVec_udwadiaAccel hM, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, add_sub_cancel_left]
  have horth1 : dotProduct (star v) (M *ᵥ u) = 0 := by
    rw [hMu]
    exact dotProduct_star_udwadiaForce_eq_zero_of_mulVec_eq_zero hM Q b hAv
  have horth2 : dotProduct (star u) (M *ᵥ v) = 0 := by
    rw [star_dotProduct_star_mulVec_of_isHermitian hM.isHermitian u v, horth1, star_zero]
  have hsplit : a - M⁻¹ *ᵥ Q = u + v := by
    dsimp only [u, v]
    abel
  rw [gaussCompulsionH_def, gaussCompulsionH_def, hsplit, star_add, Matrix.mulVec_add,
    add_dotProduct, dotProduct_add, dotProduct_add, horth1, horth2, add_zero, zero_add,
    map_add, mul_add]

/-- **Strict Hermitian Gauss compulsion gap**: for positive-definite `M : Matrix n n 𝕜` and
feasible `a` (`A *ᵥ a = b`) with `a ≠ udwadiaAccel M A Q b`, one has
`gaussCompulsionH M Q (udwadiaAccel M A Q b) < gaussCompulsionH M Q a`. -/
theorem gaussCompulsionH_udwadiaAccel_lt_of_ne {M : Matrix n n 𝕜} (hM : M.PosDef)
    {A : Matrix m n 𝕜} (Q : n → 𝕜) {b : m → 𝕜} {a : n → 𝕜} (ha : A *ᵥ a = b)
    (hne : a ≠ udwadiaAccel M A Q b) :
    gaussCompulsionH M Q (udwadiaAccel M A Q b) < gaussCompulsionH M Q a := by
  rw [gaussCompulsionH_eq_gaussCompulsionH_udwadiaAccel_add hM Q ha]
  have hpos :
      0 < RCLike.re (dotProduct (star (a - udwadiaAccel M A Q b))
        (M *ᵥ (a - udwadiaAccel M A Q b))) :=
    (RCLike.pos_iff.mp (hM.dotProduct_mulVec_pos (sub_ne_zero.mpr hne))).1
  linarith

/-- **Hermitian Gauss principle of least constraint (`IsLeast`)**: when `M : Matrix n n 𝕜` is
positive definite and `b ∈ Set.range A.mulVec`, `udwadiaAccel M A Q b` minimizes
`gaussCompulsionH M Q` over `{x | A *ᵥ x = b}`. -/
theorem isLeast_gaussCompulsionH_udwadiaAccel {M : Matrix n n 𝕜} (hM : M.PosDef)
    (A : Matrix m n 𝕜) (Q : n → 𝕜) {b : m → 𝕜} (hb : b ∈ Set.range A.mulVec) :
    IsLeast (gaussCompulsionH M Q '' {x | A *ᵥ x = b})
      (gaussCompulsionH M Q (udwadiaAccel M A Q b)) := by
  refine ⟨⟨udwadiaAccel M A Q b, constraint_udwadiaAccel_of_mem_range hM Q hb, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  rw [gaussCompulsionH_eq_gaussCompulsionH_udwadiaAccel_add hM Q ha]
  have hnonneg :
      0 ≤ (1 / 2 : ℝ) *
        RCLike.re (dotProduct (star (a - udwadiaAccel M A Q b))
          (M *ᵥ (a - udwadiaAccel M A Q b))) :=
    mul_nonneg (by positivity)
      (RCLike.nonneg_iff.mp (hM.posSemidef.dotProduct_mulVec_nonneg _)).1
  exact le_add_of_nonneg_right hnonneg

/-- **Hermitian unique minimizer characterization (`≤` form)**: for positive-definite
`M : Matrix n n 𝕜` and feasible `a` (`A *ᵥ a = b`),
`gaussCompulsionH M Q a ≤ gaussCompulsionH M Q (udwadiaAccel M A Q b)` holds if and only if
`a = udwadiaAccel M A Q b`. -/
theorem gaussCompulsionH_le_udwadiaAccel_iff {M : Matrix n n 𝕜} (hM : M.PosDef)
    {A : Matrix m n 𝕜} (Q : n → 𝕜) {b : m → 𝕜} {a : n → 𝕜} (ha : A *ᵥ a = b) :
    gaussCompulsionH M Q a ≤ gaussCompulsionH M Q (udwadiaAccel M A Q b) ↔
      a = udwadiaAccel M A Q b := by
  refine ⟨fun hle ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  exact (gaussCompulsionH_udwadiaAccel_lt_of_ne hM Q ha hne).not_ge hle

/-- **Hermitian unique minimizer characterization (`=` form)**: for positive-definite
`M : Matrix n n 𝕜` and feasible `a` (`A *ᵥ a = b`),
`gaussCompulsionH M Q a = gaussCompulsionH M Q (udwadiaAccel M A Q b)` holds if and only if
`a = udwadiaAccel M A Q b`. -/
theorem gaussCompulsionH_eq_udwadiaAccel_iff {M : Matrix n n 𝕜} (hM : M.PosDef)
    {A : Matrix m n 𝕜} (Q : n → 𝕜) {b : m → 𝕜} {a : n → 𝕜} (ha : A *ᵥ a = b) :
    gaussCompulsionH M Q a = gaussCompulsionH M Q (udwadiaAccel M A Q b) ↔
      a = udwadiaAccel M A Q b := by
  refine ⟨fun heq ↦ (gaussCompulsionH_le_udwadiaAccel_iff hM Q ha).mp heq.le,
    fun h ↦ by rw [h]⟩

end GaussPrincipleH

section GaussPrincipleReal

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private lemma gaussCompulsion_eq_gaussCompulsionH (M : Matrix n n ℝ) (Q a : n → ℝ) :
    gaussCompulsion M Q a = gaussCompulsionH M Q a := by
  simp only [gaussCompulsion_def, gaussCompulsionH_def, star_trivial, RCLike.re_to_real]

/-- **Pythagorean splitting of Gauss's compulsion**: for positive-definite `M` and any feasible
acceleration `a` with `A *ᵥ a = b`, writing `a_c := udwadiaAccel M A Q b`, one has
`gaussCompulsion M Q a = gaussCompulsion M Q a_c + (1 / 2) * (a - a_c) ⬝ᵥ (M *ᵥ (a - a_c))`. -/
theorem gaussCompulsion_eq_gaussCompulsion_udwadiaAccel_add {M : Matrix n n ℝ} (hM : M.PosDef)
    {A : Matrix m n ℝ} (Q : n → ℝ) {b : m → ℝ} {a : n → ℝ} (ha : A *ᵥ a = b) :
    gaussCompulsion M Q a =
      gaussCompulsion M Q (udwadiaAccel M A Q b) +
        (1 / 2 : ℝ) * dotProduct (a - udwadiaAccel M A Q b) (M *ᵥ (a - udwadiaAccel M A Q b)) := by
  simpa only [gaussCompulsion_eq_gaussCompulsionH, star_trivial, RCLike.re_to_real] using
    gaussCompulsionH_eq_gaussCompulsionH_udwadiaAccel_add hM Q ha

/-- **Strict Gauss compulsion gap**: for positive-definite `M` and feasible `a` (`A *ᵥ a = b`)
with `a ≠ udwadiaAccel M A Q b`, one has
`gaussCompulsion M Q (udwadiaAccel M A Q b) < gaussCompulsion M Q a`. -/
theorem gaussCompulsion_udwadiaAccel_lt_of_ne {M : Matrix n n ℝ} (hM : M.PosDef)
    {A : Matrix m n ℝ} (Q : n → ℝ) {b : m → ℝ} {a : n → ℝ} (ha : A *ᵥ a = b)
    (hne : a ≠ udwadiaAccel M A Q b) :
    gaussCompulsion M Q (udwadiaAccel M A Q b) < gaussCompulsion M Q a := by
  simpa only [gaussCompulsion_eq_gaussCompulsionH] using
    gaussCompulsionH_udwadiaAccel_lt_of_ne hM Q ha hne

/-- **Gauss's principle of least constraint (`IsLeast`)**: when `M` is positive definite and
`b ∈ Set.range A.mulVec`, `udwadiaAccel M A Q b` minimizes `gaussCompulsion M Q` over the
feasible affine subspace `{x | A *ᵥ x = b}`. -/
theorem isLeast_gaussCompulsion_udwadiaAccel {M : Matrix n n ℝ} (hM : M.PosDef)
    (A : Matrix m n ℝ) (Q : n → ℝ) {b : m → ℝ} (hb : b ∈ Set.range A.mulVec) :
    IsLeast (gaussCompulsion M Q '' {x | A *ᵥ x = b})
      (gaussCompulsion M Q (udwadiaAccel M A Q b)) := by
  have h := isLeast_gaussCompulsionH_udwadiaAccel hM A Q hb
  have himg : gaussCompulsionH M Q '' {x | A *ᵥ x = b} =
      gaussCompulsion M Q '' {x | A *ᵥ x = b} := by
    ext y
    simp only [Set.mem_image, gaussCompulsion_eq_gaussCompulsionH]
  rwa [himg, ← gaussCompulsion_eq_gaussCompulsionH] at h

/-- **Unique minimizer characterization (`≤` form)**: for positive-definite `M` and feasible `a`
(`A *ᵥ a = b`), `gaussCompulsion M Q a ≤ gaussCompulsion M Q (udwadiaAccel M A Q b)` holds if
and only if `a = udwadiaAccel M A Q b`. -/
theorem gaussCompulsion_le_udwadiaAccel_iff {M : Matrix n n ℝ} (hM : M.PosDef)
    {A : Matrix m n ℝ} (Q : n → ℝ) {b : m → ℝ} {a : n → ℝ} (ha : A *ᵥ a = b) :
    gaussCompulsion M Q a ≤ gaussCompulsion M Q (udwadiaAccel M A Q b) ↔
      a = udwadiaAccel M A Q b := by
  simpa only [gaussCompulsion_eq_gaussCompulsionH] using
    gaussCompulsionH_le_udwadiaAccel_iff hM Q ha

/-- **Unique minimizer characterization (`=` form)**: for positive-definite `M` and feasible `a`
(`A *ᵥ a = b`), `gaussCompulsion M Q a = gaussCompulsion M Q (udwadiaAccel M A Q b)` holds if
and only if `a = udwadiaAccel M A Q b`. -/
theorem gaussCompulsion_eq_udwadiaAccel_iff {M : Matrix n n ℝ} (hM : M.PosDef)
    {A : Matrix m n ℝ} (Q : n → ℝ) {b : m → ℝ} {a : n → ℝ} (ha : A *ᵥ a = b) :
    gaussCompulsion M Q a = gaussCompulsion M Q (udwadiaAccel M A Q b) ↔
      a = udwadiaAccel M A Q b := by
  simpa only [gaussCompulsion_eq_gaussCompulsionH] using
    gaussCompulsionH_eq_udwadiaAccel_iff hM Q ha

end GaussPrincipleReal

/-! ### 5. Holonomic Second-Order Differentiation -/

section HolonomicDifferentiation

private lemma hasDerivAt_mulVec_entry {𝕜 m n : Type*} [NontriviallyNormedField 𝕜] [Fintype n]
    {A : 𝕜 → Matrix m n 𝕜} {A' : Matrix m n 𝕜} {q : 𝕜 → n → 𝕜} {q' : n → 𝕜} {t : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hq : ∀ j, HasDerivAt (fun s ↦ q s j) (q' j) t) (i : m) :
    HasDerivAt (fun s ↦ (A s *ᵥ q s) i) ((A' *ᵥ q t + A t *ᵥ q') i) t := by
  simp only [Matrix.mulVec, dotProduct]
  refine (HasDerivAt.fun_sum fun j _ ↦ (hA i j).mul (hq j)).congr_deriv ?_
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, add_comm]

/-- First-order differentiation of a parameterized linear constraint `A(s) *ᵥ q(s) = 0` over a
nontrivially normed field `𝕜`: if `A` and `q` are entrywise differentiable at `t` with derivatives
`A'` and `q'`, and `A(s) *ᵥ q(s) = 0` on a neighborhood of `t`, then `A(t) *ᵥ q' =
  -(A' *ᵥ q(t))`. -/
theorem mulVec_deriv_eq_neg_of_eventually_mulVec_eq_zero {𝕜 m n : Type*}
    [NontriviallyNormedField 𝕜] [Fintype n]
    {A : 𝕜 → Matrix m n 𝕜} {A' : Matrix m n 𝕜} {q : 𝕜 → n → 𝕜} {q' : n → 𝕜} {t : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hq : ∀ j, HasDerivAt (fun s ↦ q s j) (q' j) t)
    (hAq : ∀ᶠ s in nhds t, A s *ᵥ q s = 0) :
    A t *ᵥ q' = -(A' *ᵥ q t) := by
  ext i
  have hzero : HasDerivAt (fun s ↦ (A s *ᵥ q s) i) 0 t :=
    (hasDerivAt_const t (0 : 𝕜)).congr_of_eventuallyEq (hAq.mono fun _ hs ↦ congrFun hs i)
  have hsum : (A' *ᵥ q t + A t *ᵥ q') i = 0 :=
    (hasDerivAt_mulVec_entry hA hq i).unique hzero
  exact eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using hsum)

/-- **Second-order holonomic differentiation**: if `A : 𝕜 → Matrix m n 𝕜` and `q : 𝕜 → (n → 𝕜)`
over a nontrivially normed field `𝕜` have first entrywise derivatives `A'`, `q'` everywhere on `𝕜`
and second entrywise derivatives `A''`, `q''` at `t`, and `∀ s, A s *ᵥ q s = 0`, then
`A t *ᵥ q'' = -(A'' *ᵥ q t + (2 : 𝕜) • (A' t *ᵥ q' t))`. -/
theorem mulVec_second_deriv_eq_neg_of_mulVec_eq_zero {𝕜 m n : Type*}
    [NontriviallyNormedField 𝕜] [Fintype n]
    {A A' : 𝕜 → Matrix m n 𝕜} {A'' : Matrix m n 𝕜} {q q' : 𝕜 → n → 𝕜} {q'' : n → 𝕜} {t : 𝕜}
    (hA : ∀ s i j, HasDerivAt (fun r ↦ A r i j) (A' s i j) s)
    (hA' : ∀ i j, HasDerivAt (fun s ↦ A' s i j) (A'' i j) t)
    (hq : ∀ s j, HasDerivAt (fun r ↦ q r j) (q' s j) s)
    (hq' : ∀ j, HasDerivAt (fun s ↦ q' s j) (q'' j) t)
    (hAq : ∀ s, A s *ᵥ q s = 0) :
    A t *ᵥ q'' = -(A'' *ᵥ q t + (2 : 𝕜) • (A' t *ᵥ q' t)) := by
  have hfirst : ∀ s, A' s *ᵥ q s + A s *ᵥ q' s = 0 := by
    intro s
    have hs := mulVec_deriv_eq_neg_of_eventually_mulVec_eq_zero (hA s) (hq s)
      (Filter.Eventually.of_forall hAq)
    rw [hs, add_neg_cancel]
  ext i
  have h1 : HasDerivAt (fun s ↦ (A' s *ᵥ q s) i) ((A'' *ᵥ q t + A' t *ᵥ q' t) i) t :=
    hasDerivAt_mulVec_entry hA' (hq t) i
  have h2 : HasDerivAt (fun s ↦ (A s *ᵥ q' s) i) ((A' t *ᵥ q' t + A t *ᵥ q'') i) t :=
    hasDerivAt_mulVec_entry (hA t) hq' i
  have hsum : HasDerivAt (fun s ↦ (A' s *ᵥ q s + A s *ᵥ q' s) i)
      ((A'' *ᵥ q t + A' t *ᵥ q' t) i + (A' t *ᵥ q' t + A t *ᵥ q'') i) t := h1.add h2
  have hzero : HasDerivAt (fun s ↦ (A' s *ᵥ q s + A s *ᵥ q' s) i) 0 t :=
    (hasDerivAt_const t (0 : 𝕜)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ congrFun (hfirst s) i)
  have heq : (A'' *ᵥ q t + A' t *ᵥ q' t) i + (A' t *ᵥ q' t + A t *ᵥ q'') i = 0 :=
    hsum.unique hzero
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq ⊢
  calc (A t *ᵥ q'') i
      = ((A'' *ᵥ q t) i + (A' t *ᵥ q' t) i + ((A' t *ᵥ q' t) i + (A t *ᵥ q'') i)) -
          ((A'' *ᵥ q t) i + 2 * (A' t *ᵥ q' t) i) := by ring
    _ = 0 - ((A'' *ᵥ q t) i + 2 * (A' t *ᵥ q' t) i) := by rw [heq]
    _ = -((A'' *ᵥ q t) i + 2 * (A' t *ᵥ q' t) i) := zero_sub _

/-- **Constant-matrix second-order holonomic differentiation**: if `A : Matrix m n 𝕜` is
constant and `A *ᵥ q s = 0` for all `s`, then `A *ᵥ q'' = 0`. -/
theorem const_mulVec_second_deriv_eq_zero {𝕜 m n : Type*} [NontriviallyNormedField 𝕜] [Fintype n]
    (A : Matrix m n 𝕜) {q q' : 𝕜 → n → 𝕜} {q'' : n → 𝕜} {t : 𝕜}
    (hq : ∀ s j, HasDerivAt (fun r ↦ q r j) (q' s j) s)
    (hq' : ∀ j, HasDerivAt (fun s ↦ q' s j) (q'' j) t)
    (hAq : ∀ s, A *ᵥ q s = 0) :
    A *ᵥ q'' = 0 := by
  have h := mulVec_second_deriv_eq_neg_of_mulVec_eq_zero
    (A := fun _ ↦ A) (A' := fun _ ↦ 0) (A'' := 0)
    (fun _ _ _ ↦ hasDerivAt_const _ _) (fun _ _ ↦ hasDerivAt_const _ _) hq hq' hAq
  simpa only [Matrix.zero_mulVec, smul_zero, add_zero, neg_zero] using h

end HolonomicDifferentiation

/-! ### 6. Block-Decoupled Mass Invariance -/

section BlockDecoupling

private lemma conjTranspose_fromCols {𝕜 m n₁ n₂ : Type*} [Star 𝕜]
    (A₁ : Matrix m n₁ 𝕜) (A₂ : Matrix m n₂ 𝕜) :
    (fromCols A₁ A₂)ᴴ = fromRows A₁ᴴ A₂ᴴ := by
  ext (i | i) j <;> rfl

variable {𝕜 m n₁ n₂ : Type*} [RCLike 𝕜] [Fintype m] [Fintype n₁] [Fintype n₂]
  [DecidableEq n₁] [DecidableEq n₂]

/-- Block-decoupled Hermitian multiplier invariance: when `M = fromBlocks M₁ 0 0 M₂` with
`M₁, M₂ > 0`, `A = fromCols 0 A₂`, and `Q = Sum.elim Q₁ Q₂`, the conjugate-transpose Lagrange
multiplier equals `udwadiaMultiplierH M₂ A₂ Q₂ b` independently of `M₁` and `Q₁`. -/
theorem udwadiaMultiplierH_fromBlocks_fromCols {M₁ : Matrix n₁ n₁ 𝕜} {M₂ : Matrix n₂ n₂ 𝕜}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (A₂ : Matrix m n₂ 𝕜) (Q₁ : n₁ → 𝕜) (Q₂ : n₂ → 𝕜)
    (b : m → 𝕜) :
    udwadiaMultiplierH (fromBlocks M₁ 0 0 M₂) (fromCols (0 : Matrix m n₁ 𝕜) A₂)
        (Sum.elim Q₁ Q₂) b =
      udwadiaMultiplierH M₂ A₂ Q₂ b := by
  let M := fromBlocks M₁ (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) M₂
  let A := fromCols (0 : Matrix m n₁ 𝕜) A₂
  have hMinv : M⁻¹ = fromBlocks M₁⁻¹ 0 0 M₂⁻¹ := inv_fromBlocks_diagonal hM₁ hM₂
  have hAMinv : A * M⁻¹ = fromCols 0 (A₂ * M₂⁻¹) := by
    simp only [A, hMinv, fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.mul_zero, zero_add]
  have hGram : A * M⁻¹ * Aᴴ = A₂ * M₂⁻¹ * A₂ᴴ := by
    rw [hAMinv, conjTranspose_fromCols, fromCols_mul_fromRows, Matrix.zero_mul, zero_add]
  have hrhs : b - (A * M⁻¹) *ᵥ Sum.elim Q₁ Q₂ = b - (A₂ * M₂⁻¹) *ᵥ Q₂ := by
    rw [hAMinv, fromCols_mulVec_sumElim, Matrix.zero_mulVec, zero_add]
  rw [udwadiaMultiplierH_def, udwadiaMultiplierH_def, hGram, hrhs]

/-- Block-decoupled real multiplier invariance: when `M = fromBlocks M₁ 0 0 M₂` with `M₁, M₂ > 0`,
`A = fromCols 0 A₂`, and `Q = Sum.elim Q₁ Q₂`, the real Lagrange multiplier equals
`udwadiaMultiplier M₂ A₂ Q₂ b` independently of `M₁` and `Q₁`. -/
theorem udwadiaMultiplier_fromBlocks_fromCols {M₁ : Matrix n₁ n₁ ℝ} {M₂ : Matrix n₂ n₂ ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (A₂ : Matrix m n₂ ℝ) (Q₁ : n₁ → ℝ) (Q₂ : n₂ → ℝ)
    (b : m → ℝ) :
    udwadiaMultiplier (fromBlocks M₁ 0 0 M₂) (fromCols (0 : Matrix m n₁ ℝ) A₂)
        (Sum.elim Q₁ Q₂) b =
      udwadiaMultiplier M₂ A₂ Q₂ b := by
  rw [udwadiaMultiplier_eq_udwadiaMultiplierH, udwadiaMultiplier_eq_udwadiaMultiplierH]
  exact udwadiaMultiplierH_fromBlocks_fromCols hM₁ hM₂ A₂ Q₁ Q₂ b

/-- **Block-decoupled constraint-force invariance**: for `M = fromBlocks M₁ 0 0 M₂` (`M₁, M₂ > 0`),
`A = fromCols 0 A₂`, and `Q = Sum.elim Q₁ Q₂`, the Udwadia–Kalaba constraint force is
`Sum.elim (0 : n₁ → 𝕜) (udwadiaForce M₂ A₂ Q₂ b)`, completely independent of `M₁` and `Q₁`. -/
theorem udwadiaForce_fromBlocks_fromCols {M₁ : Matrix n₁ n₁ 𝕜} {M₂ : Matrix n₂ n₂ 𝕜}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (A₂ : Matrix m n₂ 𝕜) (Q₁ : n₁ → 𝕜) (Q₂ : n₂ → 𝕜)
    (b : m → 𝕜) :
    udwadiaForce (fromBlocks M₁ 0 0 M₂) (fromCols (0 : Matrix m n₁ 𝕜) A₂)
        (Sum.elim Q₁ Q₂) b =
      Sum.elim (0 : n₁ → 𝕜) (udwadiaForce M₂ A₂ Q₂ b) := by
  have hM : (fromBlocks M₁ (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) M₂).PosDef :=
    posDef_fromBlocks_diagonal hM₁ hM₂
  rw [udwadiaForce_eq_conjTranspose_mulVec_udwadiaMultiplierH hM,
    udwadiaMultiplierH_fromBlocks_fromCols hM₁ hM₂, conjTranspose_fromCols, conjTranspose_zero,
    fromRows_mulVec, Matrix.zero_mulVec,
    ← udwadiaForce_eq_conjTranspose_mulVec_udwadiaMultiplierH hM₂]

/-- **Block-decoupled acceleration splitting**: for `M = fromBlocks M₁ 0 0 M₂` (`M₁, M₂ > 0`),
`A = fromCols 0 A₂`, and `Q = Sum.elim Q₁ Q₂`, the Udwadia–Kalaba acceleration splits as
`Sum.elim (unconstrainedAccel M₁ Q₁) (udwadiaAccel M₂ A₂ Q₂ b)`. -/
theorem udwadiaAccel_fromBlocks_fromCols {M₁ : Matrix n₁ n₁ 𝕜} {M₂ : Matrix n₂ n₂ 𝕜}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (A₂ : Matrix m n₂ 𝕜) (Q₁ : n₁ → 𝕜) (Q₂ : n₂ → 𝕜)
    (b : m → 𝕜) :
    udwadiaAccel (fromBlocks M₁ 0 0 M₂) (fromCols (0 : Matrix m n₁ 𝕜) A₂)
        (Sum.elim Q₁ Q₂) b =
      Sum.elim (unconstrainedAccel M₁ Q₁) (udwadiaAccel M₂ A₂ Q₂ b) := by
  have hM : (fromBlocks M₁ (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) M₂).PosDef :=
    posDef_fromBlocks_diagonal hM₁ hM₂
  rw [udwadiaAccel_eq_unconstrainedAccel_add_inv_mulVec_udwadiaForce hM,
    udwadiaForce_fromBlocks_fromCols hM₁ hM₂, unconstrainedAccel_def,
    inv_fromBlocks_diagonal hM₁ hM₂, fromBlocks_mulVec, fromBlocks_mulVec]
  ext (i | j)
  · simp [unconstrainedAccel_def]
  · simp [udwadiaAccel_eq_unconstrainedAccel_add_inv_mulVec_udwadiaForce hM₂,
      unconstrainedAccel_def]

/-- **Decoupled mass invariance**: replacing the unconstrained mass block `M₁` by any other
positive-definite block `M₁'` leaves `udwadiaForce (fromBlocks M₁ 0 0 M₂) (fromCols 0 A₂) Q b`
unchanged for every generalized force `Q : n₁ ⊕ n₂ → 𝕜`. -/
theorem udwadiaForce_fromBlocks_fromCols_eq_of_posDef {M₁ M₁' : Matrix n₁ n₁ 𝕜}
    {M₂ : Matrix n₂ n₂ 𝕜} (hM₁ : M₁.PosDef) (hM₁' : M₁'.PosDef) (hM₂ : M₂.PosDef)
    (A₂ : Matrix m n₂ 𝕜) (Q : n₁ ⊕ n₂ → 𝕜) (b : m → 𝕜) :
    udwadiaForce (fromBlocks M₁ 0 0 M₂) (fromCols (0 : Matrix m n₁ 𝕜) A₂) Q b =
      udwadiaForce (fromBlocks M₁' 0 0 M₂) (fromCols (0 : Matrix m n₁ 𝕜) A₂) Q b := by
  have hQ : Q = Sum.elim (Q ∘ Sum.inl) (Q ∘ Sum.inr) := (Sum.elim_comp_inl_inr Q).symm
  conv_lhs => rw [hQ]
  conv_rhs => rw [hQ]
  rw [udwadiaForce_fromBlocks_fromCols hM₁ hM₂, udwadiaForce_fromBlocks_fromCols hM₁' hM₂]

end BlockDecoupling

/-! ### 7. Concrete `Fin 3` Positive and Sharpness Witnesses -/

section Witnesses

private lemma finThreeDiag_posDef {𝕜 : Type*} [RCLike 𝕜] :
    (diagonal ![1, 2, (4 : 𝕜)]).PosDef :=
  posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> exact RCLike.pos_iff.mpr ⟨by simp, by simp⟩

private lemma finThreeDiag_inv {𝕜 : Type*} [RCLike 𝕜] :
    (diagonal ![1, 2, (4 : 𝕜)])⁻¹ = diagonal ![1, 1 / 2, (1 / 4 : 𝕜)] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Concrete `[RCLike 𝕜]` positive witness in dimension `3` with a rank-deficient
`Fin 2 × Fin 3` constraint matrix `A = ![![1, 2, 2], ![-1, -2, -2]]` and weighted mass
`M = diagonal ![1, 2, 4]`: the Hermitian Gram matrix `A * M⁻¹ * Aᴴ = ![![4, -4], ![-4, 4]]` is
singular (`¬ IsUnit`), yet the pseudoinverse formulas yield exact closed-form
`udwadiaMultiplierH = ![1 / 2, -1 / 2]`, `udwadiaForce = ![1, 2, 2]`,
`udwadiaAccel = ![2, 2, 3 / 2]`, satisfy `A *ᵥ udwadiaAccel = b` and
`M *ᵥ udwadiaAccel = Q + udwadiaForce`, and strictly minimize `gaussCompulsionH M Q` (`2 < 35`)
over `{x | A *ᵥ x = b}`. -/
theorem udwadia_rank_deficient_witness {𝕜 : Type*} [RCLike 𝕜] :
    let M : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal ![1, 2, (4 : 𝕜)]
    let A : Matrix (Fin 2) (Fin 3) 𝕜 := Matrix.of ![![1, 2, (2 : 𝕜)], ![-1, -2, -2]]
    let Q : Fin 3 → 𝕜 := ![1, 2, (4 : 𝕜)]
    let b : Fin 2 → 𝕜 := ![9, (-9 : 𝕜)]
    let aAlt : Fin 3 → 𝕜 := ![9, 0, (0 : 𝕜)]
    let aC := udwadiaAccel M A Q b
    M.PosDef ∧ ¬ IsUnit (A * M⁻¹ * Aᴴ) ∧ b ∈ Set.range A.mulVec ∧
      udwadiaMultiplierH M A Q b = ![1 / 2, (-1 / 2 : 𝕜)] ∧
      udwadiaForce M A Q b = ![1, 2, (2 : 𝕜)] ∧
      aC = ![2, 2, (3 / 2 : 𝕜)] ∧
      A *ᵥ aC = b ∧
      M *ᵥ aC = Q + udwadiaForce M A Q b ∧
      A *ᵥ aAlt = b ∧
      gaussCompulsionH M Q aC = 2 ∧
      gaussCompulsionH M Q aAlt = 35 ∧
      gaussCompulsionH M Q aC < gaussCompulsionH M Q aAlt ∧
      IsLeast (gaussCompulsionH M Q '' {x | A *ᵥ x = b}) (gaussCompulsionH M Q aC) := by
  intro M A Q b aAlt aC
  have hM : M.PosDef := finThreeDiag_posDef
  have hGram : A * M⁻¹ * Aᴴ = Matrix.of ![![(4 : 𝕜), -4], ![-4, 4]] := by
    rw [show M⁻¹ = diagonal ![1, 1 / 2, (1 / 4 : 𝕜)] from finThreeDiag_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three, map_ofNat] <;> norm_num
  have hSing : ¬ IsUnit (A * M⁻¹ * Aᴴ) := by
    intro h
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h
    have hzero : (A * M⁻¹ * Aᴴ).det = 0 := by
      rw [hGram, det_fin_two]
      norm_num
    exact hdet.ne_zero hzero
  have hb_range : b ∈ Set.range A.mulVec := by
    refine ⟨aAlt, ?_⟩
    ext i
    fin_cases i <;> simp [A, aAlt, b, mulVec, dotProduct, Fin.sum_univ_three]
  have hGramPinv :
      (A * M⁻¹ * Aᴴ).pinv = Matrix.of ![![(1 / 16 : 𝕜), -1 / 16], ![-1 / 16, 1 / 16]] := by
    rw [hGram, Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMinvQ : M⁻¹ *ᵥ Q = ![1, 1, (1 : 𝕜)] := by
    rw [show M⁻¹ = diagonal ![1, 1 / 2, (1 / 4 : 𝕜)] from finThreeDiag_inv]
    ext i
    fin_cases i <;> simp [Q, mulVec_diagonal]
  have hAMQ : b - (A * M⁻¹) *ᵥ Q = ![4, (-4 : 𝕜)] := by
    rw [← Matrix.mulVec_mulVec, hMinvQ]
    ext i
    fin_cases i <;> simp [A, b] <;> norm_num
  have hLam : udwadiaMultiplierH M A Q b = ![1 / 2, (-1 / 2 : 𝕜)] := by
    rw [udwadiaMultiplierH_def, hGramPinv, hAMQ]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hForce : udwadiaForce M A Q b = ![1, 2, (2 : 𝕜)] := by
    rw [udwadiaForce_eq_conjTranspose_mulVec_udwadiaMultiplierH hM, hLam]
    ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two, map_ofNat] <;> norm_num
  have haC : aC = ![2, 2, (3 / 2 : 𝕜)] := by
    dsimp only [aC]
    rw [udwadiaAccel_eq_unconstrainedAccel_add_inv_mulVec_udwadiaForce hM, unconstrainedAccel_def,
      hMinvQ, hForce, show M⁻¹ = diagonal ![1, 1 / 2, (1 / 4 : 𝕜)] from finThreeDiag_inv]
    ext i
    fin_cases i <;> simp [mulVec_diagonal] <;> norm_num
  have hCon : A *ᵥ aC = b := constraint_udwadiaAccel_of_mem_range hM Q hb_range
  have hEom : M *ᵥ aC = Q + udwadiaForce M A Q b := mulVec_udwadiaAccel hM A Q b
  have haAlt : A *ᵥ aAlt = b := by
    ext i
    fin_cases i <;> simp [A, aAlt, b, mulVec, dotProduct, Fin.sum_univ_three]
  have hGC : gaussCompulsionH M Q aC = 2 := by
    rw [gaussCompulsionH_def, haC, hMinvQ]
    simp only [M, mulVec_diagonal, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.star_apply]
    norm_num
  have hGAlt : gaussCompulsionH M Q aAlt = 35 := by
    rw [gaussCompulsionH_def, hMinvQ]
    simp only [M, aAlt, mulVec_diagonal, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
      Pi.star_apply]
    norm_num
  exact ⟨hM, hSing, hb_range, hLam, hForce, haC, hCon, hEom, haAlt, hGC, hGAlt,
    by linarith, isLeast_gaussCompulsionH_udwadiaAccel hM A Q hb_range⟩

/-- Sharpness counterexample over `[RCLike 𝕜]` for `constraint_udwadiaAccel_iff_mem_range`: for
`M = diagonal ![1, 2, 4]`, `A = ![![1, 2, 2], ![-1, -2, -2]]`, `Q = ![1, 2, 4]`, and
inconsistent `b = ![1, 0]`, one has `b ∉ Set.range A.mulVec` and
`A *ᵥ udwadiaAccel M A Q b ≠ b`. -/
theorem udwadia_inconsistent_constraint_witness {𝕜 : Type*} [RCLike 𝕜] :
    let M : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal ![1, 2, (4 : 𝕜)]
    let A : Matrix (Fin 2) (Fin 3) 𝕜 := Matrix.of ![![1, 2, (2 : 𝕜)], ![-1, -2, -2]]
    let Q : Fin 3 → 𝕜 := ![1, 2, (4 : 𝕜)]
    let b : Fin 2 → 𝕜 := ![1, (0 : 𝕜)]
    M.PosDef ∧ b ∉ Set.range A.mulVec ∧ A *ᵥ udwadiaAccel M A Q b ≠ b := by
  intro M A Q b
  have hM : M.PosDef := finThreeDiag_posDef
  have hb_not : b ∉ Set.range A.mulVec := by
    rintro ⟨x, hx⟩
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    simp only [A, b, mulVec, dotProduct, Fin.sum_univ_three, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at h0 h1
    have h01 : (0 : 𝕜) = 1 := by linear_combination h0 + h1
    exact zero_ne_one h01
  exact ⟨hM, hb_not, fun h ↦ hb_not ((constraint_udwadiaAccel_iff_mem_range hM A Q b).mp h)⟩

/-- Concrete `ℝ` positive witness in dimension `3` with a rank-deficient `Fin 2 × Fin 3`
constraint matrix `A = ![![1, 2, 2], ![-1, -2, -2]]` and weighted mass `M = diagonal ![1, 2, 4]`. -/
theorem udwadia_rank_deficient_fin_three_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 4]
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 2, 2], ![-1, -2, -2]]
    let Q : Fin 3 → ℝ := ![1, 2, 4]
    let b : Fin 2 → ℝ := ![9, -9]
    let aAlt : Fin 3 → ℝ := ![9, 0, 0]
    let aC := udwadiaAccel M A Q b
    M.PosDef ∧ ¬ IsUnit (A * M⁻¹ * Aᵀ) ∧ b ∈ Set.range A.mulVec ∧
      udwadiaMultiplier M A Q b = ![1 / 2, -1 / 2] ∧
      udwadiaForce M A Q b = ![1, 2, 2] ∧
      aC = ![2, 2, 3 / 2] ∧
      A *ᵥ aC = b ∧
      M *ᵥ aC = Q + udwadiaForce M A Q b ∧
      A *ᵥ aAlt = b ∧
      gaussCompulsion M Q aC = 2 ∧
      gaussCompulsion M Q aAlt = 35 ∧
      gaussCompulsion M Q aC < gaussCompulsion M Q aAlt ∧
      IsLeast (gaussCompulsion M Q '' {x | A *ᵥ x = b}) (gaussCompulsion M Q aC) := by
  have h := udwadia_rank_deficient_witness (𝕜 := ℝ)
  have himg :
      (gaussCompulsionH (diagonal ![(1 : ℝ), 2, 4]) ![1, 2, 4] ''
        {x | Matrix.of ![![(1 : ℝ), 2, 2], ![-1, -2, -2]] *ᵥ x = ![9, -9]}) =
      (gaussCompulsion (diagonal ![(1 : ℝ), 2, 4]) ![1, 2, 4] ''
        {x | Matrix.of ![![(1 : ℝ), 2, 2], ![-1, -2, -2]] *ᵥ x = ![9, -9]}) := by
    ext y
    simp only [Set.mem_image, gaussCompulsion_eq_gaussCompulsionH]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, udwadiaMultiplier_eq_udwadiaMultiplierH,
    gaussCompulsion_eq_gaussCompulsionH, himg] using h

/-- Sharpness counterexample over `ℝ` for `constraint_udwadiaAccel_iff_mem_range`. -/
theorem udwadia_inconsistent_constraint_fin_three_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 4]
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 2, 2], ![-1, -2, -2]]
    let Q : Fin 3 → ℝ := ![1, 2, 4]
    let b : Fin 2 → ℝ := ![1, 0]
    M.PosDef ∧ b ∉ Set.range A.mulVec ∧ A *ᵥ udwadiaAccel M A Q b ≠ b :=
  udwadia_inconsistent_constraint_witness (𝕜 := ℝ)

end Witnesses

end Dynamics
