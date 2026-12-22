/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Symmetric Continuous Lyapunov Equations

This module develops the algebraic, spectral, symmetry-preserving, and smooth-dependence theory for
the symmetric continuous Lyapunov equation
$$S X + X S = C$$
on square matrices `Matrix m m R` and `Matrix m m 𝕜` (`[RCLike 𝕜]`, specializing to `ℝ` and `ℂ`),
bridging directly to `Matrix.sylvesterMap` and `Matrix.kroneckerSum` from
`PaperLib.LinearAlgebra.Matrix.Kronecker` and to `Matrix.PosDef` from
`Mathlib.Analysis.Matrix.PosDef`.

## Main declarations

- **Lyapunov linear operator (`LyapunovOperator`)**: `Matrix.lyapunovMap`, `Matrix.lyapunovMap_def`,
  `Matrix.lyapunovMap_apply`, `Matrix.lyapunovMap_zero`, `Matrix.lyapunovMap_one`,
  `Matrix.lyapunovMap_add`, `Matrix.lyapunovMap_smul`, `Matrix.lyapunovOpLin`,
  `Matrix.transpose_lyapunovMap`, `Matrix.conjTranspose_lyapunovMap`, `Matrix.lyapunovMap_isSymm`,
  `Matrix.lyapunovMap_isHermitian`, `Matrix.vec_lyapunovMap`, `Matrix.lyapunovMap_neg`,
  `Matrix.lyapunovMap_eq_sylvesterMap_neg`, `Matrix.lyapunovMap_skew`,
  `Matrix.lyapunovMap_skewHermitian`, and the algebraic solver `Matrix.lyapunovSolve`
  (`Ring.inverse (lyapunovMap S) C`) with its unit-invertibility and transpose/symmetry API.
- **Positive-definite invertibility and unique solutions (`PosDefLyapunov`)**:
  `Matrix.PosDef.injective_lyapunovMap`, `Matrix.PosDef.bijective_lyapunovMap`,
  `Matrix.PosDef.isUnit_lyapunovMap`, `Matrix.PosDef.lyapunovEquiv`, `Matrix.PosDef.lyapunovCLE`,
  `Matrix.PosDef.existsUnique_lyapunov`, `Matrix.PosDef.lyapunovMap_lyapunovSolve`,
  `Matrix.PosDef.mul_lyapunovSolve_add`, `Matrix.PosDef.lyapunovSolve_lyapunovMap`,
  `Matrix.PosDef.lyapunovSolve_eq_of_eq`, `Matrix.PosDef.isHermitian_lyapunovSolve_of_isHermitian`,
  `Matrix.PosDef.conjTranspose_lyapunovSolve_eq_neg_of_skew`,
  `Matrix.PosDef.isSymm_lyapunovSolve_of_isSymm`,
  `Matrix.PosDef.transpose_lyapunovSolve_eq_neg_of_skew`,
  `Matrix.PosDef.existsUnique_isSymm_lyapunov`, `Matrix.PosDef.existsUnique_skew_lyapunov`.
- **Smoothness and Fréchet derivatives (`LyapunovSmooth`, `LyapunovFDeriv`)**:
  `Matrix.lyapunovOpCLM`, `Matrix.lyapunovSolve_eq_ringInverse_lyapunovOpCLM`,
  `Matrix.isUnit_lyapunovOpCLM_iff`, `Matrix.contDiffAt_lyapunovSolve_of_isUnit`,
  `Matrix.contDiffAt_lyapunovSolve`, `Matrix.contDiffAt_lyapunovSolve_comp`,
  `Matrix.differentiableAt_lyapunovSolve_of_isUnit`, `Matrix.differentiableAt_lyapunovSolve`,
  `Matrix.fderiv_lyapunovSolve_apply_of_isUnit`, `Matrix.fderiv_lyapunovSolve_apply`,
  `Matrix.fderiv_lyapunovSolve_comp_apply`, `Matrix.fderiv_lyapunovSolve_skew_of_eventually`,
  `Matrix.fderiv_lyapunovSolve_skew`, `Matrix.fderiv_lyapunovSolve_isSymm_of_eventually`,
  `Matrix.fderiv_lyapunovSolve_isSymm`.

## References

* M. A. Hamadi, K. Jbilou, A. Ratnani, *A model reduction method for large-scale linear
  multidimensional dynamical systems*, arXiv:2305.09361 (2023) (source licensed under CC0 1.0).
-/

public section

namespace Matrix

/-! ### 1. Algebraic Lyapunov Linear Operator and Solver -/

section LyapunovOperatorSemiring

variable {R m : Type*} [CommSemiring R] [Fintype m]

/-- The symmetric continuous Lyapunov linear operator `X ↦ S * X + X * S` on `Matrix m m R`
over any commutative semiring `R`. -/
def lyapunovMap (S : Matrix m m R) : Matrix m m R →ₗ[R] Matrix m m R :=
  mulLeftLinearMap m R S + mulRightLinearMap m R S

/-- Definitional expansion of `Matrix.lyapunovMap`. -/
theorem lyapunovMap_def (S : Matrix m m R) :
    lyapunovMap S = mulLeftLinearMap m R S + mulRightLinearMap m R S := by rfl

/-- Applying `Matrix.lyapunovMap S` to `X` yields `S * X + X * S`. -/
@[simp, grind =]
theorem lyapunovMap_apply (S X : Matrix m m R) : lyapunovMap S X = S * X + X * S := by
  simp [lyapunovMap_def]

/-- The Lyapunov operator of the zero matrix is the zero linear map. -/
@[simp, grind =]
theorem lyapunovMap_zero : lyapunovMap (0 : Matrix m m R) = 0 := by
  ext X i j; simp

/-- The Lyapunov operator of the identity matrix is scalar multiplication by `2`. -/
theorem lyapunovMap_one [DecidableEq m] :
    lyapunovMap (1 : Matrix m m R) =
      (2 : R) • (LinearMap.id : Matrix m m R →ₗ[R] Matrix m m R) := by
  ext X i j; simp [two_smul]

/-- The Lyapunov operator is additive in the coefficient matrix `S`. -/
theorem lyapunovMap_add (S₁ S₂ : Matrix m m R) :
    lyapunovMap (S₁ + S₂) = lyapunovMap S₁ + lyapunovMap S₂ := by
  apply LinearMap.ext; intro X
  simp only [lyapunovMap_apply, LinearMap.add_apply, Matrix.add_mul, Matrix.mul_add]
  exact add_add_add_comm _ _ _ _

/-- The Lyapunov operator is homogeneous in the coefficient matrix `S`. -/
theorem lyapunovMap_smul (c : R) (S : Matrix m m R) :
    lyapunovMap (c • S) = c • lyapunovMap S := by
  ext X i j
  simp only [lyapunovMap_apply, LinearMap.smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_add]

variable (R m) in
/-- The bilinear map `S ↦ lyapunovMap S` bundled as an `R`-linear map
`Matrix m m R →ₗ[R] (Matrix m m R →ₗ[R] Matrix m m R)`. -/
def lyapunovOpLin :
    Matrix m m R →ₗ[R] (Matrix m m R →ₗ[R] Matrix m m R) where
  toFun := lyapunovMap
  map_add' := lyapunovMap_add
  map_smul' := lyapunovMap_smul

/-- Definitional expansion of `Matrix.lyapunovOpLin`. -/
theorem lyapunovOpLin_def :
    lyapunovOpLin R m =
      { toFun := lyapunovMap, map_add' := lyapunovMap_add, map_smul' := lyapunovMap_smul } := by
  rfl

/-- Evaluating `Matrix.lyapunovOpLin R m` at `S` returns `Matrix.lyapunovMap S`. -/
@[simp, grind =]
theorem lyapunovOpLin_apply (S : Matrix m m R) : lyapunovOpLin R m S = lyapunovMap S := by rfl

/-- Transposing `lyapunovMap S X` gives `lyapunovMap Sᵀ Xᵀ`. -/
theorem transpose_lyapunovMap (S X : Matrix m m R) :
    (lyapunovMap S X)ᵀ = lyapunovMap Sᵀ Xᵀ := by
  simp only [lyapunovMap_apply, transpose_add, transpose_mul, add_comm]

/-- Conjugate-transposing `lyapunovMap S X` gives `lyapunovMap Sᴴ Xᴴ`. -/
theorem conjTranspose_lyapunovMap [StarRing R] (S X : Matrix m m R) :
    (lyapunovMap S X)ᴴ = lyapunovMap Sᴴ Xᴴ := by
  simp only [lyapunovMap_apply, conjTranspose_add, conjTranspose_mul, add_comm]

/-- If `S` and `X` are symmetric, then `lyapunovMap S X` is symmetric. -/
theorem lyapunovMap_isSymm {S X : Matrix m m R} (hS : S.IsSymm) (hX : X.IsSymm) :
    (lyapunovMap S X).IsSymm := by
  rw [IsSymm, transpose_lyapunovMap, hS.eq, hX.eq]

/-- If `S` and `X` are Hermitian, then `lyapunovMap S X` is Hermitian. -/
theorem lyapunovMap_isHermitian [StarRing R] {S X : Matrix m m R}
    (hS : S.IsHermitian) (hX : X.IsHermitian) : (lyapunovMap S X).IsHermitian := by
  rw [IsHermitian, conjTranspose_lyapunovMap, hS.eq, hX.eq]

/-- Vectorizing `lyapunovMap S X = S * X + X * S` turns it into matrix-vector multiplication by
`kroneckerSum Sᵀ S`. -/
theorem vec_lyapunovMap [DecidableEq m] (S X : Matrix m m R) :
    (lyapunovMap S X).vec = kroneckerSum Sᵀ S *ᵥ X.vec := by
  simpa only [lyapunovMap_apply, transpose_transpose] using
    vec_add_mul_transpose_eq_kroneckerSum_mulVec S Sᵀ X

end LyapunovOperatorSemiring

section LyapunovOperatorRing

variable {m R : Type*} [CommRing R] [Fintype m]

/-- Negating the coefficient matrix negates `Matrix.lyapunovMap`. -/
theorem lyapunovMap_neg (S : Matrix m m R) : lyapunovMap (-S) = -lyapunovMap S := by
  ext X i j; simp [add_comm]

/-- Over a commutative ring `R`, `lyapunovMap S` coincides with `sylvesterMap S (-S)`. -/
theorem lyapunovMap_eq_sylvesterMap_neg (S : Matrix m m R) :
    lyapunovMap S = sylvesterMap S (-S) := by
  ext X i j; simp

/-- If `S` is symmetric and `X` is skew-symmetric, then `lyapunovMap S X` is skew-symmetric. -/
theorem lyapunovMap_skew {S X : Matrix m m R} (hS : S.IsSymm) (hX : Xᵀ = -X) :
    (lyapunovMap S X)ᵀ = -(lyapunovMap S X) := by
  rw [transpose_lyapunovMap, hS.eq, hX, map_neg]

/-- If `S` is Hermitian and `X` is skew-Hermitian, then `lyapunovMap S X` is skew-Hermitian. -/
theorem lyapunovMap_skewHermitian [StarRing R] {S X : Matrix m m R}
    (hS : S.IsHermitian) (hX : Xᴴ = -X) : (lyapunovMap S X)ᴴ = -(lyapunovMap S X) := by
  rw [conjTranspose_lyapunovMap, hS.eq, hX, map_neg]

/-- Algebraic solver for the continuous Lyapunov equation `S * X + X * S = C`, defined via
`Ring.inverse` in the endomorphism ring `Module.End R (Matrix m m R)`. Whenever `lyapunovMap S`
is invertible (in particular whenever `S.PosDef`), `lyapunovSolve S C` is the unique solution;
otherwise `Ring.inverse` returns `0`. -/
noncomputable def lyapunovSolve (S C : Matrix m m R) : Matrix m m R :=
  Ring.inverse (lyapunovMap S) C

/-- Definitional expansion of `Matrix.lyapunovSolve`. -/
theorem lyapunovSolve_def (S C : Matrix m m R) :
    lyapunovSolve S C = Ring.inverse (lyapunovMap S) C := by rfl

/-- Solving the homogeneous Lyapunov equation yields `0`. -/
@[simp, grind =]
theorem lyapunovSolve_zero_right (S : Matrix m m R) : lyapunovSolve S 0 = 0 := by
  simp [lyapunovSolve_def]

/-- `Matrix.lyapunovSolve S` is additive in the right-hand side `C`. -/
theorem lyapunovSolve_add_right (S C₁ C₂ : Matrix m m R) :
    lyapunovSolve S (C₁ + C₂) = lyapunovSolve S C₁ + lyapunovSolve S C₂ := by
  simp [lyapunovSolve_def]

/-- `Matrix.lyapunovSolve S` is `R`-homogeneous in the right-hand side `C`. -/
theorem lyapunovSolve_smul_right (S : Matrix m m R) (c : R) (C : Matrix m m R) :
    lyapunovSolve S (c • C) = c • lyapunovSolve S C := by
  simp [lyapunovSolve_def]

/-- `Matrix.lyapunovSolve S` commutes with negation in the right-hand side `C`. -/
theorem lyapunovSolve_neg_right (S C : Matrix m m R) :
    lyapunovSolve S (-C) = -lyapunovSolve S C := by
  simp [lyapunovSolve_def]

/-- When `lyapunovMap S` is a unit in `Module.End R (Matrix m m R)`, `lyapunovSolve S C` solves
`lyapunovMap S X = C`. -/
theorem lyapunovMap_lyapunovSolve_of_isUnit {S : Matrix m m R} (hS : IsUnit (lyapunovMap S))
    (C : Matrix m m R) : lyapunovMap S (lyapunovSolve S C) = C := by
  have h := LinearMap.congr_fun (Ring.mul_inverse_cancel (lyapunovMap S) hS) C
  simpa [lyapunovSolve_def, mul_apply_eq_comp] using h

/-- Expanded equation form of `Matrix.lyapunovMap_lyapunovSolve_of_isUnit`. -/
theorem mul_lyapunovSolve_add_of_isUnit {S : Matrix m m R} (hS : IsUnit (lyapunovMap S))
    (C : Matrix m m R) : S * lyapunovSolve S C + lyapunovSolve S C * S = C := by
  simpa only [lyapunovMap_apply] using lyapunovMap_lyapunovSolve_of_isUnit hS C

/-- Left-inverse property of `Matrix.lyapunovSolve` when `lyapunovMap S` is a unit. -/
theorem lyapunovSolve_lyapunovMap_of_isUnit {S : Matrix m m R} (hS : IsUnit (lyapunovMap S))
    (X : Matrix m m R) : lyapunovSolve S (lyapunovMap S X) = X := by
  have h := LinearMap.congr_fun (Ring.inverse_mul_cancel (lyapunovMap S) hS) X
  simpa [lyapunovSolve_def, mul_apply_eq_comp] using h

/-- Uniqueness characterization of `Matrix.lyapunovSolve` when `lyapunovMap S` is a unit. -/
theorem lyapunovSolve_eq_of_eq_of_isUnit {S X C : Matrix m m R} (hS : IsUnit (lyapunovMap S))
    (h : S * X + X * S = C) : lyapunovSolve S C = X := by
  rw [← h, ← lyapunovMap_apply]
  exact lyapunovSolve_lyapunovMap_of_isUnit hS X

/-- If `lyapunovMap S` is a unit in `Module.End R (Matrix m m R)`, then so is `lyapunovMap Sᵀ`. -/
theorem isUnit_lyapunovMap_transpose {S : Matrix m m R} (hS : IsUnit (lyapunovMap S)) :
    IsUnit (lyapunovMap Sᵀ) := by
  rcases hS with ⟨u, hu⟩
  let T := transposeLinearEquiv m m R R
  refine ⟨⟨lyapunovMap Sᵀ, T.conj (↑u⁻¹ : Module.End R (Matrix m m R)), ?_, ?_⟩, rfl⟩
  · apply LinearMap.ext; intro X
    have hmul :
        (u : Module.End R (Matrix m m R)) ((↑u⁻¹ : Module.End R (Matrix m m R)) Xᵀ) = Xᵀ := by
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using LinearMap.congr_fun u.mul_inv Xᵀ
    have hmul' : lyapunovMap S ((↑u⁻¹ : Module.End R (Matrix m m R)) Xᵀ) = Xᵀ := by
      rwa [hu] at hmul
    simp only [mul_apply_eq_comp, LinearEquiv.conj_apply, one_apply_eq_self, T,
      transposeLinearEquiv_symm]
    change lyapunovMap Sᵀ (((↑u⁻¹ : Module.End R (Matrix m m R)) Xᵀ)ᵀ) = X
    rw [← transpose_lyapunovMap, hmul', transpose_transpose]
  · apply LinearMap.ext; intro X
    have hmul :
        (↑u⁻¹ : Module.End R (Matrix m m R)) ((u : Module.End R (Matrix m m R)) Xᵀ) = Xᵀ := by
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using LinearMap.congr_fun u.inv_mul Xᵀ
    have hmul' : (↑u⁻¹ : Module.End R (Matrix m m R)) (lyapunovMap S Xᵀ) = Xᵀ := by
      rwa [hu] at hmul
    simp only [mul_apply_eq_comp, LinearEquiv.conj_apply, one_apply_eq_self, T,
      transposeLinearEquiv_symm]
    change ((↑u⁻¹ : Module.End R (Matrix m m R)) (lyapunovMap Sᵀ X)ᵀ)ᵀ = X
    rw [transpose_lyapunovMap, transpose_transpose, hmul', transpose_transpose]

/-- Transposition commutes with `Matrix.lyapunovSolve` whenever `lyapunovMap S` is invertible. -/
theorem transpose_lyapunovSolve_of_isUnit {S : Matrix m m R} (hS : IsUnit (lyapunovMap S))
    (C : Matrix m m R) : (lyapunovSolve S C)ᵀ = lyapunovSolve Sᵀ Cᵀ := by
  symm
  refine lyapunovSolve_eq_of_eq_of_isUnit (isUnit_lyapunovMap_transpose hS) ?_
  rw [← lyapunovMap_apply, ← transpose_lyapunovMap, lyapunovMap_lyapunovSolve_of_isUnit hS C]

/-- For symmetric `S` with invertible `lyapunovMap S`, skew-symmetric `C` yields a skew-symmetric
solution `lyapunovSolve S C`. -/
theorem transpose_lyapunovSolve_eq_neg_of_isUnit {S C : Matrix m m R}
    (hS : IsUnit (lyapunovMap S)) (hSymm : S.IsSymm) (hC : Cᵀ = -C) :
    (lyapunovSolve S C)ᵀ = -lyapunovSolve S C := by
  rw [transpose_lyapunovSolve_of_isUnit hS C, hSymm.eq, hC, lyapunovSolve_neg_right]

/-- For symmetric `S` with invertible `lyapunovMap S`, symmetric `C` yields a symmetric solution
`lyapunovSolve S C`. -/
theorem isSymm_lyapunovSolve_of_isUnit {S C : Matrix m m R}
    (hS : IsUnit (lyapunovMap S)) (hSymm : S.IsSymm) (hC : C.IsSymm) :
    (lyapunovSolve S C).IsSymm := by
  rw [IsSymm, transpose_lyapunovSolve_of_isUnit hS C, hSymm.eq, hC.eq]

end LyapunovOperatorRing

/-! ### 2. Positive-Definite Invertibility, Unique Solutions, and Symmetry Preservation -/

section PosDefLyapunov

open scoped ComplexOrder

variable {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m]

/-- **Spectral injectivity of the positive-definite Lyapunov operator**: if `S.PosDef` over
`[RCLike 𝕜]`, then `X ↦ S * X + X * S` is injective. -/
theorem PosDef.injective_lyapunovMap {S : Matrix m m 𝕜} (hS : S.PosDef) :
    Function.Injective (lyapunovMap S) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro X hX
  have hH : S.IsHermitian := hS.isHermitian
  set U : Matrix m m 𝕜 := (hH.eigenvectorUnitary : Matrix m m 𝕜)
  set d : m → ℝ := hH.eigenvalues
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : S = U * diagonal (RCLike.ofReal ∘ d) * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hU_S_U : Uᴴ * S * U = diagonal (RCLike.ofReal ∘ d) := by
    rw [hspec]
    calc
      Uᴴ * (U * diagonal (RCLike.ofReal ∘ d) * Uᴴ) * U
          = (Uᴴ * U) * diagonal (RCLike.ofReal ∘ d) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
      _ = diagonal (RCLike.ofReal ∘ d) := by rw [hU_mul', Matrix.one_mul, Matrix.mul_one]
  set Y : Matrix m m 𝕜 := Uᴴ * X * U
  have hY : diagonal (RCLike.ofReal ∘ d) * Y + Y * diagonal (RCLike.ofReal ∘ d) = 0 := by
    have h0 : Uᴴ * (S * X + X * S) * U = 0 := by
      have hX' : S * X + X * S = 0 := by rwa [← lyapunovMap_apply]
      rw [hX', Matrix.mul_zero, Matrix.zero_mul]
    have h1 : Uᴴ * (S * X) * U = diagonal (RCLike.ofReal ∘ d) * Y := by
      rw [← hU_S_U]
      calc
        Uᴴ * (S * X) * U = Uᴴ * S * (U * Uᴴ) * X * U := by
            rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Uᴴ * S * U) * (Uᴴ * X * U) := by simp only [Matrix.mul_assoc]
    have h2 : Uᴴ * (X * S) * U = Y * diagonal (RCLike.ofReal ∘ d) := by
      rw [← hU_S_U]
      calc
        Uᴴ * (X * S) * U = Uᴴ * X * (U * Uᴴ) * S * U := by
            rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Uᴴ * X * U) * (Uᴴ * S * U) := by simp only [Matrix.mul_assoc]
    rw [← h1, ← h2, ← Matrix.add_mul, ← Matrix.mul_add]
    exact h0
  have hY_zero : Y = 0 := by
    ext i j
    have hij : (RCLike.ofReal (d i) : 𝕜) * Y i j + Y i j * (RCLike.ofReal (d j) : 𝕜) = 0 := by
      have h0 :
          ((diagonal (RCLike.ofReal ∘ d) * Y + Y * diagonal (RCLike.ofReal ∘ d) :
            Matrix m m 𝕜) i j) = 0 := by
        rw [hY]; rfl
      rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h0
      exact h0
    have hfactor : ((d i + d j : ℝ) : 𝕜) * Y i j = 0 := by
      calc
        ((d i + d j : ℝ) : 𝕜) * Y i j
            = (RCLike.ofReal (d i) : 𝕜) * Y i j + Y i j * (RCLike.ofReal (d j) : 𝕜) := by
              rw [RCLike.ofReal_add, add_mul, mul_comm (Y i j)]
        _ = 0 := hij
    have hpos : (0 : ℝ) < d i + d j := add_pos (hS.eigenvalues_pos i) (hS.eigenvalues_pos j)
    have hne : ((d i + d j : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hpos.ne'
    exact (mul_eq_zero.mp hfactor).resolve_left hne
  calc
    X = (U * Uᴴ) * X * (U * Uᴴ) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    _ = U * Y * Uᴴ := by simp only [Y, Matrix.mul_assoc]
    _ = 0 := by rw [hY_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- For positive-definite `S`, the continuous Lyapunov operator `lyapunovMap S` is bijective. -/
theorem PosDef.bijective_lyapunovMap {S : Matrix m m 𝕜} (hS : S.PosDef) :
    Function.Bijective (lyapunovMap S) :=
  ⟨hS.injective_lyapunovMap, LinearMap.injective_iff_surjective.mp hS.injective_lyapunovMap⟩

/-- For positive-definite `S`, `lyapunovMap S` is a unit in `Module.End 𝕜 (Matrix m m 𝕜)`. -/
theorem PosDef.isUnit_lyapunovMap {S : Matrix m m 𝕜} (hS : S.PosDef) :
    IsUnit (lyapunovMap S) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  exact hS.injective_lyapunovMap

/-- The continuous Lyapunov operator `X ↦ S * X + X * S` for positive-definite `S`, bundled as a
`𝕜`-linear equivalence. -/
noncomputable def PosDef.lyapunovEquiv {S : Matrix m m 𝕜} (hS : S.PosDef) :
    Matrix m m 𝕜 ≃ₗ[𝕜] Matrix m m 𝕜 :=
  LinearEquiv.ofBijective (lyapunovMap S) hS.bijective_lyapunovMap

/-- Definitional expansion of `Matrix.PosDef.lyapunovEquiv`. -/
theorem PosDef.lyapunovEquiv_def {S : Matrix m m 𝕜} (hS : S.PosDef) :
    hS.lyapunovEquiv = LinearEquiv.ofBijective (lyapunovMap S) hS.bijective_lyapunovMap := by rfl

/-- Forward action of `Matrix.PosDef.lyapunovEquiv`. -/
@[simp, grind =]
theorem PosDef.lyapunovEquiv_apply {S : Matrix m m 𝕜} (hS : S.PosDef) (X : Matrix m m 𝕜) :
    hS.lyapunovEquiv X = S * X + X * S := by
  simp [PosDef.lyapunovEquiv_def]

/-- Inverse action of `Matrix.PosDef.lyapunovEquiv` coincides with `Matrix.lyapunovSolve`. -/
@[simp, grind =]
theorem PosDef.lyapunovEquiv_symm_apply {S : Matrix m m 𝕜} (hS : S.PosDef) (C : Matrix m m 𝕜) :
    hS.lyapunovEquiv.symm C = lyapunovSolve S C := by
  symm
  refine lyapunovSolve_eq_of_eq_of_isUnit hS.isUnit_lyapunovMap ?_
  simpa only [PosDef.lyapunovEquiv_apply] using hS.lyapunovEquiv.apply_symm_apply C

/-- The continuous Lyapunov operator `X ↦ S * X + X * S` for positive-definite `S`, bundled as a
continuous linear equivalence for the native topology on `Matrix m m 𝕜`. -/
noncomputable def PosDef.lyapunovCLE {S : Matrix m m 𝕜} (hS : S.PosDef) :
    Matrix m m 𝕜 ≃L[𝕜] Matrix m m 𝕜 :=
  hS.lyapunovEquiv.toContinuousLinearEquiv

/-- Definitional expansion of `Matrix.PosDef.lyapunovCLE`. -/
theorem PosDef.lyapunovCLE_def {S : Matrix m m 𝕜} (hS : S.PosDef) :
    hS.lyapunovCLE = hS.lyapunovEquiv.toContinuousLinearEquiv := by rfl

/-- Forward action of `Matrix.PosDef.lyapunovCLE`. -/
@[simp, grind =]
theorem PosDef.lyapunovCLE_apply {S : Matrix m m 𝕜} (hS : S.PosDef) (X : Matrix m m 𝕜) :
    hS.lyapunovCLE X = S * X + X * S := by
  simp [PosDef.lyapunovCLE_def]

/-- Inverse action of `Matrix.PosDef.lyapunovCLE` coincides with `Matrix.lyapunovSolve`. -/
@[simp, grind =]
theorem PosDef.lyapunovCLE_symm_apply {S : Matrix m m 𝕜} (hS : S.PosDef) (C : Matrix m m 𝕜) :
    hS.lyapunovCLE.symm C = lyapunovSolve S C :=
  hS.lyapunovEquiv_symm_apply C

/-- **Existence and uniqueness for the positive-definite continuous Lyapunov equation**:
for any `S.PosDef` and any `C`, there exists a unique `X` solving `S * X + X * S = C`. -/
theorem PosDef.existsUnique_lyapunov {S : Matrix m m 𝕜} (hS : S.PosDef) (C : Matrix m m 𝕜) :
    ∃! X : Matrix m m 𝕜, S * X + X * S = C :=
  ⟨lyapunovSolve S C, mul_lyapunovSolve_add_of_isUnit hS.isUnit_lyapunovMap C,
    fun _ hX ↦ (lyapunovSolve_eq_of_eq_of_isUnit hS.isUnit_lyapunovMap hX).symm⟩

/-- `lyapunovSolve S C` satisfies `lyapunovMap S (lyapunovSolve S C) = C` when `S.PosDef`. -/
theorem PosDef.lyapunovMap_lyapunovSolve {S : Matrix m m 𝕜} (hS : S.PosDef) (C : Matrix m m 𝕜) :
    lyapunovMap S (lyapunovSolve S C) = C :=
  lyapunovMap_lyapunovSolve_of_isUnit hS.isUnit_lyapunovMap C

/-- Expanded Lyapunov identity `S * lyapunovSolve S C + lyapunovSolve S C * S = C` for
positive-definite `S`. -/
theorem PosDef.mul_lyapunovSolve_add {S : Matrix m m 𝕜} (hS : S.PosDef) (C : Matrix m m 𝕜) :
    S * lyapunovSolve S C + lyapunovSolve S C * S = C :=
  mul_lyapunovSolve_add_of_isUnit hS.isUnit_lyapunovMap C

/-- `lyapunovSolve S` is a left inverse to `lyapunovMap S` when `S.PosDef`. -/
theorem PosDef.lyapunovSolve_lyapunovMap {S : Matrix m m 𝕜} (hS : S.PosDef) (X : Matrix m m 𝕜) :
    lyapunovSolve S (lyapunovMap S X) = X :=
  lyapunovSolve_lyapunovMap_of_isUnit hS.isUnit_lyapunovMap X

/-- Any solution `X` of `S * X + X * S = C` with `S.PosDef` equals `lyapunovSolve S C`. -/
theorem PosDef.lyapunovSolve_eq_of_eq {S X C : Matrix m m 𝕜} (hS : S.PosDef)
    (h : S * X + X * S = C) : lyapunovSolve S C = X :=
  lyapunovSolve_eq_of_eq_of_isUnit hS.isUnit_lyapunovMap h

/-- For `S.PosDef` and Hermitian `C`, the unique Lyapunov solution `lyapunovSolve S C` is
Hermitian. -/
theorem PosDef.isHermitian_lyapunovSolve_of_isHermitian {S C : Matrix m m 𝕜} (hS : S.PosDef)
    (hC : C.IsHermitian) : (lyapunovSolve S C).IsHermitian := by
  rw [IsHermitian]
  symm
  refine hS.lyapunovSolve_eq_of_eq ?_
  rw [← lyapunovMap_apply]
  have h1 : (lyapunovMap S (lyapunovSolve S C))ᴴ = Cᴴ :=
    congrArg (fun M : Matrix m m 𝕜 ↦ Mᴴ) (hS.lyapunovMap_lyapunovSolve C)
  rw [conjTranspose_lyapunovMap, hS.isHermitian.eq, hC.eq] at h1
  exact h1

/-- For `S.PosDef` and skew-Hermitian `C` (`Cᴴ = -C`), the unique Lyapunov solution
`lyapunovSolve S C` is skew-Hermitian. -/
theorem PosDef.conjTranspose_lyapunovSolve_eq_neg_of_skew {S C : Matrix m m 𝕜} (hS : S.PosDef)
    (hC : Cᴴ = -C) : (lyapunovSolve S C)ᴴ = -lyapunovSolve S C := by
  have h1 : lyapunovMap S (lyapunovSolve S C)ᴴ = -C := by
    have h0 := congrArg (fun M : Matrix m m 𝕜 ↦ Mᴴ) (hS.lyapunovMap_lyapunovSolve C)
    rw [conjTranspose_lyapunovMap, hS.isHermitian.eq, hC] at h0
    exact h0
  rw [← lyapunovSolve_neg_right]
  exact (hS.lyapunovSolve_eq_of_eq (by simpa only [lyapunovMap_apply] using h1)).symm

/-- For real positive-definite `S` and symmetric `C`, `lyapunovSolve S C` is symmetric. -/
theorem PosDef.isSymm_lyapunovSolve_of_isSymm {S C : Matrix m m ℝ} (hS : S.PosDef)
    (hC : C.IsSymm) : (lyapunovSolve S C).IsSymm :=
  isSymm_lyapunovSolve_of_isUnit hS.isUnit_lyapunovMap
    (by simpa [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS.isHermitian) hC

/-- For real positive-definite `S` and skew-symmetric `C` (`Cᵀ = -C`), `lyapunovSolve S C` is
skew-symmetric. -/
theorem PosDef.transpose_lyapunovSolve_eq_neg_of_skew {S C : Matrix m m ℝ} (hS : S.PosDef)
    (hC : Cᵀ = -C) : (lyapunovSolve S C)ᵀ = -lyapunovSolve S C :=
  transpose_lyapunovSolve_eq_neg_of_isUnit hS.isUnit_lyapunovMap
    (by simpa [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS.isHermitian) hC

/-- Unique symmetric solution of `S * X + X * S = C` when `S : Matrix m m ℝ` is positive definite
and `C` is symmetric. -/
theorem PosDef.existsUnique_isSymm_lyapunov {S C : Matrix m m ℝ} (hS : S.PosDef) (hC : C.IsSymm) :
    ∃! X : Matrix m m ℝ, X.IsSymm ∧ S * X + X * S = C :=
  ⟨lyapunovSolve S C, ⟨hS.isSymm_lyapunovSolve_of_isSymm hC, hS.mul_lyapunovSolve_add C⟩,
    fun _ hX ↦ (hS.lyapunovSolve_eq_of_eq hX.2).symm⟩

/-- Unique skew-symmetric solution of `S * X + X * S = C` when `S : Matrix m m ℝ` is positive
definite and `C` is skew-symmetric. -/
theorem PosDef.existsUnique_skew_lyapunov {S C : Matrix m m ℝ} (hS : S.PosDef) (hC : Cᵀ = -C) :
    ∃! X : Matrix m m ℝ, Xᵀ = -X ∧ S * X + X * S = C :=
  ⟨lyapunovSolve S C, ⟨hS.transpose_lyapunovSolve_eq_neg_of_skew hC, hS.mul_lyapunovSolve_add C⟩,
    fun _ hX ↦ (hS.lyapunovSolve_eq_of_eq hX.2).symm⟩

end PosDefLyapunov

/-! ### 3. Analytic / Smooth Dependence under `Matrix.Norms.L2Operator` -/

section LyapunovSmooth

open scoped ComplexOrder ContDiff Matrix.Norms.L2Operator Topology

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

variable (𝕜 m) in
/-- The continuous bilinear Lyapunov operator `S ↦ (X ↦ S * X + X * S)` bundled as a continuous
linear map `Matrix m m 𝕜 →L[𝕜] (Matrix m m 𝕜 →L[𝕜] Matrix m m 𝕜)` for the native topology on
`Matrix m m 𝕜`. -/
noncomputable def lyapunovOpCLM :
    Matrix m m 𝕜 →L[𝕜] (Matrix m m 𝕜 →L[𝕜] Matrix m m 𝕜) :=
  ((LinearMap.toContinuousLinearMap :
      (Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) ≃ₗ[𝕜]
        (Matrix m m 𝕜 →L[𝕜] Matrix m m 𝕜)).toLinearMap.comp
    (lyapunovOpLin 𝕜 m)).toContinuousLinearMap

/-- Definitional expansion of `Matrix.lyapunovOpCLM`. -/
theorem lyapunovOpCLM_def :
    lyapunovOpCLM 𝕜 m =
      ((LinearMap.toContinuousLinearMap :
          (Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) ≃ₗ[𝕜]
            (Matrix m m 𝕜 →L[𝕜] Matrix m m 𝕜)).toLinearMap.comp
        (lyapunovOpLin 𝕜 m)).toContinuousLinearMap := by rfl

/-- Evaluating `Matrix.lyapunovOpCLM 𝕜 m S` at `X` yields `S * X + X * S`. -/
@[simp, grind =]
theorem lyapunovOpCLM_apply (S X : Matrix m m 𝕜) :
    lyapunovOpCLM 𝕜 m S X = S * X + X * S := by
  simp [lyapunovOpCLM_def]

/-- `lyapunovOpCLM 𝕜 m S` is a unit in `Matrix m m 𝕜 →L[𝕜] Matrix m m 𝕜` if and only if
`lyapunovMap S` is a unit in `Module.End 𝕜 (Matrix m m 𝕜)`. -/
theorem isUnit_lyapunovOpCLM_iff {S : Matrix m m 𝕜} :
    IsUnit (lyapunovOpCLM 𝕜 m S) ↔ IsUnit (lyapunovMap S) := by
  classical
  have hEq : lyapunovOpCLM 𝕜 m S =
      Module.End.toContinuousLinearMap (Matrix m m 𝕜) (lyapunovMap S) := rfl
  rw [hEq]
  constructor
  · intro h
    simpa using h.map (Module.End.toContinuousLinearMap (𝕜 := 𝕜) (Matrix m m 𝕜)).symm.toRingHom
  · intro h
    exact h.map (Module.End.toContinuousLinearMap (𝕜 := 𝕜) (Matrix m m 𝕜)).toRingHom

/-- The algebraic Lyapunov solver coincides everywhere with `Ring.inverse (lyapunovOpCLM 𝕜 m S)`
in the endomorphism ring `Matrix m m 𝕜 →L[𝕜] Matrix m m 𝕜`. -/
theorem lyapunovSolve_eq_ringInverse_lyapunovOpCLM (S C : Matrix m m 𝕜) :
    lyapunovSolve S C = Ring.inverse (lyapunovOpCLM 𝕜 m S) C := by
  classical
  let e : (Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) ≃+* (Matrix m m 𝕜 →L[𝕜] Matrix m m 𝕜) :=
    (Module.End.toContinuousLinearMap (𝕜 := 𝕜) (Matrix m m 𝕜)).toRingEquiv
  have hinv : e (Ring.inverse (lyapunovMap S)) = Ring.inverse (e (lyapunovMap S)) := by
    by_cases h : IsUnit (lyapunovMap S)
    · rcases h with ⟨u, hu⟩
      rw [← hu, Ring.inverse_unit]
      have hu' : e (u : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) =
          (Units.map e.toMonoidHom u : Matrix m m 𝕜 →L[𝕜] Matrix m m 𝕜) := rfl
      rw [hu', Ring.inverse_unit]
      rfl
    · have h' : ¬ IsUnit (e (lyapunovMap S)) := by
        intro hu
        exact h (by simpa using hu.map e.symm.toRingHom)
      rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ h', map_zero]
  exact DFunLike.congr_fun hinv C

variable [DecidableEq m]

/-- Under `Matrix.Norms.L2Operator`, `lyapunovOpCLM 𝕜 m S` is the image of `lyapunovMap S` under
the algebra equivalence `Module.End.toContinuousLinearMap`. -/
theorem lyapunovOpCLM_eq_endToCLM (S : Matrix m m 𝕜) :
    lyapunovOpCLM 𝕜 m S = Module.End.toContinuousLinearMap (Matrix m m 𝕜) (lyapunovMap S) := by
  rfl

/-- **Analytic and smooth dependence of `lyapunovSolve` on `(S, C)` at any invertible point**:
for any `n : ℕ∞ω` (including `n = ω` analytic and `n = ∞` smooth) and any `(S₀, C₀)` with
`IsUnit (lyapunovMap S₀)`, `(S, C) ↦ lyapunovSolve S C` is `ContDiffAt 𝕜 n` at `(S₀, C₀)`. -/
theorem contDiffAt_lyapunovSolve_of_isUnit {n : ℕ∞ω} {S₀ C₀ : Matrix m m 𝕜}
    (hS₀ : IsUnit (lyapunovMap S₀)) :
    ContDiffAt 𝕜 n
      (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ lyapunovSolve p.1 p.2) (S₀, C₀) := by
  obtain ⟨u, hu⟩ := isUnit_lyapunovOpCLM_iff.mpr hS₀
  have hinv : ContDiffAt 𝕜 n (fun S : Matrix m m 𝕜 ↦ Ring.inverse (lyapunovOpCLM 𝕜 m S)) S₀ := by
    have hring : ContDiffAt 𝕜 n (Ring.inverse :
        (Matrix m m 𝕜 →L[𝕜] Matrix m m 𝕜) → (Matrix m m 𝕜 →L[𝕜] Matrix m m 𝕜))
        (lyapunovOpCLM 𝕜 m S₀) := by
      rw [← hu]
      exact contDiffAt_ringInverse 𝕜 u
    exact hring.comp S₀ (lyapunovOpCLM 𝕜 m).contDiff.contDiffAt
  have hpair : ContDiffAt 𝕜 n
      (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ Ring.inverse (lyapunovOpCLM 𝕜 m p.1) p.2) (S₀, C₀) :=
    (hinv.comp (S₀, C₀) contDiffAt_fst).clm_apply contDiffAt_snd
  exact hpair.congr_of_eventuallyEq <|
    Filter.Eventually.of_forall fun p ↦ lyapunovSolve_eq_ringInverse_lyapunovOpCLM p.1 p.2

/-- **Analytic and smooth dependence of `lyapunovSolve` at positive-definite `S₀`**:
for any `n : ℕ∞ω` (including `n = ⊤ = ω` and `n = ∞`), `(S, C) ↦ lyapunovSolve S C` is
`ContDiffAt 𝕜 n` at `(S₀, C₀)` whenever `S₀.PosDef`. -/
theorem contDiffAt_lyapunovSolve {n : ℕ∞ω} {S₀ C₀ : Matrix m m 𝕜} (hS₀ : S₀.PosDef) :
    ContDiffAt 𝕜 n
      (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ lyapunovSolve p.1 p.2) (S₀, C₀) :=
  contDiffAt_lyapunovSolve_of_isUnit hS₀.isUnit_lyapunovMap

/-- Composition rule for smoothness of `x ↦ lyapunovSolve (S x) (C x)` at a point `x₀` where
`(S x₀).PosDef`. -/
theorem contDiffAt_lyapunovSolve_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {n : ℕ∞ω} {S C : E → Matrix m m 𝕜} {x₀ : E}
    (hS : ContDiffAt 𝕜 n S x₀) (hC : ContDiffAt 𝕜 n C x₀) (hS₀ : (S x₀).PosDef) :
    ContDiffAt 𝕜 n (fun x ↦ lyapunovSolve (S x) (C x)) x₀ := by
  change ContDiffAt 𝕜 n
    ((fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ lyapunovSolve p.1 p.2) ∘ fun x ↦ (S x, C x)) x₀
  exact (contDiffAt_lyapunovSolve (n := n) (C₀ := C x₀) hS₀).comp x₀ (hS.prodMk hC)

end LyapunovSmooth

/-! ### 4. Fréchet Differentiability and Symmetry of Derivatives -/

section LyapunovFDeriv

open scoped ComplexOrder Matrix.Norms.L2Operator Topology

variable {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m]

/-- Fréchet differentiability of `(S, C) ↦ lyapunovSolve S C` at any `(S₀, C₀)` with
`IsUnit (lyapunovMap S₀)`. -/
theorem differentiableAt_lyapunovSolve_of_isUnit {S₀ C₀ : Matrix m m 𝕜}
    (hS₀ : IsUnit (lyapunovMap S₀)) :
    DifferentiableAt 𝕜
      (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ lyapunovSolve p.1 p.2) (S₀, C₀) := by
  classical
  exact (contDiffAt_lyapunovSolve_of_isUnit (n := 1) hS₀).differentiableAt one_ne_zero

/-- Fréchet differentiability of `(S, C) ↦ lyapunovSolve S C` at any `(S₀, C₀)` with `S₀.PosDef`. -/
theorem differentiableAt_lyapunovSolve {S₀ C₀ : Matrix m m 𝕜} (hS₀ : S₀.PosDef) :
    DifferentiableAt 𝕜
      (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ lyapunovSolve p.1 p.2) (S₀, C₀) :=
  differentiableAt_lyapunovSolve_of_isUnit hS₀.isUnit_lyapunovMap

private lemma eventually_isUnit_lyapunovMap_comp {E : Type*} [TopologicalSpace E]
    {S : E → Matrix m m 𝕜} {x : E} (hS : ContinuousAt S x) (hS₀ : IsUnit (lyapunovMap (S x))) :
    ∀ᶠ y in 𝓝 x, IsUnit (lyapunovMap (S y)) := by
  classical
  have hcont : ContinuousAt (fun y ↦ lyapunovOpCLM 𝕜 m (S y)) x :=
    (lyapunovOpCLM 𝕜 m).continuous.continuousAt.comp hS
  have hnhds : ∀ᶠ y in 𝓝 x, IsUnit (lyapunovOpCLM 𝕜 m (S y)) :=
    hcont.eventually (Units.isOpen.mem_nhds (isUnit_lyapunovOpCLM_iff.mpr hS₀))
  filter_upwards [hnhds] with y hy
  exact isUnit_lyapunovOpCLM_iff.mp hy

/-- **Exact Fréchet derivative of `lyapunovSolve` at an invertible point**:
the derivative of `(S, C) ↦ lyapunovSolve S C` at `(S₀, C₀)` sends `(dS, dC)` to
`lyapunovSolve S₀ (dC - lyapunovMap dS (lyapunovSolve S₀ C₀))`. -/
theorem fderiv_lyapunovSolve_apply_of_isUnit {S₀ C₀ : Matrix m m 𝕜}
    (hS₀ : IsUnit (lyapunovMap S₀)) (dS dC : Matrix m m 𝕜) :
    fderiv 𝕜 (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ lyapunovSolve p.1 p.2) (S₀, C₀) (dS, dC) =
      lyapunovSolve S₀ (dC - lyapunovMap dS (lyapunovSolve S₀ C₀)) := by
  classical
  let f : Matrix m m 𝕜 × Matrix m m 𝕜 → Matrix m m 𝕜 := fun p ↦ lyapunovSolve p.1 p.2
  have hf : DifferentiableAt 𝕜 f (S₀, C₀) := differentiableAt_lyapunovSolve_of_isUnit hS₀
  have hopen : (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ lyapunovOpCLM 𝕜 m p.1 (f p)) =ᶠ[𝓝 (S₀, C₀)]
      (fun p ↦ p.2) := by
    have hnhds := eventually_isUnit_lyapunovMap_comp
      (S := Prod.fst) (x := (S₀, C₀)) continuous_fst.continuousAt hS₀
    filter_upwards [hnhds] with p hp
    simpa only [lyapunovOpCLM_apply] using mul_lyapunovSolve_add_of_isUnit hp p.2
  have hsum := ((lyapunovOpCLM 𝕜 m).hasFDerivAt.comp (S₀, C₀)
    (hasFDerivAt_fst (𝕜 := 𝕜) (E := Matrix m m 𝕜) (F := Matrix m m 𝕜) (p := (S₀, C₀)))).clm_apply
    hf.hasFDerivAt
  have hEq : fderiv 𝕜 (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ lyapunovOpCLM 𝕜 m p.1 (f p)) (S₀, C₀) =
      ContinuousLinearMap.snd 𝕜 (Matrix m m 𝕜) (Matrix m m 𝕜) := by
    rw [hopen.fderiv_eq]
    exact (hasFDerivAt_snd (𝕜 := 𝕜) (E := Matrix m m 𝕜) (F := Matrix m m 𝕜) (p := (S₀, C₀))).fderiv
  have heval := DFunLike.congr_fun (hsum.fderiv.symm.trans hEq) (dS, dC)
  have heval' :
      lyapunovMap S₀ (fderiv 𝕜 f (S₀, C₀) (dS, dC)) + lyapunovMap dS (f (S₀, C₀)) = dC := by
    simpa [ContinuousLinearMap.flip_apply] using heval
  symm
  refine lyapunovSolve_eq_of_eq_of_isUnit hS₀ ?_
  rw [← lyapunovMap_apply, eq_sub_iff_add_eq]
  exact heval'

/-- **Exact Fréchet derivative of `lyapunovSolve` at a positive-definite matrix `S₀`**. -/
theorem fderiv_lyapunovSolve_apply {S₀ C₀ : Matrix m m 𝕜} (hS₀ : S₀.PosDef)
    (dS dC : Matrix m m 𝕜) :
    fderiv 𝕜 (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ lyapunovSolve p.1 p.2) (S₀, C₀) (dS, dC) =
      lyapunovSolve S₀ (dC - lyapunovMap dS (lyapunovSolve S₀ C₀)) :=
  fderiv_lyapunovSolve_apply_of_isUnit hS₀.isUnit_lyapunovMap dS dC

/-- Chain-rule Fréchet derivative formula for `x ↦ lyapunovSolve (S x) (C x)` at a point `x` where
`(S x).PosDef`. -/
theorem fderiv_lyapunovSolve_comp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {S C : E → Matrix m m 𝕜} {x : E} (hS : DifferentiableAt 𝕜 S x) (hC : DifferentiableAt 𝕜 C x)
    (hSpos : (S x).PosDef) (v : E) :
    fderiv 𝕜 (fun y ↦ lyapunovSolve (S y) (C y)) x v =
      lyapunovSolve (S x)
        (fderiv 𝕜 C x v - lyapunovMap (fderiv 𝕜 S x v) (lyapunovSolve (S x) (C x))) := by
  classical
  have hcomp :
      fderiv 𝕜 (fun y ↦ lyapunovSolve (S y) (C y)) x =
        (fderiv 𝕜 (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ lyapunovSolve p.1 p.2) (S x, C x)).comp
          (fderiv 𝕜 (fun y ↦ (S y, C y)) x) := by
    change fderiv 𝕜
      ((fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ lyapunovSolve p.1 p.2) ∘ fun y ↦ (S y, C y)) x = _
    exact fderiv_comp x (differentiableAt_lyapunovSolve hSpos) (hS.prodMk hC)
  have hprod : fderiv 𝕜 (fun y ↦ (S y, C y)) x v = (fderiv 𝕜 S x v, fderiv 𝕜 C x v) := by
    rw [(hS.hasFDerivAt.prodMk hC.hasFDerivAt).fderiv]
    rfl
  rw [hcomp, ContinuousLinearMap.comp_apply, hprod, fderiv_lyapunovSolve_apply hSpos]

private lemma fderiv_transpose_lyapunovSolve_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S C : E → Matrix m m ℝ} {x : E}
    (hS : DifferentiableAt ℝ S x) (hC : DifferentiableAt ℝ C x) (hSpos : (S x).PosDef) (v : E) :
    (fderiv ℝ (fun y ↦ lyapunovSolve (S y) (C y)) x v)ᵀ =
      fderiv ℝ (fun y ↦ (lyapunovSolve (S y) (C y))ᵀ) x v := by
  classical
  let g : E → Matrix m m ℝ := fun y ↦ lyapunovSolve (S y) (C y)
  have hg : DifferentiableAt ℝ g x := by
    change DifferentiableAt ℝ
      ((fun p : Matrix m m ℝ × Matrix m m ℝ ↦ lyapunovSolve p.1 p.2) ∘ fun y ↦ (S y, C y)) x
    exact (differentiableAt_lyapunovSolve hSpos).comp x (hS.prodMk hC)
  let T : Matrix m m ℝ →L[ℝ] Matrix m m ℝ :=
    (transposeLinearEquiv m m ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hcomp : T ∘ g = fun y ↦ (g y)ᵀ := by ext y i j; rfl
  have hL : fderiv ℝ (fun y ↦ (g y)ᵀ) x = T.comp (fderiv ℝ g x) := by
    rw [← hcomp]
    exact (T.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  simpa [T, g] using (DFunLike.congr_fun hL v).symm

/-- Local skew-symmetry of the Fréchet derivative of `y ↦ lyapunovSolve (S y) (C y)`: if `S y` is
symmetric and `C y` is skew-symmetric on a neighborhood of `x` with `(S x).PosDef`, then the
Fréchet derivative at `x` in every direction `v` is skew-symmetric. -/
theorem fderiv_lyapunovSolve_skew_of_eventually {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S C : E → Matrix m m ℝ} {x : E}
    (hS : DifferentiableAt ℝ S x) (hC : DifferentiableAt ℝ C x) (hSpos : (S x).PosDef)
    (hS_symm : ∀ᶠ y in 𝓝 x, (S y).IsSymm) (hC_skew : ∀ᶠ y in 𝓝 x, (C y)ᵀ = -(C y)) (v : E) :
    (fderiv ℝ (fun y ↦ lyapunovSolve (S y) (C y)) x v)ᵀ =
      -(fderiv ℝ (fun y ↦ lyapunovSolve (S y) (C y)) x v) := by
  classical
  rw [fderiv_transpose_lyapunovSolve_apply hS hC hSpos v]
  have hunit_nhds := eventually_isUnit_lyapunovMap_comp hS.continuousAt hSpos.isUnit_lyapunovMap
  have hEq : (fun y ↦ (lyapunovSolve (S y) (C y))ᵀ) =ᶠ[𝓝 x]
      (fun y ↦ -lyapunovSolve (S y) (C y)) := by
    filter_upwards [hunit_nhds, hS_symm, hC_skew] with y hy hSy hCy
    exact transpose_lyapunovSolve_eq_neg_of_isUnit hy hSy hCy
  rw [hEq.fderiv_eq, fderiv_fun_neg]
  rfl

/-- Global skew-symmetry of the Fréchet derivative of `y ↦ lyapunovSolve (S y) (C y)` for a
symmetric family `S` (positive definite at `x`) and a skew-symmetric family `C`. -/
theorem fderiv_lyapunovSolve_skew {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S C : E → Matrix m m ℝ} {x : E}
    (hS : DifferentiableAt ℝ S x) (hC : DifferentiableAt ℝ C x) (hSpos : (S x).PosDef)
    (hS_symm : ∀ y, (S y).IsSymm) (hC_skew : ∀ y, (C y)ᵀ = -(C y)) (v : E) :
    (fderiv ℝ (fun y ↦ lyapunovSolve (S y) (C y)) x v)ᵀ =
      -(fderiv ℝ (fun y ↦ lyapunovSolve (S y) (C y)) x v) :=
  fderiv_lyapunovSolve_skew_of_eventually hS hC hSpos
    (Filter.Eventually.of_forall hS_symm) (Filter.Eventually.of_forall hC_skew) v

/-- Local symmetry of the Fréchet derivative of `y ↦ lyapunovSolve (S y) (C y)`: if `S y` and
`C y` are symmetric on a neighborhood of `x` with `(S x).PosDef`, then the Fréchet derivative at
`x` in every direction `v` is symmetric. -/
theorem fderiv_lyapunovSolve_isSymm_of_eventually {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S C : E → Matrix m m ℝ} {x : E}
    (hS : DifferentiableAt ℝ S x) (hC : DifferentiableAt ℝ C x) (hSpos : (S x).PosDef)
    (hS_symm : ∀ᶠ y in 𝓝 x, (S y).IsSymm) (hC_symm : ∀ᶠ y in 𝓝 x, (C y).IsSymm) (v : E) :
    (fderiv ℝ (fun y ↦ lyapunovSolve (S y) (C y)) x v).IsSymm := by
  classical
  rw [IsSymm, fderiv_transpose_lyapunovSolve_apply hS hC hSpos v]
  have hunit_nhds := eventually_isUnit_lyapunovMap_comp hS.continuousAt hSpos.isUnit_lyapunovMap
  have hEq : (fun y ↦ (lyapunovSolve (S y) (C y))ᵀ) =ᶠ[𝓝 x]
      (fun y ↦ lyapunovSolve (S y) (C y)) := by
    filter_upwards [hunit_nhds, hS_symm, hC_symm] with y hy hSy hCy
    exact isSymm_lyapunovSolve_of_isUnit hy hSy hCy
  rw [hEq.fderiv_eq]

/-- Global symmetry of the Fréchet derivative of `y ↦ lyapunovSolve (S y) (C y)` for symmetric
families `S` (positive definite at `x`) and `C`. -/
theorem fderiv_lyapunovSolve_isSymm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S C : E → Matrix m m ℝ} {x : E}
    (hS : DifferentiableAt ℝ S x) (hC : DifferentiableAt ℝ C x) (hSpos : (S x).PosDef)
    (hS_symm : ∀ y, (S y).IsSymm) (hC_symm : ∀ y, (C y).IsSymm) (v : E) :
    (fderiv ℝ (fun y ↦ lyapunovSolve (S y) (C y)) x v).IsSymm :=
  fderiv_lyapunovSolve_isSymm_of_eventually hS hC hSpos
    (Filter.Eventually.of_forall hS_symm) (Filter.Eventually.of_forall hC_symm) v

end LyapunovFDeriv

end Matrix
