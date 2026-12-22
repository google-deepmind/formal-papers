/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.UnitaryStiefel
public import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine

import PaperLib.Topology.Grassmannian.PrincipalOrbit
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Principal-Angle Diagonal Matrices and Stiefel Cross-Gram Bridges

This module develops diagonal matrix representations of subspace principal angles and principal
sines over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`) together with singular-value cross-Gram and
projection-residual bridges for unitary-column Stiefel frames (`Matrix.IsUnitaryCols`):

1. **Principal-angle diagonal matrices (`Submodule.principalAngleDiag`,
   `Submodule.sinPrincipalAngleDiag`)**: diagonal matrices `diag(θᵢ(U, V))` and
   `diag(sin θᵢ(U, V))`, spectral norm equality with `Submodule.directedProjectionGap`, Frobenius
   norm equality with `Submodule.sinThetaFrobenius`, and vanishing characterization `U ≤ V`.
2. **Stiefel cross-Gram singular-value bridges**: equality of singular values of `Xᴴ * Y` with
   `Submodule.principalCosines`, index-reversed cosine and `arccos` formulas
   `θᵢ(ran X, ran Y) = arccos(σ_{k - 1 - i}(Xᴴ * Y))`, exact Frobenius sine projection-residual
   identities, and right-factor residual bounds.

## Main declarations

- `Submodule.principalAngleDiag`, `Submodule.principalAngleDiag_def`,
  `Submodule.principalAngleDiag_apply`, `Submodule.sinPrincipalAngleDiag`,
  `Submodule.sinPrincipalAngleDiag_def`,
  `Submodule.sinPrincipalAngleDiag_eq_diagonal_principalSines`,
  `Submodule.sinPrincipalAngleDiag_apply`, `Submodule.l2_opNorm_sinPrincipalAngleDiag`,
  `Submodule.l2_opNorm_sinPrincipalAngleDiag_eq_directedProjectionGap`,
  `Submodule.matrixFrobNorm_sinPrincipalAngleDiag`,
  `Submodule.matrixFrobNorm_sinPrincipalAngleDiag_eq_sinThetaFrobenius`,
  `Submodule.principalAngleDiag_self`, `Submodule.sinPrincipalAngleDiag_self`,
  `Submodule.sinPrincipalAngleDiag_eq_zero_iff`.
- `Matrix.singularValues_conjTranspose_mul_eq_principalCosines`,
  `Matrix.cos_principalAngles_range_eq_principalCosines`,
  `Matrix.principalAngles_range_eq_arccos_singularValues`,
  `Matrix.matrixFrobNorm_sub_mul_conjTranspose_mul_eq_sinThetaFrobenius_right`,
  `Matrix.matrixFrobNorm_sub_mul_conjTranspose_mul_eq_sinThetaFrobenius`,
  `Matrix.matrixFrobNorm_mul_sub_mul_conjTranspose_mul_le_right`,
  `Matrix.matrixFrobNorm_mul_sub_mul_conjTranspose_mul_le`.

## References

* Ren-Cang Li, *Approximations of extremal eigenspace and orthonormal polar factor*,
  arXiv:2601.04479 (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator ComplexOrder

namespace Submodule

section PrincipalAngleDiag

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The `k × k` diagonal matrix `diag(θ₀(U, V), ..., θ_{k - 1}(U, V))` of principal angles. -/
@[expose] def principalAngleDiag (k : ℕ) (U V : Submodule 𝕜 E) : Matrix (Fin k) (Fin k) 𝕜 :=
  Matrix.diagonal fun i : Fin k ↦ (U.principalAngles V i : 𝕜)

/-- Definitional expansion of `Submodule.principalAngleDiag`. -/
theorem principalAngleDiag_def (k : ℕ) (U V : Submodule 𝕜 E) :
    U.principalAngleDiag k V = Matrix.diagonal fun i : Fin k ↦ (U.principalAngles V i : 𝕜) := rfl

/-- Entry formula for `Submodule.principalAngleDiag`. -/
@[simp, grind =]
theorem principalAngleDiag_apply (k : ℕ) (U V : Submodule 𝕜 E) (i j : Fin k) :
    U.principalAngleDiag k V i j = if i = j then (U.principalAngles V i : 𝕜) else 0 :=
  Matrix.diagonal_apply _ i j

/-- The `k × k` diagonal matrix `diag(sin θ₀(U, V), ..., sin θ_{k - 1}(U, V))` of principal
sines. -/
@[expose] def sinPrincipalAngleDiag (k : ℕ) (U V : Submodule 𝕜 E) : Matrix (Fin k) (Fin k) 𝕜 :=
  Matrix.diagonal fun i : Fin k ↦ (Real.sin (U.principalAngles V i) : 𝕜)

/-- Definitional expansion of `Submodule.sinPrincipalAngleDiag`. -/
theorem sinPrincipalAngleDiag_def (k : ℕ) (U V : Submodule 𝕜 E) :
    U.sinPrincipalAngleDiag k V =
      Matrix.diagonal fun i : Fin k ↦ (Real.sin (U.principalAngles V i) : 𝕜) := rfl

/-- `Submodule.sinPrincipalAngleDiag` equals the diagonal matrix of `Submodule.principalSines`. -/
theorem sinPrincipalAngleDiag_eq_diagonal_principalSines (k : ℕ) (U V : Submodule 𝕜 E) :
    U.sinPrincipalAngleDiag k V =
      Matrix.diagonal fun i : Fin k ↦ (U.principalSines V i : 𝕜) := by
  simp_rw [sinPrincipalAngleDiag_def, sin_principalAngles]

/-- Entry formula for `Submodule.sinPrincipalAngleDiag`. -/
@[simp, grind =]
theorem sinPrincipalAngleDiag_apply (k : ℕ) (U V : Submodule 𝕜 E) (i j : Fin k) :
    U.sinPrincipalAngleDiag k V i j = if i = j then (U.principalSines V i : 𝕜) else 0 := by
  rw [sinPrincipalAngleDiag_eq_diagonal_principalSines, Matrix.diagonal_apply]

/-- For `0 < k`, `‖U.sinPrincipalAngleDiag k V‖ = Real.sin (U.principalAngles V 0)`. -/
theorem l2_opNorm_sinPrincipalAngleDiag {k : ℕ} (hk : 0 < k) (U V : Submodule 𝕜 E) :
    ‖U.sinPrincipalAngleDiag k V‖ = Real.sin (U.principalAngles V 0) := by
  rw [sinPrincipalAngleDiag_eq_diagonal_principalSines, Matrix.l2_opNorm_diagonal,
    sin_principalAngles]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (U.principalSines_nonneg V 0)).mpr fun i ↦ ?_
    rw [RCLike.norm_ofReal, abs_of_nonneg (U.principalSines_nonneg V i)]
    exact U.principalSines_antitone V (Nat.zero_le i)
  · simpa only [RCLike.norm_ofReal, abs_of_nonneg (U.principalSines_nonneg V 0)] using
      norm_le_pi_norm (fun i : Fin k ↦ (U.principalSines V i : 𝕜)) ⟨0, hk⟩

/-- For `0 < k`, `‖U.sinPrincipalAngleDiag k V‖ = U.directedProjectionGap V`. -/
theorem l2_opNorm_sinPrincipalAngleDiag_eq_directedProjectionGap {k : ℕ} (hk : 0 < k)
    (U V : Submodule 𝕜 E) :
    ‖U.sinPrincipalAngleDiag k V‖ = U.directedProjectionGap V := by
  rw [l2_opNorm_sinPrincipalAngleDiag hk, sin_principalAngles, principalSines_zero]

/-- The Frobenius norm of `U.sinPrincipalAngleDiag k V` is `√(∑ i : Fin k, sin(θᵢ) ^ 2)`. -/
theorem matrixFrobNorm_sinPrincipalAngleDiag (k : ℕ) (U V : Submodule 𝕜 E) :
    (U.sinPrincipalAngleDiag k V).matrixFrobNorm =
      Real.sqrt (∑ i : Fin k, Real.sin (U.principalAngles V i) ^ 2) := by
  rw [Matrix.matrixFrobNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [sinPrincipalAngleDiag_apply, sin_principalAngles]
  · intro j _ hji; simp [sinPrincipalAngleDiag_apply, hji.symm]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- When `Module.finrank 𝕜 U ≤ k`, `(U.sinPrincipalAngleDiag k V).matrixFrobNorm` equals
`U.sinThetaFrobenius V`. -/
theorem matrixFrobNorm_sinPrincipalAngleDiag_eq_sinThetaFrobenius {k : ℕ} {U V : Submodule 𝕜 E}
    (hU : Module.finrank 𝕜 U ≤ k) :
    (U.sinPrincipalAngleDiag k V).matrixFrobNorm = U.sinThetaFrobenius V := by
  rw [matrixFrobNorm_sinPrincipalAngleDiag, U.sinThetaFrobenius_eq_sqrt_sum_sq_principalSines V]
  congr 1
  simp_rw [sin_principalAngles]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ U.principalSines V i ^ 2) k]
  symm
  refine Finsupp.sum_of_support_subset _ (fun i hi ↦ Finset.mem_range.mpr ?_) _
    fun _ _ ↦ zero_pow two_ne_zero
  by_contra hge
  exact Finsupp.mem_support_iff.mp hi
    (U.principalSines_of_finrank_le V (hU.trans (not_lt.mp hge)))

/-- The `k × k` diagonal matrix of principal angles between a subspace and itself is zero. -/
@[simp]
theorem principalAngleDiag_self (k : ℕ) (U : Submodule 𝕜 E) :
    U.principalAngleDiag k U = 0 := by
  ext i j; simp [principalAngleDiag_apply]

/-- The principal-sine diagonal matrix of a subspace with itself is zero. -/
@[simp]
theorem sinPrincipalAngleDiag_self (k : ℕ) (U : Submodule 𝕜 E) :
    U.sinPrincipalAngleDiag k U = 0 := by
  ext i j; simp [sinPrincipalAngleDiag_apply]

/-- When `Module.finrank 𝕜 U ≤ k`, `U.sinPrincipalAngleDiag k V = 0 ↔ U ≤ V`. -/
@[simp]
theorem sinPrincipalAngleDiag_eq_zero_iff {k : ℕ} {U V : Submodule 𝕜 E}
    (hU : Module.finrank 𝕜 U ≤ k) :
    U.sinPrincipalAngleDiag k V = 0 ↔ U ≤ V := by
  rw [← Matrix.matrixFrobNorm_eq_zero_iff,
    matrixFrobNorm_sinPrincipalAngleDiag_eq_sinThetaFrobenius hU, sinThetaFrobenius_eq_zero_iff]

end PrincipalAngleDiag

end Submodule

namespace Matrix

section CrossGramPrincipalAngles

variable {𝕜 m n p q : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

private lemma toEuclideanLin_conjTranspose_mul_eq_overlapOperator
    (X : Matrix m n 𝕜) (Y : Matrix m p 𝕜) :
    toEuclideanLin (Xᴴ * Y) =
      TauCeti.overlapOperator 𝕜
        (fun a : n ↦ X.toEuclideanLin (EuclideanSpace.single a 1))
        (fun b : p ↦ Y.toEuclideanLin (EuclideanSpace.single b 1)) := by
  refine (EuclideanSpace.basisFun p 𝕜).toBasis.ext fun b ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    TauCeti.overlapOperator_single, one_smul]
  ext a
  simp only [TauCeti.analysisMap_apply, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
    PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, conjTranspose_apply, PiLp.inner_apply,
    RCLike.inner_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- **Stiefel cross-Gram singular values equal principal cosines**: for `X.IsUnitaryCols` and
`Y.IsUnitaryCols`, the singular values of `Xᴴ * Y` equal the principal cosines of
`range X.toEuclideanLin` and `range Y.toEuclideanLin`. -/
theorem singularValues_conjTranspose_mul_eq_principalCosines
    {X : Matrix m n 𝕜} {Y : Matrix m p 𝕜}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) (i : ℕ) :
    (toEuclideanLin (Xᴴ * Y)).singularValues i =
      (LinearMap.range X.toEuclideanLin).principalCosines
        (LinearMap.range Y.toEuclideanLin) i := by
  have hu := hX.orthonormal_cols
  have hv := hY.orthonormal_cols
  rw [hu.principalCosines_eq_cosPrincipalAngles hv (span_cols_eq_range_toEuclideanLin X)
    (span_cols_eq_range_toEuclideanLin Y), TauCeti.cosPrincipalAngles_def,
    toEuclideanLin_conjTranspose_mul_eq_overlapOperator]

/-- **Stiefel cosine-angle duality**: for `X : Matrix m (Fin k) 𝕜` with `X.IsUnitaryCols`,
`Y : Matrix m p 𝕜`, and `i : Fin k`, `cos(θᵢ(ran X, ran Y)) = c_{k - 1 - i}(ran X, ran Y)`. -/
theorem cos_principalAngles_range_eq_principalCosines {k : ℕ}
    {X : Matrix m (Fin k) 𝕜} {Y : Matrix m p 𝕜} (hX : X.IsUnitaryCols) (i : Fin k) :
    Real.cos ((LinearMap.range X.toEuclideanLin).principalAngles
      (LinearMap.range Y.toEuclideanLin) i) =
      (LinearMap.range X.toEuclideanLin).principalCosines
        (LinearMap.range Y.toEuclideanLin) (k - 1 - i) := by
  set U := LinearMap.range X.toEuclideanLin
  set V := LinearMap.range Y.toEuclideanLin
  have hdim : Module.finrank 𝕜 U = k := by
    simpa only [Fintype.card_fin] using hX.finrank_range_toEuclideanLin
  have hj : k - 1 - (i : ℕ) < Module.finrank 𝕜 U := by rw [hdim]; omega
  have hrev : Module.finrank 𝕜 U - 1 - (k - 1 - (i : ℕ)) = (i : ℕ) := by rw [hdim]; omega
  simpa only [hrev] using U.cos_principalAngles_sub V hj

/-- **Stiefel cross-Gram arccos formula for principal angles**: for `X : Matrix m (Fin k) 𝕜` and
`Y : Matrix m p 𝕜` with `X.IsUnitaryCols` and `Y.IsUnitaryCols`, and `i : Fin k`,
`θᵢ(ran X, ran Y) = arccos(σ_{k - 1 - i}(Xᴴ * Y))`. -/
theorem principalAngles_range_eq_arccos_singularValues {k : ℕ}
    {X : Matrix m (Fin k) 𝕜} {Y : Matrix m p 𝕜}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) (i : Fin k) :
    (LinearMap.range X.toEuclideanLin).principalAngles
      (LinearMap.range Y.toEuclideanLin) i =
      Real.arccos ((toEuclideanLin (Xᴴ * Y)).singularValues (k - 1 - i)) := by
  rw [singularValues_conjTranspose_mul_eq_principalCosines hX hY,
    ← cos_principalAngles_range_eq_principalCosines hX i,
    Real.arccos_cos ((LinearMap.range X.toEuclideanLin).principalAngles_nonneg _ i)
      (((LinearMap.range X.toEuclideanLin).principalAngles_le_pi_div_two _ i).trans
        (by linarith [Real.pi_pos]))]

/-- **Stiefel projection residual equals the Frobenius sine** (general column index types). -/
theorem matrixFrobNorm_sub_mul_conjTranspose_mul_eq_sinThetaFrobenius_right
    {P : Matrix m q 𝕜} {P_star : Matrix m n 𝕜}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols) :
    matrixFrobNorm (P_star - P * (Pᴴ * P_star)) =
      (LinearMap.range P_star.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range P.toEuclideanLin) := by
  classical
  set U := LinearMap.range P.toEuclideanLin
  set U_star := LinearMap.range P_star.toEuclideanLin
  refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) (U_star.sinThetaFrobenius_nonneg U)).mp ?_
  rw [U_star.sq_sinThetaFrobenius_eq_sum_projection_of_orthonormal U
    hP_star.orthonormal_cols (span_cols_eq_range_toEuclideanLin P_star),
    matrixFrobNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let R := P_star - P * (Pᴴ * P_star)
  have hcol : R.toEuclideanLin (EuclideanSpace.single j 1) =
      Uᗮ.starProjection (P_star.toEuclideanLin (EuclideanSpace.single j 1)) := by
    rw [Submodule.starProjection_orthogonal_val, ← hP.toEuclideanLin_mul_conjTranspose_apply,
      show R = P_star - (P * Pᴴ) * P_star by rw [Matrix.mul_assoc], map_sub,
      toLpLin_mul (p := 2) (q := 2) (r := 2) (P * Pᴴ) P_star,
      LinearMap.sub_apply, LinearMap.comp_apply]
  rw [← hcol, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcoord : (R.toEuclideanLin (EuclideanSpace.single j 1)).ofLp r = R r j := by
    simp [toEuclideanLin]
  rw [hcoord]

/-- **Equal-width Stiefel projection residual equals the Frobenius sine**: for
`P, P_star : Matrix m n 𝕜` with `P.IsUnitaryCols` and `P_star.IsUnitaryCols`,
`matrixFrobNorm (P_star - P * (Pᴴ * P_star))` equals
`(LinearMap.range P.toEuclideanLin).sinThetaFrobenius (LinearMap.range P_star.toEuclideanLin)`. -/
theorem matrixFrobNorm_sub_mul_conjTranspose_mul_eq_sinThetaFrobenius
    {P P_star : Matrix m n 𝕜} (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols) :
    matrixFrobNorm (P_star - P * (Pᴴ * P_star)) =
      (LinearMap.range P.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range P_star.toEuclideanLin) := by
  rw [matrixFrobNorm_sub_mul_conjTranspose_mul_eq_sinThetaFrobenius_right hP hP_star]
  refine Submodule.sinThetaFrobenius_comm _ _ ?_
  rw [hP_star.finrank_range_toEuclideanLin, hP.finrank_range_toEuclideanLin]

/-- **Right-factor Frobenius sine residual bound** (general column index types). -/
theorem matrixFrobNorm_mul_sub_mul_conjTranspose_mul_le_right
    {P : Matrix m q 𝕜} {P_star : Matrix m n 𝕜}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols) (Λ : Matrix n p 𝕜) :
    matrixFrobNorm (P_star * Λ - P * (Pᴴ * (P_star * Λ))) ≤
      ‖Λ‖ * (LinearMap.range P_star.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range P.toEuclideanLin) := by
  have hfac : P_star * Λ - P * (Pᴴ * (P_star * Λ)) = (P_star - P * (Pᴴ * P_star)) * Λ := by
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
  rw [hfac, mul_comm]
  exact (matrixFrobNorm_mul_le_mul_l2_opNorm (P_star - P * (Pᴴ * P_star)) Λ).trans_eq
    (by rw [matrixFrobNorm_sub_mul_conjTranspose_mul_eq_sinThetaFrobenius_right hP hP_star])

/-- **Right-factor Frobenius sine residual bound** for equal-width unitary-column matrices. -/
theorem matrixFrobNorm_mul_sub_mul_conjTranspose_mul_le
    {P P_star : Matrix m n 𝕜} (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols)
    (Λ : Matrix n p 𝕜) :
    matrixFrobNorm (P_star * Λ - P * (Pᴴ * (P_star * Λ))) ≤
      ‖Λ‖ * (LinearMap.range P.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range P_star.toEuclideanLin) := by
  refine (matrixFrobNorm_mul_sub_mul_conjTranspose_mul_le_right hP hP_star Λ).trans_eq ?_
  congr 1
  refine Submodule.sinThetaFrobenius_comm _ _ ?_
  rw [hP_star.finrank_range_toEuclideanLin, hP.finrank_range_toEuclideanLin]

end CrossGramPrincipalAngles

end Matrix
