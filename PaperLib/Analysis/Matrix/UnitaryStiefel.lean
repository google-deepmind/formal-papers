/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Unitary-Column Stiefel Geometry and Orthogonal Range Projections

This module extends the canonical `Matrix.IsUnitaryCols` predicate (`Pᴴ * P = 1`, defined in
`PaperLib.NumericalAnalysis.LinearAlgebra.Householder`) over commutative star rings and `RCLike`
scalar fields `𝕜 ∈ {ℝ, ℂ}`:

1. **Square unitary equivalence and right-unitary gauge**: equivalence `Q.IsUnitaryCols ↔
   Q ∈ Matrix.unitaryGroup n 𝕜`, `Q * Qᴴ = 1`, and invariance `(P * Q) * ((P * Q)ᴴ * B) =
   P * (Pᴴ * B)`.
2. **Euclidean isometry, column span, singular values, and Frobenius norm**: inner-product
   preservation, `Isometry` and injectivity of `P.toEuclideanLin`, column orthonormality, column
   span identity `span {P e_j} = LinearMap.range P.toEuclideanLin`, range dimension `|n|`, existence
   iff `|n| ≤ |m|`, unit singular values `σᵢ(P) = 1` (`i < |n|`), and Frobenius norm `√|n|`.
3. **Orthogonal range projection and Pythagorean identity**: column-space invariance under right
   unitary multiplication, action `(P * Pᴴ).toEuclideanLin x = starProjection (range P) x`,
   projector equality `P * Pᴴ = Matrix.colProj P`, and the Pythagorean Frobenius identity
   `‖B - P * (Pᴴ * B)‖_F ^ 2 + ‖Pᴴ * B‖_F ^ 2 = ‖B‖_F ^ 2`.

## Main declarations

- `Matrix.isUnitaryCols_iff_mem_unitaryGroup`, `Matrix.IsUnitaryCols.mul_conjTranspose`,
  `Matrix.IsUnitaryCols.mul_conjTranspose_mul_right`.
- `Matrix.IsUnitaryCols.inner_toEuclideanLin`, `Matrix.IsUnitaryCols.isometry_toEuclideanLin`,
  `Matrix.IsUnitaryCols.injective_toEuclideanLin`, `Matrix.IsUnitaryCols.orthonormal_cols`,
  `Matrix.span_cols_eq_range_toEuclideanLin`, `Matrix.IsUnitaryCols.finrank_range_toEuclideanLin`,
  `Matrix.exists_isUnitaryCols_iff_card_le`, `Matrix.IsUnitaryCols.singularValues_eq_one`,
  `Matrix.IsUnitaryCols.matrixFrobNorm_eq_sqrt_card`.
- `Matrix.IsUnitaryCols.range_toEuclideanLin_mul_right`,
  `Matrix.IsUnitaryCols.toEuclideanLin_mul_conjTranspose_apply`,
  `Matrix.IsUnitaryCols.mul_conjTranspose_eq_colProj`,
  `Matrix.IsUnitaryCols.matrixFrobNorm_sub_mul_conjTranspose_mul_sq_add`,
  `Matrix.matrixFrobNorm_sub_mul_conjTranspose_mul_eq`.

## References

* Ren-Cang Li, *Approximations of extremal eigenspace and orthonormal polar factor*,
  arXiv:2601.04479 (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Matrix

section UnitaryStiefelCommRing

/-- Over a commutative star ring, `Q.IsUnitaryCols` coincides with `Q ∈ unitaryGroup n 𝕜`. -/
@[grind =]
theorem isUnitaryCols_iff_mem_unitaryGroup {𝕜 n : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    [StarRing 𝕜] {Q : Matrix n n 𝕜} :
    Q.IsUnitaryCols ↔ Q ∈ Matrix.unitaryGroup n 𝕜 := by
  rw [isUnitaryCols_iff, mem_unitaryGroup_iff', star_eq_conjTranspose]

/-- Any square `Q : Matrix n n 𝕜` with `Q.IsUnitaryCols` over a commutative star ring satisfies
`Q * Qᴴ = 1`. -/
theorem IsUnitaryCols.mul_conjTranspose {𝕜 n : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    [StarRing 𝕜] {Q : Matrix n n 𝕜} (hQ : Q.IsUnitaryCols) : Q * Qᴴ = 1 :=
  mul_eq_one_comm.mp (isUnitaryCols_iff.mp hQ)

/-- Right multiplication of `P` by square `Q` with `Q.IsUnitaryCols` preserves `P * (Pᴴ * B)`. -/
theorem IsUnitaryCols.mul_conjTranspose_mul_right {𝕜 m n p : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜] (P : Matrix m n 𝕜) {Q : Matrix n n 𝕜}
    (hQ : Q.IsUnitaryCols) (B : Matrix m p 𝕜) :
    P * Q * ((P * Q)ᴴ * B) = P * (Pᴴ * B) := by
  calc P * Q * ((P * Q)ᴴ * B) = P * (Q * Qᴴ) * (Pᴴ * B) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = P * (Pᴴ * B) := by rw [hQ.mul_conjTranspose, Matrix.mul_one]

end UnitaryStiefelCommRing

section UnitaryStiefelRCLike

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p]

/-- For `P.IsUnitaryCols`, `P.toEuclideanLin` preserves Euclidean inner products. -/
theorem IsUnitaryCols.inner_toEuclideanLin [DecidableEq n] {P : Matrix m n 𝕜}
    (hP : P.IsUnitaryCols) (x y : EuclideanSpace 𝕜 n) :
    ⟪P.toEuclideanLin x, P.toEuclideanLin y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  classical
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.comp_apply, ← toLpLin_mul (p := 2) (q := 2) (r := 2) Pᴴ P,
    isUnitaryCols_iff.mp hP]
  simp

/-- For `P.IsUnitaryCols`, `P.toEuclideanLin` is an `Isometry`. -/
theorem IsUnitaryCols.isometry_toEuclideanLin [DecidableEq n] {P : Matrix m n 𝕜}
    (hP : P.IsUnitaryCols) : Isometry P.toEuclideanLin :=
  ({ toLinearMap := P.toEuclideanLin, norm_map' := hP.norm_toEuclideanLin } :
    EuclideanSpace 𝕜 n →ₗᵢ[𝕜] EuclideanSpace 𝕜 m).isometry

/-- For `P.IsUnitaryCols`, `P.toEuclideanLin` is injective. -/
theorem IsUnitaryCols.injective_toEuclideanLin [DecidableEq n] {P : Matrix m n 𝕜}
    (hP : P.IsUnitaryCols) : Function.Injective P.toEuclideanLin :=
  hP.isometry_toEuclideanLin.injective

/-- The Euclidean columns of `P` with `P.IsUnitaryCols` form an orthonormal family. -/
theorem IsUnitaryCols.orthonormal_cols [DecidableEq n] {P : Matrix m n 𝕜}
    (hP : P.IsUnitaryCols) :
    Orthonormal 𝕜 (fun j : n ↦ P.toEuclideanLin (EuclideanSpace.single j 1)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [hP.inner_toEuclideanLin]
  simpa only [EuclideanSpace.basisFun_apply] using
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun n 𝕜).orthonormal i j

omit [Fintype m] in
/-- For any `P : Matrix m n 𝕜`, the span of its Euclidean columns is `range P.toEuclideanLin`. -/
theorem span_cols_eq_range_toEuclideanLin [DecidableEq n] (P : Matrix m n 𝕜) :
    Submodule.span 𝕜 (Set.range fun j : n ↦ P.toEuclideanLin (EuclideanSpace.single j 1)) =
      LinearMap.range P.toEuclideanLin := by
  have hrng : (Set.range fun j : n ↦ P.toEuclideanLin (EuclideanSpace.single j 1)) =
      P.toEuclideanLin '' Set.range (EuclideanSpace.basisFun n 𝕜).toBasis := by
    ext y; simp [EuclideanSpace.basisFun_apply]
  rw [hrng, ← Submodule.map_span, (EuclideanSpace.basisFun n 𝕜).toBasis.span_eq, Submodule.map_top]

/-- For `P.IsUnitaryCols`, `finrank 𝕜 (range P.toEuclideanLin) = Fintype.card n`. -/
theorem IsUnitaryCols.finrank_range_toEuclideanLin [DecidableEq n] {P : Matrix m n 𝕜}
    (hP : P.IsUnitaryCols) :
    Module.finrank 𝕜 (LinearMap.range P.toEuclideanLin) = Fintype.card n := by
  rw [← P.rank_eq_finrank_range_toEuclideanLin, hP.rank_eq_card]

/-- Over `𝕜`, there exists `P : Matrix m n 𝕜` with `P.IsUnitaryCols` iff `|n| ≤ |m|`. -/
theorem exists_isUnitaryCols_iff_card_le [DecidableEq n] :
    (∃ P : Matrix m n 𝕜, P.IsUnitaryCols) ↔ Fintype.card n ≤ Fintype.card m := by
  refine ⟨fun ⟨_, hP⟩ ↦ hP.card_le, fun hcard ↦ ?_⟩
  classical
  let emb : n ↪ m := (Fintype.equivFin n).toEmbedding.trans
    ((Fin.castLEEmb hcard).trans (Fintype.equivFin m).symm.toEmbedding)
  refine ⟨Matrix.of fun i j ↦ if i = emb j then 1 else 0, ?_⟩
  rw [isUnitaryCols_iff]
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (emb j₁)]
  · simp [emb.injective.eq_iff]
  · intro i _ hi; simp [hi]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- For `P.IsUnitaryCols` and `i < Fintype.card n`, `σᵢ(P) = 1`. -/
theorem IsUnitaryCols.singularValues_eq_one [DecidableEq n] {P : Matrix m n 𝕜}
    (hP : P.IsUnitaryCols) {i : ℕ} (hi : i < Fintype.card n) :
    (toEuclideanLin P).singularValues i = 1 := by
  let b := (EuclideanSpace.basisFun n 𝕜).reindex (Fintype.equivFin n)
  have hb (idx : Fin (Fintype.card n)) :
      (LinearMap.adjoint P.toEuclideanLin ∘ₗ P.toEuclideanLin) (b idx) =
        ((1 : ℝ) : 𝕜) • b idx := by
    refine ext_inner_left 𝕜 fun x ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, hP.inner_toEuclideanLin]
    simp
  have hsq := P.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b
    (fun _ _ _ ↦ le_rfl) hb ⟨i, hi⟩
  exact (sq_eq_sq₀ (P.toEuclideanLin.singularValues_nonneg _) zero_le_one).mp
    (by simpa using hsq)

/-- Every matrix `P` with `P.IsUnitaryCols` has Frobenius norm `√(Fintype.card n)`. -/
theorem IsUnitaryCols.matrixFrobNorm_eq_sqrt_card [DecidableEq n] {P : Matrix m n 𝕜}
    (hP : P.IsUnitaryCols) : P.matrixFrobNorm = Real.sqrt (Fintype.card n) := by
  refine (sq_eq_sq₀ (matrixFrobNorm_nonneg P) (Real.sqrt_nonneg _)).mp ?_
  rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, isUnitaryCols_iff.mp hP,
    trace_one, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

omit [Fintype m] in
/-- Right multiplication of `P` by square `Q` with `Q.IsUnitaryCols` preserves
`LinearMap.range P.toEuclideanLin`. -/
theorem IsUnitaryCols.range_toEuclideanLin_mul_right [DecidableEq n] (P : Matrix m n 𝕜)
    {Q : Matrix n n 𝕜} (hQ : Q.IsUnitaryCols) :
    LinearMap.range (P * Q).toEuclideanLin = LinearMap.range P.toEuclideanLin := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨Q.toEuclideanLin x, by rw [toLpLin_mul (p := 2) (q := 2) (r := 2) P Q]; rfl⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨Qᴴ.toEuclideanLin x, ?_⟩
    have hmul : (P * Q) * Qᴴ = P := by
      rw [Matrix.mul_assoc, hQ.mul_conjTranspose, Matrix.mul_one]
    rw [← LinearMap.comp_apply, ← toLpLin_mul (p := 2) (q := 2) (r := 2) (P * Q) Qᴴ, hmul]

/-- For `P.IsUnitaryCols`, `(P * Pᴴ).toEuclideanLin` acts as `starProjection` onto
`LinearMap.range P.toEuclideanLin`. -/
theorem IsUnitaryCols.toEuclideanLin_mul_conjTranspose_apply [DecidableEq m] [DecidableEq n]
    {P : Matrix m n 𝕜} (hP : P.IsUnitaryCols) (x : EuclideanSpace 𝕜 m) :
    (P * Pᴴ).toEuclideanLin x = (LinearMap.range P.toEuclideanLin).starProjection x := by
  let y := (P * Pᴴ).toEuclideanLin x
  have hmem : y ∈ LinearMap.range P.toEuclideanLin :=
    ⟨Pᴴ.toEuclideanLin x, by
      simp only [y, toLpLin_mul (p := 2) (q := 2) (r := 2) P Pᴴ, LinearMap.comp_apply]⟩
  have horth : x - y ∈ (LinearMap.range P.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    have hcomp : Pᴴ.toEuclideanLin y = Pᴴ.toEuclideanLin x := by
      simp only [y, toLpLin_mul (p := 2) (q := 2) (r := 2) P Pᴴ, LinearMap.comp_apply]
      rw [← LinearMap.comp_apply, ← toLpLin_mul (p := 2) (q := 2) (r := 2) Pᴴ P,
        isUnitaryCols_iff.mp hP]
      simp [toEuclideanLin]
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, map_sub,
      hcomp, sub_self, inner_zero_right]
  calc
    y = (LinearMap.range P.toEuclideanLin).starProjection y +
        (LinearMap.range P.toEuclideanLin).starProjection (x - y) := by
      rw [Submodule.starProjection_eq_self_iff.mpr hmem,
        (LinearMap.range P.toEuclideanLin).starProjection_apply_eq_zero_iff.mpr horth, add_zero]
    _ = (LinearMap.range P.toEuclideanLin).starProjection x := by
      rw [← map_add, add_sub_cancel]

/-- For `P.IsUnitaryCols`, `P * Pᴴ` coincides with the column-space orthogonal projection matrix
`Matrix.colProj P`. -/
theorem IsUnitaryCols.mul_conjTranspose_eq_colProj [DecidableEq m] [DecidableEq n]
    {P : Matrix m n 𝕜} (hP : P.IsUnitaryCols) : P * Pᴴ = colProj P := by
  apply toEuclideanLin.injective
  refine LinearMap.ext fun x ↦ ?_
  rw [hP.toEuclideanLin_mul_conjTranspose_apply x, toEuclideanLin_colProj]
  rfl

/-- **Pythagorean Frobenius identity** along `P` with `P.IsUnitaryCols`. -/
theorem IsUnitaryCols.matrixFrobNorm_sub_mul_conjTranspose_mul_sq_add [DecidableEq n]
    {P : Matrix m n 𝕜} (hP : P.IsUnitaryCols) (B : Matrix m p 𝕜) :
    matrixFrobNorm (B - P * (Pᴴ * B)) ^ 2 + matrixFrobNorm (Pᴴ * B) ^ 2 =
      matrixFrobNorm B ^ 2 := by
  simp only [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
  have hexp : (B - P * (Pᴴ * B))ᴴ * (B - P * (Pᴴ * B)) = Bᴴ * B - (Pᴴ * B)ᴴ * (Pᴴ * B) := by
    calc
      (B - P * (Pᴴ * B))ᴴ * (B - P * (Pᴴ * B)) =
          Bᴴ * B - Bᴴ * P * (Pᴴ * B) - Bᴴ * P * (Pᴴ * B) + Bᴴ * P * (Pᴴ * P) * (Pᴴ * B) := by
        simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      _ = Bᴴ * B - (Pᴴ * B)ᴴ * (Pᴴ * B) := by
        rw [isUnitaryCols_iff.mp hP, Matrix.mul_one, conjTranspose_mul,
          conjTranspose_conjTranspose]
        abel
  rw [hexp, trace_sub, map_sub, sub_add_cancel]

/-- Matrix identity `matrixFrobNorm (B - P * (Pᴴ * B)) = matrixFrobNorm ((1 - P * Pᴴ) * B)`. -/
theorem matrixFrobNorm_sub_mul_conjTranspose_mul_eq [DecidableEq m] (P : Matrix m n 𝕜)
    (B : Matrix m p 𝕜) :
    matrixFrobNorm (B - P * (Pᴴ * B)) = matrixFrobNorm ((1 - P * Pᴴ) * B) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]

end UnitaryStiefelRCLike

end Matrix
