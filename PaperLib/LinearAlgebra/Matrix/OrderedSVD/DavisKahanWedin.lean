module

public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
public import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Distance
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.ReducedExtension
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.SinTheta.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.SinTheta.Corollaries
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.SinTheta.Pairwise
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Sylvester.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Sylvester.Pairwise
import TauCeti.Analysis.InnerProductSpace.YuWangSamworth.SinTheta

/-!
# Davis–Kahan and Wedin `sin Θ` Perturbation Bounds for Matrices

Matrix-level subspace perturbation theory over an arbitrary `RCLike` scalar field `𝕜`:
orthogonal-projector `sin Θ` distances, Sylvester spectral-gap lower bounds, Davis–Kahan
invariant-subspace bounds (including the Yu–Wang–Samworth one-sided eigenvalue-index variant),
and Wedin's singular-subspace `sin Θ` theorems via Hermitian dilation.

## Source correspondence

* `def:la-matrix-ordered-svd-orthproj`: `Matrix.OrderedSVD.orthProjMatrix`,
  `Matrix.OrderedSVD.orthProjMatrix_def`, `Matrix.OrderedSVD.toEuclideanLin_orthProjMatrix`,
  `Matrix.OrderedSVD.toEuclideanCLM_orthProjMatrix`, `Matrix.OrderedSVD.orthProjMatrix_isHermitian`,
  `Matrix.OrderedSVD.orthProjMatrix_conjTranspose`, `Matrix.OrderedSVD.orthProjMatrix_mul_self`,
  `Matrix.OrderedSVD.orthProjMatrix_orthogonal`,
  `Matrix.OrderedSVD.orthProjMatrix_eq_mul_conjTranspose`
* `def:la-matrix-ordered-svd-sintheta`: `Matrix.OrderedSVD.sinThetaOpDist`,
  `Matrix.OrderedSVD.sinThetaOpDist_def`, `Matrix.OrderedSVD.sinThetaFrobDist`,
  `Matrix.OrderedSVD.sinThetaFrobDist_def`
* `prop:la-matrix-ordered-svd-sintheta-props`:
  `Matrix.OrderedSVD.sinThetaOpDist_eq_norm_sinThetaMap`,
  `Matrix.OrderedSVD.sinThetaOpDist_eq_directedProjectionGap`,
  `Matrix.OrderedSVD.sinThetaFrobDist_eq_sinThetaFrobenius`,
  `Matrix.OrderedSVD.sinThetaOpDist_nonneg`, `Matrix.OrderedSVD.sinThetaFrobDist_nonneg`,
  `Matrix.OrderedSVD.sinThetaOpDist_self`, `Matrix.OrderedSVD.sinThetaFrobDist_self`,
  `Matrix.OrderedSVD.sinThetaOpDist_eq_zero_iff`, `Matrix.OrderedSVD.sinThetaFrobDist_eq_zero_iff`,
  `Matrix.OrderedSVD.sinThetaOpDist_le_one`, `Matrix.OrderedSVD.sinThetaOpDist_le_sinThetaFrobDist`,
  `Matrix.OrderedSVD.sinThetaOpDist_comm_of_finrank_eq`,
  `Matrix.OrderedSVD.sinThetaOpDist_eq_spectralOpNorm_proj_sub_of_finrank_eq`,
  `Matrix.OrderedSVD.sinThetaFrobDist_comm_of_finrank_eq`,
  `Matrix.OrderedSVD.sinThetaOpDist_range_of_orthonormalCols`,
  `Matrix.OrderedSVD.sinThetaFrobDist_range_of_orthonormalCols`
* `def:la-matrix-ordered-svd-eigenspan`: `Matrix.OrderedSVD.hermitianEigVal`,
  `Matrix.OrderedSVD.hermitianEigVal_def`, `Matrix.OrderedSVD.hermitianEigVal_antitone`,
  `Matrix.OrderedSVD.hermitianEigVal_eq_eigenvalues₀`, `Matrix.OrderedSVD.hermitianEigenSpan`,
  `Matrix.OrderedSVD.hermitianEigenSpan_def`, `Matrix.OrderedSVD.finrank_hermitianEigenSpan`,
  `Matrix.OrderedSVD.map_hermitianEigenSpan_le`
* `thm:la-matrix-ordered-svd-sylvester`: `Matrix.OrderedSVD.sylvester_frobenius_gap_bound`,
  `Matrix.OrderedSVD.sylvester_spectralOpNorm_interval_gap_bound`,
  `Matrix.OrderedSVD.sylvester_spectralOpNorm_interval_gap_bound_swap`,
  `Matrix.OrderedSVD.sylvester_spectralOpNorm_pairwise_gap_bound`
* `thm:la-matrix-ordered-svd-davis-kahan`: `Matrix.OrderedSVD.davis_kahan_sinTheta`,
  `Matrix.OrderedSVD.davis_kahan_sinTheta_frobenius`, `Matrix.OrderedSVD.davis_kahan_sinTheta_swap`,
  `Matrix.OrderedSVD.davis_kahan_sinTheta_frobenius_swap`,
  `Matrix.OrderedSVD.davis_kahan_sinTheta_pairwise`
* `thm:la-matrix-ordered-svd-yws`: `Matrix.OrderedSVD.davis_kahan_yu_wang_samworth`,
  `Matrix.OrderedSVD.davis_kahan_yu_wang_samworth_op`,
  `Matrix.OrderedSVD.davis_kahan_yu_wang_samworth_interior`,
  `Matrix.OrderedSVD.davis_kahan_yu_wang_samworth_top`
* `def:la-matrix-ordered-svd-singsubspace`: `Matrix.OrderedSVD.IsSingularSubspacePair`,
  `Matrix.OrderedSVD.isSingularSubspacePair_def`, `Matrix.OrderedSVD.isSingularSubspacePair_iff`,
  `Matrix.OrderedSVD.isSingularSubspacePair_orthogonal`,
  `Matrix.OrderedSVD.mul_orthProjMatrix_eq_orthProjMatrix_mul`,
  `Matrix.OrderedSVD.wedin_residual_right_eq`, `Matrix.OrderedSVD.wedin_residual_left_eq`
* `thm:la-matrix-ordered-svd-wedin`: `Matrix.OrderedSVD.wedin_sinTheta`,
  `Matrix.OrderedSVD.wedin_sinTheta_of_finrank_eq`, `Matrix.OrderedSVD.wedin_sinTheta_swap`,
  `Matrix.OrderedSVD.wedin_sinTheta_perturbation`,
  `Matrix.OrderedSVD.wedin_sinTheta_frobenius_of_bounds`,
  `Matrix.OrderedSVD.wedin_sinTheta_frobenius`
* `ex:la-matrix-ordered-svd-dkw-witnesses`: `Matrix.OrderedSVD.sinTheta_angle_witness`,
  `Matrix.OrderedSVD.davis_kahan_sharp_witness`, `Matrix.OrderedSVD.wedin_rect_witness`

All results are proved unconditionally under standard Lean axioms.

## References

* Zhanbo Feng, Yuanjie Wang, Jie Li, Fan Yang, Jiong Lou, et al., *Robust and
  Communication-Efficient Federated Domain Adaptation via Random Features*, arXiv:2311.04686
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix.OrderedSVD

open scoped InnerProductSpace Matrix
open TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 : Type*} [RCLike 𝕜] {m n l r : ℕ}

/-! ### Private matrix–operator bridges -/

private abbrev ESp (𝕜 : Type*) (n : ℕ) := EuclideanSpace 𝕜 (Fin n)
private theorem toEuclideanLin_mul (A : Matrix (Fin m) (Fin l) 𝕜) (B : Matrix (Fin l) (Fin n) 𝕜) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  ext x i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
private theorem toEuclideanLin_one :
    Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) 𝕜) = LinearMap.id := by
  ext x i; simp [Matrix.toEuclideanLin]
private theorem frobenius_toEuclideanLin (A : Matrix (Fin m) (Fin n) 𝕜) :
    open scoped Matrix.Norms.Frobenius in
    ‖A‖ = frobenius 𝕜 (ESp 𝕜 n) (ESp 𝕜 m) (Matrix.toEuclideanLin A) := by
  let e := EuclideanSpace.basisFun (Fin n) 𝕜; let f := EuclideanSpace.basisFun (Fin m) 𝕜
  have hmat : LinearMap.toMatrix e.toBasis f.toBasis (Matrix.toEuclideanLin A) = A := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]; exact LinearMap.toMatrix_toLin _ _ A
  simpa only [hmat] using LinearMap.frobenius_norm_toMatrix (Matrix.toEuclideanLin A) e f
private theorem frobenius_norm_conjTranspose (A : Matrix (Fin m) (Fin n) 𝕜) :
    open scoped Matrix.Norms.Frobenius in ‖Aᴴ‖ = ‖A‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [← schattenNorm_two_eq_frobenius_norm, ← schattenNorm_two_eq_frobenius_norm,
    schattenNorm_conjTranspose]
private theorem coe_toEuclideanCLM (A : Matrix (Fin n) (Fin n) 𝕜) :
    ((Matrix.toEuclideanCLM (𝕜 := 𝕜) A : _ →L[𝕜] _) : ESp 𝕜 n →ₗ[𝕜] ESp 𝕜 n) =
      Matrix.toEuclideanLin A :=
  LinearMap.ext fun x ↦ Matrix.toEuclideanCLM_apply A x
private theorem coe_toContinuousLinearMap {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (f : E →ₗ[𝕜] F) :
    (f.toContinuousLinearMap : E →ₗ[𝕜] F) = f := rfl
private theorem isSymmetric_toEuclideanCLM {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    ((Matrix.toEuclideanCLM (𝕜 := 𝕜) A : _ →L[𝕜] _) : ESp 𝕜 n →ₗ[𝕜] ESp 𝕜 n).IsSymmetric := by
  rw [coe_toEuclideanCLM]; exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
private theorem coe_toEuclideanCLM_add_sub (A E : Matrix (Fin n) (Fin n) 𝕜) :
    ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (A + E) : _ →L[𝕜] _) : ESp 𝕜 n →ₗ[𝕜] ESp 𝕜 n) -
      ((Matrix.toEuclideanCLM (𝕜 := 𝕜) A : _ →L[𝕜] _) : ESp 𝕜 n →ₗ[𝕜] ESp 𝕜 n) =
      Matrix.toEuclideanLin E := by
  rw [coe_toEuclideanCLM, coe_toEuclideanCLM, map_add, add_sub_cancel_left]
private theorem sylvester_toEuclideanCLM (A : Matrix (Fin m) (Fin m) 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (X : Matrix (Fin m) (Fin n) 𝕜) :
    (((Matrix.toEuclideanCLM (𝕜 := 𝕜) A).sylvester (Matrix.toEuclideanCLM (𝕜 := 𝕜) B)
        (Matrix.toEuclideanLin X).toContinuousLinearMap : _ →L[𝕜] _) :
      ESp 𝕜 n →ₗ[𝕜] ESp 𝕜 m) = Matrix.toEuclideanLin (A * X - X * B) :=
  LinearMap.ext fun _ ↦ by
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.sylvester_apply, sub_apply,
      ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply,
      LinearMap.coe_toContinuousLinearMap', map_sub, toEuclideanLin_mul, LinearMap.sub_apply,
      LinearMap.comp_apply]

/-! ### Section 1: Orthogonal-projector matrices and `sin Θ` subspace distances -/

section OrthProjSinTheta
variable (U V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)))
/-- The `n × n` matrix representing `U.starProjection` in the standard orthonormal basis. -/
noncomputable def orthProjMatrix : Matrix (Fin n) (Fin n) 𝕜 :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
    (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
    (U.starProjection : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n))
/-- Unfolding identity for `orthProjMatrix`. -/
theorem orthProjMatrix_def :
    orthProjMatrix U =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
        (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
        (U.starProjection : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) := by rfl
/-- Applying `orthProjMatrix U` as a Euclidean linear map recovers `U.starProjection`. -/
@[simp] theorem toEuclideanLin_orthProjMatrix :
    Matrix.toEuclideanLin (orthProjMatrix U) =
      (U.starProjection : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) := by
  rw [orthProjMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_toMatrix _ _ _
/-- Applying `orthProjMatrix U` as a continuous linear map recovers `U.starProjection`. -/
@[simp] theorem toEuclideanCLM_orthProjMatrix :
    Matrix.toEuclideanCLM (𝕜 := 𝕜) (orthProjMatrix U) = U.starProjection :=
  ContinuousLinearMap.ext fun x ↦ by
    rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_orthProjMatrix]; rfl
/-- Every orthogonal-projector matrix is Hermitian. -/
theorem orthProjMatrix_isHermitian : (orthProjMatrix U).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, toEuclideanLin_orthProjMatrix]; intro x y
  have h1 := (Submodule.mem_orthogonal U _).mp (U.sub_starProjection_mem_orthogonal y) _
    (U.starProjection_apply_mem x)
  have h2 := (Submodule.mem_orthogonal' U _).mp (U.sub_starProjection_mem_orthogonal x) _
    (U.starProjection_apply_mem y)
  rw [inner_sub_right, sub_eq_zero] at h1; rw [inner_sub_left, sub_eq_zero] at h2
  exact h1.trans h2.symm
/-- Conjugate transpose of an orthogonal-projector matrix equals itself. -/
@[simp] theorem orthProjMatrix_conjTranspose : (orthProjMatrix U)ᴴ = orthProjMatrix U :=
  orthProjMatrix_isHermitian U
/-- Orthogonal-projector matrices are idempotent. -/
@[simp] theorem orthProjMatrix_mul_self :
    orthProjMatrix U * orthProjMatrix U = orthProjMatrix U := by
  apply Matrix.toEuclideanLin.injective; rw [toEuclideanLin_mul, toEuclideanLin_orthProjMatrix]
  exact LinearMap.ext fun x ↦
    Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem x)
/-- The orthogonal-projector matrix of `Uᗮ` is `1 - orthProjMatrix U`. -/
theorem orthProjMatrix_orthogonal : orthProjMatrix Uᗮ = 1 - orthProjMatrix U := by
  apply Matrix.toEuclideanLin.injective
  rw [map_sub, toEuclideanLin_one, toEuclideanLin_orthProjMatrix, toEuclideanLin_orthProjMatrix]
  exact LinearMap.ext fun x ↦ by simp [Submodule.starProjection_orthogonal]
/-- If `Q` has orthonormal columns (`Qᴴ * Q = 1`) with range `U`, then
`orthProjMatrix U = Q * Qᴴ`. -/
theorem orthProjMatrix_eq_mul_conjTranspose {Q : Matrix (Fin n) (Fin r) 𝕜}
    {U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hQ : Qᴴ * Q = 1)
    (hU : LinearMap.range (Matrix.toEuclideanLin Q) = U) : orthProjMatrix U = Q * Qᴴ := by
  apply Matrix.toEuclideanLin.injective; rw [toEuclideanLin_orthProjMatrix]
  refine LinearMap.ext fun x ↦ ?_
  have hmem : Matrix.toEuclideanLin (Q * Qᴴ) x ∈ U := by
    rw [← hU, toEuclideanLin_mul, LinearMap.comp_apply]; exact ⟨Matrix.toEuclideanLin Qᴴ x, rfl⟩
  have horth : x - Matrix.toEuclideanLin (Q * Qᴴ) x ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ hu; rw [← hU] at hu; obtain ⟨y, rfl⟩ := hu
    rw [inner_sub_right, toEuclideanLin_mul, LinearMap.comp_apply,
      ← LinearMap.adjoint_inner_left (Matrix.toEuclideanLin Q),
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply,
      ← toEuclideanLin_mul, hQ, toEuclideanLin_one, LinearMap.id_apply,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, sub_self]
  have hz := (Submodule.starProjection_apply_eq_zero_iff U).mpr horth
  rwa [map_sub, Submodule.starProjection_eq_self_iff.mpr hmem, sub_eq_zero] at hz
/-- The spectral-norm `sin Θ` distance `‖P_U (I - P_V)‖_op` between subspaces `U, V`. -/
noncomputable def sinThetaOpDist : ℝ := spectralOpNorm (orthProjMatrix U * (1 - orthProjMatrix V))
/-- Unfolding identity for `sinThetaOpDist`. -/
theorem sinThetaOpDist_def :
    sinThetaOpDist U V = spectralOpNorm (orthProjMatrix U * (1 - orthProjMatrix V)) := by rfl
/-- The Frobenius-norm `sin Θ` distance `‖P_U (I - P_V)‖_F` between subspaces `U, V`. -/
noncomputable def sinThetaFrobDist : ℝ :=
  open scoped Matrix.Norms.Frobenius in ‖orthProjMatrix U * (1 - orthProjMatrix V)‖
open scoped Matrix.Norms.Frobenius in
/-- Unfolding identity for `sinThetaFrobDist`. -/
theorem sinThetaFrobDist_def :
    sinThetaFrobDist U V = ‖orthProjMatrix U * (1 - orthProjMatrix V)‖ := by rfl
private theorem conjTranspose_orthProjMatrix_mul_one_sub :
    (orthProjMatrix U * (1 - orthProjMatrix V))ᴴ = orthProjMatrix Vᗮ * orthProjMatrix U := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    orthProjMatrix_conjTranspose, orthProjMatrix_conjTranspose, orthProjMatrix_orthogonal]
private theorem toEuclideanLin_orthProjMatrix_orthogonal_mul :
    Matrix.toEuclideanLin (orthProjMatrix Vᗮ * orthProjMatrix U) =
      (U.sinThetaMap V : ESp 𝕜 n →ₗ[𝕜] ESp 𝕜 n) := by
  rw [toEuclideanLin_mul, toEuclideanLin_orthProjMatrix, toEuclideanLin_orthProjMatrix,
    Submodule.sinThetaMap_def]; rfl

/-- `sinThetaOpDist U V` equals `‖U.sinThetaMap V‖`. -/
theorem sinThetaOpDist_eq_norm_sinThetaMap : sinThetaOpDist U V = ‖U.sinThetaMap V‖ := by
  rw [sinThetaOpDist_def, ← spectralOpNorm_conjTranspose, conjTranspose_orthProjMatrix_mul_one_sub,
    spectralOpNorm_eq_opNorm_toEuclideanLin, toEuclideanLin_orthProjMatrix_orthogonal_mul]; rfl

/-- `sinThetaOpDist U V` equals `U.directedProjectionGap V`. -/
theorem sinThetaOpDist_eq_directedProjectionGap :
    sinThetaOpDist U V = U.directedProjectionGap V := by
  rw [sinThetaOpDist_eq_norm_sinThetaMap, Submodule.norm_sinThetaMap]

/-- `sinThetaFrobDist U V` equals `U.sinThetaFrobenius V`. -/
theorem sinThetaFrobDist_eq_sinThetaFrobenius :
    sinThetaFrobDist U V = U.sinThetaFrobenius V := by
  open scoped Matrix.Norms.Frobenius in
  rw [sinThetaFrobDist_def, ← frobenius_norm_conjTranspose,
    conjTranspose_orthProjMatrix_mul_one_sub, frobenius_toEuclideanLin,
    toEuclideanLin_orthProjMatrix_orthogonal_mul, Submodule.sinThetaFrobenius_def]

/-- `sinThetaOpDist` is nonnegative. -/
theorem sinThetaOpDist_nonneg : 0 ≤ sinThetaOpDist U V :=
  sinThetaOpDist_eq_directedProjectionGap U V ▸ U.directedProjectionGap_nonneg V
/-- `sinThetaFrobDist` is nonnegative. -/
theorem sinThetaFrobDist_nonneg : 0 ≤ sinThetaFrobDist U V :=
  sinThetaFrobDist_eq_sinThetaFrobenius U V ▸ U.sinThetaFrobenius_nonneg V
/-- `sinThetaOpDist U U = 0`. -/
@[simp] theorem sinThetaOpDist_self : sinThetaOpDist U U = 0 :=
  (sinThetaOpDist_eq_directedProjectionGap U U).trans U.directedProjectionGap_self
/-- `sinThetaFrobDist U U = 0`. -/
@[simp] theorem sinThetaFrobDist_self : sinThetaFrobDist U U = 0 :=
  (sinThetaFrobDist_eq_sinThetaFrobenius U U).trans U.sinThetaFrobenius_self
/-- `sinThetaOpDist U V = 0` if and only if `U ≤ V`. -/
theorem sinThetaOpDist_eq_zero_iff : sinThetaOpDist U V = 0 ↔ U ≤ V :=
  sinThetaOpDist_eq_directedProjectionGap U V ▸ U.directedProjectionGap_eq_zero_iff V
/-- `sinThetaFrobDist U V = 0` if and only if `U ≤ V`. -/
theorem sinThetaFrobDist_eq_zero_iff : sinThetaFrobDist U V = 0 ↔ U ≤ V :=
  sinThetaFrobDist_eq_sinThetaFrobenius U V ▸ U.sinThetaFrobenius_eq_zero_iff V
/-- `sinThetaOpDist` is bounded above by `1`. -/
theorem sinThetaOpDist_le_one : sinThetaOpDist U V ≤ 1 :=
  sinThetaOpDist_eq_directedProjectionGap U V ▸ U.directedProjectionGap_le_one V
/-- `sinThetaOpDist` is bounded above by `sinThetaFrobDist`. -/
theorem sinThetaOpDist_le_sinThetaFrobDist : sinThetaOpDist U V ≤ sinThetaFrobDist U V := by
  rw [sinThetaOpDist_eq_directedProjectionGap, sinThetaFrobDist_eq_sinThetaFrobenius]
  exact U.directedProjectionGap_le_sinThetaFrobenius V
/-- For subspaces of equal dimension, `sinThetaOpDist` is symmetric. -/
theorem sinThetaOpDist_comm_of_finrank_eq {U V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (h : Module.finrank 𝕜 U = Module.finrank 𝕜 V) : sinThetaOpDist U V = sinThetaOpDist V U := by
  rw [sinThetaOpDist_eq_directedProjectionGap, sinThetaOpDist_eq_directedProjectionGap]
  exact U.directedProjectionGap_comm_of_finrank_eq V h
/-- For subspaces of equal dimension, `sinThetaOpDist U V = spectralOpNorm (P_U - P_V)`. -/
theorem sinThetaOpDist_eq_spectralOpNorm_proj_sub_of_finrank_eq
    {U V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))} (h : Module.finrank 𝕜 U = Module.finrank 𝕜 V) :
    sinThetaOpDist U V = spectralOpNorm (orthProjMatrix U - orthProjMatrix V) := by
  rw [sinThetaOpDist_eq_directedProjectionGap,
    ← U.projectionGap_eq_directedProjectionGap_of_finrank_eq V h, Submodule.projectionGap_def,
    spectralOpNorm_eq_opNorm_toEuclideanLin, map_sub, toEuclideanLin_orthProjMatrix,
    toEuclideanLin_orthProjMatrix]; rfl
/-- For subspaces of equal dimension, `sinThetaFrobDist` is symmetric. -/
theorem sinThetaFrobDist_comm_of_finrank_eq {U V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (h : Module.finrank 𝕜 U = Module.finrank 𝕜 V) :
    sinThetaFrobDist U V = sinThetaFrobDist V U := by
  rw [sinThetaFrobDist_eq_sinThetaFrobenius, sinThetaFrobDist_eq_sinThetaFrobenius]
  exact U.sinThetaFrobenius_comm V h
/-- Spectral-norm `sin Θ` distance between column spaces of orthonormal-column matrices. -/
theorem sinThetaOpDist_range_of_orthonormalCols {Umat Vmat : Matrix (Fin n) (Fin r) 𝕜}
    (hU : Umatᴴ * Umat = 1) (hV : Vmatᴴ * Vmat = 1) :
    sinThetaOpDist (LinearMap.range (Matrix.toEuclideanLin Umat))
        (LinearMap.range (Matrix.toEuclideanLin Vmat)) =
      spectralOpNorm (Umat * Umatᴴ * (1 - Vmat * Vmatᴴ)) := by
  rw [sinThetaOpDist_def, orthProjMatrix_eq_mul_conjTranspose hU rfl,
    orthProjMatrix_eq_mul_conjTranspose hV rfl]
open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm `sin Θ` distance between column spaces of orthonormal-column matrices. -/
theorem sinThetaFrobDist_range_of_orthonormalCols {Umat Vmat : Matrix (Fin n) (Fin r) 𝕜}
    (hU : Umatᴴ * Umat = 1) (hV : Vmatᴴ * Vmat = 1) :
    sinThetaFrobDist (LinearMap.range (Matrix.toEuclideanLin Umat))
        (LinearMap.range (Matrix.toEuclideanLin Vmat)) =
      ‖Umat * Umatᴴ * (1 - Vmat * Vmatᴴ)‖ := by
  rw [sinThetaFrobDist_def, orthProjMatrix_eq_mul_conjTranspose hU rfl,
    orthProjMatrix_eq_mul_conjTranspose hV rfl]

end OrthProjSinTheta

/-! ### Section 2: Ordered Hermitian eigenvalues and Sylvester spectral-gap bounds -/

/-- The `i`-th ordered eigenvalue (`λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{n-1}`) of a Hermitian `n × n` matrix `A`. -/
noncomputable def hermitianEigVal {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (i : Fin n) : ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
    (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n)) i

/-- Unfolding identity for `hermitianEigVal`. -/
theorem hermitianEigVal_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (i : Fin n) :
    hermitianEigVal hA i =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n)) i := by rfl

/-- The ordered Hermitian eigenvalues are nonincreasing. -/
theorem hermitianEigVal_antitone {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    Antitone (hermitianEigVal hA) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_antitone
    (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n))

/-- Bridge between `hermitianEigVal` and Mathlib's `Matrix.IsHermitian.eigenvalues₀`. -/
theorem hermitianEigVal_eq_eigenvalues₀ {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (i : Fin n) :
    hermitianEigVal hA i = hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) := by
  rw [hermitianEigVal_def, Matrix.IsHermitian.eigenvalues₀]
  have hgen : ∀ (k : ℕ) (hk : k = n) (hn : Module.finrank 𝕜 (ESp 𝕜 n) = k),
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n)) i =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues hn (i.cast hk.symm) := by
    rintro _ rfl _; rfl
  exact hgen (Fintype.card (Fin n)) (Fintype.card_fin n) _

private theorem mem_restrictedPointSpectrum_top_exists_hermitianEigVal
    {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) {μ : ℝ}
    (hμ : μ ∈ Module.End.restrictedPointSpectrum (Matrix.toEuclideanLin A) ⊤) :
    ∃ i : Fin m, μ = hermitianEigVal hA i := by
  obtain ⟨x, -, hx0, hx⟩ := Module.End.mem_restrictedPointSpectrum_iff.mp hμ
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hsym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := m))
  obtain ⟨i, hi⟩ : ∃ i : Fin m, ⟪b i, x⟫_𝕜 ≠ 0 := by
    by_contra hall; push Not at hall; apply hx0; rw [← b.sum_repr x]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [OrthonormalBasis.repr_apply_apply, hall i, zero_smul]
  refine ⟨i, RCLike.ofReal_injective (mul_right_cancel₀ hi ?_)⟩
  calc (μ : 𝕜) * ⟪b i, x⟫_𝕜 = ⟪b i, Matrix.toEuclideanLin A x⟫_𝕜 := by rw [hx, inner_smul_right]
    _ = ⟪Matrix.toEuclideanLin A (b i), x⟫_𝕜 := (hsym (b i) x).symm
    _ = (hermitianEigVal hA i : 𝕜) * ⟪b i, x⟫_𝕜 := by
        rw [hsym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := m)),
          inner_smul_left, RCLike.conj_ofReal, hermitianEigVal_def]

section Sylvester

variable {A : Matrix (Fin m) (Fin m) 𝕜} {B : Matrix (Fin n) (Fin n) 𝕜}

private theorem pointSpectraSeparated_of_hermitianEigVal (hA : A.IsHermitian) (hB : B.IsHermitian)
    {δ : ℝ} (hgap : ∀ i : Fin m, ∀ j : Fin n, δ ≤ |hermitianEigVal hA i - hermitianEigVal hB j|) :
    Module.End.PointSpectraSeparated (Matrix.toEuclideanLin A) ⊤ (Matrix.toEuclideanLin B) ⊤ δ :=
  Module.End.pointSpectraSeparated_iff.mpr fun _ hμ _ hν ↦ by
    obtain ⟨i, rfl⟩ := mem_restrictedPointSpectrum_top_exists_hermitianEigVal hA hμ
    obtain ⟨j, rfl⟩ := mem_restrictedPointSpectrum_top_exists_hermitianEigVal hB hν; exact hgap i j

private theorem pointIntervalExteriorGap_of_hermitianEigVal (hA : A.IsHermitian)
    (hB : B.IsHermitian) {a b δ : ℝ} (hA_in : ∀ i : Fin m, hermitianEigVal hA i ∈ Set.Icc a b)
    (hB_out : ∀ j : Fin n, hermitianEigVal hB j ∉ Set.Ioo (a - δ) (b + δ)) :
    Module.End.PointIntervalExteriorGap
      (Matrix.toEuclideanLin A) ⊤ (Matrix.toEuclideanLin B) ⊤ a b δ :=
  ⟨Module.End.pointSpectrumIn_iff.mpr fun _ _ hx0 _ hμ ↦ by
      obtain ⟨i, rfl⟩ := mem_restrictedPointSpectrum_top_exists_hermitianEigVal hA
        (Module.End.mem_restrictedPointSpectrum Submodule.mem_top hx0 hμ); exact hA_in i,
    Module.End.pointSpectrumIn_iff.mpr fun _ _ hy0 _ hν ↦ by
      obtain ⟨j, rfl⟩ := mem_restrictedPointSpectrum_top_exists_hermitianEigVal hB
        (Module.End.mem_restrictedPointSpectrum Submodule.mem_top hy0 hν); exact hB_out j⟩

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius Sylvester spectral-gap lower bound.** If `|λ_i(A) - λ_j(B)| ≥ δ` for all `i, j`,
then `δ * ‖X‖_F ≤ ‖A * X - X * B‖_F`. -/
theorem sylvester_frobenius_gap_bound (hA : A.IsHermitian) (hB : B.IsHermitian) {δ : ℝ}
    (hgap : ∀ i : Fin m, ∀ j : Fin n, δ ≤ |hermitianEigVal hA i - hermitianEigVal hB j|)
    (X : Matrix (Fin m) (Fin n) 𝕜) : δ * ‖X‖ ≤ ‖A * X - X * B‖ := by
  have h := ContinuousLinearMap.mul_frobenius_le_frobenius_sylvester_apply
    (isSymmetric_toEuclideanCLM hA) (isSymmetric_toEuclideanCLM hB)
    (by simpa only [coe_toEuclideanCLM] using pointSpectraSeparated_of_hermitianEigVal hA hB hgap)
    (Matrix.toEuclideanLin X).toContinuousLinearMap
  rwa [frobenius_toEuclideanLin X, frobenius_toEuclideanLin (A * X - X * B),
    ← sylvester_toEuclideanCLM A B X]

/-- **Spectral-norm Sylvester interval-exterior gap lower bound.** If `λ_i(A) ∈ [a, b]` and
`λ_j(B) ∉ (a - δ, b + δ)`, then `δ * spectralOpNorm X ≤ spectralOpNorm (A * X - X * B)`. -/
theorem sylvester_spectralOpNorm_interval_gap_bound (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a b δ : ℝ} (hA_in : ∀ i : Fin m, hermitianEigVal hA i ∈ Set.Icc a b)
    (hB_out : ∀ j : Fin n, hermitianEigVal hB j ∉ Set.Ioo (a - δ) (b + δ))
    (X : Matrix (Fin m) (Fin n) 𝕜) : δ * spectralOpNorm X ≤ spectralOpNorm (A * X - X * B) := by
  simpa only [opNorm_apply, coe_toContinuousLinearMap, sylvester_toEuclideanCLM,
    spectralOpNorm_eq_opNorm_toEuclideanLin] using
    mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap (opNorm 𝕜 _ _)
      (isSymmetric_toEuclideanCLM hA) (isSymmetric_toEuclideanCLM hB)
      (by simpa only [coe_toEuclideanCLM] using
        pointIntervalExteriorGap_of_hermitianEigVal hA hB hA_in hB_out)
      (Matrix.toEuclideanLin X).toContinuousLinearMap

/-- **Spectral-norm Sylvester interval-exterior gap lower bound (reversed orientation).** -/
theorem sylvester_spectralOpNorm_interval_gap_bound_swap (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a b δ : ℝ} (hB_in : ∀ j : Fin n, hermitianEigVal hB j ∈ Set.Icc a b)
    (hA_out : ∀ i : Fin m, hermitianEigVal hA i ∉ Set.Ioo (a - δ) (b + δ))
    (X : Matrix (Fin m) (Fin n) 𝕜) : δ * spectralOpNorm X ≤ spectralOpNorm (A * X - X * B) := by
  simpa only [opNorm_apply, coe_toContinuousLinearMap, sylvester_toEuclideanCLM,
    spectralOpNorm_eq_opNorm_toEuclideanLin] using
    mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_swap (opNorm 𝕜 _ _)
      (isSymmetric_toEuclideanCLM hA) (isSymmetric_toEuclideanCLM hB)
      (by simpa only [coe_toEuclideanCLM] using
        pointIntervalExteriorGap_of_hermitianEigVal hB hA hB_in hA_out)
      (Matrix.toEuclideanLin X).toContinuousLinearMap

/-- **Spectral-norm Sylvester pairwise gap lower bound (Bhatia–Davis–McIntosh).** Under
`|λ_i(A) - λ_j(B)| ≥ δ`, `δ * spectralOpNorm X ≤ (π / 2) * spectralOpNorm (A * X - X * B)`. -/
theorem sylvester_spectralOpNorm_pairwise_gap_bound (hA : A.IsHermitian) (hB : B.IsHermitian)
    {δ : ℝ} (hgap : ∀ i : Fin m, ∀ j : Fin n, δ ≤ |hermitianEigVal hA i - hermitianEigVal hB j|)
    (X : Matrix (Fin m) (Fin n) 𝕜) :
    δ * spectralOpNorm X ≤ (Real.pi / 2) * spectralOpNorm (A * X - X * B) := by
  simpa only [opNorm_apply, coe_toContinuousLinearMap, sylvester_toEuclideanCLM,
    spectralOpNorm_eq_opNorm_toEuclideanLin] using
    mul_map_le_pi_div_two_mul_map_sylvester_apply (opNorm 𝕜 _ _)
      (isSymmetric_toEuclideanCLM hA) (isSymmetric_toEuclideanCLM hB)
      (by simpa only [coe_toEuclideanCLM] using
        pointSpectraSeparated_of_hermitianEigVal hA hB hgap)
      (Matrix.toEuclideanLin X).toContinuousLinearMap

end Sylvester

/-! ### Section 3: Davis–Kahan `sin Θ` theorems and Yu–Wang–Samworth variant -/

section DavisKahan

variable {A E : Matrix (Fin n) (Fin n) 𝕜} {U V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))}

private theorem inv_toEuclideanCLM (hU : ∀ x ∈ U, Matrix.toEuclideanLin A x ∈ U) :
    ∀ x ∈ U, Matrix.toEuclideanCLM (𝕜 := 𝕜) A x ∈ U := fun x hx ↦ by
  rw [Matrix.toEuclideanCLM_apply]; exact hU x hx

private theorem dk_op_finish {c δ : ℝ} (hδ : 0 < δ)
    (h : δ * opNorm 𝕜 (ESp 𝕜 n) (ESp 𝕜 n) (Vᗮ.starProjection ∘L U.starProjection) ≤
      c * opNorm 𝕜 (ESp 𝕜 n) (ESp 𝕜 n)
        ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (A + E) : _ →L[𝕜] _) -
          (Matrix.toEuclideanCLM (𝕜 := 𝕜) A : _ →L[𝕜] _))) :
    sinThetaOpDist U V ≤ c * spectralOpNorm E / δ := by
  rw [opNorm_apply, opNorm_apply, coe_toEuclideanCLM_add_sub,
    ← spectralOpNorm_eq_opNorm_toEuclideanLin, ← Submodule.sinThetaMap_def,
    LinearMap.toContinuousLinearMap_coe, ← sinThetaOpDist_eq_norm_sinThetaMap] at h
  exact (le_div_iff₀' hδ).mpr h

private theorem dk_frob_finish {δ : ℝ} (hδ : 0 < δ)
    (h : δ * frobenius 𝕜 (ESp 𝕜 n) (ESp 𝕜 n) (Vᗮ.starProjection ∘L U.starProjection) ≤
      frobenius 𝕜 (ESp 𝕜 n) (ESp 𝕜 n)
        ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (A + E) : _ →L[𝕜] _) -
          (Matrix.toEuclideanCLM (𝕜 := 𝕜) A : _ →L[𝕜] _))) :
    open scoped Matrix.Norms.Frobenius in sinThetaFrobDist U V ≤ ‖E‖ / δ := by
  open scoped Matrix.Norms.Frobenius in
  rw [coe_toEuclideanCLM_add_sub, ← frobenius_toEuclideanLin E, ← Submodule.sinThetaMap_def,
    ← Submodule.sinThetaFrobenius_def, ← sinThetaFrobDist_eq_sinThetaFrobenius] at h
  exact (le_div_iff₀' hδ).mpr h

/-- **Davis–Kahan `sin Θ` theorem (spectral operator norm).** For Hermitian `A, E`, if `U` is
`A`-invariant with spectrum in `[a, b]` and `V` is `(A + E)`-invariant with spectrum on `Vᗮ`
outside `(a - δ, b + δ)` (`δ > 0`), then `sinThetaOpDist U V ≤ spectralOpNorm E / δ`. -/
theorem davis_kahan_sinTheta (hA : A.IsHermitian) (hE : E.IsHermitian)
    (hU : ∀ x ∈ U, Matrix.toEuclideanLin A x ∈ U)
    (hV : ∀ x ∈ V, Matrix.toEuclideanLin (A + E) x ∈ V) {a b δ : ℝ} (hδ : 0 < δ)
    (hU_in : Module.End.PointSpectrumIn (Matrix.toEuclideanLin A) U (Set.Icc a b))
    (hV_out : Module.End.PointSpectrumIn (Matrix.toEuclideanLin (A + E)) Vᗮ
      (Set.Ioo (a - δ) (b + δ))ᶜ) : sinThetaOpDist U V ≤ spectralOpNorm E / δ := by
  simpa only [one_mul] using dk_op_finish (c := 1) hδ <| by
    simpa only [one_mul] using mul_map_starProjection_comp_starProjection_le_map_sub (opNorm 𝕜 _ _)
      (isSymmetric_toEuclideanCLM hA) (isSymmetric_toEuclideanCLM (hA.add hE))
      (inv_toEuclideanCLM hU) (inv_toEuclideanCLM hV)
      (by simpa only [coe_toEuclideanCLM] using Module.End.PointIntervalExteriorGap.mk hU_in hV_out)

open scoped Matrix.Norms.Frobenius in
/-- **Davis–Kahan `sin Θ` theorem (Frobenius norm).** Under the hypotheses of
`davis_kahan_sinTheta`, `sinThetaFrobDist U V ≤ ‖E‖_F / δ`. -/
theorem davis_kahan_sinTheta_frobenius (hA : A.IsHermitian) (hE : E.IsHermitian)
    (hU : ∀ x ∈ U, Matrix.toEuclideanLin A x ∈ U)
    (hV : ∀ x ∈ V, Matrix.toEuclideanLin (A + E) x ∈ V) {a b δ : ℝ} (hδ : 0 < δ)
    (hU_in : Module.End.PointSpectrumIn (Matrix.toEuclideanLin A) U (Set.Icc a b))
    (hV_out : Module.End.PointSpectrumIn (Matrix.toEuclideanLin (A + E)) Vᗮ
      (Set.Ioo (a - δ) (b + δ))ᶜ) : sinThetaFrobDist U V ≤ ‖E‖ / δ :=
  dk_frob_finish hδ <| mul_frobenius_starProjection_comp_starProjection_le_frobenius_sub
    (isSymmetric_toEuclideanCLM hA) (isSymmetric_toEuclideanCLM (hA.add hE))
    (inv_toEuclideanCLM hU) (inv_toEuclideanCLM hV)
    (by simpa only [coe_toEuclideanCLM] using Module.End.PointIntervalExteriorGap.mk hU_in hV_out)

/-- **Davis–Kahan `sin Θ` theorem (spectral operator norm, reversed orientation).** -/
theorem davis_kahan_sinTheta_swap (hA : A.IsHermitian) (hE : E.IsHermitian)
    (hU : ∀ x ∈ U, Matrix.toEuclideanLin A x ∈ U)
    (hV : ∀ x ∈ V, Matrix.toEuclideanLin (A + E) x ∈ V) {a b δ : ℝ} (hδ : 0 < δ)
    (hV_in : Module.End.PointSpectrumIn (Matrix.toEuclideanLin (A + E)) Vᗮ (Set.Icc a b))
    (hU_out : Module.End.PointSpectrumIn (Matrix.toEuclideanLin A) U
      (Set.Ioo (a - δ) (b + δ))ᶜ) : sinThetaOpDist U V ≤ spectralOpNorm E / δ := by
  simpa only [one_mul] using dk_op_finish (c := 1) hδ <| by
    simpa only [one_mul] using mul_map_starProjection_comp_starProjection_le_map_sub_swap
      (opNorm 𝕜 _ _) (isSymmetric_toEuclideanCLM hA) (isSymmetric_toEuclideanCLM (hA.add hE))
      (inv_toEuclideanCLM hU) (inv_toEuclideanCLM hV)
      (by simpa only [coe_toEuclideanCLM] using Module.End.PointIntervalExteriorGap.mk hV_in hU_out)

open scoped Matrix.Norms.Frobenius in
/-- **Davis–Kahan `sin Θ` theorem (Frobenius norm, reversed orientation).** -/
theorem davis_kahan_sinTheta_frobenius_swap (hA : A.IsHermitian) (hE : E.IsHermitian)
    (hU : ∀ x ∈ U, Matrix.toEuclideanLin A x ∈ U)
    (hV : ∀ x ∈ V, Matrix.toEuclideanLin (A + E) x ∈ V) {a b δ : ℝ} (hδ : 0 < δ)
    (hV_in : Module.End.PointSpectrumIn (Matrix.toEuclideanLin (A + E)) Vᗮ (Set.Icc a b))
    (hU_out : Module.End.PointSpectrumIn (Matrix.toEuclideanLin A) U
      (Set.Ioo (a - δ) (b + δ))ᶜ) : sinThetaFrobDist U V ≤ ‖E‖ / δ :=
  dk_frob_finish hδ <| mul_frobenius_starProjection_comp_starProjection_le_frobenius_sub_swap
    (isSymmetric_toEuclideanCLM hA) (isSymmetric_toEuclideanCLM (hA.add hE))
    (inv_toEuclideanCLM hU) (inv_toEuclideanCLM hV)
    (by simpa only [coe_toEuclideanCLM] using Module.End.PointIntervalExteriorGap.mk hV_in hU_out)

/-- **Davis–Kahan `sin Θ` theorem under general pairwise spectral separation.** -/
theorem davis_kahan_sinTheta_pairwise (hA : A.IsHermitian) (hE : E.IsHermitian)
    (hU : ∀ x ∈ U, Matrix.toEuclideanLin A x ∈ U)
    (hV : ∀ x ∈ V, Matrix.toEuclideanLin (A + E) x ∈ V) {δ : ℝ} (hδ : 0 < δ)
    (hsep : Module.End.PointSpectraSeparated
      (Matrix.toEuclideanLin A) U (Matrix.toEuclideanLin (A + E)) Vᗮ δ) :
    sinThetaOpDist U V ≤ (Real.pi / 2) * spectralOpNorm E / δ :=
  dk_op_finish hδ <| mul_map_starProjection_comp_starProjection_le_pi_div_two_mul_map_sub
    (opNorm 𝕜 _ _) (isSymmetric_toEuclideanCLM hA) (isSymmetric_toEuclideanCLM (hA.add hE))
    (inv_toEuclideanCLM hU) (inv_toEuclideanCLM hV) (by simpa only [coe_toEuclideanCLM] using hsep)

/-- The span of the canonical ordered eigenvectors of a Hermitian matrix `A` indexed by `S`. -/
noncomputable def hermitianEigenSpan (hA : A.IsHermitian) (S : Set (Fin n)) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorSpan
    (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n)) S

/-- Unfolding identity for `hermitianEigenSpan`. -/
theorem hermitianEigenSpan_def (hA : A.IsHermitian) (S : Set (Fin n)) :
    hermitianEigenSpan hA S =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorSpan
        (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n)) S := by rfl

/-- The dimension of `hermitianEigenSpan hA S` equals `S.ncard`. -/
theorem finrank_hermitianEigenSpan (hA : A.IsHermitian) (S : Set (Fin n)) :
    Module.finrank 𝕜 (hermitianEigenSpan hA S) = S.ncard := by
  rw [hermitianEigenSpan_def]
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).finrank_eigenvectorSpan _ S

/-- `hermitianEigenSpan hA S` is invariant under `Matrix.toEuclideanLin A`. -/
theorem map_hermitianEigenSpan_le (hA : A.IsHermitian) (S : Set (Fin n)) :
    Submodule.map (Matrix.toEuclideanLin A) (hermitianEigenSpan hA S) ≤
      hermitianEigenSpan hA S := by
  rw [hermitianEigenSpan_def]
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).map_eigenvectorSpan_le _ S

private theorem card_fin_Icc_nat (s r : ℕ) (hsr : s ≤ r) (hrn : r < n) :
    (Finset.univ.filter fun j : Fin n ↦ s ≤ (j : ℕ) ∧ (j : ℕ) ≤ r).card = r - s + 1 := by
  rw [show r - s + 1 = r + 1 - s by omega, ← Nat.card_Icc s r]
  refine Finset.card_bij (fun j _ ↦ (j : ℕ))
    (fun j hj ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hrn⟩,
      by simp [Finset.mem_Icc.mp hk], rfl⟩)
open scoped Matrix.Norms.Frobenius in
/-- **Yu–Wang–Samworth one-sided eigenvalue-index Davis–Kahan theorem.** Requiring only the
one-sided population eigenvalue gaps of `A` at the endpoints of `I = {j | s ≤ j ≤ r}`,
`sinThetaFrobDist U_I V_I ≤ 2 * min (√(r - s + 1) * spectralOpNorm E) ‖E‖_F / δ`. -/
theorem davis_kahan_yu_wang_samworth (hA : A.IsHermitian) (hE : E.IsHermitian) {s r : ℕ}
    (hsr : s ≤ r) (hrn : r < n) {δ : ℝ} (hδ : 0 < δ)
    (hleft : ∀ _ : 0 < s,
      δ ≤ hermitianEigVal hA ⟨s - 1, by omega⟩ - hermitianEigVal hA ⟨s, by omega⟩)
    (hright : ∀ _ : r + 1 < n,
      δ ≤ hermitianEigVal hA ⟨r, by omega⟩ - hermitianEigVal hA ⟨r + 1, by omega⟩) :
    sinThetaFrobDist (hermitianEigenSpan hA {j : Fin n | s ≤ (j : ℕ) ∧ (j : ℕ) ≤ r})
        (hermitianEigenSpan (hA.add hE) {j : Fin n | s ≤ (j : ℕ) ∧ (j : ℕ) ≤ r}) ≤
      2 * min (Real.sqrt (r - s + 1) * spectralOpNorm E) ‖E‖ / δ := by
  let I : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ s ≤ (j : ℕ) ∧ (j : ℕ) ≤ r
  have hI_coe : (I : Set (Fin n)) = {j : Fin n | s ≤ (j : ℕ) ∧ (j : ℕ) ≤ r} := by ext j; simp [I]
  have hgap : ∀ j ∈ I, ∀ k ∉ I,
      δ ≤ |(Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n)) j -
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
          (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n)) k| := fun j hj k hk ↦ by
    rw [← hermitianEigVal_def hA j, ← hermitianEigVal_def hA k]
    have hj' := (Finset.mem_filter.mp hj).2
    have hk' : ¬ (s ≤ (k : ℕ) ∧ (k : ℕ) ≤ r) := by simpa [I] using hk
    rcases lt_or_ge (k : ℕ) s with hks | hsk
    · have h1 := hermitianEigVal_antitone hA (show k ≤ ⟨s - 1, by omega⟩ from
        Fin.le_def.mpr (show (k : ℕ) ≤ s - 1 by omega))
      have h2 := hermitianEigVal_antitone hA (Fin.le_def.mpr hj'.1 : ⟨s, by omega⟩ ≤ j)
      have h3 := hleft (by omega); rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have h1 := hermitianEigVal_antitone hA (Fin.le_def.mpr hj'.2 : j ≤ ⟨r, hrn⟩)
      have h2 := hermitianEigVal_antitone hA (show ⟨r + 1, by omega⟩ ≤ k from
        Fin.le_def.mpr (show r + 1 ≤ (k : ℕ) by omega))
      have h3 := hright (by omega); rw [abs_of_nonneg (by linarith)]; linarith
  have hmain := LinearMap.IsSymmetric.sinThetaFrobenius_eigenvectorSpan_le
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hE))
    (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n)) I hδ hgap
  rw [sinThetaFrobDist_eq_sinThetaFrobenius, hermitianEigenSpan_def, hermitianEigenSpan_def,
    ← hI_coe]
  rw [show Matrix.toEuclideanLin (A + E) - Matrix.toEuclideanLin A = Matrix.toEuclideanLin E by
      rw [map_add, add_sub_cancel_left], ← spectralOpNorm_eq_opNorm_toEuclideanLin,
    ← frobenius_toEuclideanLin E, card_fin_Icc_nat s r hsr hrn] at hmain
  simpa only [Nat.cast_add, Nat.cast_sub hsr, Nat.cast_one] using hmain
open scoped Matrix.Norms.Frobenius in
/-- Spectral-norm corollary of `davis_kahan_yu_wang_samworth`. -/
theorem davis_kahan_yu_wang_samworth_op (hA : A.IsHermitian) (hE : E.IsHermitian) {s r : ℕ}
    (hsr : s ≤ r) (hrn : r < n) {δ : ℝ} (hδ : 0 < δ)
    (hleft : ∀ _ : 0 < s,
      δ ≤ hermitianEigVal hA ⟨s - 1, by omega⟩ - hermitianEigVal hA ⟨s, by omega⟩)
    (hright : ∀ _ : r + 1 < n,
      δ ≤ hermitianEigVal hA ⟨r, by omega⟩ - hermitianEigVal hA ⟨r + 1, by omega⟩) :
    sinThetaOpDist (hermitianEigenSpan hA {j : Fin n | s ≤ (j : ℕ) ∧ (j : ℕ) ≤ r})
        (hermitianEigenSpan (hA.add hE) {j : Fin n | s ≤ (j : ℕ) ∧ (j : ℕ) ≤ r}) ≤
      2 * min (Real.sqrt (r - s + 1) * spectralOpNorm E) ‖E‖ / δ :=
  le_trans (sinThetaOpDist_le_sinThetaFrobDist _ _)
    (davis_kahan_yu_wang_samworth hA hE hsr hrn hδ hleft hright)
open scoped Matrix.Norms.Frobenius in
/-- Interior Yu–Wang–Samworth bound with explicit gap
`δ ≤ min (λ_{s-1}(A) - λ_s(A)) (λ_r(A) - λ_{r+1}(A))`. -/
theorem davis_kahan_yu_wang_samworth_interior (hA : A.IsHermitian) (hE : E.IsHermitian) {s r : ℕ}
    (hs : 0 < s) (hsr : s ≤ r) (hrn : r + 1 < n) {δ : ℝ} (hδ : 0 < δ)
    (hgap : δ ≤ min (hermitianEigVal hA ⟨s - 1, by omega⟩ - hermitianEigVal hA ⟨s, by omega⟩)
      (hermitianEigVal hA ⟨r, by omega⟩ - hermitianEigVal hA ⟨r + 1, by omega⟩)) :
    sinThetaFrobDist (hermitianEigenSpan hA {j : Fin n | s ≤ (j : ℕ) ∧ (j : ℕ) ≤ r})
        (hermitianEigenSpan (hA.add hE) {j : Fin n | s ≤ (j : ℕ) ∧ (j : ℕ) ≤ r}) ≤
      2 * min (Real.sqrt (r - s + 1) * spectralOpNorm E) ‖E‖ / δ :=
  davis_kahan_yu_wang_samworth hA hE hsr (by omega) hδ
    (fun _ ↦ le_trans hgap (min_le_left _ _)) (fun _ ↦ le_trans hgap (min_le_right _ _))
open scoped Matrix.Norms.Frobenius in
/-- Top-`k` Yu–Wang–Samworth bound requiring only `δ ≤ λ_{k-1}(A) - λ_k(A)`. -/
theorem davis_kahan_yu_wang_samworth_top (hA : A.IsHermitian) (hE : E.IsHermitian) {k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) {δ : ℝ} (hδ : 0 < δ)
    (hgap : δ ≤ hermitianEigVal hA ⟨k - 1, by omega⟩ - hermitianEigVal hA ⟨k, by omega⟩) :
    sinThetaFrobDist (hermitianEigenSpan hA {j : Fin n | (j : ℕ) < k})
        (hermitianEigenSpan (hA.add hE) {j : Fin n | (j : ℕ) < k}) ≤
      2 * min (Real.sqrt k * spectralOpNorm E) ‖E‖ / δ := by
  have hset : ({j : Fin n | (j : ℕ) < k} : Set (Fin n)) =
      {j : Fin n | 0 ≤ (j : ℕ) ∧ (j : ℕ) ≤ k - 1} := by
    ext j; simp only [Set.mem_ofPred_eq, Nat.zero_le, true_and]; omega
  rw [hset]
  have h := davis_kahan_yu_wang_samworth hA hE (s := 0) (r := k - 1) (Nat.zero_le _) (by omega) hδ
    (fun h0 ↦ absurd h0 (by omega))
    (fun _ ↦ by
      have hk_eq : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hkn⟩ := Fin.ext (Nat.sub_add_cancel hk0)
      simpa only [hk_eq] using hgap)
  have hcast : ((k - 1 : ℕ) : ℝ) - (0 : ℕ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub hk0]; push_cast; ring
  simpa only [hcast] using h
end DavisKahan

/-! ### Section 4: Wedin's `sin Θ` theorem for left and right singular subspaces -/

section Wedin
/-- A pair `(U, V)` of left and right subspaces is a *singular subspace pair* for `A` if
`A` maps `V` into `U` and `Aᴴ` maps `U` into `V`. -/
def IsSingularSubspacePair (A : Matrix (Fin m) (Fin n) 𝕜)
    (U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m)))
    (V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) : Prop :=
  (∀ x ∈ V, Matrix.toEuclideanLin A x ∈ U) ∧ (∀ y ∈ U, Matrix.toEuclideanLin Aᴴ y ∈ V)
/-- Unfolding identity for `IsSingularSubspacePair`. -/
theorem isSingularSubspacePair_def (A : Matrix (Fin m) (Fin n) 𝕜)
    (U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m))) (V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    IsSingularSubspacePair A U V ↔
      (∀ x ∈ V, Matrix.toEuclideanLin A x ∈ U) ∧ (∀ y ∈ U, Matrix.toEuclideanLin Aᴴ y ∈ V) := by
  rfl
/-- Characterization of `IsSingularSubspacePair`. -/
@[simp] theorem isSingularSubspacePair_iff (A : Matrix (Fin m) (Fin n) 𝕜)
    (U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m))) (V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    IsSingularSubspacePair A U V ↔
      (∀ x ∈ V, Matrix.toEuclideanLin A x ∈ U) ∧ (∀ y ∈ U, Matrix.toEuclideanLin Aᴴ y ∈ V) := by
  rfl
variable {A B E : Matrix (Fin m) (Fin n) 𝕜}
  {U U_A U_B : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m))}
  {V V_A V_B : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))}
/-- Orthogonal complements of a singular subspace pair form a singular subspace pair. -/
theorem isSingularSubspacePair_orthogonal (h : IsSingularSubspacePair A U V) :
    IsSingularSubspacePair A Uᗮ Vᗮ := by
  rw [isSingularSubspacePair_iff] at h ⊢
  refine ⟨fun x hx ↦ (Submodule.mem_orthogonal U _).mpr fun u hu ↦ ?_,
    fun y hy ↦ (Submodule.mem_orthogonal V _).mpr fun v hv ↦ ?_⟩
  · rw [← LinearMap.adjoint_inner_left (Matrix.toEuclideanLin A),
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact (Submodule.mem_orthogonal V x).mp hx _ (h.2 u hu)
  · rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right (Matrix.toEuclideanLin A)]
    exact (Submodule.mem_orthogonal U y).mp hy _ (h.1 v hv)
/-- For a singular subspace pair `(U, V)` of `A`, `A * P_V = P_U * A`. -/
theorem mul_orthProjMatrix_eq_orthProjMatrix_mul (h : IsSingularSubspacePair A U V) :
    A * orthProjMatrix V = orthProjMatrix U * A := by
  have h1 : A * orthProjMatrix V = orthProjMatrix U * A * orthProjMatrix V := by
    apply Matrix.toEuclideanLin.injective
    simp only [toEuclideanLin_mul, toEuclideanLin_orthProjMatrix]
    exact LinearMap.ext fun x ↦
      (Submodule.starProjection_eq_self_iff.mpr (h.1 _ (V.starProjection_apply_mem x))).symm
  have h2 : Aᴴ * orthProjMatrix U = orthProjMatrix V * Aᴴ * orthProjMatrix U := by
    apply Matrix.toEuclideanLin.injective
    simp only [toEuclideanLin_mul, toEuclideanLin_orthProjMatrix]
    exact LinearMap.ext fun y ↦
      (Submodule.starProjection_eq_self_iff.mpr (h.2 _ (U.starProjection_apply_mem y))).symm
  have hct := congrArg Matrix.conjTranspose h2
  simp only [Matrix.conjTranspose_mul, orthProjMatrix_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at hct
  exact h1.trans (by simpa only [Matrix.mul_assoc] using hct.symm)

/-- For a singular subspace pair `(U_B, V_B)` of `B`,
`(A - B) * P_{V_B} = A * P_{V_B} - P_{U_B} * B`. -/
theorem wedin_residual_right_eq (hB : IsSingularSubspacePair B U_B V_B) :
    (A - B) * orthProjMatrix V_B = A * orthProjMatrix V_B - orthProjMatrix U_B * B := by
  rw [Matrix.sub_mul, mul_orthProjMatrix_eq_orthProjMatrix_mul hB]

/-- For a singular subspace pair `(U_B, V_B)` of `B`,
`(Aᴴ - Bᴴ) * P_{U_B} = Aᴴ * P_{U_B} - P_{V_B} * Bᴴ`. -/
theorem wedin_residual_left_eq (hB : IsSingularSubspacePair B U_B V_B) :
    (Aᴴ - Bᴴ) * orthProjMatrix U_B = Aᴴ * orthProjMatrix U_B - orthProjMatrix V_B * Bᴴ := by
  have hct := congrArg Matrix.conjTranspose (mul_orthProjMatrix_eq_orthProjMatrix_mul hB)
  simp only [Matrix.conjTranspose_mul, orthProjMatrix_conjTranspose] at hct
  rw [Matrix.sub_mul, hct]

/-! #### Private Hermitian-dilation helpers for Wedin's theorem -/

private abbrev DilationSpace (𝕜 : Type*) (m n : ℕ) := WithLp 2 (ESp 𝕜 n × ESp 𝕜 m)
private def prodSubmodule (V : Submodule 𝕜 (ESp 𝕜 n)) (U : Submodule 𝕜 (ESp 𝕜 m)) :
    Submodule 𝕜 (DilationSpace 𝕜 m n) where
  carrier := {z | z.fst ∈ V ∧ z.snd ∈ U}
  add_mem' ha hb := ⟨V.add_mem ha.1 hb.1, U.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨V.zero_mem, U.zero_mem⟩
  smul_mem' c _ ha := ⟨V.smul_mem c ha.1, U.smul_mem c ha.2⟩
private theorem orthogonal_prodSubmodule (V : Submodule 𝕜 (ESp 𝕜 n)) (U : Submodule 𝕜 (ESp 𝕜 m)) :
    (prodSubmodule V U)ᗮ = prodSubmodule Vᗮ Uᗮ := by
  ext z; simp only [Submodule.mem_orthogonal]; constructor
  · intro hz; refine ⟨fun v hv ↦ ?_, fun u hu ↦ ?_⟩
    · simpa [WithLp.prod_inner_apply] using hz (WithLp.toLp 2 (v, (0 : ESp 𝕜 m))) ⟨hv, U.zero_mem⟩
    · simpa [WithLp.prod_inner_apply] using hz (WithLp.toLp 2 ((0 : ESp 𝕜 n), u)) ⟨V.zero_mem, hu⟩
  · rintro ⟨hv, hu⟩ w ⟨hw1, hw2⟩; rw [WithLp.prod_inner_apply]
    change ⟪w.fst, z.fst⟫_𝕜 + ⟪w.snd, z.snd⟫_𝕜 = 0; rw [hv w.fst hw1, hu w.snd hw2, add_zero]
private theorem starProjection_prodSubmodule (V : Submodule 𝕜 (ESp 𝕜 n))
    (U : Submodule 𝕜 (ESp 𝕜 m)) (z : DilationSpace 𝕜 m n) :
    (prodSubmodule V U).starProjection z =
      WithLp.toLp 2 (V.starProjection z.fst, U.starProjection z.snd) := by
  let p : DilationSpace 𝕜 m n := WithLp.toLp 2 (V.starProjection z.fst, U.starProjection z.snd)
  have hp : p ∈ prodSubmodule V U := ⟨V.starProjection_apply_mem _, U.starProjection_apply_mem _⟩
  have hq : z - p ∈ (prodSubmodule V U)ᗮ := by
    rw [orthogonal_prodSubmodule]
    exact ⟨by simp [p, V.sub_starProjection_mem_orthogonal z.fst],
      by simp [p, U.sub_starProjection_mem_orthogonal z.snd]⟩
  have h2 := (Submodule.starProjection_apply_eq_zero_iff (prodSubmodule V U)).mpr hq
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hp, sub_eq_zero] at h2; exact h2
private theorem hermitianDilation_mem_prodSubmodule (h : IsSingularSubspacePair A U V) :
    ∀ z ∈ prodSubmodule V U,
      (Matrix.toEuclideanLin A).hermitianDilation z ∈ prodSubmodule V U := fun z hz ↦ by
  change ((Matrix.toEuclideanLin A).hermitianDilation z).fst ∈ V ∧
    ((Matrix.toEuclideanLin A).hermitianDilation z).snd ∈ U
  rw [LinearMap.hermitianDilation_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact ⟨h.2 _ hz.2, h.1 _ hz.1⟩
private noncomputable def dilationBasis (m n : ℕ) :
    OrthonormalBasis (Fin n ⊕ Fin m) 𝕜 (DilationSpace 𝕜 m n) :=
  (EuclideanSpace.basisFun (Fin n) 𝕜).prod (EuclideanSpace.basisFun (Fin m) 𝕜)
private theorem norm_diag_CLM_eq_max {T : DilationSpace 𝕜 m n →L[𝕜] DilationSpace 𝕜 m n}
    {T₁ : ESp 𝕜 n →L[𝕜] ESp 𝕜 n} {T₂ : ESp 𝕜 m →L[𝕜] ESp 𝕜 m}
    (hT : ∀ z, T z = WithLp.toLp 2 (T₁ z.fst, T₂ z.snd)) : ‖T‖ = max ‖T₁‖ ‖T₂‖ := by
  have hM : 0 ≤ max ‖T₁‖ ‖T₂‖ := le_trans (norm_nonneg T₁) (le_max_left _ _)
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound T hM fun z ↦
      le_of_sq_le_sq ?_ (mul_nonneg hM (norm_nonneg z)))
    (max_le (ContinuousLinearMap.opNorm_le_bound T₁ (norm_nonneg T) fun v ↦ ?_)
      (ContinuousLinearMap.opNorm_le_bound T₂ (norm_nonneg T) fun u ↦ ?_))
  · rw [hT z, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm T₁ z.fst).trans
      (mul_le_mul_of_nonneg_right (le_max_left ‖T₁‖ ‖T₂‖) (norm_nonneg _))) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm T₂ z.snd).trans
      (mul_le_mul_of_nonneg_right (le_max_right ‖T₁‖ ‖T₂‖) (norm_nonneg _))) 2
    change ‖T₁ z.fst‖ ^ 2 + ‖T₂ z.snd‖ ^ 2 ≤ max ‖T₁‖ ‖T₂‖ ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2)
    rw [mul_pow] at h1 h2; linarith
  · have hsq : ∀ w : ESp 𝕜 n, ‖WithLp.toLp 2 (w, (0 : ESp 𝕜 m))‖ = ‖w‖ := fun w ↦ by
      have : ‖WithLp.toLp 2 (w, (0 : ESp 𝕜 m))‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 (w, (0 : ESp 𝕜 m))), norm_nonneg w]
    have hv := ContinuousLinearMap.le_opNorm T (WithLp.toLp 2 (v, (0 : ESp 𝕜 m)))
    rw [hT, show WithLp.toLp 2 (T₁ _, T₂ _) = WithLp.toLp 2 (T₁ v, (0 : ESp 𝕜 m)) from
      WithLp.ofLp_injective 2 (by simp), hsq, hsq] at hv; exact hv
  · have hsq : ∀ w : ESp 𝕜 m, ‖WithLp.toLp 2 ((0 : ESp 𝕜 n), w)‖ = ‖w‖ := fun w ↦ by
      have : ‖WithLp.toLp 2 ((0 : ESp 𝕜 n), w)‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : ESp 𝕜 n), w)), norm_nonneg w]
    have hu := ContinuousLinearMap.le_opNorm T (WithLp.toLp 2 ((0 : ESp 𝕜 n), u))
    rw [hT, show WithLp.toLp 2 (T₁ _, T₂ _) = WithLp.toLp 2 ((0 : ESp 𝕜 n), T₂ u) from
      WithLp.ofLp_injective 2 (by simp), hsq, hsq] at hu; exact hu
private theorem norm_antidiag_CLM_le_max {S : DilationSpace 𝕜 m n →L[𝕜] DilationSpace 𝕜 m n}
    {S₁ : ESp 𝕜 n →L[𝕜] ESp 𝕜 m} {S₂ : ESp 𝕜 m →L[𝕜] ESp 𝕜 n}
    (hS : ∀ z, S z = WithLp.toLp 2 (S₂ z.snd, S₁ z.fst)) : ‖S‖ ≤ max ‖S₂‖ ‖S₁‖ := by
  have hM : 0 ≤ max ‖S₂‖ ‖S₁‖ := le_trans (norm_nonneg S₂) (le_max_left _ _)
  refine ContinuousLinearMap.opNorm_le_bound S hM fun z ↦
    le_of_sq_le_sq ?_ (mul_nonneg hM (norm_nonneg z))
  rw [hS z, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm S₁ z.fst).trans
    (mul_le_mul_of_nonneg_right (le_max_right ‖S₂‖ ‖S₁‖) (norm_nonneg _))) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm S₂ z.snd).trans
    (mul_le_mul_of_nonneg_right (le_max_left ‖S₂‖ ‖S₁‖) (norm_nonneg _))) 2
  change ‖S₂ z.snd‖ ^ 2 + ‖S₁ z.fst‖ ^ 2 ≤ max ‖S₂‖ ‖S₁‖ ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2)
  rw [mul_pow] at h1 h2; linarith
private theorem sq_frobenius_diag_CLM {T : DilationSpace 𝕜 m n →L[𝕜] DilationSpace 𝕜 m n}
    {T₁ : ESp 𝕜 n →L[𝕜] ESp 𝕜 n} {T₂ : ESp 𝕜 m →L[𝕜] ESp 𝕜 m}
    (hT : ∀ z, T z = WithLp.toLp 2 (T₁ z.fst, T₂ z.snd)) :
    frobenius 𝕜 (DilationSpace 𝕜 m n) (DilationSpace 𝕜 m n) (T : _ →ₗ[𝕜] _) ^ 2 =
      frobenius 𝕜 (ESp 𝕜 n) (ESp 𝕜 n) (T₁ : _ →ₗ[𝕜] _) ^ 2 +
        frobenius 𝕜 (ESp 𝕜 m) (ESp 𝕜 m) (T₂ : _ →ₗ[𝕜] _) ^ 2 := by
  rw [sq_frobenius_apply (dilationBasis (𝕜 := 𝕜) m n),
    sq_frobenius_apply (EuclideanSpace.basisFun _ 𝕜),
    sq_frobenius_apply (EuclideanSpace.basisFun _ 𝕜), Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    [change ‖T (dilationBasis (𝕜 := 𝕜) m n (Sum.inl i))‖ ^ 2 = _;
     change ‖T (dilationBasis (𝕜 := 𝕜) m n (Sum.inr i))‖ ^ 2 = _] <;>
    (rw [hT, WithLp.prod_norm_sq_eq_of_L2]; simp [dilationBasis, OrthonormalBasis.prod])
private theorem sq_frobenius_antidiag_CLM {S : DilationSpace 𝕜 m n →L[𝕜] DilationSpace 𝕜 m n}
    {S₁ : ESp 𝕜 n →L[𝕜] ESp 𝕜 m} {S₂ : ESp 𝕜 m →L[𝕜] ESp 𝕜 n}
    (hS : ∀ z, S z = WithLp.toLp 2 (S₂ z.snd, S₁ z.fst)) :
    frobenius 𝕜 (DilationSpace 𝕜 m n) (DilationSpace 𝕜 m n) (S : _ →ₗ[𝕜] _) ^ 2 =
      frobenius 𝕜 (ESp 𝕜 n) (ESp 𝕜 m) (S₁ : _ →ₗ[𝕜] _) ^ 2 +
        frobenius 𝕜 (ESp 𝕜 m) (ESp 𝕜 n) (S₂ : _ →ₗ[𝕜] _) ^ 2 := by
  rw [sq_frobenius_apply (dilationBasis (𝕜 := 𝕜) m n),
    sq_frobenius_apply (EuclideanSpace.basisFun _ 𝕜),
    sq_frobenius_apply (EuclideanSpace.basisFun _ 𝕜), Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    [change ‖S (dilationBasis (𝕜 := 𝕜) m n (Sum.inl i))‖ ^ 2 = _;
     change ‖S (dilationBasis (𝕜 := 𝕜) m n (Sum.inr i))‖ ^ 2 = _] <;>
    (rw [hS, WithLp.prod_norm_sq_eq_of_L2]; simp [dilationBasis, OrthonormalBasis.prod])
private theorem norm_conjTranspose_le_of_isSingularSubspacePair (h : IsSingularSubspacePair A U V)
    {β : ℝ} (hβ : 0 ≤ β) (hA_right : ∀ v ∈ V, ‖Matrix.toEuclideanLin A v‖ ≤ β * ‖v‖) :
    ∀ u ∈ U, ‖Matrix.toEuclideanLin Aᴴ u‖ ≤ β * ‖u‖ := fun u hu ↦ by
  by_cases h0 : ‖Matrix.toEuclideanLin Aᴴ u‖ = 0
  · rw [h0]; exact mul_nonneg hβ (norm_nonneg u)
  · have hpos : 0 < ‖Matrix.toEuclideanLin Aᴴ u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hsq : ‖Matrix.toEuclideanLin Aᴴ u‖ ^ 2 ≤ (β * ‖Matrix.toEuclideanLin Aᴴ u‖) * ‖u‖ :=
      calc ‖Matrix.toEuclideanLin Aᴴ u‖ ^ 2
          = RCLike.re ⟪Matrix.toEuclideanLin Aᴴ u, Matrix.toEuclideanLin Aᴴ u⟫_𝕜 :=
            (inner_self_eq_norm_sq (Matrix.toEuclideanLin Aᴴ u)).symm
        _ = RCLike.re ⟪Matrix.toEuclideanLin A (Matrix.toEuclideanLin Aᴴ u), u⟫_𝕜 := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        _ ≤ ‖Matrix.toEuclideanLin A (Matrix.toEuclideanLin Aᴴ u)‖ * ‖u‖ :=
            (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ (β * ‖Matrix.toEuclideanLin Aᴴ u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (hA_right _ (h.2 u hu)) (norm_nonneg u)
    nlinarith
private theorem wedin_dilation_pointIntervalExteriorGap
    (hA_pair : IsSingularSubspacePair A U_A V_A) {α δ : ℝ} (hδα : δ ≤ α)
    (hB_right : ∀ v ∈ V_B, α * ‖v‖ ≤ ‖Matrix.toEuclideanLin B v‖)
    (hB_left : ∀ u ∈ U_B, α * ‖u‖ ≤ ‖Matrix.toEuclideanLin Bᴴ u‖)
    (hA_upper : ∀ v ∈ V_Aᗮ, ‖Matrix.toEuclideanLin A v‖ ≤ (α - δ) * ‖v‖) :
    Module.End.PointIntervalExteriorGap (Matrix.toEuclideanLin A).hermitianDilation
      (prodSubmodule V_A U_A)ᗮ (Matrix.toEuclideanLin B).hermitianDilation
      (prodSubmodule V_B U_B) (-(α - δ)) (α - δ) δ := by
  have hαδ_nn : 0 ≤ α - δ := sub_nonneg.mpr hδα
  have hA_left := norm_conjTranspose_le_of_isSingularSubspacePair
    (isSingularSubspacePair_orthogonal hA_pair) hαδ_nn hA_upper
  refine ⟨Module.End.pointSpectrumIn_iff.mpr fun z hzW hz0 μ hz ↦ ?_,
    Module.End.pointSpectrumIn_iff.mpr fun z hzW hz0 ν hz ↦ ?_⟩
  · rw [orthogonal_prodSubmodule] at hzW
    have hnorm : ‖(Matrix.toEuclideanLin A).hermitianDilation z‖ ≤ (α - δ) * ‖z‖ := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hαδ_nn (norm_nonneg z))
      rw [LinearMap.hermitianDilation_apply, WithLp.prod_norm_sq_eq_of_L2,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hA_left z.snd hzW.2) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hA_upper z.fst hzW.1) 2
      change ‖Matrix.toEuclideanLin Aᴴ z.snd‖ ^ 2 + ‖Matrix.toEuclideanLin A z.fst‖ ^ 2 ≤
        (α - δ) ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2)
      rw [mul_pow] at h1 h2; linarith
    rw [hz, norm_smul, RCLike.norm_ofReal] at hnorm
    exact abs_le.mp (by have := norm_pos_iff.mpr hz0; nlinarith)
  · have hnorm : α * ‖z‖ ≤ ‖(Matrix.toEuclideanLin B).hermitianDilation z‖ := by
      by_cases hα_nn : 0 ≤ α
      · refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [LinearMap.hermitianDilation_apply, WithLp.prod_norm_sq_eq_of_L2,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
        have h1 := pow_le_pow_left₀ (mul_nonneg hα_nn (norm_nonneg _)) (hB_left z.snd hzW.2) 2
        have h2 := pow_le_pow_left₀ (mul_nonneg hα_nn (norm_nonneg _)) (hB_right z.fst hzW.1) 2
        change α ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤
          ‖Matrix.toEuclideanLin Bᴴ z.snd‖ ^ 2 + ‖Matrix.toEuclideanLin B z.fst‖ ^ 2
        rw [mul_pow] at h1 h2; linarith
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hα_nn) (norm_nonneg z)).trans
          (norm_nonneg _)
    rw [hz, norm_smul, RCLike.norm_ofReal] at hnorm
    have habs : α ≤ |ν| := by have := norm_pos_iff.mpr hz0; nlinarith
    simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt]
    rcases le_or_gt 0 ν with hν0 | hν0
    · right; rw [abs_of_nonneg hν0] at habs; linarith
    · left; rw [abs_of_neg hν0] at habs; linarith
private theorem wedin_dilation_sylvester_eq
    (hA_pair : IsSingularSubspacePair A U_A V_A) (hB_pair : IsSingularSubspacePair B U_B V_B) :
    ((Matrix.toEuclideanLin A).hermitianDilation.toContinuousLinearMap).sylvester
        ((Matrix.toEuclideanLin B).hermitianDilation.toContinuousLinearMap)
        ((prodSubmodule V_A U_A)ᗮ.starProjection ∘L (prodSubmodule V_B U_B).starProjection) =
      (prodSubmodule V_A U_A)ᗮ.starProjection ∘L
        (((Matrix.toEuclideanLin A).hermitianDilation.toContinuousLinearMap -
          (Matrix.toEuclideanLin B).hermitianDilation.toContinuousLinearMap) ∘L
          (prodSubmodule V_B U_B).starProjection) := by
  have hWA : ∀ z ∈ (prodSubmodule V_A U_A)ᗮ,
      (Matrix.toEuclideanLin A).hermitianDilation z ∈ (prodSubmodule V_A U_A)ᗮ := by
    rw [orthogonal_prodSubmodule]
    exact hermitianDilation_mem_prodSubmodule (isSingularSubspacePair_orthogonal hA_pair)
  have hcommA := (Matrix.toEuclideanLin A).isSymmetric_hermitianDilation.starProjection_apply_comm
    (U := (prodSubmodule V_A U_A)ᗮ) hWA
  have hcommB := (Matrix.toEuclideanLin B).isSymmetric_hermitianDilation.starProjection_apply_comm
    (U := prodSubmodule V_B U_B) (hermitianDilation_mem_prodSubmodule hB_pair)
  ext z; simp only [ContinuousLinearMap.sylvester_apply, sub_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', map_sub, hcommA, hcommB]
private theorem wedin_dilation_unitarilyInvariant_bound
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (DilationSpace 𝕜 m n) (DilationSpace 𝕜 m n))
    (hA_pair : IsSingularSubspacePair A U_A V_A) (hB_pair : IsSingularSubspacePair B U_B V_B)
    {α δ : ℝ} (hδα : δ ≤ α)
    (hB_right : ∀ v ∈ V_B, α * ‖v‖ ≤ ‖Matrix.toEuclideanLin B v‖)
    (hB_left : ∀ u ∈ U_B, α * ‖u‖ ≤ ‖Matrix.toEuclideanLin Bᴴ u‖)
    (hA_upper : ∀ v ∈ V_Aᗮ, ‖Matrix.toEuclideanLin A v‖ ≤ (α - δ) * ‖v‖) :
    δ * N (((prodSubmodule V_A U_A)ᗮ.starProjection ∘L (prodSubmodule V_B U_B).starProjection :
        _ →L[𝕜] _) : _ →ₗ[𝕜] _) ≤
      N ((((Matrix.toEuclideanLin A).hermitianDilation.toContinuousLinearMap -
          (Matrix.toEuclideanLin B).hermitianDilation.toContinuousLinearMap) ∘L
          (prodSubmodule V_B U_B).starProjection : _ →L[𝕜] _) : _ →ₗ[𝕜] _) := by
  let H_A := (Matrix.toEuclideanLin A).hermitianDilation.toContinuousLinearMap
  let H_B := (Matrix.toEuclideanLin B).hermitianDilation.toContinuousLinearMap
  let W_A := prodSubmodule V_A U_A; let W_B := prodSubmodule V_B U_B
  have hWA : ∀ z ∈ W_Aᗮ, H_A z ∈ W_Aᗮ := by
    rw [orthogonal_prodSubmodule]
    exact hermitianDilation_mem_prodSubmodule (isSingularSubspacePair_orthogonal hA_pair)
  calc δ * N (W_Aᗮ.starProjection ∘L W_B.starProjection)
      ≤ N (H_A.sylvester H_B (W_Aᗮ.starProjection ∘L W_B.starProjection)) :=
        N.mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_of_mem
          (A := H_A) (B := H_B) (Matrix.toEuclideanLin A).isSymmetric_hermitianDilation
          (Matrix.toEuclideanLin B).isSymmetric_hermitianDilation hWA
          (hermitianDilation_mem_prodSubmodule hB_pair)
          (wedin_dilation_pointIntervalExteriorGap hA_pair hδα hB_right hB_left hA_upper)
          (fun _ ↦ W_Aᗮ.starProjection_apply_mem _)
          (fun z hz ↦ by
            simp only [ContinuousLinearMap.comp_apply,
              (Submodule.starProjection_apply_eq_zero_iff W_B).mpr hz, map_zero])
    _ = N (W_Aᗮ.starProjection ∘L ((H_A - H_B) ∘L W_B.starProjection)) := by
        rw [wedin_dilation_sylvester_eq hA_pair hB_pair]
    _ ≤ N ((H_A - H_B) ∘L W_B.starProjection) := N.map_starProjection_comp_le W_Aᗮ _
private theorem wedin_block_sinTheta_apply (z : DilationSpace 𝕜 m n) :
    ((prodSubmodule V_A U_A)ᗮ.starProjection ∘L (prodSubmodule V_B U_B).starProjection) z =
      WithLp.toLp 2 (V_B.sinThetaMap V_A z.fst, U_B.sinThetaMap U_A z.snd) := by
  simp only [ContinuousLinearMap.comp_apply, starProjection_prodSubmodule,
    orthogonal_prodSubmodule, Submodule.sinThetaMap_apply]; rfl
private theorem wedin_block_residual_apply (z : DilationSpace 𝕜 m n) :
    (((Matrix.toEuclideanLin A).hermitianDilation.toContinuousLinearMap -
        (Matrix.toEuclideanLin B).hermitianDilation.toContinuousLinearMap) ∘L
        (prodSubmodule V_B U_B).starProjection) z =
      WithLp.toLp 2
        ((Matrix.toEuclideanLin ((Aᴴ - Bᴴ) * orthProjMatrix U_B)).toContinuousLinearMap z.snd,
          (Matrix.toEuclideanLin ((A - B) * orthProjMatrix V_B)).toContinuousLinearMap z.fst) := by
  simp only [ContinuousLinearMap.comp_apply, sub_apply, LinearMap.coe_toContinuousLinearMap',
    starProjection_prodSubmodule, LinearMap.hermitianDilation_apply, toEuclideanLin_mul,
    toEuclideanLin_orthProjMatrix, map_sub, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  apply WithLp.ofLp_injective 2; ext <;> rfl

/-- **Wedin's `sin Θ` theorem (spectral operator norm).** If `(U_A, V_A)` and `(U_B, V_B)` are
singular subspace pairs for `A, B`, the singular values of `B` on `(U_B, V_B)` are at least
`α ≥ δ > 0`, and those of `A` on `(U_Aᗮ, V_Aᗮ)` are at most `α - δ`, then
`max (sinThetaOpDist U_B U_A) (sinThetaOpDist V_B V_A) ≤ max ‖R_left‖_op ‖R_right‖_op / δ`. -/
theorem wedin_sinTheta (hA_pair : IsSingularSubspacePair A U_A V_A)
    (hB_pair : IsSingularSubspacePair B U_B V_B) {α δ : ℝ} (hδ : 0 < δ) (hδα : δ ≤ α)
    (hB_right : ∀ v ∈ V_B, α * ‖v‖ ≤ ‖Matrix.toEuclideanLin B v‖)
    (hB_left : ∀ u ∈ U_B, α * ‖u‖ ≤ ‖Matrix.toEuclideanLin Bᴴ u‖)
    (hA_upper : ∀ v ∈ V_Aᗮ, ‖Matrix.toEuclideanLin A v‖ ≤ (α - δ) * ‖v‖) :
    max (sinThetaOpDist U_B U_A) (sinThetaOpDist V_B V_A) ≤
      max (spectralOpNorm ((Aᴴ - Bᴴ) * orthProjMatrix U_B))
        (spectralOpNorm ((A - B) * orthProjMatrix V_B)) / δ := by
  have h := wedin_dilation_unitarilyInvariant_bound (opNorm 𝕜 _ _) hA_pair hB_pair hδα hB_right
    hB_left hA_upper
  simp only [opNorm_apply, LinearMap.toContinuousLinearMap_coe] at h
  rw [norm_diag_CLM_eq_max wedin_block_sinTheta_apply] at h
  have hR := norm_antidiag_CLM_le_max (wedin_block_residual_apply (A := A) (B := B)
    (U_B := U_B) (V_B := V_B))
  refine (le_div_iff₀' hδ).mpr ?_
  rw [max_comm (sinThetaOpDist U_B U_A), sinThetaOpDist_eq_norm_sinThetaMap,
    sinThetaOpDist_eq_norm_sinThetaMap, spectralOpNorm_eq_opNorm_toEuclideanLin,
    spectralOpNorm_eq_opNorm_toEuclideanLin]
  exact h.trans hR
private theorem lower_bound_conjTranspose_of_finrank_eq (hB : IsSingularSubspacePair B U V)
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 V) {α : ℝ} (hα : 0 < α)
    (hB_right : ∀ v ∈ V, α * ‖v‖ ≤ ‖Matrix.toEuclideanLin B v‖) :
    ∀ u ∈ U, α * ‖u‖ ≤ ‖Matrix.toEuclideanLin Bᴴ u‖ := by
  let f : V →ₗ[𝕜] U :=
    LinearMap.codRestrict U ((Matrix.toEuclideanLin B).domRestrict V) fun v ↦ hB.1 v.val v.property
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun v hv ↦ by
    have hv' : Matrix.toEuclideanLin B v.val = 0 := congrArg Subtype.val hv
    have h0 := hB_right v.val v.property; rw [hv', norm_zero] at h0
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
  intro u hu
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).mp hinj
    ⟨u, hu⟩
  have hBv : Matrix.toEuclideanLin B v.val = u := congrArg Subtype.val hv
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0, mul_zero]; exact norm_nonneg _
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
    have h1 : α * ‖v.val‖ ≤ ‖u‖ := hBv ▸ hB_right v.val v.property
    have h2 : ‖u‖ ^ 2 ≤ ‖v.val‖ * ‖Matrix.toEuclideanLin Bᴴ u‖ :=
      calc ‖u‖ ^ 2 = RCLike.re ⟪Matrix.toEuclideanLin B v.val, u⟫_𝕜 := by
            rw [hBv, inner_self_eq_norm_sq]
        _ = RCLike.re ⟪v.val, Matrix.toEuclideanLin Bᴴ u⟫_𝕜 := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        _ ≤ ‖v.val‖ * ‖Matrix.toEuclideanLin Bᴴ u‖ :=
            (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hvn : 0 < ‖v.val‖ := by
      by_contra hle; have h0 : ‖v.val‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0, zero_mul] at h2; nlinarith
    nlinarith [norm_nonneg (Matrix.toEuclideanLin Bᴴ u)]
/-- **Wedin's `sin Θ` theorem for equal-dimensional singular subspaces.** -/
theorem wedin_sinTheta_of_finrank_eq (hA_pair : IsSingularSubspacePair A U_A V_A)
    (hB_pair : IsSingularSubspacePair B U_B V_B)
    (hdim : Module.finrank 𝕜 U_B = Module.finrank 𝕜 V_B) {α δ : ℝ} (hδ : 0 < δ) (hδα : δ ≤ α)
    (hB_right : ∀ v ∈ V_B, α * ‖v‖ ≤ ‖Matrix.toEuclideanLin B v‖)
    (hA_upper : ∀ v ∈ V_Aᗮ, ‖Matrix.toEuclideanLin A v‖ ≤ (α - δ) * ‖v‖) :
    max (sinThetaOpDist U_B U_A) (sinThetaOpDist V_B V_A) ≤
      max (spectralOpNorm ((Aᴴ - Bᴴ) * orthProjMatrix U_B))
        (spectralOpNorm ((A - B) * orthProjMatrix V_B)) / δ :=
  wedin_sinTheta hA_pair hB_pair hδ hδα hB_right
    (lower_bound_conjTranspose_of_finrank_eq hB_pair hdim (lt_of_lt_of_le hδ hδα) hB_right)
    hA_upper
/-- **Wedin's `sin Θ` theorem (reversed gap direction).** -/
theorem wedin_sinTheta_swap (hA_pair : IsSingularSubspacePair A U_A V_A)
    (hB_pair : IsSingularSubspacePair B U_B V_B) {α δ : ℝ} (hδ : 0 < δ) (hδα : δ ≤ α)
    (hA_right : ∀ v ∈ V_A, α * ‖v‖ ≤ ‖Matrix.toEuclideanLin A v‖)
    (hA_left : ∀ u ∈ U_A, α * ‖u‖ ≤ ‖Matrix.toEuclideanLin Aᴴ u‖)
    (hB_upper : ∀ v ∈ V_Bᗮ, ‖Matrix.toEuclideanLin B v‖ ≤ (α - δ) * ‖v‖) :
    max (sinThetaOpDist U_A U_B) (sinThetaOpDist V_A V_B) ≤
      max (spectralOpNorm ((Bᴴ - Aᴴ) * orthProjMatrix U_A))
        (spectralOpNorm ((B - A) * orthProjMatrix V_A)) / δ :=
  wedin_sinTheta hB_pair hA_pair hδ hδα hA_right hA_left hB_upper
private theorem spectralOpNorm_orthProjMatrix_le_one (W : Submodule 𝕜 (ESp 𝕜 n)) :
    spectralOpNorm (orthProjMatrix W) ≤ 1 := by
  rw [spectralOpNorm_eq_opNorm_toEuclideanLin, toEuclideanLin_orthProjMatrix,
    LinearMap.toContinuousLinearMap_coe]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using Submodule.norm_starProjection_apply_le W x
/-- **Wedin's `sin Θ` perturbation corollary (`B = A + E`).** -/
theorem wedin_sinTheta_perturbation (hA_pair : IsSingularSubspacePair A U_A V_A)
    (hB_pair : IsSingularSubspacePair (A + E) U_B V_B) {α δ : ℝ} (hδ : 0 < δ) (hδα : δ ≤ α)
    (hB_right : ∀ v ∈ V_B, α * ‖v‖ ≤ ‖Matrix.toEuclideanLin (A + E) v‖)
    (hB_left : ∀ u ∈ U_B, α * ‖u‖ ≤ ‖Matrix.toEuclideanLin (A + E)ᴴ u‖)
    (hA_upper : ∀ v ∈ V_Aᗮ, ‖Matrix.toEuclideanLin A v‖ ≤ (α - δ) * ‖v‖) :
    max (sinThetaOpDist U_B U_A) (sinThetaOpDist V_B V_A) ≤ spectralOpNorm E / δ := by
  have hmul : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) 𝕜) (W : Submodule 𝕜 (ESp 𝕜 q)),
      spectralOpNorm (M * orthProjMatrix W) ≤ spectralOpNorm M := fun M W ↦
    (spectralOpNorm_mul_le _ _).trans <| by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (spectralOpNorm_orthProjMatrix_le_one W) (spectralOpNorm_nonneg M)
  refine (wedin_sinTheta hA_pair hB_pair hδ hδα hB_right hB_left hA_upper).trans
    (div_le_div_of_nonneg_right (max_le ?_ ?_) hδ.le)
  · rw [Matrix.conjTranspose_add, sub_add_cancel_left, Matrix.neg_mul, spectralOpNorm_neg]
    exact (hmul Eᴴ U_B).trans_eq (spectralOpNorm_conjTranspose E)
  · rw [sub_add_cancel_left, Matrix.neg_mul, spectralOpNorm_neg]; exact hmul E V_B
private theorem wedin_frobenius_of_dilation_bound {δ : ℝ} (hδ : 0 < δ)
    (hle : δ * frobenius 𝕜 (DilationSpace 𝕜 m n) (DilationSpace 𝕜 m n)
          (((prodSubmodule V_A U_A)ᗮ.starProjection ∘L
            (prodSubmodule V_B U_B).starProjection : _ →L[𝕜] _) : _ →ₗ[𝕜] _) ≤
        frobenius 𝕜 (DilationSpace 𝕜 m n) (DilationSpace 𝕜 m n)
          ((((Matrix.toEuclideanLin A).hermitianDilation.toContinuousLinearMap -
            (Matrix.toEuclideanLin B).hermitianDilation.toContinuousLinearMap) ∘L
            (prodSubmodule V_B U_B).starProjection : _ →L[𝕜] _) : _ →ₗ[𝕜] _)) :
    open scoped Matrix.Norms.Frobenius in
    sinThetaFrobDist U_B U_A ^ 2 + sinThetaFrobDist V_B V_A ^ 2 ≤
      (‖(Aᴴ - Bᴴ) * orthProjMatrix U_B‖ ^ 2 + ‖(A - B) * orthProjMatrix V_B‖ ^ 2) / δ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hsq := pow_le_pow_left₀ (mul_nonneg hδ.le (apply_nonneg _ _)) hle 2
  rw [mul_pow, sq_frobenius_diag_CLM wedin_block_sinTheta_apply,
    sq_frobenius_antidiag_CLM (wedin_block_residual_apply (A := A) (B := B)
      (U_B := U_B) (V_B := V_B)), coe_toContinuousLinearMap, coe_toContinuousLinearMap,
    ← frobenius_toEuclideanLin, ← frobenius_toEuclideanLin, ← Submodule.sinThetaFrobenius_def,
    ← Submodule.sinThetaFrobenius_def, ← sinThetaFrobDist_eq_sinThetaFrobenius,
    ← sinThetaFrobDist_eq_sinThetaFrobenius] at hsq
  rw [le_div_iff₀ (pow_pos hδ 2)]; linarith
open scoped Matrix.Norms.Frobenius in
/-- **Wedin's Frobenius `sin Θ` theorem (one-sided singular-value bounds).** -/
theorem wedin_sinTheta_frobenius_of_bounds (hA_pair : IsSingularSubspacePair A U_A V_A)
    (hB_pair : IsSingularSubspacePair B U_B V_B) {α δ : ℝ} (hδ : 0 < δ) (hδα : δ ≤ α)
    (hB_right : ∀ v ∈ V_B, α * ‖v‖ ≤ ‖Matrix.toEuclideanLin B v‖)
    (hB_left : ∀ u ∈ U_B, α * ‖u‖ ≤ ‖Matrix.toEuclideanLin Bᴴ u‖)
    (hA_upper : ∀ v ∈ V_Aᗮ, ‖Matrix.toEuclideanLin A v‖ ≤ (α - δ) * ‖v‖) :
    sinThetaFrobDist U_B U_A ^ 2 + sinThetaFrobDist V_B V_A ^ 2 ≤
      (‖(Aᴴ - Bᴴ) * orthProjMatrix U_B‖ ^ 2 + ‖(A - B) * orthProjMatrix V_B‖ ^ 2) / δ ^ 2 :=
  wedin_frobenius_of_dilation_bound hδ <|
    wedin_dilation_unitarilyInvariant_bound (frobenius 𝕜 _ _) hA_pair hB_pair hδα hB_right
      hB_left hA_upper

/-! #### General two-sided Frobenius Wedin bound via reduced Hermitian extensions -/

private theorem mul_frobenius_le_frobenius_sylvester_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {A B : E →L[𝕜] E}
    (hA : (A : E →ₗ[𝕜] E).IsSymmetric) (hB : (B : E →ₗ[𝕜] E).IsSymmetric)
    {S T : Submodule 𝕜 E} (hS : ∀ x ∈ S, A x ∈ S) (hT : ∀ y ∈ T, B y ∈ T) {δ : ℝ}
    (hsep : Module.End.PointSpectraSeparated (A : E →ₗ[𝕜] E) S (B : E →ₗ[𝕜] E) T δ)
    {X : E →L[𝕜] E} (hXS : ∀ y, X y ∈ S) (hXT : ∀ y ∈ Tᗮ, X y = 0) :
    δ * frobenius 𝕜 E E (X : E →ₗ[𝕜] E) ≤
      frobenius 𝕜 E E ((A.sylvester B X : _ →L[𝕜] _) : _ →ₗ[𝕜] _) := by
  rcases lt_or_ge δ 0 with hδ | hδ
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ.le (apply_nonneg _ _)).trans (apply_nonneg _ _)
  set r := ‖A‖ + ‖B‖ + δ
  have hsyl : (A.reducedExtension S r).sylvester (B.reducedExtension T (-r)) X =
      A.sylvester B X := by
    have hBT : ∀ y ∈ Tᗮ, B y ∈ Tᗮ := fun _ hy ↦
      hB.orthogonalComplement_mem_invtSubmodule (p := T) (fun z hz ↦ hT z hz) hy
    ext y
    have hy : X (B y) = X (B (T.starProjection y)) := by
      conv_lhs => rw [← T.starProjection_add_starProjection_orthogonal y]
      rw [map_add, map_add, hXT _ (hBT _ (Tᗮ.starProjection_apply_mem y)), add_zero]
    simp only [ContinuousLinearMap.sylvester_apply, sub_apply, ContinuousLinearMap.comp_apply,
      A.reducedExtension_apply_of_mem S r (hXS _), B.reducedExtension_apply, map_add, map_smul,
      hXT _ (Tᗮ.starProjection_apply_mem y), smul_zero, add_zero, hy]
  have hsep' : Module.End.PointSpectraSeparated (A.reducedExtension S r : E →ₗ[𝕜] E) ⊤
      (B.reducedExtension T (-r) : E →ₗ[𝕜] E) ⊤ δ :=
    Module.End.pointSpectraSeparated_iff.mpr fun μ hμ ν hν ↦ by
      have hA0 := norm_nonneg A; have hB0 := norm_nonneg B
      rcases A.restrictedPointSpectrum_reducedExtension_subset hS r hμ with rfl | hμ <;>
        rcases B.restrictedPointSpectrum_reducedExtension_subset hT (-r) hν with rfl | hν
      · exact le_abs.mpr (Or.inl (by linarith))
      · have := (abs_le.mp (ContinuousLinearMap.abs_le_norm_of_mem_restrictedPointSpectrum hν)).2
        exact le_abs.mpr (Or.inl (by linarith))
      · have := (abs_le.mp (ContinuousLinearMap.abs_le_norm_of_mem_restrictedPointSpectrum hμ)).1
        exact le_abs.mpr (Or.inl (by linarith))
      · exact hsep.le_abs_sub hμ hν
  simpa only [hsyl] using ContinuousLinearMap.mul_frobenius_le_frobenius_sylvester_apply
    (A.isSymmetric_reducedExtension hA hS r) (B.isSymmetric_reducedExtension hB hT (-r)) hsep' X

private theorem hermitianDilation_eigen_coords {z : DilationSpace 𝕜 m n} {μ : ℝ}
    (hz : (Matrix.toEuclideanLin A).hermitianDilation z = (μ : 𝕜) • z) :
    Matrix.toEuclideanLin Aᴴ z.snd = (μ : 𝕜) • z.fst ∧
      Matrix.toEuclideanLin A z.fst = (μ : 𝕜) • z.snd := by
  have h1 := congrArg (fun w : DilationSpace 𝕜 m n ↦ w.fst) hz
  have h2 := congrArg (fun w : DilationSpace 𝕜 m n ↦ w.snd) hz
  rw [LinearMap.hermitianDilation_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h1
  rw [LinearMap.hermitianDilation_apply] at h2; exact ⟨h1, h2⟩

private theorem wedin_dilation_pointSpectraSeparated {α β δ : ℝ} (hδα : δ ≤ α)
    (hB_right : ∀ μ ∈ Module.End.restrictedPointSpectrum (Matrix.toEuclideanLin (Bᴴ * B)) V_B,
      Real.sqrt μ ∈ Set.Icc α β)
    (hB_left : ∀ μ ∈ Module.End.restrictedPointSpectrum (Matrix.toEuclideanLin (B * Bᴴ)) U_B,
      Real.sqrt μ ∈ Set.Icc α β)
    (hA_out : ∀ μ ∈ Module.End.restrictedPointSpectrum (Matrix.toEuclideanLin (Aᴴ * A)) V_Aᗮ,
      Real.sqrt μ ∉ Set.Ioo (α - δ) (β + δ)) :
    Module.End.PointSpectraSeparated (Matrix.toEuclideanLin A).hermitianDilation
      (prodSubmodule V_A U_A)ᗮ (Matrix.toEuclideanLin B).hermitianDilation
      (prodSubmodule V_B U_B) δ := by
  rw [Module.End.pointSpectraSeparated_iff]; intro μ hμ ν hν
  obtain ⟨zA, hzA_mem, hzA_ne, hzA_eq⟩ := Module.End.mem_restrictedPointSpectrum_iff.mp hμ
  obtain ⟨zB, hzB_mem, hzB_ne, hzB_eq⟩ := Module.End.mem_restrictedPointSpectrum_iff.mp hν
  have hν_abs : α ≤ |ν| ∧ |ν| ≤ β := by
    obtain ⟨hfst, hsnd⟩ := hermitianDilation_eigen_coords hzB_eq
    by_cases h1 : zB.fst ≠ 0
    · have hmem : ν ^ 2 ∈ Module.End.restrictedPointSpectrum
          (Matrix.toEuclideanLin (Bᴴ * B)) V_B :=
        Module.End.mem_restrictedPointSpectrum hzB_mem.1 h1 <| by
          rw [toEuclideanLin_mul, LinearMap.comp_apply, hsnd, map_smul, hfst, smul_smul, sq]
          norm_cast
      simpa only [Real.sqrt_sq_eq_abs, Set.mem_Icc] using hB_right (ν ^ 2) hmem
    · push Not at h1
      have h2 : zB.snd ≠ 0 := fun h2 ↦ hzB_ne (WithLp.ofLp_injective 2 (Prod.ext h1 h2))
      have hmem : ν ^ 2 ∈ Module.End.restrictedPointSpectrum
          (Matrix.toEuclideanLin (B * Bᴴ)) U_B :=
        Module.End.mem_restrictedPointSpectrum hzB_mem.2 h2 <| by
          rw [toEuclideanLin_mul, LinearMap.comp_apply, hfst, map_smul, hsnd, smul_smul, sq]
          norm_cast
      simpa only [Real.sqrt_sq_eq_abs, Set.mem_Icc] using hB_left (ν ^ 2) hmem
  have hμ_out : |μ| ∉ Set.Ioo (α - δ) (β + δ) := by
    by_cases hμ0 : μ = 0
    · subst hμ0; simp only [abs_zero, Set.mem_Ioo, not_and_or, not_lt]; left; linarith
    · rw [orthogonal_prodSubmodule] at hzA_mem
      obtain ⟨hfst, hsnd⟩ := hermitianDilation_eigen_coords hzA_eq
      have h1 : zA.fst ≠ 0 := fun h1 ↦ by
        rw [h1, map_zero] at hsnd; have hμc : (μ : 𝕜) ≠ 0 := by exact_mod_cast hμ0
        exact hzA_ne (WithLp.ofLp_injective 2
          (Prod.ext h1 ((smul_eq_zero.mp hsnd.symm).resolve_left hμc)))
      have hmem : μ ^ 2 ∈ Module.End.restrictedPointSpectrum
          (Matrix.toEuclideanLin (Aᴴ * A)) V_Aᗮ :=
        Module.End.mem_restrictedPointSpectrum hzA_mem.1 h1 <| by
          rw [toEuclideanLin_mul, LinearMap.comp_apply, hsnd, map_smul, hfst, smul_smul, sq]
          norm_cast
      simpa only [Real.sqrt_sq_eq_abs] using hA_out (μ ^ 2) hmem
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hμ_out
  rcases le_or_gt 0 μ with hμ_s | hμ_s <;> rcases le_or_gt 0 ν with hν_s | hν_s <;>
    simp only [abs_of_nonneg, abs_of_neg, hμ_s, hν_s] at hμ_out hν_abs
  · rcases hμ_out with h | h
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl (by linarith))
  · exact le_abs.mpr (Or.inl (by linarith))
  · exact le_abs.mpr (Or.inr (by linarith))
  · rcases hμ_out with h | h
    · exact le_abs.mpr (Or.inl (by linarith))
    · exact le_abs.mpr (Or.inr (by linarith))

open scoped Matrix.Norms.Frobenius in
/-- **Wedin's general two-sided Frobenius `sin Θ` theorem.** If the singular values of `B` on
`(U_B, V_B)` lie in `[α, β]` (`α ≥ δ > 0`) and those of `A` on `V_Aᗮ` lie outside `(α - δ, β + δ)`,
then `sinThetaFrobDist U_B U_A ^ 2 + sinThetaFrobDist V_B V_A ^ 2 ≤ (‖R_L‖² + ‖R_R‖²) / δ²`. -/
theorem wedin_sinTheta_frobenius (hA_pair : IsSingularSubspacePair A U_A V_A)
    (hB_pair : IsSingularSubspacePair B U_B V_B) {α β δ : ℝ} (hδ : 0 < δ) (hδα : δ ≤ α)
    (hB_right : ∀ μ ∈ Module.End.restrictedPointSpectrum (Matrix.toEuclideanLin (Bᴴ * B)) V_B,
      Real.sqrt μ ∈ Set.Icc α β)
    (hB_left : ∀ μ ∈ Module.End.restrictedPointSpectrum (Matrix.toEuclideanLin (B * Bᴴ)) U_B,
      Real.sqrt μ ∈ Set.Icc α β)
    (hA_out : ∀ μ ∈ Module.End.restrictedPointSpectrum (Matrix.toEuclideanLin (Aᴴ * A)) V_Aᗮ,
      Real.sqrt μ ∉ Set.Ioo (α - δ) (β + δ)) :
    sinThetaFrobDist U_B U_A ^ 2 + sinThetaFrobDist V_B V_A ^ 2 ≤
      (‖(Aᴴ - Bᴴ) * orthProjMatrix U_B‖ ^ 2 + ‖(A - B) * orthProjMatrix V_B‖ ^ 2) / δ ^ 2 := by
  let H_A := (Matrix.toEuclideanLin A).hermitianDilation.toContinuousLinearMap
  let H_B := (Matrix.toEuclideanLin B).hermitianDilation.toContinuousLinearMap
  let W_A := prodSubmodule V_A U_A; let W_B := prodSubmodule V_B U_B
  have hWA : ∀ z ∈ W_Aᗮ, H_A z ∈ W_Aᗮ := by
    rw [orthogonal_prodSubmodule]
    exact hermitianDilation_mem_prodSubmodule (isSingularSubspacePair_orthogonal hA_pair)
  have hfrob := mul_frobenius_le_frobenius_sylvester_of_mem (A := H_A) (B := H_B)
    (X := W_Aᗮ.starProjection ∘L W_B.starProjection)
    (Matrix.toEuclideanLin A).isSymmetric_hermitianDilation
    (Matrix.toEuclideanLin B).isSymmetric_hermitianDilation hWA
    (hermitianDilation_mem_prodSubmodule hB_pair)
    (wedin_dilation_pointSpectraSeparated hδα hB_right hB_left hA_out)
    (fun _ ↦ W_Aᗮ.starProjection_apply_mem _)
    (fun z hz ↦ by
      simp only [ContinuousLinearMap.comp_apply,
        (Submodule.starProjection_apply_eq_zero_iff W_B).mpr hz, map_zero])
  refine wedin_frobenius_of_dilation_bound hδ (hfrob.trans ?_)
  rw [wedin_dilation_sylvester_eq hA_pair hB_pair]
  exact (frobenius 𝕜 (DilationSpace 𝕜 m n) (DilationSpace 𝕜 m n)).map_starProjection_comp_le W_Aᗮ _

end Wedin

/-! ### Section 5: Concrete non-vacuity and sharpness witnesses -/

/-- Exact `sin Θ` computation for two lines in `ℝ²` separated by angle `π / 4`: both the spectral
and Frobenius `sin Θ` distances equal `√2 / 2`. -/
theorem sinTheta_angle_witness :
    let Q_U : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let Q_V : Matrix (Fin 2) (Fin 1) ℝ := !![1 / √2; 1 / √2]
    let U := LinearMap.range (Matrix.toEuclideanLin Q_U)
    let V := LinearMap.range (Matrix.toEuclideanLin Q_V)
    sinThetaOpDist U V = √2 / 2 ∧ sinThetaFrobDist U V = √2 / 2 := by
  intro Q_U Q_V U V
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by rw [← mul_inv, h2]; norm_num
  have hU : Q_Uᴴ * Q_U = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Q_U, Matrix.mul_apply, Fin.sum_univ_two]
  have hV : Q_Vᴴ * Q_V = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Q_V, Matrix.mul_apply, Fin.sum_univ_two, hinv]; norm_num
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), -1 / 2; 0, 0]
  have hM : Q_U * Q_Uᴴ * (1 - Q_V * Q_Vᴴ) = M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q_U, Q_V, M, Matrix.vecHead, Function.swap, Matrix.mul_apply, Fin.sum_univ_two,
        hinv] <;>
      norm_num
  have hFrob : sinThetaFrobDist U V = √2 / 2 := by
    rw [sinThetaFrobDist_range_of_orthonormalCols hU hV, hM, frobenius_toEuclideanLin,
      frobenius_apply (EuclideanSpace.basisFun (Fin 2) ℝ)]
    have hsum : ∑ i : Fin 2, ‖Matrix.toEuclideanLin M (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2 =
        1 / 2 := by
      simp [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, M, Matrix.toEuclideanLin,
        Matrix.mulVec, dotProduct]; norm_num
    rw [hsum, show (1 / 2 : ℝ) = (√2 / 2) ^ 2 by nlinarith [h2], Real.sqrt_sq (by positivity)]
  have hOp : sinThetaOpDist U V = √2 / 2 := by
    refine le_antisymm ((sinThetaOpDist_le_sinThetaFrobDist U V).trans hFrob.le) ?_
    rw [sinThetaOpDist_range_of_orthonormalCols hU hV, hM]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hle := norm_toEuclideanLin_le_spectralOpNorm_mul M x
    have hx : ‖x‖ = √2 := by
      have : ‖x‖ ^ 2 = √2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_two]; nlinarith [h2]
      nlinarith [norm_nonneg x, Real.sqrt_nonneg 2]
    have hAx : ‖Matrix.toEuclideanLin M x‖ = 1 := by
      have : ‖Matrix.toEuclideanLin M x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [M, x, Matrix.toEuclideanLin, Fin.sum_univ_two]
        norm_num
      nlinarith [norm_nonneg (Matrix.toEuclideanLin M x)]
    rw [hx, hAx] at hle; nlinarith [Real.sqrt_nonneg 2, h2]
  exact ⟨hOp, hFrob⟩

/-- Joint-satisfiability and sharpness witness for `davis_kahan_sinTheta`: on `A = diag(5, 0)` with
nonzero symmetric perturbation `E = !![-9/5, 12/5; 12/5, 9/5]` (`spectralOpNorm E = 3`, gap
`δ = 5`), equality `sinThetaOpDist U V = 3 / 5 = spectralOpNorm E / 5` is achieved. -/
theorem davis_kahan_sharp_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![5, 0; 0, 0]
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![-9 / 5, 12 / 5; 12 / 5, 9 / 5]
    let Q_U : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let Q_V : Matrix (Fin 2) (Fin 1) ℝ := !![4 / 5; 3 / 5]
    let U := LinearMap.range (Matrix.toEuclideanLin Q_U)
    let V := LinearMap.range (Matrix.toEuclideanLin Q_V)
    A.IsHermitian ∧ E.IsHermitian ∧ E ≠ 0 ∧
      (∀ x ∈ U, Matrix.toEuclideanLin A x ∈ U) ∧ (∀ x ∈ V, Matrix.toEuclideanLin (A + E) x ∈ V) ∧
      Module.End.PointSpectrumIn (Matrix.toEuclideanLin A) U (Set.Icc 5 5) ∧
      Module.End.PointSpectrumIn (Matrix.toEuclideanLin (A + E)) Vᗮ (Set.Ioo (5 - 5) (5 + 5))ᶜ ∧
      spectralOpNorm E = 3 ∧ sinThetaOpDist U V = 3 / 5 ∧
      sinThetaOpDist U V ≤ spectralOpNorm E / 5 := by
  intro A E Q_U Q_V U V
  have hQU : Q_Uᴴ * Q_U = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Q_U, Matrix.mul_apply, Fin.sum_univ_two]
  have hQV : Q_Vᴴ * Q_V = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Q_V, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hA_eq : A = (5 : ℝ) • orthProjMatrix U := by
    rw [orthProjMatrix_eq_mul_conjTranspose hQU rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Q_U, Matrix.vecHead, Function.swap]
  have hB_eq : A + E = (5 : ℝ) • orthProjMatrix V := by
    rw [orthProjMatrix_eq_mul_conjTranspose hQV rfl]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, E, Q_V, Matrix.vecHead, Function.swap] <;> norm_num
  have hA : A.IsHermitian := by
    rw [hA_eq, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      orthProjMatrix_conjTranspose]
  have hE : E.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  have hE_ne : E ≠ 0 := fun h ↦ by have := congrFun (congrFun h 0) 1; simp [E] at this
  have hU_inv : ∀ x ∈ U, Matrix.toEuclideanLin A x ∈ U := fun x _ ↦ by
    rw [hA_eq, map_smul, toEuclideanLin_orthProjMatrix]
    exact U.smul_mem 5 (U.starProjection_apply_mem x)
  have hV_inv : ∀ x ∈ V, Matrix.toEuclideanLin (A + E) x ∈ V := fun x _ ↦ by
    rw [hB_eq, map_smul, toEuclideanLin_orthProjMatrix]
    exact V.smul_mem 5 (V.starProjection_apply_mem x)
  have hU_in : Module.End.PointSpectrumIn (Matrix.toEuclideanLin A) U (Set.Icc 5 5) :=
    Module.End.pointSpectrumIn_iff.mpr fun x hx hx0 μ hμ ↦ by
      rw [hA_eq, map_smul, toEuclideanLin_orthProjMatrix, LinearMap.smul_apply] at hμ
      have h5 : (5 : ℝ) • x = μ • x := by
        simpa [Submodule.starProjection_eq_self_iff.mpr hx] using hμ
      have hμ5 : μ = 5 := by
        by_contra hne; exact hx0 ((smul_eq_zero.mp (by rw [sub_smul, h5, sub_self] :
          (μ - 5) • x = 0)).resolve_left (sub_ne_zero.mpr hne))
      simp [hμ5]
  have hV_out : Module.End.PointSpectrumIn (Matrix.toEuclideanLin (A + E)) Vᗮ
      (Set.Ioo (5 - 5) (5 + 5))ᶜ :=
    Module.End.pointSpectrumIn_iff.mpr fun x hx hx0 μ hμ ↦ by
      rw [hB_eq, map_smul, toEuclideanLin_orthProjMatrix, LinearMap.smul_apply] at hμ
      have h0 : μ • x = 0 := by
        simpa [(Submodule.starProjection_apply_eq_zero_iff V).mpr hx] using hμ.symm
      simp [(smul_eq_zero.mp h0).resolve_right hx0]
  have hE_norm : spectralOpNorm E = 3 := by
    have hE2 : ∀ x : EuclideanSpace ℝ (Fin 2), ‖Matrix.toEuclideanLin E x‖ = 3 * ‖x‖ := fun x ↦ by
      have : ‖Matrix.toEuclideanLin E x‖ ^ 2 = (3 * ‖x‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [E, Matrix.toEuclideanLin, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail, sq_abs]
        ring
      nlinarith [norm_nonneg (Matrix.toEuclideanLin E x), norm_nonneg x]
    rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ by
      simpa [LinearMap.coe_toContinuousLinearMap'] using (hE2 x).le) ?_
    let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
    have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
    simpa only [LinearMap.coe_toContinuousLinearMap', hE2 e0, he0, mul_one] using
      ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin E).toContinuousLinearMap e0
  have hdk := davis_kahan_sinTheta hA hE hU_inv hV_inv (by norm_num : (0 : ℝ) < 5) hU_in hV_out
  have hsin : sinThetaOpDist U V = 3 / 5 := by
    refine le_antisymm (by rwa [hE_norm] at hdk) ?_
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![(9 / 25 : ℝ), -12 / 25; 0, 0]
    have hM : Q_U * Q_Uᴴ * (1 - Q_V * Q_Vᴴ) = M := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q_U, Q_V, M, Matrix.vecHead, Function.swap, Matrix.mul_apply,
          Fin.sum_univ_two] <;>
        norm_num
    rw [sinThetaOpDist_range_of_orthonormalCols hQU hQV, hM]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, -4 / 5]
    have hle := norm_toEuclideanLin_le_spectralOpNorm_mul M x
    have hx : ‖x‖ = 1 := by
      have : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg x]
    have hMx : ‖Matrix.toEuclideanLin M x‖ = 3 / 5 := by
      have : ‖Matrix.toEuclideanLin M x‖ ^ 2 = (3 / 5) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [M, x, Matrix.toEuclideanLin, Fin.sum_univ_two]
        norm_num
      nlinarith [norm_nonneg (Matrix.toEuclideanLin M x)]
    rwa [hx, hMx, mul_one] at hle
  exact ⟨hA, hE, hE_ne, hU_inv, hV_inv, hU_in, hV_out, hE_norm, hsin, hdk⟩

/-- Joint-satisfiability witness for `wedin_sinTheta` on a rectangular `3 × 2` real matrix with
nonzero perturbation `E` and gap `α = 5, δ = 4`. -/
theorem wedin_rect_witness :
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![5, 0; 0, 1; 0, 0]
    let E : Matrix (Fin 3) (Fin 2) ℝ := !![-1, 0; 0, 0; 3, 0]
    let Q_UA : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
    let Q_VA : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let Q_UB : Matrix (Fin 3) (Fin 1) ℝ := !![4 / 5; 0; 3 / 5]
    let U_A := LinearMap.range (Matrix.toEuclideanLin Q_UA)
    let V_A := LinearMap.range (Matrix.toEuclideanLin Q_VA)
    let U_B := LinearMap.range (Matrix.toEuclideanLin Q_UB)
    let V_B := V_A
    E ≠ 0 ∧ IsSingularSubspacePair A U_A V_A ∧ IsSingularSubspacePair (A + E) U_B V_B ∧
      (∀ v ∈ V_B, 5 * ‖v‖ ≤ ‖Matrix.toEuclideanLin (A + E) v‖) ∧
      (∀ u ∈ U_B, 5 * ‖u‖ ≤ ‖Matrix.toEuclideanLin (A + E)ᴴ u‖) ∧
      (∀ v ∈ V_Aᗮ, ‖Matrix.toEuclideanLin A v‖ ≤ (5 - 4) * ‖v‖) ∧
      max (sinThetaOpDist U_B U_A) (sinThetaOpDist V_B V_A) ≤ spectralOpNorm E / 4 := by
  intro A E Q_UA Q_VA Q_UB U_A V_A U_B V_B
  have hE_ne : E ≠ 0 := fun h ↦ by have := congrFun (congrFun h 2) 0; simp [E] at this
  have hA_pair : IsSingularSubspacePair A U_A V_A :=
    ⟨by rintro _ ⟨y, rfl⟩; refine ⟨(5 : ℝ) • y, ?_⟩
        ext i; fin_cases i <;> simp [A, Q_UA, Q_VA, Matrix.toEuclideanLin]; ring,
     by rintro _ ⟨y, rfl⟩; refine ⟨(5 : ℝ) • y, ?_⟩
        ext i; fin_cases i <;>
          simp [A, Q_UA, Q_VA, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three]⟩
  have hB_r : ∀ y, Matrix.toEuclideanLin (A + E) (Matrix.toEuclideanLin Q_VA y) =
      (5 : ℝ) • Matrix.toEuclideanLin Q_UB y := fun y ↦ by
    ext i; fin_cases i <;> simp [A, E, Q_VA, Q_UB, Matrix.toEuclideanLin] <;> ring
  have hB_l : ∀ y, Matrix.toEuclideanLin (A + E)ᴴ (Matrix.toEuclideanLin Q_UB y) =
      (5 : ℝ) • Matrix.toEuclideanLin Q_VA y := fun y ↦ by
    ext i; fin_cases i <;>
      simp [A, E, Q_VA, Q_UB, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    ring
  have hB_pair : IsSingularSubspacePair (A + E) U_B V_B :=
    ⟨by rintro _ ⟨y, rfl⟩; exact ⟨(5 : ℝ) • y, by rw [map_smul, hB_r]⟩,
     by rintro _ ⟨y, rfl⟩; exact ⟨(5 : ℝ) • y, by rw [map_smul, hB_l]⟩⟩
  have hnorm_eq : ∀ y, ‖Matrix.toEuclideanLin Q_UB y‖ = ‖Matrix.toEuclideanLin Q_VA y‖ := fun y ↦ by
    have : ‖Matrix.toEuclideanLin Q_UB y‖ ^ 2 = ‖Matrix.toEuclideanLin Q_VA y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Q_UB, Q_VA, Matrix.toEuclideanLin, Fin.sum_univ_two, Fin.sum_univ_three]; ring
    nlinarith [norm_nonneg (Matrix.toEuclideanLin Q_UB y),
      norm_nonneg (Matrix.toEuclideanLin Q_VA y)]
  have hB_right : ∀ v ∈ V_B, 5 * ‖v‖ ≤ ‖Matrix.toEuclideanLin (A + E) v‖ := by
    rintro _ ⟨y, rfl⟩; rw [hB_r, norm_smul, Real.norm_of_nonneg (by norm_num), hnorm_eq]
  have hB_left : ∀ u ∈ U_B, 5 * ‖u‖ ≤ ‖Matrix.toEuclideanLin (A + E)ᴴ u‖ := by
    rintro _ ⟨y, rfl⟩; rw [hB_l, norm_smul, Real.norm_of_nonneg (by norm_num), hnorm_eq]
  have hA_upper : ∀ v ∈ V_Aᗮ, ‖Matrix.toEuclideanLin A v‖ ≤ (5 - 4) * ‖v‖ := fun v hv ↦ by
    have hv0 : v.ofLp 0 = 0 := by
      have h := (Submodule.mem_orthogonal V_A v).mp hv
        (Matrix.toEuclideanLin Q_VA (WithLp.toLp 2 ![1])) ⟨WithLp.toLp 2 ![1], rfl⟩
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Q_VA,
        Matrix.toEuclideanLin, Matrix.mulVec] using h
    have : ‖Matrix.toEuclideanLin A v‖ ^ 2 = ((5 - 4) * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [A, Matrix.toEuclideanLin, Fin.sum_univ_two, Fin.sum_univ_three,
        Matrix.vecHead, Matrix.vecTail, hv0, sq_abs]; ring
    nlinarith [norm_nonneg (Matrix.toEuclideanLin A v), norm_nonneg v]
  exact ⟨hE_ne, hA_pair, hB_pair, hB_right, hB_left, hA_upper,
    wedin_sinTheta_perturbation hA_pair hB_pair (by norm_num) (by norm_num)
      hB_right hB_left hA_upper⟩

end Matrix.OrderedSVD
