/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.InnerProductSpace.RankOne

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Electrostatic Dipole Field Kernel and Axial Rotations

This module develops rank-one orthogonal projections along a vector and the electrostatic dipole
field kernel on a general real inner product space, together with its canonical Euclidean matrix
representations and bridges, three-dimensional Euclidean specialization, and axial rotations about
the third coordinate axis.

For a vector $x$ in a real inner product space $E$, the parallel and perpendicular orthogonal
projections are $P_\parallel(x) = \|x\|^{-2} (x \otimes x)$ and $P_\perp(x) = I - P_\parallel(x)$
(extended by $P_\parallel(0) = 0$ and $P_\perp(0) = I$). On `EuclideanSpace ℝ ι`, the canonical
matrix representations `Electromagnetism.projParallelMatrix` and `Electromagnetism.projPerpMatrix`
are defined via the `Matrix.toEuclideanCLM` equivalence, providing a unified projector formulation
for coordinate matrix kernels. The electrostatic dipole field kernel is
$$K(x) = -\frac{1}{4\pi \|x\|^3} \bigl(I - 3 P_\parallel(x)\bigr)
  = -\frac{1}{4\pi \|x\|^3} \bigl(P_\perp(x) - 2 P_\parallel(x)\bigr).$$
We prove its algebraic, symmetry, scaling, isometry-equivariance, operator-norm, smoothness,
Fréchet-derivative decay, and segment-Lipschitz theory on general real inner product spaces, as well
as the exact Frobenius norm $\sqrt{6} / (4\pi \|x\|^3)$ on $\mathbb{R}^3$, axial rotations
$R_z(\alpha)$ with chord-length and second-order linear-approximation bounds, and explicit
opposite-signed eigenvalue witnesses on $\mathbb{R}^3$.

## Main declarations

* Rank-one orthogonal projections: `Electromagnetism.projParallel`, `Electromagnetism.projPerp`,
  `Electromagnetism.projParallel_add_projPerp`, `Electromagnetism.inner_projParallel_projPerp`,
  `Electromagnetism.projParallel_idem`, `Electromagnetism.projPerp_idem`,
  `Electromagnetism.inner_projParallel_symm`, `Electromagnetism.inner_projPerp_symm`,
  `Electromagnetism.norm_sq_eq_projParallel_add_projPerp`, `Electromagnetism.projParallel_smul`,
  `Electromagnetism.projPerp_smul`, `Electromagnetism.projParallel_linearIsometryEquiv`,
  `Electromagnetism.projPerp_linearIsometryEquiv`, `Electromagnetism.norm_projParallel_le_one`,
  `Electromagnetism.norm_projPerp_le_one`.
* Euclidean matrix representations and CLM bridges: `Electromagnetism.projParallelMatrix`,
  `Electromagnetism.projPerpMatrix`, `Electromagnetism.toEuclideanCLM_projParallelMatrix`,
  `Electromagnetism.toEuclideanCLM_projPerpMatrix`, `Electromagnetism.projParallelMatrix_apply`,
  `Electromagnetism.projPerpMatrix_eq_one_sub`, `Electromagnetism.projParallelMatrix_mul_self`,
  `Electromagnetism.projPerpMatrix_mul_self`,
  `Electromagnetism.projParallelMatrix_mul_projPerpMatrix`,
  `Electromagnetism.projPerpMatrix_mul_projParallelMatrix`,
  `Electromagnetism.trace_projParallelMatrix`, `Electromagnetism.trace_projPerpMatrix`,
  `Electromagnetism.projParallelMatrix_orthogonalGroup`,
  `Electromagnetism.projPerpMatrix_orthogonalGroup`.
* Electrostatic dipole field kernel: `Electromagnetism.dipoleKernel`,
  `Electromagnetism.dipoleKernel_smul`, `Electromagnetism.dipoleKernel_smul_pos`,
  `Electromagnetism.dipoleKernel_eq_projPerp_sub_two_projParallel`,
  `Electromagnetism.dipoleKernel_linearIsometryEquiv`, `Electromagnetism.inner_dipoleKernel_symm`,
  `Electromagnetism.norm_dipoleKernel`, `Electromagnetism.norm_dipoleKernel_le`,
  `Electromagnetism.norm_dipoleKernel_le_sqrt_six`, `Electromagnetism.continuousAt_dipoleKernel`,
  `Electromagnetism.differentiableAt_dipoleKernel`, `Electromagnetism.contDiffAt_dipoleKernel`,
  `Electromagnetism.dipoleKernelDerivConst`, `Electromagnetism.dipoleKernelDerivConst_pos`,
  `Electromagnetism.norm_fderiv_dipoleKernel_le`,
  `Electromagnetism.norm_dipoleKernel_sub_le_of_segment`.
* 3D Euclidean specialization and axial rotations:
  `Electromagnetism.frobenius_norm_dipoleKernel_three`, `Electromagnetism.zRotation`,
  `Electromagnetism.zRotation_zero`, `Electromagnetism.zRotation_add`,
  `Electromagnetism.zRotation_symm`, `Electromagnetism.continuous_zRotation`,
  `Electromagnetism.hasDerivAt_zRotation_single_zero`,
  `Electromagnetism.norm_zRotation_single_zero_sub_sq`,
  `Electromagnetism.inner_zRotation_single_zero_single_two`,
  `Electromagnetism.norm_zRotation_single_zero_sub_linear_le`,
  `Electromagnetism.dipoleKernel_single_two_apply_single_two`,
  `Electromagnetism.dipoleKernel_single_two_apply_single_zero`.

## References

* Prashant K. Jha, Timothy Breitzman, Kaushik Dayal, *Discrete-to-Continuum Limits of Long-Range
  Electrical Interactions in Nanostructures*, arXiv:2304.03769 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace Electromagnetism

open InnerProductSpace
open scoped RealInnerProductSpace

/-! ### Rank-One Orthogonal Projections Along a Vector -/

section RankOneProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal projection onto the line spanned by `t` in a real inner product space,
normalized via `TauCeti.rankOneDivNormSq` (and equal to `0` when `t = 0`). -/
def projParallel (t : E) : E →L[ℝ] E := TauCeti.rankOneDivNormSq ℝ t t

/-- The orthogonal projection onto the hyperplane orthogonal to `t`, equal to
`id - projParallel t` (and equal to `id` when `t = 0`). -/
def projPerp (t : E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - projParallel t

theorem projParallel_def (t : E) : projParallel t = TauCeti.rankOneDivNormSq ℝ t t := by rfl

theorem projPerp_def (t : E) : projPerp t = ContinuousLinearMap.id ℝ E - projParallel t := by
  rfl

@[simp]
theorem projParallel_apply (t v : E) : projParallel t v = (⟪t, v⟫_ℝ / ‖t‖ ^ 2) • t := by
  simp [projParallel_def, TauCeti.rankOneDivNormSq_apply, div_eq_inv_mul]

/-- Pointwise formula for the perpendicular projection as `v - projParallel t v`. -/
theorem projPerp_apply_eq_sub (t v : E) : projPerp t v = v - projParallel t v := by rfl

@[simp]
theorem projPerp_apply (t v : E) : projPerp t v = v - (⟪t, v⟫_ℝ / ‖t‖ ^ 2) • t := by
  simp [projPerp_def]

@[simp]
theorem projParallel_zero : projParallel (0 : E) = 0 :=
  TauCeti.rankOneDivNormSq_zero_right 0

@[simp]
theorem projPerp_zero : projPerp (0 : E) = ContinuousLinearMap.id ℝ E := by
  simp [projPerp_def]

@[simp]
theorem projParallel_add_projPerp (t : E) :
    projParallel t + projPerp t = ContinuousLinearMap.id ℝ E := by
  simp [projPerp_def]

/-- Sum of parallel and perpendicular projections of `v` along `t` recovers `v`. -/
theorem projParallel_add_projPerp_apply (t v : E) : projParallel t v + projPerp t v = v := by
  rw [projPerp_apply_eq_sub, add_sub_cancel]

/-- The parallel and perpendicular projections along `t` have mutually orthogonal ranges. -/
theorem inner_projParallel_projPerp (t u v : E) : ⟪projParallel t u, projPerp t v⟫_ℝ = 0 := by
  by_cases ht : t = 0
  · simp [ht]
  · have htn : ‖t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ht)
    simp only [projParallel_apply, projPerp_apply, inner_smul_left, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    field_simp [htn]
    ring

/-- The parallel projection along any vector `t` is idempotent. -/
@[simp]
theorem projParallel_idem (t : E) : (projParallel t).comp (projParallel t) = projParallel t := by
  ext v
  by_cases ht : t = 0
  · simp [ht]
  · have htn : ‖t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ht)
    simp only [ContinuousLinearMap.comp_apply, projParallel_apply, inner_smul_right,
      real_inner_self_eq_norm_sq]
    congr 1
    field_simp [htn]

/-- The perpendicular projection along any vector `t` is idempotent. -/
@[simp]
theorem projPerp_idem (t : E) : (projPerp t).comp (projPerp t) = projPerp t := by
  ext v
  have hidem : projParallel t (projParallel t v) = projParallel t v :=
    DFunLike.congr_fun (projParallel_idem t) v
  simp only [ContinuousLinearMap.comp_apply, projPerp_apply_eq_sub, map_sub, hidem]
  abel

/-- The parallel projection along `t` is symmetric with respect to the inner product. -/
theorem inner_projParallel_symm (t u v : E) :
    ⟪u, projParallel t v⟫_ℝ = ⟪projParallel t u, v⟫_ℝ := by
  simp only [projParallel_apply, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
    real_inner_comm u t]
  ring

/-- The perpendicular projection along `t` is symmetric with respect to the inner product. -/
theorem inner_projPerp_symm (t u v : E) : ⟪u, projPerp t v⟫_ℝ = ⟪projPerp t u, v⟫_ℝ := by
  simp only [projPerp_apply_eq_sub, inner_sub_right, inner_sub_left, inner_projParallel_symm]

/-- Pythagorean decomposition of `‖v‖²` into its parallel and perpendicular components along `t`. -/
theorem norm_sq_eq_projParallel_add_projPerp (t v : E) :
    ‖v‖ ^ 2 = ‖projParallel t v‖ ^ 2 + ‖projPerp t v‖ ^ 2 := by
  have hv : v = projParallel t v + projPerp t v := (projParallel_add_projPerp_apply t v).symm
  conv_lhs => rw [hv]
  rw [norm_add_sq_real, inner_projParallel_projPerp]
  ring

/-- Scaling `t` by a nonzero real scalar leaves `projParallel t` unchanged. -/
theorem projParallel_smul {c : ℝ} (hc : c ≠ 0) (t : E) : projParallel (c • t) = projParallel t := by
  ext v
  simp only [projParallel_apply, inner_smul_left, RCLike.conj_to_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
  congr 1
  field_simp [hc]

/-- Scaling `t` by a nonzero real scalar leaves `projPerp t` unchanged. -/
theorem projPerp_smul {c : ℝ} (hc : c ≠ 0) (t : E) : projPerp (c • t) = projPerp t := by
  simp [projPerp_def, projParallel_smul hc]

@[simp]
theorem projParallel_neg (t : E) : projParallel (-t) = projParallel t := by
  simpa using projParallel_smul (c := -1) (by norm_num) t

@[simp]
theorem projPerp_neg (t : E) : projPerp (-t) = projPerp t := by
  simp [projPerp_def]

/-- Orthogonal equivariance of the parallel projection under any linear isometry equivalence. -/
theorem projParallel_linearIsometryEquiv (Q : E ≃ₗᵢ[ℝ] E) (t : E) :
    projParallel (Q t) =
      Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((projParallel t).comp Q.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, projParallel_apply, Q.norm_map, map_smul]
  rw [Q.inner_map_eq_flip]

/-- Orthogonal equivariance of the perpendicular projection under a linear isometry equivalence. -/
theorem projPerp_linearIsometryEquiv (Q : E ≃ₗᵢ[ℝ] E) (t : E) :
    projPerp (Q t) =
      Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((projPerp t).comp Q.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  ext v
  simp [projPerp_def, projParallel_linearIsometryEquiv]

/-- The parallel projection has operator norm at most `1`. -/
theorem norm_projParallel_le_one (t : E) : ‖projParallel t‖ ≤ 1 := by
  rw [projParallel_def, TauCeti.norm_rankOneDivNormSq]
  by_cases ht : t = 0
  · simp [ht]
  · simp [div_self (norm_ne_zero_iff.mpr ht)]

/-- The perpendicular projection has operator norm at most `1`. -/
theorem norm_projPerp_le_one (t : E) : ‖projPerp t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  have hsq : ‖projPerp t v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq_projParallel_add_projPerp t v]
    linarith [sq_nonneg ‖projParallel t v‖]
  nlinarith [norm_nonneg (projPerp t v), norm_nonneg v]

/-- Applying the parallel projection along `t` to `t` itself fixes `t`. -/
theorem projParallel_apply_self (t : E) : projParallel t t = t := by
  by_cases ht : t = 0
  · simp [ht]
  · exact TauCeti.rankOneDivNormSq_apply_self t ht

/-- Applying the perpendicular projection along `t` to `t` itself yields `0`. -/
theorem projPerp_apply_self (t : E) : projPerp t t = 0 := by
  rw [projPerp_apply_eq_sub, projParallel_apply_self, sub_self]

/-- The parallel projection along `t` annihilates any vector `v` orthogonal to `t`. -/
theorem projParallel_apply_of_inner_zero {t v : E} (h : ⟪t, v⟫_ℝ = 0) : projParallel t v = 0 := by
  simp [h]

/-- The perpendicular projection along `t` fixes any vector `v` orthogonal to `t`. -/
theorem projPerp_apply_of_inner_zero {t v : E} (h : ⟪t, v⟫_ℝ = 0) : projPerp t v = v := by
  simp [h]

end RankOneProjections

/-! ### Matrix Representations and CLM Bridges on Euclidean Spaces -/

section EuclideanMatrixBridge

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix representation of `Electromagnetism.projParallel` on `EuclideanSpace ℝ ι` in the
standard orthonormal basis, defined via `Matrix.toEuclideanCLM`. -/
def projParallelMatrix (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (projParallel x)

/-- Matrix representation of `Electromagnetism.projPerp` on `EuclideanSpace ℝ ι` in the
standard orthonormal basis, defined via `Matrix.toEuclideanCLM`. -/
def projPerpMatrix (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (projPerp x)

theorem projParallelMatrix_def (x : EuclideanSpace ℝ ι) :
    projParallelMatrix x = (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (projParallel x) := by
  rfl

theorem projPerpMatrix_def (x : EuclideanSpace ℝ ι) :
    projPerpMatrix x = (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (projPerp x) := by
  rfl

/-- The continuous linear operator associated to `projParallelMatrix x` is `projParallel x`. -/
@[simp]
theorem toEuclideanCLM_projParallelMatrix (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (projParallelMatrix x) = projParallel x :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).apply_symm_apply _

/-- The continuous linear operator associated to `projPerpMatrix x` is `projPerp x`. -/
@[simp]
theorem toEuclideanCLM_projPerpMatrix (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (projPerpMatrix x) = projPerp x :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).apply_symm_apply _

/-- `projParallelMatrix x` agrees with `LinearMap.toMatrix` in `EuclideanSpace.basisFun`. -/
theorem projParallelMatrix_eq_toMatrix (x : EuclideanSpace ℝ ι) :
    projParallelMatrix x =
      LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
        (EuclideanSpace.basisFun ι ℝ).toBasis (projParallel x).toLinearMap :=
  ContinuousLinearMap.toEuclideanCLM_symm_eq_toMatrix (projParallel x)

/-- `projPerpMatrix x` agrees with `LinearMap.toMatrix` in `EuclideanSpace.basisFun`. -/
theorem projPerpMatrix_eq_toMatrix (x : EuclideanSpace ℝ ι) :
    projPerpMatrix x =
      LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
        (EuclideanSpace.basisFun ι ℝ).toBasis (projPerp x).toLinearMap :=
  ContinuousLinearMap.toEuclideanCLM_symm_eq_toMatrix (projPerp x)

/-- Complementary expression `projPerpMatrix x = 1 - projParallelMatrix x`. -/
theorem projPerpMatrix_eq_one_sub (x : EuclideanSpace ℝ ι) :
    projPerpMatrix x = 1 - projParallelMatrix x := by
  rw [projPerpMatrix_def, projPerp_def]
  change (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (1 - projParallel x) =
    1 - projParallelMatrix x
  rw [map_sub, map_one, projParallelMatrix_def]

/-- Entrywise formula for `projParallelMatrix x` (totalized to `0` at `x = 0`). -/
@[simp]
theorem projParallelMatrix_apply (x : EuclideanSpace ℝ ι) (i j : ι) :
    projParallelMatrix x i j = (x i * x j) / ‖x‖ ^ 2 := by
  have hcol :
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (projParallelMatrix x)
          (EuclideanSpace.single j (1 : ℝ))).ofLp i =
        (projParallel x (EuclideanSpace.single j (1 : ℝ))).ofLp i := by
    rw [toEuclideanCLM_projParallelMatrix]
  rw [Matrix.ofLp_toEuclideanCLM] at hcol
  have hL : (projParallelMatrix x *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i =
      projParallelMatrix x i j := by
    simp [Matrix.mulVec, dotProduct]
  have hR : (projParallel x (EuclideanSpace.single j (1 : ℝ))).ofLp i =
      (x i * x j) / ‖x‖ ^ 2 := by
    rw [projParallel_apply]
    simp only [EuclideanSpace.inner_single_right, PiLp.smul_apply, smul_eq_mul,
      starRingEnd_apply, star_trivial]
    ring
  exact (hL.symm.trans hcol).trans hR

/-- Entrywise formula for `projPerpMatrix x`. -/
@[simp]
theorem projPerpMatrix_apply (x : EuclideanSpace ℝ ι) (i j : ι) :
    projPerpMatrix x i j = (1 : Matrix ι ι ℝ) i j - projParallelMatrix x i j := by
  rw [projPerpMatrix_eq_one_sub]; rfl

@[simp]
theorem projParallelMatrix_zero : projParallelMatrix (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [projParallelMatrix_def]

@[simp]
theorem projPerpMatrix_zero : projPerpMatrix (0 : EuclideanSpace ℝ ι) = 1 := by
  simp [projPerpMatrix_eq_one_sub]

@[simp]
theorem projParallelMatrix_neg (x : EuclideanSpace ℝ ι) :
    projParallelMatrix (-x) = projParallelMatrix x := by
  simp [projParallelMatrix_def]

@[simp]
theorem projPerpMatrix_neg (x : EuclideanSpace ℝ ι) :
    projPerpMatrix (-x) = projPerpMatrix x := by
  simp [projPerpMatrix_eq_one_sub]

/-- Nonzero scalar dilation invariance of `projParallelMatrix`. -/
theorem projParallelMatrix_smul {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ ι) :
    projParallelMatrix (c • x) = projParallelMatrix x := by
  simp [projParallelMatrix_def, projParallel_smul hc]

/-- Nonzero scalar dilation invariance of `projPerpMatrix`. -/
theorem projPerpMatrix_smul {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ ι) :
    projPerpMatrix (c • x) = projPerpMatrix x := by
  simp [projPerpMatrix_eq_one_sub, projParallelMatrix_smul hc]

@[simp]
theorem projParallelMatrix_transpose (x : EuclideanSpace ℝ ι) :
    (projParallelMatrix x)ᵀ = projParallelMatrix x := by
  ext i j; simp [mul_comm]

@[simp]
theorem projPerpMatrix_transpose (x : EuclideanSpace ℝ ι) :
    (projPerpMatrix x)ᵀ = projPerpMatrix x := by
  simp [projPerpMatrix_eq_one_sub]

@[simp]
theorem projParallelMatrix_add_projPerpMatrix (x : EuclideanSpace ℝ ι) :
    projParallelMatrix x + projPerpMatrix x = 1 := by
  simp [projPerpMatrix_eq_one_sub]

@[simp]
theorem projPerpMatrix_add_projParallelMatrix (x : EuclideanSpace ℝ ι) :
    projPerpMatrix x + projParallelMatrix x = 1 := by
  simp [projPerpMatrix_eq_one_sub]

/-- Action of `projParallelMatrix x` on vectors agrees with `projParallel x`. -/
theorem projParallelMatrix_mulVec (x v : EuclideanSpace ℝ ι) :
    WithLp.toLp 2 (projParallelMatrix x *ᵥ v.ofLp) = projParallel x v := by
  rw [← Matrix.toEuclideanCLM_toLp, toEuclideanCLM_projParallelMatrix]

/-- Action of `projPerpMatrix x` on vectors agrees with `projPerp x`. -/
theorem projPerpMatrix_mulVec (x v : EuclideanSpace ℝ ι) :
    WithLp.toLp 2 (projPerpMatrix x *ᵥ v.ofLp) = projPerp x v := by
  rw [← Matrix.toEuclideanCLM_toLp, toEuclideanCLM_projPerpMatrix]

/-- Idempotence of `projParallelMatrix`. -/
@[simp]
theorem projParallelMatrix_mul_self (x : EuclideanSpace ℝ ι) :
    projParallelMatrix x * projParallelMatrix x = projParallelMatrix x := by
  apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective
  refine ContinuousLinearMap.ext fun v => ?_
  change WithLp.toLp 2 ((projParallelMatrix x * projParallelMatrix x) *ᵥ v.ofLp) =
    WithLp.toLp 2 (projParallelMatrix x *ᵥ v.ofLp)
  rw [← Matrix.mulVec_mulVec, projParallelMatrix_mulVec, projParallelMatrix_mulVec]
  exact DFunLike.congr_fun (projParallel_idem x) v

/-- Idempotence of `projPerpMatrix`. -/
@[simp]
theorem projPerpMatrix_mul_self (x : EuclideanSpace ℝ ι) :
    projPerpMatrix x * projPerpMatrix x = projPerpMatrix x := by
  apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective
  refine ContinuousLinearMap.ext fun v => ?_
  change WithLp.toLp 2 ((projPerpMatrix x * projPerpMatrix x) *ᵥ v.ofLp) =
    WithLp.toLp 2 (projPerpMatrix x *ᵥ v.ofLp)
  rw [← Matrix.mulVec_mulVec, projPerpMatrix_mulVec, projPerpMatrix_mulVec]
  exact DFunLike.congr_fun (projPerp_idem x) v

/-- Mutual orthogonality `projParallelMatrix x * projPerpMatrix x = 0`. -/
@[simp]
theorem projParallelMatrix_mul_projPerpMatrix (x : EuclideanSpace ℝ ι) :
    projParallelMatrix x * projPerpMatrix x = 0 := by
  rw [projPerpMatrix_eq_one_sub, mul_sub, mul_one, projParallelMatrix_mul_self, sub_self]

/-- Mutual orthogonality `projPerpMatrix x * projParallelMatrix x = 0`. -/
@[simp]
theorem projPerpMatrix_mul_projParallelMatrix (x : EuclideanSpace ℝ ι) :
    projPerpMatrix x * projParallelMatrix x = 0 := by
  rw [projPerpMatrix_eq_one_sub, sub_mul, one_mul, projParallelMatrix_mul_self, sub_self]

/-- Every entry of `projParallelMatrix x` has absolute value at most `1`. -/
theorem abs_projParallelMatrix_apply_le_one (x : EuclideanSpace ℝ ι) (i j : ι) :
    |projParallelMatrix x i j| ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [projParallelMatrix_apply, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖), sq]
    exact div_le_one_of_le₀
      (mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le x j) (abs_nonneg _) (norm_nonneg x))
      (mul_nonneg (norm_nonneg x) (norm_nonneg x))

/-- Trace of `projParallelMatrix x` equals `1` for every nonzero `x`. -/
theorem trace_projParallelMatrix {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    (projParallelMatrix x).trace = 1 := by
  have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsum : ∑ i : ι, x i * x i = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp_rw [sq]
  simp only [Matrix.trace, Matrix.diag, projParallelMatrix_apply]
  rw [← Finset.sum_div, hsum, div_self hn2]

/-- Trace of `projPerpMatrix x` equals `card ι - 1` for every nonzero `x`. -/
theorem trace_projPerpMatrix {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    (projPerpMatrix x).trace = (Fintype.card ι : ℝ) - 1 := by
  rw [projPerpMatrix_eq_one_sub, Matrix.trace_sub, Matrix.trace_one, trace_projParallelMatrix hx]

/-- Orthogonal equivariance of `projParallelMatrix`. -/
theorem projParallelMatrix_orthogonalGroup
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι) :
    projParallelMatrix (WithLp.toLp 2 (Q *ᵥ x.ofLp)) = Q * projParallelMatrix x * Qᵀ := by
  let U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Q, hQ⟩
  have hUx : U x = WithLp.toLp 2 (Q *ᵥ x.ofLp) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨Q, hQ⟩ x
  have hU_clm : U.toContinuousLinearEquiv.toContinuousLinearMap =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Q := by
    ext v i
    simp [U, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  have hUsymm_clm : U.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Qᵀ := by
    refine ContinuousLinearMap.ext fun v => ?_
    change U.symm v = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Qᵀ v
    rw [show U.symm v = Matrix.UnitaryGroup.toLinearIsometryEquiv (⟨Q, hQ⟩⁻¹) v from
      (Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply ⟨Q, hQ⟩ v).symm,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, ← Matrix.toEuclideanCLM_toLp]
    rfl
  have hclm : ∀ (M : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι),
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M w = WithLp.toLp 2 (M *ᵥ w.ofLp) :=
    fun M w => Matrix.toEuclideanCLM_toLp M w.ofLp
  apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective
  refine ContinuousLinearMap.ext fun v => ?_
  change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (projParallelMatrix (WithLp.toLp 2 (Q *ᵥ x.ofLp))) v =
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Q * projParallelMatrix x * Qᵀ) v
  rw [hclm, projParallelMatrix_mulVec, ← hUx, projParallel_linearIsometryEquiv]
  simp only [ContinuousLinearMap.comp_apply, hU_clm, hUsymm_clm,
    ← toEuclideanCLM_projParallelMatrix, hclm, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Orthogonal equivariance of `projPerpMatrix`. -/
theorem projPerpMatrix_orthogonalGroup
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι) :
    projPerpMatrix (WithLp.toLp 2 (Q *ᵥ x.ofLp)) = Q * projPerpMatrix x * Qᵀ := by
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (n := ι) (R := ℝ)).mp hQ
  rw [projPerpMatrix_eq_one_sub, projParallelMatrix_orthogonalGroup hQ, projPerpMatrix_eq_one_sub,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQt]

end EuclideanMatrixBridge

/-! ### Electrostatic Dipole Field Kernel -/

section DipoleKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The electrostatic dipole field kernel on a real inner product space `E`:
$$K(x) = -\frac{1}{4\pi \|x\|^3} \bigl(I - 3 P_\parallel(x)\bigr),$$
extended by `0` at `x = 0`. -/
def dipoleKernel (x : E) : E →L[ℝ] E :=
  (-(4 * Real.pi * ‖x‖ ^ 3)⁻¹) • (ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel x)

theorem dipoleKernel_def (x : E) :
    dipoleKernel x =
      (-(4 * Real.pi * ‖x‖ ^ 3)⁻¹) • (ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel x) := by
  rfl

/-- Pointwise action of `dipoleKernel x` on `v` in terms of `projParallel x v`. -/
theorem dipoleKernel_apply_eq_projParallel (x v : E) :
    dipoleKernel x v = (-(4 * Real.pi * ‖x‖ ^ 3)⁻¹) • (v - (3 : ℝ) • projParallel x v) := by
  simp [dipoleKernel_def]

/-- Explicit coordinate-free pointwise formula for `dipoleKernel x v`. -/
theorem dipoleKernel_apply (x v : E) :
    dipoleKernel x v =
      (-(4 * Real.pi * ‖x‖ ^ 3)⁻¹) • (v - (3 * (⟪x, v⟫_ℝ / ‖x‖ ^ 2)) • x) := by
  simp [dipoleKernel_def, smul_smul]

@[simp]
theorem dipoleKernel_zero : dipoleKernel (0 : E) = 0 := by
  simp [dipoleKernel_def]

@[simp]
theorem dipoleKernel_neg (x : E) : dipoleKernel (-x) = dipoleKernel x := by
  simp [dipoleKernel_def]

/-- Homogeneity of degree `-3` of the electrostatic dipole field kernel under nonzero scaling. -/
theorem dipoleKernel_smul {c : ℝ} (hc : c ≠ 0) (x : E) :
    dipoleKernel (c • x) = (|c| ^ 3)⁻¹ • dipoleKernel x := by
  rw [dipoleKernel_def, dipoleKernel_def, projParallel_smul hc, norm_smul, Real.norm_eq_abs,
    mul_pow, smul_smul]
  congr 1
  have hmul : 4 * Real.pi * (|c| ^ 3 * ‖x‖ ^ 3) = |c| ^ 3 * (4 * Real.pi * ‖x‖ ^ 3) := by ring
  rw [hmul, mul_inv, mul_neg]

/-- Positive homogeneity of degree `-3` of the electrostatic dipole field kernel. -/
theorem dipoleKernel_smul_pos {c : ℝ} (hc : 0 < c) (x : E) :
    dipoleKernel (c • x) = (c ^ 3)⁻¹ • dipoleKernel x := by
  simpa [abs_of_pos hc] using dipoleKernel_smul hc.ne' x

/-- Spectral decomposition of `dipoleKernel x` into perpendicular (`+1`) and parallel (`-2`)
eigenspaces. -/
theorem dipoleKernel_eq_projPerp_sub_two_projParallel (x : E) :
    dipoleKernel x =
      (-(4 * Real.pi * ‖x‖ ^ 3)⁻¹) • (projPerp x - (2 : ℝ) • projParallel x) := by
  rw [dipoleKernel_def, projPerp_def]
  congr 1
  ext v
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply]
  module

/-- Orthogonal equivariance of the electrostatic dipole field kernel. -/
theorem dipoleKernel_linearIsometryEquiv (Q : E ≃ₗᵢ[ℝ] E) (x : E) :
    dipoleKernel (Q x) =
      Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((dipoleKernel x).comp Q.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  ext v
  simp [dipoleKernel_def, projParallel_linearIsometryEquiv, map_smul]

/-- Pointwise orthogonal equivariance `dipoleKernel (Q x) (Q v) = Q (dipoleKernel x v)`. -/
theorem dipoleKernel_linearIsometryEquiv_apply (Q : E ≃ₗᵢ[ℝ] E) (x v : E) :
    dipoleKernel (Q x) (Q v) = Q (dipoleKernel x v) := by
  rw [dipoleKernel_linearIsometryEquiv]
  simp

/-- Symmetry of the electrostatic dipole field kernel with respect to the inner product. -/
theorem inner_dipoleKernel_symm (x u v : E) :
    ⟪u, dipoleKernel x v⟫_ℝ = ⟪dipoleKernel x u, v⟫_ℝ := by
  simp only [dipoleKernel_def, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    inner_smul_right, inner_smul_left, inner_sub_right, inner_sub_left, RCLike.conj_to_real,
    inner_projParallel_symm]

private theorem norm_id_sub_three_projParallel_le (x : E) :
    ‖ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel x‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hrew : (ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel x) v =
      projPerp x v - (2 : ℝ) • projParallel x v := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, projPerp_apply_eq_sub]
    module
  rw [hrew]
  have hsq : ‖projPerp x v - (2 : ℝ) • projParallel x v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    have horth : ⟪projPerp x v, (2 : ℝ) • projParallel x v⟫_ℝ = 0 := by
      rw [inner_smul_right, real_inner_comm, inner_projParallel_projPerp, mul_zero]
    rw [norm_sub_sq_real, horth, norm_smul, Real.norm_ofNat, mul_pow,
      mul_pow, norm_sq_eq_projParallel_add_projPerp x v]
    nlinarith [sq_nonneg ‖projPerp x v‖]
  nlinarith [norm_nonneg (projPerp x v - (2 : ℝ) • projParallel x v), norm_nonneg v]

/-- Exact operator norm of the electrostatic dipole field kernel at every nonzero point `x`. -/
theorem norm_dipoleKernel {x : E} (hx : x ≠ 0) :
    ‖dipoleKernel x‖ = 2 / (4 * Real.pi * ‖x‖ ^ 3) := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hden_pos : 0 < 4 * Real.pi * ‖x‖ ^ 3 := by positivity
  have hT_eq : ‖ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel x‖ = 2 := by
    refine le_antisymm (norm_id_sub_three_projParallel_le x) ?_
    have heval : (ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel x) x = (-2 : ℝ) • x := by
      simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, projParallel_apply_self]
      module
    have hle := (ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel x).le_opNorm x
    rw [heval, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
    exact le_of_mul_le_mul_right hle hnorm_pos
  rw [dipoleKernel_def, norm_smul, hT_eq, Real.norm_eq_abs, abs_neg, abs_inv,
    abs_of_pos hden_pos, div_eq_inv_mul, mul_comm]

/-- Uniform operator-norm bound `‖dipoleKernel x‖ ≤ 2 / (4π ‖x‖³)`, valid for all `x : E`. -/
theorem norm_dipoleKernel_le (x : E) : ‖dipoleKernel x‖ ≤ 2 / (4 * Real.pi * ‖x‖ ^ 3) := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (norm_dipoleKernel hx).le

/-- Frobenius-comparison operator-norm bound `‖dipoleKernel x‖ ≤ √6 / (4π ‖x‖³)` for all `x : E`. -/
theorem norm_dipoleKernel_le_sqrt_six (x : E) :
    ‖dipoleKernel x‖ ≤ Real.sqrt 6 / (4 * Real.pi * ‖x‖ ^ 3) := by
  refine (norm_dipoleKernel_le x).trans ?_
  have h2 : (2 : ℝ) ≤ Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact div_le_div_of_nonneg_right h2 (by positivity)

/-! #### Smoothness and Fréchet Derivative Decay -/

private theorem isBoundedBilinearMap_rankOne_real :
    IsBoundedBilinearMap ℝ (fun p : E × E ↦ rankOne ℝ p.1 p.2) :=
  (rankOne ℝ (E := E) (F := E)).isBoundedBilinearMap

private theorem hasFDerivAt_rankOne_self (x : E) :
    HasFDerivAt (fun y : E ↦ rankOne ℝ y y)
      (((isBoundedBilinearMap_rankOne_real (E := E)).deriv (x, x)).comp
        ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) x := by
  have hdiag : HasFDerivAt (fun y : E ↦ (y, y))
      ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_id x)
  exact HasFDerivAt.comp (f := fun y : E ↦ (y, y)) (g := fun p : E × E ↦ rankOne ℝ p.1 p.2) x
    ((isBoundedBilinearMap_rankOne_real (E := E)).hasFDerivAt (x, x)) hdiag

private theorem norm_fderiv_rankOne_self_le (x : E) :
    ‖fderiv ℝ (fun y : E ↦ rankOne ℝ y y) x‖ ≤ 2 * ‖x‖ := by
  rw [(hasFDerivAt_rankOne_self x).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have happly :
      (((isBoundedBilinearMap_rankOne_real (E := E)).deriv (x, x)).comp
          ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) h =
        rankOne ℝ x h + rankOne ℝ h x := rfl
  rw [happly]
  calc
    ‖rankOne ℝ x h + rankOne ℝ h x‖ ≤ ‖rankOne ℝ x h‖ + ‖rankOne ℝ h x‖ := norm_add_le _ _
    _ = ‖x‖ * ‖h‖ + ‖h‖ * ‖x‖ := by simp [norm_rankOne]
    _ = 2 * ‖x‖ * ‖h‖ := by ring

private theorem contDiffAt_projParallel {n : WithTop ℕ∞} {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ n (projParallel (E := E)) x := by
  have hfun : projParallel (E := E) = fun y ↦ (‖y‖ ^ 2)⁻¹ • rankOne ℝ y y := by
    ext y v
    simp [projParallel_apply, div_eq_inv_mul, smul_smul]
  rw [hfun]
  have hinv : ContDiffAt ℝ n (fun y : E ↦ (‖y‖ ^ 2)⁻¹) x :=
    (contDiffAt_id.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hrank : ContDiffAt ℝ n (fun y : E ↦ rankOne ℝ y y) x :=
    ((isBoundedBilinearMap_rankOne_real (E := E)).contDiff.comp
      (contDiff_id.prodMk contDiff_id)).contDiffAt
  exact hinv.smul hrank

private theorem norm_fderiv_projParallel_le {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ (projParallel (E := E)) x‖ ≤ 4 / ‖x‖ := by
  have hfun : projParallel (E := E) = fun y ↦ (‖y‖ ^ 2)⁻¹ • rankOne ℝ y y := by
    ext y v
    simp [projParallel_apply, div_eq_inv_mul, smul_smul]
  rw [hfun]
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hinv : HasFDerivAt (fun y : E ↦ (‖y‖ ^ 2)⁻¹)
      (-((‖x‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ x)) x := by
    simpa [Function.comp_def] using (hasDerivAt_inv (pow_ne_zero 2 hx0)).comp_hasFDerivAt x hsq
  have hrank : HasFDerivAt (fun y : E ↦ rankOne ℝ y y)
      (fderiv ℝ (fun y : E ↦ rankOne ℝ y y) x) x :=
    (hasFDerivAt_rankOne_self x).differentiableAt.hasFDerivAt
  have hprod : HasFDerivAt (fun y : E ↦ (‖y‖ ^ 2)⁻¹ • rankOne ℝ y y)
      ((‖x‖ ^ 2)⁻¹ • fderiv ℝ (fun y : E ↦ rankOne ℝ y y) x +
        (-((‖x‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ x)).smulRight (rankOne ℝ x x)) x :=
    hinv.smul hrank
  rw [hprod.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have happly :
      ((‖x‖ ^ 2)⁻¹ • fderiv ℝ (fun y : E ↦ rankOne ℝ y y) x +
          (-((‖x‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ x)).smulRight (rankOne ℝ x x)) h =
        (‖x‖ ^ 2)⁻¹ • fderiv ℝ (fun y : E ↦ rankOne ℝ y y) x h +
          (-((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * ⟪x, h⟫_ℝ)) • rankOne ℝ x x := by
    simp [smul_eq_mul]
  rw [happly]
  have h1 : ‖(‖x‖ ^ 2)⁻¹ • fderiv ℝ (fun y : E ↦ rankOne ℝ y y) x h‖ ≤ 2 / ‖x‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hxpos 2)]
    calc
      (‖x‖ ^ 2)⁻¹ * ‖fderiv ℝ (fun y : E ↦ rankOne ℝ y y) x h‖
          ≤ (‖x‖ ^ 2)⁻¹ * (‖fderiv ℝ (fun y : E ↦ rankOne ℝ y y) x‖ * ‖h‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ h
      _ ≤ (‖x‖ ^ 2)⁻¹ * (2 * ‖x‖ * ‖h‖) := by gcongr; exact norm_fderiv_rankOne_self_le x
      _ = 2 / ‖x‖ * ‖h‖ := by field_simp [hx0]
  have h2 : ‖(-((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * ⟪x, h⟫_ℝ)) • rankOne ℝ x x‖ ≤ 2 / ‖x‖ * ‖h‖ := by
    rw [norm_smul, norm_rankOne, Real.norm_eq_abs, abs_mul, abs_neg, abs_inv,
      abs_of_pos (pow_pos (pow_pos hxpos 2) 2), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      ((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * |⟪x, h⟫_ℝ|) * (‖x‖ * ‖x‖)
          ≤ ((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * (‖x‖ * ‖h‖)) * (‖x‖ * ‖x‖) := by
            gcongr; exact abs_real_inner_le_norm x h
      _ = 2 / ‖x‖ * ‖h‖ := by field_simp [hx0]
  calc
    ‖(‖x‖ ^ 2)⁻¹ • fderiv ℝ (fun y : E ↦ rankOne ℝ y y) x h +
        (-((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * ⟪x, h⟫_ℝ)) • rankOne ℝ x x‖
        ≤ ‖(‖x‖ ^ 2)⁻¹ • fderiv ℝ (fun y : E ↦ rankOne ℝ y y) x h‖ +
          ‖(-((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * ⟪x, h⟫_ℝ)) • rankOne ℝ x x‖ := norm_add_le _ _
    _ ≤ 2 / ‖x‖ * ‖h‖ + 2 / ‖x‖ * ‖h‖ := add_le_add h1 h2
    _ = 4 / ‖x‖ * ‖h‖ := by ring

/-- The electrostatic dipole field kernel is `C^n` at every nonzero point `x` for every order
`n : WithTop ℕ∞`. -/
theorem contDiffAt_dipoleKernel {n : WithTop ℕ∞} {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ n (dipoleKernel (E := E)) x := by
  have hfun : dipoleKernel (E := E) = fun y ↦
      (-(4 * Real.pi * ‖y‖ ^ 3)⁻¹) • (ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel y) :=
    rfl
  rw [hfun]
  have hnorm : ContDiffAt ℝ n (fun y : E ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  have hden : 4 * Real.pi * ‖x‖ ^ 3 ≠ 0 := by
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  have hsc : ContDiffAt ℝ n (fun y : E ↦ -(4 * Real.pi * ‖y‖ ^ 3)⁻¹) x :=
    (((contDiffAt_const.mul (hnorm.pow 3)).inv hden).neg)
  have hop : ContDiffAt ℝ n
      (fun y : E ↦ ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel y) x :=
    contDiffAt_const.sub ((contDiffAt_projParallel hx).const_smul (3 : ℝ))
  exact hsc.smul hop

/-- The electrostatic dipole field kernel is Fréchet differentiable at every nonzero point `x`. -/
theorem differentiableAt_dipoleKernel {x : E} (hx : x ≠ 0) :
    DifferentiableAt ℝ (dipoleKernel (E := E)) x :=
  (contDiffAt_dipoleKernel (n := 1) hx).differentiableAt one_ne_zero

/-- The electrostatic dipole field kernel is continuous at every nonzero point `x`. -/
theorem continuousAt_dipoleKernel {x : E} (hx : x ≠ 0) :
    ContinuousAt (dipoleKernel (E := E)) x :=
  (differentiableAt_dipoleKernel hx).continuousAt

/-- Explicit positive constant `18 / (4π)` governing the Fréchet derivative decay
`‖Df(x)‖ ≤ C / ‖x‖⁴` of the electrostatic dipole field kernel. -/
@[expose]
def dipoleKernelDerivConst : ℝ := 18 / (4 * Real.pi)

theorem dipoleKernelDerivConst_def : dipoleKernelDerivConst = 18 / (4 * Real.pi) := by rfl

/-- Positivity of `dipoleKernelDerivConst`. -/
theorem dipoleKernelDerivConst_pos : 0 < dipoleKernelDerivConst := by
  rw [dipoleKernelDerivConst_def]
  positivity

/-- Inverse-fourth-power Fréchet derivative bound for the electrostatic dipole field kernel at every
nonzero point `x`. -/
theorem norm_fderiv_dipoleKernel_le {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ (dipoleKernel (E := E)) x‖ ≤ dipoleKernelDerivConst / ‖x‖ ^ 4 := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx0 : ‖x‖ ≠ 0 := hxpos.ne'
  have hden_pos : 0 < 4 * Real.pi * ‖x‖ ^ 3 := by positivity
  have hnorm3 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 3) ((3 * ‖x‖) • innerSL ℝ x) x := by
    have hr := hasFDerivAt_norm_rpow x (p := (3 : ℝ)) (by norm_num)
    have hfun : (fun y : E ↦ ‖y‖ ^ (3 : ℝ)) = (fun y : E ↦ ‖y‖ ^ (3 : ℕ)) := by
      ext y; exact Real.rpow_natCast ‖y‖ 3
    rw [hfun] at hr
    have hexp : (3 : ℝ) * ‖x‖ ^ ((3 : ℝ) - 2) = 3 * ‖x‖ := by norm_num
    simpa [hexp] using hr
  have hden_fderiv : HasFDerivAt (fun y : E ↦ 4 * Real.pi * ‖y‖ ^ 3)
      ((4 * Real.pi) • ((3 * ‖x‖) • innerSL ℝ x)) x :=
    hnorm3.const_mul (4 * Real.pi)
  have hsc := ((hasDerivAt_inv hden_pos.ne').comp_hasFDerivAt x hden_fderiv).neg
  have hproj_diff : DifferentiableAt ℝ (projParallel (E := E)) x :=
    (contDiffAt_projParallel (n := 1) hx).differentiableAt one_ne_zero
  have hop := (hasFDerivAt_const (ContinuousLinearMap.id ℝ E) x).sub
    (hproj_diff.hasFDerivAt.const_smul (3 : ℝ))
  have hprod := hsc.smul hop
  have hfun : (dipoleKernel (E := E)) =
      (-(fun y : ℝ ↦ y⁻¹) ∘ fun y : E ↦ 4 * Real.pi * ‖y‖ ^ 3) •
        ((fun _ : E ↦ ContinuousLinearMap.id ℝ E) - (3 : ℝ) • projParallel) := rfl
  rw [hfun, hprod.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg dipoleKernelDerivConst_pos.le (by positivity)) fun h ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply,
    Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, zero_sub, neg_apply, innerSL_apply_apply,
    smul_neg, smul_smul, smul_eq_mul]
  have hrew :
      -((-(4 * Real.pi * ‖x‖ ^ 3)⁻¹ * 3) • fderiv ℝ (projParallel (E := E)) x h) +
          -(-((4 * Real.pi * ‖x‖ ^ 3) ^ 2)⁻¹ * (4 * Real.pi * (3 * ‖x‖)) * ⟪x, h⟫_ℝ) •
            (ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel x) =
        ((4 * Real.pi * ‖x‖ ^ 3)⁻¹ * 3) • fderiv ℝ (projParallel (E := E)) x h +
        (((4 * Real.pi * ‖x‖ ^ 3) ^ 2)⁻¹ * (4 * Real.pi * (3 * ‖x‖ * ⟪x, h⟫_ℝ))) •
          (ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel x) := by
    congr 1
    · rw [← neg_smul, neg_mul, neg_neg]
    · congr 1; ring
  rw [hrew]
  have h1 : ‖((4 * Real.pi * ‖x‖ ^ 3)⁻¹ * 3) • fderiv ℝ (projParallel (E := E)) x h‖ ≤
      12 / (4 * Real.pi * ‖x‖ ^ 4) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc
      (4 * Real.pi * ‖x‖ ^ 3)⁻¹ * 3 * ‖fderiv ℝ (projParallel (E := E)) x h‖
          ≤ (4 * Real.pi * ‖x‖ ^ 3)⁻¹ * 3 *
              (‖fderiv ℝ (projParallel (E := E)) x‖ * ‖h‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ h
      _ ≤ (4 * Real.pi * ‖x‖ ^ 3)⁻¹ * 3 * (4 / ‖x‖ * ‖h‖) := by
            gcongr; exact norm_fderiv_projParallel_le hx
      _ = 12 / (4 * Real.pi * ‖x‖ ^ 4) * ‖h‖ := by
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hx0, hpi]; ring
  have h2 :
      ‖(((4 * Real.pi * ‖x‖ ^ 3) ^ 2)⁻¹ * (4 * Real.pi * (3 * ‖x‖ * ⟪x, h⟫_ℝ))) •
          (ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel x)‖ ≤
        6 / (4 * Real.pi * ‖x‖ ^ 4) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (pow_pos hden_pos 2),
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi),
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * ‖x‖)]
    calc
      ((4 * Real.pi * ‖x‖ ^ 3) ^ 2)⁻¹ * (4 * Real.pi * (3 * ‖x‖ * |⟪x, h⟫_ℝ|)) *
          ‖ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel x‖
          ≤ ((4 * Real.pi * ‖x‖ ^ 3) ^ 2)⁻¹ * (4 * Real.pi * (3 * ‖x‖ * (‖x‖ * ‖h‖))) * 2 := by
            gcongr
            · exact abs_real_inner_le_norm x h
            · exact norm_id_sub_three_projParallel_le x
      _ = 6 / (4 * Real.pi * ‖x‖ ^ 4) * ‖h‖ := by
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hx0, hpi]; ring
  calc
    ‖((4 * Real.pi * ‖x‖ ^ 3)⁻¹ * 3) • fderiv ℝ (projParallel (E := E)) x h +
        (((4 * Real.pi * ‖x‖ ^ 3) ^ 2)⁻¹ * (4 * Real.pi * (3 * ‖x‖ * ⟪x, h⟫_ℝ))) •
          (ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel x)‖
        ≤ ‖((4 * Real.pi * ‖x‖ ^ 3)⁻¹ * 3) • fderiv ℝ (projParallel (E := E)) x h‖ +
          ‖(((4 * Real.pi * ‖x‖ ^ 3) ^ 2)⁻¹ * (4 * Real.pi * (3 * ‖x‖ * ⟪x, h⟫_ℝ))) •
            (ContinuousLinearMap.id ℝ E - (3 : ℝ) • projParallel x)‖ := norm_add_le _ _
    _ ≤ 12 / (4 * Real.pi * ‖x‖ ^ 4) * ‖h‖ + 6 / (4 * Real.pi * ‖x‖ ^ 4) * ‖h‖ :=
          add_le_add h1 h2
    _ = dipoleKernelDerivConst / ‖x‖ ^ 4 * ‖h‖ := by
          rw [dipoleKernelDerivConst_def]
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hx0, hpi]; ring

/-- Quantitative Lipschitz estimate for the electrostatic dipole field kernel along any line segment
bounded away from the origin by `m > 0`. -/
theorem norm_dipoleKernel_sub_le_of_segment {x₁ x₂ : E} {m : ℝ} (hm : 0 < m)
    (hseg : ∀ r ∈ Set.Icc (0 : ℝ) 1, m ≤ ‖(1 - r) • x₁ + r • x₂‖) :
    ‖dipoleKernel x₁ - dipoleKernel x₂‖ ≤ dipoleKernelDerivConst / m ^ 4 * ‖x₁ - x₂‖ := by
  have hm_seg : ∀ z ∈ segment ℝ x₁ x₂, m ≤ ‖z‖ := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have ha' : a = 1 - b := by linarith
    rw [ha']
    exact hseg b ⟨hb, by linarith⟩
  have hdiff : ∀ z ∈ segment ℝ x₁ x₂, DifferentiableAt ℝ (dipoleKernel (E := E)) z := fun z hz ↦
    differentiableAt_dipoleKernel (norm_pos_iff.mp (hm.trans_le (hm_seg z hz)))
  have hbound : ∀ z ∈ segment ℝ x₁ x₂,
      ‖fderiv ℝ (dipoleKernel (E := E)) z‖ ≤ dipoleKernelDerivConst / m ^ 4 := by
    intro z hz
    have hmz : m ≤ ‖z‖ := hm_seg z hz
    refine (norm_fderiv_dipoleKernel_le (norm_pos_iff.mp (hm.trans_le hmz))).trans ?_
    exact div_le_div_of_nonneg_left dipoleKernelDerivConst_pos.le (pow_pos hm 4)
      (pow_le_pow_left₀ hm.le hmz 4)
  exact (convex_segment x₁ x₂).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (right_mem_segment ℝ x₁ x₂) (left_mem_segment ℝ x₁ x₂)

end DipoleKernel

/-! ### Three-Dimensional Euclidean Specialization and Axial Rotations -/

section EuclideanThree

open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius norm of the electrostatic dipole field kernel in `ℝ³` at every nonzero point:
`‖K(x)‖_F = √6 / (4π ‖x‖³)`. -/
theorem frobenius_norm_dipoleKernel_three {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ‖LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (dipoleKernel x).toLinearMap‖ =
    Real.sqrt 6 / (4 * Real.pi * ‖x‖ ^ 3) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx0 : ‖x‖ ≠ 0 := hxpos.ne'
  have hden_pos : 0 < 4 * Real.pi * ‖x‖ ^ 3 := by positivity
  set B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  set A : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix B B (dipoleKernel x).toLinearMap
  have hA_entry : ∀ i j : Fin 3,
      A i j = (-(4 * Real.pi * ‖x‖ ^ 3)⁻¹) *
        ((if i = j then (1 : ℝ) else 0) - 3 * (x.ofLp j / ‖x‖ ^ 2) * x.ofLp i) := by
    intro i j
    have hBj : B j = EuclideanSpace.single j (1 : ℝ) := by simp [B, EuclideanSpace.basisFun_apply]
    have hinner : ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = x.ofLp j := by
      simp [EuclideanSpace.inner_single_right]
    have hrepr : ∀ v : EuclideanSpace ℝ (Fin 3), B.repr v i = v.ofLp i := fun _ ↦ rfl
    rw [show A i j = B.repr ((dipoleKernel x) (B j)) i by simp [A, LinearMap.toMatrix_apply],
      hrepr, hBj, dipoleKernel_apply, hinner]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      PiLp.single_apply]
  have hnorm_sq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs]
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ (2 : ℝ) =
      6 / (4 * Real.pi * ‖x‖ ^ 3) ^ 2 := by
    have hsq_cast : ∀ a : ℝ, ‖a‖ ^ (2 : ℝ) = a ^ 2 := fun a ↦ by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    simp_rw [hsq_cast, hA_entry]
    simp only [Fin.sum_univ_three]
    norm_num
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hx0, hpi]
    have hpoly :
        (‖x‖ ^ 2 - 3 * x.ofLp 0 ^ 2) ^ 2 + 9 * x.ofLp 0 ^ 2 * x.ofLp 1 ^ 2 +
            9 * x.ofLp 0 ^ 2 * x.ofLp 2 ^ 2 +
          (9 * x.ofLp 0 ^ 2 * x.ofLp 1 ^ 2 + (‖x‖ ^ 2 - 3 * x.ofLp 1 ^ 2) ^ 2 +
            9 * x.ofLp 1 ^ 2 * x.ofLp 2 ^ 2) +
          (9 * x.ofLp 0 ^ 2 * x.ofLp 2 ^ 2 + 9 * x.ofLp 1 ^ 2 * x.ofLp 2 ^ 2 +
            (‖x‖ ^ 2 - 3 * x.ofLp 2 ^ 2) ^ 2) =
        6 * (‖x‖ ^ 2) ^ 2 := by
      rw [← hnorm_sq]; ring
    linarith [hpoly]
  rw [Matrix.frobenius_norm_def, hsum, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
    Real.sqrt_sq hden_pos.le]

/-! #### Axial Rotation Around the Third Coordinate Axis -/

/-- Axial rotation by angle `α` around the third coordinate axis in `EuclideanSpace ℝ (Fin 3)`,
bundled as a linear isometry equivalence. -/
def zRotation (α : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![Real.cos α * x.ofLp 0 - Real.sin α * x.ofLp 1,
    Real.sin α * x.ofLp 0 + Real.cos α * x.ofLp 1, x.ofLp 2]
  invFun x := WithLp.toLp 2 ![Real.cos (-α) * x.ofLp 0 - Real.sin (-α) * x.ofLp 1,
    Real.sin (-α) * x.ofLp 0 + Real.cos (-α) * x.ofLp 1, x.ofLp 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_neg, Real.sin_neg, neg_mul, sub_neg_eq_add]
      calc Real.cos α * (Real.cos α * x.ofLp 0 - Real.sin α * x.ofLp 1) +
            Real.sin α * (Real.sin α * x.ofLp 0 + Real.cos α * x.ofLp 1)
          = (Real.cos α ^ 2 + Real.sin α ^ 2) * x.ofLp 0 := by ring
        _ = x.ofLp 0 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_neg, Real.sin_neg, neg_mul, sub_neg_eq_add]
      calc -(Real.sin α * (Real.cos α * x.ofLp 0 - Real.sin α * x.ofLp 1)) +
            Real.cos α * (Real.sin α * x.ofLp 0 + Real.cos α * x.ofLp 1)
          = (Real.cos α ^ 2 + Real.sin α ^ 2) * x.ofLp 1 := by ring
        _ = x.ofLp 1 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · simp
  right_inv x := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_neg, Real.sin_neg, neg_mul, sub_neg_eq_add]
      calc Real.cos α * (Real.cos α * x.ofLp 0 + Real.sin α * x.ofLp 1) -
            Real.sin α * (-(Real.sin α * x.ofLp 0) + Real.cos α * x.ofLp 1)
          = (Real.cos α ^ 2 + Real.sin α ^ 2) * x.ofLp 0 := by ring
        _ = x.ofLp 0 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_neg, Real.sin_neg, neg_mul, sub_neg_eq_add]
      calc Real.sin α * (Real.cos α * x.ofLp 0 + Real.sin α * x.ofLp 1) +
            Real.cos α * (-(Real.sin α * x.ofLp 0) + Real.cos α * x.ofLp 1)
          = (Real.cos α ^ 2 + Real.sin α ^ 2) * x.ofLp 1 := by ring
        _ = x.ofLp 1 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · simp
  norm_map' x := by
    change ‖WithLp.toLp 2 ![Real.cos α * x.ofLp 0 - Real.sin α * x.ofLp 1,
      Real.sin α * x.ofLp 0 + Real.cos α * x.ofLp 1, x.ofLp 2]‖ = ‖x‖
    have hsq :
        ‖WithLp.toLp 2 ![Real.cos α * x.ofLp 0 - Real.sin α * x.ofLp 1,
            Real.sin α * x.ofLp 0 + Real.cos α * x.ofLp 1, x.ofLp 2]‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have hcs := Real.cos_sq_add_sin_sq α
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), hcs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos α * x.ofLp 0 - Real.sin α * x.ofLp 1,
      Real.sin α * x.ofLp 0 + Real.cos α * x.ofLp 1, x.ofLp 2]), norm_nonneg x]

@[simp]
theorem zRotation_apply_zero (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (zRotation α x).ofLp 0 = Real.cos α * x.ofLp 0 - Real.sin α * x.ofLp 1 := by rfl

@[simp]
theorem zRotation_apply_one (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (zRotation α x).ofLp 1 = Real.sin α * x.ofLp 0 + Real.cos α * x.ofLp 1 := by rfl

@[simp]
theorem zRotation_apply_two (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (zRotation α x).ofLp 2 = x.ofLp 2 := by rfl

@[simp]
theorem zRotation_zero :
    zRotation 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext x i
  fin_cases i <;> simp

/-- Group law for axial rotations: `zRotation (α + β) x = zRotation α (zRotation β x)`. -/
theorem zRotation_add (α β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    zRotation (α + β) x = zRotation α (zRotation β x) := by
  ext i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

@[simp]
theorem zRotation_symm (α : ℝ) : (zRotation α).symm = zRotation (-α) := by
  ext x i; rfl

/-- Image of the first standard basis vector `e₀` under `zRotation α`. -/
theorem zRotation_single_zero (α : ℝ) :
    zRotation α (EuclideanSpace.single 0 (1 : ℝ)) =
      Real.cos α • EuclideanSpace.single 0 (1 : ℝ) +
        Real.sin α • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

/-- Image of the second standard basis vector `e₁` under `zRotation α`. -/
theorem zRotation_single_one (α : ℝ) :
    zRotation α (EuclideanSpace.single 1 (1 : ℝ)) =
      (-Real.sin α) • EuclideanSpace.single 0 (1 : ℝ) +
        Real.cos α • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

@[simp]
theorem zRotation_single_two (α : ℝ) :
    zRotation α (EuclideanSpace.single 2 (1 : ℝ)) = EuclideanSpace.single 2 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

/-- The family of axial rotations `α ↦ zRotation α` is continuous into the space of continuous
linear operators on `EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_zRotation :
    Continuous fun α ↦ (zRotation α).toContinuousLinearEquiv.toContinuousLinearMap := by
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 : ℝ)
  set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
  set Ccos : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    rankOne ℝ e₀ e₀ + rankOne ℝ e₁ e₁
  set Csin : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    rankOne ℝ e₁ e₀ - rankOne ℝ e₀ e₁
  set Cz : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    rankOne ℝ e₂ e₂
  have hfun :
      (fun α ↦ (zRotation α).toContinuousLinearEquiv.toContinuousLinearMap) =
        fun α ↦ Real.cos α • Ccos + Real.sin α • Csin + Cz := by
    ext α x i
    have h0 : ⟪e₀, x⟫_ℝ = x.ofLp 0 := by simp [e₀, EuclideanSpace.inner_single_left]
    have h1 : ⟪e₁, x⟫_ℝ = x.ofLp 1 := by simp [e₁, EuclideanSpace.inner_single_left]
    have h2 : ⟪e₂, x⟫_ℝ = x.ofLp 2 := by simp [e₂, EuclideanSpace.inner_single_left]
    fin_cases i <;> simp [Ccos, Csin, Cz, h0, h1, h2, e₀, e₁, e₂] <;> ring
  rw [hfun]
  exact ((Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)).add continuous_const

/-- Derivative of the rotating unit vector `t ↦ zRotation t e₀` with respect to the angle `t`. -/
theorem hasDerivAt_zRotation_single_zero (α : ℝ) :
    HasDerivAt (fun t ↦ zRotation t (EuclideanSpace.single 0 (1 : ℝ)))
      (zRotation α (EuclideanSpace.single 1 (1 : ℝ))) α := by
  have hfun : (fun t ↦ zRotation t (EuclideanSpace.single 0 (1 : ℝ))) =
      fun t ↦ Real.cos t • EuclideanSpace.single 0 (1 : ℝ) +
        Real.sin t • EuclideanSpace.single 1 (1 : ℝ) :=
    funext zRotation_single_zero
  rw [hfun, zRotation_single_one]
  exact ((Real.hasDerivAt_cos α).smul_const (EuclideanSpace.single 0 (1 : ℝ))).add
    ((Real.hasDerivAt_sin α).smul_const (EuclideanSpace.single 1 (1 : ℝ)))

/-- Exact squared chord length between two rotated unit vectors in the horizontal plane. -/
theorem norm_zRotation_single_zero_sub_sq (α β : ℝ) :
    ‖zRotation α (EuclideanSpace.single 0 (1 : ℝ)) -
        zRotation β (EuclideanSpace.single 0 (1 : ℝ))‖ ^ 2 =
      2 * (1 - Real.cos (α - β)) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub, Pi.sub_apply,
    zRotation_apply_zero, zRotation_apply_one, zRotation_apply_two, PiLp.single_apply,
    Fin.isValue]
  norm_num
  rw [Real.cos_sub]
  have hα := Real.cos_sq_add_sin_sq α
  have hβ := Real.cos_sq_add_sin_sq β
  nlinarith

/-- Every horizontally rotated vector `zRotation α e₀` is orthogonal to the rotation axis `e₂`. -/
theorem inner_zRotation_single_zero_single_two (α : ℝ) :
    ⟪zRotation α (EuclideanSpace.single 0 (1 : ℝ)), EuclideanSpace.single 2 (1 : ℝ)⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_single_right]

private theorem two_sub_two_cos_le_sq (t : ℝ) : 2 * (1 - Real.cos t) ≤ t ^ 2 := by
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul' (t / 2)
    have hcs := Real.cos_sq_add_sin_sq (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h
    nlinarith
  have hsin : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    have hsq := sq_le_sq.mpr (Real.abs_sin_le_abs (x := t / 2))
    simpa [sq_abs] using hsq
  nlinarith

private theorem trig_remainder_sq_le (t : ℝ) :
    2 - 2 * Real.cos t - 2 * t * Real.sin t + t ^ 2 ≤ t ^ 4 / 4 := by
  suffices hnonneg : ∀ s : ℝ, 0 ≤ s →
      0 ≤ s ^ 4 / 4 - (2 - 2 * Real.cos s - 2 * s * Real.sin s + s ^ 2) by
    rcases le_total 0 t with ht | ht
    · linarith [hnonneg t ht]
    · have h := hnonneg (-t) (neg_nonneg.mpr ht)
      rw [Real.cos_neg, Real.sin_neg] at h
      linarith
  intro s hs
  let f : ℝ → ℝ := fun u ↦ u ^ 4 / 4 - (2 - 2 * Real.cos u - 2 * u * Real.sin u + u ^ 2)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (u ^ 3 - 2 * u * (1 - Real.cos u)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 4) (u ^ 3) u := by
      convert (hasDerivAt_pow 4 u).div_const 4 using 1; ring
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * Real.cos u) (-(2 * Real.sin u)) u := by
      convert (Real.hasDerivAt_cos u).const_mul 2 using 1; ring
    have h3 : HasDerivAt (fun u : ℝ ↦ 2 * u * Real.sin u)
        (2 * Real.sin u + 2 * u * Real.cos u) u := by
      have hu : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      exact hu.mul (Real.hasDerivAt_sin u)
    have h4 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have hsub := ((hasDerivAt_const u (2 : ℝ)).sub h2).sub h3 |>.add h4
    convert h1.sub hsub using 1; ring
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hf_deriv u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [(hf_deriv u).deriv]
    have hle := two_sub_two_cos_le_sq u
    nlinarith [le_of_lt hu]
  have hf0 : f 0 = 0 := by simp [f]
  have hle : f 0 ≤ f s := hf_mono (by simp) hs hs
  simpa [f, hf0] using hle

/-- Second-order linear approximation bound for the rotating unit vector `zRotation t e₀`:
`‖zRotation t e₀ - e₀ - t • e₁‖ ≤ t² / 2` for every `t ∈ ℝ`. -/
theorem norm_zRotation_single_zero_sub_linear_le (t : ℝ) :
    ‖zRotation t (EuclideanSpace.single 0 (1 : ℝ)) -
        EuclideanSpace.single 0 (1 : ℝ) -
        t • EuclideanSpace.single 1 (1 : ℝ)‖ ≤ t ^ 2 / 2 := by
  have hsq :
      ‖zRotation t (EuclideanSpace.single 0 (1 : ℝ)) -
          EuclideanSpace.single 0 (1 : ℝ) -
          t • EuclideanSpace.single 1 (1 : ℝ)‖ ^ 2 ≤ (t ^ 2 / 2) ^ 2 := by
    have hnorm :
        ‖zRotation t (EuclideanSpace.single 0 (1 : ℝ)) -
            EuclideanSpace.single 0 (1 : ℝ) -
            t • EuclideanSpace.single 1 (1 : ℝ)‖ ^ 2 =
          2 - 2 * Real.cos t - 2 * t * Real.sin t + t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zRotation_apply_zero, zRotation_apply_one,
        zRotation_apply_two, PiLp.single_apply, Fin.isValue]
      norm_num
      have hcs := Real.cos_sq_add_sin_sq t
      nlinarith
    rw [hnorm]
    linarith [trig_remainder_sq_le t]
  nlinarith [norm_nonneg (zRotation t (EuclideanSpace.single 0 (1 : ℝ)) -
      EuclideanSpace.single 0 (1 : ℝ) - t • EuclideanSpace.single 1 (1 : ℝ)),
    sq_nonneg t]

/-! #### Nontrivial Eigenvalue Witnesses in Three Dimensions -/

/-- Explicit tangential (parallel) eigenvalue evaluation on `EuclideanSpace ℝ (Fin 3)`:
`K(e₂) e₂ = (2π)⁻¹ • e₂`. -/
theorem dipoleKernel_single_two_apply_single_two :
    dipoleKernel (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      (2 * Real.pi)⁻¹ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have he2_norm : ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  rw [dipoleKernel_apply_eq_projParallel, projParallel_apply_self, he2_norm]
  have hsub : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) -
      (3 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) =
      (-2 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by module
  rw [hsub, smul_smul]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]; ring

/-- Explicit normal (perpendicular) eigenvalue evaluation on `EuclideanSpace ℝ (Fin 3)`:
`K(e₂) e₀ = -(4π)⁻¹ • e₀`. -/
theorem dipoleKernel_single_two_apply_single_zero :
    dipoleKernel (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      (-(4 * Real.pi)⁻¹) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  have he2_norm : ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  have horth : ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ)⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_single_right]
  rw [dipoleKernel_apply_eq_projParallel, projParallel_apply_of_inner_zero horth, he2_norm]
  simp

/-- Non-vacuity witness: the tangential eigenvalue image `K(e₂) e₂` is nonzero. -/
theorem dipoleKernel_single_two_apply_single_two_ne_zero :
    dipoleKernel (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ≠ 0 := by
  rw [dipoleKernel_single_two_apply_single_two]
  refine smul_ne_zero (inv_ne_zero (by positivity)) fun h ↦ ?_
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h
  simp at h2

/-- Non-vacuity witness: the normal eigenvalue image `K(e₂) e₀` is nonzero. -/
theorem dipoleKernel_single_two_apply_single_zero_ne_zero :
    dipoleKernel (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ 0 := by
  rw [dipoleKernel_single_two_apply_single_zero]
  refine smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by positivity))) fun h ↦ ?_
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
  simp at h0

/-- Positive quadratic-form witness along the parallel axis: `⟪e₂, K(e₂) e₂⟫ > 0`. -/
theorem inner_single_two_dipoleKernel_pos :
    0 < ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
      dipoleKernel (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))⟫_ℝ := by
  rw [dipoleKernel_single_two_apply_single_two, inner_smul_right,
    EuclideanSpace.inner_single_right]
  simp [Real.pi_pos]

/-- Negative quadratic-form witness along a perpendicular axis: `⟪e₀, K(e₂) e₀⟫ < 0`. -/
theorem inner_single_zero_dipoleKernel_neg :
    ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
      dipoleKernel (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))⟫_ℝ < 0 := by
  rw [dipoleKernel_single_two_apply_single_zero, inner_smul_right,
    EuclideanSpace.inner_single_right]
  simp [Real.pi_pos]

end EuclideanThree

end Electromagnetism
