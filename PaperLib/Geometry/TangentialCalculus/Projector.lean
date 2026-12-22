/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Tangential and Normal Projectors in Tangential Differential Calculus

This module develops the pointwise algebraic and Euclidean metric foundations of Tangential
Differential Calculus (TDC) on surfaces in $\mathbb{R}^3$, following Delfour–Zolésio.

Given a unit normal vector `n : Fin 3 → ℝ`, the tangential projector `tangentProj n = 1 - n ⊗ n`
and the normal projector `normalProj n = n ⊗ n` decompose ambient vectors and second-order tensors
into tangential (in-plane) and normal components. We establish their algebraic laws, the boundary
conormal and orthonormal triad expansion, explicit (parametrized) and implicit (level-set) unit
normal constructions, in-plane and Weingarten-type tensor characterizations, Frobenius inner product
bridges via `TauCeti.Analysis.Matrix.Frobenius`, coordinate bridges to `EuclideanSpace ℝ (Fin 3)`,
the principal tangent eigenbasis and spectral decomposition for `IsWeingartenMatrix`, and the
equivalence and tubular `Metric.infDist` bridges between `IsSignedDistanceAt` and
`EuclideanGeometry.IsEikonalOn`.

## Main declarations

* `TangentialCalculus.vecMulVec_mulVec_real`, `TangentialCalculus.vecMulVec_mul_vecMulVec_real`:
  outer-product (`Matrix.vecMulVec`) identities over `ℝ`.
* `TangentialCalculus.IsUnitNormal`, `TangentialCalculus.conormal`,
  `TangentialCalculus.orthonormal_triad_expansion`: unit normals, boundary conormals, and triad
  expansion in $\mathbb{R}^3$.
* `TangentialCalculus.explicitUnitNormal`, `TangentialCalculus.implicitUnitNormal`: unit normal
  constructions from a surface Jacobian matrix or a nonvanishing level-set gradient.
* `TangentialCalculus.tangentProj`, `TangentialCalculus.normalProj`: tangential and normal
  projection matrices with symmetry, idempotence, orthogonality, and trace identities.
* `TangentialCalculus.IsTangentialVec`, `TangentialCalculus.IsInPlaneTensor`,
  `TangentialCalculus.IsWeingartenMatrix`: tangential vectors, in-plane tensors (with sandwich
  characterization `P * A * P = A`), and symmetric Weingarten-type matrices.
* `TangentialCalculus.frobenius_inner_eq_trace_transpose_mul`,
  `TangentialCalculus.frobenius_inner_vecMulVec`,
  `TangentialCalculus.frobenius_inner_tangentProj_left`,
  `TangentialCalculus.frobenius_inner_tangentProj_right`,
  `TangentialCalculus.frobenius_inner_sandwich_eq_of_isInPlaneTensor`: bridges to
  `TauCeti.Analysis.Matrix.Frobenius`.
* `TangentialCalculus.toEuclidean3`, `TangentialCalculus.ofEuclidean3`,
  `TangentialCalculus.inner_toEuclidean3_eq_dotProduct`,
  `TangentialCalculus.norm_toEuclidean3_eq_sqrt_dotProduct`,
  `TangentialCalculus.isUnitNormal_iff_norm_toEuclidean3_eq_one`: bridges between `Fin 3 → ℝ` and
  `EuclideanSpace ℝ (Fin 3)`.
* `TangentialCalculus.IsWeingartenMatrix.det_eq_zero`,
  `TangentialCalculus.IsWeingartenMatrix.exists_ne_zero_mulVec_eq_zero`,
  `TangentialCalculus.exists_tangential_eigenbasis`: singularity and principal tangent spectral
  decomposition for symmetric in-plane `3 × 3` matrices.
* `TangentialCalculus.IsSignedDistanceAt`,
  `TangentialCalculus.forall_isSignedDistanceAt_iff_isEikonalOn`,
  `TangentialCalculus.abs_eq_infDist_of_isEikonalOn_openTube`,
  `TangentialCalculus.abs_eq_infDist_of_contDiffOn_two_openTube`,
  `TangentialCalculus.abs_eq_infDist_of_forall_isSignedDistanceAt`: pointwise eikonal unit-gradient
  condition and Euclidean tubular `Metric.infDist` bridges.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace TangentialCalculus

/-! ### Outer-product (`Matrix.vecMulVec`) identities over `ℝ` -/

section VecMulVec

/-- Right action of a real outer product `Matrix.vecMulVec u v` on a vector `w`. -/
@[simp] theorem vecMulVec_mulVec_real {m n : Type*} [Fintype n] (u : m → ℝ) (v w : n → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (dotProduct v w) • u := by
  simpa [MulOpposite.op_smul] using Matrix.vecMulVec_mulVec u v w

/-- Matrix product of two real outer products scales by the inner dot product. -/
@[simp] theorem vecMulVec_mul_vecMulVec_real {m n p : Type*} [Fintype n]
    (u : m → ℝ) (v w : n → ℝ) (z : p → ℝ) :
    Matrix.vecMulVec u v * Matrix.vecMulVec w z = (dotProduct v w) • Matrix.vecMulVec u z := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

end VecMulVec

/-! ### Unit normals and boundary conormals in `ℝ³` -/

section UnitNormal

/-- A vector `n : Fin 3 → ℝ` is a unit normal if its Euclidean squared length `n ⬝ᵥ n` is `1`. -/
def IsUnitNormal (n : Fin 3 → ℝ) : Prop := dotProduct n n = 1

theorem isUnitNormal_def (n : Fin 3 → ℝ) : IsUnitNormal n ↔ dotProduct n n = 1 := Iff.rfl

@[simp] theorem isUnitNormal_iff (n : Fin 3 → ℝ) : IsUnitNormal n ↔ dotProduct n n = 1 := Iff.rfl

/-- A unit normal vector satisfies `n ⬝ᵥ n = 1`. -/
theorem IsUnitNormal.dotProduct_self {n : Fin 3 → ℝ} (hn : IsUnitNormal n) : dotProduct n n = 1 :=
  hn

/-- A unit normal vector is nonzero. -/
theorem IsUnitNormal.ne_zero {n : Fin 3 → ℝ} (hn : IsUnitNormal n) : n ≠ 0 := fun h0 ↦ by
  rw [isUnitNormal_def, h0, dotProduct_zero] at hn; exact zero_ne_one hn

/-- The negation of a unit normal vector is again a unit normal vector. -/
theorem IsUnitNormal.neg {n : Fin 3 → ℝ} (hn : IsUnitNormal n) : IsUnitNormal (-n) := by
  rw [isUnitNormal_def, neg_dotProduct, dotProduct_neg, neg_neg]; exact hn

/-- The Euclidean norm `Real.sqrt (n ⬝ᵥ n)` of a unit normal is `1`. -/
theorem IsUnitNormal.sqrt_dotProduct {n : Fin 3 → ℝ} (hn : IsUnitNormal n) :
    Real.sqrt (dotProduct n n) = 1 := by rw [hn.dotProduct_self, Real.sqrt_one]

private lemma dotProduct_self_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
    fun h0 ↦ hv (dotProduct_self_eq_zero.mp h0.symm)

private lemma isUnitNormal_normalize {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    IsUnitNormal ((Real.sqrt (dotProduct v v))⁻¹ • v) := by
  have hpos : 0 < dotProduct v v := dotProduct_self_pos_of_ne_zero hv
  set r := Real.sqrt (dotProduct v v)
  have hne : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  change IsUnitNormal (r⁻¹ • v)
  rw [isUnitNormal_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← show r * r = dotProduct v v from Real.mul_self_sqrt hpos.le]
  field_simp [hne]

/-- The boundary conormal vector `n × t` associated with a surface unit normal `n` and a boundary
unit tangent vector `t`. -/
def conormal (n t : Fin 3 → ℝ) : Fin 3 → ℝ := crossProduct n t

theorem conormal_def (n t : Fin 3 → ℝ) : conormal n t = crossProduct n t := rfl

@[simp] theorem dotProduct_normal_conormal (n t : Fin 3 → ℝ) : dotProduct n (conormal n t) = 0 :=
  dot_self_cross n t

@[simp] theorem dotProduct_conormal_normal (n t : Fin 3 → ℝ) : dotProduct (conormal n t) n = 0 :=
  by rw [dotProduct_comm, dotProduct_normal_conormal]

@[simp] theorem dotProduct_tangent_conormal (n t : Fin 3 → ℝ) : dotProduct t (conormal n t) = 0 :=
  dot_cross_self n t

@[simp] theorem dotProduct_conormal_tangent (n t : Fin 3 → ℝ) : dotProduct (conormal n t) t = 0 :=
  by rw [dotProduct_comm, dotProduct_tangent_conormal]

@[simp] theorem conormal_neg_left (n t : Fin 3 → ℝ) : conormal (-n) t = -conormal n t := by
  rw [conormal_def, conormal_def, map_neg, LinearMap.neg_apply]

@[simp] theorem conormal_neg_right (n t : Fin 3 → ℝ) : conormal n (-t) = -conormal n t :=
  map_neg (crossProduct n) t

/-- Swapping `n` and `t` negates the conormal. -/
theorem conormal_swap (n t : Fin 3 → ℝ) : conormal t n = -conormal n t := (cross_anticomm n t).symm

/-- If `n` and `t` are orthogonal unit vectors, then their conormal `conormal n t` is a unit
vector. -/
theorem isUnitNormal_conormal {n t : Fin 3 → ℝ}
    (hn : IsUnitNormal n) (ht : IsUnitNormal t) (hnt : dotProduct n t = 0) :
    IsUnitNormal (conormal n t) := by
  rw [isUnitNormal_def, conormal_def, cross_dot_cross, hn.dotProduct_self,
    ht.dotProduct_self, hnt, mul_one, zero_mul, sub_zero]

/-- **Orthonormal triad expansion in `ℝ³`**: for orthogonal unit vectors `n` and `t` with
conormal `c = conormal n t`, every vector `v : Fin 3 → ℝ` decomposes as
`v = (v ⬝ᵥ t) • t + (v ⬝ᵥ c) • c + (v ⬝ᵥ n) • n`. -/
theorem orthonormal_triad_expansion {n t : Fin 3 → ℝ}
    (hn : IsUnitNormal n) (ht : IsUnitNormal t) (hnt : dotProduct n t = 0) (v : Fin 3 → ℝ) :
    v = (dotProduct v t) • t + (dotProduct v (conormal n t)) • conormal n t +
      (dotProduct v n) • n := by
  have htn : dotProduct t n = 0 := by rw [dotProduct_comm, hnt]
  have h2 : crossProduct (crossProduct n t) (crossProduct (crossProduct n t) v) =
      (dotProduct (crossProduct n t) v) • crossProduct n t -
        (dotProduct (crossProduct n t) (crossProduct n t)) • v :=
    cross_cross_eq_smul_sub_smul' (crossProduct n t) (crossProduct n t) v
  have hc_norm : dotProduct (crossProduct n t) (crossProduct n t) = 1 :=
    isUnitNormal_conormal hn ht hnt
  have hcv : crossProduct (crossProduct n t) v = (dotProduct n v) • t - (dotProduct t v) • n :=
    cross_cross_eq_smul_sub_smul n t v
  have hcc : crossProduct (crossProduct n t) (crossProduct (crossProduct n t) v) =
      (dotProduct n v) • crossProduct (crossProduct n t) t -
        (dotProduct t v) • crossProduct (crossProduct n t) n := by
    rw [hcv, map_sub, map_smul, map_smul]
  have hct : crossProduct (crossProduct n t) t = -n := by
    rw [cross_cross_eq_smul_sub_smul, hnt, ht.dotProduct_self, zero_smul, one_smul, zero_sub]
  have hcn : crossProduct (crossProduct n t) n = t := by
    rw [cross_cross_eq_smul_sub_smul, hn.dotProduct_self, htn, one_smul, zero_smul, sub_zero]
  rw [hct, hcn, smul_neg] at hcc
  rw [hc_norm, one_smul] at h2
  have hsub : (dotProduct (crossProduct n t) v) • crossProduct n t - v =
      -((dotProduct n v) • n) - (dotProduct t v) • t := h2.symm.trans hcc
  have hsolve : v = (dotProduct t v) • t + (dotProduct (crossProduct n t) v) • crossProduct n t +
      (dotProduct n v) • n := by
    have hstep := congrArg (fun x ↦ v + x + (dotProduct n v) • n + (dotProduct t v) • t) hsub
    abel_nf at hstep ⊢
    exact hstep.symm
  rw [conormal_def, dotProduct_comm v t, dotProduct_comm v (crossProduct n t),
    dotProduct_comm v n]
  exact hsolve

/-- Unit normal vector for a parametrized surface with Jacobian `J : Matrix (Fin 3) (Fin 2) ℝ`,
defined by normalizing the cross product of the two tangent columns of `J`. -/
noncomputable def explicitUnitNormal (J : Matrix (Fin 3) (Fin 2) ℝ) : Fin 3 → ℝ :=
  let c := crossProduct (fun i ↦ J i 0) (fun i ↦ J i 1)
  (Real.sqrt (dotProduct c c))⁻¹ • c

theorem explicitUnitNormal_def (J : Matrix (Fin 3) (Fin 2) ℝ) :
    explicitUnitNormal J =
      (Real.sqrt (dotProduct (crossProduct (fun i ↦ J i 0) (fun i ↦ J i 1))
        (crossProduct (fun i ↦ J i 0) (fun i ↦ J i 1))))⁻¹ •
        crossProduct (fun i ↦ J i 0) (fun i ↦ J i 1) :=
  rfl

/-- If the tangent columns of a surface Jacobian `J` have nonzero cross product, then
`explicitUnitNormal J` is a unit normal vector. -/
theorem isUnitNormal_explicitUnitNormal {J : Matrix (Fin 3) (Fin 2) ℝ}
    (hJ : crossProduct (fun i ↦ J i 0) (fun i ↦ J i 1) ≠ 0) :
    IsUnitNormal (explicitUnitNormal J) :=
  isUnitNormal_normalize hJ

@[simp] theorem dotProduct_col0_explicitUnitNormal (J : Matrix (Fin 3) (Fin 2) ℝ) :
    dotProduct (fun i ↦ J i 0) (explicitUnitNormal J) = 0 := by
  rw [explicitUnitNormal_def, dotProduct_smul, dot_self_cross, smul_zero]

@[simp] theorem dotProduct_col1_explicitUnitNormal (J : Matrix (Fin 3) (Fin 2) ℝ) :
    dotProduct (fun i ↦ J i 1) (explicitUnitNormal J) = 0 := by
  rw [explicitUnitNormal_def, dotProduct_smul, dot_cross_self, smul_zero]

/-- `explicitUnitNormal J` is orthogonal to both tangent columns `fun i ↦ J i j` (`j : Fin 2`). -/
theorem dotProduct_col_explicitUnitNormal (J : Matrix (Fin 3) (Fin 2) ℝ) (j : Fin 2) :
    dotProduct (fun i ↦ J i j) (explicitUnitNormal J) = 0 := by
  fin_cases j
  · exact dotProduct_col0_explicitUnitNormal J
  · exact dotProduct_col1_explicitUnitNormal J

/-- Unit normal vector for an implicitly defined surface given a gradient vector `g : Fin 3 → ℝ`,
defined by normalizing `g`. -/
noncomputable def implicitUnitNormal (g : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (dotProduct g g))⁻¹ • g

theorem implicitUnitNormal_def (g : Fin 3 → ℝ) :
    implicitUnitNormal g = (Real.sqrt (dotProduct g g))⁻¹ • g := rfl

/-- If `g ≠ 0`, then `implicitUnitNormal g` is a unit normal vector. -/
theorem isUnitNormal_implicitUnitNormal {g : Fin 3 → ℝ} (hg : g ≠ 0) :
    IsUnitNormal (implicitUnitNormal g) := isUnitNormal_normalize hg

theorem implicitUnitNormal_of_isUnitNormal {n : Fin 3 → ℝ} (hn : IsUnitNormal n) :
    implicitUnitNormal n = n := by
  rw [implicitUnitNormal_def, hn.sqrt_dotProduct, inv_one, one_smul]

@[simp] theorem implicitUnitNormal_neg (g : Fin 3 → ℝ) :
    implicitUnitNormal (-g) = -implicitUnitNormal g := by
  rw [implicitUnitNormal_def, implicitUnitNormal_def, neg_dotProduct, dotProduct_neg, neg_neg,
    smul_neg]

end UnitNormal

/-! ### Tangential and normal projectors -/

section Projectors

/-- The tangential projection matrix `P = I - n ⊗ n` onto the tangent plane orthogonal to `n`. -/
def tangentProj (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1 - Matrix.vecMulVec n n

/-- The normal projection matrix `Q = n ⊗ n` onto the normal line spanned by `n`. -/
def normalProj (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec n n

theorem tangentProj_def (n : Fin 3 → ℝ) : tangentProj n = 1 - Matrix.vecMulVec n n := rfl

theorem normalProj_def (n : Fin 3 → ℝ) : normalProj n = Matrix.vecMulVec n n := rfl

@[simp] theorem normalProj_apply (n : Fin 3 → ℝ) (i j : Fin 3) : normalProj n i j = n i * n j := rfl

@[simp] theorem tangentProj_apply (n : Fin 3 → ℝ) (i j : Fin 3) :
    tangentProj n i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - n i * n j := rfl

@[simp] theorem tangentProj_add_normalProj (n : Fin 3 → ℝ) : tangentProj n + normalProj n = 1 :=
  sub_add_cancel 1 (Matrix.vecMulVec n n)

@[simp] theorem normalProj_add_tangentProj (n : Fin 3 → ℝ) : normalProj n + tangentProj n = 1 := by
  rw [add_comm, tangentProj_add_normalProj]

/-- The normal projector is the complement of the tangential projector: `Q = I - P`. -/
theorem normalProj_eq_one_sub_tangentProj (n : Fin 3 → ℝ) : normalProj n = 1 - tangentProj n := by
  rw [tangentProj_def, sub_sub_cancel, normalProj_def]

/-- The tangential projector is the complement of the normal projector: `P = I - Q`. -/
theorem tangentProj_eq_one_sub_normalProj (n : Fin 3 → ℝ) : tangentProj n = 1 - normalProj n := rfl

@[simp] theorem normalProj_neg (n : Fin 3 → ℝ) : normalProj (-n) = normalProj n := by
  rw [normalProj_def, neg_vecMulVec, vecMulVec_neg, neg_neg, normalProj_def]

@[simp] theorem tangentProj_neg (n : Fin 3 → ℝ) : tangentProj (-n) = tangentProj n := by
  rw [tangentProj_eq_one_sub_normalProj, normalProj_neg, tangentProj_eq_one_sub_normalProj]

@[simp] theorem transpose_normalProj (n : Fin 3 → ℝ) : (normalProj n)ᵀ = normalProj n :=
  Matrix.transpose_vecMulVec n n

@[simp] theorem transpose_tangentProj (n : Fin 3 → ℝ) : (tangentProj n)ᵀ = tangentProj n := by
  rw [tangentProj_eq_one_sub_normalProj, transpose_sub, transpose_one, transpose_normalProj]

@[simp] theorem normalProj_mulVec (n v : Fin 3 → ℝ) : normalProj n *ᵥ v = (dotProduct n v) • n :=
  vecMulVec_mulVec_real n n v

@[simp] theorem tangentProj_mulVec (n v : Fin 3 → ℝ) :
    tangentProj n *ᵥ v = v - (dotProduct n v) • n := by
  rw [tangentProj_eq_one_sub_normalProj, sub_mulVec, one_mulVec, normalProj_mulVec]

theorem tangentProj_mulVec_add_normalProj_mulVec (n v : Fin 3 → ℝ) :
    tangentProj n *ᵥ v + normalProj n *ᵥ v = v := by
  rw [← add_mulVec, tangentProj_add_normalProj, one_mulVec]

/-- For a unit normal `n`, `normalProj n` is idempotent: `Q * Q = Q`. -/
theorem normalProj_mul_normalProj {n : Fin 3 → ℝ} (hn : IsUnitNormal n) :
    normalProj n * normalProj n = normalProj n := by
  rw [normalProj_def, vecMulVec_mul_vecMulVec_real, hn.dotProduct_self, one_smul]

/-- For a unit normal `n`, `tangentProj n` and `normalProj n` are orthogonal: `P * Q = 0`. -/
theorem tangentProj_mul_normalProj {n : Fin 3 → ℝ} (hn : IsUnitNormal n) :
    tangentProj n * normalProj n = 0 := by
  rw [tangentProj_eq_one_sub_normalProj, sub_mul, one_mul, normalProj_mul_normalProj hn, sub_self]

/-- For a unit normal `n`, `normalProj n` and `tangentProj n` are orthogonal: `Q * P = 0`. -/
theorem normalProj_mul_tangentProj {n : Fin 3 → ℝ} (hn : IsUnitNormal n) :
    normalProj n * tangentProj n = 0 := by
  rw [tangentProj_eq_one_sub_normalProj, mul_sub, mul_one, normalProj_mul_normalProj hn, sub_self]

/-- For a unit normal `n`, `tangentProj n` is idempotent: `P * P = P`. -/
theorem tangentProj_mul_tangentProj {n : Fin 3 → ℝ} (hn : IsUnitNormal n) :
    tangentProj n * tangentProj n = tangentProj n := by
  rw [tangentProj_eq_one_sub_normalProj, sub_mul, one_mul, ← tangentProj_eq_one_sub_normalProj,
    normalProj_mul_tangentProj hn, sub_zero]

/-- For a unit normal `n`, `normalProj n` fixes `n`: `Q *ᵥ n = n`. -/
theorem normalProj_mulVec_self {n : Fin 3 → ℝ} (hn : IsUnitNormal n) : normalProj n *ᵥ n = n := by
  rw [normalProj_mulVec, hn.dotProduct_self, one_smul]

/-- For a unit normal `n`, `tangentProj n` annihilates `n`: `P *ᵥ n = 0`. -/
theorem tangentProj_mulVec_self {n : Fin 3 → ℝ} (hn : IsUnitNormal n) :
    tangentProj n *ᵥ n = 0 := by rw [tangentProj_mulVec, hn.dotProduct_self, one_smul, sub_self]

/-- For a unit normal `n`, `n ⬝ᵥ (P *ᵥ v) = 0` for every vector `v`. -/
theorem dotProduct_self_tangentProj_mulVec {n : Fin 3 → ℝ} (hn : IsUnitNormal n) (v : Fin 3 → ℝ) :
    dotProduct n (tangentProj n *ᵥ v) = 0 := by
  rw [tangentProj_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hn.dotProduct_self,
    mul_one, sub_self]

/-- Symmetry of `tangentProj n` with respect to `dotProduct`. -/
theorem dotProduct_tangentProj_mulVec (n u v : Fin 3 → ℝ) :
    dotProduct u (tangentProj n *ᵥ v) = dotProduct (tangentProj n *ᵥ u) v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_tangentProj]

/-- Symmetry of `normalProj n` with respect to `dotProduct`. -/
theorem dotProduct_normalProj_mulVec (n u v : Fin 3 → ℝ) :
    dotProduct u (normalProj n *ᵥ v) = dotProduct (normalProj n *ᵥ u) v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_normalProj]

/-- For a unit normal `n`, the tangential and normal projections of any two vectors are
orthogonal. -/
theorem dotProduct_tangentProj_mulVec_normalProj_mulVec {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (u v : Fin 3 → ℝ) : dotProduct (tangentProj n *ᵥ u) (normalProj n *ᵥ v) = 0 := by
  rw [← dotProduct_tangentProj_mulVec, mulVec_mulVec, tangentProj_mul_normalProj hn, zero_mulVec,
    dotProduct_zero]

@[simp] theorem trace_normalProj (n : Fin 3 → ℝ) : (normalProj n).trace = dotProduct n n :=
  Matrix.trace_vecMulVec n n

/-- For a unit normal `n`, the trace of `normalProj n` is `1`. -/
theorem trace_normalProj_eq_one {n : Fin 3 → ℝ} (hn : IsUnitNormal n) : (normalProj n).trace = 1 :=
  (trace_normalProj n).trans hn.dotProduct_self

@[simp] theorem trace_tangentProj (n : Fin 3 → ℝ) : (tangentProj n).trace = 3 - dotProduct n n := by
  rw [tangentProj_eq_one_sub_normalProj, trace_sub, trace_one, Fintype.card_fin, trace_normalProj]
  norm_num

/-- For a unit normal `n`, the trace of `tangentProj n` is `2`. -/
theorem trace_tangentProj_eq_two {n : Fin 3 → ℝ} (hn : IsUnitNormal n) :
    (tangentProj n).trace = 2 := by rw [trace_tangentProj, hn.dotProduct_self]; norm_num

end Projectors

/-! ### Tangential vectors, in-plane tensors, and Weingarten-type matrices -/

section TangentialObjects

/-- A vector `v : Fin 3 → ℝ` is tangential with respect to `n` if `n ⬝ᵥ v = 0`. -/
def IsTangentialVec (n v : Fin 3 → ℝ) : Prop := dotProduct n v = 0

theorem isTangentialVec_def (n v : Fin 3 → ℝ) : IsTangentialVec n v ↔ dotProduct n v = 0 :=
  Iff.rfl

@[simp]
theorem isTangentialVec_iff (n v : Fin 3 → ℝ) : IsTangentialVec n v ↔ dotProduct n v = 0 :=
  Iff.rfl

theorem isTangentialVec_zero (n : Fin 3 → ℝ) : IsTangentialVec n 0 := dotProduct_zero n

/-- Tangential vectors are closed under addition. -/
theorem IsTangentialVec.add {n u v : Fin 3 → ℝ}
    (hu : IsTangentialVec n u) (hv : IsTangentialVec n v) : IsTangentialVec n (u + v) := by
  rw [isTangentialVec_def, dotProduct_add, hu, hv, add_zero]

/-- Tangential vectors are closed under negation. -/
theorem IsTangentialVec.neg {n v : Fin 3 → ℝ} (hv : IsTangentialVec n v) :
    IsTangentialVec n (-v) := by
  rw [isTangentialVec_def, dotProduct_neg, hv, neg_zero]

/-- Tangential vectors are closed under scalar multiplication. -/
theorem IsTangentialVec.smul {n v : Fin 3 → ℝ} (c : ℝ) (hv : IsTangentialVec n v) :
    IsTangentialVec n (c • v) := by rw [isTangentialVec_def, dotProduct_smul, hv, smul_zero]

theorem isTangentialVec_conormal (n t : Fin 3 → ℝ) : IsTangentialVec n (conormal n t) :=
  dotProduct_normal_conormal n t

/-- A tangential vector is fixed by `tangentProj n`. -/
theorem tangentProj_mulVec_eq_self {n v : Fin 3 → ℝ} (hv : IsTangentialVec n v) :
    tangentProj n *ᵥ v = v := by rw [tangentProj_mulVec, hv, zero_smul, sub_zero]

/-- A tangential vector is annihilated by `normalProj n`. -/
theorem normalProj_mulVec_eq_zero {n v : Fin 3 → ℝ} (hv : IsTangentialVec n v) :
    normalProj n *ᵥ v = 0 := by rw [normalProj_mulVec, hv, zero_smul]

/-- For a unit normal `n`, `tangentProj n *ᵥ v` is always tangential. -/
theorem isTangentialVec_tangentProj_mulVec {n : Fin 3 → ℝ} (hn : IsUnitNormal n) (v : Fin 3 → ℝ) :
    IsTangentialVec n (tangentProj n *ᵥ v) := dotProduct_self_tangentProj_mulVec hn v

/-- For a unit normal `n`, `v` is tangential if and only if `tangentProj n *ᵥ v = v`. -/
theorem isTangentialVec_iff_tangentProj_mulVec_eq_self {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (v : Fin 3 → ℝ) : IsTangentialVec n v ↔ tangentProj n *ᵥ v = v :=
  ⟨tangentProj_mulVec_eq_self, fun hv ↦ hv ▸ isTangentialVec_tangentProj_mulVec hn v⟩

/-- For a unit normal `n`, `v` is tangential if and only if `normalProj n *ᵥ v = 0`. -/
theorem isTangentialVec_iff_normalProj_mulVec_eq_zero {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (v : Fin 3 → ℝ) : IsTangentialVec n v ↔ normalProj n *ᵥ v = 0 := by
  refine ⟨normalProj_mulVec_eq_zero, fun hv ↦ ?_⟩
  rw [normalProj_mulVec, smul_eq_zero] at hv; exact hv.resolve_right hn.ne_zero

/-- A second-order tensor `A : Matrix (Fin 3) (Fin 3) ℝ` is in-plane (tangential) with respect to
`n` if `A *ᵥ n = 0` and `Aᵀ *ᵥ n = 0`. -/
def IsInPlaneTensor (n : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A *ᵥ n = 0 ∧ Aᵀ *ᵥ n = 0

theorem isInPlaneTensor_def (n : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsInPlaneTensor n A ↔ A *ᵥ n = 0 ∧ Aᵀ *ᵥ n = 0 := Iff.rfl

@[simp] theorem isInPlaneTensor_iff (n : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsInPlaneTensor n A ↔ A *ᵥ n = 0 ∧ Aᵀ *ᵥ n = 0 := Iff.rfl

/-- An in-plane tensor annihilates `normalProj n` on the right: `A * Q = 0`. -/
theorem IsInPlaneTensor.mul_normalProj_eq_zero {n : Fin 3 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsInPlaneTensor n A) : A * normalProj n = 0 := by
  rw [normalProj_def, Matrix.mul_vecMulVec, hA.1, zero_vecMulVec]

/-- An in-plane tensor annihilates `normalProj n` on the left: `Q * A = 0`. -/
theorem IsInPlaneTensor.normalProj_mul_eq_zero {n : Fin 3 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsInPlaneTensor n A) : normalProj n * A = 0 := by
  rw [normalProj_def, Matrix.vecMulVec_mul, ← mulVec_transpose, hA.2, vecMulVec_zero]

/-- For an in-plane tensor `A`, `A * tangentProj n = A`. -/
theorem IsInPlaneTensor.mul_tangentProj_eq_self {n : Fin 3 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsInPlaneTensor n A) : A * tangentProj n = A := by
  rw [tangentProj_eq_one_sub_normalProj, mul_sub, mul_one, hA.mul_normalProj_eq_zero, sub_zero]

/-- For an in-plane tensor `A`, `tangentProj n * A = A`. -/
theorem IsInPlaneTensor.tangentProj_mul_eq_self {n : Fin 3 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsInPlaneTensor n A) : tangentProj n * A = A := by
  rw [tangentProj_eq_one_sub_normalProj, sub_mul, one_mul, hA.normalProj_mul_eq_zero, sub_zero]

/-- For a unit normal `n`, any sandwiched tensor `P * A * P` is in-plane. -/
theorem isInPlaneTensor_sandwich {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (A : Matrix (Fin 3) (Fin 3) ℝ) : IsInPlaneTensor n (tangentProj n * A * tangentProj n) :=
  ⟨by rw [← mulVec_mulVec, tangentProj_mulVec_self hn, mulVec_zero],
    by rw [transpose_mul, transpose_mul, transpose_tangentProj, ← mulVec_mulVec, ← mulVec_mulVec,
        tangentProj_mulVec_self hn, mulVec_zero, mulVec_zero]⟩

/-- **Sandwich characterization of in-plane tensors**: for a unit normal `n`, a tensor `A` is
in-plane if and only if `P * A * P = A`. -/
theorem isInPlaneTensor_iff_sandwich {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsInPlaneTensor n A ↔ tangentProj n * A * tangentProj n = A :=
  ⟨fun hA ↦ by rw [hA.tangentProj_mul_eq_self, hA.mul_tangentProj_eq_self],
    fun hsand ↦ hsand ▸ isInPlaneTensor_sandwich hn A⟩

theorem isInPlaneTensor_zero (n : Fin 3 → ℝ) : IsInPlaneTensor n 0 := by simp [isInPlaneTensor_def]

/-- In-plane tensors are closed under addition. -/
theorem IsInPlaneTensor.add {n : Fin 3 → ℝ} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsInPlaneTensor n A) (hB : IsInPlaneTensor n B) : IsInPlaneTensor n (A + B) :=
  ⟨by rw [add_mulVec, hA.1, hB.1, add_zero],
    by rw [transpose_add, add_mulVec, hA.2, hB.2, add_zero]⟩

/-- In-plane tensors are closed under negation. -/
theorem IsInPlaneTensor.neg {n : Fin 3 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsInPlaneTensor n A) : IsInPlaneTensor n (-A) :=
  ⟨by rw [neg_mulVec, hA.1, neg_zero], by rw [transpose_neg, neg_mulVec, hA.2, neg_zero]⟩

/-- In-plane tensors are closed under subtraction. -/
theorem IsInPlaneTensor.sub {n : Fin 3 → ℝ} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsInPlaneTensor n A) (hB : IsInPlaneTensor n B) : IsInPlaneTensor n (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

/-- In-plane tensors are closed under scalar multiplication. -/
theorem IsInPlaneTensor.smul {n : Fin 3 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} (c : ℝ)
    (hA : IsInPlaneTensor n A) : IsInPlaneTensor n (c • A) :=
  ⟨by rw [smul_mulVec, hA.1, smul_zero], by rw [transpose_smul, smul_mulVec, hA.2, smul_zero]⟩

/-- In-plane tensors are closed under transpose. -/
theorem IsInPlaneTensor.transpose {n : Fin 3 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsInPlaneTensor n A) : IsInPlaneTensor n Aᵀ :=
  ⟨hA.2, by rw [transpose_transpose, hA.1]⟩

/-- In-plane tensors are closed under matrix multiplication. -/
theorem IsInPlaneTensor.mul {n : Fin 3 → ℝ} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsInPlaneTensor n A) (hB : IsInPlaneTensor n B) : IsInPlaneTensor n (A * B) :=
  ⟨by rw [← mulVec_mulVec, hB.1, mulVec_zero],
    by rw [transpose_mul, ← mulVec_mulVec, hA.2, mulVec_zero]⟩

/-- For a unit normal `n`, the tangential projector `tangentProj n` is an in-plane tensor. -/
theorem isInPlaneTensor_tangentProj {n : Fin 3 → ℝ} (hn : IsUnitNormal n) :
    IsInPlaneTensor n (tangentProj n) := by
  rw [isInPlaneTensor_def, transpose_tangentProj]
  exact ⟨tangentProj_mulVec_self hn, tangentProj_mulVec_self hn⟩

/-- A matrix `H : Matrix (Fin 3) (Fin 3) ℝ` is a Weingarten-type matrix with respect to `n` if it
is symmetric (`Hᵀ = H`) and annihilates the normal (`H *ᵥ n = 0`). -/
def IsWeingartenMatrix (n : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Hᵀ = H ∧ H *ᵥ n = 0

theorem isWeingartenMatrix_def (n : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    IsWeingartenMatrix n H ↔ Hᵀ = H ∧ H *ᵥ n = 0 := Iff.rfl

@[simp] theorem isWeingartenMatrix_iff (n : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    IsWeingartenMatrix n H ↔ Hᵀ = H ∧ H *ᵥ n = 0 := Iff.rfl

/-- For a Weingarten-type matrix `H`, its transpose also annihilates `n`. -/
theorem IsWeingartenMatrix.transpose_mulVec_normal {n : Fin 3 → ℝ}
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : IsWeingartenMatrix n H) : Hᵀ *ᵥ n = 0 := by
  rw [hH.1, hH.2]

/-- Every Weingarten-type matrix is an in-plane tensor. -/
theorem IsWeingartenMatrix.isInPlaneTensor {n : Fin 3 → ℝ}
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : IsWeingartenMatrix n H) : IsInPlaneTensor n H :=
  ⟨hH.2, hH.transpose_mulVec_normal⟩

theorem isWeingartenMatrix_zero (n : Fin 3 → ℝ) : IsWeingartenMatrix n 0 := by
  simp [isWeingartenMatrix_def]

/-- For a unit normal `n`, `tangentProj n` is a Weingarten-type matrix. -/
theorem isWeingartenMatrix_tangentProj {n : Fin 3 → ℝ} (hn : IsUnitNormal n) :
    IsWeingartenMatrix n (tangentProj n) :=
  ⟨transpose_tangentProj n, tangentProj_mulVec_self hn⟩

/-- Weingarten-type matrices are closed under addition. -/
theorem IsWeingartenMatrix.add {n : Fin 3 → ℝ} {H₁ H₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (h₁ : IsWeingartenMatrix n H₁) (h₂ : IsWeingartenMatrix n H₂) :
    IsWeingartenMatrix n (H₁ + H₂) :=
  ⟨by rw [transpose_add, h₁.1, h₂.1], by rw [add_mulVec, h₁.2, h₂.2, add_zero]⟩

/-- Weingarten-type matrices are closed under scalar multiplication. -/
theorem IsWeingartenMatrix.smul {n : Fin 3 → ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ} (c : ℝ)
    (hH : IsWeingartenMatrix n H) : IsWeingartenMatrix n (c • H) :=
  ⟨by rw [transpose_smul, hH.1], by rw [smul_mulVec, hH.2, smul_zero]⟩

end TangentialObjects

/-! ### Frobenius inner product bridges (`TauCeti.Analysis.Matrix.Frobenius`) -/

section FrobeniusBridge

/-- Over `ℝ`, the Frobenius inner product `⟪A, B⟫_ℝ` equals `(Aᵀ * B).trace`. -/
theorem frobenius_inner_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

/-- Over `ℝ`, the Frobenius inner product `⟪A, B⟫_ℝ` also equals `(A * Bᵀ).trace`. -/
theorem frobenius_inner_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (A * Bᵀ).trace := by
  rw [frobenius_inner_eq_trace_transpose_mul, Matrix.trace_mul_comm, ← Matrix.trace_transpose,
    transpose_mul, transpose_transpose]

/-- Frobenius inner product of a real outer product `u ⊗ v` with a matrix `A` equals
`u ⬝ᵥ (A *ᵥ v)`. -/
theorem frobenius_inner_vecMulVec {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (v : n → ℝ) (A : Matrix m n ℝ) :
    ⟪Matrix.vecMulVec u v, A⟫_ℝ = dotProduct u (A *ᵥ v) := by
  rw [frobenius_inner_eq_trace_transpose_mul, Matrix.transpose_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]

/-- Left multiplication by `tangentProj n` is self-adjoint for the Frobenius inner product. -/
theorem frobenius_inner_tangentProj_left (n : Fin 3 → ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪tangentProj n * A, B⟫_ℝ = ⟪A, tangentProj n * B⟫_ℝ := by
  rw [frobenius_inner_eq_trace_transpose_mul, frobenius_inner_eq_trace_transpose_mul,
    transpose_mul, transpose_tangentProj, Matrix.mul_assoc]

/-- Right multiplication by `tangentProj n` is self-adjoint for the Frobenius inner product. -/
theorem frobenius_inner_tangentProj_right (n : Fin 3 → ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪A * tangentProj n, B⟫_ℝ = ⟪A, B * tangentProj n⟫_ℝ := by
  rw [frobenius_inner_eq_trace_transpose_mul, frobenius_inner_eq_trace_transpose_mul,
    transpose_mul, transpose_tangentProj, Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]

/-- Contraction with `normalProj n` vanishes against an in-plane tensor:
`⟪normalProj n, B⟫_ℝ = 0` when `IsInPlaneTensor n B`. -/
theorem frobenius_inner_normalProj_eq_zero_of_isInPlaneTensor {n : Fin 3 → ℝ}
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : IsInPlaneTensor n B) : ⟪normalProj n, B⟫_ℝ = 0 := by
  rw [normalProj_def, frobenius_inner_vecMulVec, hB.1, dotProduct_zero]

/-- **In-plane contraction invariance**: if `B` is an in-plane tensor, then contracting any tensor
`A` against `B` agrees with contracting its tangential sandwich `P * A * P` against `B`. -/
theorem frobenius_inner_sandwich_eq_of_isInPlaneTensor {n : Fin 3 → ℝ}
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (hB : IsInPlaneTensor n B) :
    ⟪tangentProj n * A * tangentProj n, B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_tangentProj_right, frobenius_inner_tangentProj_left,
    hB.mul_tangentProj_eq_self, hB.tangentProj_mul_eq_self]

/-- Left-projection contraction invariance against an in-plane tensor: `⟪P * A, B⟫_ℝ = ⟪A, B⟫_ℝ`. -/
theorem frobenius_inner_tangentProj_mul_eq_of_isInPlaneTensor {n : Fin 3 → ℝ}
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (hB : IsInPlaneTensor n B) :
    ⟪tangentProj n * A, B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_tangentProj_left, hB.tangentProj_mul_eq_self]

/-- Right-projection contraction invariance against an in-plane tensor:
`⟪A * P, B⟫_ℝ = ⟪A, B⟫_ℝ`. -/
theorem frobenius_inner_mul_tangentProj_eq_of_isInPlaneTensor {n : Fin 3 → ℝ}
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (hB : IsInPlaneTensor n B) :
    ⟪A * tangentProj n, B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_tangentProj_right, hB.mul_tangentProj_eq_self]

end FrobeniusBridge

/-! ### `EuclideanSpace ℝ (Fin 3)` ↔ `Fin 3 → ℝ` coordinate bridges -/

section EuclideanBridge

/-- Embeds a coordinate vector `v : Fin 3 → ℝ` into `EuclideanSpace ℝ (Fin 3)`. -/
def toEuclidean3 (v : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v

/-- Extracts the underlying coordinate tuple `Fin 3 → ℝ` of `v : EuclideanSpace ℝ (Fin 3)`. -/
def ofEuclidean3 (v : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ := v.ofLp

theorem toEuclidean3_def (v : Fin 3 → ℝ) : toEuclidean3 v = WithLp.toLp 2 v := rfl

theorem ofEuclidean3_def (v : EuclideanSpace ℝ (Fin 3)) : ofEuclidean3 v = v.ofLp := rfl

@[simp, grind =] theorem ofEuclidean3_toEuclidean3 (v : Fin 3 → ℝ) :
    ofEuclidean3 (toEuclidean3 v) = v := rfl

@[simp, grind =] theorem ofLp_toEuclidean3 (v : Fin 3 → ℝ) : (toEuclidean3 v).ofLp = v := rfl

@[simp, grind =] theorem toEuclidean3_ofEuclidean3 (v : EuclideanSpace ℝ (Fin 3)) :
    toEuclidean3 (ofEuclidean3 v) = v := rfl

/-- The Euclidean inner product on `EuclideanSpace ℝ (Fin 3)` coincides with `Matrix.dotProduct`
on `Fin 3 → ℝ`. -/
theorem inner_toEuclidean3_eq_dotProduct (u v : Fin 3 → ℝ) :
    ⟪toEuclidean3 u, toEuclidean3 v⟫_ℝ = dotProduct u v := by
  rw [toEuclidean3_def, toEuclidean3_def, PiLp.inner_apply]; simp [dotProduct, mul_comm]

/-- The Euclidean norm of `toEuclidean3 v` equals `Real.sqrt (v ⬝ᵥ v)`. -/
theorem norm_toEuclidean3_eq_sqrt_dotProduct (v : Fin 3 → ℝ) :
    ‖toEuclidean3 v‖ = Real.sqrt (dotProduct v v) := by
  rw [norm_eq_sqrt_real_inner, inner_toEuclidean3_eq_dotProduct]

/-- A vector `n : Fin 3 → ℝ` satisfies `IsUnitNormal n` if and only if `‖toEuclidean3 n‖ = 1`. -/
theorem isUnitNormal_iff_norm_toEuclidean3_eq_one (n : Fin 3 → ℝ) :
    IsUnitNormal n ↔ ‖toEuclidean3 n‖ = 1 := by
  rw [isUnitNormal_def, norm_toEuclidean3_eq_sqrt_dotProduct]
  refine ⟨fun h ↦ by rw [h, Real.sqrt_one], fun h ↦ ?_⟩
  have hnn : 0 ≤ dotProduct n n := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (n i)
  calc dotProduct n n
      = Real.sqrt (dotProduct n n) * Real.sqrt (dotProduct n n) := (Real.mul_self_sqrt hnn).symm
    _ = 1 := by rw [h, mul_one]

/-- A vector `v : Fin 3 → ℝ` is tangential to `n` if and only if `toEuclidean3 n` and
`toEuclidean3 v` are orthogonal in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isTangentialVec_iff_inner_toEuclidean3_eq_zero (n v : Fin 3 → ℝ) :
    IsTangentialVec n v ↔ ⟪toEuclidean3 n, toEuclidean3 v⟫_ℝ = 0 := by
  rw [isTangentialVec_def, inner_toEuclidean3_eq_dotProduct]

end EuclideanBridge

/-! ### Spectral decomposition of symmetric in-plane (`IsWeingartenMatrix`) tensors -/

section WeingartenSpectrum

/-- Every Weingarten-type matrix `M` with respect to a unit normal `n` admits a nonzero kernel
vector (`M *ᵥ n = 0` with `n ≠ 0`). -/
theorem IsWeingartenMatrix.exists_ne_zero_mulVec_eq_zero {n : Fin 3 → ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hn : IsUnitNormal n) (hM : IsWeingartenMatrix n M) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ M *ᵥ v = 0 :=
  ⟨n, hn.ne_zero, hM.2⟩

/-- Every Weingarten-type matrix `M` with respect to a unit normal `n` has determinant `0`. -/
theorem IsWeingartenMatrix.det_eq_zero {n : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hn : IsUnitNormal n) (hM : IsWeingartenMatrix n M) : M.det = 0 := by
  by_contra hdet
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have h0 := congrArg (M⁻¹ *ᵥ ·) hM.2
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec, mulVec_zero] at h0
  exact hn.ne_zero h0

/-- **Completeness of an orthonormal tangent-normal triad**: for a unit normal `n` and any two
orthogonal unit tangential vectors `e₁, e₂`, `e₁ ⊗ e₁ + e₂ ⊗ e₂ + n ⊗ n = 1`. -/
theorem orthonormal_triad_sum_vecMulVec {n e₁ e₂ : Fin 3 → ℝ}
    (hn : IsUnitNormal n) (he₁ : IsUnitNormal e₁) (he₂ : IsUnitNormal e₂)
    (he₁₂ : dotProduct e₁ e₂ = 0) (hne₁ : IsTangentialVec n e₁) (hne₂ : IsTangentialVec n e₂) :
    Matrix.vecMulVec e₁ e₁ + Matrix.vecMulVec e₂ e₂ + Matrix.vecMulVec n n = 1 := by
  set c := conormal n e₁
  have hc_unit : IsUnitNormal c := isUnitNormal_conormal hn he₁ hne₁
  have he₂_exp := orthonormal_triad_expansion hn he₁ hne₁ e₂
  rw [show dotProduct e₂ e₁ = 0 by rw [dotProduct_comm, he₁₂],
    show dotProduct e₂ n = 0 by rw [dotProduct_comm, hne₂],
    zero_smul, zero_smul, zero_add, add_zero] at he₂_exp
  have hα_sq : dotProduct e₂ c * dotProduct e₂ c = 1 := by
    have h1 := he₂.dotProduct_self
    rw [he₂_exp, smul_dotProduct, dotProduct_smul, hc_unit.dotProduct_self,
      smul_eq_mul, smul_eq_mul, mul_one] at h1; exact h1
  have he₂_outer : Matrix.vecMulVec e₂ e₂ = Matrix.vecMulVec c c := by
    rw [he₂_exp, smul_vecMulVec, vecMulVec_smul, smul_smul, hα_sq, one_smul]
  rw [he₂_outer]; ext i j
  have hv := congrFun (orthonormal_triad_expansion hn he₁ hne₁ (Pi.single j 1)) i
  have hmul : ((Matrix.vecMulVec e₁ e₁ + Matrix.vecMulVec c c + Matrix.vecMulVec n n) *ᵥ
      Pi.single j 1) i = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    rw [add_mulVec, add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real,
      vecMulVec_mulVec_real, dotProduct_comm e₁, dotProduct_comm c, dotProduct_comm n]
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hv.symm
  simpa [mulVec, dotProduct, Pi.single_apply] using hmul

/-- **Orthonormal tangent frame decomposition of `tangentProj`**: for a unit normal `n` and any two
orthogonal unit tangential vectors `e₁, e₂`, `tangentProj n = e₁ ⊗ e₁ + e₂ ⊗ e₂`. -/
theorem tangentProj_eq_vecMulVec_add_vecMulVec {n e₁ e₂ : Fin 3 → ℝ}
    (hn : IsUnitNormal n) (he₁ : IsUnitNormal e₁) (he₂ : IsUnitNormal e₂)
    (he₁₂ : dotProduct e₁ e₂ = 0) (hne₁ : IsTangentialVec n e₁) (hne₂ : IsTangentialVec n e₂) :
    tangentProj n = Matrix.vecMulVec e₁ e₁ + Matrix.vecMulVec e₂ e₂ := by
  rw [tangentProj_def, ← orthonormal_triad_sum_vecMulVec hn he₁ he₂ he₁₂ hne₁ hne₂,
    add_sub_cancel_right]

/-- **Spectral decomposition of symmetric in-plane (`IsWeingartenMatrix`) tensors**: every
Weingarten-type matrix `M` with respect to a unit normal `n` admits principal eigenvalues
`κ₁, κ₂ : ℝ` and an orthonormal tangent frame `e₁, e₂ : Fin 3 → ℝ` orthogonal to `n` such that
`M = κ₁ • (e₁ ⊗ e₁) + κ₂ • (e₂ ⊗ e₂)`, `M.trace = κ₁ + κ₂`, and `⟪M, M⟫_ℝ = κ₁ ^ 2 + κ₂ ^ 2`. -/
theorem exists_tangential_eigenbasis {n : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hn : IsUnitNormal n) (hM : IsWeingartenMatrix n M) :
    ∃ (κ₁ κ₂ : ℝ) (e₁ e₂ : Fin 3 → ℝ),
      IsUnitNormal e₁ ∧ IsUnitNormal e₂ ∧ dotProduct e₁ e₂ = 0 ∧
      IsTangentialVec n e₁ ∧ IsTangentialVec n e₂ ∧
      M *ᵥ e₁ = κ₁ • e₁ ∧ M *ᵥ e₂ = κ₂ • e₂ ∧
      M = κ₁ • Matrix.vecMulVec e₁ e₁ + κ₂ • Matrix.vecMulVec e₂ e₂ ∧
      M.trace = κ₁ + κ₂ ∧ ⟪M, M⟫_ℝ = κ₁ ^ 2 + κ₂ ^ 2 := by
  let nE : EuclideanSpace ℝ (Fin 3) := toEuclidean3 n
  have hnE_norm : ‖nE‖ = 1 := (isUnitNormal_iff_norm_toEuclidean3_eq_one n).mp hn
  have hnE_ne : nE ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnE_norm; norm_num at hnE_norm
  have hM_symm : M.IsSymm := hM.1
  have hMnE : EuclideanGeometry.matVecMul M nE = 0 := by
    ext i; simpa [EuclideanGeometry.matVecMul_apply, mulVec, dotProduct, nE] using congrFun hM.2 i
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ nE)ᗮ
  have hT_inv (v : T) : EuclideanGeometry.matVecMul M (v : EuclideanSpace ℝ (Fin 3)) ∈ T := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
      EuclideanGeometry.inner_matVecMul_of_isSymm hM_symm, hMnE, inner_zero_right]
  let L_T : T →ₗ[ℝ] T :=
    { toFun := fun v ↦ ⟨EuclideanGeometry.matVecMul M v.val, hT_inv v⟩
      map_add' := fun u v ↦ Subtype.ext (EuclideanGeometry.matVecMul_add M u.val v.val)
      map_smul' := fun c v ↦ Subtype.ext (EuclideanGeometry.matVecMul_smul M c v.val) }
  have hLT_symm : L_T.IsSymmetric := fun u v ↦
    EuclideanGeometry.inner_matVecMul_of_isSymm hM_symm u.val v.val
  have hfin_add := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ nE)
  have hfin_E : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hfin_span : Module.finrank ℝ (ℝ ∙ nE) = 1 := finrank_span_singleton hnE_ne
  have hfin_T : Module.finrank ℝ T = 2 := by change Module.finrank ℝ (ℝ ∙ nE)ᗮ = 2; omega
  set bT := hLT_symm.eigenvectorBasis hfin_T; set κ := hLT_symm.eigenvalues hfin_T
  let e₁ : Fin 3 → ℝ := ofEuclidean3 (bT 0).val; let e₂ : Fin 3 → ℝ := ofEuclidean3 (bT 1).val
  have he (k : Fin 2) : IsUnitNormal (ofEuclidean3 (bT k).val) := by
    rw [isUnitNormal_iff_norm_toEuclidean3_eq_one, toEuclidean3_ofEuclidean3]
    exact bT.orthonormal.1 k
  have he₁ : IsUnitNormal e₁ := he 0; have he₂ : IsUnitNormal e₂ := he 1
  have he₁₂ : dotProduct e₁ e₂ = 0 := by
    rw [← inner_toEuclidean3_eq_dotProduct, show toEuclidean3 e₁ = (bT 0).val from
      toEuclidean3_ofEuclidean3 _, show toEuclidean3 e₂ =
          (bT 1).val from toEuclidean3_ofEuclidean3 _]
    exact bT.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have hne (k : Fin 2) : IsTangentialVec n (ofEuclidean3 (bT k).val) := by
    rw [isTangentialVec_iff_inner_toEuclidean3_eq_zero, toEuclidean3_ofEuclidean3, real_inner_comm]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp (bT k).property
  have hMe (k : Fin 2) : M *ᵥ ofEuclidean3 (bT k).val = κ k • ofEuclidean3 (bT k).val := by
    have heig : EuclideanGeometry.matVecMul M (bT k).val = κ k • (bT k).val :=
      congrArg Subtype.val (hLT_symm.apply_eigenvectorBasis hfin_T k)
    ext i
    simpa only [EuclideanGeometry.matVecMul_apply, mulVec, dotProduct, ofEuclidean3_def,
      PiLp.smul_apply, Pi.smul_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) heig
  have hMe₁ : M *ᵥ e₁ = κ 0 • e₁ := hMe 0; have hMe₂ : M *ᵥ e₂ = κ 1 • e₂ := hMe 1
  have hspec : M = κ 0 • Matrix.vecMulVec e₁ e₁ + κ 1 • Matrix.vecMulVec e₂ e₂ := by
    calc M = M * (Matrix.vecMulVec e₁ e₁ + Matrix.vecMulVec e₂ e₂ + Matrix.vecMulVec n n) := by
            rw [orthonormal_triad_sum_vecMulVec hn he₁ he₂ he₁₂ (hne 0) (hne 1), Matrix.mul_one]
      _ = Matrix.vecMulVec (M *ᵥ e₁) e₁ + Matrix.vecMulVec (M *ᵥ e₂) e₂ +
            Matrix.vecMulVec (M *ᵥ n) n := by simp only [Matrix.mul_add, Matrix.mul_vecMulVec]
      _ = κ 0 • Matrix.vecMulVec e₁ e₁ + κ 1 • Matrix.vecMulVec e₂ e₂ := by
          rw [hMe₁, hMe₂, hM.2, smul_vecMulVec, smul_vecMulVec, zero_vecMulVec, add_zero]
  have htr : M.trace = κ 0 + κ 1 := by
    rw [hspec, trace_add, trace_smul, trace_smul, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec,
      he₁.dotProduct_self, he₂.dotProduct_self, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have hfrob : ⟪M, M⟫_ℝ = κ 0 ^ 2 + κ 1 ^ 2 := by
    rw [frobenius_inner_eq_trace_transpose_mul]; nth_rw 1 [hspec]
    rw [transpose_add, transpose_smul, transpose_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul, trace_add, trace_smul, trace_smul, ← frobenius_inner_eq_trace_transpose_mul,
      ← frobenius_inner_eq_trace_transpose_mul, frobenius_inner_vecMulVec,
      frobenius_inner_vecMulVec, hMe₁, hMe₂, dotProduct_smul, dotProduct_smul,
      he₁.dotProduct_self, he₂.dotProduct_self]
    simp only [smul_eq_mul]; ring
  exact ⟨κ 0, κ 1, e₁, e₂, he₁, he₂, he₁₂, hne 0, hne 1, hMe₁, hMe₂, hspec, htr, hfrob⟩

end WeingartenSpectrum

/-! ### Signed distance (eikonal) predicate and Euclidean `Metric.infDist` bridges -/

section SignedDistance

/-- Pointwise eikonal unit-gradient condition for a level-set function `φ : (Fin 3 → ℝ) → ℝ`:
`φ` satisfies `IsSignedDistanceAt φ x` if it is Fréchet differentiable at `x` and its coordinate
gradient `∇φ(x) = fun i ↦ fderiv ℝ φ x (Pi.single i 1)` has unit Euclidean norm `‖∇φ(x)‖ = 1`
(equivalently `∇φ(x) ⬝ᵥ ∇φ(x) = 1`). -/
def IsSignedDistanceAt (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Prop :=
  DifferentiableAt ℝ φ x ∧
    dotProduct (fun i ↦ fderiv ℝ φ x (Pi.single i 1)) (fun i ↦ fderiv ℝ φ x (Pi.single i 1)) = 1

theorem isSignedDistanceAt_def (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    IsSignedDistanceAt φ x ↔ DifferentiableAt ℝ φ x ∧
      dotProduct (fun i ↦ fderiv ℝ φ x (Pi.single i 1))
        (fun i ↦ fderiv ℝ φ x (Pi.single i 1)) = 1 := Iff.rfl

@[simp] theorem isSignedDistanceAt_iff (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    IsSignedDistanceAt φ x ↔ DifferentiableAt ℝ φ x ∧
      dotProduct (fun i ↦ fderiv ℝ φ x (Pi.single i 1))
        (fun i ↦ fderiv ℝ φ x (Pi.single i 1)) = 1 := Iff.rfl

/-- At a signed distance point, the coordinate gradient is a unit normal vector. -/
theorem IsSignedDistanceAt.isUnitNormal_grad {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : IsSignedDistanceAt φ x) : IsUnitNormal (fun i ↦ fderiv ℝ φ x (Pi.single i 1)) := hφ.2

/-- At a signed distance point, `implicitUnitNormal` of the gradient equals the gradient itself
(no normalization factor is needed). -/
theorem IsSignedDistanceAt.implicitUnitNormal_grad {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : IsSignedDistanceAt φ x) :
    implicitUnitNormal (fun i ↦ fderiv ℝ φ x (Pi.single i 1)) =
      fun i ↦ fderiv ℝ φ x (Pi.single i 1) :=
  implicitUnitNormal_of_isUnitNormal hφ.isUnitNormal_grad

private lemma differentiableAt_comp_ofLp_iff (φ : (Fin 3 → ℝ) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ φ z.ofLp) x ↔
      DifferentiableAt ℝ φ x.ofLp := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp x e.differentiableAt⟩
  have he : e.symm x.ofLp = x := rfl
  have h1 : DifferentiableAt ℝ ((fun z : EuclideanSpace ℝ (Fin 3) ↦ φ z.ofLp) ∘ e.symm) x.ofLp :=
    DifferentiableAt.comp x.ofLp (by rwa [he]) (e.symm.differentiableAt (x := x.ofLp))
  exact h1

/-- The Hilbert-space `gradient` of `x ↦ φ x.ofLp` on `EuclideanSpace ℝ (Fin 3)` equals
`toEuclidean3` of the coordinate Fréchet gradient of `φ`. -/
theorem gradient_comp_ofLp (φ : (Fin 3 → ℝ) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun z : EuclideanSpace ℝ (Fin 3) ↦ φ z.ofLp) x =
      toEuclidean3 (fun i ↦ fderiv ℝ φ x.ofLp (Pi.single i 1)) := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hfderiv : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ φ z.ofLp) x =
      (fderiv ℝ φ x.ofLp).comp e.toContinuousLinearMap := by
    by_cases hd : DifferentiableAt ℝ φ x.ofLp
    · exact (hd.hasFDerivAt.comp x e.hasFDerivAt).fderiv
    · have hd' : ¬ DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ φ z.ofLp) x := by
        rwa [differentiableAt_comp_ofLp_iff]
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd',
        ContinuousLinearMap.zero_comp]
  ext i
  rw [← EuclideanGeometry.inner_stdBasisVec_right,
    show ⟪gradient (fun z : EuclideanSpace ℝ (Fin 3) ↦ φ z.ofLp) x,
        EuclideanGeometry.stdBasisVec i⟫_ℝ =
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ φ z.ofLp) x (EuclideanGeometry.stdBasisVec i) by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient],
    hfderiv, ContinuousLinearMap.comp_apply]
  have hsingle : (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))
      (EuclideanGeometry.stdBasisVec i) = Pi.single i 1 := by
    ext j; simp [e, EuclideanGeometry.stdBasisVec_apply, Pi.single_apply]
  rw [hsingle, ofLp_toEuclidean3]

/-- **Pointwise-to-set eikonal bridge**: `IsSignedDistanceAt φ` holds at every point of
`U : Set (Fin 3 → ℝ)` if and only if `x ↦ φ x.ofLp` satisfies `EuclideanGeometry.IsEikonalOn` on
`toEuclidean3 '' U`. -/
theorem forall_isSignedDistanceAt_iff_isEikonalOn (φ : (Fin 3 → ℝ) → ℝ) (U : Set (Fin 3 → ℝ)) :
    (∀ x ∈ U, IsSignedDistanceAt φ x) ↔
      EuclideanGeometry.IsEikonalOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ φ x.ofLp)
        (toEuclidean3 '' U) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun heik x hx ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ((differentiableAt_comp_ofLp_iff φ (toEuclidean3 x)).mpr
      (h x hx).1).differentiableWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    rw [gradient_comp_ofLp]
    exact (isUnitNormal_iff_norm_toEuclidean3_eq_one _).mp (h x hx).isUnitNormal_grad
  · have hnorm := heik.2 (toEuclidean3 x) ⟨x, hx, rfl⟩
    rw [gradient_comp_ofLp] at hnorm
    have hunit : IsUnitNormal (fun i ↦ fderiv ℝ φ x (Pi.single i 1)) :=
      (isUnitNormal_iff_norm_toEuclidean3_eq_one _).mpr hnorm
    refine ⟨?_, hunit⟩
    by_contra hnd
    exact hunit.ne_zero (by ext i; simp [fderiv_zero_of_not_differentiableAt hnd])

private lemma abs_le_norm_sub_of_eikonal_tube {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} {R : ℝ}
    (hcont : Continuous ψ)
    (heik : EuclideanGeometry.IsEikonalOn ψ (EuclideanGeometry.openTube ψ R))
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ EuclideanGeometry.openTube ψ R) (hy : ψ y = 0) :
    |ψ x| ≤ ‖x - y‖ := by
  set d := ‖x - y‖
  by_cases hd0 : d = 0
  · simp [sub_eq_zero.mp (norm_eq_zero.mp hd0), hy, hd0]
  have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
  let u : EuclideanSpace ℝ (Fin 3) := d⁻¹ • (x - y)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ y + t • u
  have hγ_cont : Continuous γ :=
    Continuous.add continuous_const (continuous_id.smul continuous_const)
  have hU : IsOpen (EuclideanGeometry.openTube ψ R) := EuclideanGeometry.isOpen_openTube hcont R
  have hmvt_on (b : ℝ) (hb0 : 0 ≤ b)
      (h_in : ∀ t ∈ Set.Ico 0 b, γ t ∈ EuclideanGeometry.openTube ψ R) : |ψ (γ b)| ≤ b := by
    have hm := norm_image_sub_le_of_norm_deriv_right_le_segment (f := ψ ∘ γ)
      (f' := fun t ↦ ⟪gradient ψ (γ t), u⟫_ℝ) (C := 1) (a := 0) (b := b)
      (hcont.comp hγ_cont).continuousOn
      (fun t ht ↦ by
        have hgrad :=
          ((heik.1 (γ t) (h_in t ht)).differentiableAt (hU.mem_nhds (h_in t ht))).hasGradientAt
        have hγ' : HasDerivAt γ u t := by
          simpa only [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add y
        have hcomp : HasDerivAt (ψ ∘ γ) _ t :=
          HasFDerivAt.comp_hasDerivAt t hgrad.hasFDerivAt hγ'
        simpa only [InnerProductSpace.toDual_apply_apply] using hcomp.hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs]
        calc |⟪gradient ψ (γ t), u⟫_ℝ| ≤ ‖gradient ψ (γ t)‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ = 1 := by rw [heik.2 (γ t) (h_in t ht), hu_norm, mul_one])
      b ⟨hb0, le_rfl⟩
    simpa [γ, hy] using hm
  let S : Set ℝ := Set.Icc 0 d ∩ {t | R ≤ |ψ (γ t)|}
  by_cases hS : S.Nonempty
  · have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    have ht₁_mem : sInf S ∈ S :=
      (isClosed_Icc.inter (isClosed_le continuous_const (hcont.comp hγ_cont).abs)).csInf_mem
        hS hS_bdd
    have ht₁_le : |ψ (γ (sInf S))| ≤ sInf S := hmvt_on (sInf S) ht₁_mem.1.1 fun t ht ↦ by
      rw [EuclideanGeometry.mem_openTube_iff]; by_contra! hge
      linarith [csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hge⟩, ht.2]
    exact le_of_lt (lt_of_lt_of_le hx (ht₁_mem.2.trans (ht₁_le.trans ht₁_mem.1.2)))
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    have hγd : γ d = x := by
      simp only [γ, u, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, add_sub_cancel]
    rw [← hγd]
    exact hmvt_on d hd_pos.le fun t ht ↦ by
      rw [EuclideanGeometry.mem_openTube_iff]; by_contra! hge
      have hmem : t ∈ S := ⟨Set.Ico_subset_Icc_self ht, hge⟩; rw [hS] at hmem; exact hmem

private lemma exists_zero_in_closedBall_of_pos {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} {R : ℝ}
    (hcont : Continuous ψ)
    (heik : EuclideanGeometry.IsEikonalOn ψ (EuclideanGeometry.openTube ψ R))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ EuclideanGeometry.openTube ψ R) (hpos : 0 < ψ x)
    {k : ℝ} (hk_low : ψ x / R < k) (hk_lt : k < 1) :
    ∃ y : EuclideanSpace ℝ (Fin 3), ψ y = 0 ∧ dist x y ≤ ψ x / k := by
  have hR_pos : 0 < R := (abs_nonneg (ψ x)).trans_lt hx
  have hk_pos : 0 < k := lt_trans (div_pos hpos hR_pos) hk_low
  set rk := ψ x / k
  have hrk_pos : 0 < rk := div_pos hpos hk_pos
  have hnonpos : ∃ z ∈ Metric.closedBall x rk, ψ z ≤ 0 := by
    by_contra! hgt
    let Φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ ψ z + k * ‖z - x‖
    have hΦ_cont : Continuous Φ := Continuous.add hcont (Continuous.mul continuous_const
      (Continuous.norm (Continuous.sub continuous_id continuous_const)))
    obtain ⟨z₀, hz₀K, hz₀min⟩ := (isCompact_closedBall x rk).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hrk_pos.le) hΦ_cont.continuousOn
    have hz₀x : ψ z₀ + k * ‖z₀ - x‖ ≤ ψ x := by
      simpa [Φ] using hz₀min (Metric.mem_closedBall_self hrk_pos.le)
    have hz₀_pos : 0 < ψ z₀ := hgt z₀ hz₀K
    have hz₀_ball : z₀ ∈ Metric.ball x rk := by
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_mul_lt_mul_left ?_ hk_pos.le
      calc k * ‖z₀ - x‖ < ψ z₀ + k * ‖z₀ - x‖ := lt_add_of_pos_left _ hz₀_pos
        _ ≤ ψ x := hz₀x
        _ = k * rk := (mul_div_cancel₀ (ψ x) hk_pos.ne').symm
    have hz₀_tube : z₀ ∈ EuclideanGeometry.openTube ψ R := by
      rw [EuclideanGeometry.mem_openTube_iff, abs_of_pos hz₀_pos]
      exact lt_of_le_of_lt (by linarith [mul_nonneg hk_pos.le (norm_nonneg (z₀ - x))])
        ((le_abs_self (ψ x)).trans_lt hx)
    have hU : IsOpen (EuclideanGeometry.openTube ψ R) := EuclideanGeometry.isOpen_openTube hcont R
    set g := gradient ψ z₀
    have hg_norm : ‖g‖ = 1 := heik.2 z₀ hz₀_tube
    have hray_deriv : HasDerivAt (fun t : ℝ ↦ ψ (z₀ - t • g)) (-1) 0 := by
      have hgrad := ((heik.1 z₀ hz₀_tube).differentiableAt (hU.mem_nhds hz₀_tube)).hasGradientAt
      have hgrad0 : HasFDerivAt ψ ((InnerProductSpace.toDual ℝ _) g) (z₀ - (0 : ℝ) • g) := by
        rw [zero_smul, sub_zero]; exact hgrad.hasFDerivAt
      have hγ' : HasDerivAt (fun t : ℝ ↦ z₀ - t • g) (-g) 0 := by
        simpa only [one_smul, zero_sub] using
          (hasDerivAt_const (0 : ℝ) z₀).fun_sub ((hasDerivAt_id' (0 : ℝ)).smul_const g)
      have hval : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) g) (-g) = -1 := by
        rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq,
          hg_norm, one_pow]
      simpa only [Function.comp_def, hval] using HasFDerivAt.comp_hasDerivAt (0 : ℝ) hgrad0 hγ'
    let ray : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ z₀ - t • g
    have hball_ev : ∀ᶠ t : ℝ in nhds (0 : ℝ), ray t ∈ Metric.ball x rk :=
      (Continuous.sub continuous_const (Continuous.smul continuous_id
        continuous_const)).continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by simpa [ray] using hz₀_ball))
    have hslope_ge : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        -k ≤ slope (fun s : ℝ ↦ ψ (z₀ - s • g)) 0 t := by
      filter_upwards [nhdsWithin_le_nhds hball_ev, self_mem_nhdsWithin] with t htB (ht_pos : 0 < t)
      have hmin_t : Φ z₀ ≤ Φ (ray t) := hz₀min (Metric.ball_subset_closedBall htB)
      have htri : ‖(z₀ - t • g) - x‖ ≤ ‖z₀ - x‖ + t := by
        calc ‖(z₀ - t • g) - x‖ = ‖(z₀ - x) - t • g‖ := by rw [sub_right_comm]
          _ ≤ ‖z₀ - x‖ + ‖t • g‖ := norm_sub_le _ _
          _ = ‖z₀ - x‖ + t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hg_norm, mul_one]
      have hdiff : -k * t ≤ ψ (z₀ - t • g) - ψ z₀ := by
        dsimp only [Φ, ray] at hmin_t; nlinarith [mul_le_mul_of_nonneg_left htri hk_pos.le]
      have hdiv := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht_pos.le)
      rw [← mul_assoc, mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht_pos.ne', mul_one] at hdiv
      simpa only [slope_def_module, sub_zero, zero_smul, smul_eq_mul] using hdiv
    have htend : Filter.Tendsto (slope (fun s : ℝ ↦ ψ (z₀ - s • g)) 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) :=
      (hasDerivAt_iff_tendsto_slope.mp hray_deriv).mono_left
        (nhdsWithin_mono 0 fun _ (ht : (0 : ℝ) < _) ↦ ne_of_gt ht)
    linarith [ge_of_tendsto htend hslope_ge]
  obtain ⟨z, hzK, hz_le⟩ := hnonpos
  let seg : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ (1 - u) • x + u • z
  have hseg_cont : ContinuousOn (ψ ∘ seg) (Set.Icc 0 1) :=
    (hcont.comp (Continuous.add (Continuous.smul (Continuous.sub continuous_const continuous_id)
      continuous_const) (Continuous.smul continuous_id continuous_const))).continuousOn
  obtain ⟨u, huIcc, hu0⟩ := intermediate_value_Icc' zero_le_one hseg_cont
    (by simp only [Function.comp_apply, seg, sub_self, zero_smul, zero_add, one_smul, sub_zero,
      add_zero]; exact ⟨hz_le, hpos.le⟩)
  refine ⟨seg u, hu0, ?_⟩
  simpa [Metric.mem_closedBall, dist_comm] using
    convex_closedBall x rk (Metric.mem_closedBall_self hrk_pos.le) hzK
      (sub_nonneg.mpr huIcc.2) huIcc.1 (by ring)

/-- **Euclidean tubular `infDist` identity (`C⁰` + eikonal on open tube)**: if `φ : (Fin 3 → ℝ) → ℝ`
is continuous and `x ↦ φ x.ofLp` satisfies `EuclideanGeometry.IsEikonalOn` on the open tubular
neighborhood `{x : EuclideanSpace ℝ (Fin 3) | |φ x.ofLp| < R}` (in particular whenever `φ ∘ ofLp`
is `C¹` and eikonal on the tube), then `|φ x.ofLp| = Metric.infDist x {y | φ y.ofLp = 0}` for every
`x` with `|φ x.ofLp| < R`. -/
theorem abs_eq_infDist_of_isEikonalOn_openTube {φ : (Fin 3 → ℝ) → ℝ} {R : ℝ}
    (hcont : Continuous φ)
    (heik : EuclideanGeometry.IsEikonalOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ φ x.ofLp)
      {x : EuclideanSpace ℝ (Fin 3) | |φ x.ofLp| < R})
    {x : EuclideanSpace ℝ (Fin 3)} (hx : |φ x.ofLp| < R) :
    |φ x.ofLp| = Metric.infDist x {y : EuclideanSpace ℝ (Fin 3) | φ y.ofLp = 0} := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hψ_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦ φ z.ofLp) := hcont.comp e.continuous
  have hR_pos : 0 < R := (abs_nonneg (φ x.ofLp)).trans_lt hx
  have hupper_pos (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ_cont : Continuous χ)
      (hχ_eik : EuclideanGeometry.IsEikonalOn χ (EuclideanGeometry.openTube χ R))
      (hχ_lt : χ x < R) (hχ_pos : 0 < χ x) :
      {y | χ y = 0}.Nonempty ∧ Metric.infDist x {y | χ y = 0} ≤ χ x := by
    have hχ_tube : x ∈ EuclideanGeometry.openTube χ R := by
      rw [EuclideanGeometry.mem_openTube_iff, abs_of_pos hχ_pos]; exact hχ_lt
    obtain ⟨y₀, hy₀, _⟩ := exists_zero_in_closedBall_of_pos hχ_cont hχ_eik hχ_tube hχ_pos
      (k := (χ x / R + 1) / 2)
      (by linarith [(div_lt_one hR_pos).mpr hχ_lt])
      (by linarith [(div_lt_one hR_pos).mpr hχ_lt])
    refine ⟨⟨y₀, hy₀⟩, ?_⟩
    by_contra! hgt
    let d₀ := Metric.infDist x {y | χ y = 0}
    have hd₀_pos : 0 < d₀ := lt_trans hχ_pos hgt
    have hlt1 : max (χ x / R) (χ x / d₀) < 1 :=
      max_lt ((div_lt_one hR_pos).mpr hχ_lt) ((div_lt_one hd₀_pos).mpr hgt)
    let k := (max (χ x / R) (χ x / d₀) + 1) / 2
    have hk_max : max (χ x / R) (χ x / d₀) < k := by dsimp [k]; linarith
    have hk_lt : k < 1 := by dsimp [k]; linarith
    obtain ⟨y, hy0, hyd⟩ := exists_zero_in_closedBall_of_pos hχ_cont hχ_eik hχ_tube hχ_pos
      (lt_of_le_of_lt (le_max_left _ _) hk_max) hk_lt
    have hd₀_le : d₀ ≤ χ x / k := (Metric.infDist_le_dist_of_mem hy0).trans hyd
    have hmul1 : χ x < k * d₀ :=
      (div_lt_iff₀ hd₀_pos).mp (lt_of_le_of_lt (le_max_right _ _) hk_max)
    have hk_pos : 0 < k :=
      lt_trans (div_pos hχ_pos hR_pos) (lt_of_le_of_lt (le_max_left _ _) hk_max)
    linarith [(le_div_iff₀' hk_pos).mp hd₀_le]
  have hge_of_ne (hne : {y : EuclideanSpace ℝ (Fin 3) | φ y.ofLp = 0}.Nonempty) :
      |φ x.ofLp| ≤ Metric.infDist x {y | φ y.ofLp = 0} :=
    (Metric.le_infDist hne).mpr fun y hy ↦ by
      rw [dist_eq_norm]; exact abs_le_norm_sub_of_eikonal_tube hψ_cont heik hx hy
  rcases lt_trichotomy (φ x.ofLp) 0 with hneg | hzero | hpos
  · let ψ_neg : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ -φ z.ofLp
    have hneg_eik : EuclideanGeometry.IsEikonalOn ψ_neg (EuclideanGeometry.openTube ψ_neg R) := by
      have htube_eq : EuclideanGeometry.openTube ψ_neg R =
          {z : EuclideanSpace ℝ (Fin 3) | |φ z.ofLp| < R} := by
        ext z; simp [ψ_neg, EuclideanGeometry.mem_openTube_iff]
      rw [htube_eq]; refine ⟨heik.1.neg, fun z hz ↦ ?_⟩
      have hg_neg : gradient ψ_neg z = -gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦ φ w.ofLp) z :=
        by
          rw [show ψ_neg = fun w : EuclideanSpace ℝ (Fin 3) ↦ (-φ) w.ofLp from rfl,
            gradient_comp_ofLp, gradient_comp_ofLp]; ext i; simp [fderiv_neg]
      rw [hg_neg, norm_neg]; exact heik.2 z hz
    obtain ⟨hne', hle'⟩ := hupper_pos ψ_neg hψ_cont.neg hneg_eik
      (by simpa [ψ_neg, abs_of_neg hneg] using hx) (neg_pos.mpr hneg)
    have hset_eq : {y : EuclideanSpace ℝ (Fin 3) | ψ_neg y = 0} = {y | φ y.ofLp = 0} := by
      ext y; simp [ψ_neg]
    rw [hset_eq] at hne' hle'
    exact le_antisymm (hge_of_ne hne') (by rwa [abs_of_neg hneg])
  · rw [hzero, abs_zero, Metric.infDist_zero_of_mem (show x ∈ {y | φ y.ofLp = 0} from hzero)]
  · obtain ⟨hne, hle⟩ := hupper_pos (fun z ↦ φ z.ofLp) hψ_cont heik
      (by rwa [abs_of_pos hpos] at hx) hpos
    exact le_antisymm (hge_of_ne hne) (by rwa [abs_of_pos hpos])

/-- **`C²` tubular nearest-point projection & `infDist` bridge (via
`EuclideanGeometry.closestPointMap_mem_metricProjSet` and
`EuclideanGeometry.infDist_levelSet_zero_eq_abs`)**: on an open `C²` eikonal tube
`{x | |φ x.ofLp| < R}` of a continuous function `φ : (Fin 3 → ℝ) → ℝ`, `closestPointMap` lands in
`Metric.metricProjSet` of the zero level set and `|φ x.ofLp| = Metric.infDist x {y | φ y.ofLp = 0}`.
-/
theorem abs_eq_infDist_of_contDiffOn_two_openTube {φ : (Fin 3 → ℝ) → ℝ} {R : ℝ}
    (hcont : Continuous φ)
    (hC2 : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ φ x.ofLp)
      {x : EuclideanSpace ℝ (Fin 3) | |φ x.ofLp| < R})
    (heik : EuclideanGeometry.IsEikonalOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ φ x.ofLp)
      {x : EuclideanSpace ℝ (Fin 3) | |φ x.ofLp| < R})
    {x : EuclideanSpace ℝ (Fin 3)} (hx : |φ x.ofLp| < R) :
    EuclideanGeometry.closestPointMap (fun z : EuclideanSpace ℝ (Fin 3) ↦ φ z.ofLp) x ∈
        Metric.metricProjSet {y : EuclideanSpace ℝ (Fin 3) | φ y.ofLp = 0} x ∧
      |φ x.ofLp| = Metric.infDist x {y : EuclideanSpace ℝ (Fin 3) | φ y.ofLp = 0} := by
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ φ z.ofLp
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hψ_cont : Continuous ψ := hcont.comp e.continuous
  have hlb (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ EuclideanGeometry.levelSet ψ 0) :
      |ψ x| ≤ ‖x - y‖ := abs_le_norm_sub_of_eikonal_tube hψ_cont heik hx hy
  exact ⟨EuclideanGeometry.closestPointMap_mem_metricProjSet hψ_cont hC2 heik hx hlb,
    (EuclideanGeometry.infDist_levelSet_zero_eq_abs hψ_cont hC2 heik hx hlb).symm⟩

/-- **Global signed-distance `infDist` theorem**: if `φ : (Fin 3 → ℝ) → ℝ` satisfies
`IsSignedDistanceAt φ y` at every `y : Fin 3 → ℝ`, then its zero level set is nonempty and
`|φ x.ofLp| = Metric.infDist x {y : EuclideanSpace ℝ (Fin 3) | φ y.ofLp = 0}` everywhere on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem abs_eq_infDist_of_forall_isSignedDistanceAt {φ : (Fin 3 → ℝ) → ℝ}
    (hφ : ∀ y : Fin 3 → ℝ, IsSignedDistanceAt φ y) (x : EuclideanSpace ℝ (Fin 3)) :
    |φ x.ofLp| = Metric.infDist x {y : EuclideanSpace ℝ (Fin 3) | φ y.ofLp = 0} := by
  have hdiff : Differentiable ℝ φ := fun y ↦ (hφ y).1
  have himg : toEuclidean3 '' (Set.univ : Set (Fin 3 → ℝ)) = Set.univ := by
    ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨z.ofLp, trivial, rfl⟩⟩
  have heik_univ := himg ▸ (forall_isSignedDistanceAt_iff_isEikonalOn φ Set.univ).mp fun y _ ↦ hφ y
  exact abs_eq_infDist_of_isEikonalOn_openTube (R := |φ x.ofLp| + 1) hdiff.continuous
    (heik_univ.mono (Set.subset_univ _)) (lt_add_one _)

end SignedDistance

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma isUnitNormal_single_two : IsUnitNormal (Pi.single (2 : Fin 3) (1 : ℝ)) := by
  rw [isUnitNormal_def, dotProduct_single]; simp

private lemma tangentProj_single_two_ne_zero :
    tangentProj (Pi.single (2 : Fin 3) (1 : ℝ)) ≠ 0 := fun h0 ↦ by
  have htr := congrArg Matrix.trace h0
  rw [trace_tangentProj_eq_two isUnitNormal_single_two, trace_zero] at htr; norm_num at htr

/-- Non-vacuity witness for `IsUnitNormal`: `e₂ = (0, 0, 1)` is a unit normal. -/
theorem exists_isUnitNormal : ∃ n : Fin 3 → ℝ, IsUnitNormal n :=
  ⟨Pi.single (2 : Fin 3) 1, isUnitNormal_single_two⟩

/-- Non-tautology witness for `IsUnitNormal`: the zero vector is not a unit normal. -/
theorem exists_not_isUnitNormal : ∃ n : Fin 3 → ℝ, ¬ IsUnitNormal n :=
  ⟨0, by rw [isUnitNormal_def, dotProduct_zero]; exact zero_ne_one⟩

/-- Non-vacuity witness for `IsTangentialVec`: `e₀ = (1, 0, 0)` is tangential to
`e₂ = (0, 0, 1)`. -/
theorem exists_isTangentialVec :
    ∃ n v : Fin 3 → ℝ, IsUnitNormal n ∧ v ≠ 0 ∧ IsTangentialVec n v := by
  refine ⟨Pi.single (2 : Fin 3) 1, Pi.single (0 : Fin 3) 1, isUnitNormal_single_two,
    fun h ↦ by have h0 := congrFun h 0; simp at h0, ?_⟩
  rw [isTangentialVec_def, dotProduct_single]; simp

/-- Non-tautology witness for `IsTangentialVec`: a unit normal is not tangential to itself. -/
theorem exists_not_isTangentialVec :
    ∃ n v : Fin 3 → ℝ, IsUnitNormal n ∧ ¬ IsTangentialVec n v := by
  refine ⟨Pi.single (2 : Fin 3) 1, Pi.single (2 : Fin 3) 1, isUnitNormal_single_two, ?_⟩
  rw [isTangentialVec_def, dotProduct_single]; simp

/-- Non-vacuity witness for `IsInPlaneTensor`: `tangentProj e₂` is a nonzero in-plane tensor. -/
theorem exists_isInPlaneTensor :
    ∃ (n : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
      IsUnitNormal n ∧ A ≠ 0 ∧ IsInPlaneTensor n A :=
  ⟨Pi.single (2 : Fin 3) 1, tangentProj (Pi.single (2 : Fin 3) 1), isUnitNormal_single_two,
    tangentProj_single_two_ne_zero, isInPlaneTensor_tangentProj isUnitNormal_single_two⟩

/-- Non-tautology witness for `IsInPlaneTensor`: `normalProj e₂` is not an in-plane tensor. -/
theorem exists_not_isInPlaneTensor :
    ∃ (n : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
      IsUnitNormal n ∧ ¬ IsInPlaneTensor n A := by
  refine ⟨Pi.single (2 : Fin 3) 1, normalProj (Pi.single (2 : Fin 3) 1),
    isUnitNormal_single_two, fun h ↦ ?_⟩
  have h1 := h.1; rw [normalProj_mulVec_self isUnitNormal_single_two] at h1
  exact isUnitNormal_single_two.ne_zero h1

/-- Non-vacuity witness for `IsWeingartenMatrix`: `tangentProj e₂` is a nonzero Weingarten-type
matrix. -/
theorem exists_isWeingartenMatrix :
    ∃ (n : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ),
      IsUnitNormal n ∧ H ≠ 0 ∧ IsWeingartenMatrix n H :=
  ⟨Pi.single (2 : Fin 3) 1, tangentProj (Pi.single (2 : Fin 3) 1), isUnitNormal_single_two,
    tangentProj_single_two_ne_zero, isWeingartenMatrix_tangentProj isUnitNormal_single_two⟩

/-- Non-tautology witness for `IsWeingartenMatrix`: a skew-symmetric in-plane matrix fails
symmetry and is therefore not a Weingarten-type matrix. -/
theorem exists_not_isWeingartenMatrix :
    ∃ (n : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ),
      IsUnitNormal n ∧ IsInPlaneTensor n H ∧ ¬ IsWeingartenMatrix n H := by
  let e₂ : Fin 3 → ℝ := Pi.single (2 : Fin 3) 1
  let J : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  refine ⟨e₂, J, isUnitNormal_single_two, ?_, fun h ↦ ?_⟩
  · refine ⟨?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [J, e₂, mulVec, dotProduct])
  · have h01 := congrFun (congrFun h.1 0) 1; simp [J] at h01; norm_num at h01

/-- Non-vacuity witness for `IsSignedDistanceAt`: the linear coordinate functional `x ↦ x 2`
satisfies the signed distance condition at `0`. -/
theorem exists_isSignedDistanceAt :
    ∃ (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ), IsSignedDistanceAt φ x := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (2 : Fin 3)
  refine ⟨L, 0, L.differentiableAt, ?_⟩
  have hgrad : (fun i : Fin 3 ↦ fderiv ℝ (fun y ↦ L y) 0 (Pi.single i 1)) =
      Pi.single (2 : Fin 3) 1 := by ext i; rw [L.fderiv]; fin_cases i <;> simp [L]
  rw [hgrad]; exact isUnitNormal_single_two

/-- Non-tautology witness for `IsSignedDistanceAt`: the constant zero function fails the signed
distance condition at `0`. -/
theorem exists_not_isSignedDistanceAt :
    ∃ (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ), ¬ IsSignedDistanceAt φ x :=
  ⟨fun _ ↦ 0, 0, fun h ↦ by have h2 := h.2; simp at h2⟩

end Witnesses

end TangentialCalculus
