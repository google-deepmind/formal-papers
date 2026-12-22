/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Electromagnetism.DipoleKernel
public import PaperLib.Analysis.Electromagnetism.Piola
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Orthogonal Radial-Angular Projectors, Affine Radial Blow-Ups, and Linear Rescalings

This module develops the 3D orthogonal radial-angular projector algebra, general affine radial
blow-up diffeomorphisms $F_{a,b}(y) = (a + b|y|) \hat{y}$, their genuine Fréchet Jacobian matrices,
determinants, algebraic inverses, material push-forward tensors, annulus bijectivity, uniform
ellipticity bounds, and general isotropic linear rescalings $F_s(y) = s y$.

## Main declarations

* Outer products and orthogonal radial-angular projectors (bridged onto `Matrix.vecMulVec`,
  `Electromagnetism.projParallelMatrix`, and `Electromagnetism.projPerpMatrix` from
  `DipoleKernel`): `Electromagnetism.vecOuter`, `Electromagnetism.vecOuter_eq_vecMulVec`,
  `Electromagnetism.radialProj`, `Electromagnetism.angularProj`,
  `Electromagnetism.radialProj_eq_projParallelMatrix`,
  `Electromagnetism.angularProj_eq_projPerpMatrix`, `Electromagnetism.toEuclideanCLM_radialProj`,
  `Electromagnetism.toEuclideanCLM_angularProj`,
  `Electromagnetism.toLp_radialProj_mulVec_eq_projParallel`,
  `Electromagnetism.toLp_angularProj_mulVec_eq_projPerp`,
  `Electromagnetism.radialProj_transpose`, `Electromagnetism.angularProj_transpose`,
  `Electromagnetism.radial_angular_transpose`, `Electromagnetism.radialProj_add_angularProj`,
  `Electromagnetism.radialProj_mul_self`, `Electromagnetism.radialProj_mul_angularProj`,
  `Electromagnetism.angularProj_mul_radialProj`, `Electromagnetism.angularProj_mul_self`,
  `Electromagnetism.radial_angular_mul`, `Electromagnetism.quadFormR_radial_angular`,
  `Electromagnetism.det_radial_angular`, `Electromagnetism.le_quadFormR_radial_angular`,
  `Electromagnetism.quadFormR_radial_angular_le`.
* General affine radial blow-ups: `Electromagnetism.radialBlowUpMap`,
  `Electromagnetism.radialBlowUpInv`, `Electromagnetism.radialBlowUpJacobian`,
  `Electromagnetism.radialBlowUpJacobianInv`, `Electromagnetism.radialBlowUpInv_radialBlowUpMap`,
  `Electromagnetism.radialBlowUpMap_radialBlowUpInv`,
  `Electromagnetism.euclidNormR_radialBlowUpMap`,
  `Electromagnetism.jacobianMat3D_radialBlowUpMap`, `Electromagnetism.det_radialBlowUpJacobian`,
  `Electromagnetism.radialBlowUpJacobianInv_mul`, `Electromagnetism.pushforward_id_radialBlowUp`,
  `Electromagnetism.bijOn_radialBlowUpMap_annulus`,
  `Electromagnetism.isRegularEMMedium_radialBlowUpPushforward`.
* General isotropic linear rescalings: `Electromagnetism.linearRescaleMap`,
  `Electromagnetism.jacobianMat3D_linearRescaleMap`, `Electromagnetism.det_smul_one_mat3R`,
  `Electromagnetism.pushforward_const_linearRescale`,
  `Electromagnetism.pushforwardComplex_const_linearRescale`,
  `Electromagnetism.pullback_const_linearRescale`.
-/

public section

namespace Electromagnetism

open Matrix Set
open scoped Matrix

/-! ### Orthogonal Radial and Angular Projectors -/

section RadialAngularProjectors

/-- Outer product $(u \otimes v)_{ij} = u_i v_j$ of two real vectors in $\mathbb{R}^3$,
implemented via `Matrix.vecMulVec`. -/
def vecOuter (u v : Vec3R) : Mat3R := Matrix.vecMulVec u v

/-- Bridge identifying `Electromagnetism.vecOuter` with `Matrix.vecMulVec`. -/
theorem vecOuter_eq_vecMulVec (u v : Vec3R) : vecOuter u v = Matrix.vecMulVec u v := by rfl

lemma vecOuter_def (u v : Vec3R) : vecOuter u v = Matrix.of fun i j ↦ u i * v j := by
  ext i j; simp [vecOuter, Matrix.vecMulVec_apply]

@[simp, grind =] lemma vecOuter_apply (u v : Vec3R) (i j : Fin 3) :
    vecOuter u v i j = u i * v j := by
  simp [vecOuter, Matrix.vecMulVec_apply]

@[simp] lemma vecOuter_transpose (u v : Vec3R) : (vecOuter u v)ᵀ = vecOuter v u := by
  ext i j; simp [mul_comm]

/-- Action of `vecOuter u v` on a vector $w$: $(u \otimes v) w = (v \cdot w) u$. -/
theorem vecOuter_mulVec (u v w : Vec3R) : vecOuter u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecOuter_eq_vecMulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_comm]

/-- Product of two rank-one outer products: $(u_1 \otimes v_1)(u_2 \otimes v_2) =
(v_1 \cdot u_2) (u_1 \otimes v_2)$. -/
theorem vecOuter_mul_vecOuter (u₁ v₁ u₂ v₂ : Vec3R) :
    vecOuter u₁ v₁ * vecOuter u₂ v₂ = (v₁ ⬝ᵥ u₂) • vecOuter u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, vecOuter_apply, dotProduct, Fin.sum_univ_three, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Radial orthogonal projection $P_r(x) = \hat{x} \otimes \hat{x}$,
defined via the canonical `Electromagnetism.projParallelMatrix`. -/
noncomputable def radialProj (x : Vec3R) : Mat3R :=
  projParallelMatrix (WithLp.toLp 2 x)

/-- Canonical bridge identifying `Electromagnetism.radialProj` with
`Electromagnetism.projParallelMatrix`. -/
theorem radialProj_eq_projParallelMatrix (x : Vec3R) :
    radialProj x = projParallelMatrix (WithLp.toLp 2 x) := by rfl

/-- Operator bridge: `Matrix.toEuclideanCLM` maps `Electromagnetism.radialProj x` to
`Electromagnetism.projParallel (WithLp.toLp 2 x)`. -/
theorem toEuclideanCLM_radialProj (x : Vec3R) :
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (radialProj x) =
      projParallel (WithLp.toLp 2 x) :=
  toEuclideanCLM_projParallelMatrix (WithLp.toLp 2 x)

/-- Action of `radialProj x` agrees with `Electromagnetism.projParallel` in `EuclideanSpace`. -/
theorem toLp_radialProj_mulVec_eq_projParallel (x v : Vec3R) :
    WithLp.toLp 2 (radialProj x *ᵥ v) =
      projParallel (WithLp.toLp 2 x) (WithLp.toLp 2 v) :=
  projParallelMatrix_mulVec (WithLp.toLp 2 x) (WithLp.toLp 2 v)

lemma radialProj_def (x : Vec3R) :
    radialProj x = vecOuter (unitRadialNormal x) (unitRadialNormal x) := by
  ext i j
  rw [radialProj_eq_projParallelMatrix, projParallelMatrix_apply, vecOuter_apply,
    unitRadialNormal_apply]
  have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = euclidNormR x ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, euclidNormR_sq, normSqR_eq_sum_sq, Fin.sum_univ_three]
  change x i * x j / ‖WithLp.toLp 2 x‖ ^ 2 =
    ((euclidNormR x)⁻¹ * x i) * ((euclidNormR x)⁻¹ * x j)
  rw [hnorm, div_eq_mul_inv, ← inv_pow]
  ring

@[simp, grind =] lemma radialProj_apply (x : Vec3R) (i j : Fin 3) :
    radialProj x i j = unitRadialNormal x i * unitRadialNormal x j := by
  rw [radialProj_def, vecOuter_apply]

/-- Angular orthogonal projection $P_\theta(x) = I - P_r(x)$,
defined via the canonical `Electromagnetism.projPerpMatrix`. -/
noncomputable def angularProj (x : Vec3R) : Mat3R :=
  projPerpMatrix (WithLp.toLp 2 x)

/-- Canonical bridge identifying `Electromagnetism.angularProj` with
`Electromagnetism.projPerpMatrix`. -/
theorem angularProj_eq_projPerpMatrix (x : Vec3R) :
    angularProj x = projPerpMatrix (WithLp.toLp 2 x) := by rfl

/-- Operator bridge: `Matrix.toEuclideanCLM` maps `Electromagnetism.angularProj x` to
`Electromagnetism.projPerp (WithLp.toLp 2 x)`. -/
theorem toEuclideanCLM_angularProj (x : Vec3R) :
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (angularProj x) =
      projPerp (WithLp.toLp 2 x) :=
  toEuclideanCLM_projPerpMatrix (WithLp.toLp 2 x)

/-- Action of `angularProj x` agrees with `Electromagnetism.projPerp` in `EuclideanSpace`. -/
theorem toLp_angularProj_mulVec_eq_projPerp (x v : Vec3R) :
    WithLp.toLp 2 (angularProj x *ᵥ v) =
      projPerp (WithLp.toLp 2 x) (WithLp.toLp 2 v) :=
  projPerpMatrix_mulVec (WithLp.toLp 2 x) (WithLp.toLp 2 v)

lemma angularProj_def (x : Vec3R) : angularProj x = 1 - radialProj x :=
  projPerpMatrix_eq_one_sub (WithLp.toLp 2 x)

@[simp, grind =] lemma angularProj_apply (x : Vec3R) (i j : Fin 3) :
    angularProj x i j = (1 : Mat3R) i j - radialProj x i j := by
  rw [angularProj_def]; rfl

/-- Symmetry of the radial projection: $P_r(x)^T = P_r(x)$. -/
@[simp] theorem radialProj_transpose (x : Vec3R) : (radialProj x)ᵀ = radialProj x :=
  projParallelMatrix_transpose (WithLp.toLp 2 x)

/-- Symmetry of the angular projection: $P_\theta(x)^T = P_\theta(x)$. -/
@[simp] theorem angularProj_transpose (x : Vec3R) : (angularProj x)ᵀ = angularProj x :=
  projPerpMatrix_transpose (WithLp.toLp 2 x)

/-- Symmetry of any linear combination $\alpha P_r(x) + \beta P_\theta(x)$. -/
theorem radial_angular_transpose (x : Vec3R) (α β : ℝ) :
    (α • radialProj x + β • angularProj x)ᵀ = α • radialProj x + β • angularProj x := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    radialProj_transpose, angularProj_transpose]

/-- Partition of unity: $P_r(x) + P_\theta(x) = I$. -/
@[simp] theorem radialProj_add_angularProj (x : Vec3R) :
    radialProj x + angularProj x = 1 :=
  projParallelMatrix_add_projPerpMatrix (WithLp.toLp 2 x)

/-- Scale invariance of `radialProj` for positive scalars $c > 0$. -/
theorem radialProj_smul_pos {c : ℝ} (hc : 0 < c) (x : Vec3R) :
    radialProj (c • x) = radialProj x :=
  projParallelMatrix_smul hc.ne' (WithLp.toLp 2 x)

/-- Scale invariance of `angularProj` for positive scalars $c > 0$. -/
theorem angularProj_smul_pos {c : ℝ} (hc : 0 < c) (x : Vec3R) :
    angularProj (c • x) = angularProj x :=
  projPerpMatrix_smul hc.ne' (WithLp.toLp 2 x)

/-- Action of `radialProj x` on a real vector $v$. -/
theorem radialProj_mulVec (x v : Vec3R) :
    radialProj x *ᵥ v = (unitRadialNormal x ⬝ᵥ v) • unitRadialNormal x := by
  rw [radialProj_def, vecOuter_mulVec]

/-- Action of `angularProj x` on a real vector $v$. -/
theorem angularProj_mulVec (x v : Vec3R) :
    angularProj x *ᵥ v = v - (unitRadialNormal x ⬝ᵥ v) • unitRadialNormal x := by
  rw [angularProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, radialProj_mulVec]

/-- Idempotence of the radial projector for $x \neq 0$: $P_r(x)^2 = P_r(x)$. -/
theorem radialProj_mul_self {x : Vec3R} (_hx : x ≠ 0) :
    radialProj x * radialProj x = radialProj x :=
  projParallelMatrix_mul_self (WithLp.toLp 2 x)

/-- Orthogonality of radial and angular projectors for $x \neq 0$: $P_r(x) P_\theta(x) = 0$. -/
theorem radialProj_mul_angularProj {x : Vec3R} (_hx : x ≠ 0) :
    radialProj x * angularProj x = 0 :=
  projParallelMatrix_mul_projPerpMatrix (WithLp.toLp 2 x)

/-- Orthogonality of angular and radial projectors for $x \neq 0$: $P_\theta(x) P_r(x) = 0$. -/
theorem angularProj_mul_radialProj {x : Vec3R} (_hx : x ≠ 0) :
    angularProj x * radialProj x = 0 :=
  projPerpMatrix_mul_projParallelMatrix (WithLp.toLp 2 x)

/-- Idempotence of the angular projector for $x \neq 0$: $P_\theta(x)^2 = P_\theta(x)$. -/
theorem angularProj_mul_self {x : Vec3R} (_hx : x ≠ 0) :
    angularProj x * angularProj x = angularProj x :=
  projPerpMatrix_mul_self (WithLp.toLp 2 x)

/-- Multiplicative algebra of radial-angular combinations for $x \neq 0$:
$(\alpha_1 P_r + \beta_1 P_\theta)(\alpha_2 P_r + \beta_2 P_\theta) =
(\alpha_1 \alpha_2) P_r + (\beta_1 \beta_2) P_\theta$. -/
theorem radial_angular_mul {x : Vec3R} (hx : x ≠ 0) (α₁ β₁ α₂ β₂ : ℝ) :
    (α₁ • radialProj x + β₁ • angularProj x) * (α₂ • radialProj x + β₂ • angularProj x) =
      (α₁ * α₂) • radialProj x + (β₁ * β₂) • angularProj x := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    radialProj_mul_self hx, radialProj_mul_angularProj hx,
    angularProj_mul_radialProj hx, angularProj_mul_self hx]
  simp [smul_smul]

/-- Quadratic form of $\alpha P_r(x) + \beta P_\theta(x)$:
$\xi^T (\alpha P_r(x) + \beta P_\theta(x)) \xi =
\alpha (\hat{x} \cdot \xi)^2 + \beta (|\xi|^2 - (\hat{x} \cdot \xi)^2)$. -/
theorem quadFormR_radial_angular (x ξ : Vec3R) (α β : ℝ) :
    quadFormR (α • radialProj x + β • angularProj x) ξ =
      α * (unitRadialNormal x ⬝ᵥ ξ) ^ 2 +
        β * (normSqR ξ - (unitRadialNormal x ⬝ᵥ ξ) ^ 2) := by
  have hPr : quadFormR (radialProj x) ξ = (unitRadialNormal x ⬝ᵥ ξ) ^ 2 := by
    rw [quadFormR_apply, radialProj_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm, sq]
  rw [quadFormR_add, quadFormR_smul, quadFormR_smul, angularProj_def, quadFormR_sub, quadFormR_one,
    hPr]

/-- Determinant of a radial-angular matrix for $x \neq 0$:
$\det(\alpha P_r(x) + \beta P_\theta(x)) = \alpha \beta^2$. -/
theorem det_radial_angular {x : Vec3R} (hx : x ≠ 0) (α β : ℝ) :
    (α • radialProj x + β • angularProj x).det = α * β ^ 2 := by
  have hnorm : normSqR (unitRadialNormal x) = 1 := normSqR_unitRadialNormal hx
  rw [normSqR_eq_sum_sq] at hnorm
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, angularProj_apply,
    radialProj_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
  linear_combination ((α - β) * β ^ 2) * hnorm

/-- Lower spectral bound for $\alpha P_r(x) + \beta P_\theta(x)$ when $x \neq 0$ and
$c \le \alpha, \beta$: $c |\xi|^2 \le \xi^T (\alpha P_r(x) + \beta P_\theta(x)) \xi$. -/
theorem le_quadFormR_radial_angular {x : Vec3R} (hx : x ≠ 0) {α β c : ℝ}
    (hcα : c ≤ α) (hcβ : c ≤ β) (ξ : Vec3R) :
    c * normSqR ξ ≤ quadFormR (α • radialProj x + β • angularProj x) ξ := by
  have hcs : (unitRadialNormal x ⬝ᵥ ξ) ^ 2 ≤ normSqR ξ := by
    have h1 := abs_dotProduct_le_euclidNormR (unitRadialNormal x) ξ
    rw [euclidNormR_unitRadialNormal hx, one_mul] at h1
    have h2 : |unitRadialNormal x ⬝ᵥ ξ| ^ 2 ≤ euclidNormR ξ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs, euclidNormR_sq] at h2
  have hdiff : 0 ≤ normSqR ξ - (unitRadialNormal x ⬝ᵥ ξ) ^ 2 := sub_nonneg.mpr hcs
  have hsq : 0 ≤ (unitRadialNormal x ⬝ᵥ ξ) ^ 2 := sq_nonneg _
  rw [quadFormR_radial_angular]
  calc c * normSqR ξ
      = c * (unitRadialNormal x ⬝ᵥ ξ) ^ 2 +
          c * (normSqR ξ - (unitRadialNormal x ⬝ᵥ ξ) ^ 2) := by ring
    _ ≤ α * (unitRadialNormal x ⬝ᵥ ξ) ^ 2 +
          β * (normSqR ξ - (unitRadialNormal x ⬝ᵥ ξ) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hcα hsq) (mul_le_mul_of_nonneg_right hcβ hdiff)

/-- Upper spectral bound for $\alpha P_r(x) + \beta P_\theta(x)$ when $x \neq 0$ and
$\alpha, \beta \le C$: $\xi^T (\alpha P_r(x) + \beta P_\theta(x)) \xi \le C |\xi|^2$. -/
theorem quadFormR_radial_angular_le {x : Vec3R} (hx : x ≠ 0) {α β C : ℝ}
    (hαC : α ≤ C) (hβC : β ≤ C) (ξ : Vec3R) :
    quadFormR (α • radialProj x + β • angularProj x) ξ ≤ C * normSqR ξ := by
  have hcs : (unitRadialNormal x ⬝ᵥ ξ) ^ 2 ≤ normSqR ξ := by
    have h1 := abs_dotProduct_le_euclidNormR (unitRadialNormal x) ξ
    rw [euclidNormR_unitRadialNormal hx, one_mul] at h1
    have h2 : |unitRadialNormal x ⬝ᵥ ξ| ^ 2 ≤ euclidNormR ξ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs, euclidNormR_sq] at h2
  have hdiff : 0 ≤ normSqR ξ - (unitRadialNormal x ⬝ᵥ ξ) ^ 2 := sub_nonneg.mpr hcs
  have hsq : 0 ≤ (unitRadialNormal x ⬝ᵥ ξ) ^ 2 := sq_nonneg _
  rw [quadFormR_radial_angular]
  calc α * (unitRadialNormal x ⬝ᵥ ξ) ^ 2 +
        β * (normSqR ξ - (unitRadialNormal x ⬝ᵥ ξ) ^ 2)
      ≤ C * (unitRadialNormal x ⬝ᵥ ξ) ^ 2 +
          C * (normSqR ξ - (unitRadialNormal x ⬝ᵥ ξ) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hαC hsq) (mul_le_mul_of_nonneg_right hβC hdiff)
    _ = C * normSqR ξ := by ring

/-- Action of a complexified radial-angular matrix on a complex vector $w \in \mathbb{C}^3$:
splits into a radial multiple of $\hat{x}$ plus $\beta w$. -/
theorem realToComplexMat_radial_angular_mulVec (x : Vec3R) (α β : ℝ) (w : Vec3C) :
    realToComplexMat (α • radialProj x + β • angularProj x) *ᵥ w =
      (((α - β : ℝ) : ℂ) * (realToComplexVec (unitRadialNormal x) ⬝ᵥ w)) •
        realToComplexVec (unitRadialNormal x) + (β : ℂ) • w := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, realToComplexMat_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, angularProj_apply, radialProj_apply,
    Matrix.one_apply, realToComplexVec_apply, Pi.add_apply, Pi.smul_apply]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_zero] <;>
    ring

end RadialAngularProjectors

/-! ### General Affine Radial Blow-Up Maps and Genuine Fréchet Jacobians -/

section RadialBlowUp

/-- General affine radial blow-up $F_{a,b}(y) = (a + b |y|) \hat{y}$. -/
noncomputable def radialBlowUpMap (a b : ℝ) (y : Vec3R) : Vec3R :=
  (a + b * euclidNormR y) • unitRadialNormal y

lemma radialBlowUpMap_def (a b : ℝ) (y : Vec3R) :
    radialBlowUpMap a b y = (a + b * euclidNormR y) • unitRadialNormal y := by rfl

@[simp, grind =] lemma radialBlowUpMap_apply (a b : ℝ) (y : Vec3R) (i : Fin 3) :
    radialBlowUpMap a b y i = (a + b * euclidNormR y) * unitRadialNormal y i := by rfl

/-- General affine radial inverse $F_{a,b}^{-1}(x) = \frac{|x| - a}{b} \hat{x}$. -/
noncomputable def radialBlowUpInv (a b : ℝ) (x : Vec3R) : Vec3R :=
  ((euclidNormR x - a) / b) • unitRadialNormal x

lemma radialBlowUpInv_def (a b : ℝ) (x : Vec3R) :
    radialBlowUpInv a b x = ((euclidNormR x - a) / b) • unitRadialNormal x := by rfl

@[simp, grind =] lemma radialBlowUpInv_apply (a b : ℝ) (x : Vec3R) (i : Fin 3) :
    radialBlowUpInv a b x i = ((euclidNormR x - a) / b) * unitRadialNormal x i := by rfl

/-- Explicit Jacobian matrix of $F_{a,b}$ at $y \neq 0$:
$DF_{a,b}(y) = b P_r(y) + \frac{a + b |y|}{|y|} P_\theta(y)$. -/
noncomputable def radialBlowUpJacobian (a b : ℝ) (y : Vec3R) : Mat3R :=
  b • radialProj y + ((a + b * euclidNormR y) / euclidNormR y) • angularProj y

lemma radialBlowUpJacobian_def (a b : ℝ) (y : Vec3R) :
    radialBlowUpJacobian a b y =
      b • radialProj y + ((a + b * euclidNormR y) / euclidNormR y) • angularProj y := by rfl

@[simp, grind =] lemma radialBlowUpJacobian_apply (a b : ℝ) (y : Vec3R) (i j : Fin 3) :
    radialBlowUpJacobian a b y i j =
      b * radialProj y i j + ((a + b * euclidNormR y) / euclidNormR y) * angularProj y i j := by
  rfl

/-- Explicit inverse Jacobian matrix of $F_{a,b}$ at $y \neq 0$:
$(DF_{a,b}(y))^{-1} = b^{-1} P_r(y) + \frac{|y|}{a + b |y|} P_\theta(y)$. -/
noncomputable def radialBlowUpJacobianInv (a b : ℝ) (y : Vec3R) : Mat3R :=
  b⁻¹ • radialProj y + (euclidNormR y / (a + b * euclidNormR y)) • angularProj y

lemma radialBlowUpJacobianInv_def (a b : ℝ) (y : Vec3R) :
    radialBlowUpJacobianInv a b y =
      b⁻¹ • radialProj y + (euclidNormR y / (a + b * euclidNormR y)) • angularProj y := by rfl

@[simp, grind =] lemma radialBlowUpJacobianInv_apply (a b : ℝ) (y : Vec3R) (i j : Fin 3) :
    radialBlowUpJacobianInv a b y i j =
      b⁻¹ * radialProj y i j +
        (euclidNormR y / (a + b * euclidNormR y)) * angularProj y i j := by rfl

/-- Symmetry of `radialBlowUpJacobian`: $DF_{a,b}(y)^T = DF_{a,b}(y)$. -/
@[simp] theorem radialBlowUpJacobian_transpose (a b : ℝ) (y : Vec3R) :
    (radialBlowUpJacobian a b y)ᵀ = radialBlowUpJacobian a b y :=
  radial_angular_transpose y _ _

/-- Symmetry of `radialBlowUpJacobianInv`. -/
@[simp] theorem radialBlowUpJacobianInv_transpose (a b : ℝ) (y : Vec3R) :
    (radialBlowUpJacobianInv a b y)ᵀ = radialBlowUpJacobianInv a b y :=
  radial_angular_transpose y _ _

/-- Euclidean norm of $F_{a,b}(y)$ when $y \neq 0$ and $a + b |y| \ge 0$:
$|F_{a,b}(y)| = a + b |y|$. -/
theorem euclidNormR_radialBlowUpMap {a b : ℝ} {y : Vec3R} (hy : y ≠ 0)
    (hpos : 0 ≤ a + b * euclidNormR y) :
    euclidNormR (radialBlowUpMap a b y) = a + b * euclidNormR y := by
  rw [radialBlowUpMap_def, euclidNormR_smul_nonneg hpos, euclidNormR_unitRadialNormal hy, mul_one]

/-- Unit radial normal of $F_{a,b}(y)$ coincides with $\hat{y}$ when $y \neq 0$ and
$a + b |y| > 0$. -/
theorem unitRadialNormal_radialBlowUpMap {a b : ℝ} {y : Vec3R} (hy : y ≠ 0)
    (hpos : 0 < a + b * euclidNormR y) :
    unitRadialNormal (radialBlowUpMap a b y) = unitRadialNormal y := by
  have hy_norm : euclidNormR y ≠ 0 := (euclidNormR_pos hy).ne'
  have hc : 0 < (a + b * euclidNormR y) * (euclidNormR y)⁻¹ :=
    mul_pos hpos (inv_pos.mpr (euclidNormR_pos hy))
  have heq : radialBlowUpMap a b y = ((a + b * euclidNormR y) * (euclidNormR y)⁻¹) • y := by
    rw [radialBlowUpMap_def, unitRadialNormal_def, smul_smul]
  rw [heq, unitRadialNormal_smul_pos hc]

/-- Euclidean norm of $F_{a,b}^{-1}(x)$ when $x \neq 0$, $b > 0$, and $|x| \ge a$. -/
theorem euclidNormR_radialBlowUpInv {a b : ℝ} {x : Vec3R} (hx : x ≠ 0) (hb : 0 < b)
    (hxa : a ≤ euclidNormR x) :
    euclidNormR (radialBlowUpInv a b x) = (euclidNormR x - a) / b := by
  have hnn : 0 ≤ (euclidNormR x - a) / b := div_nonneg (sub_nonneg.mpr hxa) hb.le
  rw [radialBlowUpInv_def, euclidNormR_smul_nonneg hnn, euclidNormR_unitRadialNormal hx, mul_one]

/-- Left inverse identity $F_{a,b}^{-1}(F_{a,b}(y)) = y$ when $y \neq 0$, $b \neq 0$, and
$a + b |y| > 0$. -/
theorem radialBlowUpInv_radialBlowUpMap {a b : ℝ} {y : Vec3R} (hy : y ≠ 0) (hb : b ≠ 0)
    (hpos : 0 < a + b * euclidNormR y) :
    radialBlowUpInv a b (radialBlowUpMap a b y) = y := by
  rw [radialBlowUpInv_def, euclidNormR_radialBlowUpMap hy hpos.le,
    unitRadialNormal_radialBlowUpMap hy hpos]
  have hscalar : (a + b * euclidNormR y - a) / b = euclidNormR y := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hb]
  rw [hscalar, euclidNormR_smul_unitRadialNormal]

/-- Right inverse identity $F_{a,b}(F_{a,b}^{-1}(x)) = x$ when $x \neq 0$, $b > 0$, and
$|x| > a$. -/
theorem radialBlowUpMap_radialBlowUpInv {a b : ℝ} {x : Vec3R} (hx : x ≠ 0) (hb : 0 < b)
    (hxa : a < euclidNormR x) :
    radialBlowUpMap a b (radialBlowUpInv a b x) = x := by
  have hc : 0 < ((euclidNormR x - a) / b) * (euclidNormR x)⁻¹ :=
    mul_pos (div_pos (sub_pos.mpr hxa) hb) (inv_pos.mpr (euclidNormR_pos hx))
  have hunit : unitRadialNormal (radialBlowUpInv a b x) = unitRadialNormal x := by
    have heq : radialBlowUpInv a b x = (((euclidNormR x - a) / b) * (euclidNormR x)⁻¹) • x := by
      rw [radialBlowUpInv_def, unitRadialNormal_def, smul_smul]
    rw [heq, unitRadialNormal_smul_pos hc]
  rw [radialBlowUpMap_def, euclidNormR_radialBlowUpInv hx hb hxa.le, hunit]
  have hscalar : a + b * ((euclidNormR x - a) / b) = euclidNormR x := by
    rw [mul_div_cancel₀ _ hb.ne', add_sub_cancel]
  rw [hscalar, euclidNormR_smul_unitRadialNormal]

/-- Algebraic rewrite $F_{a,b}(y) = (a |y|^{-1} + b) y$ valid for all $y \in \mathbb{R}^3$. -/
theorem radialBlowUpMap_eq_smul (a b : ℝ) (y : Vec3R) :
    radialBlowUpMap a b y = (a * (euclidNormR y)⁻¹ + b) • y := by
  by_cases hy : y = 0
  · subst hy; simp [radialBlowUpMap, unitRadialNormal_def]
  · have hr : euclidNormR y ≠ 0 := (euclidNormR_pos hy).ne'
    rw [radialBlowUpMap_def, unitRadialNormal_def, smul_smul]
    congr 1
    field_simp [hr]

/-- Fréchet derivative of `normSqR` at $y$: $D(|y|^2)(v) = 2 (y \cdot v)$. -/
theorem hasFDerivAt_normSqR (y : Vec3R) :
    HasFDerivAt normSqR
      (∑ i : Fin 3, ((2 * y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i))
      y := by
  have heq : normSqR = fun z : Vec3R ↦ z 0 * z 0 + (z 1 * z 1 + z 2 * z 2) := by
    ext z; simp [normSqR_def, dotProduct, Fin.sum_univ_three]; ring
  have hterm : ∀ i : Fin 3, HasFDerivAt (fun z : Vec3R ↦ z i * z i)
      ((2 * y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) y := by
    intro i
    let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
    have hp : HasFDerivAt (fun z : Vec3R ↦ z i) p y := p.hasFDerivAt
    have hm := hp.mul hp
    have hL : y i • p + y i • p = (2 * y i) • p := by
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    rwa [hL] at hm
  have h012 := (hterm 0).add ((hterm 1).add (hterm 2))
  have hsum : (2 * y 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
      ((2 * y 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
       (2 * y 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) =
      ∑ i : Fin 3, ((2 * y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) := by
    rw [Fin.sum_univ_three, add_assoc]
  rw [heq, ← hsum]
  exact h012

/-- Fréchet derivative of `euclidNormR` at $y \neq 0$: $D(|y|)(v) = \hat{y} \cdot v$. -/
theorem hasFDerivAt_euclidNormR {y : Vec3R} (hy : y ≠ 0) :
    HasFDerivAt euclidNormR
      ((euclidNormR y)⁻¹ •
        ∑ i : Fin 3, (y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i))
      y := by
  have hnsq : normSqR y ≠ 0 := (normSqR_pos hy).ne'
  have hr : euclidNormR y ≠ 0 := (euclidNormR_pos hy).ne'
  have hsqrt : HasFDerivAt euclidNormR
      ((1 / (2 * √(normSqR y))) •
        ∑ i : Fin 3, ((2 * y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i))
      y := (hasFDerivAt_normSqR y).sqrt hnsq
  have hL : (1 / (2 * √(normSqR y))) •
      (∑ i : Fin 3, ((2 * y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)) =
      (euclidNormR y)⁻¹ •
        ∑ i : Fin 3, (y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) := by
    ext v
    simp only [Fin.sum_univ_three, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, ← euclidNormR_def]
    field_simp [hr]
  rwa [hL] at hsqrt

/-- Genuine Fréchet derivative of `radialBlowUpMap a b` at $y \neq 0$, matching
`radialBlowUpJacobian a b y` on every tangent vector. -/
theorem hasFDerivAt_radialBlowUpMap (a b : ℝ) {y : Vec3R} (hy : y ≠ 0) :
    HasFDerivAt (radialBlowUpMap a b)
      ((a * (euclidNormR y)⁻¹ + b) • ContinuousLinearMap.id ℝ Vec3R -
        (a * (euclidNormR y ^ 2)⁻¹ * (euclidNormR y)⁻¹) •
          ((∑ i : Fin 3,
              (y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)).smulRight y))
      y := by
  have hr : euclidNormR y ≠ 0 := (euclidNormR_pos hy).ne'
  have heq : radialBlowUpMap a b = fun z : Vec3R ↦ (a * (euclidNormR z)⁻¹ + b) • z :=
    funext (radialBlowUpMap_eq_smul a b)
  rw [heq]
  let Lr : Vec3R →L[ℝ] ℝ :=
    (euclidNormR y)⁻¹ •
      ∑ i : Fin 3, (y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)
  have h_inv : HasFDerivAt (fun z : Vec3R ↦ (euclidNormR z)⁻¹) (-(euclidNormR y ^ 2)⁻¹ • Lr) y :=
    (hasDerivAt_inv hr).comp_hasFDerivAt y (hasFDerivAt_euclidNormR hy)
  have h_scalar : HasFDerivAt (fun z : Vec3R ↦ a * (euclidNormR z)⁻¹ + b)
      (a • (-(euclidNormR y ^ 2)⁻¹ • Lr)) y := by
    have hmul : HasFDerivAt (fun z : Vec3R ↦ a * (euclidNormR z)⁻¹)
        (a • (-(euclidNormR y ^ 2)⁻¹ • Lr)) y := h_inv.const_mul a
    simpa using hmul.add_const b
  have hid : HasFDerivAt (fun z : Vec3R ↦ z) (ContinuousLinearMap.id ℝ Vec3R) y := hasFDerivAt_id y
  have h_smul := h_scalar.smul hid
  have hL : (a * (euclidNormR y)⁻¹ + b) • ContinuousLinearMap.id ℝ Vec3R +
      (a • (-(euclidNormR y ^ 2)⁻¹ • Lr)).smulRight y =
      (a * (euclidNormR y)⁻¹ + b) • ContinuousLinearMap.id ℝ Vec3R -
        (a * (euclidNormR y ^ 2)⁻¹ * (euclidNormR y)⁻¹) •
          ((∑ i : Fin 3, (y i •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)).smulRight y) := by
    ext v k
    simp only [Lr, Fin.sum_univ_three, add_apply, sub_apply, neg_smul,
      neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rwa [hL] at h_smul

/-- Differentiability of `radialBlowUpMap a b` at any $y \neq 0$. -/
theorem differentiableAt_radialBlowUpMap (a b : ℝ) {y : Vec3R} (hy : y ≠ 0) :
    DifferentiableAt ℝ (radialBlowUpMap a b) y :=
  (hasFDerivAt_radialBlowUpMap a b hy).differentiableAt

/-- Exact Jacobian identity: the Fréchet Jacobian matrix `jacobianMat3D (radialBlowUpMap a b) y`
at $y \neq 0$ equals `radialBlowUpJacobian a b y`. -/
theorem jacobianMat3D_radialBlowUpMap (a b : ℝ) {y : Vec3R} (hy : y ≠ 0) :
    jacobianMat3D (radialBlowUpMap a b) y = radialBlowUpJacobian a b y := by
  have hr : euclidNormR y ≠ 0 := (euclidNormR_pos hy).ne'
  rw [jacobianMat3D_eq_of_hasFDerivAt (hasFDerivAt_radialBlowUpMap a b hy)]
  ext i j
  simp only [Matrix.of_apply, Fin.sum_univ_three, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    stdBasisR_apply, radialBlowUpJacobian_apply, angularProj_apply, radialProj_apply,
    unitRadialNormal_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
    field_simp [hr] <;> ring

/-- Determinant of `radialBlowUpJacobian a b y` at $y \neq 0$:
$\det DF_{a,b}(y) = b \left(\frac{a + b |y|}{|y|}\right)^2$. -/
theorem det_radialBlowUpJacobian (a b : ℝ) {y : Vec3R} (hy : y ≠ 0) :
    (radialBlowUpJacobian a b y).det = b * ((a + b * euclidNormR y) / euclidNormR y) ^ 2 :=
  det_radial_angular hy _ _

/-- Positivity of $\det DF_{a,b}(y)$ when $y \neq 0$, $b > 0$, and $a + b |y| > 0$. -/
theorem det_radialBlowUpJacobian_pos {a b : ℝ} {y : Vec3R} (hy : y ≠ 0) (hb : 0 < b)
    (hpos : 0 < a + b * euclidNormR y) :
    0 < (radialBlowUpJacobian a b y).det := by
  rw [det_radialBlowUpJacobian a b hy]
  exact mul_pos hb (sq_pos_of_pos (div_pos hpos (euclidNormR_pos hy)))

/-- Left inverse relation `(radialBlowUpJacobianInv a b y) * (radialBlowUpJacobian a b y) = 1`
when $y \neq 0$, $b \neq 0$, and $a + b |y| \neq 0$. -/
theorem radialBlowUpJacobianInv_mul {a b : ℝ} {y : Vec3R} (hy : y ≠ 0) (hb : b ≠ 0)
    (hpos : a + b * euclidNormR y ≠ 0) :
    radialBlowUpJacobianInv a b y * radialBlowUpJacobian a b y = 1 := by
  have hr : euclidNormR y ≠ 0 := (euclidNormR_pos hy).ne'
  rw [radialBlowUpJacobianInv_def, radialBlowUpJacobian_def, radial_angular_mul hy]
  have h1 : b⁻¹ * b = 1 := inv_mul_cancel₀ hb
  have h2 : euclidNormR y / (a + b * euclidNormR y) * ((a + b * euclidNormR y) / euclidNormR y) =
      1 := by
    rw [div_mul_div_cancel₀ hpos, div_self hr]
  rw [h1, h2, one_smul, one_smul, radialProj_add_angularProj]

/-- Right inverse relation `(radialBlowUpJacobian a b y) * (radialBlowUpJacobianInv a b y) = 1`
when $y \neq 0$, $b \neq 0$, and $a + b |y| \neq 0$. -/
theorem radialBlowUpJacobian_mul_inv {a b : ℝ} {y : Vec3R} (hy : y ≠ 0) (hb : b ≠ 0)
    (hpos : a + b * euclidNormR y ≠ 0) :
    radialBlowUpJacobian a b y * radialBlowUpJacobianInv a b y = 1 := by
  have hr : euclidNormR y ≠ 0 := (euclidNormR_pos hy).ne'
  rw [radialBlowUpJacobian_def, radialBlowUpJacobianInv_def, radial_angular_mul hy]
  have h1 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  have h2 : (a + b * euclidNormR y) / euclidNormR y * (euclidNormR y / (a + b * euclidNormR y)) =
      1 := by
    rw [div_mul_div_cancel₀ hr, div_self hpos]
  rw [h1, h2, one_smul, one_smul, radialProj_add_angularProj]

/-- Push-forward of a scalar multiple $\gamma I$ of the identity tensor by `radialBlowUpMap a b`
evaluated at $x$ with $y = F_{a,b}^{-1}(x)$ ($x \neq 0$, $b > 0$, $|x| > a$):
$(F_{a,b})_*(\gamma I)(x) = \gamma \left( b \left(\frac{|x| - a}{b |x|}\right)^2 P_r(x) +
b^{-1} P_\theta(x) \right)$. -/
theorem pushforward_id_radialBlowUp {a b : ℝ} (γ : ℝ) {x : Vec3R} (hx : x ≠ 0) (hb : 0 < b)
    (hxa : a < euclidNormR x) :
    pushforwardTensor (radialBlowUpInv a b) (radialBlowUpJacobian a b) (fun _ ↦ γ • (1 : Mat3R)) x =
      (γ * b * ((euclidNormR x - a) / (b * euclidNormR x)) ^ 2) • radialProj x +
        (γ * b⁻¹) • angularProj x := by
  set y := radialBlowUpInv a b x with hy_def
  have hy_norm : euclidNormR y = (euclidNormR x - a) / b :=
    euclidNormR_radialBlowUpInv hx hb hxa.le
  have hy_pos : 0 < euclidNormR y := by
    rw [hy_norm]; exact div_pos (sub_pos.mpr hxa) hb
  have hy : y ≠ 0 := ne_zero_of_euclidNormR_pos hy_pos
  have hx_norm : 0 < euclidNormR x := euclidNormR_pos hx
  have hab_eq : a + b * euclidNormR y = euclidNormR x := by
    rw [hy_norm, mul_div_cancel₀ _ hb.ne', add_sub_cancel]
  have hc : 0 < ((euclidNormR x - a) / b) * (euclidNormR x)⁻¹ :=
    mul_pos (div_pos (sub_pos.mpr hxa) hb) (inv_pos.mpr hx_norm)
  have hy_eq_smul : y = (((euclidNormR x - a) / b) * (euclidNormR x)⁻¹) • x := by
    rw [hy_def, radialBlowUpInv_def, unitRadialNormal_def, smul_smul]
  have hPr : radialProj y = radialProj x := by rw [hy_eq_smul, radialProj_smul_pos hc]
  have hPθ : angularProj y = angularProj x := by rw [hy_eq_smul, angularProj_smul_pos hc]
  rw [pushforwardTensor_apply, det_radialBlowUpJacobian a b hy, radialBlowUpJacobian_transpose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, radialBlowUpJacobian_def,
    radial_angular_mul hy, hab_eq, hy_norm, hPr, hPθ, smul_smul, smul_add, smul_smul, smul_smul]
  congr 2 <;>
    (have hsub : euclidNormR x - a ≠ 0 := (sub_pos.mpr hxa).ne'
     have hbh : b ≠ 0 := hb.ne'
     have hxh : euclidNormR x ≠ 0 := hx_norm.ne'
     field_simp [hsub, hbh, hxh])

/-- Special case $\gamma = 1$: push-forward of the free-space identity tensor $I$ by $F_{a,b}$. -/
theorem pushforward_one_radialBlowUp {a b : ℝ} {x : Vec3R} (hx : x ≠ 0) (hb : 0 < b)
    (hxa : a < euclidNormR x) :
    pushforwardTensor (radialBlowUpInv a b) (radialBlowUpJacobian a b) (fun _ ↦ (1 : Mat3R)) x =
      (b * ((euclidNormR x - a) / (b * euclidNormR x)) ^ 2) • radialProj x +
        b⁻¹ • angularProj x := by
  simpa using pushforward_id_radialBlowUp 1 hx hb hxa

/-- Spherical annulus $\{y \in \mathbb{R}^3 \mid r_1 < |y| < r_2\}$. -/
def sphericalAnnulus (r₁ r₂ : ℝ) : Set Vec3R :=
  {y : Vec3R | r₁ < euclidNormR y ∧ euclidNormR y < r₂}

lemma sphericalAnnulus_def (r₁ r₂ : ℝ) :
    sphericalAnnulus r₁ r₂ = {y : Vec3R | r₁ < euclidNormR y ∧ euclidNormR y < r₂} := by rfl

@[simp, grind =] lemma mem_sphericalAnnulus_iff (r₁ r₂ : ℝ) (y : Vec3R) :
    y ∈ sphericalAnnulus r₁ r₂ ↔ r₁ < euclidNormR y ∧ euclidNormR y < r₂ := by exact Iff.rfl

/-- General annulus bijection: for any $0 \le r_1 < r_2$, $b > 0$, and $a + b r_1 \ge 0$,
`radialBlowUpMap a b` maps `sphericalAnnulus r₁ r₂` bijectively onto
`sphericalAnnulus (a + b * r₁) (a + b * r₂)` with two-sided inverse `radialBlowUpInv a b`. -/
theorem bijOn_radialBlowUpMap_annulus {a b r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hb : 0 < b)
    (hab : 0 ≤ a + b * r₁) :
    BijOn (radialBlowUpMap a b) (sphericalAnnulus r₁ r₂)
      (sphericalAnnulus (a + b * r₁) (a + b * r₂)) := by
  have hmaps : MapsTo (radialBlowUpMap a b) (sphericalAnnulus r₁ r₂)
      (sphericalAnnulus (a + b * r₁) (a + b * r₂)) := by
    intro y hy
    rcases hy with ⟨hy₁, hy₂⟩
    have hy_pos : 0 < euclidNormR y := lt_of_le_of_lt hr₁ hy₁
    have hy_ne : y ≠ 0 := ne_zero_of_euclidNormR_pos hy_pos
    have hpos : 0 < a + b * euclidNormR y := by
      have : b * r₁ < b * euclidNormR y := mul_lt_mul_of_pos_left hy₁ hb
      linarith
    rw [mem_sphericalAnnulus_iff, euclidNormR_radialBlowUpMap hy_ne hpos.le]
    exact ⟨by linarith [mul_lt_mul_of_pos_left hy₁ hb],
           by linarith [mul_lt_mul_of_pos_left hy₂ hb]⟩
  have hmaps_inv : MapsTo (radialBlowUpInv a b)
      (sphericalAnnulus (a + b * r₁) (a + b * r₂)) (sphericalAnnulus r₁ r₂) := by
    intro x hx
    rcases hx with ⟨hx₁, hx₂⟩
    have hx_pos : 0 < euclidNormR x := lt_of_le_of_lt hab hx₁
    have hx_ne : x ≠ 0 := ne_zero_of_euclidNormR_pos hx_pos
    have hxa : a < euclidNormR x := by
      have : 0 ≤ b * r₁ := mul_nonneg hb.le hr₁
      linarith
    rw [mem_sphericalAnnulus_iff, euclidNormR_radialBlowUpInv hx_ne hb hxa.le]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hb]; linarith
    · rw [div_lt_iff₀ hb]; linarith
  refine ⟨hmaps, ?_, ?_⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    have h1_pos : 0 < euclidNormR y₁ := lt_of_le_of_lt hr₁ hy₁.1
    have h2_pos : 0 < euclidNormR y₂ := lt_of_le_of_lt hr₁ hy₂.1
    have hp1 : 0 < a + b * euclidNormR y₁ := by linarith [mul_lt_mul_of_pos_left hy₁.1 hb]
    have hp2 : 0 < a + b * euclidNormR y₂ := by linarith [mul_lt_mul_of_pos_left hy₂.1 hb]
    calc y₁ = radialBlowUpInv a b (radialBlowUpMap a b y₁) :=
            (radialBlowUpInv_radialBlowUpMap (ne_zero_of_euclidNormR_pos h1_pos) hb.ne' hp1).symm
      _ = radialBlowUpInv a b (radialBlowUpMap a b y₂) := by rw [heq]
      _ = y₂ := radialBlowUpInv_radialBlowUpMap (ne_zero_of_euclidNormR_pos h2_pos) hb.ne' hp2
  · intro x hx
    refine ⟨radialBlowUpInv a b x, hmaps_inv hx, ?_⟩
    have hx_pos : 0 < euclidNormR x := lt_of_le_of_lt hab hx.1
    have hxa : a < euclidNormR x := by linarith [mul_nonneg hb.le hr₁, hx.1]
    exact radialBlowUpMap_radialBlowUpInv (ne_zero_of_euclidNormR_pos hx_pos) hb hxa

/-- General uniform ellipticity and boundedness of a radial blow-up push-forward of free space
$(\varepsilon_0, \mu_0, \sigma_0) = (I, I, 0)$ on `sphericalAnnulus (a + b * r₁) (a + b * r₂)`
for any $0 < r_1 < r_2$, $b > 0$, and $a + b r_1 > 0$. -/
theorem isRegularEMMedium_radialBlowUpPushforward {a b r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hb : 0 < b) (hab : 0 < a + b * r₁) :
    IsRegularEMMedium (sphericalAnnulus (a + b * r₁) (a + b * r₂))
      (pushforwardTensor (radialBlowUpInv a b) (radialBlowUpJacobian a b) (fun _ ↦ 1))
      (pushforwardTensor (radialBlowUpInv a b) (radialBlowUpJacobian a b) (fun _ ↦ 1))
      (pushforwardTensor (radialBlowUpInv a b) (radialBlowUpJacobian a b) (fun _ ↦ 0))
      (min (b * (r₁ / (a + b * r₂)) ^ 2) b⁻¹)
      (max (b * (r₂ / (a + b * r₁)) ^ 2) b⁻¹) := by
  set c_m := min (b * (r₁ / (a + b * r₂)) ^ 2) b⁻¹
  set c_M := max (b * (r₂ / (a + b * r₁)) ^ 2) b⁻¹
  have hab₂ : 0 < a + b * r₂ := by linarith [mul_lt_mul_of_pos_left hr₁₂ hb]
  have hcm_pos : 0 < c_m := lt_min (mul_pos hb (sq_pos_of_pos (div_pos hr₁ hab₂))) (inv_pos.mpr hb)
  have hcM_pos : 0 < c_M := lt_of_lt_of_le (inv_pos.mpr hb) (le_max_right _ _)
  rw [isRegularEMMedium_iff]
  refine ⟨hcm_pos, hcM_pos, ?_⟩
  intro x hx ξ
  rcases hx with ⟨hx₁, hx₂⟩
  have hx_pos : 0 < euclidNormR x := lt_trans hab hx₁
  have hx_ne : x ≠ 0 := ne_zero_of_euclidNormR_pos hx_pos
  have hxa : a < euclidNormR x := by linarith [mul_pos hb hr₁]
  have hpush := pushforward_one_radialBlowUp hx_ne hb hxa
  have hzero : pushforwardTensor (radialBlowUpInv a b) (radialBlowUpJacobian a b)
      (fun _ ↦ (0 : Mat3R)) x = 0 := pushforwardTensor_zero _ _ _
  have hratio_eq : (euclidNormR x - a) / (b * euclidNormR x) =
      ((euclidNormR x - a) / b) / euclidNormR x := by
    rw [div_div, mul_comm]
  have hy_low : r₁ < (euclidNormR x - a) / b := by rw [lt_div_iff₀ hb]; linarith
  have hy_high : (euclidNormR x - a) / b < r₂ := by rw [div_lt_iff₀ hb]; linarith
  have hlow_frac : r₁ / (a + b * r₂) ≤ (euclidNormR x - a) / (b * euclidNormR x) := by
    rw [hratio_eq, div_le_div_iff₀ hab₂ hx_pos]
    nlinarith
  have hhigh_frac : (euclidNormR x - a) / (b * euclidNormR x) ≤ r₂ / (a + b * r₁) := by
    rw [hratio_eq, div_le_div_iff₀ hx_pos hab]
    nlinarith
  have hα_low : c_m ≤ b * ((euclidNormR x - a) / (b * euclidNormR x)) ^ 2 := by
    refine le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left ?_ hb.le)
    exact pow_le_pow_left₀ (div_pos hr₁ hab₂).le hlow_frac 2
  have hα_high : b * ((euclidNormR x - a) / (b * euclidNormR x)) ^ 2 ≤ c_M := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hb.le) (le_max_left _ _)
    exact pow_le_pow_left₀ (div_pos (sub_pos.mpr hxa) (mul_pos hb hx_pos)).le hhigh_frac 2
  have hlow := le_quadFormR_radial_angular hx_ne hα_low (min_le_right _ _) ξ
  have hhigh := quadFormR_radial_angular_le hx_ne hα_high (le_max_right _ _) ξ
  rw [hpush, hzero, quadFormR_zero]
  exact ⟨hlow, hhigh, hlow, hhigh, le_rfl, mul_nonneg hcM_pos.le (normSqR_nonneg ξ)⟩

end RadialBlowUp

/-! ### General Isotropic Linear Rescaling Maps -/

section LinearRescaling

/-- General isotropic linear rescaling $F_s(y) = s y$ on $\mathbb{R}^3$. -/
def linearRescaleMap (s : ℝ) (y : Vec3R) : Vec3R := s • y

lemma linearRescaleMap_def (s : ℝ) (y : Vec3R) : linearRescaleMap s y = s • y := by rfl

@[simp, grind =] lemma linearRescaleMap_apply (s : ℝ) (y : Vec3R) (i : Fin 3) :
    linearRescaleMap s y i = s * y i := by rfl

/-- Left-right inverse identity $F_{s^{-1}}(F_s(y)) = y$ for $s \neq 0$. -/
@[simp] theorem linearRescaleMap_inv {s : ℝ} (hs : s ≠ 0) (y : Vec3R) :
    linearRescaleMap s⁻¹ (linearRescaleMap s y) = y := by
  rw [linearRescaleMap_def, linearRescaleMap_def, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- Genuine Fréchet derivative of `linearRescaleMap s` at any $y \in \mathbb{R}^3$. -/
theorem hasFDerivAt_linearRescaleMap (s : ℝ) (y : Vec3R) :
    HasFDerivAt (linearRescaleMap s) (s • ContinuousLinearMap.id ℝ Vec3R) y :=
  (hasFDerivAt_id y).const_smul s

/-- Differentiability of `linearRescaleMap s` at every point $y \in \mathbb{R}^3$. -/
theorem differentiableAt_linearRescaleMap (s : ℝ) (y : Vec3R) :
    DifferentiableAt ℝ (linearRescaleMap s) y :=
  (hasFDerivAt_linearRescaleMap s y).differentiableAt

/-- Jacobian matrix of `linearRescaleMap s` at $y$ is $s I_3$. -/
@[simp] theorem jacobianMat3D_linearRescaleMap (s : ℝ) (y : Vec3R) :
    jacobianMat3D (linearRescaleMap s) y = s • (1 : Mat3R) := by
  rw [jacobianMat3D_eq_of_hasFDerivAt (hasFDerivAt_linearRescaleMap s y)]
  ext i j
  simp [stdBasisR_apply, Matrix.one_apply]

/-- Determinant of $s I_3$ in 3D is $s^3$. -/
theorem det_smul_one_mat3R (s : ℝ) : (s • (1 : Mat3R)).det = s ^ 3 := by
  simp [Fintype.card_fin]

/-- Push-forward of a constant isotropic real tensor $\gamma I$ under $F_s(y) = s y$ ($s \neq 0$):
$(F_s)_*(\gamma I)(x) = s^{-1} \gamma I$. -/
theorem pushforward_const_linearRescale {s : ℝ} (hs : s ≠ 0) (γ : ℝ) (x : Vec3R) :
    pushforwardTensor (linearRescaleMap s⁻¹) (fun _ ↦ s • (1 : Mat3R))
      (fun _ ↦ γ • (1 : Mat3R)) x = (s⁻¹ * γ) • (1 : Mat3R) := by
  rw [pushforwardTensor_apply, det_smul_one_mat3R, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [hs]

/-- Push-forward of a constant isotropic complex tensor $\gamma I$ under $F_s(y) = s y$
($s \neq 0$): $(F_s)_*(\gamma I)(x) = s^{-1} \gamma I$. -/
theorem pushforwardComplex_const_linearRescale {s : ℝ} (hs : s ≠ 0) (γ : ℂ) (x : Vec3R) :
    pushforwardComplexTensor (linearRescaleMap s⁻¹) (fun _ ↦ s • (1 : Mat3R))
      (fun _ ↦ γ • (1 : Mat3C)) x = (((s : ℂ)⁻¹) * γ) • (1 : Mat3C) := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hsmul : realToComplexMat (s • (1 : Mat3R)) = (s : ℂ) • (1 : Mat3C) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [pushforwardComplexTensor_apply, det_smul_one_mat3R, Matrix.transpose_smul,
    Matrix.transpose_one, hsmul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, smul_smul, smul_smul, smul_smul,
    Complex.ofReal_pow]
  congr 1
  field_simp [hsC]

/-- Pull-back of a constant isotropic real tensor $\gamma I$ under $F_s(y) = s y$ ($s \neq 0$):
$(F_s)^*(\gamma I)(y) = s \gamma I$. -/
theorem pullback_const_linearRescale {s : ℝ} (hs : s ≠ 0) (γ : ℝ) (y : Vec3R) :
    pullbackTensor (linearRescaleMap s) (fun _ ↦ s⁻¹ • (1 : Mat3R))
      (fun _ ↦ γ • (1 : Mat3R)) y = (s * γ) • (1 : Mat3R) := by
  have heq : linearRescaleMap s = linearRescaleMap s⁻¹⁻¹ := by rw [inv_inv]
  rw [pullbackTensor_def, heq, pushforward_const_linearRescale (inv_ne_zero hs), inv_inv]

/-- Pull-back of a constant isotropic complex tensor $\gamma I$ under $F_s(y) = s y$ ($s \neq 0$):
$(F_s)^*(\gamma I)(y) = s \gamma I$. -/
theorem pullbackComplex_const_linearRescale {s : ℝ} (hs : s ≠ 0) (γ : ℂ) (y : Vec3R) :
    pullbackComplexTensor (linearRescaleMap s) (fun _ ↦ s⁻¹ • (1 : Mat3R))
      (fun _ ↦ γ • (1 : Mat3C)) y = ((s : ℂ) * γ) • (1 : Mat3C) := by
  have heq : linearRescaleMap s = linearRescaleMap s⁻¹⁻¹ := by rw [inv_inv]
  rw [pullbackComplexTensor_def, heq, pushforwardComplex_const_linearRescale (inv_ne_zero hs),
    Complex.ofReal_inv, inv_inv]

end LinearRescaling

end Electromagnetism
