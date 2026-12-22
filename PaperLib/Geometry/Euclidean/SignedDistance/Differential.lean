module

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import PaperLib.Topology.Circle.Geodesic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tangential Differential Operators, Closest-Point Calculus, and Spherical Geodesics

Tangential differential calculus on level sets of signed-distance functions in
`EuclideanSpace ℝ (Fin d)` together with intrinsic spherical and circular geodesic distance:

1. **Surface differential operators**: `outerProd`, `tangentProjMatrix`, `tangentialGrad`,
   `tangentialDiv`, and `surfaceLaplacian`, with symmetry, idempotence, trace identities,
   linearity, and product rules.
2. **Closest-point extension calculus**: Fréchet derivative of `closestPointMap`, tubular and
   zero-level-set gradient formulas for `u ∘ closestPointMap φ`, equality of tangential and ambient
   divergence for tangent vector fields and closest-point extensions, and the surface Laplacian
   identity `surfaceLaplacian φ u x = euclideanDiv (gradient (u ∘ closestPointMap φ)) x`.
3. **Spherical and circular intrinsic geodesic distance**: `sphereGeodesicDist` and
   `planarPolarPoint`, positive scaling invariance, exact polar geodesic formulas, bridge to
   `Circle.geodesicDist`, and an explicit wrap-around witness.

## Main declarations

- `EuclideanGeometry.outerProd`, `EuclideanGeometry.tangentProjMatrix`,
  `EuclideanGeometry.tangentialGrad`, `EuclideanGeometry.tangentialDiv`,
  `EuclideanGeometry.surfaceLaplacian`: outer product, tangential projector, surface gradient,
  surface divergence, and surface Laplacian.
- `EuclideanGeometry.tangentProjMatrix_isSymm`, `EuclideanGeometry.tangentProjMatrix_mul_self`,
  `EuclideanGeometry.trace_tangentProjMatrix`, `EuclideanGeometry.tangentialDiv_eq_sum_inner`,
  `EuclideanGeometry.tangentialDiv_eq_trace`, `EuclideanGeometry.tangentialDiv_smul`: algebraic,
  trace, and product-rule identities for surface operators.
- `EuclideanGeometry.fderiv_closestPointMap_eq`,
  `EuclideanGeometry.fderiv_closestPointMap_of_mem_levelSet_zero`,
  `EuclideanGeometry.inner_gradient_comp_closestPointMap_gradient_eq_zero`,
  `EuclideanGeometry.gradient_comp_closestPointMap`,
  `EuclideanGeometry.gradient_comp_closestPointMap_of_mem_levelSet_zero`,
  `EuclideanGeometry.tangentialDiv_eq_euclideanDiv_of_inner_gradient_eq_zero`,
  `EuclideanGeometry.euclideanDiv_comp_closestPointMap_eq_tangentialDiv`,
  `EuclideanGeometry.surfaceLaplacian_eq_euclideanDiv_gradient_comp_closestPointMap`,
  `EuclideanGeometry.surfaceLaplacian_comp_closestPointMap_eq_euclideanDiv_gradient`,
  `EuclideanGeometry.surfaceLaplacian_comp_closestPointMap`: closest-point extension operator
  equivalences.
- `EuclideanGeometry.sphereGeodesicDist`, `EuclideanGeometry.sphereGeodesicDist_smul`,
  `EuclideanGeometry.planarPolarPoint`, `EuclideanGeometry.sphereGeodesicDist_planarPolarPoint`,
  `EuclideanGeometry.sphereGeodesicDist_planarPolarPoint_of_abs_sub_le_pi`,
  `EuclideanGeometry.sphereGeodesicDist_planarPolarPoint_one_eq_circle_geodesicDist`,
  `EuclideanGeometry.sphereGeodesicDist_planarPolarPoint_wrap_around_ne`: spherical and circular
  intrinsic geodesic distance formulas and wrap-around witness.

## References

* Wenbin Li, Kangzhi Wang, Tingting Fan, *A stochastic gradient descent approach with
  partitioned-truncated singular value decomposition for large-scale inverse problems of
  magnetic modulus data*, arXiv:2201.03964 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace EuclideanGeometry

/-! ### Private calculus helpers -/

section PrivateHelpers

private lemma contDiffAt_gradient_of_contDiffAt_two {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {φ : V → ℝ} {x : V} (hφ : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 1 (gradient φ) x :=
  ((InnerProductSpace.toDual ℝ V).symm.toLinearIsometry.toContinuousLinearMap).contDiff
    |>.contDiffAt.comp x (hφ.fderiv_right (m := 1) (by norm_num))

private lemma differentiableAt_gradient_of_contDiffAt_two {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {φ : V → ℝ} {x : V} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (gradient φ) x :=
  (contDiffAt_gradient_of_contDiffAt_two hφ).differentiableAt one_ne_zero

private lemma hasFDerivAt_innerSL_gradient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
  have h := hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  convert h using 1; ext v; rfl

private lemma fderiv_eq_innerSL_gradient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f x = innerSL ℝ (gradient f x) :=
  (hasFDerivAt_innerSL_gradient hf).fderiv

private lemma hasFDerivAt_smul_of_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} {g : E → F} {x : E}
    (hf0 : f x = 0) (hf : DifferentiableAt ℝ f x) (hg : ContinuousAt g x) :
    HasFDerivAt (fun y ↦ f y • g y) ((fderiv ℝ f x).smulRight (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C, hC⟩ := hf.hasFDerivAt.isBigO_sub.bound
  set M : ℝ := max C 0 + 1
  have hM : 0 < M := by positivity
  have hgpos : 0 < ‖g x‖ + 1 := by positivity
  have h1 := Asymptotics.isLittleO_iff.mp hf.hasFDerivAt.isLittleO
    (show 0 < c / (2 * (‖g x‖ + 1)) by positivity)
  have h2 : ∀ᶠ y in 𝓝 x, ‖g y - g x‖ ≤ c / (2 * M) := by
    have ht : Tendsto (fun y ↦ ‖g y - g x‖) (𝓝 x) (𝓝 0) := by
      simpa using (hg.sub (continuousAt_const (y := g x))).norm.tendsto
    exact ht.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [h1, h2, hC] with y hy1 hy2 hyC
  have hsplit : f y • g y - f x • g x - ((fderiv ℝ f x).smulRight (g x)) (y - x) =
      (f y - f x - fderiv ℝ f x (y - x)) • g x + (f y - f x) • (g y - g x) := by
    simp only [ContinuousLinearMap.smulRight_apply, hf0, zero_smul, sub_zero, smul_sub, sub_smul]
    abel
  rw [hsplit]
  have hb1 : ‖(f y - f x - fderiv ℝ f x (y - x)) • g x‖ ≤ (c / 2) * ‖y - x‖ := by
    rw [norm_smul]
    calc ‖f y - f x - fderiv ℝ f x (y - x)‖ * ‖g x‖
        ≤ (c / (2 * (‖g x‖ + 1)) * ‖y - x‖) * (‖g x‖ + 1) :=
          mul_le_mul hy1 (by linarith) (norm_nonneg _) (by positivity)
      _ = (c / 2) * ‖y - x‖ := by field_simp [hgpos.ne']
  have hb2 : ‖(f y - f x) • (g y - g x)‖ ≤ (c / 2) * ‖y - x‖ := by
    rw [norm_smul]
    have hfy : ‖f y - f x‖ ≤ M * ‖y - x‖ :=
      hyC.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [le_max_left C 0])
        (norm_nonneg _))
    calc ‖f y - f x‖ * ‖g y - g x‖
        ≤ (M * ‖y - x‖) * (c / (2 * M)) :=
          mul_le_mul hfy hy2 (norm_nonneg _) (by positivity)
      _ = (c / 2) * ‖y - x‖ := by field_simp [hM.ne']
  calc ‖(f y - f x - fderiv ℝ f x (y - x)) • g x + (f y - f x) • (g y - g x)‖
      ≤ ‖(f y - f x - fderiv ℝ f x (y - x)) • g x‖ + ‖(f y - f x) • (g y - g x)‖ :=
        norm_add_le _ _
    _ ≤ (c / 2) * ‖y - x‖ + (c / 2) * ‖y - x‖ := add_le_add hb1 hb2
    _ = c * ‖y - x‖ := by ring

private lemma euclideanDiv_congr_eventuallyEq {d : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h : F =ᶠ[𝓝 x] G) :
    euclideanDiv F x = euclideanDiv G x := by
  rw [euclideanDiv_def, euclideanDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ F y i) =ᶠ[𝓝 x] fun y ↦ G y i := h.mono fun y hy ↦ congrArg (fun v ↦ v i) hy
  rw [hi.fderiv_eq]

private lemma euclideanDiv_add {d : ℕ} {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    euclideanDiv (fun y ↦ F y + G y) x = euclideanDiv F x + euclideanDiv G x := by
  rw [euclideanDiv_eq_sum_inner (hF.fun_add hG), euclideanDiv_eq_sum_inner hF,
    euclideanDiv_eq_sum_inner hG, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [fderiv_fun_add hF hG, add_apply, inner_add_right]

private lemma euclideanDiv_sub {d : ℕ} {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    euclideanDiv (fun y ↦ F y - G y) x = euclideanDiv F x - euclideanDiv G x := by
  rw [euclideanDiv_eq_sum_inner (hF.fun_sub hG), euclideanDiv_eq_sum_inner hF,
    euclideanDiv_eq_sum_inner hG, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [fderiv_fun_sub hF hG, sub_apply, inner_sub_right]

private lemma euclideanDiv_smul_right_hasFDerivAt {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x g w : EuclideanSpace ℝ (Fin d)}
    (hF : HasFDerivAt F ((innerSL ℝ g).smulRight w) x) : euclideanDiv F x = ⟪g, w⟫ := by
  rw [euclideanDiv_eq_sum_inner hF.differentiableAt, hF.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_stdBasisVec_right, real_inner_smul_right, inner_stdBasisVec_left]
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring

end PrivateHelpers

/-! ### Outer product, tangential projection matrix, and surface differential operators -/

section SurfaceOperators

variable {d : ℕ}

/-- The rank-one outer product matrix $(u \otimes v)_{ij} = u_i v_j$ of two vectors in
$\mathbb{R}^d$. -/
def outerProd (u v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ u i * v j

lemma outerProd_def (u v : EuclideanSpace ℝ (Fin d)) :
    outerProd u v = Matrix.of fun i j ↦ u i * v j := rfl

@[simp, grind =] lemma outerProd_apply (u v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    outerProd u v i j = u i * v j := rfl

lemma outerProd_eq_vecMulVec (u v : EuclideanSpace ℝ (Fin d)) :
    outerProd u v = Matrix.vecMulVec u.ofLp v.ofLp := rfl

@[simp] lemma outerProd_transpose (u v : EuclideanSpace ℝ (Fin d)) :
    (outerProd u v)ᵀ = outerProd v u := by ext i j; simp [outerProd_apply, mul_comm]

lemma outerProd_isSymm_self (u : EuclideanSpace ℝ (Fin d)) : (outerProd u u).IsSymm :=
  outerProd_transpose u u

@[simp] lemma outerProd_zero_left (v : EuclideanSpace ℝ (Fin d)) : outerProd 0 v = 0 := by
  ext i j; simp

@[simp] lemma outerProd_zero_right (u : EuclideanSpace ℝ (Fin d)) : outerProd u 0 = 0 := by
  ext i j; simp

@[simp]
lemma matVecMul_outerProd (u v w : EuclideanSpace ℝ (Fin d)) :
    matVecMul (outerProd u v) w = ⟪v, w⟫ • u := by
  ext i
  rw [matVecMul_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply]
  simp only [outerProd_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma outerProd_mul_outerProd (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin d)) :
    outerProd u₁ v₁ * outerProd u₂ v₂ = ⟪v₁, u₂⟫ • outerProd u₁ v₂ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, outerProd_apply, PiLp.inner_apply]
  simp only [outerProd_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

@[simp]
lemma trace_outerProd (u v : EuclideanSpace ℝ (Fin d)) : (outerProd u v).trace = ⟪u, v⟫ := by
  rw [Matrix.trace, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.diag_apply, outerProd_apply, RCLike.inner_apply, conj_trivial]; ring

/-- The tangential projection matrix $P_\varphi(x) = I - \nabla\varphi(x) \otimes \nabla\varphi(x)$
associated with a scalar function $\varphi \colon \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def tangentProjMatrix (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  1 - outerProd (gradient φ x) (gradient φ x)

lemma tangentProjMatrix_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tangentProjMatrix φ x = 1 - outerProd (gradient φ x) (gradient φ x) := rfl

@[simp, grind =] lemma tangentProjMatrix_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    tangentProjMatrix φ x i j =
      (if i = j then (1 : ℝ) else 0) - gradient φ x i * gradient φ x j := by
  simp [tangentProjMatrix_def, Matrix.one_apply]

/-- The tangential projection matrix $P_\varphi(x)$ is symmetric. -/
theorem tangentProjMatrix_isSymm (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (tangentProjMatrix φ x).IsSymm := by
  rw [Matrix.IsSymm, tangentProjMatrix_def, Matrix.transpose_sub, Matrix.transpose_one,
    outerProd_transpose]

/-- Matrix-vector action of the tangential projector:
$P_\varphi(x) v = v - \langle \nabla\varphi(x), v \rangle \nabla\varphi(x)$. -/
theorem matVecMul_tangentProjMatrix (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    matVecMul (tangentProjMatrix φ x) v = v - ⟪gradient φ x, v⟫ • gradient φ x := by
  rw [tangentProjMatrix_def, sub_matVecMul, matVecMul_one, matVecMul_outerProd]

/-- When $\|\nabla\varphi(x)\| = 1$, the tangential projection matrix is idempotent:
$P_\varphi(x)^2 = P_\varphi(x)$. -/
theorem tangentProjMatrix_mul_self {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hnorm : ‖gradient φ x‖ = 1) :
    tangentProjMatrix φ x * tangentProjMatrix φ x = tangentProjMatrix φ x := by
  have hinner : ⟪gradient φ x, gradient φ x⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  rw [tangentProjMatrix_def, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one,
    outerProd_mul_outerProd, hinner, one_smul, sub_self, sub_zero]

lemma matVecMul_tangentProjMatrix_idempotent {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hnorm : ‖gradient φ x‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVecMul (tangentProjMatrix φ x) (matVecMul (tangentProjMatrix φ x) v) =
      matVecMul (tangentProjMatrix φ x) v := by
  rw [← matVecMul_mul, tangentProjMatrix_mul_self hnorm]

/-- When $\|\nabla\varphi(x)\| = 1$, the tangential projector annihilates $\nabla\varphi(x)$. -/
theorem matVecMul_tangentProjMatrix_gradient_eq_zero {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hnorm : ‖gradient φ x‖ = 1) :
    matVecMul (tangentProjMatrix φ x) (gradient φ x) = 0 := by
  rw [matVecMul_tangentProjMatrix, real_inner_self_eq_norm_sq, hnorm, one_pow, one_smul, sub_self]

/-- The tangential projector fixes every vector orthogonal to $\nabla\varphi(x)$. -/
theorem matVecMul_tangentProjMatrix_of_inner_eq_zero {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x v : EuclideanSpace ℝ (Fin d)} (hv : ⟪gradient φ x, v⟫ = 0) :
    matVecMul (tangentProjMatrix φ x) v = v := by
  rw [matVecMul_tangentProjMatrix, hv, zero_smul, sub_zero]

/-- When $\|\nabla\varphi(x)\| = 1$, $P_\varphi(x) v$ is orthogonal to $\nabla\varphi(x)$ for
every $v \in \mathbb{R}^d$. -/
theorem inner_matVecMul_tangentProjMatrix_gradient_eq_zero {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hnorm : ‖gradient φ x‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪matVecMul (tangentProjMatrix φ x) v, gradient φ x⟫ = 0 := by
  rw [inner_matVecMul_of_isSymm (tangentProjMatrix_isSymm φ x),
    matVecMul_tangentProjMatrix_gradient_eq_zero hnorm, inner_zero_right]

lemma inner_gradient_matVecMul_tangentProjMatrix_eq_zero {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hnorm : ‖gradient φ x‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪gradient φ x, matVecMul (tangentProjMatrix φ x) v⟫ = 0 := by
  rw [real_inner_comm, inner_matVecMul_tangentProjMatrix_gradient_eq_zero hnorm]

/-- When $\|\nabla\varphi(x)\| = 1$, the trace of the tangential projector equals $d - 1$. -/
theorem trace_tangentProjMatrix {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hnorm : ‖gradient φ x‖ = 1) :
    (tangentProjMatrix φ x).trace = (d : ℝ) - 1 := by
  rw [tangentProjMatrix_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, trace_outerProd,
    real_inner_self_eq_norm_sq, hnorm, one_pow]

/-- The tangential (surface) gradient $\nabla_\Gamma u(x) = P_\varphi(x)\,\nabla u(x)$. -/
noncomputable def tangentialGrad (φ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  matVecMul (tangentProjMatrix φ x) (gradient u x)

lemma tangentialGrad_def (φ u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tangentialGrad φ u x = matVecMul (tangentProjMatrix φ x) (gradient u x) := rfl

lemma tangentialGrad_eq_sub (φ u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tangentialGrad φ u x = gradient u x - ⟪gradient φ x, gradient u x⟫ • gradient φ x := by
  rw [tangentialGrad_def, matVecMul_tangentProjMatrix]

lemma inner_tangentialGrad_gradient_eq_zero {φ u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hnorm : ‖gradient φ x‖ = 1) :
    ⟪tangentialGrad φ u x, gradient φ x⟫ = 0 :=
  inner_matVecMul_tangentProjMatrix_gradient_eq_zero hnorm (gradient u x)

lemma tangentialGrad_eq_gradient_of_inner_eq_zero {φ u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : ⟪gradient φ x, gradient u x⟫ = 0) :
    tangentialGrad φ u x = gradient u x :=
  matVecMul_tangentProjMatrix_of_inner_eq_zero h

@[simp] lemma tangentialGrad_const (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : tangentialGrad φ (fun _ ↦ c) x = 0 := by
  rw [tangentialGrad_def, show gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 by
    simp [gradient], matVecMul_zero]

lemma tangentialGrad_add {φ u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    tangentialGrad φ (fun y ↦ u y + v y) x = tangentialGrad φ u x + tangentialGrad φ v x := by
  rw [tangentialGrad_def, show gradient (fun y ↦ u y + v y) x = gradient u x + gradient v x by
    simp [gradient, fderiv_fun_add hu hv], matVecMul_add, ← tangentialGrad_def,
    ← tangentialGrad_def]

lemma tangentialGrad_sub {φ u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    tangentialGrad φ (fun y ↦ u y - v y) x = tangentialGrad φ u x - tangentialGrad φ v x := by
  rw [tangentialGrad_def, show gradient (fun y ↦ u y - v y) x = gradient u x - gradient v x by
    simp [gradient, fderiv_fun_sub hu hv], matVecMul_sub, ← tangentialGrad_def,
    ← tangentialGrad_def]

lemma tangentialGrad_neg {φ u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    tangentialGrad φ (fun y ↦ -u y) x = -tangentialGrad φ u x := by
  rw [tangentialGrad_def, show gradient (fun y ↦ -u y) x = -gradient u x by
    simp [gradient, fderiv_fun_neg], matVecMul_neg, ← tangentialGrad_def]

lemma tangentialGrad_const_smul {φ u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    tangentialGrad φ (fun y ↦ c * u y) x = c • tangentialGrad φ u x := by
  rw [tangentialGrad_def, show gradient (fun y ↦ c * u y) x = c • gradient u x by
    simp [gradient, fderiv_const_mul hu], matVecMul_smul, ← tangentialGrad_def]

/-- The tangential (surface) divergence
$\mathrm{div}_\Gamma F(x) = \mathrm{div}\,F(x) - \langle DF(x)(\nabla\varphi(x)),
\nabla\varphi(x) \rangle$. -/
noncomputable def tangentialDiv (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  euclideanDiv F x - ⟪fderiv ℝ F x (gradient φ x), gradient φ x⟫

lemma tangentialDiv_def (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    tangentialDiv φ F x = euclideanDiv F x - ⟪fderiv ℝ F x (gradient φ x), gradient φ x⟫ := rfl

/-- At a differentiability point of $F$, the tangential divergence equals the projected basis sum
$\sum_i \langle P_\varphi(x) e_i, DF(x) e_i \rangle$. -/
theorem tangentialDiv_eq_sum_inner {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) :
    tangentialDiv φ F x =
      ∑ i : Fin d, ⟪matVecMul (tangentProjMatrix φ x) (stdBasisVec i),
        fderiv ℝ F x (stdBasisVec i)⟫ := by
  rw [tangentialDiv_def, euclideanDiv_eq_sum_inner hF]
  have hsplit : (∑ i : Fin d, ⟪matVecMul (tangentProjMatrix φ x) (stdBasisVec i),
        fderiv ℝ F x (stdBasisVec i)⟫) =
      (∑ i : Fin d, ⟪stdBasisVec i, fderiv ℝ F x (stdBasisVec i)⟫) -
        ∑ i : Fin d, gradient φ x i * ⟪gradient φ x, fderiv ℝ F x (stdBasisVec i)⟫ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [matVecMul_tangentProjMatrix, inner_sub_left, real_inner_smul_left,
        inner_stdBasisVec_right]
  rw [hsplit]
  congr 1
  calc ⟪fderiv ℝ F x (gradient φ x), gradient φ x⟫
      = ⟪gradient φ x, fderiv ℝ F x (gradient φ x)⟫ := real_inner_comm _ _
    _ = ⟪gradient φ x, fderiv ℝ F x (∑ i : Fin d, gradient φ x i • stdBasisVec i)⟫ := by
          rw [sum_smul_stdBasisVec]
    _ = ∑ i : Fin d, gradient φ x i * ⟪gradient φ x, fderiv ℝ F x (stdBasisVec i)⟫ := by
          rw [map_sum, inner_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, real_inner_smul_right]

/-- At a differentiability point of $F$, the tangential divergence equals the trace of
$P_\varphi(x) \circ DF(x)$. -/
theorem tangentialDiv_eq_trace {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) :
    tangentialDiv φ F x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentProjMatrix φ x)).comp
          (fderiv ℝ F x)).toLinearMap := by
  rw [tangentialDiv_eq_sum_inner hF,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← stdBasisVec_eq_basisFun, ← inner_stdBasisVec_left, ← matVecMul_def,
      inner_matVecMul_right, (tangentProjMatrix_isSymm φ x).eq]

@[simp] lemma tangentialDiv_const (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (c x : EuclideanSpace ℝ (Fin d)) : tangentialDiv φ (fun _ ↦ c) x = 0 := by
  simp [tangentialDiv_def]

lemma tangentialDiv_add {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    tangentialDiv φ (fun y ↦ F y + G y) x = tangentialDiv φ F x + tangentialDiv φ G x := by
  rw [tangentialDiv_def, tangentialDiv_def, tangentialDiv_def, euclideanDiv_add hF hG,
    fderiv_fun_add hF hG, add_apply, inner_add_left]; ring

lemma tangentialDiv_sub {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    tangentialDiv φ (fun y ↦ F y - G y) x = tangentialDiv φ F x - tangentialDiv φ G x := by
  rw [tangentialDiv_def, tangentialDiv_def, tangentialDiv_def, euclideanDiv_sub hF hG,
    fderiv_fun_sub hF hG, sub_apply, inner_sub_left]; ring

/-- Product rule for the Euclidean divergence:
$\mathrm{div}(g F)(x) = \langle \nabla g(x), F(x) \rangle + g(x)\,\mathrm{div}\,F(x)$. -/
theorem euclideanDiv_smul {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g x) (hF : DifferentiableAt ℝ F x) :
    euclideanDiv (fun y ↦ g y • F y) x = ⟪gradient g x, F x⟫ + g x * euclideanDiv F x := by
  have hfd : HasFDerivAt (fun y ↦ g y • F y)
      (g x • fderiv ℝ F x + (innerSL ℝ (gradient g x)).smulRight (F x)) x :=
    (hasFDerivAt_innerSL_gradient hg).smul hF.hasFDerivAt
  rw [euclideanDiv_eq_sum_inner hfd.differentiableAt, euclideanDiv_eq_sum_inner hF, hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_stdBasisVec_right, inner_add_right, real_inner_smul_right, inner_stdBasisVec_left]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_comm, PiLp.inner_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Product rule for the tangential divergence:
$\mathrm{div}_\Gamma(g F)(x) = \langle \nabla_\Gamma g(x), F(x) \rangle + g(x)\,\mathrm{div}_\Gamma
F(x)$. -/
theorem tangentialDiv_smul {φ g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g x) (hF : DifferentiableAt ℝ F x) :
    tangentialDiv φ (fun y ↦ g y • F y) x =
      ⟪tangentialGrad φ g x, F x⟫ + g x * tangentialDiv φ F x := by
  have hfd : HasFDerivAt (fun y ↦ g y • F y)
      (g x • fderiv ℝ F x + (innerSL ℝ (gradient g x)).smulRight (F x)) x :=
    (hasFDerivAt_innerSL_gradient hg).smul hF.hasFDerivAt
  rw [tangentialDiv_def, tangentialDiv_def, euclideanDiv_smul hg hF, hfd.fderiv,
    tangentialGrad_eq_sub, inner_sub_left, real_inner_smul_left]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_add_left, real_inner_smul_left]
  rw [real_inner_comm (gradient g x) (gradient φ x), real_inner_comm (F x) (gradient φ x)]
  ring

lemma tangentialDiv_const_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (c : ℝ) (hF : DifferentiableAt ℝ F x) :
    tangentialDiv φ (fun y ↦ c • F y) x = c * tangentialDiv φ F x := by
  simpa using tangentialDiv_smul (φ := φ) (g := fun _ ↦ c) (differentiableAt_const c) hF

lemma tangentialDiv_neg {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) :
    tangentialDiv φ (fun y ↦ -F y) x = -tangentialDiv φ F x := by
  simpa using tangentialDiv_const_smul (φ := φ) (-1) hF

/-- The surface Laplacian (Laplace–Beltrami operator on a level set)
$\Delta_\Gamma u(x) = \mathrm{div}(P_\varphi \nabla u)(x)$. -/
noncomputable def surfaceLaplacian (φ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  euclideanDiv (tangentialGrad φ u) x

lemma surfaceLaplacian_def (φ u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    surfaceLaplacian φ u x = euclideanDiv (tangentialGrad φ u) x := rfl

@[simp] lemma surfaceLaplacian_const (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : surfaceLaplacian φ (fun _ ↦ c) x = 0 := by
  rw [surfaceLaplacian_def, show tangentialGrad φ (fun _ ↦ c) = fun _ ↦ 0 from
    funext (tangentialGrad_const φ c), euclideanDiv_const]

/-- At any $x \ne 0$, the Hessian of `sphereSignedDist r` equals
$\|x\|^{-1}\,P_{\varphi_r}(x)$. -/
theorem euclideanHessian_sphereSignedDist_eq_inv_norm_smul_tangentProjMatrix (r : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    euclideanHessian (sphereSignedDist r) x =
      ‖x‖⁻¹ • tangentProjMatrix (sphereSignedDist r) x := by
  rw [euclideanHessian_sphereSignedDist r hx, tangentProjMatrix_def,
    gradient_sphereSignedDist r hx, outerProd_eq_vecMulVec]; rfl

end SurfaceOperators

/-! ### Closest-point extension operator calculus -/

section ClosestPointCalculus

variable {d : ℕ}

/-- Explicit Fréchet derivative of `closestPointMap φ` at a $C^2$ point $x$:
$DP_\varphi(x)(v) = v - \varphi(x)\,H_\varphi(x) v - \langle \nabla\varphi(x), v \rangle
\nabla\varphi(x)$. -/
theorem hasFDerivAt_closestPointMap {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    HasFDerivAt (closestPointMap φ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentProjMatrix φ x - φ x • euclideanHessian φ x)) x := by
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ (gradient φ) x := differentiableAt_gradient_of_contDiffAt_two hφ
  have hfd : HasFDerivAt (closestPointMap φ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        (φ x • fderiv ℝ (gradient φ) x +
          (innerSL ℝ (gradient φ x)).smulRight (gradient φ x))) x := by
    rw [show closestPointMap φ = fun y ↦ y - φ y • gradient φ y from funext (closestPointMap_def φ)]
    exact (hasFDerivAt_id x).sub ((hasFDerivAt_innerSL_gradient hφd).smul hgd.hasFDerivAt)
  convert hfd using 1
  ext v
  simp only [← matVecMul_def, sub_matVecMul, smul_matVecMul, matVecMul_tangentProjMatrix,
    sub_apply, ContinuousLinearMap.id_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    fderiv_gradient_eq_matVecMul_euclideanHessian hgd]
  abel_nf

lemma differentiableAt_closestPointMap {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (closestPointMap φ) x :=
  (hasFDerivAt_closestPointMap hφ).differentiableAt

/-- For a $C^2$ function $\varphi$ at $x$, the directional derivative of `closestPointMap φ` is
$v - \varphi(x)\,H_\varphi(x) v - \langle \nabla\varphi(x), v \rangle \nabla\varphi(x)$. -/
theorem fderiv_closestPointMap_eq {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (closestPointMap φ) x v =
      v - φ x • matVecMul (euclideanHessian φ x) v - ⟪gradient φ x, v⟫ • gradient φ x := by
  rw [(hasFDerivAt_closestPointMap hφ).fderiv, ← matVecMul_def, sub_matVecMul, smul_matVecMul,
    matVecMul_tangentProjMatrix]
  abel

/-- On `levelSet φ 0`, the Fréchet derivative of `closestPointMap φ` acts as the tangential
projector $P_\varphi(x)$. -/
theorem fderiv_closestPointMap_of_mem_levelSet_zero {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) (hx0 : x ∈ levelSet φ 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (closestPointMap φ) x v = matVecMul (tangentProjMatrix φ x) v := by
  rw [(hasFDerivAt_closestPointMap hφ).fderiv, ← matVecMul_def, mem_levelSet_iff.mp hx0,
    zero_smul, sub_zero]

/-- For a $C^2$ eikonal function on an open set $U$, $DP_\varphi(x)(\nabla\varphi(x)) = 0$. -/
theorem fderiv_closestPointMap_gradient_eq_zero {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U)
    (heik : IsEikonalOn φ U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    fderiv ℝ (closestPointMap φ) x (gradient φ x) = 0 := by
  have hφ2 : ContDiffAt ℝ 2 φ x := (hC2 x hx).contDiffAt (hU.mem_nhds hx)
  rw [fderiv_closestPointMap_eq hφ2, matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hx,
    smul_zero, sub_zero, real_inner_self_eq_norm_sq, heik.2 x hx, one_pow, one_smul, sub_self]

/-- General chain-rule formula for the gradient of a closest-point extension $u \circ P_\varphi$
at a $C^2$ point $x$. -/
theorem gradient_comp_closestPointMap_eq {φ u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x)
    (hu : DifferentiableAt ℝ u (closestPointMap φ x)) :
    gradient (u ∘ closestPointMap φ) x =
      matVecMul (tangentProjMatrix φ x - φ x • euclideanHessian φ x)
        (gradient u (closestPointMap φ x)) := by
  have hcp := hasFDerivAt_closestPointMap hφ
  have hcomp : DifferentiableAt ℝ (u ∘ closestPointMap φ) x := hu.comp x hcp.differentiableAt
  have hsymm : (tangentProjMatrix φ x - φ x • euclideanHessian φ x).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      (tangentProjMatrix_isSymm φ x).eq, (euclideanHessian_isSymm hφ).eq]
  apply ext_inner_right ℝ
  intro v
  calc ⟪gradient (u ∘ closestPointMap φ) x, v⟫
      = fderiv ℝ (u ∘ closestPointMap φ) x v := by rw [fderiv_eq_innerSL_gradient hcomp]; rfl
    _ = fderiv ℝ u (closestPointMap φ x) (fderiv ℝ (closestPointMap φ) x v) := by
          rw [fderiv_comp x hu hcp.differentiableAt, ContinuousLinearMap.comp_apply]
    _ = ⟪gradient u (closestPointMap φ x),
          matVecMul (tangentProjMatrix φ x - φ x • euclideanHessian φ x) v⟫ := by
          rw [fderiv_eq_innerSL_gradient hu, hcp.fderiv, ← matVecMul_def]; rfl
    _ = ⟪matVecMul (tangentProjMatrix φ x - φ x • euclideanHessian φ x)
          (gradient u (closestPointMap φ x)), v⟫ :=
          (inner_matVecMul_of_isSymm hsymm _ _).symm

/-- For a $C^2$ eikonal function on an open set $U$, the normal derivative of any closest-point
extension $u \circ P_\varphi$ vanishes at every $x \in U$. -/
theorem inner_gradient_comp_closestPointMap_gradient_eq_zero {φ u : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U)
    (heik : IsEikonalOn φ U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hu : DifferentiableAt ℝ u (closestPointMap φ x)) :
    ⟪gradient (u ∘ closestPointMap φ) x, gradient φ x⟫ = 0 := by
  have hφ2 : ContDiffAt ℝ 2 φ x := (hC2 x hx).contDiffAt (hU.mem_nhds hx)
  have hcp := hasFDerivAt_closestPointMap hφ2
  have hcomp : DifferentiableAt ℝ (u ∘ closestPointMap φ) x := hu.comp x hcp.differentiableAt
  calc ⟪gradient (u ∘ closestPointMap φ) x, gradient φ x⟫
      = fderiv ℝ (u ∘ closestPointMap φ) x (gradient φ x) := by
          rw [fderiv_eq_innerSL_gradient hcomp]; rfl
    _ = fderiv ℝ u (closestPointMap φ x) (fderiv ℝ (closestPointMap φ) x (gradient φ x)) := by
          rw [fderiv_comp x hu hcp.differentiableAt, ContinuousLinearMap.comp_apply]
    _ = 0 := by rw [fderiv_closestPointMap_gradient_eq_zero hU hC2 heik hx, map_zero]

/-- On a $C^2$ eikonal open tube `openTube φ R`, the gradient of a closest-point extension
satisfies $\nabla(u \circ P_\varphi)(x) = (I - \varphi(x) H_\varphi(x))\,\nabla_\Gamma
u(P_\varphi(x))$. -/
theorem gradient_comp_closestPointMap {φ u : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hcont : Continuous φ) (hC2 : ContDiffOn ℝ 2 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openTube φ R)
    (hu : DifferentiableAt ℝ u (closestPointMap φ x)) :
    gradient (u ∘ closestPointMap φ) x =
      matVecMul (1 - φ x • euclideanHessian φ x) (tangentialGrad φ u (closestPointMap φ x)) := by
  have hU : IsOpen (openTube φ R) := isOpen_openTube hcont R
  have hφ2 : ContDiffAt ℝ 2 φ x := (hC2 x hx).contDiffAt (hU.mem_nhds hx)
  have hP_cp : tangentProjMatrix φ (closestPointMap φ x) = tangentProjMatrix φ x := by
    rw [tangentProjMatrix_def, tangentProjMatrix_def,
      gradient_closestPointMap_eq hcont hC2 heik hx]
  have hHP : euclideanHessian φ x * tangentProjMatrix φ x = euclideanHessian φ x := by
    ext i j
    rw [← inner_stdBasisVec_matVecMul_stdBasisVec (euclideanHessian φ x * tangentProjMatrix φ x),
      matVecMul_mul, matVecMul_tangentProjMatrix, matVecMul_sub, matVecMul_smul,
      matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hx, smul_zero, sub_zero,
      inner_stdBasisVec_matVecMul_stdBasisVec]
  rw [gradient_comp_closestPointMap_eq hφ2 hu, tangentialGrad_def, hP_cp, ← matVecMul_mul,
    sub_mul, one_mul, smul_mul_assoc, hHP]

/-- On `levelSet φ 0`, the Euclidean gradient of the closest-point extension $u \circ P_\varphi$
equals the tangential gradient $\nabla_\Gamma u$. -/
theorem gradient_comp_closestPointMap_of_mem_levelSet_zero {φ u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) (hx0 : x ∈ levelSet φ 0)
    (hu : DifferentiableAt ℝ u x) :
    gradient (u ∘ closestPointMap φ) x = tangentialGrad φ u x := by
  have hcp : closestPointMap φ x = x := closestPointMap_of_mem_levelSet_zero hx0
  rw [gradient_comp_closestPointMap_eq hφ (hcp.symm ▸ hu), hcp, mem_levelSet_iff.mp hx0,
    zero_smul, sub_zero, ← tangentialGrad_def]

/-- If $\varphi$ is $C^2$ and eikonal on an open set $U$ containing $x$ and a differentiable vector
field $F$ is orthogonal to $\nabla\varphi$ near $x$, then
$\langle DF(x)(\nabla\varphi(x)), \nabla\varphi(x) \rangle = 0$. -/
theorem inner_fderiv_gradient_eq_zero_of_eventually_inner_eq_zero
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ U) (hF : DifferentiableAt ℝ F x)
    (htan : (fun y ↦ ⟪F y, gradient φ y⟫) =ᶠ[𝓝 x] 0) :
    ⟪fderiv ℝ F x (gradient φ x), gradient φ x⟫ = 0 := by
  have hφ2 : ContDiffAt ℝ 2 φ x := (hC2 x hx).contDiffAt (hU.mem_nhds hx)
  have hg : DifferentiableAt ℝ (gradient φ) x := differentiableAt_gradient_of_contDiffAt_two hφ2
  have hfd_inner := hF.hasFDerivAt.inner ℝ hg.hasFDerivAt
  have hderiv_zero : fderiv ℝ (fun y ↦ ⟪F y, gradient φ y⟫) x = 0 := by
    rw [htan.fderiv_eq]; change fderiv ℝ (fun _ ↦ (0 : ℝ)) x = 0; simp
  have heval : fderiv ℝ (fun y ↦ ⟪F y, gradient φ y⟫) x (gradient φ x) = 0 := by
    rw [hderiv_zero]; rfl
  rw [hfd_inner.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, fderiv_gradient_self_eq_zero hU hC2 heik hx, inner_zero_right,
    zero_add] at heval
  exact heval

/-- For a $C^2$ eikonal function $\varphi$ on an open set $U$, if a vector field $F$ is
differentiable at $x \in U$ and satisfies $\langle F, \nabla\varphi \rangle = 0$ near $x$, then
its tangential divergence equals its ambient Euclidean divergence at $x$. -/
theorem tangentialDiv_eq_euclideanDiv_of_inner_gradient_eq_zero
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ U) (hF : DifferentiableAt ℝ F x)
    (htan : (fun y ↦ ⟪F y, gradient φ y⟫) =ᶠ[𝓝 x] 0) :
    tangentialDiv φ F x = euclideanDiv F x := by
  rw [tangentialDiv_def,
    inner_fderiv_gradient_eq_zero_of_eventually_inner_eq_zero hU hC2 heik hx hF htan, sub_zero]

/-- On `levelSet φ 0`, the Euclidean divergence of the closest-point extension $F \circ P_\varphi$
equals the tangential divergence $\mathrm{div}_\Gamma F$. -/
theorem euclideanDiv_comp_closestPointMap_eq_tangentialDiv {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 2 φ x) (hx0 : x ∈ levelSet φ 0) (hF : DifferentiableAt ℝ F x) :
    euclideanDiv (F ∘ closestPointMap φ) x = tangentialDiv φ F x := by
  have hcp0 : closestPointMap φ x = x := closestPointMap_of_mem_levelSet_zero hx0
  have hcp_fd0 : HasFDerivAt (closestPointMap φ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentProjMatrix φ x)) x := by
    simpa [mem_levelSet_iff.mp hx0] using hasFDerivAt_closestPointMap hφ
  have hF_at : HasFDerivAt F (fderiv ℝ F x) (closestPointMap φ x) := by
    rw [hcp0]; exact hF.hasFDerivAt
  have hcomp_fd : HasFDerivAt (F ∘ closestPointMap φ)
      ((fderiv ℝ F x).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentProjMatrix φ x))) x :=
    hF_at.comp x hcp_fd0
  rw [euclideanDiv_eq_trace hcomp_fd.differentiableAt, hcomp_fd.fderiv, tangentialDiv_eq_trace hF]
  exact LinearMap.trace_mul_comm ℝ (fderiv ℝ F x).toLinearMap
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentProjMatrix φ x)).toLinearMap

/-- On `levelSet φ 0` inside a $C^2$ eikonal open tube `openTube φ R` ($R > 0$), for any $u$ that
is $C^2$ at $x$, the surface Laplacian $\Delta_\Gamma u(x)$ equals the Euclidean Laplacian
$\mathrm{div}(\nabla(u \circ P_\varphi))(x)$ of the closest-point extension. -/
theorem surfaceLaplacian_eq_euclideanDiv_gradient_comp_closestPointMap
    {φ u : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (hR : 0 < R) (hcont : Continuous φ)
    (hC2 : ContDiffOn ℝ 2 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R))
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ∈ levelSet φ 0) (hu : ContDiffAt ℝ 2 u x) :
    surfaceLaplacian φ u x = euclideanDiv (gradient (u ∘ closestPointMap φ)) x := by
  have hU : IsOpen (openTube φ R) := isOpen_openTube hcont R
  have hx_tube : x ∈ openTube φ R := by
    simpa [mem_openTube_iff, mem_levelSet_iff.mp hx0] using hR
  have hφ2 : ContDiffAt ℝ 2 φ x := (hC2 x hx_tube).contDiffAt (hU.mem_nhds hx_tube)
  have hcp0 : closestPointMap φ x = x := closestPointMap_of_mem_levelSet_zero hx0
  have hcp_cont : ContinuousAt (closestPointMap φ) x :=
    (differentiableAt_closestPointMap hφ2).continuousAt
  have hcp_hu_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u (closestPointMap φ y) :=
    hcp_cont.tendsto (by
      rw [hcp0]; exact (hu.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num))
  have hev : gradient (u ∘ closestPointMap φ) =ᶠ[𝓝 x]
      fun y ↦ tangentialGrad φ u (closestPointMap φ y) -
        φ y • matVecMul (euclideanHessian φ y) (tangentialGrad φ u (closestPointMap φ y)) := by
    filter_upwards [hU.mem_nhds hx_tube, hcp_hu_ev] with y hy huy
    rw [gradient_comp_closestPointMap hcont hC2 heik hy huy, sub_matVecMul, matVecMul_one,
      smul_matVecMul]
  have hF_diff : DifferentiableAt ℝ (tangentialGrad φ u) x := by
    have hgd := differentiableAt_gradient_of_contDiffAt_two hφ2
    have hud := differentiableAt_gradient_of_contDiffAt_two hu
    rw [show tangentialGrad φ u = fun y ↦ gradient u y - ⟪gradient φ y, gradient u y⟫ • gradient φ y
      from funext (tangentialGrad_eq_sub φ u)]
    exact hud.sub ((hgd.inner ℝ hud).smul hgd)
  have hW_cont : ContinuousAt
      (fun y ↦ matVecMul (euclideanHessian φ y) (tangentialGrad φ u (closestPointMap φ y))) x := by
    have hC1 : ContDiffOn ℝ 1 (gradient φ) (openTube φ R) := fun z hz ↦
      (contDiffAt_gradient_of_contDiffAt_two
        ((hC2 z hz).contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
    have hfd_cont : ContinuousAt (fderiv ℝ (gradient φ)) x :=
      ((hC1.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun z hz ↦
        (fderivWithin_of_isOpen hU hz).symm).continuousAt (hU.mem_nhds hx_tube)
    have hev_W : (fun y ↦ matVecMul (euclideanHessian φ y)
          (tangentialGrad φ u (closestPointMap φ y))) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (gradient φ) y (tangentialGrad φ u (closestPointMap φ y)) := by
      filter_upwards [hU.mem_nhds hx_tube] with y hy
      rw [fderiv_gradient_eq_matVecMul_euclideanHessian
        (differentiableAt_gradient_of_contDiffAt_two ((hC2 y hy).contDiffAt (hU.mem_nhds hy)))]
    exact (hfd_cont.clm_apply (hF_diff.continuousAt.comp_of_eq hcp_cont hcp0)).congr hev_W.symm
  have hφd : DifferentiableAt ℝ φ x := hφ2.differentiableAt (by norm_num)
  have hterm2_fd : HasFDerivAt
      (fun y ↦ φ y • matVecMul (euclideanHessian φ y) (tangentialGrad φ u (closestPointMap φ y)))
      ((innerSL ℝ (gradient φ x)).smulRight
        (matVecMul (euclideanHessian φ x) (tangentialGrad φ u (closestPointMap φ x)))) x := by
    simpa [fderiv_eq_innerSL_gradient hφd] using
      hasFDerivAt_smul_of_eq_zero (mem_levelSet_iff.mp hx0) hφd hW_cont
  have hterm1_diff : DifferentiableAt ℝ (tangentialGrad φ u ∘ closestPointMap φ) x :=
    (hcp0.symm ▸ hF_diff).comp x (differentiableAt_closestPointMap hφ2)
  have htan_ev : (fun y ↦ ⟪tangentialGrad φ u y, gradient φ y⟫) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx_tube] with y hy
    exact inner_tangentialGrad_gradient_eq_zero (heik.2 y hy)
  have hterm2_div :
      euclideanDiv (fun y ↦ φ y • matVecMul (euclideanHessian φ y)
        (tangentialGrad φ u (closestPointMap φ y))) x = 0 := by
    rw [euclideanDiv_smul_right_hasFDerivAt hterm2_fd,
      ← inner_matVecMul_of_isSymm (euclideanHessian_isSymm hφ2),
      matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hx_tube, inner_zero_left]
  rw [euclideanDiv_congr_eventuallyEq hev,
    show (fun y ↦ tangentialGrad φ u (closestPointMap φ y) -
        φ y • matVecMul (euclideanHessian φ y) (tangentialGrad φ u (closestPointMap φ y))) =
      fun y ↦ (tangentialGrad φ u ∘ closestPointMap φ) y -
        φ y • matVecMul (euclideanHessian φ y) (tangentialGrad φ u (closestPointMap φ y)) from rfl,
    euclideanDiv_sub hterm1_diff hterm2_fd.differentiableAt, hterm2_div, sub_zero,
    euclideanDiv_comp_closestPointMap_eq_tangentialDiv hφ2 hx0 hF_diff,
    tangentialDiv_eq_euclideanDiv_of_inner_gradient_eq_zero hU hC2 heik hx_tube hF_diff htan_ev,
    surfaceLaplacian_def]

/-- On `levelSet φ 0` inside an open set $U$ where $\varphi$ is $C^2$ and eikonal, if $u$ is $C^2$
at $x$, then the surface Laplacian of $u \circ P_\varphi$ equals the Euclidean Laplacian of
$u \circ P_\varphi$ at $x$. -/
theorem surfaceLaplacian_comp_closestPointMap_eq_euclideanDiv_gradient
    {φ u : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ U) (hx0 : x ∈ levelSet φ 0) (hu : ContDiffAt ℝ 2 u x) :
    surfaceLaplacian φ (u ∘ closestPointMap φ) x =
      euclideanDiv (gradient (u ∘ closestPointMap φ)) x := by
  have hφ2 : ContDiffAt ℝ 2 φ x := (hC2 x hx).contDiffAt (hU.mem_nhds hx)
  have hcp0 : closestPointMap φ x = x := closestPointMap_of_mem_levelSet_zero hx0
  have hcp_hu_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u (closestPointMap φ y) :=
    (differentiableAt_closestPointMap hφ2).continuousAt.tendsto (by
      rw [hcp0]; exact (hu.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num))
  have heq : tangentialGrad φ (u ∘ closestPointMap φ) =ᶠ[𝓝 x]
      gradient (u ∘ closestPointMap φ) := by
    filter_upwards [hU.mem_nhds hx, hcp_hu_ev] with y hy huy
    refine tangentialGrad_eq_gradient_of_inner_eq_zero ?_
    rw [real_inner_comm]
    exact inner_gradient_comp_closestPointMap_gradient_eq_zero hU hC2 heik hy huy
  rw [surfaceLaplacian_def, euclideanDiv_congr_eventuallyEq heq]

/-- On `levelSet φ 0` inside a $C^2$ eikonal open tube `openTube φ R` ($R > 0$), for any $u$ that
is $C^2$ at $x$, the surface Laplacian is invariant under closest-point extension:
$\Delta_\Gamma(u \circ P_\varphi)(x) = \Delta_\Gamma u(x)$. -/
theorem surfaceLaplacian_comp_closestPointMap {φ u : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hR : 0 < R) (hcont : Continuous φ) (hC2 : ContDiffOn ℝ 2 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) {x : EuclideanSpace ℝ (Fin d)}
    (hx0 : x ∈ levelSet φ 0) (hu : ContDiffAt ℝ 2 u x) :
    surfaceLaplacian φ (u ∘ closestPointMap φ) x = surfaceLaplacian φ u x := by
  have hx_tube : x ∈ openTube φ R := by
    simpa [mem_openTube_iff, mem_levelSet_iff.mp hx0] using hR
  rw [surfaceLaplacian_comp_closestPointMap_eq_euclideanDiv_gradient (isOpen_openTube hcont R)
    hC2 heik hx_tube hx0 hu,
    ← surfaceLaplacian_eq_euclideanDiv_gradient_comp_closestPointMap hR hcont hC2 heik hx0 hu]

end ClosestPointCalculus

/-! ### Spherical and circular intrinsic geodesic distance -/

section SphericalGeodesics

variable {d : ℕ}

/-- Intrinsic geodesic distance $d_{S_r}(x, y) = r \arccos\bigl(\frac{\langle x, y \rangle}{\|x\|
\|y\|}\bigr)$ along the sphere of radius $r$ centered at the origin in $\mathbb{R}^d$. -/
noncomputable def sphereGeodesicDist (r : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  r * Real.arccos (⟪x, y⟫ / (‖x‖ * ‖y‖))

lemma sphereGeodesicDist_def (r : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    sphereGeodesicDist r x y = r * Real.arccos (⟪x, y⟫ / (‖x‖ * ‖y‖)) := rfl

lemma sphereGeodesicDist_comm (r : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    sphereGeodesicDist r x y = sphereGeodesicDist r y x := by
  rw [sphereGeodesicDist_def, sphereGeodesicDist_def, real_inner_comm, mul_comm ‖x‖ ‖y‖]

lemma sphereGeodesicDist_nonneg {r : ℝ} (hr : 0 ≤ r) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sphereGeodesicDist r x y := mul_nonneg hr (Real.arccos_nonneg _)

lemma sphereGeodesicDist_le_mul_pi {r : ℝ} (hr : 0 ≤ r) (x y : EuclideanSpace ℝ (Fin d)) :
    sphereGeodesicDist r x y ≤ r * Real.pi := mul_le_mul_of_nonneg_left (Real.arccos_le_pi _) hr

@[simp] lemma sphereGeodesicDist_self {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    sphereGeodesicDist r x x = 0 := by
  have hne : ‖x‖ * ‖x‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hx)
  rw [sphereGeodesicDist_def, real_inner_self_eq_norm_sq, sq, div_self hne, Real.arccos_one,
    mul_zero]

/-- Positive homogeneity (scaling law) of spherical geodesic distance:
$d_{S_{cr}}(cx, cy) = c\,d_{S_r}(x, y)$ for all $c > 0$. -/
theorem sphereGeodesicDist_smul {r c : ℝ} (hc : 0 < c) (x y : EuclideanSpace ℝ (Fin d)) :
    sphereGeodesicDist (c * r) (c • x) (c • y) = c * sphereGeodesicDist r x y := by
  rw [sphereGeodesicDist_def, sphereGeodesicDist_def, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_assoc]
  congr 3
  calc c * (c * ⟪x, y⟫) / (c * ‖x‖ * (c * ‖y‖))
      = (c * c * ⟪x, y⟫) / (c * c * (‖x‖ * ‖y‖)) := by ring
    _ = ⟪x, y⟫ / (‖x‖ * ‖y‖) := mul_div_mul_left _ _ (mul_ne_zero hc.ne' hc.ne')

/-- Planar polar coordinates $(r \cos \theta, r \sin \theta) \in \mathbb{R}^2$. -/
noncomputable def planarPolarPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

lemma planarPolarPoint_def (r θ : ℝ) :
    planarPolarPoint r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := rfl

@[simp, grind =] lemma planarPolarPoint_zero_apply (r θ : ℝ) :
    planarPolarPoint r θ 0 = r * Real.cos θ := rfl

@[simp, grind =] lemma planarPolarPoint_one_apply (r θ : ℝ) :
    planarPolarPoint r θ 1 = r * Real.sin θ := rfl

lemma planarPolarPoint_smul (c r θ : ℝ) :
    c • planarPolarPoint r θ = planarPolarPoint (c * r) θ := by
  ext i; fin_cases i <;> simp [mul_assoc]

lemma norm_planarPolarPoint_eq_abs (r θ : ℝ) : ‖planarPolarPoint r θ‖ = |r| := by
  have hsq : ‖planarPolarPoint r θ‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, planarPolarPoint_zero_apply, planarPolarPoint_one_apply]
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

/-- For $r \ge 0$, the planar polar point $(r \cos \theta, r \sin \theta)$ has Euclidean norm
$r$. -/
theorem norm_planarPolarPoint {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖planarPolarPoint r θ‖ = r := by
  rw [norm_planarPolarPoint_eq_abs, abs_of_nonneg hr]

lemma planarPolarPoint_mem_sphere {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    planarPolarPoint r θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
  simp [norm_planarPolarPoint hr]

/-- Inner product of two planar polar points:
$\langle (r_1 \cos\theta_1, r_1 \sin\theta_1), (r_2 \cos\theta_2, r_2 \sin\theta_2) \rangle =
r_1 r_2 \cos(\theta_1 - \theta_2)$. -/
theorem inner_planarPolarPoint (r₁ r₂ θ₁ θ₂ : ℝ) :
    ⟪planarPolarPoint r₁ θ₁, planarPolarPoint r₂ θ₂⟫ = r₁ * r₂ * Real.cos (θ₁ - θ₂) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, planarPolarPoint_zero_apply,
    planarPolarPoint_one_apply, Real.cos_sub]
  ring

/-- Exact polar geodesic distance on the circle of radius $r > 0$:
$d_{S_r}((r\cos\theta_1, r\sin\theta_1), (r\cos\theta_2, r\sin\theta_2)) =
r \arccos(\cos(\theta_1 - \theta_2))$. -/
theorem sphereGeodesicDist_planarPolarPoint {r : ℝ} (hr : 0 < r) (θ₁ θ₂ : ℝ) :
    sphereGeodesicDist r (planarPolarPoint r θ₁) (planarPolarPoint r θ₂) =
      r * Real.arccos (Real.cos (θ₁ - θ₂)) := by
  rw [sphereGeodesicDist_def, inner_planarPolarPoint, norm_planarPolarPoint hr.le,
    norm_planarPolarPoint hr.le, mul_div_cancel_left₀ _ (mul_ne_zero hr.ne' hr.ne')]

/-- When $|\theta_1 - \theta_2| \le \pi$ and $r > 0$, the circular geodesic distance reduces to
$r |\theta_1 - \theta_2|$. -/
theorem sphereGeodesicDist_planarPolarPoint_of_abs_sub_le_pi {r : ℝ} (hr : 0 < r) {θ₁ θ₂ : ℝ}
    (hθ : |θ₁ - θ₂| ≤ Real.pi) :
    sphereGeodesicDist r (planarPolarPoint r θ₁) (planarPolarPoint r θ₂) = r * |θ₁ - θ₂| := by
  rw [sphereGeodesicDist_planarPolarPoint hr, ← Real.cos_abs (θ₁ - θ₂),
    Real.arccos_cos (abs_nonneg _) hθ]

/-- Bridge to `Circle.geodesicDist`: for $r > 0$, the geodesic distance on the planar circle of
radius $r$ equals $r \cdot \mathrm{geodesicDist}(\exp(i\theta_1), \exp(i\theta_2))$. -/
theorem sphereGeodesicDist_planarPolarPoint_eq_mul_circle_geodesicDist {r : ℝ} (hr : 0 < r)
    (θ₁ θ₂ : ℝ) :
    sphereGeodesicDist r (planarPolarPoint r θ₁) (planarPolarPoint r θ₂) =
      r * Circle.geodesicDist (Circle.exp θ₁) (Circle.exp θ₂) := by
  rw [sphereGeodesicDist_planarPolarPoint hr]
  congr 1
  set z : Circle := Circle.exp θ₂ * (Circle.exp θ₁)⁻¹
  have hz : z = Circle.exp (θ₂ - θ₁) := by simp [z, Circle.exp_sub, div_eq_mul_inv]
  have hre : (z : ℂ).re = Real.cos (θ₁ - θ₂) := by
    rw [hz, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [← Real.cos_neg, neg_sub]
  have hcos : (z : ℂ).re = Real.cos |Complex.arg (z : ℂ)| := by
    rw [Real.cos_abs, Complex.cos_arg z.coe_ne_zero, z.norm_coe, div_one]
  rw [Circle.geodesicDist_eq_abs_arg_div, ← hre, hcos,
    Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]

/-- On the unit circle ($r = 1$), `sphereGeodesicDist` agrees identically with
`Circle.geodesicDist` under the polar/exponential parametrization. -/
theorem sphereGeodesicDist_planarPolarPoint_one_eq_circle_geodesicDist (θ₁ θ₂ : ℝ) :
    sphereGeodesicDist 1 (planarPolarPoint 1 θ₁) (planarPolarPoint 1 θ₂) =
      Circle.geodesicDist (Circle.exp θ₁) (Circle.exp θ₂) := by
  simpa using sphereGeodesicDist_planarPolarPoint_eq_mul_circle_geodesicDist zero_lt_one θ₁ θ₂

/-- Wrap-around witness showing that $\arccos(\cos(\theta_1 - \theta_2))$ differs from
$|\theta_1 - \theta_2|$ when $|\theta_1 - \theta_2| > \pi$: at $\theta_1 = -3\pi/4$ and
$\theta_2 = 3\pi/4$, $\arccos(\cos(\theta_1 - \theta_2)) = \pi / 2 \ne 3\pi / 2 =
|\theta_1 - \theta_2|$. -/
theorem arccos_cos_wrap_around_witness :
    Real.arccos (Real.cos ((-3 * Real.pi / 4) - (3 * Real.pi / 4))) = Real.pi / 2 ∧
      Real.pi / 2 ≠ |(-3 * Real.pi / 4) - (3 * Real.pi / 4)| := by
  have hsub : (-3 * Real.pi / 4) - (3 * Real.pi / 4) = -(3 * Real.pi / 2) := by ring
  have hcos : Real.cos (-(3 * Real.pi / 2)) = 0 := by
    rw [Real.cos_neg, show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  refine ⟨by rw [hsub, hcos, Real.arccos_zero], ?_⟩
  rw [hsub, abs_neg, abs_of_pos (by positivity : 0 < 3 * Real.pi / 2)]
  linarith [Real.pi_pos]

/-- On any circle of radius $r > 0$, the intrinsic geodesic distance between polar angles
$-3\pi/4$ and $3\pi/4$ equals $r \pi / 2$ and strictly differs from $r |-3\pi/4 - 3\pi/4|$. -/
theorem sphereGeodesicDist_planarPolarPoint_wrap_around_ne {r : ℝ} (hr : 0 < r) :
    sphereGeodesicDist r (planarPolarPoint r (-3 * Real.pi / 4))
        (planarPolarPoint r (3 * Real.pi / 4)) = r * (Real.pi / 2) ∧
      sphereGeodesicDist r (planarPolarPoint r (-3 * Real.pi / 4))
        (planarPolarPoint r (3 * Real.pi / 4)) ≠
        r * |(-3 * Real.pi / 4) - (3 * Real.pi / 4)| := by
  obtain ⟨hval, hne⟩ := arccos_cos_wrap_around_witness
  rw [sphereGeodesicDist_planarPolarPoint hr, hval]
  exact ⟨rfl, fun h ↦ hne (mul_left_cancel₀ hr.ne' h)⟩

end SphericalGeodesics

end EuclideanGeometry
