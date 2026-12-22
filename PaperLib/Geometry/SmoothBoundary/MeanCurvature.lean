module

public import PaperLib.Geometry.SmoothBoundary.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Tangential Calculus, Shape Operator, and Scalar Boundary Mean Curvature

This module develops the extrinsic boundary differential geometry of smooth Euclidean domains
`Ω ⊆ ℝⁿ` (`n ≥ 2`) in `TauCeti.PDE`, adopting the geometric-analysis convention in which scalar
boundary mean curvature is the trace of the outward shape operator (`(n - 1) / r` on `ball c r`):

1. **Tangential projection (`boundaryTangentialProj`)**: orthogonal projection onto
   `(ℝ ∙ ν_out(x))ᗮ`, symmetry, idempotence, contractivity, and trace `n - 1` along `∂(interior Ω)`.
2. **Tangential calculus (`boundaryTangentialDeriv`, `boundaryTangentialDiv`)**: tangential Fréchet
   derivative and divergence, intrinsic boundary invariance, and reduction to `divVec`.
3. **Outward shape operator and mean curvature (`boundaryShapeOperator`, `boundaryMeanCurvature`,
   `IsMeanConvex`, `IsStrictlyMeanConvex`)**: extension independence, symmetry, continuity along
   `frontier Ω`, `surfaceMeasure` integrability, and implicit defining-function formulas.
4. **Rigid-motion invariance**: covariance and invariance under `ℝⁿ ≃ᵃⁱ[ℝ] ℝⁿ`.
5. **Balls and spherical shells**: explicit pointwise curvatures and boundary integrals on
   `closedBall c r` and `closedBall c r₂ \ ball c r₁`, including 3D Minkowski sharpness witnesses.

## Main declarations

* `TauCeti.PDE.boundaryTangentialProj`, `TauCeti.PDE.boundaryTangentialDeriv`,
  `TauCeti.PDE.boundaryTangentialDiv`
* `TauCeti.PDE.IsOutwardNormalExtensionAt`, `TauCeti.PDE.boundaryShapeOperator`,
  `TauCeti.PDE.boundaryMeanCurvature`, `TauCeti.PDE.IsMeanConvex`,
  `TauCeti.PDE.IsStrictlyMeanConvex`
* `TauCeti.PDE.continuousOn_boundaryMeanCurvature`, `TauCeti.PDE.integrable_boundaryMeanCurvature`,
  `TauCeti.PDE.boundaryMeanCurvature_affineIsometryEquiv_image`
* `TauCeti.PDE.boundaryMeanCurvature_closedBall`,
  `TauCeti.PDE.integral_boundaryMeanCurvature_closedBall`,
  `TauCeti.PDE.boundaryMeanCurvature_annulus_outer`,
  `TauCeti.PDE.boundaryMeanCurvature_annulus_inner`,
  `TauCeti.PDE.integral_boundaryMeanCurvature_annulus`,
  `TauCeti.PDE.integral_boundaryMeanCurvature_annulus_three`

## References

* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Gradient InnerProductSpace Real

namespace TauCeti.PDE

/-! ### Tangential Projection onto the Boundary Tangent Hyperplane -/

section TangentialProjection

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Orthogonal projection `I - ν_out(x) ⊗ ν_out(x)` onto the tangent hyperplane orthogonal to
`boundaryOutwardUnitNormal Ω x` in `ℝⁿ` (equal to `id` outside `frontier (interior Ω)`). -/
def boundaryTangentialProj (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
    (innerSL ℝ (boundaryOutwardUnitNormal Ω x)).smulRight (boundaryOutwardUnitNormal Ω x)

theorem boundaryTangentialProj_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialProj Ω x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
      (innerSL ℝ (boundaryOutwardUnitNormal Ω x)).smulRight (boundaryOutwardUnitNormal Ω x) := by
  rw [boundaryTangentialProj]

@[simp, grind =]
theorem boundaryTangentialProj_apply (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x v : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialProj Ω x v =
      v - ⟪boundaryOutwardUnitNormal Ω x, v⟫_ℝ • boundaryOutwardUnitNormal Ω x := by
  rw [boundaryTangentialProj_def]; simp

@[simp] theorem boundaryTangentialProj_interior (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialProj (interior Ω) x = boundaryTangentialProj Ω x := by ext v i; simp

@[simp] theorem boundaryTangentialProj_of_notMem_frontier {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ frontier (interior Ω)) :
    boundaryTangentialProj Ω x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext v i; simp [boundaryOutwardUnitNormal_of_notMem_frontier hx]

theorem boundaryTangentialProj_outwardUnitNormal (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) :
    boundaryTangentialProj Ω x (boundaryOutwardUnitNormal Ω x) = 0 := by
  rw [boundaryTangentialProj_apply, real_inner_self_eq_norm_sq,
    norm_boundaryOutwardUnitNormal hn hΩ hx, one_pow, one_smul, sub_self]

theorem boundaryTangentialProj_inwardUnitNormal (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) :
    boundaryTangentialProj Ω x (boundaryInwardUnitNormal Ω x) = 0 := by
  rw [← neg_boundaryOutwardUnitNormal, map_neg,
    boundaryTangentialProj_outwardUnitNormal hn hΩ hx, neg_zero]

theorem boundaryTangentialProj_eq_self_of_inner_eq_zero {x v : EuclideanSpace ℝ (Fin n)}
    (hv : ⟪boundaryOutwardUnitNormal Ω x, v⟫_ℝ = 0) :
    boundaryTangentialProj Ω x v = v := by simp [hv]

theorem inner_boundaryOutwardUnitNormal_boundaryTangentialProj (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪boundaryOutwardUnitNormal Ω x, boundaryTangentialProj Ω x v⟫_ℝ = 0 := by
  rw [boundaryTangentialProj_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_boundaryOutwardUnitNormal hn hΩ hx, one_pow, mul_one, sub_self]

theorem inner_boundaryTangentialProj_boundaryOutwardUnitNormal (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪boundaryTangentialProj Ω x v, boundaryOutwardUnitNormal Ω x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_boundaryOutwardUnitNormal_boundaryTangentialProj hn hΩ hx v]

/-- `boundaryTangentialProj Ω x` is symmetric with respect to the Euclidean inner product. -/
theorem inner_boundaryTangentialProj_left (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x u v : EuclideanSpace ℝ (Fin n)) :
    ⟪boundaryTangentialProj Ω x u, v⟫_ℝ = ⟪u, boundaryTangentialProj Ω x v⟫_ℝ := by
  rw [boundaryTangentialProj_apply, boundaryTangentialProj_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (boundaryOutwardUnitNormal Ω x) u,
    real_inner_comm u (boundaryOutwardUnitNormal Ω x)]; ring

theorem boundaryTangentialProj_idem (hn : 2 ≤ n) (hΩ : IsSmoothBoundedDomain (interior Ω))
    (x v : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialProj Ω x (boundaryTangentialProj Ω x v) = boundaryTangentialProj Ω x v := by
  by_cases hx : x ∈ frontier (interior Ω)
  · exact boundaryTangentialProj_eq_self_of_inner_eq_zero
      (inner_boundaryOutwardUnitNormal_boundaryTangentialProj hn hΩ hx v)
  · simp [boundaryTangentialProj_of_notMem_frontier hx]

@[simp]
theorem boundaryTangentialProj_comp_self (hn : 2 ≤ n) (hΩ : IsSmoothBoundedDomain (interior Ω))
    (x : EuclideanSpace ℝ (Fin n)) :
    (boundaryTangentialProj Ω x).comp (boundaryTangentialProj Ω x) =
      boundaryTangentialProj Ω x :=
  ContinuousLinearMap.ext fun v ↦ boundaryTangentialProj_idem hn hΩ x v

/-- Orthogonal tangential projection does not increase Euclidean norm. -/
theorem norm_boundaryTangentialProj_apply_le (hn : 2 ≤ n) (hΩ : IsSmoothBoundedDomain (interior Ω))
    (x v : EuclideanSpace ℝ (Fin n)) : ‖boundaryTangentialProj Ω x v‖ ≤ ‖v‖ := by
  by_cases hx : x ∈ frontier (interior Ω)
  · have horth : ⟪boundaryTangentialProj Ω x v,
        ⟪boundaryOutwardUnitNormal Ω x, v⟫_ℝ • boundaryOutwardUnitNormal Ω x⟫_ℝ = 0 := by
      rw [real_inner_smul_right, inner_boundaryTangentialProj_boundaryOutwardUnitNormal hn hΩ hx v,
        mul_zero]
    have horth' : ⟪⟪boundaryOutwardUnitNormal Ω x, v⟫_ℝ • boundaryOutwardUnitNormal Ω x,
        boundaryTangentialProj Ω x v⟫_ℝ = 0 := by rw [real_inner_comm, horth]
    have hpyth : ‖v‖ ^ 2 = ‖boundaryTangentialProj Ω x v‖ ^ 2 +
        ‖⟪boundaryOutwardUnitNormal Ω x, v⟫_ℝ • boundaryOutwardUnitNormal Ω x‖ ^ 2 := by
      conv_lhs => rw [show v = boundaryTangentialProj Ω x v +
        ⟪boundaryOutwardUnitNormal Ω x, v⟫_ℝ • boundaryOutwardUnitNormal Ω x by simp]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, horth,
        horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    nlinarith [sq_nonneg ‖⟪boundaryOutwardUnitNormal Ω x, v⟫_ℝ • boundaryOutwardUnitNormal Ω x‖,
      norm_nonneg (boundaryTangentialProj Ω x v), norm_nonneg v]
  · simp [boundaryTangentialProj_of_notMem_frontier hx]

private theorem trace_smulRight_innerSL (u w : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) ((innerSL ℝ u).smulRight w).toLinearMap =
      ⟪u, w⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [EuclideanSpace.inner_single_left, mul_comm]

/-- Along `frontier (interior Ω)` (`n ≥ 2`), `boundaryTangentialProj Ω x` has trace `n - 1`. -/
theorem trace_boundaryTangentialProj (hn : 2 ≤ n) (hΩ : IsSmoothBoundedDomain (interior Ω))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (interior Ω)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (boundaryTangentialProj Ω x).toLinearMap =
      (n : ℝ) - 1 := by
  rw [boundaryTangentialProj_def, ContinuousLinearMap.toLinearMap_sub, map_sub,
    ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin,
    trace_smulRight_innerSL, real_inner_self_eq_norm_sq,
    norm_boundaryOutwardUnitNormal hn hΩ hx, one_pow]

end TangentialProjection

/-! ### Tangential Derivative and Tangential Divergence -/

section TangentialCalculus

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private theorem divVec_eq_trace {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) :
    divVec F x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ F x).toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [divVec_eq_sum_orthonormalBasis b, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, real_inner_comm]

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Boundary tangential Fréchet derivative** `(fderiv ℝ f x).comp (boundaryTangentialProj Ω x)`
of `f : ℝⁿ → E` along `∂Ω` at `x`. -/
def boundaryTangentialDeriv (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
  (fderiv ℝ f x).comp (boundaryTangentialProj Ω x)

theorem boundaryTangentialDeriv_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialDeriv Ω f x = (fderiv ℝ f x).comp (boundaryTangentialProj Ω x) := by
  rw [boundaryTangentialDeriv]

@[simp, grind =]
theorem boundaryTangentialDeriv_apply (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → E) (x v : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialDeriv Ω f x v = fderiv ℝ f x (boundaryTangentialProj Ω x v) := by
  rw [boundaryTangentialDeriv_def, ContinuousLinearMap.comp_apply]

@[simp] theorem boundaryTangentialDeriv_interior (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialDeriv (interior Ω) f x = boundaryTangentialDeriv Ω f x := by
  rw [boundaryTangentialDeriv_def, boundaryTangentialDeriv_def, boundaryTangentialProj_interior]

@[simp] theorem boundaryTangentialDeriv_zero (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialDeriv Ω (0 : EuclideanSpace ℝ (Fin n) → E) x = 0 := by ext v; simp

@[simp] theorem boundaryTangentialDeriv_const (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : E)
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialDeriv Ω (fun _ ↦ c) x = 0 := by ext v; simp

theorem boundaryTangentialDeriv_neg (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialDeriv Ω (-f) x = -boundaryTangentialDeriv Ω f x := by ext v; simp [fderiv_neg]

theorem boundaryTangentialDeriv_smul_const (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → E} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) :
    boundaryTangentialDeriv Ω (fun y ↦ c • f y) x = c • boundaryTangentialDeriv Ω f x := by
  ext v; change boundaryTangentialDeriv Ω (c • f) x v = _
  rw [boundaryTangentialDeriv_apply, (hf.hasFDerivAt.const_smul c).fderiv, smul_apply, smul_apply,
    boundaryTangentialDeriv_apply]

theorem boundaryTangentialDeriv_add (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → E} {x : EuclideanSpace ℝ (Fin n)}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    boundaryTangentialDeriv Ω (f₁ + f₂) x =
      boundaryTangentialDeriv Ω f₁ x + boundaryTangentialDeriv Ω f₂ x := by
  ext v; simp [fderiv_add h₁ h₂]

theorem boundaryTangentialDeriv_outwardUnitNormal (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) (f : EuclideanSpace ℝ (Fin n) → E)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (interior Ω)) :
    boundaryTangentialDeriv Ω f x (boundaryOutwardUnitNormal Ω x) = 0 := by
  simp [boundaryTangentialProj_outwardUnitNormal hn hΩ hx]

/-- Tangential directional derivatives of a differentiable ambient map that vanishes along
`frontier (interior Ω)` near `x` vanish identically on `(ℝ ∙ ν_out(x))ᗮ`. -/
theorem fderiv_tangent_eq_zero_of_eqOn_frontier (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) {H : EuclideanSpace ℝ (Fin n) → E}
    (hH : DifferentiableAt ℝ H x) (hzero : ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → H y = 0)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : ⟪τ, boundaryOutwardUnitNormal Ω x⟫_ℝ = 0) :
    fderiv ℝ H x τ = 0 := by
  have hin := hasInwardUnitNormalAt_boundaryInwardUnitNormal hn hΩ hx
  have hτ_in : ⟪τ, boundaryInwardUnitNormal Ω x⟫_ℝ = 0 := by
    rwa [boundaryOutwardUnitNormal_def, inner_neg_right, neg_eq_zero] at hτ
  obtain ⟨γ, hγ0, hγ_deriv, hγ_mem⟩ := (hasInwardUnitNormalAt_iff.mp hin).2.2.2 τ hτ_in
  have hH0 : HasFDerivAt H (fderiv ℝ H x) (γ 0) := hγ0.symm ▸ hH.hasFDerivAt
  have hcomp : HasDerivAt (H ∘ γ) (fderiv ℝ H x τ) 0 := hH0.comp_hasDerivAt 0 hγ_deriv
  have hev : H ∘ γ =ᶠ[𝓝 0] 0 := by
    filter_upwards [hγ_deriv.continuousAt.tendsto (hγ0.symm ▸ hzero), hγ_mem] with t ht₁ ht₂
    exact ht₁ ht₂
  exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq hev)

/-- **Intrinsic boundary invariance of `boundaryTangentialDeriv`**: two ambient maps differentiable
at `x ∈ frontier (interior Ω)` that agree along `frontier (interior Ω)` near `x` have equal
tangential derivatives at `x`. -/
theorem boundaryTangentialDeriv_eq_of_eqOn_frontier (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) {f₁ f₂ : EuclideanSpace ℝ (Fin n) → E}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x)
    (heq : ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → f₁ y = f₂ y) :
    boundaryTangentialDeriv Ω f₁ x = boundaryTangentialDeriv Ω f₂ x := by
  ext v
  have hzero : ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → (f₁ - f₂) y = 0 := by
    filter_upwards [heq] with y hy hmem; simp [hy hmem]
  have hsub0 := fderiv_tangent_eq_zero_of_eqOn_frontier hn hΩ hx (h₁.sub h₂) hzero
    (inner_boundaryTangentialProj_boundaryOutwardUnitNormal hn hΩ hx v)
  rw [fderiv_sub h₁ h₂, sub_apply, sub_eq_zero] at hsub0
  simpa using hsub0

end Deriv

@[simp]
theorem boundaryTangentialDeriv_sub_const (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (p x : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialDeriv Ω (fun y ↦ y - p) x = boundaryTangentialProj Ω x := by
  have hd : HasFDerivAt (fun y ↦ y - p) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const p
  rw [boundaryTangentialDeriv_def, hd.fderiv, ContinuousLinearMap.id_comp]

/-- **Boundary tangential divergence** `divVec X x - ⟪ν_out(x), DX(x) ν_out(x)⟫_ℝ` along `∂Ω`. -/
def boundaryTangentialDiv (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  divVec X x - ⟪boundaryOutwardUnitNormal Ω x, fderiv ℝ X x (boundaryOutwardUnitNormal Ω x)⟫_ℝ

theorem boundaryTangentialDiv_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialDiv Ω X x = divVec X x -
      ⟪boundaryOutwardUnitNormal Ω x, fderiv ℝ X x (boundaryOutwardUnitNormal Ω x)⟫_ℝ := by
  rw [boundaryTangentialDiv]

@[simp, grind =]
theorem boundaryTangentialDiv_apply (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialDiv Ω X x = divVec X x -
      ⟪boundaryOutwardUnitNormal Ω x, fderiv ℝ X x (boundaryOutwardUnitNormal Ω x)⟫_ℝ :=
  boundaryTangentialDiv_def Ω X x

/-- `boundaryTangentialDiv Ω X x` equals the ambient trace of `boundaryTangentialDeriv Ω X x`. -/
theorem boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialDiv Ω X x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (boundaryTangentialDeriv Ω X x).toLinearMap := by
  set ν := boundaryOutwardUnitNormal Ω x
  rw [boundaryTangentialDeriv_def, boundaryTangentialProj_def, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_id, show (fderiv ℝ X x).comp ((innerSL ℝ ν).smulRight ν) =
      (innerSL ℝ ν).smulRight (fderiv ℝ X x ν) by ext v i; simp,
    ContinuousLinearMap.toLinearMap_sub, map_sub, ← divVec_eq_trace, trace_smulRight_innerSL,
    boundaryTangentialDiv_def]

theorem boundaryTangentialDiv_interior (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialDiv (interior Ω) X x = boundaryTangentialDiv Ω X x := by
  rw [boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv,
    boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv, boundaryTangentialDeriv_interior]

theorem boundaryTangentialDiv_zero (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : boundaryTangentialDiv Ω 0 x = 0 := by
  rw [boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv, boundaryTangentialDeriv_zero,
    ContinuousLinearMap.toLinearMap_zero, map_zero]

theorem boundaryTangentialDiv_const (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (c x : EuclideanSpace ℝ (Fin n)) : boundaryTangentialDiv Ω (fun _ ↦ c) x = 0 := by
  rw [boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv, boundaryTangentialDeriv_const,
    ContinuousLinearMap.toLinearMap_zero, map_zero]

theorem boundaryTangentialDiv_neg (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialDiv Ω (-X) x = -boundaryTangentialDiv Ω X x := by
  rw [boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv,
    boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv, boundaryTangentialDeriv_neg,
    ContinuousLinearMap.toLinearMap_neg, map_neg]

theorem boundaryTangentialDiv_smul_const (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : DifferentiableAt ℝ X x) :
    boundaryTangentialDiv Ω (fun y ↦ c • X y) x = c * boundaryTangentialDiv Ω X x := by
  rw [boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv,
    boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv,
    boundaryTangentialDeriv_smul_const Ω c hX, ContinuousLinearMap.toLinearMap_smul, map_smul,
    smul_eq_mul]

theorem boundaryTangentialDiv_add (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {X₁ X₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (h₁ : DifferentiableAt ℝ X₁ x) (h₂ : DifferentiableAt ℝ X₂ x) :
    boundaryTangentialDiv Ω (X₁ + X₂) x =
      boundaryTangentialDiv Ω X₁ x + boundaryTangentialDiv Ω X₂ x := by
  rw [boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv,
    boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv,
    boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv, boundaryTangentialDeriv_add Ω h₁ h₂,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- **Intrinsic boundary invariance of `boundaryTangentialDiv`** along `frontier (interior Ω)`. -/
theorem boundaryTangentialDiv_eq_of_eqOn_frontier (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) {X₁ X₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h₁ : DifferentiableAt ℝ X₁ x) (h₂ : DifferentiableAt ℝ X₂ x)
    (heq : ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → X₁ y = X₂ y) :
    boundaryTangentialDiv Ω X₁ x = boundaryTangentialDiv Ω X₂ x := by
  rw [boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv,
    boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv,
    boundaryTangentialDeriv_eq_of_eqOn_frontier hn hΩ hx h₁ h₂ heq]

/-- If `F` has unit norm near `x`, every directional derivative of `F` at `x` is `⊥ F x`. -/
theorem inner_fderiv_eq_zero_of_norm_eq_one
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) (hnorm : ∀ᶠ y in 𝓝 x, ‖F y‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) : ⟪F x, fderiv ℝ F x v⟫_ℝ = 0 := by
  have hev : (fun y ↦ ‖F y‖ ^ 2) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hnorm] with y hy; rw [hy, one_pow]
  have h0 := DFunLike.congr_fun (hF.hasFDerivAt.norm_sq.unique
    ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq hev)) v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at h0
  linarith

/-- If `F` has unit norm near `x` and `F x = boundaryOutwardUnitNormal Ω x`, then
`boundaryTangentialDiv Ω F x = divVec F x`. -/
theorem boundaryTangentialDiv_eq_divVec_of_norm_eq_one
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) (hnorm : ∀ᶠ y in 𝓝 x, ‖F y‖ = 1)
    (hx : F x = boundaryOutwardUnitNormal Ω x) : boundaryTangentialDiv Ω F x = divVec F x := by
  rw [boundaryTangentialDiv_def, ← hx, inner_fderiv_eq_zero_of_norm_eq_one hF hnorm (F x), sub_zero]

/-- On `frontier (interior Ω)` (`n ≥ 2`), `boundaryTangentialDiv Ω (fun y ↦ y - p) x = n - 1`. -/
theorem boundaryTangentialDiv_sub_const (hn : 2 ≤ n) (hΩ : IsSmoothBoundedDomain (interior Ω))
    (p : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) : boundaryTangentialDiv Ω (fun y ↦ y - p) x = (n : ℝ) - 1 := by
  rw [boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv, boundaryTangentialDeriv_sub_const,
    trace_boundaryTangentialProj hn hΩ hx]

end TangentialCalculus

/-! ### Outward Shape Operator, Scalar Boundary Mean Curvature, and Mean-Convexity -/

section ShapeOperatorAndMeanCurvature

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Predicate asserting that `N : ℝⁿ → ℝⁿ` is differentiable at `x` and agrees with
`boundaryOutwardUnitNormal Ω` along `frontier (interior Ω)` in a neighborhood of `x`. -/
def IsOutwardNormalExtensionAt (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  DifferentiableAt ℝ N x ∧
    ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → N y = boundaryOutwardUnitNormal Ω y

theorem isOutwardNormalExtensionAt_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    IsOutwardNormalExtensionAt Ω N x ↔ DifferentiableAt ℝ N x ∧
      ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → N y = boundaryOutwardUnitNormal Ω y := by
  rw [IsOutwardNormalExtensionAt]

@[simp, grind =]
theorem isOutwardNormalExtensionAt_iff (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    IsOutwardNormalExtensionAt Ω N x ↔ DifferentiableAt ℝ N x ∧
      ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → N y = boundaryOutwardUnitNormal Ω y :=
  isOutwardNormalExtensionAt_def Ω N x

/-- Positive witness: `r⁻¹ • (y - c)` is a global outward-normal extension for `closedBall c r`
(`n ≥ 2`, `r > 0`) at every boundary point `x ∈ sphere c r`. -/
theorem isOutwardNormalExtensionAt_closedBall (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin n)) :
    IsOutwardNormalExtensionAt (closedBall c r) (fun y ↦ r⁻¹ • (y - c)) x := by
  have hΩ := isCompactSmoothDomain_closedBall c hr
  refine ⟨((differentiable_id.sub_const c).const_smul r⁻¹) x, Filter.Eventually.of_forall ?_⟩
  intro y hy
  rw [hΩ.frontier_interior, frontier_closedBall_eq_sphere (by omega) c hr] at hy
  exact (boundaryOutwardUnitNormal_closedBall hn hr hy).symm

/-- Negative witness: the zero vector field `0` is not an outward-normal extension for
`closedBall c r` (`n ≥ 2`, `r > 0`) at any point `x ∈ sphere c r`. -/
theorem not_isOutwardNormalExtensionAt_zero_closedBall (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere c r) :
    ¬ IsOutwardNormalExtensionAt (closedBall c r) 0 x := by
  intro h
  have hΩ := isCompactSmoothDomain_closedBall c hr
  have hxfr : x ∈ frontier (interior (closedBall c r)) := by
    rw [hΩ.frontier_interior, frontier_closedBall_eq_sphere (by omega) c hr]; exact hx
  have heq := (isOutwardNormalExtensionAt_iff _ _ _ |>.mp h).2.self_of_nhds hxfr
  have hnorm := norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hxfr
  rw [← heq, Pi.zero_apply, norm_zero] at hnorm
  norm_num at hnorm

private theorem contDiff_gradient {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (gradient φ) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
    (hφ.fderiv_right (by simp))

private theorem hasFDerivAt_inv_norm {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hG : DifferentiableAt ℝ G x) (hgrad : G x ≠ 0) :
    HasFDerivAt (fun y ↦ ‖G y‖⁻¹)
      (-(‖G x‖ ^ 3)⁻¹ • (innerSL ℝ (G x)).comp (fderiv ℝ G x)) x := by
  have hnorm_pos : 0 < ‖G x‖ := norm_pos_iff.mpr hgrad
  have hsqrt_fd := (Real.hasDerivAt_sqrt (sq_pos_of_pos hnorm_pos).ne').comp_hasFDerivAt x
    hG.hasFDerivAt.norm_sq
  have hinv_fd : HasFDerivAt (fun y ↦ (Real.sqrt (‖G y‖ ^ 2))⁻¹) _ x :=
    ((hasDerivAt_id (Real.sqrt (‖G x‖ ^ 2))).inv (by
      simp [Real.sqrt_sq hnorm_pos.le, hnorm_pos.ne'])).comp_hasFDerivAt x hsqrt_fd
  rw [show (fun y ↦ ‖G y‖⁻¹) = fun y ↦ (Real.sqrt (‖G y‖ ^ 2))⁻¹ by
    ext y; rw [Real.sqrt_sq (norm_nonneg _)]]
  refine hinv_fd.congr_fderiv ?_
  ext v; dsimp only [id]
  simp only [Real.sqrt_sq hnorm_pos.le, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hnorm_pos.ne']

theorem exists_isOutwardNormalExtensionAt (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)} :
    ∃ N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsOutwardNormalExtensionAt Ω N x := by
  obtain ⟨N, hN_cd, _, _, hN_eq⟩ := exists_smoothOutwardNormalExtension hn hΩ
  exact ⟨N, (hN_cd.differentiable (by simp)) x, Filter.Eventually.of_forall hN_eq⟩

/-- **Extrinsic boundary shape operator (Weingarten map)** `boundaryShapeOperator Ω x : ℝⁿ →L[ℝ] ℝⁿ`
at `x ∈ frontier (interior Ω)` (`n ≥ 2`, `IsSmoothBoundedDomain (interior Ω)`): the tangential
Fréchet derivative `boundaryTangentialDeriv Ω N x` of any differentiable local outward-normal
extension `N`, extended by `0` outside `frontier (interior Ω)` or when `n < 2` or `interior Ω` is
not a smooth bounded domain. -/
def boundaryShapeOperator (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : 2 ≤ n ∧ IsSmoothBoundedDomain (interior Ω) ∧ x ∈ frontier (interior Ω) then
    boundaryTangentialDeriv Ω
      (Classical.choose (exists_isOutwardNormalExtensionAt h.1 h.2.1 (x := x))) x
  else 0

theorem boundaryShapeOperator_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryShapeOperator Ω x = by
      classical
      exact if h : 2 ≤ n ∧ IsSmoothBoundedDomain (interior Ω) ∧ x ∈ frontier (interior Ω) then
        boundaryTangentialDeriv Ω
          (Classical.choose (exists_isOutwardNormalExtensionAt h.1 h.2.1 (x := x))) x
      else 0 := by
  rw [boundaryShapeOperator]

/-- **Extension independence of `boundaryShapeOperator`**: for any differentiable local extension
`N` of `boundaryOutwardUnitNormal Ω` near `x ∈ frontier (interior Ω)`,
`boundaryShapeOperator Ω x = boundaryTangentialDeriv Ω N x`. -/
theorem boundaryShapeOperator_eq_of_extension (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hN : IsOutwardNormalExtensionAt Ω N x) :
    boundaryShapeOperator Ω x = boundaryTangentialDeriv Ω N x := by
  classical
  have hcond : 2 ≤ n ∧ IsSmoothBoundedDomain (interior Ω) ∧ x ∈ frontier (interior Ω) :=
    ⟨hn, hΩ, hx⟩
  rw [boundaryShapeOperator_def]; split_ifs
  obtain ⟨hN₀_diff, hN₀_eq⟩ := isOutwardNormalExtensionAt_iff _ _ _ |>.mp
    (Classical.choose_spec (exists_isOutwardNormalExtensionAt hn hΩ (x := x)))
  obtain ⟨hN_diff, hN_eq⟩ := isOutwardNormalExtensionAt_iff _ _ _ |>.mp hN
  refine boundaryTangentialDeriv_eq_of_eqOn_frontier hn hΩ hx hN₀_diff hN_diff ?_
  filter_upwards [hN₀_eq, hN_eq] with y hy₀ hy₁ hmem; rw [hy₀ hmem, hy₁ hmem]

@[simp]
theorem boundaryShapeOperator_interior (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryShapeOperator (interior Ω) x = boundaryShapeOperator Ω x := by
  classical
  by_cases h : 2 ≤ n ∧ IsSmoothBoundedDomain (interior Ω) ∧ x ∈ frontier (interior Ω)
  · rcases h with ⟨hn, hΩ, hx⟩
    obtain ⟨N, hN⟩ := exists_isOutwardNormalExtensionAt hn hΩ (x := x)
    rw [boundaryShapeOperator_eq_of_extension hn (by rwa [interior_interior])
        (by rwa [interior_interior]) (by simpa [interior_interior] using hN),
      boundaryShapeOperator_eq_of_extension hn hΩ hx hN, boundaryTangentialDeriv_interior]
  · rw [boundaryShapeOperator_def, boundaryShapeOperator_def]; simp [h]

@[simp] theorem boundaryShapeOperator_of_notMem_frontier {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ frontier (interior Ω)) : boundaryShapeOperator Ω x = 0 := by
  classical
  rw [boundaryShapeOperator_def]; split_ifs with h; exacts [False.elim (hx h.2.2), rfl]

theorem boundaryShapeOperator_empty (x : EuclideanSpace ℝ (Fin n)) :
    boundaryShapeOperator ∅ x = 0 := by simp [boundaryShapeOperator_of_notMem_frontier]

@[simp] theorem boundaryShapeOperator_outwardUnitNormal (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryShapeOperator Ω x (boundaryOutwardUnitNormal Ω x) = 0 := by
  classical
  by_cases h : 2 ≤ n ∧ IsSmoothBoundedDomain (interior Ω) ∧ x ∈ frontier (interior Ω)
  · rcases h with ⟨hn, hΩ, hx⟩
    obtain ⟨N, hN⟩ := exists_isOutwardNormalExtensionAt hn hΩ (x := x)
    rw [boundaryShapeOperator_eq_of_extension hn hΩ hx hN,
      boundaryTangentialDeriv_outwardUnitNormal hn hΩ N hx]
  · rw [boundaryShapeOperator_def]; simp [h]

@[simp] theorem boundaryShapeOperator_inwardUnitNormal (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryShapeOperator Ω x (boundaryInwardUnitNormal Ω x) = 0 := by
  rw [← neg_boundaryOutwardUnitNormal, map_neg, boundaryShapeOperator_outwardUnitNormal, neg_zero]

@[simp] theorem inner_boundaryOutwardUnitNormal_boundaryShapeOperator
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x v : EuclideanSpace ℝ (Fin n)) :
    ⟪boundaryOutwardUnitNormal Ω x, boundaryShapeOperator Ω x v⟫_ℝ = 0 := by
  classical
  by_cases h : 2 ≤ n ∧ IsSmoothBoundedDomain (interior Ω) ∧ x ∈ frontier (interior Ω)
  · rcases h with ⟨hn, hΩ, hx⟩
    obtain ⟨ρ, hρ_cd, _, _, _, hρ_grad⟩ := exists_globalSmoothDefiningFunction hn hΩ
    have hG_cd : ContDiff ℝ ∞ (gradient ρ) := contDiff_gradient hρ_cd
    have hGx_ne : gradient ρ x ≠ 0 := by
      rw [← norm_ne_zero_iff, (hρ_grad x hx).1]; exact one_ne_zero
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ -(‖gradient ρ y‖⁻¹ • gradient ρ y)
    have hF_diff : DifferentiableAt ℝ F x :=
      ((hasFDerivAt_inv_norm (hG_cd.differentiable (by simp) x) hGx_ne).differentiableAt.smul
        (hG_cd.differentiable (by simp) x)).neg
    have hF_eq : ∀ y ∈ frontier (interior Ω), F y = boundaryOutwardUnitNormal Ω y := fun y hy ↦ by
      simp [F, (hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn hΩ hy).mp
        (((hρ_grad y hy).2 _).mpr rfl), norm_boundaryInwardUnitNormal hn hΩ hy]
    have hF_norm : ∀ᶠ y in 𝓝 x, ‖F y‖ = 1 := by
      filter_upwards [(isOpen_compl_singleton.preimage hG_cd.continuous).mem_nhds hGx_ne] with y hy
      simp [F, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    rw [boundaryShapeOperator_eq_of_extension hn hΩ hx ⟨hF_diff, Filter.Eventually.of_forall hF_eq⟩,
      boundaryTangentialDeriv_apply, ← hF_eq x hx]
    exact inner_fderiv_eq_zero_of_norm_eq_one hF_diff hF_norm _
  · rw [boundaryShapeOperator_def]; simp [h]

@[simp]
theorem inner_boundaryShapeOperator_boundaryOutwardUnitNormal (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x v : EuclideanSpace ℝ (Fin n)) :
    ⟪boundaryShapeOperator Ω x v, boundaryOutwardUnitNormal Ω x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_boundaryOutwardUnitNormal_boundaryShapeOperator]

/-- Bilinear form of `boundaryShapeOperator` via a smooth inward-normal gradient field `ρ`. -/
theorem inner_boundaryShapeOperator_eq_of_inwardNormalGradient (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (interior Ω)) (hρ : ContDiff ℝ ∞ ρ)
    (heq : ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → gradient ρ y = boundaryInwardUnitNormal Ω y)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪boundaryShapeOperator Ω x u, v⟫_ℝ =
      -⟪fderiv ℝ (gradient ρ) x (boundaryTangentialProj Ω x u),
          boundaryTangentialProj Ω x v⟫_ℝ := by
  set G := gradient ρ
  have hG_cd : ContDiff ℝ ∞ G := contDiff_gradient hρ
  have hGx : G x = boundaryInwardUnitNormal Ω x := heq.self_of_nhds hx
  have hG_norm : ‖G x‖ = 1 := by rw [hGx]; exact norm_boundaryInwardUnitNormal hn hΩ hx
  have hgrad_ne : G x ≠ 0 := by rw [← norm_ne_zero_iff, hG_norm]; exact one_ne_zero
  have hG_diff : DifferentiableAt ℝ G x := (hG_cd.differentiable (by simp)) x
  have hinv_fd := hasFDerivAt_inv_norm hG_diff hgrad_ne
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ -(‖G y‖⁻¹ • G y)
  have hF_fd := (hinv_fd.smul hG_diff.hasFDerivAt).neg
  have hF_eq : ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → F y = boundaryOutwardUnitNormal Ω y := by
    filter_upwards [heq] with y hy hmem
    simp [F, hy hmem, norm_boundaryInwardUnitNormal hn hΩ hmem]
  conv_lhs => rw [show v = boundaryTangentialProj Ω x v +
    ⟪boundaryOutwardUnitNormal Ω x, v⟫_ℝ • boundaryOutwardUnitNormal Ω x by simp]
  rw [inner_add_right, real_inner_smul_right, inner_boundaryShapeOperator_boundaryOutwardUnitNormal,
    mul_zero, add_zero, boundaryShapeOperator_eq_of_extension hn hΩ hx
      ⟨hF_fd.differentiableAt, hF_eq⟩, boundaryTangentialDeriv_apply]
  set τ₁ := boundaryTangentialProj Ω x u
  set τ₂ := boundaryTangentialProj Ω x v
  have horth_G : ⟪G x, τ₂⟫_ℝ = 0 := by
    rw [hGx, ← neg_boundaryOutwardUnitNormal, inner_neg_left,
      inner_boundaryOutwardUnitNormal_boundaryTangentialProj hn hΩ hx v, neg_zero]
  have hfF : fderiv ℝ F x τ₁ =
      -(‖G x‖⁻¹ • fderiv ℝ G x τ₁ + (-(‖G x‖ ^ 3)⁻¹ * ⟪G x, fderiv ℝ G x τ₁⟫_ℝ) • G x) := by
    change fderiv ℝ (-((fun y ↦ ‖G y‖⁻¹) • G)) x τ₁ = _
    rw [hF_fd.fderiv]; simp [smul_apply]
  change ⟪fderiv ℝ F x τ₁, τ₂⟫_ℝ = _
  rw [hfF, hG_norm, inv_one, one_smul, inner_neg_left, inner_add_left,
    real_inner_smul_left, horth_G, mul_zero, add_zero]

/-- The outward shape operator `boundaryShapeOperator Ω x` is symmetric on `ℝⁿ`. -/
theorem inner_boundaryShapeOperator_left (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x u v : EuclideanSpace ℝ (Fin n)) :
    ⟪boundaryShapeOperator Ω x u, v⟫_ℝ = ⟪u, boundaryShapeOperator Ω x v⟫_ℝ := by
  classical
  by_cases h : 2 ≤ n ∧ IsSmoothBoundedDomain (interior Ω) ∧ x ∈ frontier (interior Ω)
  · rcases h with ⟨hn, hΩ, hx⟩
    obtain ⟨ρ, hρ_cd, _, _, _, hρ_grad⟩ := exists_globalSmoothDefiningFunction hn hΩ
    have heq : ∀ y ∈ frontier (interior Ω), gradient ρ y = boundaryInwardUnitNormal Ω y :=
      fun y hy ↦ (hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn hΩ hy).mp
        (((hρ_grad y hy).2 _).mpr rfl)
    conv_rhs => rw [real_inner_comm]
    rw [inner_boundaryShapeOperator_eq_of_inwardNormalGradient hn hΩ hx hρ_cd
        (Filter.Eventually.of_forall heq) u v,
      inner_boundaryShapeOperator_eq_of_inwardNormalGradient hn hΩ hx hρ_cd
        (Filter.Eventually.of_forall heq) v u, neg_inj]
    have hfd : DifferentiableAt ℝ (fderiv ℝ ρ) x :=
      (((hρ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.fderiv_right
        (m := 1) (by norm_num)).differentiableAt (by simp))
    let dualInv := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap
    have hgrad_fn : gradient ρ = dualInv ∘ fderiv ℝ ρ := by
      ext y i; dsimp only [Function.comp_apply]
      have hy : DifferentiableAt ℝ ρ y := (hρ_cd.differentiable (by simp)) y
      rw [← (InnerProductSpace.toDual ℝ _).symm_apply_apply (gradient ρ y),
        ← (hasGradientAt_iff_hasFDerivAt.mp hy.hasGradientAt).fderiv]; rfl
    have hdual : fderiv ℝ (gradient ρ) x = dualInv.comp (fderiv ℝ (fderiv ℝ ρ) x) := by
      rw [hgrad_fn]; exact (dualInv.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    have hL_inner : ∀ w₁ w₂, ⟪fderiv ℝ (gradient ρ) x w₁, w₂⟫_ℝ =
        fderiv ℝ (fderiv ℝ ρ) x w₁ w₂ := fun w₁ w₂ ↦ by rw [hdual]; simp [dualInv]
    rw [hL_inner, hL_inner]
    exact IsSymmSndFDerivAt.eq
      ((hρ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  · rw [boundaryShapeOperator_def]; simp [h]

/-- **Unnormalized scalar boundary mean curvature** `boundaryMeanCurvature Ω x`: the extrinsic
trace of `boundaryShapeOperator Ω x` on `ℝⁿ` (`(n - 1) / r` on `closedBall c r`). -/
def boundaryMeanCurvature (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (boundaryShapeOperator Ω x).toLinearMap

theorem boundaryMeanCurvature_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : boundaryMeanCurvature Ω x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (boundaryShapeOperator Ω x).toLinearMap := by
  rw [boundaryMeanCurvature]

@[simp, grind =]
theorem trace_boundaryShapeOperator (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (boundaryShapeOperator Ω x).toLinearMap =
      boundaryMeanCurvature Ω x := (boundaryMeanCurvature_def Ω x).symm

/-- Orthonormal-basis expansion of `boundaryMeanCurvature Ω x` via `boundaryShapeOperator Ω x`. -/
theorem boundaryMeanCurvature_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    boundaryMeanCurvature Ω x = ∑ i : ι, ⟪boundaryShapeOperator Ω x (b i), b i⟫_ℝ := by
  classical
  rw [boundaryMeanCurvature_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, real_inner_comm]

/-- **Extension independence of `boundaryMeanCurvature`** along `frontier (interior Ω)`. -/
theorem boundaryMeanCurvature_eq_of_extension (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hN : IsOutwardNormalExtensionAt Ω N x) :
    boundaryMeanCurvature Ω x = boundaryTangentialDiv Ω N x := by
  rw [boundaryMeanCurvature_def, boundaryShapeOperator_eq_of_extension hn hΩ hx hN,
    ← boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv]

/-- Extension independence of `boundaryMeanCurvature` formulated directly on `frontier Ω`. -/
theorem IsCompactSmoothDomain.boundaryMeanCurvature_eq_of_extension (hn : 2 ≤ n)
    (hΩ : IsCompactSmoothDomain Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω)
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hN : DifferentiableAt ℝ N x)
    (heq : ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → N y = boundaryOutwardUnitNormal Ω y) :
    boundaryMeanCurvature Ω x = boundaryTangentialDiv Ω N x := by
  refine TauCeti.PDE.boundaryMeanCurvature_eq_of_extension hn hΩ.isSmoothBoundedDomain_interior
    (hΩ.frontier_interior.symm ▸ hx) ⟨hN, ?_⟩
  filter_upwards [heq] with y hy hmem; exact hy (hΩ.frontier_interior ▸ hmem)

@[simp] theorem boundaryMeanCurvature_interior (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryMeanCurvature (interior Ω) x = boundaryMeanCurvature Ω x := by
  rw [boundaryMeanCurvature_def, boundaryMeanCurvature_def, boundaryShapeOperator_interior]

@[simp] theorem boundaryMeanCurvature_of_notMem_frontier {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ frontier (interior Ω)) : boundaryMeanCurvature Ω x = 0 := by
  rw [boundaryMeanCurvature_def, boundaryShapeOperator_of_notMem_frontier hx,
    ContinuousLinearMap.toLinearMap_zero, map_zero]

theorem boundaryMeanCurvature_empty (x : EuclideanSpace ℝ (Fin n)) :
    boundaryMeanCurvature ∅ x = 0 := by simp [boundaryMeanCurvature_of_notMem_frontier]

/-- If `F` is differentiable at `x ∈ frontier (interior Ω)`, has unit norm near `x`, and agrees
with `boundaryOutwardUnitNormal Ω` along `frontier (interior Ω)` near `x`, then
`boundaryMeanCurvature Ω x = divVec F x`. -/
theorem boundaryMeanCurvature_eq_divVec_of_norm_eq_one (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) (hnorm : ∀ᶠ y in 𝓝 x, ‖F y‖ = 1)
    (heq : ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → F y = boundaryOutwardUnitNormal Ω y) :
    boundaryMeanCurvature Ω x = divVec F x := by
  rw [boundaryMeanCurvature_eq_of_extension hn hΩ hx ⟨hF, heq⟩,
    boundaryTangentialDiv_eq_divVec_of_norm_eq_one hF hnorm (heq.self_of_nhds hx)]

/-- **Continuity of `boundaryMeanCurvature` along `frontier Ω`** (`n ≥ 2`). -/
theorem continuousOn_boundaryMeanCurvature (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω) :
    ContinuousOn (boundaryMeanCurvature Ω) (frontier Ω) := by
  obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
    exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
  have hcont : Continuous (fun x ↦ divVec N x - ⟪N x, fderiv ℝ N x (N x)⟫_ℝ) :=
    (continuous_divVec (hN_cd.of_le (by simp))).sub
      (hN_cd.continuous.inner ((hN_cd.continuous_fderiv (by simp)).clm_apply hN_cd.continuous))
  refine hcont.continuousOn.congr fun x hx ↦ ?_
  have hx' : x ∈ frontier (interior Ω) := hΩ.frontier_interior.symm ▸ hx
  rw [boundaryMeanCurvature_eq_of_extension hn hΩ.isSmoothBoundedDomain_interior hx'
    ⟨(hN_cd.differentiable (by simp)) x, Filter.Eventually.of_forall hN_eq⟩,
    boundaryTangentialDiv_def, ← hN_eq x hx']

/-- **Integrability of `boundaryMeanCurvature` with respect to `surfaceMeasure (interior Ω)`**
(`n ≥ 2`). -/
theorem integrable_boundaryMeanCurvature (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω) :
    Integrable (boundaryMeanCurvature Ω) (surfaceMeasure (interior Ω)) := by
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
  obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
    exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ divVec N x - ⟪N x, fderiv ℝ N x (N x)⟫_ℝ
  have hg_cont : Continuous g :=
    (continuous_divVec (hN_cd.of_le (by simp))).sub
      (hN_cd.continuous.inner ((hN_cd.continuous_fderiv (by simp)).clm_apply hN_cd.continuous))
  have hcpt : IsCompact (frontier (interior Ω)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hΩ.isSmoothBoundedDomain_interior.isBounded.closure.subset frontier_subset_closure)
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hg_cont.continuousOn
  have hg_int : Integrable g (surfaceMeasure (interior Ω)) := by
    refine (integrable_const C).mono' hg_cont.aestronglyMeasurable ?_
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx; exact hC x hx
  refine hg_int.congr ?_
  filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
  rw [boundaryMeanCurvature_eq_of_extension hn hΩ.isSmoothBoundedDomain_interior hx
    ⟨(hN_cd.differentiable (by simp)) x, Filter.Eventually.of_forall hN_eq⟩,
    boundaryTangentialDiv_def, ← hN_eq x hx]

/-- Divergence of `y ↦ ‖∇φ y‖⁻¹ • ∇φ y` for a `C²` function `φ` when `∇φ x ≠ 0`. -/
theorem divVec_normalized_gradient {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) (hgrad : gradient φ x ≠ 0) :
    divVec (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y) x =
      (Laplacian.laplacian φ x -
        ⟪fderiv ℝ (gradient φ) x (gradient φ x), gradient φ x⟫_ℝ / ‖gradient φ x‖ ^ 2) /
          ‖gradient φ x‖ := by
  set G := gradient φ
  have hG_diff : DifferentiableAt ℝ G x := by
    have hG_eq : G = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ φ := by
      ext y i; dsimp only [Function.comp_apply]
      by_cases hy : DifferentiableAt ℝ φ y
      · rw [show G y = gradient φ y from rfl,
          ← (InnerProductSpace.toDual ℝ _).symm_apply_apply (gradient φ y),
          ← (hasGradientAt_iff_hasFDerivAt.mp hy.hasGradientAt).fderiv]
      · simp [G, gradient_eq_zero_of_not_differentiableAt hy,
          fderiv_zero_of_not_differentiableAt hy]
    rw [hG_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv
      |>.differentiableAt.comp x ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by simp))
  have hnorm_pos : 0 < ‖G x‖ := norm_pos_iff.mpr hgrad
  have hf_fderiv := hasFDerivAt_inv_norm hG_diff hgrad
  have hgrad_f_inner : ⟪gradient (fun y ↦ ‖G y‖⁻¹) x, G x⟫_ℝ =
      -(‖G x‖ ^ 3)⁻¹ * ⟪G x, fderiv ℝ G x (G x)⟫_ℝ := by
    have h1 := (hasGradientAt_iff_hasFDerivAt.mp hf_fderiv.differentiableAt.hasGradientAt).unique
      hf_fderiv
    simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using
      DFunLike.congr_fun h1 (G x)
  rw [divVec_smul_fun hf_fderiv.differentiableAt hG_diff, divVec_gradient_eq_laplacian hφ,
    hgrad_f_inner, real_inner_comm (G x)]
  field_simp [hnorm_pos.ne']; ring

/-- **Implicit defining-function formula for `boundaryMeanCurvature`**. -/
theorem boundaryMeanCurvature_eq_of_definingFunction (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {V : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) (hV : IsOpen V) (hxV : x ∈ V)
    (hφ : ContDiff ℝ ∞ φ) (hgrad : gradient φ x ≠ 0)
    (hchart : V ∩ interior Ω = V ∩ {y | φ y < 0}) :
    boundaryMeanCurvature Ω x =
      (Laplacian.laplacian φ x -
        ⟪fderiv ℝ (gradient φ) x (gradient φ x), gradient φ x⟫_ℝ / ‖gradient φ x‖ ^ 2) /
          ‖gradient φ x‖ := by
  set G := gradient φ
  have hG_cd : ContDiff ℝ ∞ G := contDiff_gradient hφ
  have hW : IsOpen (V ∩ {y | G y ≠ 0}) :=
    hV.inter (isOpen_compl_singleton.preimage hG_cd.continuous)
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ ‖G y‖⁻¹ • G y
  have hF_diff : DifferentiableAt ℝ F x :=
    (hasFDerivAt_inv_norm (hG_cd.differentiable (by simp) x) hgrad).differentiableAt.smul
      (hG_cd.differentiable (by simp) x)
  have hF_norm : ∀ᶠ y in 𝓝 x, ‖F y‖ = 1 := by
    filter_upwards [hW.mem_nhds ⟨hxV, hgrad⟩] with y hy
    simp [F, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy.2)]
  have hF_eq : ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → F y = boundaryOutwardUnitNormal Ω y := by
    filter_upwards [hW.mem_nhds ⟨hxV, hgrad⟩] with y hy hmem
    rw [boundaryOutwardUnitNormal_eq_of_definingFunction hn hΩ hmem hV hy.1 hφ hy.2 hchart]
  rw [boundaryMeanCurvature_eq_divVec_of_norm_eq_one hn hΩ hx hF_diff hF_norm hF_eq,
    divVec_normalized_gradient ((hφ.of_le (by simp)).contDiffAt) hgrad]

/-- A subset `Ω ⊆ ℝⁿ` is **mean-convex** (`H ≥ 0`) if `0 ≤ boundaryMeanCurvature Ω x` on `∂Ω`. -/
def IsMeanConvex (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ frontier Ω, 0 ≤ boundaryMeanCurvature Ω x

theorem isMeanConvex_def : IsMeanConvex Ω ↔ ∀ x ∈ frontier Ω, 0 ≤ boundaryMeanCurvature Ω x := by
  rw [IsMeanConvex]

@[simp, grind =]
theorem isMeanConvex_iff : IsMeanConvex Ω ↔ ∀ x ∈ frontier Ω, 0 ≤ boundaryMeanCurvature Ω x :=
  isMeanConvex_def

/-- A subset `Ω ⊆ ℝⁿ` is **strictly mean-convex** (`H > 0`) if `0 < boundaryMeanCurvature Ω x`. -/
def IsStrictlyMeanConvex (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ frontier Ω, 0 < boundaryMeanCurvature Ω x

theorem isStrictlyMeanConvex_def :
    IsStrictlyMeanConvex Ω ↔ ∀ x ∈ frontier Ω, 0 < boundaryMeanCurvature Ω x := by
  rw [IsStrictlyMeanConvex]

@[simp, grind =]
theorem isStrictlyMeanConvex_iff :
    IsStrictlyMeanConvex Ω ↔ ∀ x ∈ frontier Ω, 0 < boundaryMeanCurvature Ω x :=
  isStrictlyMeanConvex_def

theorem IsStrictlyMeanConvex.isMeanConvex (h : IsStrictlyMeanConvex Ω) : IsMeanConvex Ω :=
  fun x hx ↦ (h x hx).le

theorem IsCompactSmoothDomain.isMeanConvex_interior_iff (hΩ : IsCompactSmoothDomain Ω) :
    IsMeanConvex (interior Ω) ↔ IsMeanConvex Ω := by simp [hΩ.frontier_interior]

theorem IsCompactSmoothDomain.isStrictlyMeanConvex_interior_iff (hΩ : IsCompactSmoothDomain Ω) :
    IsStrictlyMeanConvex (interior Ω) ↔ IsStrictlyMeanConvex Ω := by simp [hΩ.frontier_interior]

theorem isMeanConvex_empty : IsMeanConvex (∅ : Set (EuclideanSpace ℝ (Fin n))) := by simp

theorem isStrictlyMeanConvex_empty : IsStrictlyMeanConvex (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
  simp

/-- Negative witness: a singleton `{x₀}` in `ℝⁿ` (`n ≥ 1`) is not strictly mean-convex. -/
theorem not_isStrictlyMeanConvex_singleton (hn : 1 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ¬ IsStrictlyMeanConvex ({x₀} : Set (EuclideanSpace ℝ (Fin n))) := by
  intro h
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1,
    fun heq ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) heq⟩
  linarith [h x₀ (by simp [frontier, interior_singleton]),
    show boundaryMeanCurvature ({x₀} : Set (EuclideanSpace ℝ (Fin n))) x₀ = 0 from
      boundaryMeanCurvature_of_notMem_frontier (by simp [interior_singleton])]

end ShapeOperatorAndMeanCurvature

/-! ### Rigid-Motion (`AffineIsometryEquiv`) Invariance -/

section AffineIsometryInvariance

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private theorem affineIsometryEquiv_hasFDerivAt_euclid
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt e e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
  have heq : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ by simpa [vadd_eq_add] using e.map_vadd 0 y
  rw [heq]
  exact (e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).add_const
    (e 0)

private theorem affineIsometryEquiv_image_frontier
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (s : Set (EuclideanSpace ℝ (Fin n))) : frontier (e '' s) = e '' frontier s :=
  (e.toHomeomorph.image_frontier s).symm

@[simp]
private theorem affineIsometryEquiv_symm_linearIsometryEquiv_apply
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    e.symm.linearIsometryEquiv (e.linearIsometryEquiv v) = v := by
  have h1 : e.linearIsometryEquiv v + e 0 = e v := by
    simpa [vadd_eq_add] using (e.map_vadd 0 v).symm
  have h2 : e.symm (e.linearIsometryEquiv v + e 0) =
      e.symm.linearIsometryEquiv (e.linearIsometryEquiv v) + e.symm (e 0) := by
    simpa [vadd_eq_add] using e.symm.map_vadd (e 0) (e.linearIsometryEquiv v)
  rw [h1, e.symm_apply_apply, e.symm_apply_apply, add_zero] at h2
  exact h2.symm

/-- Affine isometries preserve `IsSmoothBoundedDomain`. -/
theorem IsSmoothBoundedDomain.affineIsometryEquiv_image
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsSmoothBoundedDomain U)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsSmoothBoundedDomain (e '' U) := by
  obtain ⟨hopen, hbdd, hcharts⟩ := isSmoothBoundedDomain_iff.mp hU
  rw [isSmoothBoundedDomain_iff]
  refine ⟨e.toHomeomorph.isOpenMap U hopen, e.isometry.lipschitzWith.isBounded_image hbdd,
    fun y hy ↦ ?_⟩
  rw [affineIsometryEquiv_image_frontier] at hy
  rcases hy with ⟨x, hx, rfl⟩
  obtain ⟨V, φ, hV, hxV, hφ, hφ0, hgrad, hchart⟩ := hcharts x hx
  have hes_cd : ContDiff ℝ ∞ (e.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
    rw [show (e.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun z ↦
        e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap z + e.symm 0 from
      funext fun z ↦ by simpa [vadd_eq_add] using e.symm.map_vadd 0 z]
    exact e.symm.linearIsometryEquiv.toContinuousLinearEquiv.contDiff.add contDiff_const
  refine ⟨e '' V, φ ∘ e.symm, e.toHomeomorph.isOpenMap V hV, ⟨x, hxV, rfl⟩, hφ.comp hes_cd,
    by simp [hφ0], fun hgrad0 ↦ hgrad ?_, ?_⟩
  · have hd1 := hasGradientAt_iff_hasFDerivAt.mp
      (((hφ.comp hes_cd).differentiable (by simp) (e x)).hasGradientAt)
    have hd2 := ((show HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x)) (e.symm (e x)) by
      simpa using hasGradientAt_iff_hasFDerivAt.mp ((hφ.differentiable (by simp) x).hasGradientAt))
        |>.comp (e x) (affineIsometryEquiv_hasFDerivAt_euclid e.symm (e x)))
    have hu := hd2.unique hd1
    rw [hgrad0, map_zero] at hu
    have hv := DFunLike.congr_fun hu (e.linearIsometryEquiv (gradient φ x))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, zero_apply,
      InnerProductSpace.toDual_apply_apply, affineIsometryEquiv_symm_linearIsometryEquiv_apply,
      real_inner_self_eq_norm_sq] at hv
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)
  · ext z; simp only [mem_inter_iff, mem_image, Function.comp_apply, mem_ofPred]
    constructor
    · rintro ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hw_eq⟩⟩
      rw [e.injective hw_eq] at hw₂
      exact ⟨⟨w₁, hw₁, rfl⟩, by simpa using (Set.ext_iff.mp hchart w₁ |>.mp ⟨hw₁, hw₂⟩).2⟩
    · rintro ⟨⟨w, hwV, rfl⟩, hlt⟩
      exact ⟨⟨w, hwV, rfl⟩,
        ⟨w, (Set.ext_iff.mp hchart w |>.mpr ⟨hwV, by simpa using hlt⟩).2, rfl⟩⟩

@[simp, grind =]
theorem isSmoothBoundedDomain_affineIsometryEquiv_image_iff
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsSmoothBoundedDomain (e '' U) ↔ IsSmoothBoundedDomain U :=
  ⟨fun h ↦ by convert h.affineIsometryEquiv_image e.symm using 1; ext x; simp,
   fun h ↦ h.affineIsometryEquiv_image e⟩

/-- Covariance of `HasInwardUnitNormalAt` under an ambient affine isometry equivalence. -/
theorem hasInwardUnitNormalAt_affineIsometryEquiv_image_iff
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanSpace ℝ (Fin n))} {ν x : EuclideanSpace ℝ (Fin n)} :
    HasInwardUnitNormalAt (e '' U) (e.linearIsometryEquiv ν) (e x) ↔
      HasInwardUnitNormalAt U ν x := by
  have hmem_fr : ∀ {y : EuclideanSpace ℝ (Fin n)}, y ∈ frontier U ↔ e y ∈ frontier (e '' U) := by
    intro y; rw [affineIsometryEquiv_image_frontier]
    exact ⟨fun h ↦ ⟨y, h, rfl⟩, fun ⟨z, hz, hze⟩ ↦ e.injective hze ▸ hz⟩
  have hray_eq : ∀ r : ℝ, e x + r • e.linearIsometryEquiv ν = e (x + r • ν) := fun r ↦ by
    have hv := e.map_vadd x (r • ν)
    rw [vadd_eq_add, vadd_eq_add, add_comm (r • ν) x, add_comm _ (e x)] at hv
    simpa using hv.symm
  rw [hasInwardUnitNormalAt_iff, hasInwardUnitNormalAt_iff]
  refine ⟨fun ⟨hfr, hnorm, ⟨ε, hε, hray⟩, htan⟩ ↦ ?_,
    fun ⟨hfr, hnorm, ⟨ε, hε, hray⟩, htan⟩ ↦ ?_⟩
  · refine ⟨hmem_fr.mpr hfr, by simpa using hnorm, ⟨ε, hε, fun r hr ↦ ?_⟩, fun τ hτ ↦ ?_⟩
    · obtain ⟨z, hzU, hze⟩ := hray r hr
      exact e.injective ((hray_eq r) ▸ hze) ▸ hzU
    · obtain ⟨γ, hγ0, hγ_hd, hγ_fr⟩ := htan (e.linearIsometryEquiv τ)
        (by rwa [e.linearIsometryEquiv.inner_map_map])
      have hd_comp : HasDerivAt (e.symm ∘ γ) τ 0 := by
        simpa using (affineIsometryEquiv_hasFDerivAt_euclid e.symm (γ 0)).comp_hasDerivAt 0 hγ_hd
      refine ⟨e.symm ∘ γ, by simp [hγ0], hd_comp, ?_⟩
      filter_upwards [hγ_fr] with r hr
      exact hmem_fr.mpr ((e.apply_symm_apply (γ r)).symm ▸ hr)
  · refine ⟨hmem_fr.mp hfr, by simpa using hnorm,
      ⟨ε, hε, fun r hr ↦ (hray_eq r).symm ▸ ⟨x + r • ν, hray r hr, rfl⟩⟩, fun τ' hτ' ↦ ?_⟩
    obtain ⟨γ, hγ0, hγ_hd, hγ_fr⟩ := htan (e.linearIsometryEquiv.symm τ') (by
      rw [← e.linearIsometryEquiv.inner_map_map, e.linearIsometryEquiv.apply_symm_apply]; exact hτ')
    have hd_comp : HasDerivAt (e ∘ γ) τ' 0 := by
      simpa using (affineIsometryEquiv_hasFDerivAt_euclid e (γ 0)).comp_hasDerivAt 0 hγ_hd
    refine ⟨e ∘ γ, by simp [hγ0], hd_comp, ?_⟩
    filter_upwards [hγ_fr] with r hr; exact hmem_fr.mp hr

/-- Covariance of `boundaryInwardUnitNormal` under an ambient affine isometry equivalence. -/
theorem boundaryInwardUnitNormal_affineIsometryEquiv_image (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω))
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryInwardUnitNormal (e '' Ω) (e x) =
      e.linearIsometryEquiv (boundaryInwardUnitNormal Ω x) := by
  have hint : interior (e '' Ω) = e '' interior Ω := (e.toHomeomorph.image_interior Ω).symm
  by_cases hx : x ∈ frontier (interior Ω)
  · have hx_img : e x ∈ frontier (interior (e '' Ω)) := by
      rw [hint, affineIsometryEquiv_image_frontier]; exact ⟨x, hx, rfl⟩
    have hin : HasInwardUnitNormalAt (interior (e '' Ω))
        (e.linearIsometryEquiv (boundaryInwardUnitNormal Ω x)) (e x) := by
      rw [hint, hasInwardUnitNormalAt_affineIsometryEquiv_image_iff]
      exact hasInwardUnitNormalAt_boundaryInwardUnitNormal hn hΩ hx
    exact ((hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn
      (hint ▸ hΩ.affineIsometryEquiv_image e) hx_img).mp hin).symm
  · have hx_img : e x ∉ frontier (interior (e '' Ω)) := by
      rw [hint, affineIsometryEquiv_image_frontier]
      rintro ⟨z, hz, hze⟩; exact hx (e.injective hze ▸ hz)
    rw [boundaryInwardUnitNormal_of_notMem_frontier hx_img,
      boundaryInwardUnitNormal_of_notMem_frontier hx, map_zero]

/-- Covariance of `boundaryOutwardUnitNormal` under an ambient affine isometry equivalence. -/
theorem boundaryOutwardUnitNormal_affineIsometryEquiv_image (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω))
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryOutwardUnitNormal (e '' Ω) (e x) =
      e.linearIsometryEquiv (boundaryOutwardUnitNormal Ω x) := by
  rw [boundaryOutwardUnitNormal_def, boundaryOutwardUnitNormal_def, map_neg,
    boundaryInwardUnitNormal_affineIsometryEquiv_image hn hΩ e x]

/-- Covariance of `boundaryTangentialProj` under an ambient affine isometry equivalence. -/
theorem boundaryTangentialProj_affineIsometryEquiv_image (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω))
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialProj (e '' Ω) (e x) (e.linearIsometryEquiv v) =
      e.linearIsometryEquiv (boundaryTangentialProj Ω x v) := by
  rw [boundaryTangentialProj_apply, boundaryTangentialProj_apply,
    boundaryOutwardUnitNormal_affineIsometryEquiv_image hn hΩ e x,
    e.linearIsometryEquiv.inner_map_map, map_sub, map_smul]

/-- Covariance of `boundaryTangentialDeriv` under an ambient affine isometry equivalence. -/
theorem boundaryTangentialDeriv_affineIsometryEquiv_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω))
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → E} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (v : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialDeriv (e '' Ω) (f ∘ e.symm) (e x) (e.linearIsometryEquiv v) =
      boundaryTangentialDeriv Ω f x v := by
  have hfd : fderiv ℝ (f ∘ e.symm) (e x) = (fderiv ℝ f x).comp
      e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap :=
    ((show HasFDerivAt f (fderiv ℝ f x) (e.symm (e x)) by simpa using hf.hasFDerivAt).comp (e x)
      (affineIsometryEquiv_hasFDerivAt_euclid e.symm (e x))).fderiv
  rw [boundaryTangentialDeriv_apply, boundaryTangentialProj_affineIsometryEquiv_image hn hΩ e x v,
    hfd, ContinuousLinearMap.comp_apply]
  simp

/-- Invariance of `boundaryTangentialDiv` under pushforward by an affine isometry equivalence. -/
theorem boundaryTangentialDiv_affineIsometryEquiv_image (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω))
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : DifferentiableAt ℝ X x) :
    boundaryTangentialDiv (e '' Ω) (fun y ↦ e.linearIsometryEquiv (X (e.symm y))) (e x) =
      boundaryTangentialDiv Ω X x := by
  let L := e.linearIsometryEquiv.toLinearEquiv
  let Lc := e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  let Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ Lc (X (e.symm y))
  have hY_eq : boundaryTangentialDeriv (e '' Ω) Y (e x) =
      Lc.comp ((boundaryTangentialDeriv Ω X x).comp
        e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext w i
    obtain ⟨v, rfl⟩ : ∃ v, e.linearIsometryEquiv v = w :=
      ⟨e.linearIsometryEquiv.symm w, e.linearIsometryEquiv.apply_symm_apply w⟩
    have h1 := boundaryTangentialDeriv_affineIsometryEquiv_image hn hΩ e
      (Lc.differentiableAt.comp x hX) v
    have h2 : fderiv ℝ (Lc ∘ X) x = Lc.comp (fderiv ℝ X x) :=
      (Lc.hasFDerivAt.comp x hX.hasFDerivAt).fderiv
    change boundaryTangentialDeriv (e '' Ω) ((Lc ∘ X) ∘ e.symm) (e x)
      (e.linearIsometryEquiv v) i = _
    rw [h1, boundaryTangentialDeriv_apply, h2]; simp [Lc]
  rw [boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv,
    boundaryTangentialDiv_eq_trace_boundaryTangentialDeriv]
  change LinearMap.trace ℝ _ (boundaryTangentialDeriv (e '' Ω) Y (e x)).toLinearMap = _
  rw [hY_eq]
  exact LinearMap.trace_conj' (boundaryTangentialDeriv Ω X x).toLinearMap L

/-- Covariance of `boundaryShapeOperator` under any ambient affine isometry equivalence. -/
theorem boundaryShapeOperator_affineIsometryEquiv_image
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x v : EuclideanSpace ℝ (Fin n)) :
    boundaryShapeOperator (e '' Ω) (e x) (e.linearIsometryEquiv v) =
      e.linearIsometryEquiv (boundaryShapeOperator Ω x v) := by
  classical
  have hint : interior (e '' Ω) = e '' interior Ω := (e.toHomeomorph.image_interior Ω).symm
  have hsm_iff : IsSmoothBoundedDomain (interior (e '' Ω)) ↔ IsSmoothBoundedDomain (interior Ω) :=
    by rw [hint, isSmoothBoundedDomain_affineIsometryEquiv_image_iff]
  have hfr_iff : e x ∈ frontier (interior (e '' Ω)) ↔ x ∈ frontier (interior Ω) := by
    rw [hint, affineIsometryEquiv_image_frontier]
    exact ⟨fun ⟨z, hz, hze⟩ ↦ e.injective hze ▸ hz, fun h ↦ ⟨x, h, rfl⟩⟩
  by_cases h : 2 ≤ n ∧ IsSmoothBoundedDomain (interior Ω) ∧ x ∈ frontier (interior Ω)
  · rcases h with ⟨hn, hΩ, hx⟩
    obtain ⟨N, hN⟩ := exists_isOutwardNormalExtensionAt hn hΩ (x := x)
    obtain ⟨hN_diff, hN_eq⟩ := isOutwardNormalExtensionAt_iff _ _ _ |>.mp hN
    let Lc := e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
    let N' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ Lc (N (e.symm y))
    have hN'_diff : DifferentiableAt ℝ N' (e x) :=
      Lc.differentiableAt.comp (e x)
        ((show DifferentiableAt ℝ N (e.symm (e x)) by simpa using hN_diff).comp (e x)
          (affineIsometryEquiv_hasFDerivAt_euclid e.symm (e x)).differentiableAt)
    have hN'_eq : ∀ᶠ y in 𝓝 (e x), y ∈ frontier (interior (e '' Ω)) →
        N' y = boundaryOutwardUnitNormal (e '' Ω) y := by
      have hN_nhds : ∀ᶠ z in 𝓝 (e.symm (e x)),
          z ∈ frontier (interior Ω) → N z = boundaryOutwardUnitNormal Ω z :=
        (e.symm_apply_apply x).symm ▸ hN_eq
      filter_upwards [e.symm.continuous.continuousAt.tendsto.eventually hN_nhds] with y hy hy_fr
      have hy_symm : e.symm y ∈ frontier (interior Ω) := by
        rw [hint, affineIsometryEquiv_image_frontier] at hy_fr
        rcases hy_fr with ⟨z, hz, rfl⟩; simpa using hz
      have hcov := boundaryOutwardUnitNormal_affineIsometryEquiv_image hn hΩ e (e.symm y)
      rw [e.apply_symm_apply] at hcov
      simp [N', Lc, hy hy_symm, hcov]
    rw [boundaryShapeOperator_eq_of_extension hn (hsm_iff.mpr hΩ) (hfr_iff.mpr hx)
        ⟨hN'_diff, hN'_eq⟩,
      boundaryShapeOperator_eq_of_extension hn hΩ hx ⟨hN_diff, hN_eq⟩]
    have hderiv := boundaryTangentialDeriv_affineIsometryEquiv_image hn hΩ e
      (Lc.differentiableAt.comp x hN_diff) v
    have hfd : fderiv ℝ (Lc ∘ N) x = Lc.comp (fderiv ℝ N x) :=
      (Lc.hasFDerivAt.comp x hN_diff.hasFDerivAt).fderiv
    change boundaryTangentialDeriv (e '' Ω) ((Lc ∘ N) ∘ e.symm) (e x) (e.linearIsometryEquiv v) = _
    rw [hderiv, boundaryTangentialDeriv_apply, hfd, ContinuousLinearMap.comp_apply]; rfl
  · have h_img : ¬ (2 ≤ n ∧ IsSmoothBoundedDomain (interior (e '' Ω)) ∧
        e x ∈ frontier (interior (e '' Ω))) := by rwa [hsm_iff, hfr_iff]
    rw [boundaryShapeOperator_def, boundaryShapeOperator_def]; simp [h_img, h]

/-- **Rigid-motion invariance of `boundaryMeanCurvature`** under any `e : ℝⁿ ≃ᵃⁱ[ℝ] ℝⁿ`. -/
@[simp, grind =]
theorem boundaryMeanCurvature_affineIsometryEquiv_image
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    boundaryMeanCurvature (e '' Ω) (e x) = boundaryMeanCurvature Ω x := by
  let L := e.linearIsometryEquiv.toLinearEquiv
  have hconj : (boundaryShapeOperator (e '' Ω) (e x)).toLinearMap =
      L.toLinearMap.comp ((boundaryShapeOperator Ω x).toLinearMap.comp L.symm.toLinearMap) := by
    ext w i
    obtain ⟨v, rfl⟩ : ∃ v, e.linearIsometryEquiv v = w :=
      ⟨e.linearIsometryEquiv.symm w, e.linearIsometryEquiv.apply_symm_apply w⟩
    simpa [L] using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
      (boundaryShapeOperator_affineIsometryEquiv_image e Ω x v)
  rw [boundaryMeanCurvature_def, boundaryMeanCurvature_def, hconj]
  exact LinearMap.trace_conj' (boundaryShapeOperator Ω x).toLinearMap L

@[grind =]
theorem isMeanConvex_affineIsometryEquiv_image_iff
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : IsMeanConvex (e '' Ω) ↔ IsMeanConvex Ω := by
  rw [isMeanConvex_iff, isMeanConvex_iff, affineIsometryEquiv_image_frontier]
  refine ⟨fun h x hx ↦ by simpa using h (e x) ⟨x, hx, rfl⟩, ?_⟩
  rintro h _ ⟨x, hx, rfl⟩; simpa using h x hx

@[grind =]
theorem isStrictlyMeanConvex_affineIsometryEquiv_image_iff
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsStrictlyMeanConvex (e '' Ω) ↔ IsStrictlyMeanConvex Ω := by
  rw [isStrictlyMeanConvex_iff, isStrictlyMeanConvex_iff, affineIsometryEquiv_image_frontier]
  refine ⟨fun h x hx ↦ by simpa using h (e x) ⟨x, hx, rfl⟩, ?_⟩
  rintro h _ ⟨x, hx, rfl⟩; simpa using h x hx

end AffineIsometryInvariance

/-! ### Round Balls, Spherical Shells, Boundary Integrals, and Minkowski Witnesses -/

section BallsAndSphericalShells

variable {n : ℕ}

private theorem frontier_ball_eq_sphere (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) : frontier (ball c r) = sphere c r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1,
    fun heq ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) heq⟩
  exact frontier_ball c hr.ne'

/-- Explicit shape operator on `sphere c r` for `closedBall c r` (`n ≥ 2`, `r > 0`). -/
theorem boundaryShapeOperator_closedBall (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere c r) :
    boundaryShapeOperator (closedBall c r) x =
      r⁻¹ • boundaryTangentialProj (closedBall c r) x := by
  have hΩ := isCompactSmoothDomain_closedBall c hr
  have hxfr : x ∈ frontier (interior (closedBall c r)) := by
    rw [hΩ.frontier_interior, frontier_closedBall_eq_sphere (by omega) c hr]; exact hx
  have hsub : DifferentiableAt ℝ (fun y ↦ y - c) x := differentiableAt_fun_id.sub_const c
  rw [boundaryShapeOperator_eq_of_extension hn hΩ.isSmoothBoundedDomain_interior hxfr
      (isOutwardNormalExtensionAt_closedBall hn c hr x),
    boundaryTangentialDeriv_smul_const _ r⁻¹ hsub, boundaryTangentialDeriv_sub_const]

/-- Every round sphere `sphere c r` (`n ≥ 2`, `r > 0`) has constant scalar boundary mean curvature
`((n : ℝ) - 1) / r`. -/
theorem boundaryMeanCurvature_closedBall (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere c r) :
    boundaryMeanCurvature (closedBall c r) x = ((n : ℝ) - 1) / r := by
  have hΩ := isCompactSmoothDomain_closedBall c hr
  have hxfr : x ∈ frontier (interior (closedBall c r)) := by
    rw [hΩ.frontier_interior, frontier_closedBall_eq_sphere (by omega) c hr]; exact hx
  rw [boundaryMeanCurvature_def, boundaryShapeOperator_closedBall hn c hr hx,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    trace_boundaryTangentialProj hn hΩ.isSmoothBoundedDomain_interior hxfr]; ring

/-- Positive witness: every positive-radius closed ball in `ℝⁿ` (`n ≥ 2`) is strictly
mean-convex. -/
theorem isStrictlyMeanConvex_closedBall (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) : IsStrictlyMeanConvex (closedBall c r) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  intro x hx
  rw [frontier_closedBall_eq_sphere (by omega) c hr] at hx
  rw [boundaryMeanCurvature_closedBall hn c hr hx]; exact div_pos hn1 hr

/-- Positive witness: every positive-radius closed ball in `ℝⁿ` (`n ≥ 2`) is mean-convex. -/
theorem isMeanConvex_closedBall (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) : IsMeanConvex (closedBall c r) :=
  (isStrictlyMeanConvex_closedBall hn c hr).isMeanConvex

/-- Scaling of `(surfaceMeasure (ball c r)).real univ` relative to `ball 0 1` (`n ≥ 2`, `r > 0`). -/
theorem surfaceMeasure_ball_real_univ (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    (surfaceMeasure (ball c r)).real univ =
      r ^ (n - 1) * (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ := by
  have hball_eq : ∀ (p : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s),
      surfaceMeasure (ball p s) = surfaceMeasure (closedBall p s) := fun p {s} hs ↦ by
    rw [← interior_closedBall_eq_ball (by omega) p hs,
      (isCompactSmoothDomain_closedBall p hs).surfaceMeasure_interior]
  have h1 : (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) univ =
      (n : ENNReal) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [hball_eq 0 zero_lt_one, surfaceMeasure_closedBall hn 0 zero_lt_one, ENNReal.ofReal_one,
      one_pow, mul_one]
  have hr_eq : (surfaceMeasure (ball c r)) univ = ENNReal.ofReal (r ^ (n - 1)) *
      (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) univ := by
    rw [hball_eq c hr, surfaceMeasure_closedBall hn c hr, ENNReal.ofReal_pow hr.le, h1]; ring
  rw [Measure.real_def, Measure.real_def, hr_eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

/-- Exact boundary mean-curvature integral on `closedBall c r` (`n ≥ 2`, `r > 0`). -/
theorem integral_boundaryMeanCurvature_closedBall (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    ∫ x, boundaryMeanCurvature (closedBall c r) x
        ∂surfaceMeasure (interior (closedBall c r)) =
      ((n : ℝ) - 1) * r ^ (n - 2) *
        (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ := by
  have hae : (fun x ↦ boundaryMeanCurvature (closedBall c r) x) =ᵐ[surfaceMeasure (ball c r)]
      fun _ ↦ ((n : ℝ) - 1) / r := by
    filter_upwards [ae_surfaceMeasure_frontier (ball c r)] with x hx
    exact boundaryMeanCurvature_closedBall hn c hr (frontier_ball_eq_sphere (by omega) c hr ▸ hx)
  rw [interior_closedBall_eq_ball (by omega) c hr, integral_congr_ae hae, integral_const,
    smul_eq_mul, surfaceMeasure_ball_real_univ hn c hr,
    show r ^ (n - 1) = r ^ (n - 2) * r by rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]]
  field_simp [hr.ne']

/-- Round balls `closedBall c r` (`n ≥ 2`, `r > 0`) achieve equality in the Minkowski functional. -/
theorem minkowski_equality_closedBall (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    ((n : ℝ) - 1) ^ (n - 1) *
        (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ *
        ((surfaceMeasure (interior (closedBall c r))).real univ) ^ (n - 2) =
      (∫ x, boundaryMeanCurvature (closedBall c r) x
        ∂surfaceMeasure (interior (closedBall c r))) ^ (n - 1) := by
  rw [integral_boundaryMeanCurvature_closedBall hn c hr,
    interior_closedBall_eq_ball (by omega) c hr, surfaceMeasure_ball_real_univ hn c hr]
  set A₁ := (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (n - 1) (n - 2),
    show A₁ ^ (n - 1) = A₁ * A₁ ^ (n - 2) by rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring]
  ring

/-- Explicit shape operator on the outer sphere `sphere c r₂` of `closedBall c r₂ \ ball c r₁`. -/
theorem boundaryShapeOperator_annulus_outer (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sphere c r₂) :
    boundaryShapeOperator (closedBall c r₂ \ ball c r₁) x =
      r₂⁻¹ • boundaryTangentialProj (closedBall c r₂ \ ball c r₁) x := by
  have hΩ := isCompactSmoothDomain_annulus c hr₁ hr
  have hxfr : x ∈ frontier (interior (closedBall c r₂ \ ball c r₁)) := by
    rw [hΩ.frontier_interior, frontier_annulus c hr₁ hr]; exact Or.inl hx
  have hcont_norm : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖) :=
    (continuous_id.sub continuous_const).norm
  have hU_nhds : {y | (r₁ + r₂) / 2 < ‖y - c‖} ∈ 𝓝 x :=
    (isOpen_lt continuous_const hcont_norm).mem_nhds
      (by change (r₁ + r₂) / 2 < ‖x - c‖; rw [mem_sphere_iff_norm.mp hx]; linarith)
  have hN_ext : IsOutwardNormalExtensionAt (closedBall c r₂ \ ball c r₁)
      (fun y ↦ r₂⁻¹ • (y - c)) x := by
    refine ⟨((differentiable_id.sub_const c).const_smul r₂⁻¹) x, ?_⟩
    filter_upwards [hU_nhds] with y hyU hyfr
    rw [hΩ.frontier_interior, frontier_annulus c hr₁ hr] at hyfr
    rcases hyfr with hy2 | hy1
    · exact (boundaryOutwardUnitNormal_annulus_outer hn hr₁ hr hy2).symm
    · change (r₁ + r₂) / 2 < ‖y - c‖ at hyU; rw [mem_sphere_iff_norm.mp hy1] at hyU; linarith
  have hsub : DifferentiableAt ℝ (fun y ↦ y - c) x := differentiableAt_fun_id.sub_const c
  rw [boundaryShapeOperator_eq_of_extension hn hΩ.isSmoothBoundedDomain_interior hxfr hN_ext,
    boundaryTangentialDeriv_smul_const _ r₂⁻¹ hsub, boundaryTangentialDeriv_sub_const]

/-- Explicit shape operator on the inner sphere `sphere c r₁` of `closedBall c r₂ \ ball c r₁`. -/
theorem boundaryShapeOperator_annulus_inner (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sphere c r₁) :
    boundaryShapeOperator (closedBall c r₂ \ ball c r₁) x =
      -(r₁⁻¹ • boundaryTangentialProj (closedBall c r₂ \ ball c r₁) x) := by
  have hΩ := isCompactSmoothDomain_annulus c hr₁ hr
  have hxfr : x ∈ frontier (interior (closedBall c r₂ \ ball c r₁)) := by
    rw [hΩ.frontier_interior, frontier_annulus c hr₁ hr]; exact Or.inr hx
  have hcont_norm : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖) :=
    (continuous_id.sub continuous_const).norm
  have hU_nhds : {y | ‖y - c‖ < (r₁ + r₂) / 2} ∈ 𝓝 x :=
    (isOpen_lt hcont_norm continuous_const).mem_nhds
      (by change ‖x - c‖ < (r₁ + r₂) / 2; rw [mem_sphere_iff_norm.mp hx]; linarith)
  have hN_ext : IsOutwardNormalExtensionAt (closedBall c r₂ \ ball c r₁)
      (-(fun y ↦ r₁⁻¹ • (y - c))) x := by
    refine ⟨(((differentiable_id.sub_const c).const_smul r₁⁻¹).neg) x, ?_⟩
    filter_upwards [hU_nhds] with y hyU hyfr
    rw [hΩ.frontier_interior, frontier_annulus c hr₁ hr] at hyfr
    rcases hyfr with hy2 | hy1
    · change ‖y - c‖ < (r₁ + r₂) / 2 at hyU; rw [mem_sphere_iff_norm.mp hy2] at hyU; linarith
    · exact (boundaryOutwardUnitNormal_annulus_inner hn hr₁ hr hy1).symm
  have hsub : DifferentiableAt ℝ (fun y ↦ y - c) x := differentiableAt_fun_id.sub_const c
  rw [boundaryShapeOperator_eq_of_extension hn hΩ.isSmoothBoundedDomain_interior hxfr hN_ext,
    boundaryTangentialDeriv_neg, boundaryTangentialDeriv_smul_const _ r₁⁻¹ hsub,
    boundaryTangentialDeriv_sub_const]

/-- On `sphere c r₂`, `closedBall c r₂ \ ball c r₁` has mean curvature `((n : ℝ) - 1) / r₂`. -/
theorem boundaryMeanCurvature_annulus_outer (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sphere c r₂) :
    boundaryMeanCurvature (closedBall c r₂ \ ball c r₁) x = ((n : ℝ) - 1) / r₂ := by
  have hΩ := isCompactSmoothDomain_annulus c hr₁ hr
  have hxfr : x ∈ frontier (interior (closedBall c r₂ \ ball c r₁)) := by
    rw [hΩ.frontier_interior, frontier_annulus c hr₁ hr]; exact Or.inl hx
  rw [boundaryMeanCurvature_def, boundaryShapeOperator_annulus_outer hn c hr₁ hr hx,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    trace_boundaryTangentialProj hn hΩ.isSmoothBoundedDomain_interior hxfr]; ring

/-- On `sphere c r₁`, `closedBall c r₂ \ ball c r₁` has mean curvature `-((n : ℝ) - 1) / r₁`. -/
theorem boundaryMeanCurvature_annulus_inner (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sphere c r₁) :
    boundaryMeanCurvature (closedBall c r₂ \ ball c r₁) x = -((n : ℝ) - 1) / r₁ := by
  have hΩ := isCompactSmoothDomain_annulus c hr₁ hr
  have hxfr : x ∈ frontier (interior (closedBall c r₂ \ ball c r₁)) := by
    rw [hΩ.frontier_interior, frontier_annulus c hr₁ hr]; exact Or.inr hx
  rw [boundaryMeanCurvature_def, boundaryShapeOperator_annulus_inner hn c hr₁ hr hx,
    ContinuousLinearMap.toLinearMap_neg, ContinuousLinearMap.toLinearMap_smul, map_neg, map_smul,
    smul_eq_mul, trace_boundaryTangentialProj hn hΩ.isSmoothBoundedDomain_interior hxfr]; ring

/-- Negative witness: `closedBall c r₂ \ ball c r₁` (`n ≥ 2`, `0 < r₁ < r₂`) fails
`IsMeanConvex`. -/
theorem not_isMeanConvex_annulus (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ¬ IsMeanConvex (closedBall c r₂ \ ball c r₁) := by
  intro hmc
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1,
    fun h0 ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h0⟩
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := c) (r := r₁)).mpr hr₁.le
  have hge := hmc x (by rw [frontier_annulus c hr₁ hr]; exact Or.inr hx)
  rw [boundaryMeanCurvature_annulus_inner hn c hr₁ hr hx, neg_div] at hge
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  linarith [div_pos hn1 hr₁]

/-- Real-valued boundary area of `closedBall c r₂ \ ball c r₁` (`n ≥ 2`, `0 < r₁ < r₂`). -/
theorem surfaceMeasure_annulus_real_univ (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    (surfaceMeasure (interior (closedBall c r₂ \ ball c r₁))).real univ =
      (r₂ ^ (n - 1) + r₁ ^ (n - 1)) *
        (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  rw [Measure.real_def, surfaceMeasure_annulus c hr₁ hr, add_apply,
    ENNReal.toReal_add (surfaceMeasure_lt_top hn (isSmoothBoundedDomain_ball c hr₂)).ne
      (surfaceMeasure_lt_top hn (isSmoothBoundedDomain_ball c hr₁)).ne,
    ← Measure.real_def, ← Measure.real_def, surfaceMeasure_ball_real_univ hn c hr₂,
    surfaceMeasure_ball_real_univ hn c hr₁]; ring

/-- Exact boundary mean-curvature integral on `closedBall c r₂ \ ball c r₁` (`n ≥ 2`). -/
theorem integral_boundaryMeanCurvature_annulus (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ∫ x, boundaryMeanCurvature (closedBall c r₂ \ ball c r₁) x
        ∂surfaceMeasure (interior (closedBall c r₂ \ ball c r₁)) =
      ((n : ℝ) - 1) * (r₂ ^ (n - 2) - r₁ ^ (n - 2)) *
        (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  set Ω := closedBall c r₂ \ ball c r₁
  have hint := integrable_boundaryMeanCurvature hn (isCompactSmoothDomain_annulus c hr₁ hr)
  rw [surfaceMeasure_annulus c hr₁ hr] at hint ⊢
  obtain ⟨hint₂, hint₁⟩ := integrable_add_measure.mp hint
  have hae₂ : (fun x ↦ boundaryMeanCurvature Ω x) =ᵐ[surfaceMeasure (ball c r₂)]
      fun _ ↦ ((n : ℝ) - 1) / r₂ := by
    filter_upwards [ae_surfaceMeasure_frontier (ball c r₂)] with x hx
    exact boundaryMeanCurvature_annulus_outer hn c hr₁ hr
      (frontier_ball_eq_sphere (by omega) c hr₂ ▸ hx)
  have hae₁ : (fun x ↦ boundaryMeanCurvature Ω x) =ᵐ[surfaceMeasure (ball c r₁)]
      fun _ ↦ -((n : ℝ) - 1) / r₁ := by
    filter_upwards [ae_surfaceMeasure_frontier (ball c r₁)] with x hx
    exact boundaryMeanCurvature_annulus_inner hn c hr₁ hr
      (frontier_ball_eq_sphere (by omega) c hr₁ ▸ hx)
  rw [integral_add_measure hint₂ hint₁, integral_congr_ae hae₂, integral_congr_ae hae₁,
    integral_const, integral_const, smul_eq_mul, smul_eq_mul,
    surfaceMeasure_ball_real_univ hn c hr₂, surfaceMeasure_ball_real_univ hn c hr₁,
    show r₂ ^ (n - 1) = r₂ ^ (n - 2) * r₂ by rw [show n - 1 = (n - 2) + 1 by omega, pow_succ],
    show r₁ ^ (n - 1) = r₁ ^ (n - 2) * r₁ by rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]]
  field_simp [hr₂.ne', hr₁.ne']; ring

/-- Three-dimensional shell evaluation on `closedBall 0 2 \ ball 0 1 ⊆ ℝ³`. -/
theorem integral_boundaryMeanCurvature_annulus_three :
    ∫ x, boundaryMeanCurvature (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \ ball 0 1) x
        ∂surfaceMeasure (interior (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \ ball 0 1)) =
      2 * (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).real univ := by
  rw [integral_boundaryMeanCurvature_annulus (by decide : 2 ≤ 3) 0 zero_lt_one one_lt_two]; norm_num

/-- Sharpness witness without outer-minimality (`closedBall 0 2 \ ball 0 1 ⊆ ℝ³`). -/
theorem minkowski_strict_lt_annulus_three :
    (∫ x, boundaryMeanCurvature (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \ ball 0 1) x
        ∂surfaceMeasure
          (interior (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \ ball 0 1))) ^ 2 <
      4 * (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).real univ *
        (surfaceMeasure
          (interior (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \ ball 0 1))).real univ := by
  rw [integral_boundaryMeanCurvature_annulus_three,
    surfaceMeasure_annulus_real_univ (by decide : 2 ≤ 3) 0 zero_lt_one one_lt_two]
  set A₁ := (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).real univ
  have hA₁_pos : 0 < A₁ := by
    have heq : surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
        surfaceMeasure (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      rw [← interior_closedBall_eq_ball (by decide) 0 zero_lt_one,
        (isCompactSmoothDomain_closedBall 0 zero_lt_one).surfaceMeasure_interior]
    simpa [A₁, Measure.real_def, heq] using
      surfaceMeasure_closedBall_toReal_pos (by decide : 2 ≤ 3) 0 zero_lt_one
  have hsq : 0 < A₁ ^ 2 := sq_pos_of_pos hA₁_pos
  have hnum : (2 ^ (3 - 1) + 1 ^ (3 - 1) : ℝ) = 5 := by norm_num
  rw [hnum]; nlinarith

end BallsAndSphericalShells

end TauCeti.PDE
