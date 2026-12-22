/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.Boundary.Derivative
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic

/-!
# Boundary Second Fundamental Form, Convex-Boundary Stationarity, and Local Ball Volume Bounds

This module develops (under standard Lean axioms) boundary Riemannian geometry on `(n +
1)`-dimensional manifolds with
boundary modeled on `𝓡∂ (n + 1)`:

1. **Canonical boundary second fundamental form and convexity**:
   Defines `boundarySecondFundamentalForm` using `unitOutwardNormal` and `leviCivitaConnection`
   with the outward-normal sign convention `II(X, Y) = -⟪∇_X Y, ν⟫ = ⟪∇_X ν, Y⟫` (so that
   convex boundaries satisfy `II(X, X) ≥ 0`). Proves bilinearity, symmetry, extension independence,
   the Weingarten formula, the Neumann boundary Hessian identity
   `H_u(∇u, ν) = -II(∇u, ∇u)`, and defines `IsConvexBoundary` together with the flat Euclidean
   half-space witness `isConvexBoundary_euclideanHalfSpace`.
2. **Boundary first-derivative test and convex-boundary stationarity**:
   At a boundary local maximum of a differentiable function `F`, tangential derivatives vanish and
   the outward normal derivative is nonnegative. Combining this with the Neumann boundary Hessian
   identity proves stationarity (`∇F(x) = 0`) at boundary maxima of `F(y) = ‖∇u(y)‖^p - ψ(u(y))`
   on manifolds with convex boundary.
3. **Unified interior-and-boundary second-derivative maximum principle**:
   At any point `x : M` (interior or boundary) where a `C²` function `F` achieves a local maximum
   and satisfies `mgradient (𝓡∂ (n + 1)) F x = 0`, the Riemannian Hessian is negative semidefinite,
   `laplaceBeltrami (𝓡∂ (n + 1)) F x ≤ 0`, and `linearizedPLaplaceII (𝓡∂ (n + 1)) p u F x ≤ 0`
   for every `p > 1`.
4. **Local Riemannian ball volume lower bound**:
   Proves `exists_pos_riemannianVolume_ball_ge_pow`: around every point `x₀` (interior or
   boundary) of a Hausdorff `C¹` Riemannian `(n + 1)`-manifold with boundary, small Riemannian
   balls have volume bounded below by `c * r ^ (n + 1)`.

## Main declarations

* `TauCeti.Manifold.inner_unitOutwardNormal_eq_zero_iff_apply_zero`
* `TauCeti.Manifold.boundarySecondFundamentalForm`,
  `TauCeti.Manifold.boundarySecondFundamentalForm_symm`,
  `TauCeti.Manifold.boundarySecondFundamentalForm_eq_neg_inner_of_tangent`,
  `TauCeti.Manifold.boundarySecondFundamentalForm_eq_inner_normal_deriv`
* `TauCeti.Manifold.hessian_tangent_unitOutwardNormal_eq_neg_boundarySecondFundamentalForm`,
  `TauCeti.Manifold.hessian_mgradient_unitOutwardNormal_eq_neg_boundarySecondFundamentalForm`
* `TauCeti.Manifold.IsConvexBoundary`, `TauCeti.Manifold.isConvexBoundary_iff`,
  `TauCeti.Manifold.euclideanHalfSpaceRiemannianMetric`,
  `TauCeti.Manifold.isConvexBoundary_euclideanHalfSpace`,
  `TauCeti.Manifold.boundary_euclideanHalfSpace_nonempty`
* `TauCeti.Manifold.mvfderiv_eq_zero_of_isLocalMax_of_tangent`,
  `TauCeti.Manifold.mvfderiv_unitOutwardNormal_nonneg_of_isLocalMax`,
  `TauCeti.Manifold.mgradient_eq_zero_of_isLocalMax_boundary_of_isConvexBoundary`
* `TauCeti.Manifold.hessian_nonpos_of_isLocalMax_of_mgradient_eq_zero`,
  `TauCeti.Manifold.laplaceBeltrami_nonpos_of_isLocalMax_of_mgradient_eq_zero`,
  `TauCeti.Manifold.linearizedPLaplaceII_nonpos_of_hessian_nonpos`,
  `TauCeti.Manifold.linearizedPLaplaceII_nonpos_of_isLocalMax_of_mgradient_eq_zero`
* `TauCeti.Manifold.exists_pos_riemannianVolume_ball_ge_pow`
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

/-- Coordinate-space view of a tangent vector on a manifold modeled on `𝓡∂ (n + 1)`. -/
private abbrev toHalfSpaceModel {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {x : M}
    (v : TangentSpace (𝓡∂ (n + 1)) x) : EuclideanSpace ℝ (Fin (n + 1)) :=
  v

/-! ### 1. Canonical boundary second fundamental form and convexity -/

section BoundarySecondFundamentalForm

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- At a boundary point `x ∈ ∂M` of a `C¹` Riemannian manifold with boundary modeled on
`𝓡∂ (n + 1)`, a tangent vector is orthogonal to the canonical unit outward normal if and only if
its zeroth coordinate in the preferred half-space chart vanishes. -/
theorem inner_unitOutwardNormal_eq_zero_iff_apply_zero [IsManifold (𝓡∂ (n + 1)) 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    inner ℝ v (unitOutwardNormal hx) = 0 ↔
      ((fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z) v) 0 = 0 := by
  let bx : (𝓡∂ (n + 1)).boundary M := ⟨x, hx⟩
  have hmf : ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx,
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) bx u =
        TauCeti.euclideanHalfSpaceBoundaryParam n
          ((fun z : EuclideanSpace ℝ (Fin n) ↦ z) u) := fun u ↦
    DFunLike.congr_fun (TauCeti.mfderiv_subtypeVal_boundary (M := M) bx) u
  have hν0_neg : (toHalfSpaceModel (unitOutwardNormal hx)) 0 < 0 := by
    have hout := (TauCeti.isOutwardPointing_iff.mp (isOutwardPointing_unitOutwardNormal hx)).2
    rw [mfderiv_extChartAt_self] at hout
    exact hout
  constructor
  · intro horth
    let c : ℝ := toHalfSpaceModel v 0 / toHalfSpaceModel (unitOutwardNormal hx) 0
    let w : TangentSpace (𝓡∂ (n + 1)) x := v - c • unitOutwardNormal hx
    have hw0 : toHalfSpaceModel w 0 = 0 := by
      change toHalfSpaceModel v 0 - c * toHalfSpaceModel (unitOutwardNormal hx) 0 = 0
      dsimp only [c]
      rw [div_mul_cancel₀ _ hν0_neg.ne, sub_self]
    let u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx :=
      TauCeti.euclideanHalfSpaceBoundaryProj n (toHalfSpaceModel w)
    have hwu : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) bx u = w := by
      rw [hmf u]
      exact TauCeti.euclideanHalfSpaceBoundaryParam_proj
        (TauCeti.mem_euclideanHalfSpaceBoundary.mpr hw0)
    have hw_orth : inner ℝ w (unitOutwardNormal hx) = 0 := by
      rw [real_inner_comm, ← hwu]
      exact inner_unitOutwardNormal_boundaryTangent hx u
    have hc0 : c = 0 := by
      have h1 : inner ℝ w (unitOutwardNormal hx) =
          inner ℝ v (unitOutwardNormal hx) - c * ‖unitOutwardNormal hx‖ ^ 2 := by
        dsimp only [w]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [hw_orth, horth, norm_unitOutwardNormal] at h1
      linarith
    exact (div_eq_zero_iff.mp hc0).resolve_right hν0_neg.ne
  · intro hv0
    let u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx :=
      TauCeti.euclideanHalfSpaceBoundaryProj n (toHalfSpaceModel v)
    have hvu : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) bx u = v := by
      rw [hmf u]
      exact TauCeti.euclideanHalfSpaceBoundaryParam_proj
        (TauCeti.mem_euclideanHalfSpaceBoundary.mpr hv0)
    rw [real_inner_comm, ← hvu]
    exact inner_unitOutwardNormal_boundaryTangent hx u

/-- Helper: if `mfderiv` of `g ∘ Subtype.val` on `∂M` vanishes at `x ∈ ∂M`, then `dg_x(v) = 0`
for every tangential vector `v`. -/
private lemma mvfderiv_eq_zero_of_mfderiv_comp_boundary_eq_zero [IsManifold (𝓡∂ (n + 1)) 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    {g : M → ℝ} {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (hg : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) g x)
    (hmf0 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ)
      (g ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) ⟨x, hx⟩ = 0)
    {v : TangentSpace (𝓡∂ (n + 1)) x} (hv : inner ℝ v (unitOutwardNormal hx) = 0) :
    mvfderiv (𝓡∂ (n + 1)) g x v = 0 := by
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 ((𝓡∂ (n + 1)).boundary M) :=
    TauCeti.isManifold_boundary M
  let bx : (𝓡∂ (n + 1)).boundary M := ⟨x, hx⟩
  have hinc_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) bx :=
    ((TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := 1) M).contMDiff
      |>.mdifferentiable one_ne_zero) bx
  have hv0 : toHalfSpaceModel v 0 = 0 :=
    (inner_unitOutwardNormal_eq_zero_iff_apply_zero hx v).mp hv
  let u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx :=
    TauCeti.euclideanHalfSpaceBoundaryProj n (toHalfSpaceModel v)
  have hvu : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) bx u = v := by
    rw [TauCeti.mfderiv_subtypeVal_boundary (M := M) bx]
    exact TauCeti.euclideanHalfSpaceBoundaryParam_proj
      (TauCeti.mem_euclideanHalfSpaceBoundary.mpr hv0)
  have happ := congrArg (fun L ↦ L u) (mfderiv_comp bx hg hinc_md)
  rw [hmf0, zero_apply, ContinuousLinearMap.comp_apply, hvu] at happ
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, ← happ, map_zero]

/-- At a boundary point `x ∈ ∂M`, a differentiable function that vanishes on `∂M` in a
neighborhood of `x` has zero directional derivative along every tangential vector. -/
private lemma mvfderiv_eq_zero_of_eventually_boundary_eq_zero [IsManifold (𝓡∂ (n + 1)) 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    {g : M → ℝ} {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (hg : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) g x)
    (hbd : ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ (n + 1)).boundary M → g y = 0)
    {v : TangentSpace (𝓡∂ (n + 1)) x} (hv : inner ℝ v (unitOutwardNormal hx) = 0) :
    mvfderiv (𝓡∂ (n + 1)) g x v = 0 := by
  let bx : (𝓡∂ (n + 1)).boundary M := ⟨x, hx⟩
  have hzero : (g ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) =ᶠ[𝓝 bx]
      fun _ : (𝓡∂ (n + 1)).boundary M ↦ (0 : ℝ) := by
    filter_upwards [(continuous_subtypeVal :
      Continuous (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)).continuousAt.eventually hbd]
      with y hy
    exact hy y.property
  have hmf0 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ)
      (g ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) bx = 0 := by
    rw [hzero.mfderiv_eq]
    exact mfderiv_const (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I' := 𝓘(ℝ))
      (M := (𝓡∂ (n + 1)).boundary M) (M' := ℝ) (x := bx) (c := (0 : ℝ))
  exact mvfderiv_eq_zero_of_mfderiv_comp_boundary_eq_zero hx hg hmf0 hv

variable [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The **canonical boundary second fundamental form** at a boundary point `x ∈ ∂M` of a `C²`
Riemannian `(n + 1)`-manifold with boundary modeled on `𝓡∂ (n + 1)`.

For tangent vectors `v, w ∈ T_x M`, let `vᵀ = v - ⟪v, ν⟫ ν` and `wᵀ = w - ⟪w, ν⟫ ν` be their
orthogonal projections onto `T_x(∂M)` along the canonical unit outward normal `ν`. We define
`II(v, w) = -⟪∇_{vᵀ} Wᵀ, ν⟫` where `Wᵀ` is the coordinate-constant local extension of `wᵀ` in the
preferred chart at `x`. By `boundarySecondFundamentalForm_eq_neg_inner_of_tangent` and
`boundarySecondFundamentalForm_eq_inner_normal_deriv`, on tangential vectors this equals
`-⟪∇_v Y, ν⟫ = ⟪∇_v N, w⟫` for any local differentiable tangential extension `Y` of `w` and any
local differentiable extension `N` of `unitOutwardNormal`. In this sign convention, a convex
boundary (such as a Euclidean ball) has `II(v, v) ≥ 0`. -/
def boundarySecondFundamentalForm {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (v w : TangentSpace (𝓡∂ (n + 1)) x) : ℝ :=
  let ν := unitOutwardNormal hx
  let vT := v - inner ℝ v ν • ν
  let wT := w - inner ℝ w ν • ν;
  -inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M
    (FiberBundle.extend (EuclideanSpace ℝ (Fin (n + 1))) wT) x vT) ν

theorem boundarySecondFundamentalForm_def {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    boundarySecondFundamentalForm hx v w =
      let ν := unitOutwardNormal hx
      let vT := v - inner ℝ v ν • ν
      let wT := w - inner ℝ w ν • ν;
      -inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M
        (FiberBundle.extend (EuclideanSpace ℝ (Fin (n + 1))) wT) x vT) ν := by
  rw [boundarySecondFundamentalForm]

/-- For tangential vectors `v, w` (`⟪v, ν⟫ = 0` and `⟪w, ν⟫ = 0`), the boundary second fundamental
form evaluates directly on `v` and `w` without projection. -/
theorem boundarySecondFundamentalForm_of_tangent {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    {v w : TangentSpace (𝓡∂ (n + 1)) x}
    (hv : inner ℝ v (unitOutwardNormal hx) = 0)
    (hw : inner ℝ w (unitOutwardNormal hx) = 0) :
    boundarySecondFundamentalForm hx v w =
      -inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M
        (FiberBundle.extend (EuclideanSpace ℝ (Fin (n + 1))) w) x v) (unitOutwardNormal hx) := by
  simp [boundarySecondFundamentalForm, hv, hw]

@[simp]
theorem boundarySecondFundamentalForm_unitOutwardNormal_left {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary M) (w : TangentSpace (𝓡∂ (n + 1)) x) :
    boundarySecondFundamentalForm hx (unitOutwardNormal hx) w = 0 := by
  simp [boundarySecondFundamentalForm]

@[simp]
theorem boundarySecondFundamentalForm_zero_left {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (w : TangentSpace (𝓡∂ (n + 1)) x) :
    boundarySecondFundamentalForm hx 0 w = 0 := by
  simp [boundarySecondFundamentalForm]

theorem boundarySecondFundamentalForm_add_left {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (v₁ v₂ w : TangentSpace (𝓡∂ (n + 1)) x) :
    boundarySecondFundamentalForm hx (v₁ + v₂) w =
      boundarySecondFundamentalForm hx v₁ w + boundarySecondFundamentalForm hx v₂ w := by
  simp only [boundarySecondFundamentalForm]
  have hadd : (v₁ + v₂) - inner ℝ (v₁ + v₂) (unitOutwardNormal hx) • unitOutwardNormal hx =
      (v₁ - inner ℝ v₁ (unitOutwardNormal hx) • unitOutwardNormal hx) +
        (v₂ - inner ℝ v₂ (unitOutwardNormal hx) • unitOutwardNormal hx) := by
    rw [inner_add_left, add_smul]
    abel
  rw [hadd, map_add, inner_add_left, neg_add]

theorem boundarySecondFundamentalForm_smul_left {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (c : ℝ) (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    boundarySecondFundamentalForm hx (c • v) w = c * boundarySecondFundamentalForm hx v w := by
  simp only [boundarySecondFundamentalForm]
  have hsmul : c • v - inner ℝ (c • v) (unitOutwardNormal hx) • unitOutwardNormal hx =
      c • (v - inner ℝ v (unitOutwardNormal hx) • unitOutwardNormal hx) := by
    rw [real_inner_smul_left, smul_sub, smul_smul]
  rw [hsmul, map_smul, real_inner_smul_left, mul_neg]

/-- **Symmetry of the boundary second fundamental form.** Follows from torsion-freeness of the
Levi–Civita connection (symmetry of the Christoffel map in the preferred chart at `x`). -/
theorem boundarySecondFundamentalForm_symm {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    boundarySecondFundamentalForm hx v w = boundarySecondFundamentalForm hx w v := by
  have : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡∂ (n + 1)) 2 M)
  have hmin : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp
  have : IsManifold (𝓡∂ (n + 1)) (minSmoothness ℝ 2) M := IsManifold.of_le (n := 2) hmin
  have : ContMDiffVectorBundle 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1)) : M → Type _) (𝓡∂ (n + 1)) :=
    TangentBundle.contMDiffVectorBundle
  simp only [boundarySecondFundamentalForm]
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have ht := (isTorsionFree_iff_torsion_eq_zero _).2
    (torsion_leviCivitaConnection_eq_zero (𝓡∂ (n + 1)) (M := M))
  rw [covariantDerivative_extend_eq_christoffelMap b,
    covariantDerivative_extend_eq_christoffelMap b]
  exact congrArg (fun z ↦ -inner ℝ z (unitOutwardNormal hx))
    (christoffelMap_comm ht b x (mem_extChartAt_source x)
      (toHalfSpaceModel _) (toHalfSpaceModel _))

@[simp]
theorem boundarySecondFundamentalForm_unitOutwardNormal_right {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary M) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    boundarySecondFundamentalForm hx v (unitOutwardNormal hx) = 0 :=
  (boundarySecondFundamentalForm_symm hx v _).trans
    (boundarySecondFundamentalForm_unitOutwardNormal_left hx v)

@[simp]
theorem boundarySecondFundamentalForm_zero_right {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (v : TangentSpace (𝓡∂ (n + 1)) x) :
    boundarySecondFundamentalForm hx v 0 = 0 :=
  (boundarySecondFundamentalForm_symm hx v 0).trans (boundarySecondFundamentalForm_zero_left hx v)

theorem boundarySecondFundamentalForm_add_right {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (v w₁ w₂ : TangentSpace (𝓡∂ (n + 1)) x) :
    boundarySecondFundamentalForm hx v (w₁ + w₂) =
      boundarySecondFundamentalForm hx v w₁ + boundarySecondFundamentalForm hx v w₂ := by
  rw [boundarySecondFundamentalForm_symm, boundarySecondFundamentalForm_add_left,
    boundarySecondFundamentalForm_symm hx v w₁, boundarySecondFundamentalForm_symm hx v w₂]

theorem boundarySecondFundamentalForm_smul_right {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (c : ℝ) (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    boundarySecondFundamentalForm hx v (c • w) = c * boundarySecondFundamentalForm hx v w := by
  rw [boundarySecondFundamentalForm_symm, boundarySecondFundamentalForm_smul_left,
    boundarySecondFundamentalForm_symm]

omit [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- Helper: in the canonical tangent trivialization at `x`, any vector `u : TangentSpace x`
extended by `FiberBundle.extend` reads back as `u` at every point `y` of the base set. -/
private lemma continuousLinearMapAt_extend_eq {x y : M}
    (hy : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) x).baseSet)
    (u : TangentSpace (𝓡∂ (n + 1)) x) :
    (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) x).continuousLinearMapAt ℝ y
        (FiberBundle.extend (EuclideanSpace ℝ (Fin (n + 1))) u y) =
      toHalfSpaceModel u := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let t := trivializationAt E (TangentSpace (𝓡∂ (n + 1))) x
  have h1 : FiberBundle.extend E u y = t.symmL ℝ y (toHalfSpaceModel u) := by
    rw [extend_eq_trivializationAt_symm, t.symmL_apply hy]
  rw [h1]
  exact t.continuousLinearMapAt_symmL hy (toHalfSpaceModel u)

omit [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- Helper: in the canonical tangent trivialization at `x`, `t.continuousLinearMapAt ℝ y` is the
tangent coordinate change from `y` to `x`. -/
private lemma continuousLinearMapAt_eq_tangentCoordChange {x y : M}
    (hy : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) x).baseSet)
    (u : TangentSpace (𝓡∂ (n + 1)) y) :
    (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) x).continuousLinearMapAt ℝ y u =
      tangentCoordChange (𝓡∂ (n + 1)) y x y u := by
  rw [(trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
    (TangentSpace (𝓡∂ (n + 1))) x).continuousLinearMapAt_apply_of_mem ℝ hy]
  simp [TangentBundle.trivializationAt_apply, modelWithCornersEuclideanHalfSpace_toFun]

/-- **Extension independence of the boundary second fundamental form.** If `Y` is any vector field
differentiable at `x ∈ ∂M` that is tangent to `∂M` in a neighborhood of `x`, and `v ∈ T_x M` is
tangent to `∂M`, then `-⟪∇_v Y, ν⟫ = II(v, Y(x))`. -/
theorem boundarySecondFundamentalForm_eq_neg_inner_of_tangent {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    {Y : (y : M) → TangentSpace (𝓡∂ (n + 1)) y} (hY : MDiffAt (T% Y) x)
    (hY_tan : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ (𝓡∂ (n + 1)).boundary M,
      inner ℝ (Y y) (unitOutwardNormal hy) = 0)
    {v : TangentSpace (𝓡∂ (n + 1)) x} (hv : inner ℝ v (unitOutwardNormal hx) = 0) :
    boundarySecondFundamentalForm hx v (Y x) =
      -inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M Y x v) (unitOutwardNormal hx) := by
  have : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡∂ (n + 1)) 2 M)
  have hYx_tan : inner ℝ (Y x) (unitOutwardNormal hx) = 0 := hY_tan.self_of_nhds hx
  rw [boundarySecondFundamentalForm_of_tangent hx hv hYx_tan]
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let W : (y : M) → TangentSpace (𝓡∂ (n + 1)) y := FiberBundle.extend E (Y x)
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend (𝓡∂ (n + 1)) E (Y x)
  let Z : (y : M) → TangentSpace (𝓡∂ (n + 1)) y := Y - W
  have hZ : MDiffAt (T% Z) x := by
    simpa [Z, sub_eq_add_neg] using
      mdifferentiableAt_add_section hY (mdifferentiableAt_neg_section hW)
  have hZx : Z x = 0 := by simp [Z, W]
  have hsub : leviCivitaConnection (𝓡∂ (n + 1)) M Y x v -
      leviCivitaConnection (𝓡∂ (n + 1)) M W x v =
      leviCivitaConnection (𝓡∂ (n + 1)) M Z x v := by
    have h1 := (leviCivitaConnection (𝓡∂ (n + 1)) M).isCovariantDerivativeOnUniv.sub hY hW
    exact (congrArg (fun L ↦ L v) h1).symm
  -- Express `∇_v Z` in the preferred chart frame at `x`; since `Z x = 0`, the Christoffel terms
  -- drop out and the zeroth coordinate of `∇_v Z` is `d(c₀)_x(v)`.
  have : ContMDiffVectorBundle 1 E (TangentSpace (𝓡∂ (n + 1)) : M → Type _) (𝓡∂ (n + 1)) :=
    TangentBundle.contMDiffVectorBundle
  let t := trivializationAt E (TangentSpace (𝓡∂ (n + 1))) x
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have hx_base : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have ht_nhds : t.baseSet ∈ 𝓝 x := t.open_baseSet.mem_nhds hx_base
  have hcovZ := covariantDerivative_eq_frameCovariantDerivative_add_sum (I := 𝓡∂ (n + 1)) b
    ((leviCivitaConnection (𝓡∂ (n + 1)) M).isCovariantDerivativeOn (s := t.baseSet)) hx_base hZ
  have hcovZv : leviCivitaConnection (𝓡∂ (n + 1)) M Z x v =
      ∑ i : Fin (n + 1),
        mvfderiv (𝓡∂ (n + 1)) (LinearMap.piApply (t.localFrameCoeff (𝓡∂ (n + 1)) b i) Z) x v •
          t.localFrame b i x := by
    have happ := congrArg (fun L ↦ L v) hcovZ
    simp only [hZx, map_zero, zero_smul, Finset.sum_const_zero, add_zero,
      frameCovariantDerivative_apply] at happ
    exact happ
  have hframe_self : ∀ i : Fin (n + 1), t.localFrame b i x = b i := fun i ↦ by
    rw [← symmL_basis_eq_localFrame b i, t.symmL_apply hx_base]
    exact TangentBundle.trivializationAt_symm_apply_self x (b i)
  have hZ0_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ)
      (LinearMap.piApply (t.localFrameCoeff (𝓡∂ (n + 1)) b 0) Z) x :=
    mdifferentiableAt_localFrameCoeff b hx_base hZ 0
  have hZ0_bd : ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ (n + 1)).boundary M →
      LinearMap.piApply (t.localFrameCoeff (𝓡∂ (n + 1)) b 0) Z y = 0 := by
    filter_upwards [ht_nhds, hY_tan] with y hy hYt hy_bd
    have hy_src : y ∈ (extChartAt (𝓡∂ (n + 1)) x).source := by simpa [t] using hy
    rw [LinearMap.piApply_apply_apply, t.localFrameCoeff_eq_coeff (b := b) (s := Z) hy,
      ← t.continuousLinearMapAt_apply_of_mem ℝ hy]
    have ht_eq : t.continuousLinearMapAt ℝ y (Z y) =
        tangentCoordChange (𝓡∂ (n + 1)) y x y (Y y) - toHalfSpaceModel (Y x) := by
      change t.continuousLinearMapAt ℝ y (Y y - W y) = _
      rw [map_sub, continuousLinearMapAt_eq_tangentCoordChange hy (Y y),
        continuousLinearMapAt_extend_eq hy (Y x)]
    rw [ht_eq]
    change (tangentCoordChange (𝓡∂ (n + 1)) y x y (Y y) - toHalfSpaceModel (Y x)) 0 = 0
    rw [PiLp.sub_apply]
    obtain ⟨a, -, ha⟩ := TauCeti.tangentCoordChange_normal_pos hy_bd
      (mem_extChartAt_source y) hy_src
    have hYy0 : toHalfSpaceModel (Y y) 0 = 0 :=
      (inner_unitOutwardNormal_eq_zero_iff_apply_zero hy_bd (Y y)).mp (hYt hy_bd)
    have hYx0 : toHalfSpaceModel (Y x) 0 = 0 :=
      (inner_unitOutwardNormal_eq_zero_iff_apply_zero hx (Y x)).mp hYx_tan
    have ha' := ha (toHalfSpaceModel (Y y))
    change (tangentCoordChange (𝓡∂ (n + 1)) y x y (toHalfSpaceModel (Y y))) 0 -
      (toHalfSpaceModel (Y x)) 0 = 0
    rw [ha', hYy0, mul_zero, hYx0, sub_zero]
  have hderiv0 :
      mvfderiv (𝓡∂ (n + 1)) (LinearMap.piApply (t.localFrameCoeff (𝓡∂ (n + 1)) b 0) Z) x v = 0 :=
    mvfderiv_eq_zero_of_eventually_boundary_eq_zero hx hZ0_md hZ0_bd hv
  have hcovZ0 : toHalfSpaceModel (leviCivitaConnection (𝓡∂ (n + 1)) M Z x v) 0 = 0 := by
    rw [hcovZv]
    simp only [hframe_self]
    have hsum : (∑ i : Fin (n + 1),
        mvfderiv (𝓡∂ (n + 1)) (LinearMap.piApply (t.localFrameCoeff (𝓡∂ (n + 1)) b i) Z) x v •
          (b i : E)) 0 =
        mvfderiv (𝓡∂ (n + 1)) (LinearMap.piApply (t.localFrameCoeff (𝓡∂ (n + 1)) b 0) Z) x v := by
      have hcoord : ∀ i : Fin (n + 1), (b i : E) 0 = if i = 0 then 1 else 0 := fun i ↦ by
        simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        hcoord, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change (∑ i : Fin (n + 1),
        mvfderiv (𝓡∂ (n + 1)) (LinearMap.piApply (t.localFrameCoeff (𝓡∂ (n + 1)) b i) Z) x v •
          (b i : E)) 0 = 0
    rw [hsum, hderiv0]
  have hcovZ_orth :
      inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M Z x v) (unitOutwardNormal hx) = 0 :=
    (inner_unitOutwardNormal_eq_zero_iff_apply_zero hx _).mpr hcovZ0
  have hdiff : inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M Y x v) (unitOutwardNormal hx) -
      inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M W x v) (unitOutwardNormal hx) = 0 := by
    rw [← inner_sub_left, hsub, hcovZ_orth]
  linarith

/-- **Weingarten identity** for the boundary second fundamental form: if `N` is any local
differentiable extension of `unitOutwardNormal` near `x ∈ ∂M`, then for all tangential vectors
`v, w`, `II(v, w) = ⟪∇_v N, w⟫`. -/
theorem boundarySecondFundamentalForm_eq_inner_normal_deriv {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    {N : (y : M) → TangentSpace (𝓡∂ (n + 1)) y} (hN : MDiffAt (T% N) x)
    (hN_bd : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ (𝓡∂ (n + 1)).boundary M, N y = unitOutwardNormal hy)
    {v w : TangentSpace (𝓡∂ (n + 1)) x}
    (hv : inner ℝ v (unitOutwardNormal hx) = 0)
    (hw : inner ℝ w (unitOutwardNormal hx) = 0) :
    boundarySecondFundamentalForm hx v w =
      inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M N x v) w := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let W : (y : M) → TangentSpace (𝓡∂ (n + 1)) y := FiberBundle.extend E w
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend (𝓡∂ (n + 1)) E w
  have hNx : N x = unitOutwardNormal hx := hN_bd.self_of_nhds hx
  have hinner_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ)
      (fun y ↦ inner ℝ (W y) (N y)) x :=
    MDifferentiableAt.inner_bundle (IB := 𝓡∂ (n + 1)) (F := E)
      (E := fun y : M ↦ TangentSpace (𝓡∂ (n + 1)) y) (b := id) hW hN
  have hinner_bd : ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ (n + 1)).boundary M → inner ℝ (W y) (N y) = 0 := by
    let t := trivializationAt E (TangentSpace (𝓡∂ (n + 1))) x
    filter_upwards [t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x),
      hN_bd] with y hy hNy hy_bd
    rw [hNy hy_bd, inner_unitOutwardNormal_eq_zero_iff_apply_zero hy_bd]
    have hy_src : y ∈ (extChartAt (𝓡∂ (n + 1)) x).source := by simpa [t] using hy
    obtain ⟨a, ha_pos, ha⟩ := TauCeti.tangentCoordChange_normal_pos hy_bd
      (mem_extChartAt_source y) hy_src
    have htriv : tangentCoordChange (𝓡∂ (n + 1)) y x y (W y) = toHalfSpaceModel w := by
      rw [← continuousLinearMapAt_eq_tangentCoordChange hy (W y),
        continuousLinearMapAt_extend_eq hy w]
    have h0 : a * toHalfSpaceModel (W y) 0 = toHalfSpaceModel w 0 := by
      have h := ha (toHalfSpaceModel (W y))
      rw [htriv] at h
      exact h.symm
    have hw0 : toHalfSpaceModel w 0 = 0 :=
      (inner_unitOutwardNormal_eq_zero_iff_apply_zero hx w).mp hw
    rw [hw0] at h0
    exact (mul_eq_zero.mp h0).resolve_left ha_pos.ne'
  have hmv0 : mvfderiv (𝓡∂ (n + 1)) (fun y ↦ inner ℝ (W y) (N y)) x v = 0 :=
    mvfderiv_eq_zero_of_eventually_boundary_eq_zero hx hinner_md hinner_bd hv
  have hmetric := (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))).mvfderiv_inner_eq
    (FiberBundle.extend E v) hW hN
  simp only [FiberBundle.extend_apply_self, hNx] at hmetric
  have hW0 : W x = w := FiberBundle.extend_apply_self E w
  rw [hW0] at hmetric
  rw [boundarySecondFundamentalForm_of_tangent hx hv hw]
  linarith [real_inner_comm w (leviCivitaConnection (𝓡∂ (n + 1)) M N x v)]

/-- **Neumann boundary Hessian identity (tangential direction).** If `u` is `C²` at a boundary
point `x ∈ ∂M` and satisfies the homogeneous Neumann boundary condition `⟪∇u, ν⟫ = 0` on `∂M` in a
neighborhood of `x`, then for every tangential vector `v ∈ T_x(∂M)`,
`Hess u(v, ν) = -II(v, ∇u(x))`. -/
theorem hessian_tangent_unitOutwardNormal_eq_neg_boundarySecondFundamentalForm
    {u : M → ℝ} {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (hu : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u x)
    (hneumann : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ (𝓡∂ (n + 1)).boundary M,
      inner ℝ (mgradient (𝓡∂ (n + 1)) u y) (unitOutwardNormal hy) = 0)
    {v : TangentSpace (𝓡∂ (n + 1)) x} (hv : inner ℝ v (unitOutwardNormal hx) = 0) :
    hessian (𝓡∂ (n + 1)) u x v (unitOutwardNormal hx) =
      -boundarySecondFundamentalForm hx v (mgradient (𝓡∂ (n + 1)) u x) := by
  have : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡∂ (n + 1)) 2 M)
  have hgrad_md : MDiffAt (T% (mgradient (𝓡∂ (n + 1)) u)) x :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hu)).mdifferentiableAt
      one_ne_zero
  rw [(𝓡∂ (n + 1)).hessian_eq_inner_leviCivitaConnection_mgradient,
    boundarySecondFundamentalForm_eq_neg_inner_of_tangent hx hgrad_md hneumann hv, neg_neg]

/-- **Neumann boundary Hessian identity along the gradient**: if `u` is `C²` at `x ∈ ∂M` and
satisfies the homogeneous Neumann boundary condition `⟪∇u, ν⟫ = 0` on `∂M` near `x`, then
`Hess u(∇u, ν) = -II(∇u, ∇u)`. -/
theorem hessian_mgradient_unitOutwardNormal_eq_neg_boundarySecondFundamentalForm
    {u : M → ℝ} {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (hu : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u x)
    (hneumann : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ (𝓡∂ (n + 1)).boundary M,
      inner ℝ (mgradient (𝓡∂ (n + 1)) u y) (unitOutwardNormal hy) = 0) :
    hessian (𝓡∂ (n + 1)) u x (mgradient (𝓡∂ (n + 1)) u x) (unitOutwardNormal hx) =
      -boundarySecondFundamentalForm hx
        (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) u x) :=
  hessian_tangent_unitOutwardNormal_eq_neg_boundarySecondFundamentalForm hx hu hneumann
    (hneumann.self_of_nhds hx)

variable (n M) in
/-- A `C²` Riemannian `(n + 1)`-manifold with boundary modeled on `𝓡∂ (n + 1)` has **convex
boundary** if its canonical boundary second fundamental form is positive semidefinite at every
boundary point: `II_x(v, v) ≥ 0` for all `x ∈ ∂M` and `v ∈ T_x M`. -/
def IsConvexBoundary : Prop :=
  ∀ (x : M) (hx : x ∈ (𝓡∂ (n + 1)).boundary M) (v : TangentSpace (𝓡∂ (n + 1)) x),
    0 ≤ boundarySecondFundamentalForm hx v v

@[simp, grind =]
theorem isConvexBoundary_iff :
    IsConvexBoundary n M ↔
      ∀ (x : M) (hx : x ∈ (𝓡∂ (n + 1)).boundary M) (v : TangentSpace (𝓡∂ (n + 1)) x),
        0 ≤ boundarySecondFundamentalForm hx v v :=
  Iff.rfl

end BoundarySecondFundamentalForm

/-! ### Flat half-space witness for `IsConvexBoundary` -/

section EuclideanHalfSpaceWitness

private lemma writtenInExtChartAt_halfSpace_eventuallyEq (n : ℕ) (x : EuclideanHalfSpace (n + 1)) :
    writtenInExtChartAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) x
        (fun y : EuclideanHalfSpace (n + 1) ↦ (𝓡∂ (n + 1)) y) =ᶠ[
          𝓝[range (𝓡∂ (n + 1))] (extChartAt (𝓡∂ (n + 1)) x x)] id := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hright : (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).symm z) = z := (𝓡∂ (n + 1)).right_inv hz
  simpa [writtenInExtChartAt, extChartAt] using hright

private lemma mfderiv_halfSpace_eq_id (n : ℕ) (x : EuclideanHalfSpace (n + 1)) :
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (fun y : EuclideanHalfSpace (n + 1) ↦ (𝓡∂ (n + 1)) y) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
  have heq := writtenInExtChartAt_halfSpace_eventuallyEq n x
  exact HasMFDerivAt.mfderiv ⟨(𝓡∂ (n + 1)).continuous.continuousAt,
    (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq heq
      (heq.self_of_nhdsWithin (extChartAt_target_subset_range x (mem_extChartAt_target x)))⟩

/-- The standard flat Euclidean Riemannian metric on `EuclideanHalfSpace (n + 1)`, defined as the
pullback of the Euclidean inner product along `𝓡∂ (n + 1)`. -/
def euclideanHalfSpaceRiemannianMetric (n : ℕ) :
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ω (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : EuclideanHalfSpace (n + 1) ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin (n + 1)))).pullback
    (fun x : EuclideanHalfSpace (n + 1) ↦ (𝓡∂ (n + 1)) x)
    (fun x ↦ by
      rw [contMDiffAt_iff]
      have heq := writtenInExtChartAt_halfSpace_eventuallyEq n x
      exact ⟨(𝓡∂ (n + 1)).continuous.continuousAt,
        contDiffWithinAt_id.congr_of_eventuallyEq heq
          (heq.self_of_nhdsWithin (extChartAt_target_subset_range x (mem_extChartAt_target x)))⟩)
    (fun x ↦ by rw [mfderiv_halfSpace_eq_id]; exact Function.injective_id)

/-- On the flat Euclidean half-space `WithMetric (euclideanHalfSpaceRiemannianMetric n)`, the
boundary second fundamental form vanishes identically. -/
theorem boundarySecondFundamentalForm_euclideanHalfSpace (n : ℕ)
    {x : WithMetric (euclideanHalfSpaceRiemannianMetric n)}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (WithMetric (euclideanHalfSpaceRiemannianMetric n)))
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    boundarySecondFundamentalForm hx v w = 0 := by
  let M := WithMetric (euclideanHalfSpaceRiemannianMetric n)
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let t := trivializationAt E (TangentSpace (𝓡∂ (n + 1))) x
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have hx_base : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡∂ (n + 1)) 2 M)
  have : ContMDiffVectorBundle 1 E (TangentSpace (𝓡∂ (n + 1)) : M → Type _) (𝓡∂ (n + 1)) :=
    TangentBundle.contMDiffVectorBundle
  -- Every point lies in the single global chart of `M`, so the coordinate frame has constant
  -- Euclidean inner products and pairwise zero Lie brackets, hence zero Christoffel symbols.
  have hmem_all : ∀ y : M, y ∈ t.baseSet := fun y ↦ by
    change y ∈ (chartAt (EuclideanHalfSpace (n + 1)) x).source
    rw [WithMetric.mem_chartAt_source_iff]; trivial
  have hframe_eq : ∀ (i : Fin (n + 1)) (y : M), t.localFrame b i y = b i := fun i y ↦ by
    rw [← symmL_basis_eq_localFrame b i]
    change (t.symmL ℝ y) (b i) = b i
    have hinv : t.continuousLinearMapAt ℝ y (t.symmL ℝ y (b i)) = b i :=
      t.continuousLinearMapAt_symmL (hmem_all y) (b i)
    have htriv : t.continuousLinearMapAt ℝ y = ContinuousLinearMap.id ℝ E := by
      ext u
      rw [continuousLinearMapAt_eq_tangentCoordChange (hmem_all y) u]
      have hcoord : tangentCoordChange (𝓡∂ (n + 1)) y x y = ContinuousLinearMap.id ℝ E := by
        rw [tangentCoordChange_def]
        have heq : (extChartAt (𝓡∂ (n + 1)) x ∘ (extChartAt (𝓡∂ (n + 1)) y).symm) =ᶠ[
            𝓝[range (𝓡∂ (n + 1))] (extChartAt (𝓡∂ (n + 1)) y y)] id := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hright : (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).symm z) = z := (𝓡∂ (n + 1)).right_inv hz
          rw [Function.comp_apply, WithMetric.extChartAt_symm_apply, WithMetric.extChartAt_apply,
            WithMetric.ofWithMetric_toWithMetric]
          simpa [extChartAt] using hright
        exact ((hasFDerivWithinAt_id _ _).congr_of_eventuallyEq heq
          (heq.self_of_nhdsWithin (extChartAt_target_subset_range y
            (mem_extChartAt_target y)))).fderivWithin
            ((𝓡∂ (n + 1)).uniqueDiffOn _ (extChartAt_target_subset_range y
              (mem_extChartAt_target y)))
      rw [hcoord]; rfl
    have htriv_apply : t.continuousLinearMapAt ℝ y (t.symmL ℝ y (b i)) = t.symmL ℝ y (b i) := by
      rw [htriv]; rfl
    exact htriv_apply.symm.trans hinv
  have hframe_inner : ∀ (i j : Fin (n + 1)),
      (fun y : M ↦ inner ℝ (t.localFrame b i y) (t.localFrame b j y)) =
        fun _ ↦ inner ℝ (b i : E) (b j : E) := fun i j ↦ by
    ext y
    rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_apply]
    refine (ContMDiffRiemannianMetric.pullback_inner _ _ _ _ y.ofWithMetric
      (t.localFrame b i y) (t.localFrame b j y)).trans ?_
    rw [mfderiv_halfSpace_eq_id]
    simp only [hframe_eq i y, hframe_eq j y, riemannianMetricVectorSpace]
    rfl
  have hcov_frame_zero : ∀ i j : Fin (n + 1),
      leviCivitaConnection (𝓡∂ (n + 1)) M (t.localFrame b j) x (t.localFrame b i x) = 0 := by
    intro i j
    apply ext_inner_right ℝ
    intro u
    rw [inner_zero_left]
    have hframe_md : ∀ l : Fin (n + 1),
        MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent (T% (t.localFrame b l)) x := fun l ↦
      (contMDiffAt_localFrame_of_mem 1 t b l hx_base).mdifferentiableAt one_ne_zero
    have hbasis : ∀ k : Fin (n + 1),
        inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M (t.localFrame b j) x (t.localFrame b i x))
          (t.localFrame b k x) = 0 := fun k ↦ by
      have hkos := two_inner_leviCivitaConnection_eq_koszul (I := 𝓡∂ (n + 1)) (M := M)
        (hframe_md i) (hframe_md j) (hframe_md k)
      have hbr : ∀ p q : Fin (n + 1),
          VectorField.mlieBracket (𝓡∂ (n + 1)) (t.localFrame b p) (t.localFrame b q) x = 0 :=
        fun p q ↦ mlieBracket_localFrame_trivializationAt b x (mem_extChartAt_source x) p q
      simp only [koszul_apply, hframe_inner, mvfderiv_const, zero_apply, hbr,
        inner_zero_left] at hkos
      linarith
    have hu_eq : u = ∑ k : Fin (n + 1), b.repr (toHalfSpaceModel u) k • t.localFrame b k x :=
      (b.sum_repr (toHalfSpaceModel u)).symm.trans
        (Finset.sum_congr rfl fun k _ ↦ by rw [hframe_eq k x]; rfl)
    rw [hu_eq, inner_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [real_inner_smul_right, hbasis k, mul_zero]
  -- Since `∇_{e_i} e_j = 0`, the Christoffel map vanishes identically, so `∇_{vT} (extend wT) = 0`.
  have hchris_zero : ∀ (u₁ u₂ : TangentSpace (𝓡∂ (n + 1)) x),
      leviCivitaConnection (𝓡∂ (n + 1)) M (FiberBundle.extend E u₂) x u₁ = 0 := by
    intro u₁ u₂
    rw [covariantDerivative_extend_eq_christoffelMap b]
    have hsym_zero : ∀ i j k : Fin (n + 1),
        christoffelSymbol (𝓡∂ (n + 1)) b t (leviCivitaConnection (𝓡∂ (n + 1)) M) i j k x = 0 :=
      fun i j k ↦ by rw [christoffelSymbol_apply, hcov_frame_zero i j, map_zero]
    have hmap_zero : christoffelMap b
        ((leviCivitaConnection (𝓡∂ (n + 1)) M).isCovariantDerivativeOn (s := t.baseSet)) x = 0 := by
      refine ContinuousLinearMap.coe_injective (b.ext fun j ↦ ?_)
      simp only [ContinuousLinearMap.coe_coe, zero_apply]
      refine ContinuousLinearMap.coe_injective (b.ext fun i ↦ ?_)
      simp only [ContinuousLinearMap.coe_coe, zero_apply]
      rw [christoffelMap_apply_basis b _ hx_base i j]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hsym_zero i j k, zero_smul]
    rw [hmap_zero]; rfl
  simp only [boundarySecondFundamentalForm]
  rw [hchris_zero, inner_zero_left, neg_zero]

/-- **Nontrivial witness for `IsConvexBoundary`**: the flat `(n + 1)`-dimensional Euclidean
half-space has nonempty boundary and satisfies `IsConvexBoundary`. -/
theorem isConvexBoundary_euclideanHalfSpace (n : ℕ) :
    IsConvexBoundary n (WithMetric (euclideanHalfSpaceRiemannianMetric n)) := fun _ hx v ↦ by
  rw [boundarySecondFundamentalForm_euclideanHalfSpace n hx v v]

/-- The boundary of `WithMetric (euclideanHalfSpaceRiemannianMetric n)` is nonempty (the origin
lies on the boundary). -/
theorem boundary_euclideanHalfSpace_nonempty (n : ℕ) :
    ((𝓡∂ (n + 1)).boundary (WithMetric (euclideanHalfSpaceRiemannianMetric n))).Nonempty := by
  let x₀ : WithMetric (euclideanHalfSpaceRiemannianMetric n) :=
    WithMetric.toWithMetric (euclideanHalfSpaceRiemannianMetric n) 0
  refine ⟨x₀, ?_⟩
  change (𝓡∂ (n + 1)).IsBoundaryPoint x₀
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.isInteriorPoint_iff]
  intro hmem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
  have h0 : extChartAt (𝓡∂ (n + 1)) x₀ x₀ = 0 := by
    simp [x₀, extChartAt, modelWithCornersEuclideanHalfSpace_toFun]; rfl
  have hneg : (-(ε / 2) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) ∈
      (extChartAt (𝓡∂ (n + 1)) x₀).target := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, h0, sub_zero, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (half_pos hε), PiLp.norm_single, norm_one, mul_one]
    linarith
  have hge : 0 ≤ (-(ε / 2) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 := by
    have hr := (extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) x₀) hneg
    rwa [range_modelWithCornersEuclideanHalfSpace] at hr
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one] at hge
  linarith

end EuclideanHalfSpaceWitness

/-! ### 2. Boundary first-derivative test and convex-boundary stationarity -/

section BoundaryStationarity

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- **Tangential first-derivative test at a boundary local maximum.** If `F : M → ℝ` is
differentiable at a boundary point `x ∈ ∂M` and attains a local maximum at `x`, then
`dF_x(v) = 0` for every tangent vector `v` tangent to `∂M`. -/
theorem mvfderiv_eq_zero_of_isLocalMax_of_tangent {F : M → ℝ} {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary M) (hF : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) F x)
    (hmax : IsLocalMax F x) {v : TangentSpace (𝓡∂ (n + 1)) x}
    (hv : inner ℝ v (unitOutwardNormal hx) = 0) :
    mvfderiv (𝓡∂ (n + 1)) F x v = 0 := by
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 ((𝓡∂ (n + 1)).boundary M) :=
    TauCeti.isManifold_boundary M
  let bx : (𝓡∂ (n + 1)).boundary M := ⟨x, hx⟩
  have hinc_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) bx :=
    ((TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := 1) M).contMDiff
      |>.mdifferentiable one_ne_zero) bx
  have hmax_bd : IsLocalMax (F ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) bx :=
    hmax.comp_continuous continuous_subtypeVal.continuousAt
  have hmax_chart : IsLocalMax ((F ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) ∘
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx).symm)
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx bx) := by
    have hm : IsLocalMax (F ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M))
        ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx).symm
          (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx bx)) := by simpa using hmax_bd
    exact hm.comp_continuous (continuousAt_extChartAt_symm bx)
  have hcomp_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ)
      (F ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) bx := hF.comp bx hinc_md
  have hfd0 : fderiv ℝ ((F ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) ∘
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx).symm)
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx bx) = 0 := hmax_chart.fderiv_eq_zero
  have hmf0 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ)
      (F ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) bx = 0 := by
    have hd : DifferentiableAt ℝ ((F ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) ∘
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx).symm)
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx bx) := by
      have h1 := hcomp_md.differentiableWithinAt_writtenInExtChartAt
      rw [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at h1
      simpa [writtenInExtChartAt, extChartAt_model_space_eq_id] using h1
    ext u
    rw [mfderiv_eq_fderiv_comp_mfderiv_extChartAt (mem_extChartAt_source bx) hd]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
      L (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx bx)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx) bx u))) hfd0
  exact mvfderiv_eq_zero_of_mfderiv_comp_boundary_eq_zero hx hF hmf0 hv

/-- **Outward normal first-derivative test at a boundary local maximum.** If `F : M → ℝ` is
differentiable at a boundary point `x ∈ ∂M` and attains a local maximum at `x`, then
`0 ≤ dF_x(ν) = ⟪∇F(x), ν⟫`. -/
theorem mvfderiv_unitOutwardNormal_nonneg_of_isLocalMax {F : M → ℝ} {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary M) (hF : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) F x)
    (hmax : IsLocalMax F x) :
    0 ≤ mvfderiv (𝓡∂ (n + 1)) F x (unitOutwardNormal hx) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let φ := extChartAt (𝓡∂ (n + 1)) x
  let z₀ : E := φ x
  let ν : TangentSpace (𝓡∂ (n + 1)) x := unitOutwardNormal hx
  have hν0_neg : toHalfSpaceModel ν 0 < 0 := by
    have hout := (TauCeti.isOutwardPointing_iff.mp (isOutwardPointing_unitOutwardNormal hx)).2
    rw [mfderiv_extChartAt_self] at hout
    exact hout
  let w : E := -(toHalfSpaceModel ν)
  have hw0_pos : 0 < w 0 := by change 0 < -(toHalfSpaceModel ν 0); linarith
  have hz₀_mem : z₀ ∈ range (𝓡∂ (n + 1)) :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hz₀0 : 0 ≤ z₀ 0 := by rwa [range_modelWithCornersEuclideanHalfSpace] at hz₀_mem
  let c : ℝ → E := fun t ↦ z₀ + t • w
  have hc0 : c 0 = z₀ := by simp [c]
  have hc_maps : MapsTo c (Ici (0 : ℝ)) (range (𝓡∂ (n + 1))) := by
    intro t ht
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ z₀ 0 + t * w 0
    have htw : 0 ≤ t * w 0 := mul_nonneg ht hw0_pos.le
    linarith
  have hc_cont : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
  have hc_tendsto : Tendsto c (𝓝[Ici (0 : ℝ)] 0) (𝓝[range (𝓡∂ (n + 1))] z₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c ?_
      (eventually_nhdsWithin_of_forall hc_maps)
    have h := (hc_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
    rwa [hc0] at h
  have hmax_ray : IsLocalMaxOn ((F ∘ φ.symm) ∘ c) (Ici (0 : ℝ)) 0 := by
    have hcont_symm : ContinuousWithinAt φ.symm (range (𝓡∂ (n + 1))) z₀ :=
      (continuousAt_extChartAt_symm x).continuousWithinAt
    have hF_symm_max : IsLocalMaxOn (F ∘ φ.symm) (range (𝓡∂ (n + 1))) z₀ := by
      have hm : IsLocalMax F (φ.symm z₀) := by
        rwa [show φ.symm z₀ = x from φ.left_inv (mem_extChartAt_source x)]
      exact hcont_symm.eventually hm
    change ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, ((F ∘ φ.symm) ∘ c) t ≤ ((F ∘ φ.symm) ∘ c) 0
    rw [Function.comp_apply, hc0]
    exact hc_tendsto.eventually hF_symm_max
  have hG_diff : DifferentiableWithinAt ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) z₀ := by
    simpa [φ, z₀, writtenInExtChartAt, extChartAt_model_space_eq_id] using
      hF.differentiableWithinAt_writtenInExtChartAt
  have hc_deriv : HasDerivWithinAt c w (Ici (0 : ℝ)) 0 := by
    have h1 : HasDerivAt c w 0 := by
      simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z₀
    exact h1.hasDerivWithinAt
  have hcomp_deriv : HasDerivWithinAt ((F ∘ φ.symm) ∘ c)
      (fderivWithin ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) z₀ w) (Ici (0 : ℝ)) 0 := by
    have hfd := hG_diff.hasFDerivWithinAt
    rw [← hc0] at hfd
    have h1 := hfd.comp_hasDerivWithinAt 0 hc_deriv hc_maps
    rwa [hc0] at h1
  have hnonpos : fderivWithin ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) z₀ w ≤ 0 :=
    hmax_ray.hasDerivWithinAt_Ici_nonpos hcomp_deriv
  have hmv_eq : mvfderiv (𝓡∂ (n + 1)) F x (-ν) =
      fderivWithin ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) z₀ w := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
    simp only [mfderiv, hF]
    rfl
  rw [← hmv_eq, map_neg] at hnonpos
  linarith

/-- **Convex-boundary stationarity**: on a `C²` Riemannian `(n + 1)`-manifold with convex
boundary, if `u` is `C²` at a boundary point `x ∈ ∂M` with `∇u(x) ≠ 0` and satisfies the
homogeneous Neumann boundary condition `⟪∇u, ν⟫ = 0` on `∂M` in a neighborhood of `x`, `1 < p`,
`ψ : ℝ → ℝ` is differentiable at `u x`, and `x` is a local maximum of
`F(y) = ‖∇u(y)‖ ^ p - ψ (u y)`, then `∇F(x) = 0`. -/
theorem mgradient_eq_zero_of_isLocalMax_boundary_of_isConvexBoundary
    [IsManifold (𝓡∂ (n + 1)) 2 M]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    (hconv : IsConvexBoundary n M)
    {p : ℝ} (hp : 1 < p) {u : M → ℝ} {ψ : ℝ → ℝ} {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary M) (hu : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u x)
    (hgrad : mgradient (𝓡∂ (n + 1)) u x ≠ 0)
    (hneumann : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ (𝓡∂ (n + 1)).boundary M,
      inner ℝ (mgradient (𝓡∂ (n + 1)) u y) (unitOutwardNormal hy) = 0)
    (hψ : DifferentiableAt ℝ ψ (u x))
    (hmax : IsLocalMax (fun y ↦ ‖mgradient (𝓡∂ (n + 1)) u y‖ ^ p - ψ (u y)) x) :
    mgradient (𝓡∂ (n + 1)) (fun y ↦ ‖mgradient (𝓡∂ (n + 1)) u y‖ ^ p - ψ (u y)) x = 0 := by
  have : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡∂ (n + 1)) 2 M)
  let F : M → ℝ := fun y ↦ ‖mgradient (𝓡∂ (n + 1)) u y‖ ^ p - ψ (u y)
  let ρ : M → ℝ := fun y ↦ ‖mgradient (𝓡∂ (n + 1)) u y‖ ^ 2
  let g := mgradient (𝓡∂ (n + 1)) u x
  let ν := unitOutwardNormal hx
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hgrad
  have hgn2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos hgn
  have hgrad_md : MDiffAt (T% (mgradient (𝓡∂ (n + 1)) u)) x :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hu)).mdifferentiableAt
      one_ne_zero
  have hρ_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) ρ x := by
    have h1 := MDifferentiableAt.inner_bundle (IB := 𝓡∂ (n + 1))
      (F := EuclideanSpace ℝ (Fin (n + 1)))
      (E := fun y : M ↦ TangentSpace (𝓡∂ (n + 1)) y) (b := id) hgrad_md hgrad_md
    simpa only [ρ, real_inner_self_eq_norm_sq] using h1
  let φ : ℝ → ℝ := fun s ↦ s ^ (p / 2)
  have hφ_hd : HasDerivAt φ ((p / 2) * (ρ x) ^ (p / 2 - 1)) (ρ x) :=
    Real.hasDerivAt_rpow_const (Or.inl hgn2.ne')
  have hpow_eq : (fun y ↦ ‖mgradient (𝓡∂ (n + 1)) u y‖ ^ p) = φ ∘ ρ := by
    ext y
    change ‖mgradient (𝓡∂ (n + 1)) u y‖ ^ p = (‖mgradient (𝓡∂ (n + 1)) u y‖ ^ 2) ^ (p / 2)
    rw [← Real.rpow_natCast ‖mgradient (𝓡∂ (n + 1)) u y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; norm_num; ring
  have hpow_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ)
      (fun y ↦ ‖mgradient (𝓡∂ (n + 1)) u y‖ ^ p) x := by
    rw [hpow_eq]; exact hφ_hd.differentiableAt.comp_mdifferentiableAt hρ_md
  have hψu_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (fun y ↦ ψ (u y)) x :=
    hψ.comp_mdifferentiableAt (hu.mdifferentiableAt (by simp))
  have hF_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) F x := hpow_md.sub hψu_md
  -- Compute `dF_x(ν)`: `-ψ(u)` drops by Neumann BC, leaving `p ‖∇u‖^{p-2} H_u(∇u, ν)`.
  have hmv_ρ_ν : mvfderiv (𝓡∂ (n + 1)) ρ x ν = 2 * hessian (𝓡∂ (n + 1)) u x g ν := by
    have hmetric := (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))).mvfderiv_inner_eq
      (FiberBundle.extend (EuclideanSpace ℝ (Fin (n + 1))) ν) hgrad_md hgrad_md
    simp only [FiberBundle.extend_apply_self, real_inner_self_eq_norm_sq] at hmetric
    have hcomm := real_inner_comm (mgradient (𝓡∂ (n + 1)) u x)
      (leviCivitaConnection (𝓡∂ (n + 1)) M (mgradient (𝓡∂ (n + 1)) u) x ν)
    have hH : inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M (mgradient (𝓡∂ (n + 1)) u) x ν)
        (mgradient (𝓡∂ (n + 1)) u x) = hessian (𝓡∂ (n + 1)) u x g ν := by
      rw [← (𝓡∂ (n + 1)).hessian_eq_inner_leviCivitaConnection_mgradient, hessian_symm x hu ν g]
    change mvfderiv (𝓡∂ (n + 1)) (fun y ↦ ‖mgradient (𝓡∂ (n + 1)) u y‖ ^ 2) x ν = _
    linarith
  have hmv_pow_ν : mvfderiv (𝓡∂ (n + 1)) (fun y ↦ ‖mgradient (𝓡∂ (n + 1)) u y‖ ^ p) x ν =
      p * ‖g‖ ^ (p - 2) * hessian (𝓡∂ (n + 1)) u x g ν := by
    rw [hpow_eq, mvfderiv_comp_apply_of_differentiableAt hφ_hd.differentiableAt hρ_md ν,
      hφ_hd.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hmv_ρ_ν]
    have hpow_id : (ρ x) ^ (p / 2 - 1) = ‖g‖ ^ (p - 2) := by
      change (‖g‖ ^ 2) ^ (p / 2 - 1) = ‖g‖ ^ (p - 2)
      rw [← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_mul hgn.le]
      congr 1; norm_num; ring
    rw [hpow_id]; ring
  have hmv_ψu_ν : mvfderiv (𝓡∂ (n + 1)) (fun y ↦ ψ (u y)) x ν = 0 := by
    change mvfderiv (𝓡∂ (n + 1)) (ψ ∘ u) x ν = 0
    rw [mvfderiv_comp_apply_of_differentiableAt hψ (hu.mdifferentiableAt (by simp)) ν,
      ← inner_mgradient, hneumann.self_of_nhds hx, map_zero]
  have hmv_F_ν : mvfderiv (𝓡∂ (n + 1)) F x ν =
      -p * ‖g‖ ^ (p - 2) * boundarySecondFundamentalForm hx g g := by
    change mvfderiv (𝓡∂ (n + 1))
      ((fun y ↦ ‖mgradient (𝓡∂ (n + 1)) u y‖ ^ p) - (fun y ↦ ψ (u y))) x ν = _
    rw [mvfderiv_sub hpow_md hψu_md, sub_apply, hmv_pow_ν, hmv_ψu_ν, sub_zero,
      hessian_mgradient_unitOutwardNormal_eq_neg_boundarySecondFundamentalForm hx hu hneumann]
    ring
  -- Combine `0 ≤ dF_x(ν)` (boundary maximum) with `dF_x(ν) ≤ 0` (convex boundary).
  have hν_ge : 0 ≤ mvfderiv (𝓡∂ (n + 1)) F x ν :=
    mvfderiv_unitOutwardNormal_nonneg_of_isLocalMax hx hF_md hmax
  have hν_le : mvfderiv (𝓡∂ (n + 1)) F x ν ≤ 0 := by
    rw [hmv_F_ν]
    have hprod : 0 ≤ p * ‖g‖ ^ (p - 2) * boundarySecondFundamentalForm hx g g :=
      mul_nonneg (mul_nonneg (zero_lt_one.trans hp).le (Real.rpow_nonneg hgn.le _)) (hconv x hx g)
    linarith
  have hν_eq0 : mvfderiv (𝓡∂ (n + 1)) F x ν = 0 := le_antisymm hν_le hν_ge
  -- Decompose any `w ∈ T_x M` into its tangential and normal parts to conclude `∇F(x) = 0`.
  apply ext_inner_right ℝ
  intro w
  rw [inner_mgradient, inner_zero_left]
  let wT := w - inner ℝ w ν • ν
  have hwT_tan : inner ℝ wT ν = 0 := by
    dsimp only [wT]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitOutwardNormal]
    ring
  have hw_decomp : w = wT + inner ℝ w ν • ν := by simp [wT]
  rw [hw_decomp, map_add, map_smul, smul_eq_mul,
    mvfderiv_eq_zero_of_isLocalMax_of_tangent hx hF_md hmax hwT_tan, hν_eq0]
  ring

end BoundaryStationarity

/-! ### 3. Unified interior-and-boundary second-derivative maximum principle -/

section BoundarySecondDerivMax

/-- One-sided second-derivative test on `Ici 0`: if `g` has a local maximum on `Ici 0` at `0`,
is continuous from the right at `0`, has derivative `g'` on `(0, δ)` with `g' 0 = 0`, and `g'` has
right derivative `a` at `0`, then `a ≤ 0`. -/
private lemma rightDeriv_nonpos_of_isLocalMaxOn_Ici {g g' : ℝ → ℝ} {a δ : ℝ}
    (hδ : 0 < δ) (hmax : IsLocalMaxOn g (Ici (0 : ℝ)) 0)
    (hcont : ContinuousWithinAt g (Ici (0 : ℝ)) 0)
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) δ, HasDerivAt g (g' t) t)
    (hg'0 : g' 0 = 0) (hg'_deriv : HasDerivWithinAt g' a (Ici (0 : ℝ)) 0) :
    a ≤ 0 := by
  by_contra ha
  push Not at ha
  have hslope : Tendsto (slope g' 0) (𝓝[>] (0 : ℝ)) (𝓝 a) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hg'_deriv).mono_left
      (nhdsWithin_mono 0 fun t ht ↦ ⟨le_of_lt ht, ne_of_gt ht⟩)
  have hpos_g' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g' t := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds ha), self_mem_nhdsWithin] with t ht ht_pos
    rw [slope_def_field, hg'0, sub_zero, sub_zero] at ht
    have hmul := mul_pos ht ht_pos
    rwa [div_mul_cancel₀ _ ht_pos.ne'] at hmul
  have hmax_gt : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0 :=
    hmax.filter_mono (nhdsWithin_mono 0 fun t ht ↦ le_of_lt ht)
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Filter.inter_mem (Ioo_mem_nhdsGT hδ) (Filter.inter_mem hpos_g' hmax_gt))
  have ht_pos : 0 < ε / 2 := half_pos hε
  have hcont_Icc : ContinuousOn g (Icc 0 (ε / 2)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hcont.mono (fun s hs ↦ hs.1)
    · have ht_mem := (hsub ⟨ht0, lt_of_le_of_lt ht.2 (half_lt_self hε)⟩).1
      exact (hderiv t ht_mem).continuousAt.continuousWithinAt
  have hdiff_Ioo : DifferentiableOn ℝ g (Ioo 0 (ε / 2)) := fun t ht ↦
    (hderiv t (hsub ⟨ht.1, ht.2.trans (half_lt_self hε)⟩).1).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g ht_pos hcont_Icc hdiff_Ioo
  have hc_sub := hsub ⟨hc_mem.1, hc_mem.2.trans (half_lt_self hε)⟩
  have hderiv_c : deriv g c = g' c := (hderiv c hc_sub.1).deriv
  have hgt_c : 0 < g' c := hc_sub.2.1
  have hle_half : g (ε / 2) ≤ g 0 := (hsub ⟨ht_pos, half_lt_self hε⟩).2.2
  rw [hderiv_c] at hc_eq
  have hnum : (g (ε / 2) - g 0) / (ε / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_half) (by linarith)
  linarith

section AlgebraicLinearized

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Algebraic consequence of a negative semidefinite Hessian: for `p > 1` and any `u`,
`linearizedPLaplaceII I p u η x ≤ 0`. -/
theorem linearizedPLaplaceII_nonpos_of_hessian_nonpos {p : ℝ} (hp : 1 < p)
    (u : M → ℝ) {η : M → ℝ} {x : M}
    (hhess : ∀ v : TangentSpace I x, hessian I η x v v ≤ 0) :
    linearizedPLaplaceII I p u η x ≤ 0 := by
  classical
  rw [linearizedPLaplaceII_def]
  set g := mgradient I u x
  rcases eq_or_ne g 0 with hg0 | hg0
  · simp only [hg0, norm_zero, hessian_zero_left, mul_zero, add_zero]
    have hΔ : laplaceBeltrami I η x ≤ 0 := by
      rw [laplaceBeltrami_eq_sum_hessian I η x (stdOrthonormalBasis ℝ (TangentSpace I x))]
      exact Finset.sum_nonpos fun i _ ↦ hhess _
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg le_rfl _) hΔ
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    set ν : TangentSpace I x := ‖g‖⁻¹ • g
    have hν_norm : ‖ν‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgn), inv_mul_cancel₀ hgn.ne']
    have horth : Orthonormal ℝ ((↑) : ({ν} : Set (TangentSpace I x)) → TangentSpace I x) := by
      rw [orthonormal_iff_ite]
      rintro ⟨a, ha⟩ ⟨c, hc⟩
      simp only [Set.mem_singleton_iff] at ha hc; subst ha hc; simp [hν_norm]
    obtain ⟨uFin, b, hsub, hb⟩ := horth.exists_orthonormalBasis_extension
    let i₀ : uFin := ⟨ν, hsub (Set.mem_singleton ν)⟩
    have hb0 : b i₀ = ν := by simpa [i₀] using congrFun hb i₀
    have hHgg : hessian I η x g g = ‖g‖ ^ 2 * hessian I η x ν ν := by
      conv_lhs => rw [show g = ‖g‖ • ν by simp [ν, smul_smul, mul_inv_cancel₀ hgn.ne']]
      rw [hessian_smul_left, hessian_smul_right]; ring
    have hrpow : ‖g‖ ^ (p - 4) * ‖g‖ ^ 2 = ‖g‖ ^ (p - 2) := by
      rw [← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_add hgn]; congr 1; ring
    have hΔ : laplaceBeltrami I η x =
        hessian I η x ν ν + ∑ j ∈ Finset.univ.erase i₀, hessian I η x (b j) (b j) := by
      rw [laplaceBeltrami_eq_sum_hessian I η x b, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        hb0]
    have hcomb : ‖g‖ ^ (p - 2) * laplaceBeltrami I η x +
          (p - 2) * ‖g‖ ^ (p - 4) * hessian I η x g g =
        ‖g‖ ^ (p - 2) * ((p - 1) * hessian I η x ν ν +
          ∑ j ∈ Finset.univ.erase i₀, hessian I η x (b j) (b j)) := by
      rw [hHgg, hΔ]; linear_combination (p - 2) * hessian I η x ν ν * hrpow
    rw [hcomb]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hgn.le _)
      (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hp).le (hhess ν))
        (Finset.sum_nonpos fun j _ ↦ hhess (b j)))

end AlgebraicLinearized

section HalfSpaceMax

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]

/-- Helper: directional derivative of a `C¹` function along the coordinate-constant vector field
`FiberBundle.extend E v` agrees with `fderivWithin` of `F ∘ φ.symm` on `range (𝓡∂ (n + 1))`. -/
private lemma mvfderiv_extend_eq_fderivWithin_comp_extChartAt_symm
    {F : M → ℝ} {x : M} (hF : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 1 F x)
    (v : TangentSpace (𝓡∂ (n + 1)) x) :
    ∀ᶠ z in 𝓝[range (𝓡∂ (n + 1))] (extChartAt (𝓡∂ (n + 1)) x x),
      mvfderiv (𝓡∂ (n + 1)) F ((extChartAt (𝓡∂ (n + 1)) x).symm z)
        (FiberBundle.extend (EuclideanSpace ℝ (Fin (n + 1))) v
          ((extChartAt (𝓡∂ (n + 1)) x).symm z)) =
        fderivWithin ℝ (F ∘ (extChartAt (𝓡∂ (n + 1)) x).symm) (range (𝓡∂ (n + 1))) z v := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let φ := extChartAt (𝓡∂ (n + 1)) x
  let z₀ : E := φ x
  have hz₀_mem : z₀ ∈ range (𝓡∂ (n + 1)) :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hcont_symm : Tendsto φ.symm (𝓝[range (𝓡∂ (n + 1))] z₀) (𝓝 x) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓡∂ (n + 1)) x).tendsto.mono_left
      (nhdsWithin_le_nhds (s := range (𝓡∂ (n + 1))))
    rwa [show φ.symm z₀ = x from φ.left_inv (mem_extChartAt_source x)] at h
  have hG_cd : ContDiffWithinAt ℝ 1 (F ∘ φ.symm) (range (𝓡∂ (n + 1))) z₀ := by
    simpa [φ, z₀, extChartAt, Function.comp_def] using (contMDiffAt_iff.mp hF).2
  have hG_diff_ev : ∀ᶠ z in 𝓝[range (𝓡∂ (n + 1))] z₀,
      DifferentiableWithinAt ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) z := by
    have h1 := (hG_cd.eventually (by simp)).mono fun z hz ↦ hz.differentiableWithinAt one_ne_zero
    rwa [Set.insert_eq_of_mem hz₀_mem] at h1
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) x, hG_diff_ev]
    with z hz_tgt hGz
  let y : M := φ.symm z
  have hy_src : y ∈ (chartAt (EuclideanHalfSpace (n + 1)) x).source := by
    have h1 : y ∈ φ.source := φ.map_target hz_tgt
    simpa [φ] using h1
  have hy_nhds : φ.source ∈ 𝓝 y := by
    simpa [φ] using (chartAt (EuclideanHalfSpace (n + 1)) x).open_source.mem_nhds hy_src
  have hφy : φ y = z := φ.right_inv hz_tgt
  have hcomp_eq : F =ᶠ[𝓝 y] (F ∘ φ.symm) ∘ φ := by
    filter_upwards [hy_nhds] with w hw
    simp [Function.comp_apply, φ.left_inv hw]
  have hφ_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, E) φ y := mdifferentiableAt_extChartAt hy_src
  have hG_mfd : HasMFDerivWithinAt 𝓘(ℝ, E) 𝓘(ℝ) (F ∘ φ.symm) (range (𝓡∂ (n + 1))) (φ y)
      (fderivWithin ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) (φ y)) := by
    rw [hφy]; exact hGz.hasFDerivWithinAt.hasMFDerivWithinAt
  have hmaps : MapsTo φ φ.source (range (𝓡∂ (n + 1))) := fun w hw ↦
    extChartAt_target_subset_range x (φ.map_source hw)
  have hcomp_mfd : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ) F y
      ((fderivWithin ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) (φ y)).comp
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) φ y)) := by
    have h1 := (hG_mfd.comp y hφ_md.hasMFDerivAt.hasMFDerivWithinAt hmaps).hasMFDerivAt hy_nhds
    exact h1.congr_of_eventuallyEq hcomp_eq
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    hcomp_mfd.mfderiv]
  change (fderivWithin ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) (φ y))
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) φ y (FiberBundle.extend E v y)) =
    fderivWithin ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) z v
  rw [mfderiv_extChartAt_extend v hy_src, hφy]

variable [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- **Unified interior-and-boundary Hessian maximum principle**: at any point `x : M` (interior or
boundary) of a `C²` Riemannian `(n + 1)`-manifold with boundary modeled on `𝓡∂ (n + 1)`, if `F` is
`C²` at `x`, attains a local maximum at `x`, and is stationary at `x` (`∇F(x) = 0`), then
`Hess F(x)(v, v) ≤ 0` for every `v ∈ T_x M`. -/
theorem hessian_nonpos_of_isLocalMax_of_mgradient_eq_zero {F : M → ℝ} {x : M}
    (hF : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 F x) (hmax : IsLocalMax F x)
    (hgrad : mgradient (𝓡∂ (n + 1)) F x = 0) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    hessian (𝓡∂ (n + 1)) F x v v ≤ 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  -- Reduce to `0 ≤ w 0` by replacing `v` with `-v` (the Hessian quadratic form is even).
  suffices hmain : ∀ w : TangentSpace (𝓡∂ (n + 1)) x, 0 ≤ toHalfSpaceModel w 0 →
      hessian (𝓡∂ (n + 1)) F x w w ≤ 0 by
    rcases le_total 0 (toHalfSpaceModel v 0) with hv | hv
    · exact hmain v hv
    · have hneg : hessian (𝓡∂ (n + 1)) F x (-v) (-v) = hessian (𝓡∂ (n + 1)) F x v v := by
        rw [show -v = (-1 : ℝ) • v by simp, hessian_smul_left, hessian_smul_right]; ring
      rw [← hneg]
      exact hmain (-v) (by change 0 ≤ -(toHalfSpaceModel v 0); linarith)
  intro w hw0
  have hcrit : mvfderiv (𝓡∂ (n + 1)) F x = 0 := by
    ext u
    rw [← inner_mgradient, hgrad, inner_zero_left, zero_apply]
  let φ := extChartAt (𝓡∂ (n + 1)) x
  let z₀ : E := φ x
  let wE : E := toHalfSpaceModel w
  let h : M → ℝ := fun y ↦ mvfderiv (𝓡∂ (n + 1)) F y (FiberBundle.extend E w y)
  have hW_md : MDiffAt (T% (FiberBundle.extend E w)) x :=
    FiberBundle.mdifferentiableAt_extend (𝓡∂ (n + 1)) E w
  have hhess_eq : hessian (𝓡∂ (n + 1)) F x w w = mvfderiv (𝓡∂ (n + 1)) h x w := by
    have h1 := hessian_apply_eq_mvfderiv_sub x hF (FiberBundle.extend E w)
      (FiberBundle.extend E w) hW_md
    simp only [FiberBundle.extend_apply_self, hcrit, zero_apply, sub_zero] at h1
    exact h1
  have hz₀_mem : z₀ ∈ range (𝓡∂ (n + 1)) :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hz₀0 : 0 ≤ z₀ 0 := by rwa [range_modelWithCornersEuclideanHalfSpace] at hz₀_mem
  let c : ℝ → E := fun t ↦ z₀ + t • wE
  have hc0 : c 0 = z₀ := by simp [c]
  have hc_maps : MapsTo c (Ici (0 : ℝ)) (range (𝓡∂ (n + 1))) := by
    intro t ht
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ z₀ 0 + t * wE 0
    have htw : 0 ≤ t * wE 0 := mul_nonneg ht hw0
    linarith
  have hc_cont : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
  have hc_tendsto : Tendsto c (𝓝[Ici (0 : ℝ)] 0) (𝓝[range (𝓡∂ (n + 1))] z₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c ?_
      (eventually_nhdsWithin_of_forall hc_maps)
    have h1 := (hc_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
    rwa [hc0] at h1
  let g : ℝ → ℝ := fun t ↦ (F ∘ φ.symm) (c t)
  let g' : ℝ → ℝ := fun t ↦ (h ∘ φ.symm) (c t)
  have hmax_ray : IsLocalMaxOn g (Ici (0 : ℝ)) 0 := by
    have hcont_symm : ContinuousWithinAt φ.symm (range (𝓡∂ (n + 1))) z₀ :=
      (continuousAt_extChartAt_symm x).continuousWithinAt
    have hF_symm_max : IsLocalMaxOn (F ∘ φ.symm) (range (𝓡∂ (n + 1))) z₀ := by
      have hm : IsLocalMax F (φ.symm z₀) := by
        rwa [show φ.symm z₀ = x from φ.left_inv (mem_extChartAt_source x)]
      exact hcont_symm.eventually hm
    change ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, (F ∘ φ.symm) (c t) ≤ (F ∘ φ.symm) (c 0)
    rw [hc0]
    exact hc_tendsto.eventually hF_symm_max
  have hg_cont : ContinuousWithinAt g (Ici (0 : ℝ)) 0 := by
    have hF_symm_cont : ContinuousWithinAt (F ∘ φ.symm) (range (𝓡∂ (n + 1))) z₀ := by
      have hFc : ContinuousAt F (φ.symm z₀) := by
        rw [show φ.symm z₀ = x from φ.left_inv (mem_extChartAt_source x)]
        exact hF.continuousAt
      exact hFc.comp_continuousWithinAt (continuousAt_extChartAt_symm x).continuousWithinAt
    rw [← hc0] at hF_symm_cont
    exact hF_symm_cont.comp hc_cont.continuousWithinAt hc_maps
  have hG_cd1 : ContDiffWithinAt ℝ 1 (F ∘ φ.symm) (range (𝓡∂ (n + 1))) z₀ := by
    simpa [φ, z₀, extChartAt, Function.comp_def] using
      (contMDiffAt_iff.mp (hF.of_le one_le_two)).2
  have hG_diff_ev : ∀ᶠ z in 𝓝[range (𝓡∂ (n + 1))] z₀,
      DifferentiableWithinAt ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) z := by
    have h1 := (hG_cd1.eventually (by simp)).mono fun z hz ↦ hz.differentiableWithinAt one_ne_zero
    rwa [Set.insert_eq_of_mem hz₀_mem] at h1
  have hev_t : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0,
      DifferentiableWithinAt ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) (c t) ∧
        h (φ.symm (c t)) = fderivWithin ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) (c t) wE :=
    hc_tendsto.eventually
      (hG_diff_ev.and (mvfderiv_extend_eq_fderivWithin_comp_extChartAt_symm
        (hF.of_le one_le_two) w))
  obtain ⟨δ, hδ, hδ_sub⟩ : ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ,
      DifferentiableWithinAt ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) (c t) ∧
        h (φ.symm (c t)) = fderivWithin ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) (c t) wE :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hev_t.filter_mono (nhdsWithin_mono 0 fun t ht ↦ le_of_lt ht))
  have hderiv_g : ∀ t ∈ Ioo (0 : ℝ) δ, HasDerivAt g (g' t) t := by
    intro t ht
    obtain ⟨hdiff_t, heq_t⟩ := hδ_sub t ht
    have hc_deriv_t : HasDerivAt c wE t := by
      simpa [c] using ((hasDerivAt_id t).smul_const wE).const_add z₀
    have hdw : HasDerivWithinAt g
        (fderivWithin ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) (c t) wE) (Ici (0 : ℝ)) t :=
      hdiff_t.hasFDerivWithinAt.comp_hasDerivWithinAt t hc_deriv_t.hasDerivWithinAt hc_maps
    rw [← heq_t] at hdw
    exact hdw.hasDerivAt (Ici_mem_nhds ht.1)
  have hg'0 : g' 0 = 0 := by
    change h (φ.symm (c 0)) = 0
    rw [hc0, show φ.symm z₀ = x from φ.left_inv (mem_extChartAt_source x)]
    change mvfderiv (𝓡∂ (n + 1)) F x (FiberBundle.extend E w x) = 0
    rw [FiberBundle.extend_apply_self, hcrit, zero_apply]
  have hh_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) h x := by
    have hmin : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp
    have : IsManifold (𝓡∂ (n + 1)) (minSmoothness ℝ 2) M := IsManifold.of_le (n := 2) hmin
    exact mdifferentiableAt_mvfderiv_apply (n := 2) hF (by simp) hW_md
  have hh_diff : DifferentiableWithinAt ℝ (h ∘ φ.symm) (range (𝓡∂ (n + 1))) z₀ := by
    simpa [φ, z₀, writtenInExtChartAt, extChartAt_model_space_eq_id] using
      hh_md.differentiableWithinAt_writtenInExtChartAt
  have hg'_deriv : HasDerivWithinAt g' (mvfderiv (𝓡∂ (n + 1)) h x w) (Ici (0 : ℝ)) 0 := by
    have hc_deriv_0 : HasDerivWithinAt c wE (Ici (0 : ℝ)) 0 := by
      have h1 : HasDerivAt c wE 0 := by
        simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const wE).const_add z₀
      exact h1.hasDerivWithinAt
    have hfd := hh_diff.hasFDerivWithinAt
    rw [← hc0] at hfd
    have hcomp := hfd.comp_hasDerivWithinAt 0 hc_deriv_0 hc_maps
    rw [hc0] at hcomp
    have hmv_eq : mvfderiv (𝓡∂ (n + 1)) h x w =
        fderivWithin ℝ (h ∘ φ.symm) (range (𝓡∂ (n + 1))) z₀ wE := by
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
      simp only [mfderiv, hh_md]
      rfl
    rw [hmv_eq]
    exact hcomp
  rw [hhess_eq]
  exact rightDeriv_nonpos_of_isLocalMaxOn_Ici hδ hmax_ray hg_cont hderiv_g hg'0 hg'_deriv

/-- **Unified interior-and-boundary Laplace–Beltrami maximum principle**: at any stationary local
maximum `x : M` (interior or boundary) of a `C²` function `F`, `ΔF(x) ≤ 0`. -/
theorem laplaceBeltrami_nonpos_of_isLocalMax_of_mgradient_eq_zero {F : M → ℝ} {x : M}
    (hF : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 F x) (hmax : IsLocalMax F x)
    (hgrad : mgradient (𝓡∂ (n + 1)) F x = 0) :
    laplaceBeltrami (𝓡∂ (n + 1)) F x ≤ 0 := by
  rw [laplaceBeltrami_eq_sum_hessian (𝓡∂ (n + 1)) F x
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ (n + 1)) x))]
  exact Finset.sum_nonpos fun i _ ↦
    hessian_nonpos_of_isLocalMax_of_mgradient_eq_zero hF hmax hgrad _

/-- **Unified interior-and-boundary linearized `p`-Laplace maximum principle**: at any stationary
local maximum `x : M` (interior or boundary) of a `C²` function `F`, for every `p > 1` and
`u : M → ℝ`, `P_u^{II}(F)(x) ≤ 0`. -/
theorem linearizedPLaplaceII_nonpos_of_isLocalMax_of_mgradient_eq_zero {p : ℝ} (hp : 1 < p)
    (u : M → ℝ) {F : M → ℝ} {x : M}
    (hF : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 F x) (hmax : IsLocalMax F x)
    (hgrad : mgradient (𝓡∂ (n + 1)) F x = 0) :
    linearizedPLaplaceII (𝓡∂ (n + 1)) p u F x ≤ 0 :=
  linearizedPLaplaceII_nonpos_of_hessian_nonpos hp u
    (hessian_nonpos_of_isLocalMax_of_mgradient_eq_zero hF hmax hgrad)

end HalfSpaceMax

end BoundarySecondDerivMax

/-! ### 4. Local Riemannian ball volume lower bound -/

section BallVolumeLowerBound

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- **Local Riemannian ball volume lower bound** on a Hausdorff `C¹` Riemannian `(n + 1)`-manifold
with boundary: near every point `x₀` (interior or boundary), there exist constants `c > 0` and
`r₀ > 0` such that every Riemannian ball of radius `0 < r < r₀` around `x₀` has volume at least
`c * r ^ (n + 1)`. -/
theorem exists_pos_riemannianVolume_ball_ge_pow (x₀ : M) :
    ∃ c > 0, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ →
      c * r ^ (n + 1) ≤
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
          {x | Manifold.riemannianEDist (𝓡∂ (n + 1)) x₀ x < ENNReal.ofReal r}).toReal := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let φ := extChartAt (𝓡∂ (n + 1)) x₀
  let z₀ : E := φ x₀
  have hz₀0 : 0 ≤ z₀ 0 := by
    have hz₀_mem : z₀ ∈ range (𝓡∂ (n + 1)) :=
      extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)
    rwa [range_modelWithCornersEuclideanHalfSpace] at hz₀_mem
  -- 1. Finite volume on a small Riemannian ball around `x₀`.
  have : LocallyCompactSpace (EuclideanHalfSpace (n + 1)) :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
      |>.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (n + 1)) M
  have : RegularSpace M := inferInstance
  obtain ⟨U_fin, hU_nhds, hU_fin⟩ :=
    Measure.finiteAt_nhds (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) x₀
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    setOfPred_riemannianEDist_lt_subset_nhds (I := 𝓡∂ (n + 1)) hU_nhds
  -- 2. Local Lipschitz control of `riemannianEDist` and positive lower bound on volume density.
  obtain ⟨C, hC_pos, hC_ev⟩ := eventually_riemannianEDist_le_edist_extChartAt (𝓡∂ (n + 1)) x₀
  have hρ_pos : 0 < TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) x₀ x₀ :=
    TauCeti.chartVolumeDensity_pos x₀ (FiberBundle.mem_baseSet_trivializationAt' x₀)
  let m : ℝ := TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) x₀ x₀ / 2
  have hm_pos : 0 < m := half_pos hρ_pos
  have hρ_cont : ContinuousAt (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) x₀) x₀ := by
    have : IsManifold (𝓡∂ (n + 1)) (0 + 1) M := by
      simpa using (inferInstance : IsManifold (𝓡∂ (n + 1)) 1 M)
    have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 0 E
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContinuousRiemannianBundle.toIsContMDiffZero
    exact (TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓡∂ (n + 1)) (n := 0) x₀).continuousOn
      |>.continuousAt ((trivializationAt E (TangentSpace (𝓡∂ (n + 1))) x₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x₀))
  have hρ_ev : ∀ᶠ y in 𝓝 x₀, m ≤ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) x₀ y :=
    hρ_cont.eventually (Ici_mem_nhds (half_lt_self hρ_pos))
  -- 3. Pull both neighborhood conditions back to `ball z₀ δ ∩ range (𝓡∂ (n + 1)) ⊆ φ.target`.
  have hcont_symm : Tendsto φ.symm (𝓝[range (𝓡∂ (n + 1))] z₀) (𝓝 x₀) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓡∂ (n + 1)) x₀).tendsto.mono_left
      (nhdsWithin_le_nhds (s := range (𝓡∂ (n + 1))))
    rwa [show φ.symm z₀ = x₀ from φ.left_inv (mem_extChartAt_source x₀)] at h
  obtain ⟨δ, hδ_pos, hδ_sub⟩ : ∃ δ > 0,
      Metric.ball z₀ δ ∩ range (𝓡∂ (n + 1)) ⊆ {z | z ∈ φ.target ∧
        Manifold.riemannianEDist (𝓡∂ (n + 1)) x₀ (φ.symm z) ≤
          (C : ℝ≥0∞) * edist z₀ (φ (φ.symm z)) ∧
        m ≤ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) x₀ (φ.symm z)} :=
    Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem
      (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) x₀)
      (hcont_symm.eventually (hC_ev.and hρ_ev)))
  -- 5. Compute the positive constant `c` from the Haar measure of the unit ball in `E`.
  let : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE (E := E)
  let : BorelSpace E := TauCeti.extChartAtBorelSpaceE (E := E)
  let μE : Measure E := (Module.finBasis ℝ E).addHaar
  have hball_pos : 0 < μE (Metric.ball (0 : E) 1) :=
    Metric.isOpen_ball.measure_pos μE ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hball_lt_top : μE (Metric.ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  have hball_toReal_pos : 0 < (μE (Metric.ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos hball_pos.ne' hball_lt_top.ne
  have hC_real_pos : (0 : ℝ) < C := NNReal.coe_pos.mpr hC_pos
  let c : ℝ := m * (4 * (C : ℝ))⁻¹ ^ (n + 1) * (μE (Metric.ball (0 : E) 1)).toReal
  have hc_pos : 0 < c := by positivity
  let r₀ : ℝ := min (r₁ : ℝ) ((C : ℝ) * δ)
  have hr₀_pos : 0 < r₀ := lt_min (NNReal.coe_pos.mpr hr₁_pos) (mul_pos hC_real_pos hδ_pos)
  refine ⟨c, hc_pos, r₀, hr₀_pos, fun r hr_pos hr_lt ↦ ?_⟩
  have hr_lt_r₁ : r < (r₁ : ℝ) := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_lt_Cδ : r < (C : ℝ) * δ := lt_of_lt_of_le hr_lt (min_le_right _ _)
  -- Shifted open Euclidean ball `B = ball z₁ (ρ / 2)` inside `ball z₀ δ ∩ range (𝓡∂ (n + 1))`.
  let ρ : ℝ := r / (2 * (C : ℝ))
  have hρ_pos' : 0 < ρ := div_pos hr_pos (by positivity)
  have hρ_lt_δ : ρ < δ := by
    dsimp only [ρ]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (C : ℝ))]
    linarith [mul_pos hC_real_pos hδ_pos]
  let e₀ : E := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by dsimp only [e₀]; rw [PiLp.norm_single, norm_one]
  let z₁ : E := z₀ + (ρ / 2) • e₀
  have hz₁z₀ : ‖z₁ - z₀‖ = ρ / 2 := by
    rw [show z₁ - z₀ = (ρ / 2) • e₀ by simp [z₁], norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hρ_pos'), he₀_norm, mul_one]
  let B : Set E := Metric.ball z₁ (ρ / 2)
  have hB_sub_half : B ⊆ Metric.ball z₀ δ ∩ range (𝓡∂ (n + 1)) := by
    intro z hz
    have hdist_z₁ : ‖z - z₁‖ < ρ / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hz
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖z - z₀‖ ≤ ‖z - z₁‖ + ‖z₁ - z₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - z₁) (z₁ - z₀)
      linarith
    · rw [range_modelWithCornersEuclideanHalfSpace]
      have hcoord : |z.ofLp 0 - z₁.ofLp 0| ≤ ‖z - z₁‖ := by
        have h1 : |(z - z₁).ofLp 0| ≤ ‖z - z₁‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (z - z₁) 0
        rwa [WithLp.ofLp_sub, Pi.sub_apply] at h1
      have hz₁0 : z₁.ofLp 0 = z₀.ofLp 0 + ρ / 2 := by
        dsimp only [z₁, e₀]
        rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          PiLp.single_apply]
        simp
      have habs := abs_sub_le_iff.mp (hcoord.trans_lt hdist_z₁).le
      change 0 ≤ z.ofLp 0
      linarith
  have hB_tgt : B ⊆ φ.target := fun z hz ↦ (hδ_sub (hB_sub_half hz)).1
  have hpre_sub : φ.source ∩ φ ⁻¹' B ⊆
      {x | Manifold.riemannianEDist (𝓡∂ (n + 1)) x₀ x < ENNReal.ofReal r} := by
    intro y ⟨hy_src, hy_B⟩
    have hgood := hδ_sub (hB_sub_half hy_B)
    have hdist_z₀ : dist z₀ (φ y) < ρ := by
      have hdist_z₁ : ‖φ y - z₁‖ < ρ / 2 := by
        simpa [B, Metric.mem_ball, dist_eq_norm] using hy_B
      rw [dist_comm, dist_eq_norm]
      have htri : ‖φ y - z₀‖ ≤ ‖φ y - z₁‖ + ‖z₁ - z₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (φ y - z₁) (z₁ - z₀)
      linarith
    have hed : Manifold.riemannianEDist (𝓡∂ (n + 1)) x₀ y ≤ (C : ℝ≥0∞) * edist z₀ (φ y) := by
      have h := hgood.2.1; rw [φ.left_inv hy_src] at h; exact h
    refine hed.trans_lt ?_
    rw [edist_dist]
    have hmul : (C : ℝ≥0∞) * ENNReal.ofReal (dist z₀ (φ y)) ≤
        ENNReal.ofReal ((C : ℝ) * ρ) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hC_real_pos.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdist_z₀.le hC_real_pos.le)
    refine hmul.trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff hr_pos]
    have hCρ : (C : ℝ) * ρ = r / 2 := by dsimp only [ρ]; field_simp [hC_real_pos.ne']
    linarith
  -- Lower bound `vol(φ.source ∩ φ ⁻¹' B)` via `setLIntegral_riemannianVolume_inter_preimage`.
  have hfin_ball : TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
      {x | Manifold.riemannianEDist (𝓡∂ (n + 1)) x₀ x < ENNReal.ofReal r} ≠ ⊤ := by
    have hsub_r₁ : {x | Manifold.riemannianEDist (𝓡∂ (n + 1)) x₀ x < ENNReal.ofReal r} ⊆ U_fin :=
      fun y hy ↦ hr₁_sub ((Set.mem_ofPred.mp hy).trans
        (ENNReal.ofReal_coe_nnreal ▸
          (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr₁_pos)).mpr hr_lt_r₁))
    exact ((measure_mono hsub_r₁).trans_lt hU_fin).ne
  have hvol_ge : ENNReal.ofReal (c * r ^ (n + 1)) ≤
      TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
        {x | Manifold.riemannianEDist (𝓡∂ (n + 1)) x₀ x < ENNReal.ofReal r} := by
    have hvol_pre : TauCeti.riemannianVolume (𝓡∂ (n + 1)) M (φ.source ∩ φ ⁻¹' B) =
        ∫⁻ z in B, ENNReal.ofReal
          (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) x₀ (φ.symm z)) ∂μE := by
      simpa only [lintegral_const, one_mul, mul_one, Measure.restrict_apply_univ] using
        TauCeti.setLIntegral_riemannianVolume_inter_preimage
          (I := 𝓡∂ (n + 1)) x₀ Metric.isOpen_ball hB_tgt (fun _ ↦ 1)
    have hlint_ge : ENNReal.ofReal m * μE B ≤ ∫⁻ z in B, ENNReal.ofReal
        (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) x₀ (φ.symm z)) ∂μE := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z hz ↦
        ENNReal.ofReal_le_ofReal (hδ_sub (hB_sub_half hz)).2.2
    have hμB : μE B = ENNReal.ofReal ((ρ / 2) ^ (n + 1)) * μE (Metric.ball (0 : E) 1) := by
      have h1 := Measure.addHaar_ball_of_pos μE z₁ (half_pos hρ_pos')
      have hfr : Module.finrank ℝ E = n + 1 := finrank_euclideanSpace_fin
      simpa only [B, hfr] using h1
    have hprod_eq : ENNReal.ofReal (c * r ^ (n + 1)) = ENNReal.ofReal m * μE B := by
      rw [hμB, ← ENNReal.ofReal_toReal hball_lt_top.ne, ← mul_assoc,
        ← ENNReal.ofReal_mul hm_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg hm_pos.le (pow_nonneg (half_pos hρ_pos').le _))]
      congr 1
      have hrad : ρ / 2 = (4 * (C : ℝ))⁻¹ * r := by
        dsimp only [ρ]; field_simp [hC_real_pos.ne']; ring
      rw [hrad, mul_pow]
      dsimp only [c]; ring
    rw [hprod_eq]
    exact hlint_ge.trans (hvol_pre ▸ measure_mono hpre_sub)
  have hnonneg : 0 ≤ c * r ^ (n + 1) := mul_nonneg hc_pos.le (pow_nonneg hr_pos.le _)
  calc c * r ^ (n + 1)
      = (ENNReal.ofReal (c * r ^ (n + 1))).toReal := (ENNReal.toReal_ofReal hnonneg).symm
    _ ≤ (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
          {x | Manifold.riemannianEDist (𝓡∂ (n + 1)) x₀ x < ENNReal.ofReal r}).toReal :=
        ENNReal.toReal_mono hfin_ball hvol_ge

end BallVolumeLowerBound

end TauCeti.Manifold
