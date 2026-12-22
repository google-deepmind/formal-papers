/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BiharmonicMap

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Adjoint
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Normal Bundle Connection, Weingarten Splitting, Umbilicity, and Ambient Curvature

Submanifold normal-bundle theory for smooth maps and isometric immersions $\varphi : M \to N$
between finite-dimensional Riemannian manifolds, extending
`PaperLib.Geometry.Riemannian.BiharmonicMap`.

Sign convention: `BiharmonicMap.immersionShapeOperator` uses the standard Weingarten convention
$\langle A_\nu u, w \rangle = \langle \mathrm{II}_\varphi(u, w), \nu \rangle$ and
$\bar{\nabla}_u \xi = -d\varphi(A_\xi u) + \nabla^\perp_u \xi$, contrasting with the
outward-normal scalar convention $A_\nu(u, w) = -\langle \mathrm{II}_\varphi(u, w), \nu \rangle$
in `CodimOneGauss`.

## Main declarations

- `Manifold.tangentialPart`, `Manifold.immersionNormalPart`,
  `Manifold.tangentialVector`,
  `Manifold.mfderiv_tangentialVector_eq_tangentialPart`,
  `Manifold.contMDiffOn_tangentialVector_apply`,
  `Manifold.contMDiffOn_tangentialPart_apply`,
  `Manifold.contMDiffOn_immersionNormalPart_apply`.
- `Manifold.IsNormalSection`, `Manifold.IsNormalParallel`,
  `Manifold.normalCovDeriv_isNormalSection`,
  `Manifold.normalCovDeriv_add_section`, `Manifold.normalCovDeriv_smul_section`,
  `Manifold.mvfderiv_inner_eq_normalCovDeriv`,
  `Manifold.pullback_leviCivitaConnection_of_tangential_add_normal`.
- `Manifold.IsUmbilicalDirectionAt`, `Manifold.IsUmbilicalDirection`,
  `Manifold.IsTotallyUmbilicalAt`, `Manifold.IsTotallyUmbilical`,
  `Manifold.contMDiffOn_umbilicalFactor`,
  `Manifold.isTotallyUmbilicalAt_of_codim_one`,
  `Manifold.isTotallyUmbilicalAt_iff_secondFundamentalForm_eq_meanCurvatureVector`,
  `Manifold.isTotallyGeodesicAt_iff_immersionShapeOperator_eq_zero`.
- `Manifold.tangentialPart_curvatureTensor_ambient_mfderiv`,
  `Manifold.immersionNormalPart_curvatureTensor_ambient_mfderiv`,
  `Manifold.curvatureTensor_ambient_mfderiv_eq`.
- `Manifold.isTotallyUmbilical_euclideanSpaceIncl`,
  `Manifold.isNormalParallel_const_euclideanSpaceIncl`,
  `Manifold.sphereOutwardUnitNormal`,
  `Manifold.immersionShapeOperator_sphereOutwardUnitNormal`,
  `Manifold.isTotallyUmbilical_sphereIncl`,
  `Manifold.isNormalParallel_sphereOutwardUnitNormal`,
  `Manifold.not_totally_geodesic_sphereIncl`.

## References

* Muhittin Evren Aydin, Adela Mihai, Cihan Özgür, *Rectifying submanifolds of Riemannian
  manifolds with anti-torqued axis*, arXiv:2404.16788 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set VectorField
open PaperLib.Geometry.Riemannian
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Manifold

/-! ### 1. Immersion tangential and normal decompositions -/

section Projections

section TangentialNormalParts

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Orthogonal projection of `w ∈ T_{φ x} N` onto the tangent image `range (dφ_x)`. -/
def tangentialPart (φ : M → N) (x : M) (w : TangentSpace J (φ x)) : TangentSpace J (φ x) :=
  (LinearMap.range (mfderiv I J φ x).toLinearMap).starProjection w

/-- Orthogonal projection of `w ∈ T_{φ x} N` onto the normal space `(range (dφ_x))ᗮ`. -/
def immersionNormalPart (φ : M → N) (x : M) (w : TangentSpace J (φ x)) :
    TangentSpace J (φ x) :=
  (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection w

variable {I J}

theorem tangentialPart_def (φ : M → N) (x : M) (w : TangentSpace J (φ x)) :
    tangentialPart I J φ x w =
      (LinearMap.range (mfderiv I J φ x).toLinearMap).starProjection w := by rfl
theorem immersionNormalPart_def (φ : M → N) (x : M) (w : TangentSpace J (φ x)) :
    immersionNormalPart I J φ x w =
      (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection w := by rfl
theorem tangentialPart_mem_range (φ : M → N) (x : M) (w : TangentSpace J (φ x)) :
    tangentialPart I J φ x w ∈ LinearMap.range (mfderiv I J φ x).toLinearMap :=
  Submodule.starProjection_apply_mem _ _
theorem immersionNormalPart_mem_orthogonal (φ : M → N) (x : M) (w : TangentSpace J (φ x)) :
    immersionNormalPart I J φ x w ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ :=
  Submodule.starProjection_apply_mem _ _

@[simp] theorem inner_immersionNormalPart_mfderiv_eq_zero (φ : M → N) (x : M)
    (w : TangentSpace J (φ x)) (u : TangentSpace I x) :
    inner ℝ (immersionNormalPart I J φ x w) (mfderiv I J φ x u) = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ u)
    (immersionNormalPart_mem_orthogonal φ x w)
@[simp] theorem inner_tangentialPart_immersionNormalPart (φ : M → N) (x : M)
    (v w : TangentSpace J (φ x)) :
    inner ℝ (tangentialPart I J φ x v) (immersionNormalPart I J φ x w) = 0 :=
  Submodule.inner_right_of_mem_orthogonal (tangentialPart_mem_range φ x v)
    (immersionNormalPart_mem_orthogonal φ x w)
@[simp] theorem inner_immersionNormalPart_tangentialPart (φ : M → N) (x : M)
    (v w : TangentSpace J (φ x)) :
    inner ℝ (immersionNormalPart I J φ x v) (tangentialPart I J φ x w) = 0 := by
  rw [real_inner_comm]; exact inner_tangentialPart_immersionNormalPart φ x w v
@[simp] theorem tangentialPart_add_immersionNormalPart (φ : M → N) (x : M)
    (w : TangentSpace J (φ x)) :
    tangentialPart I J φ x w + immersionNormalPart I J φ x w = w :=
  Submodule.starProjection_add_starProjection_orthogonal w
theorem immersionNormalPart_eq_sub_tangentialPart (φ : M → N) (x : M)
    (w : TangentSpace J (φ x)) :
    immersionNormalPart I J φ x w = w - tangentialPart I J φ x w :=
  eq_sub_of_add_eq' (tangentialPart_add_immersionNormalPart φ x w)

@[simp] theorem tangentialPart_zero (φ : M → N) (x : M) : tangentialPart I J φ x 0 = 0 := map_zero _
@[simp] theorem tangentialPart_add (φ : M → N) (x : M) (v w : TangentSpace J (φ x)) :
    tangentialPart I J φ x (v + w) = tangentialPart I J φ x v + tangentialPart I J φ x w :=
  map_add _ v w
@[simp] theorem tangentialPart_sub (φ : M → N) (x : M) (v w : TangentSpace J (φ x)) :
    tangentialPart I J φ x (v - w) = tangentialPart I J φ x v - tangentialPart I J φ x w :=
  map_sub _ v w
@[simp] theorem tangentialPart_neg (φ : M → N) (x : M) (w : TangentSpace J (φ x)) :
    tangentialPart I J φ x (-w) = -tangentialPart I J φ x w := map_neg _ w
@[simp] theorem tangentialPart_smul (φ : M → N) (x : M) (c : ℝ) (w : TangentSpace J (φ x)) :
    tangentialPart I J φ x (c • w) = c • tangentialPart I J φ x w := map_smul _ c w
@[simp] theorem immersionNormalPart_zero (φ : M → N) (x : M) :
    immersionNormalPart I J φ x 0 = 0 := map_zero _
@[simp] theorem immersionNormalPart_add (φ : M → N) (x : M) (v w : TangentSpace J (φ x)) :
    immersionNormalPart I J φ x (v + w) =
      immersionNormalPart I J φ x v + immersionNormalPart I J φ x w := map_add _ v w
@[simp] theorem immersionNormalPart_sub (φ : M → N) (x : M) (v w : TangentSpace J (φ x)) :
    immersionNormalPart I J φ x (v - w) =
      immersionNormalPart I J φ x v - immersionNormalPart I J φ x w := map_sub _ v w
@[simp] theorem immersionNormalPart_neg (φ : M → N) (x : M) (w : TangentSpace J (φ x)) :
    immersionNormalPart I J φ x (-w) = -immersionNormalPart I J φ x w := map_neg _ w
@[simp] theorem immersionNormalPart_smul (φ : M → N) (x : M) (c : ℝ)
    (w : TangentSpace J (φ x)) :
    immersionNormalPart I J φ x (c • w) = c • immersionNormalPart I J φ x w := map_smul _ c w
@[simp] theorem tangentialPart_mfderiv (φ : M → N) (x : M) (u : TangentSpace I x) :
    tangentialPart I J φ x (mfderiv I J φ x u) = mfderiv I J φ x u :=
  Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ u)
@[simp] theorem immersionNormalPart_mfderiv (φ : M → N) (x : M) (u : TangentSpace I x) :
    immersionNormalPart I J φ x (mfderiv I J φ x u) = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ u)
theorem tangentialPart_of_mem_orthogonal {φ : M → N} {x : M} {w : TangentSpace J (φ x)}
    (hw : w ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ) :
    tangentialPart I J φ x w = 0 := by
  rw [tangentialPart_def, Submodule.starProjection_apply_eq_zero_iff]; exact hw
theorem immersionNormalPart_of_mem_orthogonal {φ : M → N} {x : M} {w : TangentSpace J (φ x)}
    (hw : w ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ) :
    immersionNormalPart I J φ x w = w := Submodule.starProjection_eq_self_iff.mpr hw
theorem tangentialPart_eq_zero_iff_mem_orthogonal {φ : M → N} {x : M}
    {w : TangentSpace J (φ x)} :
    tangentialPart I J φ x w = 0 ↔ w ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ := by
  rw [tangentialPart_def]
  exact Submodule.starProjection_apply_eq_zero_iff
    (K := LinearMap.range (mfderiv I J φ x).toLinearMap)
theorem immersionNormalPart_eq_self_iff_mem_orthogonal {φ : M → N} {x : M}
    {w : TangentSpace J (φ x)} :
    immersionNormalPart I J φ x w = w ↔ w ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ :=
  Submodule.starProjection_eq_self_iff
theorem immersionNormalPart_eq_zero_iff_mem_range {φ : M → N} {x : M}
    {w : TangentSpace J (φ x)} :
    immersionNormalPart I J φ x w = 0 ↔ w ∈ LinearMap.range (mfderiv I J φ x).toLinearMap := by
  rw [immersionNormalPart_def, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal]

end TangentialNormalParts

section TangentialLift

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- The intrinsic tangential vector `(dφ_x)^* w ∈ T_x M` associated with `w ∈ T_{φ x} N` via the
Riemannian adjoint of `dφ_x`. -/
def tangentialVector (φ : M → N) (x : M) (w : TangentSpace J (φ x)) : TangentSpace I x :=
  (mfderiv I J φ x).toLinearMap.adjoint w

variable {I J}

theorem tangentialVector_def (φ : M → N) (x : M) (w : TangentSpace J (φ x)) :
    tangentialVector I J φ x w = (mfderiv I J φ x).toLinearMap.adjoint w := by rfl
@[simp] theorem tangentialVector_zero (φ : M → N) (x : M) : tangentialVector I J φ x 0 = 0 :=
  map_zero _
@[simp] theorem tangentialVector_add (φ : M → N) (x : M) (v w : TangentSpace J (φ x)) :
    tangentialVector I J φ x (v + w) = tangentialVector I J φ x v + tangentialVector I J φ x w :=
  map_add _ v w
@[simp] theorem tangentialVector_sub (φ : M → N) (x : M) (v w : TangentSpace J (φ x)) :
    tangentialVector I J φ x (v - w) = tangentialVector I J φ x v - tangentialVector I J φ x w :=
  map_sub _ v w
@[simp] theorem tangentialVector_neg (φ : M → N) (x : M) (w : TangentSpace J (φ x)) :
    tangentialVector I J φ x (-w) = -tangentialVector I J φ x w := map_neg _ w
@[simp] theorem tangentialVector_smul (φ : M → N) (x : M) (c : ℝ) (w : TangentSpace J (φ x)) :
    tangentialVector I J φ x (c • w) = c • tangentialVector I J φ x w := map_smul _ c w
@[simp] theorem inner_tangentialVector_eq (φ : M → N) (x : M) (w : TangentSpace J (φ x))
    (u : TangentSpace I x) :
    inner ℝ (tangentialVector I J φ x w) u = inner ℝ w (mfderiv I J φ x u) :=
  LinearMap.adjoint_inner_left _ u w
theorem inner_right_tangentialVector_eq (φ : M → N) (x : M) (u : TangentSpace I x)
    (w : TangentSpace J (φ x)) :
    inner ℝ u (tangentialVector I J φ x w) = inner ℝ (mfderiv I J φ x u) w :=
  LinearMap.adjoint_inner_right _ u w

theorem tangentialVector_eq_zero_iff_mem_orthogonal {φ : M → N} {x : M}
    {w : TangentSpace J (φ x)} :
    tangentialVector I J φ x w = 0 ↔ w ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h _ hu ↦ ?_, fun hw ↦ ?_⟩
  · rcases hu with ⟨u, hu⟩; rw [← hu, real_inner_comm]
    change inner ℝ w (mfderiv I J φ x u) = 0
    rw [← inner_tangentialVector_eq, h, inner_zero_left]
  · apply ext_inner_right ℝ; intro u
    rw [inner_tangentialVector_eq, real_inner_comm, inner_zero_left]
    exact hw _ (LinearMap.mem_range_self _ u)

theorem tangentialVector_mfderiv {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I J r φ) (x : M) (u : TangentSpace I x) :
    tangentialVector I J φ x (mfderiv I J φ x u) = u := by
  apply ext_inner_right ℝ; intro v; rw [inner_tangentialVector_eq, hφ.inner_mfderiv]

/-- For an isometric immersion `φ`, pushing forward `tangentialVector I J φ x w` via `dφ_x`
recovers `tangentialPart I J φ x w`. -/
theorem mfderiv_tangentialVector_eq_tangentialPart {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I J r φ) (x : M) (w : TangentSpace J (φ x)) :
    mfderiv I J φ x (tangentialVector I J φ x w) = tangentialPart I J φ x w := by
  rw [tangentialPart_def]; symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := LinearMap.range (mfderiv I J φ x).toLinearMap) (LinearMap.mem_range_self _ _) ?_
  rintro _ ⟨u, rfl⟩
  change inner ℝ (w - mfderiv I J φ x (tangentialVector I J φ x w)) (mfderiv I J φ x u) = 0
  rw [inner_sub_left, hφ.inner_mfderiv, ← inner_tangentialVector_eq, sub_self]

theorem mfderiv_tangentialVector_add_immersionNormalPart {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I J r φ) (x : M) (w : TangentSpace J (φ x)) :
    mfderiv I J φ x (tangentialVector I J φ x w) + immersionNormalPart I J φ x w = w := by
  rw [mfderiv_tangentialVector_eq_tangentialPart hφ, tangentialPart_add_immersionNormalPart]

theorem norm_sq_eq_norm_sq_tangentialVector_add_immersionNormalPart {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I J r φ) (x : M) (w : TangentSpace J (φ x)) :
    ‖w‖ ^ 2 = ‖tangentialVector I J φ x w‖ ^ 2 + ‖immersionNormalPart I J φ x w‖ ^ 2 := by
  have horth : inner ℝ (mfderiv I J φ x (tangentialVector I J φ x w))
      (immersionNormalPart I J φ x w) = 0 := by
    rw [real_inner_comm]; exact inner_immersionNormalPart_mfderiv_eq_zero φ x w _
  conv_lhs => rw [← mfderiv_tangentialVector_add_immersionNormalPart hφ x w]
  rw [norm_add_sq_real, horth, mul_zero, add_zero, hφ.norm_mfderiv]

section SmoothProjections

variable [IsManifold I ∞ M] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Smoothness of `y ↦ tangentialVector I J φ y (W y)` for a smooth section `W` of `φ *ᵖ TN`. -/
theorem contMDiffOn_tangentialVector_apply (φ : C^∞⟮I, M; J, N⟯) {U : Set M} (hU : IsOpen U)
    {W : Π y : M, TangentSpace J (φ y)}
    (hW : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)) U) :
    CMDiff[U] ∞ (T% (fun y ↦ tangentialVector I J φ y (W y))) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  intro x hx
  have hWx : ContMDiffAt I (J.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F (φ y) (W y)) x :=
    ((Bundle.Pullback.contMDiffAt_iff φ φ.contMDiff.contMDiffAt).mp
      ((hW x hx).contMDiffAt (hU.mem_nhds hx))).2
  refine ContMDiffAt.contMDiffWithinAt <|
    ((φ.contMDiff.contMDiffAt (x := x)).mfderiv_adjoint_apply hWx).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ congrArg (TotalSpace.mk' E y) ?_)
  exact congrArg (fun L : TangentSpace J (φ y) →ₗ[ℝ] TangentSpace I y ↦ L (W y))
    (ContinuousLinearMap.adjoint_toLinearMap (mfderiv I J φ y)).symm

/-- Smoothness of `y ↦ tangentialPart I J φ y (W y)` along a `C^∞` isometric immersion `φ`. -/
theorem contMDiffOn_tangentialPart_apply {φ : C^∞⟮I, M; J, N⟯}
    (hφ : IsIsometricImmersion I J ∞ φ) {U : Set M} (hU : IsOpen U)
    {W : Π y : M, TangentSpace J (φ y)}
    (hW : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (tangentialPart I J φ y (W y))) U := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have htan := (φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn
    (contMDiffOn_tangentialVector_apply φ hU hW)
  have hpb : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (mfderiv I J φ y (tangentialVector I J φ y (W y)))) U := fun y hy ↦
    ((Bundle.Pullback.contMDiffAt_iff φ φ.contMDiff.contMDiffAt).mpr
      ⟨contMDiffAt_id, (htan y hy).contMDiffAt (hU.mem_nhds hy)⟩).contMDiffWithinAt
  exact hpb.congr fun y _ ↦ congrArg
    (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
    (mfderiv_tangentialVector_eq_tangentialPart hφ y (W y)).symm

/-- Smoothness of `y ↦ immersionNormalPart I J φ y (W y)` along a `C^∞` isometric immersion. -/
theorem contMDiffOn_immersionNormalPart_apply {φ : C^∞⟮I, M; J, N⟯}
    (hφ : IsIsometricImmersion I J ∞ φ) {U : Set M} (hU : IsOpen U)
    {W : Π y : M, TangentSpace J (φ y)}
    (hW : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (immersionNormalPart I J φ y (W y))) U :=
  (hW.sub_section (contMDiffOn_tangentialPart_apply hφ hU hW)).congr fun y _ ↦ congrArg
    (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
    (immersionNormalPart_eq_sub_tangentialPart (φ : M → N) y (W y))

end SmoothProjections

end TangentialLift

end Projections

/-! ### 2. Normal sections and normal connection calculus -/

section NormalCalculus

section NormalSections

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A section `V : Π y : M, TangentSpace J (φ y)` along `φ : M → N` is a **normal section** if
`V y ∈ (range (dφ_y))ᗮ` at every point `y : M`. -/
def IsNormalSection (φ : M → N) (V : Π y : M, TangentSpace J (φ y)) : Prop :=
  ∀ y : M, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ

variable {I J}

theorem isNormalSection_def (φ : M → N) (V : Π y : M, TangentSpace J (φ y)) :
    IsNormalSection I J φ V ↔ ∀ y : M, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ :=
  by rfl
@[simp, grind =] theorem isNormalSection_iff {φ : M → N} {V : Π y : M, TangentSpace J (φ y)} :
    IsNormalSection I J φ V ↔ ∀ y : M, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ :=
  by rfl
theorem isNormalSection_zero (φ : M → N) :
    IsNormalSection I J φ (0 : Π y : M, TangentSpace J (φ y)) := fun _ ↦ Submodule.zero_mem _
theorem IsNormalSection.add {φ : M → N} {V W : Π y : M, TangentSpace J (φ y)}
    (hV : IsNormalSection I J φ V) (hW : IsNormalSection I J φ W) : IsNormalSection I J φ (V + W) :=
  fun y ↦ Submodule.add_mem _ (hV y) (hW y)
theorem IsNormalSection.neg {φ : M → N} {V : Π y : M, TangentSpace J (φ y)}
    (hV : IsNormalSection I J φ V) : IsNormalSection I J φ (-V) :=
  fun y ↦ Submodule.neg_mem _ (hV y)
theorem IsNormalSection.sub {φ : M → N} {V W : Π y : M, TangentSpace J (φ y)}
    (hV : IsNormalSection I J φ V) (hW : IsNormalSection I J φ W) : IsNormalSection I J φ (V - W) :=
  fun y ↦ Submodule.sub_mem _ (hV y) (hW y)
theorem IsNormalSection.smul {φ : M → N} (f : M → ℝ) {V : Π y : M, TangentSpace J (φ y)}
    (hV : IsNormalSection I J φ V) : IsNormalSection I J φ (f • V) :=
  fun y ↦ Submodule.smul_mem _ (f y) (hV y)
theorem IsNormalSection.inner_mfderiv_eq_zero {φ : M → N} {V : Π y : M, TangentSpace J (φ y)}
    (hV : IsNormalSection I J φ V) (y : M) (u : TangentSpace I y) :
    inner ℝ (V y) (mfderiv I J φ y u) = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ u) (hV y)
end NormalSections

section NormalSectionProj

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

theorem IsNormalSection.tangentialPart_eq_zero {φ : M → N} {V : Π y : M, TangentSpace J (φ y)}
    (hV : IsNormalSection I J φ V) (y : M) : tangentialPart I J φ y (V y) = 0 :=
  tangentialPart_of_mem_orthogonal (hV y)
theorem IsNormalSection.immersionNormalPart_eq {φ : M → N} {V : Π y : M, TangentSpace J (φ y)}
    (hV : IsNormalSection I J φ V) (y : M) : immersionNormalPart I J φ y (V y) = V y :=
  immersionNormalPart_of_mem_orthogonal (hV y)
theorem isNormalSection_immersionNormalPart (φ : M → N) (V : Π y : M, TangentSpace J (φ y)) :
    IsNormalSection I J φ (fun y ↦ immersionNormalPart I J φ y (V y)) :=
  fun y ↦ immersionNormalPart_mem_orthogonal φ y (V y)
theorem isNormalSection_manifoldSecondFundamentalForm
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [FiniteDimensional ℝ F] [IsManifold J 2 N]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    (φ : M → N) (X Y : Π y : M, TangentSpace I y) :
    IsNormalSection I J φ (fun y ↦ manifoldSecondFundamentalForm I J φ y (X y) (Y y)) :=
  fun y ↦ manifoldSecondFundamentalForm_mem_orthogonal φ y (X y) (Y y)

end NormalSectionProj

section NormalCovDerivCalculus

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

variable {I J} in
/-- Evaluating `normalCovDeriv` along a vector field yields a normal section. -/
theorem normalCovDeriv_isNormalSection {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    (φ : K) (V : Π y : M, TangentSpace J (φ y)) (X : Π y : M, TangentSpace I y) :
    IsNormalSection I J (φ : M → N) (fun y ↦ normalCovDeriv I J φ V y (X y)) :=
  fun y ↦ normalCovDeriv_mem_orthogonal φ V y (X y)

/-- A section `V : Π y : M, TangentSpace J (φ y)` along `φ` is **normal parallel** if
`normalCovDeriv I J φ V x u = 0` for all `x : M` and `u : TangentSpace I x`. -/
def IsNormalParallel {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K)
    (V : Π y : M, TangentSpace J (φ y)) : Prop :=
  ∀ (x : M) (u : TangentSpace I x), normalCovDeriv I J φ V x u = 0

variable {I J}

theorem isNormalParallel_def {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K)
    (V : Π y : M, TangentSpace J (φ y)) :
    IsNormalParallel I J φ V ↔
      ∀ (x : M) (u : TangentSpace I x), normalCovDeriv I J φ V x u = 0 := by rfl
@[simp, grind =] theorem isNormalParallel_iff {K : Type*} [FunLike K M N]
    [ContinuousMapClass K M N] {φ : K} {V : Π y : M, TangentSpace J (φ y)} :
    IsNormalParallel I J φ V ↔
      ∀ (x : M) (u : TangentSpace I x), normalCovDeriv I J φ V x u = 0 := by rfl

@[simp] theorem normalCovDeriv_zero_section {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    (φ : K) (x : M) (u : TangentSpace I x) :
    normalCovDeriv I J φ (0 : Π y : M, TangentSpace J (φ y)) x u = 0 := by
  let cov := (leviCivitaConnection J N).pullback I φ
  let s₀ : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := 0
  have hz : (cov s₀ x u : TangentSpace J (φ x)) = 0 :=
    congrArg (fun S ↦ (S x u : TangentSpace J (φ x))) cov.zero
  rw [normalCovDeriv_def, pullbackCovDeriv_def]
  change (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
      (cov s₀ x u : TangentSpace J (φ x)) = 0
  rw [hz]; exact map_zero _

theorem isNormalParallel_zero {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K) :
    IsNormalParallel I J φ (0 : Π y : M, TangentSpace J (φ y)) :=
  fun x u ↦ normalCovDeriv_zero_section φ x u

/-- Additivity of `normalCovDeriv` in the section argument at a point of differentiability. -/
theorem normalCovDeriv_add_section
    {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K) {x : M}
    {V W : Π y : M, TangentSpace J (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)) x)
    (u : TangentSpace I x) :
    normalCovDeriv I J φ (V + W) x u =
      normalCovDeriv I J φ V x u + normalCovDeriv I J φ W x u := by
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let cov := (leviCivitaConnection J N).pullback I φ
  let V' : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
  let W' : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := W
  have heq : (V + W : Π y : M, TangentSpace J (φ y)) = V' + W' := funext fun _ ↦ rfl
  have hadd := congrArg (fun L : TangentSpace I x →L[ℝ] ((φ : M → N) *ᵖ (TangentSpace J)) x ↦
      (L u : TangentSpace J (φ x))) (cov.isCovariantDerivativeOnUniv.add hV hW)
  rw [normalCovDeriv_def, normalCovDeriv_def, normalCovDeriv_def,
    pullbackCovDeriv_def, pullbackCovDeriv_def, pullbackCovDeriv_def]
  change (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
      (cov (V + W : Π y : M, TangentSpace J (φ y)) x u : TangentSpace J (φ x)) =
    (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
        (cov V' x u : TangentSpace J (φ x)) +
      (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
        (cov W' x u : TangentSpace J (φ x))
  rw [heq, hadd]
  exact map_add ((LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection) _ _

/-- General Leibniz rule for `normalCovDeriv` of `f • V` without assuming normality of `V`. -/
theorem normalCovDeriv_smul_section_general
    {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K) {x : M}
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (u : TangentSpace I x) :
    normalCovDeriv I J φ (f • V) x u =
      mvfderiv I f x u • immersionNormalPart I J φ x (V x) +
        f x • normalCovDeriv I J φ V x u := by
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let cov := (leviCivitaConnection J N).pullback I φ
  let V' : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
  have heq : (f • V : Π y : M, TangentSpace J (φ y)) = f • V' := funext fun _ ↦ rfl
  have h1' : (cov (f • V') x u : ((φ : M → N) *ᵖ (TangentSpace J)) x) =
      f x • cov V' x u + mvfderiv I f x u • V' x := by
    have h1 := congrArg (fun L : TangentSpace I x →L[ℝ] ((φ : M → N) *ᵖ (TangentSpace J)) x ↦
        L u) (cov.isCovariantDerivativeOnUniv.leibniz (σ := V') hV hf)
    rw [h1, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  let cFV : TangentSpace J (φ x) := cov (f • V') x u
  let cV : TangentSpace J (φ x) := cov V' x u
  have hpt : cFV = f x • cV + mvfderiv I f x u • V x :=
    congrArg (fun z : ((φ : M → N) *ᵖ (TangentSpace J)) x ↦ (z : TangentSpace J (φ x))) h1'
  rw [normalCovDeriv_def, normalCovDeriv_def, pullbackCovDeriv_def, pullbackCovDeriv_def]
  change (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
      (cov (f • V : Π y : M, TangentSpace J (φ y)) x u : TangentSpace J (φ x)) =
    mvfderiv I f x u • immersionNormalPart I J φ x (V x) +
      f x • (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection cV
  rw [heq]
  change (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection cFV = _
  rw [hpt, map_add, map_smul, map_smul, immersionNormalPart_def, add_comm]

/-- **Leibniz rule for the normal connection** on a normal section `V`:
`∇^⊥_u (f • V) = (df_x u) • V(x) + f(x) • ∇^⊥_u V`. -/
theorem normalCovDeriv_smul_section
    {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K) {x : M}
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hV_norm : V x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ)
    (u : TangentSpace I x) :
    normalCovDeriv I J φ (f • V) x u =
      mvfderiv I f x u • V x + f x • normalCovDeriv I J φ V x u := by
  rw [normalCovDeriv_smul_section_general φ hf hV u, immersionNormalPart_of_mem_orthogonal hV_norm]

theorem IsNormalParallel.add
    {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] {φ : K}
    {V W : Π y : M, TangentSpace J (φ y)}
    (hV_d : ∀ x, MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hW_d : ∀ x, MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)) x)
    (hV : IsNormalParallel I J φ V) (hW : IsNormalParallel I J φ W) :
    IsNormalParallel I J φ (V + W) := fun x u ↦ by
  rw [normalCovDeriv_add_section φ (hV_d x) (hW_d x) u, hV x u, hW x u, add_zero]

theorem IsNormalParallel.smul_const
    {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] {φ : K}
    (c : ℝ) {V : Π y : M, TangentSpace J (φ y)}
    (hV_d : ∀ x, MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hV : IsNormalParallel I J φ V) :
    IsNormalParallel I J φ (fun y ↦ c • V y) := fun x u ↦ by
  rw [show (fun y ↦ c • V y) = (fun _ : M ↦ c) • V from rfl,
    normalCovDeriv_smul_section_general φ mdifferentiableAt_const (hV_d x) u,
    mvfderiv_const, zero_apply, zero_smul, zero_add, hV x u, smul_zero]

/-- **Metric compatibility of the normal connection**: for differentiable sections `V, W` of
`φ *ᵖ TN` that are normal at `x`,
`u ⟪V, W⟫ = ⟪∇^⊥_u V, W(x)⟫ + ⟪V(x), ∇^⊥_u W⟫`. -/
theorem mvfderiv_inner_eq_normalCovDeriv
    (φ : C^∞⟮I, M; J, N⟯) {x : M} {V W : Π y : M, TangentSpace J (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)) x)
    (hV_norm : V x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ)
    (hW_norm : W x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ inner ℝ (V y) (W y)) x u =
      inner ℝ (normalCovDeriv I J φ V x u) (W x) +
        inner ℝ (V x) (normalCovDeriv I J φ W x u) := by
  have : ContMDiffVectorBundle 1 F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := (leviCivitaConnection J N).pullback I φ
  let V' : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
  let W' : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := W
  have hmetric := (isMetricCompatible_leviCivitaConnection J).pullback φ
    (φ.contMDiff.mdifferentiable (by simp))
  have hm := hmetric.mvfderiv_inner_eq (V := ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)))
    (σ := V') (τ := W') (fun _ ↦ u) hV hW
  have h1 : inner ℝ (pullbackCovDeriv I J φ V x u) (W x) =
      inner ℝ (normalCovDeriv I J φ V x u) (W x) := by
    have hs := tangentialPart_add_immersionNormalPart (I := I) (J := J) (φ : M → N) x
      (pullbackCovDeriv I J φ V x u)
    rw [← hs, inner_add_left, Submodule.inner_right_of_mem_orthogonal
      (tangentialPart_mem_range (φ : M → N) x _) hW_norm,
      zero_add, normalCovDeriv_def, immersionNormalPart_def]
  have h2 : inner ℝ (V x) (pullbackCovDeriv I J φ W x u) =
      inner ℝ (V x) (normalCovDeriv I J φ W x u) := by
    have hs := tangentialPart_add_immersionNormalPart (I := I) (J := J) (φ : M → N) x
      (pullbackCovDeriv I J φ W x u)
    rw [← hs, inner_add_right, Submodule.inner_left_of_mem_orthogonal
      (tangentialPart_mem_range (φ : M → N) x _) hV_norm,
      zero_add, normalCovDeriv_def, immersionNormalPart_def]
  have hfun : (fun y ↦ inner ℝ (V y) (W y)) = fun y ↦ inner ℝ (V' y) (W' y) := funext fun _ ↦ rfl
  have hr1 : inner ℝ (pullbackCovDeriv I J φ V x u) (W x) = inner ℝ (cov V' x u) (W' x) := by
    rw [pullbackCovDeriv_def]; rfl
  have hr2 : inner ℝ (V x) (pullbackCovDeriv I J φ W x u) = inner ℝ (V' x) (cov W' x u) := by
    rw [pullbackCovDeriv_def]; rfl
  rw [← h1, ← h2, hr1, hr2, hfun]; exact hm

/-- **Full Gauss--Weingarten splitting** for a decomposed section `V = dφ(V_tan) + V_norm`:
$$\bar{\nabla}_u V
  = d\varphi_x\bigl(\nabla^M_u V_{\mathrm{tan}} - A_{V_{\mathrm{norm}}(x)} u\bigr) +
      \bigl(\mathrm{II}_\varphi(x)(u, V_{\mathrm{tan}}(x)) +
        \nabla^\perp_u V_{\mathrm{norm}}\bigr).$$
-/
theorem pullback_leviCivitaConnection_of_tangential_add_normal [I.Boundaryless] [T2Space M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) {x : M}
    {V_tan : Π y : M, TangentSpace I y} (hV_tan : MDiffAt (T% V_tan) x)
    {V_norm : Π y : M, TangentSpace J (φ y)}
    (hV_norm : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (V_norm y)) x)
    (hV_orth : ∀ᶠ y in 𝓝 x, V_norm y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    (u : TangentSpace I x) :
    pullbackCovDeriv I J φ (fun y ↦ mfderiv I J φ y (V_tan y) + V_norm y) x u =
      mfderiv I J φ x
          (leviCivitaConnection I M V_tan x u - immersionShapeOperator I J φ x (V_norm x) u) +
        (manifoldSecondFundamentalForm I J φ x u (V_tan x) +
          normalCovDeriv I J φ V_norm x u) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let cov := (leviCivitaConnection J N).pullback I φ
  let s_tan : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J φ y (V_tan y)
  let s_norm : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V_norm
  have hs_tan : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (s_tan y)) x := by
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    let e_N := trivializationAt F (TangentSpace J) (φ x)
    have hmem_chart : φ x ∈ (chartAt H' (φ x)).source := mem_chart_source H' (φ x)
    let ψ : M → F := extChartAt J (φ x) ∘ φ
    have hψ : ContMDiffAt I 𝓘(ℝ, F) 2 ψ x :=
      (contMDiffAt_extChartAt' (I := J) (n := 2) hmem_chart).comp x
        (φ.contMDiff.contMDiffAt.of_le (by simp))
    have hψV := TauCeti.mdifferentiableAt_mvfderiv_apply hψ (by simp) hV_tan
    rw [mdifferentiableAt_section_iff]
    refine hψV.congr_of_eventuallyEq ?_
    filter_upwards [(φ.contMDiff.continuous.continuousAt).preimage_mem_nhds
      ((chartAt H' (φ x)).open_source.mem_nhds hmem_chart)] with y hy_ch
    have hy_b : φ y ∈ e_N.baseSet := by simpa [e_N] using hy_ch
    change (e_N ⟨φ y, mfderiv I J φ y (V_tan y)⟩).2 = mvfderiv I ψ y (V_tan y)
    rw [← e_N.continuousLinearMapAt_apply_of_mem ℝ hy_b,
      TangentBundle.continuousLinearMapAt_trivializationAt hy_ch]
    exact (mfderiv_comp_apply y (mdifferentiableAt_extChartAt hy_ch)
      (φ.contMDiff.mdifferentiable (by simp) y) (V_tan y)).symm
  have heq : (fun y ↦ mfderiv I J φ y (V_tan y) + V_norm y) = s_tan + s_norm := funext fun _ ↦ rfl
  have hadd := congrArg (fun L : TangentSpace I x →L[ℝ] ((φ : M → N) *ᵖ (TangentSpace J)) x ↦
      (L u : TangentSpace J (φ x)))
    (cov.isCovariantDerivativeOnUniv.add (σ := s_tan) (σ' := s_norm) hs_tan hV_norm)
  rw [add_apply] at hadd
  have hadd' : (cov (s_tan + s_norm) x u : TangentSpace J (φ x)) =
      pullbackCovDeriv I J φ s_tan x u + pullbackCovDeriv I J φ V_norm x u := by
    rw [pullbackCovDeriv_def, pullbackCovDeriv_def]; exact hadd
  have hgauss := pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
    (hφ.of_le (by simp)) hV_tan u
  have hwein := pullback_leviCivitaConnection_normal_eq_weingarten hφ hV_norm hV_orth u
  rw [pullbackCovDeriv_def]
  change (cov (fun y ↦ mfderiv I J φ y (V_tan y) + V_norm y) x u : TangentSpace J (φ x)) = _
  rw [heq, hadd', hgauss, hwein, map_sub]; abel

end NormalCovDerivCalculus

end NormalCalculus

/-! ### 3. Umbilicity and shape-operator characterizations -/

section Umbilicity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [T2Space M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- A normal vector `ξ ∈ T_{φ x} N` is an **umbilical direction** of `φ : M → N` at `x` if its
shape operator `A_ξ` is a scalar multiple of the identity on `T_x M`. -/
def IsUmbilicalDirectionAt (φ : M → N) (x : M) (ξ : TangentSpace J (φ x)) : Prop :=
  ∃ μ : ℝ, immersionShapeOperator I J φ x ξ = μ • LinearMap.id

/-- A section `ξ : Π y : M, TangentSpace J (φ y)` is an **umbilical direction** along `φ` if
`ξ x` is an umbilical direction at every point `x : M`. -/
def IsUmbilicalDirection (φ : M → N) (ξ : Π y : M, TangentSpace J (φ y)) : Prop :=
  ∀ x : M, IsUmbilicalDirectionAt I J φ x (ξ x)

/-- A map `φ : M → N` is **totally umbilical at `x`** if every normal vector
`ξ ∈ (range (dφ_x))ᗮ` is an umbilical direction at `x`. -/
def IsTotallyUmbilicalAt (φ : M → N) (x : M) : Prop :=
  ∀ ξ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ,
    IsUmbilicalDirectionAt I J φ x ξ

/-- A map `φ : M → N` is **totally umbilical** if it is totally umbilical at every `x : M`. -/
def IsTotallyUmbilical (φ : M → N) : Prop := ∀ x : M, IsTotallyUmbilicalAt I J φ x

variable {I J}

theorem isUmbilicalDirectionAt_def (φ : M → N) (x : M) (ξ : TangentSpace J (φ x)) :
    IsUmbilicalDirectionAt I J φ x ξ ↔
      ∃ μ : ℝ, immersionShapeOperator I J φ x ξ = μ • LinearMap.id := by rfl
@[simp, grind =] theorem isUmbilicalDirectionAt_iff {φ : M → N} {x : M} {ξ : TangentSpace J (φ x)} :
    IsUmbilicalDirectionAt I J φ x ξ ↔
      ∃ μ : ℝ, immersionShapeOperator I J φ x ξ = μ • LinearMap.id := by rfl
theorem isUmbilicalDirection_def (φ : M → N) (ξ : Π y : M, TangentSpace J (φ y)) :
    IsUmbilicalDirection I J φ ξ ↔ ∀ x : M, IsUmbilicalDirectionAt I J φ x (ξ x) := by rfl
@[simp, grind =] theorem isUmbilicalDirection_iff {φ : M → N}
    {ξ : Π y : M, TangentSpace J (φ y)} :
    IsUmbilicalDirection I J φ ξ ↔ ∀ x : M, IsUmbilicalDirectionAt I J φ x (ξ x) := by rfl
theorem isTotallyUmbilicalAt_def (φ : M → N) (x : M) :
    IsTotallyUmbilicalAt I J φ x ↔ ∀ ξ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ,
      IsUmbilicalDirectionAt I J φ x ξ := by rfl
@[simp, grind =] theorem isTotallyUmbilicalAt_iff {φ : M → N} {x : M} :
    IsTotallyUmbilicalAt I J φ x ↔ ∀ ξ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ,
      IsUmbilicalDirectionAt I J φ x ξ := by rfl
theorem isTotallyUmbilical_def (φ : M → N) :
    IsTotallyUmbilical I J φ ↔ ∀ x : M, IsTotallyUmbilicalAt I J φ x := by rfl
@[simp, grind =] theorem isTotallyUmbilical_iff {φ : M → N} :
    IsTotallyUmbilical I J φ ↔ ∀ x : M, IsTotallyUmbilicalAt I J φ x := by rfl
theorem isUmbilicalDirectionAt_zero (φ : M → N) (x : M) :
    IsUmbilicalDirectionAt I J φ x 0 := ⟨0, by simp⟩
theorem IsUmbilicalDirectionAt.add {φ : M → N} {x : M} {ξ₁ ξ₂ : TangentSpace J (φ x)}
    (h₁ : IsUmbilicalDirectionAt I J φ x ξ₁) (h₂ : IsUmbilicalDirectionAt I J φ x ξ₂) :
    IsUmbilicalDirectionAt I J φ x (ξ₁ + ξ₂) := by
  rcases h₁ with ⟨μ₁, hμ₁⟩; rcases h₂ with ⟨μ₂, hμ₂⟩
  exact ⟨μ₁ + μ₂, by rw [immersionShapeOperator_add, hμ₁, hμ₂, add_smul]⟩
theorem IsUmbilicalDirectionAt.smul {φ : M → N} {x : M} (c : ℝ) {ξ : TangentSpace J (φ x)}
    (h : IsUmbilicalDirectionAt I J φ x ξ) : IsUmbilicalDirectionAt I J φ x (c • ξ) := by
  rcases h with ⟨μ, hμ⟩
  exact ⟨c * μ, by rw [immersionShapeOperator_smul, hμ, mul_smul]⟩

/-- Bilinear inner-product characterization of an umbilical direction at a $C^2$ point. -/
theorem isUmbilicalDirectionAt_iff_inner {φ : M → N} {x : M}
    (hφ : ContMDiffAt I J 2 φ x) (ξ : TangentSpace J (φ x)) :
    IsUmbilicalDirectionAt I J φ x ξ ↔
      ∃ μ : ℝ, ∀ u w : TangentSpace I x,
        inner ℝ (manifoldSecondFundamentalForm I J φ x u w) ξ = μ * inner ℝ u w := by
  rw [isUmbilicalDirectionAt_iff]
  refine exists_congr fun μ ↦ ⟨fun h u w ↦ ?_, fun h ↦ ?_⟩
  · rw [← inner_immersionShapeOperator_apply hφ, h, LinearMap.smul_apply, LinearMap.id_apply,
      real_inner_smul_left]
  · refine ((eq_immersionShapeOperator_iff hφ).2 fun u w ↦ ?_).symm
    rw [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left, h u w]

/-- **Automatic smoothness of an umbilical factor**: if $0 < \dim M$ and $\xi$ is a smooth
section of $\varphi^* TN$ on an open set $U$ satisfying $A_{\xi(y)} = \mu(y)\,\mathrm{Id}$ on $U$,
then $\mu$ is $C^\infty$ on $U$. -/
theorem contMDiffOn_umbilicalFactor (hm : 0 < Module.finrank ℝ E)
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {U : Set M} (hU : IsOpen U) {ξ : Π y : M, TangentSpace J (φ y)}
    (hξ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (ξ y)) U)
    {μ : M → ℝ}
    (hμ : ∀ y ∈ U, immersionShapeOperator I J φ y (ξ y) = μ y • LinearMap.id) :
    ContMDiffOn I 𝓘(ℝ) ∞ μ U := by
  classical
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine contMDiffOn_of_locally_contMDiffOn fun x₀ _ ↦ ?_
  let eM := trivializationAt E (TangentSpace I : M → Type _) x₀
  let U' : Set M := U ∩ eM.baseSet
  let bM := Module.finBasis ℝ E
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hm⟩
  let X₀ : Π y : M, TangentSpace I y :=
    fun y ↦ if hy : y ∈ eM.baseSet then eM.orthonormalBasis bM ⟨y, hy⟩ i₀ else 0
  have hX₀ : CMDiff[U'] ∞ (T% X₀) :=
    (eM.contMDiffOn_orthonormalBasis bM i₀).mono inter_subset_right
  have hA := contMDiffOn_immersionShapeOperator_apply hφ (hU.inter eM.open_baseSet)
    (hξ.mono inter_subset_left) hX₀
  have hinner : ContMDiffOn I 𝓘(ℝ) ∞
      (fun y ↦ inner ℝ (immersionShapeOperator I J φ y (ξ y) (X₀ y)) (X₀ y)) U' :=
    ContMDiffOn.inner_bundle (IB := I) (n := ∞) (F := E)
      (E := fun y : M ↦ TangentSpace I y) hA hX₀
  refine ⟨eM.baseSet, eM.open_baseSet, FiberBundle.mem_baseSet_trivializationAt' x₀,
    hinner.congr fun y hy ↦ ?_⟩
  have hX₀_norm : ‖X₀ y‖ = 1 := by
    simp only [X₀, hy.2, ↓reduceDIte]
    exact (eM.orthonormalBasis bM ⟨y, hy.2⟩).orthonormal.1 i₀
  rw [hμ y hy.1, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hX₀_norm, one_pow, mul_one]

/-- When $0 < \dim M$ and `[J.Boundaryless]`, any umbilical factor $\mu$ of $\xi$ satisfies
$\mu(y) = \langle \mathbf{H}(y), \xi(y) \rangle$. -/
theorem umbilicalFactor_eq_inner_meanCurvatureVector [J.Boundaryless]
    (hm : 0 < Module.finrank ℝ E) {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ)
    {x : M} {ξ : TangentSpace J (φ x)} {μ : ℝ}
    (hμ : immersionShapeOperator I J φ x ξ = μ • LinearMap.id) :
    μ = inner ℝ (meanCurvatureVector I J φ x) ξ := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hm_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum : ∑ i, inner ℝ (immersionShapeOperator I J φ x ξ (b i)) (b i) =
      inner ℝ (tensionField I J φ x) ξ := by
    rw [tensionField_eq_sum_secondFundamentalForm hφ x b, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦
      inner_immersionShapeOperator_apply (hφ.contMDiff.contMDiffAt) ξ (b i) (b i)
  have htr : ∑ i, inner ℝ (immersionShapeOperator I J φ x ξ (b i)) (b i) =
      (Module.finrank ℝ E : ℝ) * μ := by
    have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        inner ℝ (immersionShapeOperator I J φ x ξ (b i)) (b i) = μ := by
      rw [hμ, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [TauCeti.finrank_tangentSpace (I := I) x]
  rw [Manifold.meanCurvatureVector_def, real_inner_smul_left, ← hsum, htr,
    inv_mul_cancel_left₀ hm_ne]

/-- Existential smooth umbilical factor on an open set `U` when `0 < finrank ℝ E`. -/
theorem exists_contMDiffOn_umbilicalFactor (hm : 0 < Module.finrank ℝ E)
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {U : Set M} (hU : IsOpen U) {ξ : Π y : M, TangentSpace J (φ y)}
    (hξ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (ξ y)) U)
    (humb : ∀ y ∈ U, IsUmbilicalDirectionAt I J φ y (ξ y)) :
    ∃ μ : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ μ U ∧
      ∀ y ∈ U, immersionShapeOperator I J φ y (ξ y) = μ y • LinearMap.id := by
  classical
  choose μraw hμraw using fun y (hy : y ∈ U) ↦ humb y hy
  let μ : M → ℝ := fun y ↦ if hy : y ∈ U then μraw y hy else 0
  have hμeq : ∀ y ∈ U, immersionShapeOperator I J φ y (ξ y) = μ y • LinearMap.id := fun y hy ↦ by
    simp only [μ, hy]; exact hμraw y hy
  exact ⟨μ, contMDiffOn_umbilicalFactor hm hφ hU hξ hμeq, hμeq⟩

omit [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsManifold J ∞ N] [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
private lemma eq_smul_of_finrank_orthogonal_eq_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {K : Submodule ℝ V}
    (hdim : Module.finrank ℝ Kᗮ = 1) {ξ : V} (hξ_mem : ξ ∈ Kᗮ) (hξ_ne : ξ ≠ 0)
    {η : V} (hη : η ∈ Kᗮ) : ∃ c : ℝ, η = c • ξ := by
  have hξ_sub : (⟨ξ, hξ_mem⟩ : Kᗮ) ≠ 0 := fun h ↦ hξ_ne (congrArg Subtype.val h)
  have htop : (ℝ ∙ (⟨ξ, hξ_mem⟩ : Kᗮ)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hξ_sub, hdim])
  obtain ⟨c, hc⟩ :=
    Submodule.mem_span_singleton.mp (show (⟨η, hη⟩ : Kᗮ) ∈ _ by rw [htop]; trivial)
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- **Codimension-one umbilicity upgrade**: if $\dim N = \dim M + 1$ and there exists a nonzero
normal vector $\xi$ that is an umbilical direction at $x$, then $\varphi$ is totally umbilical at
$x$. -/
theorem isTotallyUmbilicalAt_of_codim_one {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I J r φ) (x : M)
    (hcodim : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    {ξ : TangentSpace J (φ x)}
    (hξ_mem : ξ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ)
    (hξ_ne : ξ ≠ 0) (hξ_umb : IsUmbilicalDirectionAt I J φ x ξ) :
    IsTotallyUmbilicalAt I J φ x := by
  let K := LinearMap.range (mfderiv I J φ x).toLinearMap
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  rw [LinearMap.finrank_range_of_inj (hφ.mfderiv_injective x),
    TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace, hcodim] at hsum
  have hdim : Module.finrank ℝ Kᗮ = 1 := by omega
  intro η hη
  obtain ⟨c, rfl⟩ := eq_smul_of_finrank_orthogonal_eq_one hdim hξ_mem hξ_ne hη
  exact hξ_umb.smul c

/-- Global codimension-one umbilicity upgrade from a nowhere-zero normal umbilical section. -/
theorem isTotallyUmbilical_of_codim_one {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I J r φ)
    (hcodim : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    {ξ : Π y : M, TangentSpace J (φ y)}
    (hξ_norm : IsNormalSection I J φ ξ) (hξ_ne : ∀ y : M, ξ y ≠ 0)
    (hξ_umb : IsUmbilicalDirection I J φ ξ) :
    IsTotallyUmbilical I J φ :=
  fun x ↦ isTotallyUmbilicalAt_of_codim_one hφ x hcodim (hξ_norm x) (hξ_ne x) (hξ_umb x)

/-- Characterization of pointwise total umbilicity by existence of a normal curvature vector
$\eta \in (d\varphi_x(T_x M))^\perp$ with
$\mathrm{II}_\varphi(x)(u, w) = \langle u, w \rangle \eta$. -/
theorem isTotallyUmbilicalAt_iff_exists_secondFundamentalForm_eq
    {φ : M → N} {x : M} (hφ : ContMDiffAt I J 2 φ x) :
    IsTotallyUmbilicalAt I J φ x ↔
      ∃ η ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ,
        ∀ u w : TangentSpace I x,
          manifoldSecondFundamentalForm I J φ x u w = inner ℝ u w • η := by
  constructor
  · intro humb
    by_cases hm : Module.finrank ℝ E = 0
    · have : Subsingleton (TangentSpace I x) := by
        rw [← Module.finrank_zero_iff (R := ℝ) (M := TangentSpace I x),
          TauCeti.finrank_tangentSpace]; exact hm
      refine ⟨0, Submodule.zero_mem _, fun u _ ↦ ?_⟩
      simp [Subsingleton.elim u 0, manifoldSecondFundamentalForm_zero_left hφ]
    · have hm_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      set b := stdOrthonormalBasis ℝ (TangentSpace I x)
      let η : TangentSpace J (φ x) :=
        (Module.finrank ℝ E : ℝ)⁻¹ • ∑ i, manifoldSecondFundamentalForm I J φ x (b i) (b i)
      have hη_mem : η ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ :=
        Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ ↦
          manifoldSecondFundamentalForm_mem_orthogonal φ x _ _)
      refine ⟨η, hη_mem, fun u w ↦ ?_⟩
      let diff := manifoldSecondFundamentalForm I J φ x u w - inner ℝ u w • η
      have hdiff_mem : diff ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ :=
        Submodule.sub_mem _ (manifoldSecondFundamentalForm_mem_orthogonal φ x u w)
          (Submodule.smul_mem _ _ hη_mem)
      obtain ⟨μ, hμ⟩ := (isUmbilicalDirectionAt_iff_inner hφ diff).mp (humb diff hdiff_mem)
      have hsum : ∑ i, inner ℝ (manifoldSecondFundamentalForm I J φ x (b i) (b i)) diff =
          (Module.finrank ℝ E : ℝ) * μ := by
        have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
            inner ℝ (manifoldSecondFundamentalForm I J φ x (b i) (b i)) diff = μ := by
          rw [hμ, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
        simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [TauCeti.finrank_tangentSpace (I := I) x]
      have hη_inner : inner ℝ η diff = μ := by
        rw [real_inner_smul_left, sum_inner, hsum, inv_mul_cancel_left₀ hm_ne]
      have h0 : inner ℝ diff diff = 0 := by
        rw [real_inner_comm diff, inner_sub_left, hμ u w, real_inner_smul_left, hη_inner]; ring
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  · rintro ⟨η, _, hη⟩ ξ _
    rw [isUmbilicalDirectionAt_iff_inner hφ]
    exact ⟨inner ℝ η ξ, fun u w ↦ by rw [hη u w, real_inner_smul_left, mul_comm]⟩

/-- **Mean-curvature characterization of total umbilicity**: when `0 < finrank ℝ E` and
`[J.Boundaryless]`, a `C^2` isometric immersion `φ` is totally umbilical at `x` iff
`II_φ(x)(u, w) = ⟪u, w⟫ • meanCurvatureVector I J φ x` for all `u, w`. -/
theorem isTotallyUmbilicalAt_iff_secondFundamentalForm_eq_meanCurvatureVector [J.Boundaryless]
    (hm : 0 < Module.finrank ℝ E) {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ) (x : M) :
    IsTotallyUmbilicalAt I J φ x ↔ ∀ u w : TangentSpace I x,
      manifoldSecondFundamentalForm I J φ x u w = inner ℝ u w • meanCurvatureVector I J φ x := by
  have hφ2 : ContMDiffAt I J 2 φ x := hφ.contMDiff.contMDiffAt
  rw [isTotallyUmbilicalAt_iff_exists_secondFundamentalForm_eq hφ2]
  refine ⟨?_, fun h ↦ ⟨meanCurvatureVector I J φ x, by
    rw [Manifold.meanCurvatureVector_def]
    exact Submodule.smul_mem _ _ (tensionField_mem_orthogonal hφ x), h⟩⟩
  rintro ⟨η, _, hη⟩ u w
  have hm_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hH : meanCurvatureVector I J φ x = η := by
    rw [Manifold.meanCurvatureVector_def, tensionField_eq_sum_secondFundamentalForm hφ x b]
    have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        manifoldSecondFundamentalForm I J φ x (b i) (b i) = η := by
      rw [hη, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, one_smul]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, TauCeti.finrank_tangentSpace (I := I) x, inv_smul_smul₀ hm_ne]
  rw [hH, hη u w]

/-- A $C^2$ map has vanishing second fundamental form at `x` iff every normal shape operator
vanishes at `x`. -/
theorem isTotallyGeodesicAt_iff_immersionShapeOperator_eq_zero {φ : M → N} {x : M}
    (hφ : ContMDiffAt I J 2 φ x) :
    (∀ u w : TangentSpace I x, manifoldSecondFundamentalForm I J φ x u w = 0) ↔
      ∀ ξ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ,
        immersionShapeOperator I J φ x ξ = 0 := by
  refine ⟨fun hII ξ _ ↦ ((eq_immersionShapeOperator_iff hφ).2 fun u w ↦ by
    rw [LinearMap.zero_apply, inner_zero_left, hII u w, inner_zero_left]).symm, fun hA u w ↦ ?_⟩
  have h0 := congrArg (fun L : TangentSpace I x →ₗ[ℝ] TangentSpace I x ↦ inner ℝ (L u) w)
    (hA _ (manifoldSecondFundamentalForm_mem_orthogonal φ x u w))
  rw [inner_immersionShapeOperator_apply hφ, LinearMap.zero_apply, inner_zero_left,
    real_inner_self_eq_norm_sq] at h0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- Vanishing of the second fundamental form at `x` implies total umbilicity at `x`. -/
theorem isTotallyUmbilicalAt_of_secondFundamentalForm_eq_zero {φ : M → N} {x : M}
    (hφ : ContMDiffAt I J 2 φ x)
    (hII : ∀ u w : TangentSpace I x, manifoldSecondFundamentalForm I J φ x u w = 0) :
    IsTotallyUmbilicalAt I J φ x := fun ξ hξ ↦
  ⟨0, by rw [(isTotallyGeodesicAt_iff_immersionShapeOperator_eq_zero hφ).mp hII ξ hξ, zero_smul]⟩

end Umbilicity

/-! ### 4. Full ambient curvature splitting -/

section AmbientCurvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [T2Space M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]
  [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- **Tangential Gauss curvature equation**: for a $C^3$ isometric immersion $\varphi : M \to N$,
$$\bigl(R^N_{\varphi(x)}(d\varphi_x u, d\varphi_x v)\,d\varphi_x w\bigr)^\top
  = d\varphi_x\bigl(R^M_x(u, v)w - A_{\mathrm{II}_\varphi(v, w)} u
      + A_{\mathrm{II}_\varphi(u, w)} v\bigr).$$ -/
theorem tangentialPart_curvatureTensor_ambient_mfderiv {φ : M → N}
    (hφ : IsIsometricImmersion I J 3 φ) (x : M) (u v w : TangentSpace I x) :
    tangentialPart I J φ x
        ((leviCivitaConnection J N).curvatureTensor (φ x)
          (mfderiv I J φ x u) (mfderiv I J φ x v) (mfderiv I J φ x w)) =
      mfderiv I J φ x
        ((leviCivitaConnection I M).curvatureTensor x u v w -
          immersionShapeOperator I J φ x (manifoldSecondFundamentalForm I J φ x v w) u +
          immersionShapeOperator I J φ x (manifoldSecondFundamentalForm I J φ x u w) v) := by
  have hφ2 : ContMDiffAt I J 2 φ x := (hφ.contMDiff.of_le (by norm_num)).contMDiffAt
  rw [tangentialPart_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := LinearMap.range (mfderiv I J φ x).toLinearMap) (LinearMap.mem_range_self _ _) ?_
  rintro _ ⟨z, rfl⟩
  change inner ℝ ((leviCivitaConnection J N).curvatureTensor (φ x) (mfderiv I J φ x u)
      (mfderiv I J φ x v) (mfderiv I J φ x w) - mfderiv I J φ x _) (mfderiv I J φ x z) = 0
  rw [inner_sub_left, hφ.inner_mfderiv, inner_add_left, inner_sub_left,
    inner_immersionShapeOperator_apply hφ2, inner_immersionShapeOperator_apply hφ2,
    inner_curvatureTensor_eq_ambient_add_secondFundamentalForm hφ x u v w z,
    real_inner_comm (manifoldSecondFundamentalForm I J φ x u z)
      (manifoldSecondFundamentalForm I J φ x v w),
    real_inner_comm (manifoldSecondFundamentalForm I J φ x v z)
      (manifoldSecondFundamentalForm I J φ x u w),
    real_inner_comm (mfderiv I J φ x z)]
  ring

/-- **Normal Codazzi curvature equation** for globally smooth vector fields along a $C^\infty$
isometric immersion $\varphi : M \to N$. -/
theorem immersionNormalPart_curvatureTensor_ambient_mfderiv
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) (x : M)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    immersionNormalPart I J φ x
        ((leviCivitaConnection J N).curvatureTensor (φ x)
          (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (mfderiv I J φ x (Z x))) =
      manifoldSecondFundamentalForm I J φ x (X x) (leviCivitaConnection I M Z x (Y x)) -
        manifoldSecondFundamentalForm I J φ x (Y x) (leviCivitaConnection I M Z x (X x)) -
        manifoldSecondFundamentalForm I J φ x (mlieBracket I X Y x) (Z x) +
        normalCovDeriv I J φ
          (fun y ↦ manifoldSecondFundamentalForm I J φ y (Y y) (Z y)) x (X x) -
        normalCovDeriv I J φ
          (fun y ↦ manifoldSecondFundamentalForm I J φ y (X y) (Z y)) x (Y x) := by
  have hφ2x : ContMDiffAt I J 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
  have hcod := codazzi_equation hφ isOpen_univ (Set.mem_univ x)
    hX.contMDiffOn hY.contMDiffOn hZ.contMDiffOn
  have htor : mlieBracket I X Y x =
      leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) :=
    (((CovariantDerivative.torsion_eq_zero_iff _).mp
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I))
      (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)).symm
  have hII_br : manifoldSecondFundamentalForm I J φ x (mlieBracket I X Y x) (Z x) =
      manifoldSecondFundamentalForm I J φ x (leviCivitaConnection I M Y x (X x)) (Z x) -
        manifoldSecondFundamentalForm I J φ x (leviCivitaConnection I M X x (Y x)) (Z x) := by
    rw [htor, sub_eq_add_neg, manifoldSecondFundamentalForm_add_left hφ2x,
      ← neg_one_smul ℝ (leviCivitaConnection I M X x (Y x)),
      manifoldSecondFundamentalForm_smul_left hφ2x, neg_one_smul, sub_eq_add_neg]
  rw [immersionNormalPart_def, hcod, covDerivSecondFundamentalForm_def,
    covDerivSecondFundamentalForm_def, hII_br]
  abel

/-- **Full ambient curvature splitting** for a $C^\infty$ isometric immersion $\varphi : M \to N$
and $C^\infty$ vector fields $X, Y, Z$ on $M$. -/
theorem curvatureTensor_ambient_mfderiv_eq
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) (x : M)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    (leviCivitaConnection J N).curvatureTensor (φ x)
        (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (mfderiv I J φ x (Z x)) =
      mfderiv I J φ x
          ((leviCivitaConnection I M).curvatureTensor x (X x) (Y x) (Z x) -
            immersionShapeOperator I J φ x
              (manifoldSecondFundamentalForm I J φ x (Y x) (Z x)) (X x) +
            immersionShapeOperator I J φ x
              (manifoldSecondFundamentalForm I J φ x (X x) (Z x)) (Y x)) +
        manifoldSecondFundamentalForm I J φ x (X x) (leviCivitaConnection I M Z x (Y x)) -
        manifoldSecondFundamentalForm I J φ x (Y x) (leviCivitaConnection I M Z x (X x)) -
        manifoldSecondFundamentalForm I J φ x (mlieBracket I X Y x) (Z x) +
        normalCovDeriv I J φ
          (fun y ↦ manifoldSecondFundamentalForm I J φ y (Y y) (Z y)) x (X x) -
        normalCovDeriv I J φ
          (fun y ↦ manifoldSecondFundamentalForm I J φ y (X y) (Z y)) x (Y x) := by
  have hsum := tangentialPart_add_immersionNormalPart (I := I) (J := J) φ x
    ((leviCivitaConnection J N).curvatureTensor (φ x)
      (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (mfderiv I J φ x (Z x)))
  rw [tangentialPart_curvatureTensor_ambient_mfderiv (hφ.of_le (by simp)) x (X x) (Y x) (Z x),
    immersionNormalPart_curvatureTensor_ambient_mfderiv hφ x hX hY hZ] at hsum
  rw [← hsum]; abel

end AmbientCurvature

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

section EuclideanWitness

private def euclideanSpaceInclCLM (n N : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := euclideanSpaceIncl n N
      map_add' := fun a b ↦ by
        ext i; simp only [euclideanSpaceIncl_apply, PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun (c : ℝ) a ↦ by
        ext i; simp only [euclideanSpaceIncl_apply, PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

/-- The canonical Euclidean coordinate inclusion `ℝⁿ ↪ ℝᴺ` bundled as a smooth map. -/
def euclideanSpaceInclSmooth (n N : ℕ) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n);
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯ :=
  ⟨euclideanSpaceIncl n N, (euclideanSpaceInclCLM n N).contDiff.contMDiff⟩

/-- The second fundamental form of `euclideanSpaceIncl n N` (`n ≤ N`) vanishes identically. -/
theorem manifoldSecondFundamentalForm_euclideanSpaceIncl_eq_zero' {n N : ℕ} (h : n ≤ N)
    (x : EuclideanSpace ℝ (Fin n))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    manifoldSecondFundamentalForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (euclideanSpaceIncl n N) x u v = 0 := by
  let I_n := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)); let I_N := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
  let L := euclideanSpaceInclCLM n N
  have hφ := (isIsometricEmbedding_euclideanSpaceIncl h).isIsometricImmersion
  let V : Π y : EuclideanSpace ℝ (Fin n), TangentSpace I_n y := fun _ ↦ v
  have hV : MDiffAt (T% V) x := ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
    (V := V)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
  rw [show v = V x from rfl,
    manifoldSecondFundamentalForm_eq_of_section ((hφ.contMDiff.of_le (by simp)) x) hV u]
  let C : Π y : EuclideanSpace ℝ (Fin N), TangentSpace I_N y := fun _ ↦ L v
  set γ := maximalGeodesic I_n (EuclideanSpace ℝ (Fin n)) x u
  have hcurve_md : MDifferentiableAt 𝓘(ℝ, ℝ) I_N (euclideanSpaceIncl n N ∘ γ) 0 :=
    (hφ.mdifferentiableAt (by simp) _).comp 0
      ((isGeodesicCurveOnFrom_maximalGeodesic (I := I_n) x u).hasMFDerivAt_zero
        (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).mdifferentiableAt
  have hsec_md : MDiffAt (T% C) ((euclideanSpaceIncl n N ∘ γ) 0) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω)) (V := C)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero
  have hamb : ambientCovDerivAlong I_n I_N (euclideanSpaceIncl n N) V x u = 0 := by
    rw [ambientCovDerivAlong_def]
    have hfun : (fun t ↦ mfderiv I_n I_N (euclideanSpaceIncl n N) (γ t) (V (γ t))) =
        fun t ↦ C ((euclideanSpaceIncl n N ∘ γ) t) := funext fun y ↦ by
      rw [mfderiv_eq_fderiv, show euclideanSpaceIncl n N = L from rfl, L.hasFDerivAt.fderiv]; rfl
    change alongCurve (leviCivitaConnection I_N _) (euclideanSpaceIncl n N ∘ γ) _ 0 = 0
    rw [hfun, alongCurve_pullback (leviCivitaConnection I_N _) (euclideanSpaceIncl n N ∘ γ) C
      (hasMFDerivAt_curveVelocity hcurve_md) hsec_md, leviCivitaConnection_const_model_space,
      zero_apply]
  rw [hamb, map_zero]

/-- **Flat Euclidean shape-operator witness**: every shape operator of `euclideanSpaceIncl n N`
(`n ≤ N`) vanishes identically. -/
theorem immersionShapeOperator_euclideanSpaceIncl_eq_zero {n N : ℕ} (h : n ≤ N)
    (x : EuclideanSpace ℝ (Fin n))
    (ν : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (euclideanSpaceIncl n N x)) :
    immersionShapeOperator 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (euclideanSpaceIncl n N) x ν = 0 := by
  have hcmd : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 2 (euclideanSpaceIncl n N) x :=
    ((isIsometricEmbedding_euclideanSpaceIncl h).contMDiff.of_le (by simp)).contMDiffAt
  refine ((eq_immersionShapeOperator_iff hcmd).2 fun u w ↦ ?_).symm
  rw [LinearMap.zero_apply, inner_zero_left,
    manifoldSecondFundamentalForm_euclideanSpaceIncl_eq_zero' h, inner_zero_left]

/-- **Flat Euclidean umbilicity witness**: `euclideanSpaceIncl n N` (`n ≤ N`) is totally
umbilical. -/
theorem isTotallyUmbilical_euclideanSpaceIncl {n N : ℕ} (h : n ≤ N) :
    IsTotallyUmbilical 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (euclideanSpaceIncl n N) := fun x ξ _ ↦
  ⟨0, by rw [immersionShapeOperator_euclideanSpaceIncl_eq_zero h, zero_smul]⟩

/-- Any ambient vector supported outside the first `n` coordinates defines a normal section along
`euclideanSpaceIncl n N`. -/
theorem isNormalSection_const_euclideanSpaceIncl {n N : ℕ} (h : n ≤ N)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ∀ i : Fin n, ν (Fin.castLE h i) = 0) :
    IsNormalSection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (euclideanSpaceIncl n N)
      (fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (euclideanSpaceIncl n N y)).symm ν) := by
  intro y; rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
  change inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (euclideanSpaceIncl n N) y u)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (euclideanSpaceIncl n N y)).symm ν) = 0
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
    show NormedSpace.fromTangentSpace (𝕜 := ℝ) (euclideanSpaceIncl n N y)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        (euclideanSpaceIncl n N) y u) =
      euclideanSpaceIncl n N (NormedSpace.fromTangentSpace (𝕜 := ℝ) y u) by
      rw [← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mvfderiv_eq_fderiv,
        ContinuousLinearMap.comp_apply,
        show euclideanSpaceIncl n N = euclideanSpaceInclCLM n N from rfl,
        ContinuousLinearMap.fderiv]; rfl,
    PiLp.inner_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j.val < n
  · have h0 : ν j = 0 := by simpa using hν ⟨j.val, hj⟩
    simp [euclideanSpaceIncl_apply, hj, h0]
  · simp [euclideanSpaceIncl_apply, hj]

/-- **Flat Euclidean normal-parallel witness**: every constant ambient section along
`euclideanSpaceInclSmooth n N` is normal parallel (`normalCovDeriv = 0`). -/
theorem normalCovDeriv_const_euclideanSpaceIncl_eq_zero (n N : ℕ) (ν : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    normalCovDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (euclideanSpaceInclSmooth n N)
      (fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (euclideanSpaceIncl n N y)).symm ν)
      x u = 0 := by
  let I_n := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)); let I_N := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
  let C : Π y : EuclideanSpace ℝ (Fin N), TangentSpace I_N y :=
    fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm ν
  have hC : MDiffAt (T% C) (euclideanSpaceInclSmooth n N x) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (E := EuclideanSpace ℝ (Fin N)) (n := (1 : ℕ∞ω))
      (V := C)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
  have hpb : pullbackCovDeriv I_n I_N (euclideanSpaceInclSmooth n N)
      (fun y ↦ C (euclideanSpaceInclSmooth n N y)) x u = 0 := by
    rw [pullbackCovDeriv_def, pullback_comp_apply (leviCivitaConnection I_N _)
      (euclideanSpaceInclSmooth n N)
      ((euclideanSpaceInclSmooth n N).contMDiff.mdifferentiable (by simp) x) hC u]
    have hflat := leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin N))
      (V := C) (x := euclideanSpaceInclSmooth n N x) (differentiableAt_const (c := ν))
      (NormedSpace.fromTangentSpace (euclideanSpaceInclSmooth n N x)
        (mfderiv I_n I_N (euclideanSpaceInclSmooth n N) x u))
    have hC_eq : C = fun _ ↦ (ν : EuclideanSpace ℝ (Fin N)) := funext fun _ ↦ rfl
    rw [hC_eq, fderiv_const_apply, zero_apply] at hflat
    apply (tangentSpaceCastModel I_N (euclideanSpaceInclSmooth n N x)).injective
    rw [map_zero]; exact hflat
  have heq : (fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (euclideanSpaceIncl n N y)).symm ν) =
      fun y ↦ C (euclideanSpaceInclSmooth n N y) := funext fun _ ↦ rfl
  rw [heq, normalCovDeriv_def]
  let K := LinearMap.range (mfderiv I_n I_N (euclideanSpaceInclSmooth n N) x).toLinearMap
  change Kᗮ.starProjection (pullbackCovDeriv I_n I_N (euclideanSpaceInclSmooth n N)
      (fun y ↦ C (euclideanSpaceInclSmooth n N y)) x u) = 0
  rw [hpb, map_zero]

theorem isNormalParallel_const_euclideanSpaceIncl (n N : ℕ) (ν : EuclideanSpace ℝ (Fin N)) :
    IsNormalParallel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (euclideanSpaceInclSmooth n N)
      (fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (euclideanSpaceIncl n N y)).symm ν) :=
  fun x u ↦ normalCovDeriv_const_euclideanSpaceIncl_eq_zero n N ν x u

end EuclideanWitness

section SphereWitness

local instance instFactFinrankEuclideanSucc (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Smooth inclusion of the round unit `n`-sphere $S^n \hookrightarrow \mathbb{R}^{n+1}$. -/
def sphereIncl (n : ℕ) :
    C^∞⟮𝓡 n, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1;
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯ :=
  ⟨Subtype.val, contMDiff_coe_sphere.of_le le_top⟩

/-- Outward unit normal vector field `p ↦ p` on $S^n \hookrightarrow \mathbb{R}^{n+1}$. -/
def sphereOutwardUnitNormal (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ((sphereIncl n) p) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((sphereIncl n) p)).symm
    (p : EuclideanSpace ℝ (Fin (n + 1)))

theorem sphereOutwardUnitNormal_def (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereOutwardUnitNormal n p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((sphereIncl n) p)).symm
        (p : EuclideanSpace ℝ (Fin (n + 1))) := by rfl

@[simp] theorem norm_sphereOutwardUnitNormal (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ‖sphereOutwardUnitNormal n p‖ = 1 := by
  rw [sphereOutwardUnitNormal_def, norm_eq_sqrt_real_inner,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace]
  simp only [ContinuousLinearEquiv.apply_symm_apply, ← norm_eq_sqrt_real_inner,
    mem_sphere_zero_iff_norm.mp p.property]

theorem isIsometricImmersion_sphereIncl (n : ℕ) :
    IsIsometricImmersion (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (sphereIncl n) :=
  ((isIsometricEmbedding_coe_sphere_euclideanSpace n).of_le le_top).isIsometricImmersion

/-- `sphereOutwardUnitNormal n` is a normal section along `sphereIncl n`. -/
theorem isNormalSection_sphereOutwardUnitNormal (n : ℕ) :
    IsNormalSection (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (sphereIncl n) (sphereOutwardUnitNormal n) := by
  intro p; rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
  change inner ℝ (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (sphereIncl n) p v)
    (sphereOutwardUnitNormal n p) = 0
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace, sphereOutwardUnitNormal_def,
    ContinuousLinearEquiv.apply_symm_apply, real_inner_comm]
  exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (n := n) p v

private theorem manifoldSecondFundamentalForm_sphere_diag (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (u : TangentSpace (𝓡 n) p) :
    manifoldSecondFundamentalForm (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (sphereIncl n) p u u = -(‖u‖ ^ 2) • sphereOutwardUnitNormal n p := by
  let ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1)) := Subtype.val
  have hι : IsIsometricImmersion (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ι :=
    isIsometricImmersion_sphereIncl n
  let b : EuclideanSpace ℝ (Fin (n + 1)) := mvfderiv (𝓡 n) ι p u
  let V : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, TangentSpace (𝓡 n) y :=
    fun y ↦ mgradient (𝓡 n) (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      inner ℝ b (z : EuclideanSpace ℝ (Fin (n + 1)))) y
  have hheight : ContMDiff (𝓡 n) 𝓘(ℝ) ω (fun z : Metric.sphere (0 :
      EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ inner ℝ b (z : EuclideanSpace ℝ (Fin (n + 1)))) :=
    (innerSL ℝ b).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hV_md : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (T% V) p :=
    (contMDiff_mgradient (I := 𝓡 n) (n := ∞) (hheight.of_le le_top) p).mdifferentiableAt (by simp)
  have hVp : V p = u := by
    apply hι.mfderiv_injective p
    change (NormedSpace.fromTangentSpace (ι p)).symm (mvfderiv (𝓡 n) ι p (V p)) =
      (NormedSpace.fromTangentSpace (ι p)).symm (mvfderiv (𝓡 n) ι p u)
    congr 1; rw [TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere, real_inner_comm,
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, zero_smul, sub_zero]
  have hD : mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) ι y (V y)) p u =
      -(‖u‖ ^ 2) • (p : EuclideanSpace ℝ (Fin (n + 1))) := by
    have hV_amb : (fun y ↦ mvfderiv (𝓡 n) ι y (V y)) =
        fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          b - inner ℝ b (y : EuclideanSpace ℝ (Fin (n + 1))) •
            (y : EuclideanSpace ℝ (Fin (n + 1))) :=
      funext fun y ↦ TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere b y
    have hιd := (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) (m := 1)
      p).mdifferentiableAt one_ne_zero
    have hhd := (hheight p).mdifferentiableAt (by simp)
    rw [hV_amb, mvfderiv_fun_sub mdifferentiableAt_const (hhd.fun_smul hιd), mvfderiv_const,
      mvfderiv_fun_smul hhd hιd]
    simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      TauCeti.mvfderiv_inner_coe_sphere]
    have hbp : inner ℝ b (p : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
      rw [real_inner_comm]; exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (n := n) p u
    have hbb : inner ℝ b (mvfderiv (𝓡 n) Subtype.val p u) = ‖u‖ ^ 2 := by
      change inner ℝ b b = ‖u‖ ^ 2
      rw [real_inner_self_eq_norm_sq, show ‖b‖ = ‖u‖ by
        rw [show b = mvfderiv (𝓡 n) ι p u from rfl, ← norm_tangentSpace_sphere]]
    rw [hbp, zero_smul, zero_add, hbb, ← neg_smul]
  let a : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (ι p) :=
    -(‖u‖ ^ 2) • sphereOutwardUnitNormal n p
  have hamb : ambientCovDerivAlong (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ι V p u = a := by
    have hc := continuousLinearMapAt_ambientCovDerivAlong ((hι.contMDiff.of_le (by simp)) p) hV_md u
    have hmem : ι p ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (ι p)).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt _ _ _
    apply ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (ι p)).continuousLinearEquivAt ℝ (ι p)
      hmem).injective
    rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem, hc,
      christoffelMap_leviCivita_model_space, zero_apply, zero_apply, add_zero]
    rw [show a = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ι p)).symm
        (-(‖u‖ ^ 2) • (p : EuclideanSpace ℝ (Fin (n + 1)))) by
      dsimp only [a]; rw [sphereOutwardUnitNormal_def, map_smul]; rfl]
    exact hD.trans (by simp; rfl)
  have ha_orth : a ∈ (LinearMap.range
      (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ι p).toLinearMap)ᗮ :=
    Submodule.smul_mem _ _ (isNormalSection_sphereOutwardUnitNormal n p)
  rw [show manifoldSecondFundamentalForm (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (sphereIncl n) p u u =
        manifoldSecondFundamentalForm (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ι p u (V p) by
      rw [hVp]; rfl,
    manifoldSecondFundamentalForm_eq_of_section ((hι.contMDiff.of_le (by simp)) p) hV_md u,
    hamb, Submodule.starProjection_eq_self_iff.mpr ha_orth]

/-- **Spherical shape-operator witness**: on $S^n \hookrightarrow \mathbb{R}^{n+1}$, the shape
operator of the outward unit normal equals $-\mathrm{id}$. -/
theorem immersionShapeOperator_sphereOutwardUnitNormal (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    immersionShapeOperator (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (sphereIncl n) p (sphereOutwardUnitNormal n p) = -LinearMap.id := by
  have hcmd : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 2 (sphereIncl n) p :=
    (contMDiff_coe_sphere (m := 2) p)
  let B (a b : TangentSpace (𝓡 n) p) : ℝ :=
    inner ℝ (manifoldSecondFundamentalForm (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (sphereIncl n) p a b) (sphereOutwardUnitNormal n p)
  have hdiag (w : TangentSpace (𝓡 n) p) : B w w = -‖w‖ ^ 2 := by
    simp only [B, manifoldSecondFundamentalForm_sphere_diag, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_sphereOutwardUnitNormal, one_pow, mul_one]
  refine ((eq_immersionShapeOperator_iff hcmd).2 fun u w ↦ ?_).symm
  have hpol : B (u + w) (u + w) = B u u + 2 * B u w + B w w := by
    simp only [B, manifoldSecondFundamentalForm_add_left hcmd,
      manifoldSecondFundamentalForm_add_right hcmd,
      Manifold.manifoldSecondFundamentalForm_symm hcmd w u, inner_add_left]
    ring
  rw [hdiag (u + w), hdiag u, hdiag w, norm_add_sq_real] at hpol
  change inner ℝ (-u) w = B u w
  rw [inner_neg_left]; linarith

theorem isUmbilicalDirection_sphereOutwardUnitNormal (n : ℕ) :
    IsUmbilicalDirection (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (sphereIncl n) (sphereOutwardUnitNormal n) := fun p ↦
  ⟨-1, by rw [immersionShapeOperator_sphereOutwardUnitNormal, neg_one_smul]⟩

/-- **Spherical umbilicity witness**: the round unit sphere $S^n \hookrightarrow \mathbb{R}^{n+1}$
is totally umbilical. -/
theorem isTotallyUmbilical_sphereIncl (n : ℕ) :
    IsTotallyUmbilical (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (sphereIncl n) :=
  isTotallyUmbilical_of_codim_one (isIsometricImmersion_sphereIncl n) (by simp)
    (isNormalSection_sphereOutwardUnitNormal n)
    (fun p ↦ norm_ne_zero_iff.mp (by rw [norm_sphereOutwardUnitNormal]; exact one_ne_zero))
    (isUmbilicalDirection_sphereOutwardUnitNormal n)

/-- Smoothness of `sphereOutwardUnitNormal n` as a section of `(sphereIncl n) *ᵖ Tℝ^{n+1}`. -/
theorem contMDiff_sphereOutwardUnitNormal (n : ℕ) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) ∞
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1)))
          (E := ((sphereIncl n : _ → EuclideanSpace ℝ (Fin (n + 1))) *ᵖ
            (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) :
              EuclideanSpace ℝ (Fin (n + 1)) → Type _))) y
          (sphereOutwardUnitNormal n y)) := by
  let E_N := EuclideanSpace ℝ (Fin (n + 1))
  let C : Π z : E_N, TangentSpace 𝓘(ℝ, E_N) z :=
    fun z ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm z
  have hid := (contMDiff_vectorSpace_iff_contDiff (E := E_N) (n := ∞) (V := C)).2 contDiff_id
  have hcomp := hid.comp ((contMDiff_coe_sphere (E := E_N) (n := n)).of_le le_top)
  exact fun y ↦ (Bundle.Pullback.contMDiffAt_iff (sphereIncl n)
    (sphereIncl n).contMDiff.contMDiffAt).mpr ⟨contMDiffAt_id, hcomp y⟩

/-- **Spherical normal-parallel witness**: the outward unit normal of
$S^n \hookrightarrow \mathbb{R}^{n+1}$ is normal parallel (`normalCovDeriv = 0`). -/
theorem isNormalParallel_sphereOutwardUnitNormal (n : ℕ) :
    IsNormalParallel (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (sphereIncl n) (sphereOutwardUnitNormal n) := by
  intro p u; let ι := sphereIncl n
  let K := LinearMap.range (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ι p).toLinearMap
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  rw [LinearMap.finrank_range_of_inj ((isIsometricImmersion_sphereIncl n).mfderiv_injective p),
    TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hsum
  have hdim : Module.finrank ℝ Kᗮ = 1 := by omega
  have hν_md : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1)))
        (E := (ι : _ → _) *ᵖ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) : _ → Type _))
        y (sphereOutwardUnitNormal n y)) p :=
    (contMDiff_sphereOutwardUnitNormal n p).mdifferentiableAt (by simp)
  have hconst : (fun y ↦ inner ℝ (sphereOutwardUnitNormal n y) (sphereOutwardUnitNormal n y)) =
      fun _ ↦ (1 : ℝ) := funext fun y ↦ by
    rw [real_inner_self_eq_norm_sq, norm_sphereOutwardUnitNormal, one_pow]
  have hderiv := mvfderiv_inner_eq_normalCovDeriv ι hν_md hν_md
    (isNormalSection_sphereOutwardUnitNormal n p) (isNormalSection_sphereOutwardUnitNormal n p) u
  rw [hconst, mvfderiv_const, zero_apply,
    real_inner_comm (sphereOutwardUnitNormal n p), ← two_mul] at hderiv
  have hinner0 : inner ℝ (normalCovDeriv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ι (sphereOutwardUnitNormal n) p u) (sphereOutwardUnitNormal n p) = 0 := by
    rw [real_inner_comm]; linarith
  obtain ⟨c, hcol⟩ := eq_smul_of_finrank_orthogonal_eq_one hdim
    (isNormalSection_sphereOutwardUnitNormal n p)
    (norm_ne_zero_iff.mp (by rw [norm_sphereOutwardUnitNormal]; exact one_ne_zero))
    (normalCovDeriv_mem_orthogonal ι (sphereOutwardUnitNormal n) p u)
  rw [hcol, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_sphereOutwardUnitNormal, one_pow, mul_one] at hinner0
  rw [hcol, hinner0, zero_smul]

/-- **Spherical non-totally-geodesic witness**: for $n \ge 1$, the unit sphere
$S^n \hookrightarrow \mathbb{R}^{n+1}$ is not totally geodesic. -/
theorem not_totally_geodesic_sphereIncl {n : ℕ} (hn : 1 ≤ n)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ u : TangentSpace (𝓡 n) p,
      manifoldSecondFundamentalForm (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (sphereIncl n) p u u ≠ 0 ∧
      immersionShapeOperator (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (sphereIncl n) p (sphereOutwardUnitNormal n p) u ≠ 0 := by
  have hpos : 0 < Module.finrank ℝ (TangentSpace (𝓡 n) p) := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]; omega
  let _ : Nontrivial (TangentSpace (𝓡 n) p) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨u, hu⟩ := exists_ne (0 : TangentSpace (𝓡 n) p)
  refine ⟨u, fun hII ↦ ?_, ?_⟩
  · have h1 := congrArg (inner ℝ · (sphereOutwardUnitNormal n p)) hII
    rw [manifoldSecondFundamentalForm_sphere_diag, inner_zero_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_sphereOutwardUnitNormal, one_pow, mul_one,
      neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] at h1
    exact hu h1
  · rw [immersionShapeOperator_sphereOutwardUnitNormal, LinearMap.neg_apply, LinearMap.id_apply,
      neg_ne_zero]
    exact hu

end SphereWitness
end ConcreteWitnesses
end Manifold

end
