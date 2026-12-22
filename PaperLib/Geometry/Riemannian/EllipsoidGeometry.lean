/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.SphereSpectral
public import PaperLib.Geometry.Riemannian.ClosedSpectrum
public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import PaperLib.Geometry.Riemannian.LaplacianSpectrum
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Geometry.Riemannian.SphereLaplacian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Lichnerowicz.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Sphere.Connected

/-!
# Ellipsoid Geometry, Gaussian Curvature, Sphere Spectrum, and First Eigenvalue Identity

Riemannian geometry and spectral foundations for triaxial and biaxial ellipsoids in `ℝ³`:

1. **Canonical ellipsoid carrier and isometries**: `EllipsoidSet`, `ellipsoidScale`,
   `ellipsoidImmersion`, `ellipsoidMetric`, `Ellipsoid`, `ellipsoidCoe`,
   `ellipsoidPermIsometry`, `ellipsoidOneOneOneIsometry`, and `ellipsoidOrientation`.
2. **Gaussian curvature**: `gaussianCurvature`, the two-dimensional Ricci–Gauss relation
   `ricciTensor_eq_gaussianCurvature_smul`, and the exact curvature formula
   `gaussianCurvature_ellipsoid`.
3. **Full variational spectrum of `S²` and `Λ₁ = λ₁` identity**:
   `finrank_sphericalHarmonicLpSubmodule_fin_three`, `laplaceEigenvalue_sphere_two`,
   `firstLaplaceEigenvalue_le_laplaceEigenvalue_one`, and
   `firstLaplaceEigenvalue_eq_laplaceEigenvalue_one`.

## Main declarations

* `TauCeti.Manifold.EllipsoidAmbient`, `TauCeti.Manifold.UnitSphereTwo`,
  `TauCeti.Manifold.ellipsoidQuad`, `TauCeti.Manifold.EllipsoidSet`.
* `TauCeti.Manifold.ellipsoidScale`, `TauCeti.Manifold.ellipsoidImmersion`,
  `TauCeti.Manifold.ellipsoidMetric`, `TauCeti.Manifold.Ellipsoid`,
  `TauCeti.Manifold.ellipsoidCoe`, `TauCeti.Manifold.ellipsoidPermIsometry`,
  `TauCeti.Manifold.ellipsoidOneOneOneIsometry`, `TauCeti.Manifold.ellipsoidOrientation`.
* `TauCeti.Manifold.gaussianCurvature`, `TauCeti.Manifold.ricciTensor_eq_gaussianCurvature_smul`,
  `TauCeti.Manifold.gaussianCurvature_ellipsoid`.
* `TauCeti.Manifold.finrank_sphericalHarmonicLpSubmodule_fin_three`,
  `TauCeti.Manifold.laplaceEigenvalue_sphere_two`,
  `TauCeti.Manifold.firstLaplaceEigenvalue_le_laplaceEigenvalue_one`,
  `TauCeti.Manifold.firstLaplaceEigenvalue_eq_laplaceEigenvalue_one`.

## References

* Anandateertha Mangasuli, Aditya Tiwari, *On the eigenvalues of the Laplacian on ellipsoids
  obtained as perturbation of unit sphere*, arXiv:2201.07015 (2022) (source licensed under CC0
  1.0).
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module
  Set Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Real RealInnerProductSpace
  TauCeti TauCeti.WithMetric

namespace TauCeti.Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Canonical Ellipsoid Carrier, Embedding, and Isometries -/

section EllipsoidCarrier

/-- Ambient Euclidean three-space `ℝ³`. -/
abbrev EllipsoidAmbient : Type := EuclideanSpace ℝ (Fin 3)

/-- Standard unit round `2`-sphere `S² ⊂ ℝ³`. -/
abbrev UnitSphereTwo : Type := Metric.sphere (0 : EllipsoidAmbient) 1

/-- Coordinate weight function assigning `(a, b, c)` to `(0, 1, 2)`. -/
def ellipsoidWeight (a b c : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c

@[simp]
theorem ellipsoidWeight_zero (a b c : ℝ) : ellipsoidWeight a b c 0 = a := (rfl)

@[simp]
theorem ellipsoidWeight_one (a b c : ℝ) : ellipsoidWeight a b c 1 = b := (rfl)

@[simp]
theorem ellipsoidWeight_two (a b c : ℝ) : ellipsoidWeight a b c 2 = c := (rfl)

/-- Quadratic defining function `(x₀ / A)² + (x₁ / B)² + (x₂ / C)²` of an ellipsoid in `ℝ³`. -/
def ellipsoidQuad (A B C : ℝ) (x : EllipsoidAmbient) : ℝ :=
  (x 0 / A) ^ 2 + (x 1 / B) ^ 2 + (x 2 / C) ^ 2

/-- Definitional equation for `ellipsoidQuad`. -/
theorem ellipsoidQuad_def (A B C : ℝ) (x : EllipsoidAmbient) :
    ellipsoidQuad A B C x = (x 0 / A) ^ 2 + (x 1 / B) ^ 2 + (x 2 / C) ^ 2 := (rfl)

/-- The ellipsoid subset `{(x, y, z) ∈ ℝ³ | x²/A² + y²/B² + z²/C² = 1}`. -/
def EllipsoidSet (A B C : ℝ) : Set EllipsoidAmbient :=
  {x : EllipsoidAmbient | ellipsoidQuad A B C x = 1}

@[simp]
theorem mem_ellipsoidSet_iff (A B C : ℝ) (x : EllipsoidAmbient) :
    x ∈ EllipsoidSet A B C ↔ ellipsoidQuad A B C x = 1 :=
  Iff.rfl

/-- Diagonal scaling linear operator `(u₀, u₁, u₂) ↦ (a u₀, b u₁, c u₂)` on `ℝ³`. -/
def ellipsoidScale (a b c : ℝ) : EllipsoidAmbient →L[ℝ] EllipsoidAmbient :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ ellipsoidWeight a b c i * x i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun r x ↦ by ext i; simp [mul_left_comm] }

@[simp]
theorem ellipsoidScale_apply (a b c : ℝ) (x : EllipsoidAmbient) (i : Fin 3) :
    ellipsoidScale a b c x i = ellipsoidWeight a b c i * x i :=
  (rfl)

@[simp]
theorem ellipsoidScale_comp (a b c a' b' c' : ℝ) :
    (ellipsoidScale a b c).comp (ellipsoidScale a' b' c') =
      ellipsoidScale (a * a') (b * b') (c * c') := by
  ext1 x; ext i; fin_cases i <;> simp [mul_assoc]

@[simp]
theorem ellipsoidScale_one :
    ellipsoidScale 1 1 1 = ContinuousLinearMap.id ℝ EllipsoidAmbient := by
  ext1 x; ext i; fin_cases i <;> simp

/-- Left inverse composition law for nonzero diagonal scaling `ellipsoidScale`. -/
theorem ellipsoidScale_inv_comp_self {A B C : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    (ellipsoidScale A⁻¹ B⁻¹ C⁻¹).comp (ellipsoidScale A B C) =
      ContinuousLinearMap.id ℝ EllipsoidAmbient := by
  rw [ellipsoidScale_comp, inv_mul_cancel₀ hA, inv_mul_cancel₀ hB, inv_mul_cancel₀ hC,
    ellipsoidScale_one]

/-- Diagonal scaling `ellipsoidScale A B C` is injective whenever `A, B, C ≠ 0`. -/
theorem ellipsoidScale_injective {A B C : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    Function.Injective (ellipsoidScale A B C) := by
  intro x y hxy
  have h := congrArg (ellipsoidScale A⁻¹ B⁻¹ C⁻¹) hxy
  have hcomp := DFunLike.congr_fun (ellipsoidScale_inv_comp_self hA hB hC)
  exact (hcomp x).symm.trans (h.trans (hcomp y))

/-- Symmetry of the diagonal scaling operator `ellipsoidScale` under the Euclidean inner product. -/
theorem ellipsoidScale_symm (a b c : ℝ) (x y : EllipsoidAmbient) :
    inner ℝ (ellipsoidScale a b c x) y = inner ℝ x (ellipsoidScale a b c y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    ellipsoidScale_apply]
  ring

/-- Smooth parametrization `UnitSphereTwo → ℝ³` of the ellipsoid with semi-axes `A, B, C`. -/
def ellipsoidImmersion (A B C : ℝ) (u : UnitSphereTwo) : EllipsoidAmbient :=
  ellipsoidScale A B C u

@[simp]
theorem ellipsoidImmersion_apply (A B C : ℝ) (u : UnitSphereTwo) (i : Fin 3) :
    ellipsoidImmersion A B C u i = ellipsoidWeight A B C i * (u : EllipsoidAmbient) i :=
  (rfl)

/-- Real-analytic smoothness of the sphere parametrization `ellipsoidImmersion A B C`. -/
theorem contMDiff_ellipsoidImmersion (A B C : ℝ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ω (ellipsoidImmersion A B C) :=
  (ellipsoidScale A B C).contDiff.contMDiff.comp contMDiff_coe_sphere

private lemma mdifferentiableAt_ellipsoidScale (a b c : ℝ) (x : EllipsoidAmbient) :
    MDifferentiableAt 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient)
      (ellipsoidScale a b c) x :=
  ((ellipsoidScale a b c).contDiff (n := 1)).contMDiff.mdifferentiable one_ne_zero x

/-- Vector differential formula for `ellipsoidImmersion A B C`. -/
theorem mvfderiv_ellipsoidImmersion (A B C : ℝ) (u : UnitSphereTwo) :
    mvfderiv (𝓡 2) (ellipsoidImmersion A B C) u =
      (ellipsoidScale A B C).comp (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) u) := by
  have hsm : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EllipsoidAmbient)
      ((↑) : UnitSphereTwo → EllipsoidAmbient) u :=
    ((contMDiff_coe_sphere (n := 2) (m := 1)).mdifferentiable one_ne_zero) u
  rw [show ellipsoidImmersion A B C = ⇑(ellipsoidScale A B C) ∘ (↑) from rfl]
  exact ContinuousLinearMap.ext fun v ↦ by
    rw [ContinuousLinearMap.comp_apply,
      mvfderiv_comp_apply u (mdifferentiableAt_ellipsoidScale A B C u) hsm,
      mvfderiv_eq_fderiv, (ellipsoidScale A B C).fderiv]
    rfl

/-- Injectivity of the differential of `ellipsoidImmersion A B C` when `A, B, C ≠ 0`. -/
theorem injective_mvfderiv_ellipsoidImmersion {A B C : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (u : UnitSphereTwo) :
    Function.Injective (mvfderiv (𝓡 2) (ellipsoidImmersion A B C) u) := by
  rw [mvfderiv_ellipsoidImmersion, ContinuousLinearMap.coe_comp]
  exact (ellipsoidScale_injective hA hB hC).comp (injective_mvfderiv_subtypeVal_sphere u)

/-- Every image point `ellipsoidImmersion A B C u` lies on `EllipsoidSet A B C`. -/
theorem ellipsoidImmersion_mem_ellipsoidSet {A B C : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (u : UnitSphereTwo) :
    ellipsoidImmersion A B C u ∈ EllipsoidSet A B C := by
  have hu : ‖(u : EllipsoidAmbient)‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp u.property, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hu
  rw [mem_ellipsoidSet_iff, ellipsoidQuad_def, ellipsoidImmersion_apply, ellipsoidImmersion_apply,
    ellipsoidImmersion_apply, ellipsoidWeight_zero, ellipsoidWeight_one, ellipsoidWeight_two,
    mul_div_cancel_left₀ _ hA, mul_div_cancel_left₀ _ hB, mul_div_cancel_left₀ _ hC]
  simpa [Real.norm_eq_abs, sq_abs] using hu

/-- The range of `ellipsoidImmersion A B C` equals `EllipsoidSet A B C` for `A, B, C ≠ 0`. -/
theorem range_ellipsoidImmersion {A B C : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    Set.range (ellipsoidImmersion A B C) = EllipsoidSet A B C := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ellipsoidImmersion_mem_ellipsoidSet hA hB hC u
  · intro hx
    rw [mem_ellipsoidSet_iff, ellipsoidQuad_def] at hx
    let u₀ : EllipsoidAmbient := ellipsoidScale A⁻¹ B⁻¹ C⁻¹ x
    have hu₀ : u₀ ∈ Metric.sphere (0 : EllipsoidAmbient) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, ← Real.sqrt_sq (norm_nonneg u₀),
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simpa [u₀, inv_mul_eq_div] using congrArg Real.sqrt hx
    refine ⟨⟨u₀, hu₀⟩, ?_⟩
    have hcomp : (ellipsoidScale A B C).comp (ellipsoidScale A⁻¹ B⁻¹ C⁻¹) =
        ContinuousLinearMap.id ℝ EllipsoidAmbient := by
      rw [ellipsoidScale_comp, mul_inv_cancel₀ hA, mul_inv_cancel₀ hB, mul_inv_cancel₀ hC,
        ellipsoidScale_one]
    exact DFunLike.congr_fun hcomp x

/-- Smooth Riemannian metric on `UnitSphereTwo` induced by the ellipsoid embedding
`(u₀, u₁, u₂) ↦ (A u₀, B u₁, C u₂)` into `ℝ³`. -/
def ellipsoidMetric {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : UnitSphereTwo ↦ TangentSpace (𝓡 2) x) :=
  TauCeti.inducedRiemannianMetric (n := ∞) (ellipsoidImmersion A B C)
    ((contMDiff_ellipsoidImmersion A B C).of_le le_top)
    (injective_mvfderiv_ellipsoidImmersion hA.ne' hB.ne' hC.ne')

/-- The smooth closed Riemannian ellipsoid `(E_{A,B,C}, g)` with semi-axes `A, B, C > 0`, equipped
with its induced Euclidean Riemannian metric from `ℝ³`. -/
abbrev Ellipsoid {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) : Type :=
  TauCeti.WithMetric (ellipsoidMetric hA hB hC)

/-- Every ellipsoid `Ellipsoid hA hB hC` is nonempty. -/
instance instNonemptyEllipsoid {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    Nonempty (Ellipsoid hA hB hC) :=
  let v₀ : EllipsoidAmbient := EuclideanSpace.single 0 (1 : ℝ)
  have hv₀ : v₀ ∈ Metric.sphere (0 : EllipsoidAmbient) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]
  ⟨WithMetric.toWithMetric (ellipsoidMetric hA hB hC) ⟨v₀, hv₀⟩⟩

/-- Every ellipsoid `Ellipsoid hA hB hC` is path- and topologically connected. -/
instance instConnectedSpaceEllipsoid {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    ConnectedSpace (Ellipsoid hA hB hC) :=
  let _ : ConnectedSpace UnitSphereTwo := TauCeti.connectedSpace_sphere (n := 2)
  (WithMetric.homeomorph (ellipsoidMetric hA hB hC)).symm.connectedSpace_iff.mp inferInstance

/-- Every ellipsoid `Ellipsoid hA hB hC` is Hausdorff (`T2Space`). -/
instance instT2SpaceEllipsoid {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    T2Space (Ellipsoid hA hB hC) :=
  (WithMetric.homeomorph (ellipsoidMetric hA hB hC)).symm.t2Space

/-- Canonical embedding of `Ellipsoid hA hB hC` into ambient `ℝ³`. -/
def ellipsoidCoe {A B C : ℝ} {hA : 0 < A} {hB : 0 < B} {hC : 0 < C}
    (p : Ellipsoid hA hB hC) : EllipsoidAmbient :=
  ellipsoidImmersion A B C p.ofWithMetric

/-- Definitional factorization
`ellipsoidCoe = ellipsoidImmersion A B C ∘ WithMetric.ofWithMetric`. -/
theorem ellipsoidCoe_def {A B C : ℝ} {hA : 0 < A} {hB : 0 < B} {hC : 0 < C} :
    (ellipsoidCoe (hA := hA) (hB := hB) (hC := hC)) =
      ellipsoidImmersion A B C ∘ WithMetric.ofWithMetric :=
  (rfl)

@[simp]
theorem ellipsoidCoe_toWithMetric {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (u : UnitSphereTwo) :
    ellipsoidCoe (WithMetric.toWithMetric (ellipsoidMetric hA hB hC) u) =
      ellipsoidImmersion A B C u :=
  (rfl)

/-- Smoothness (`C^∞`) of the canonical ellipsoid embedding `ellipsoidCoe`. -/
theorem contMDiff_ellipsoidCoe {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    ContMDiff (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞
      (ellipsoidCoe (hA := hA) (hB := hB) (hC := hC)) :=
  ((contMDiff_ellipsoidImmersion A B C).of_le le_top).comp WithMetric.contMDiff_ofWithMetric

/-- Every point `ellipsoidCoe p` lies in `EllipsoidSet A B C`. -/
theorem ellipsoidCoe_mem_ellipsoidSet {A B C : ℝ} {hA : 0 < A} {hB : 0 < B} {hC : 0 < C}
    (p : Ellipsoid hA hB hC) :
    ellipsoidCoe p ∈ EllipsoidSet A B C :=
  ellipsoidImmersion_mem_ellipsoidSet hA.ne' hB.ne' hC.ne' p.ofWithMetric

/-- Every point `ellipsoidCoe p` satisfies the defining quadratic equation `ellipsoidQuad = 1`. -/
theorem ellipsoidQuad_ellipsoidCoe {A B C : ℝ} {hA : 0 < A} {hB : 0 < B} {hC : 0 < C}
    (p : Ellipsoid hA hB hC) :
    ellipsoidQuad A B C (ellipsoidCoe p) = 1 :=
  ellipsoidCoe_mem_ellipsoidSet p

/-- The range of `ellipsoidCoe` is exact `EllipsoidSet A B C`. -/
theorem range_ellipsoidCoe {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    Set.range (ellipsoidCoe (hA := hA) (hB := hB) (hC := hC)) = EllipsoidSet A B C := by
  have hsurj : Function.Surjective
      (WithMetric.ofWithMetric : Ellipsoid hA hB hC → UnitSphereTwo) :=
    fun u ↦ ⟨WithMetric.toWithMetric (ellipsoidMetric hA hB hC) u, rfl⟩
  rw [ellipsoidCoe_def, Set.range_comp, hsurj.range_eq, Set.image_univ]
  exact range_ellipsoidImmersion hA.ne' hB.ne' hC.ne'

/-- Injectivity of the canonical ambient map `ellipsoidCoe`. -/
theorem ellipsoidCoe_injective {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    Function.Injective (ellipsoidCoe (hA := hA) (hB := hB) (hC := hC)) := by
  intro p q hpq
  have h1 := ellipsoidScale_injective hA.ne' hB.ne' hC.ne' hpq
  exact WithMetric.ofWithMetric_injective (Subtype.ext h1)

/-- The ambient inclusion `ellipsoidCoe : Ellipsoid hA hB hC → ℝ³` is a smooth isometric
immersion. -/
theorem isIsometricImmersion_ellipsoidCoe {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    IsIsometricImmersion (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞
      (ellipsoidCoe (hA := hA) (hB := hB) (hC := hC)) := by
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨contMDiff_ellipsoidCoe hA hB hC, fun p v w ↦ ?_⟩
  rw [inner_mfderiv_eq_inner_mvfderiv, WithMetric.inner_def]
  dsimp only [ellipsoidMetric]
  rw [TauCeti.inducedRiemannianMetric_inner, ellipsoidCoe_def,
    WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mvfderiv_comp_ofWithMetric_apply]
  rfl

/-- Canonical Riemannian isometry from the unit sphere `UnitSphereTwo` onto the equal-axes
ellipsoid `Ellipsoid one_pos one_pos one_pos`. -/
def ellipsoidOneOneOneIsometry :
    TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2) UnitSphereTwo
      (Ellipsoid one_pos one_pos one_pos) where
  toDiffeomorph := (WithMetric.diffeomorph (ellipsoidMetric one_pos one_pos one_pos) ∞).symm
  inner_mfderiv' u v w := by
    let g₁ := ellipsoidMetric one_pos one_pos one_pos
    let d := (WithMetric.diffeomorph g₁ ∞).symm
    have hd_coe : ⇑d = WithMetric.toWithMetric g₁ := WithMetric.coe_diffeomorph_symm ∞
    have hd_pt : d u = WithMetric.toWithMetric g₁ u := by rw [hd_coe]
    have hm : ∀ z : TangentSpace (𝓡 2) u,
        mfderiv (𝓡 2) (𝓡 2) WithMetric.ofWithMetric (d u) (mfderiv (𝓡 2) (𝓡 2) d u z) = z :=
      fun z ↦ by rw [hd_pt, hd_coe, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    have hbase : (d u).ofWithMetric = u := by
      rw [hd_pt, WithMetric.ofWithMetric_toWithMetric]
    change inner ℝ (mfderiv (𝓡 2) (𝓡 2) d u v) (mfderiv (𝓡 2) (𝓡 2) d u w) = inner ℝ v w
    rw [WithMetric.inner_def]
    let fS : UnitSphereTwo → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun q a b ↦ g₁.inner q a b
    change fS (d u).ofWithMetric
        (mfderiv (𝓡 2) (𝓡 2) WithMetric.ofWithMetric (d u) (mfderiv (𝓡 2) (𝓡 2) d u v))
        (mfderiv (𝓡 2) (𝓡 2) WithMetric.ofWithMetric (d u) (mfderiv (𝓡 2) (𝓡 2) d u w)) =
      inner ℝ v w
    rw [hm v, hm w, hbase]
    dsimp only [fS, g₁, ellipsoidMetric]
    rw [TauCeti.inducedRiemannianMetric_inner, mvfderiv_ellipsoidImmersion, ellipsoidScale_one,
      ContinuousLinearMap.id_comp, TauCeti.inner_tangentSpace_sphere]

@[simp]
theorem ellipsoidOneOneOneIsometry_apply (u : UnitSphereTwo) :
    ellipsoidOneOneOneIsometry u =
      WithMetric.toWithMetric (ellipsoidMetric one_pos one_pos one_pos) u := by
  change (WithMetric.diffeomorph (ellipsoidMetric one_pos one_pos one_pos) ∞).symm u = _
  rw [WithMetric.coe_diffeomorph_symm ∞]

/-- Coordinate-permutation Riemannian isometry between ellipsoids `Ellipsoid hA hB hC` and
`Ellipsoid hA' hB' hC'` whenever `(A', B', C')` permutes `(A, B, C)` along `σ`. -/
def ellipsoidPermIsometry {A B C A' B' C' : ℝ}
    {hA : 0 < A} {hB : 0 < B} {hC : 0 < C}
    {hA' : 0 < A'} {hB' : 0 < B'} {hC' : 0 < C'}
    (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ i, ellipsoidWeight A' B' C' (σ i) = ellipsoidWeight A B C i) :
    TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2)
      (Ellipsoid hA hB hC) (Ellipsoid hA' hB' hC') :=
  let e : EllipsoidAmbient ≃ₗᵢ[ℝ] EllipsoidAmbient :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  let d : Ellipsoid hA hB hC ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Ellipsoid hA' hB' hC' :=
    (WithMetric.diffeomorph (ellipsoidMetric hA hB hC) ∞).trans
      ((e.unitSphereDiffeomorph (n := 2) (k := 2) ∞).trans
        (WithMetric.diffeomorph (ellipsoidMetric hA' hB' hC') ∞).symm)
  have hcoe_us : ⇑(e.unitSphereDiffeomorph (n := 2) (k := 2) ∞) =
      LinearIsometryEquiv.unitSphereEquiv e := by
    rw [← Diffeomorph.coe_toEquiv, LinearIsometryEquiv.unitSphereDiffeomorph_toEquiv]
  have hd_coe (p : Ellipsoid hA hB hC) :
      d p = WithMetric.toWithMetric (ellipsoidMetric hA' hB' hC')
        (LinearIsometryEquiv.unitSphereEquiv e p.ofWithMetric) := by
    change ((WithMetric.diffeomorph (ellipsoidMetric hA' hB' hC') ∞).symm
      (e.unitSphereDiffeomorph (n := 2) (k := 2) ∞
        ((WithMetric.diffeomorph (ellipsoidMetric hA hB hC) ∞) p))) = _
    rw [WithMetric.coe_diffeomorph_symm ∞, WithMetric.coe_diffeomorph ∞, hcoe_us]
  { toDiffeomorph := d
    inner_mfderiv' := fun p v w ↦ by
      have hd_diff : MDifferentiableAt (𝓡 2) (𝓡 2) (⇑d) p :=
        (d.contMDiff.mdifferentiable (by simp)) p
      have hu_diff : MDifferentiableAt (𝓡 2) (𝓡 2)
          (LinearIsometryEquiv.unitSphereEquiv e) p.ofWithMetric :=
        ((e.contMDiff_unitSphereEquiv (n := 2) (k := 2) (m := 1)).mdifferentiable
          one_ne_zero) p.ofWithMetric
      have hcomp_ofWith : WithMetric.ofWithMetric ∘ ⇑d =
          LinearIsometryEquiv.unitSphereEquiv e ∘ WithMetric.ofWithMetric :=
        funext fun q ↦ by rw [Function.comp_apply, hd_coe q]; rfl
      have hbase : (d p).ofWithMetric = LinearIsometryEquiv.unitSphereEquiv e p.ofWithMetric := by
        rw [hd_coe p, WithMetric.ofWithMetric_toWithMetric]
      have himm (z : TangentSpace (𝓡 2) p) :
          mvfderiv (𝓡 2) (ellipsoidImmersion A' B' C') (d p).ofWithMetric
              (mfderiv (𝓡 2) (𝓡 2) WithMetric.ofWithMetric (d p) (mfderiv (𝓡 2) (𝓡 2) ⇑d p z)) =
            e (mvfderiv (𝓡 2) (ellipsoidImmersion A B C) p.ofWithMetric
              (mfderiv (𝓡 2) (𝓡 2) WithMetric.ofWithMetric p z)) := by
        have hm1 : mfderiv (𝓡 2) (𝓡 2) WithMetric.ofWithMetric (d p)
              (mfderiv (𝓡 2) (𝓡 2) ⇑d p z) =
            mfderiv (𝓡 2) (𝓡 2) (LinearIsometryEquiv.unitSphereEquiv e) p.ofWithMetric
              (mfderiv (𝓡 2) (𝓡 2) WithMetric.ofWithMetric p z) := by
          rw [← mfderiv_comp_apply p (WithMetric.hasMFDerivAt_ofWithMetric (d p)).mdifferentiableAt
              hd_diff,
            ← mfderiv_comp_apply p hu_diff
              (WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt,
            hcomp_ofWith]
        rw [hm1, hbase, mvfderiv_ellipsoidImmersion, ContinuousLinearMap.comp_apply,
          LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv e p.ofWithMetric,
          mvfderiv_ellipsoidImmersion, ContinuousLinearMap.comp_apply]
        ext i
        have hi := hσ (σ.symm i)
        rw [Equiv.apply_symm_apply] at hi
        change ellipsoidWeight A' B' C' i *
            (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ _).ofLp i =
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
            (ellipsoidScale A B C _)).ofLp i
        simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
          ellipsoidScale_apply, hi]
      change inner ℝ (mfderiv (𝓡 2) (𝓡 2) ⇑d p v) (mfderiv (𝓡 2) (𝓡 2) ⇑d p w) = inner ℝ v w
      let g₁ := ellipsoidMetric hA hB hC
      let g₂ := ellipsoidMetric hA' hB' hC'
      let f₁ : UnitSphereTwo → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun q a b ↦ g₁.inner q a b
      let f₂ : UnitSphereTwo → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun q a b ↦ g₂.inner q a b
      rw [WithMetric.inner_def, WithMetric.inner_def]
      change f₂ (d p).ofWithMetric
          (mfderiv (𝓡 2) (𝓡 2) WithMetric.ofWithMetric (d p) (mfderiv (𝓡 2) (𝓡 2) ⇑d p v))
          (mfderiv (𝓡 2) (𝓡 2) WithMetric.ofWithMetric (d p) (mfderiv (𝓡 2) (𝓡 2) ⇑d p w)) =
        f₁ p.ofWithMetric
          (mfderiv (𝓡 2) (𝓡 2) WithMetric.ofWithMetric p v)
          (mfderiv (𝓡 2) (𝓡 2) WithMetric.ofWithMetric p w)
      dsimp only [f₁, f₂, g₁, g₂, ellipsoidMetric]
      rw [TauCeti.inducedRiemannianMetric_inner, TauCeti.inducedRiemannianMetric_inner]
      exact (congrArg₂ (inner ℝ) (himm v) (himm w)).trans (e.inner_map_map _ _) }

/-- Canonical outward orientation on `Ellipsoid hA hB hC`, pulled back from the outward normal
orientation of `UnitSphereTwo`. -/
def ellipsoidOrientation {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    Manifold.Orientation (𝓡 2) (Ellipsoid hA hB hC) (Fin 2) :=
  TauCeti.Manifold.Orientation.pullback
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation)
    (WithMetric.contMDiff_ofWithMetric (g := ellipsoidMetric hA hB hC))
    (fun x ↦ ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace (𝓡 2) x),
      by rw [WithMetric.mfderiv_ofWithMetric]; rfl⟩)
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

/-- Variational Laplace–Beltrami eigenvalues of `Ellipsoid one_pos one_pos one_pos` equal those of
`UnitSphereTwo`. -/
theorem laplaceEigenvalue_ellipsoid_one_one_one (k : ℕ) :
    laplaceEigenvalue (𝓡 2) (Ellipsoid one_pos one_pos one_pos) k =
      laplaceEigenvalue (𝓡 2) UnitSphereTwo k :=
  (laplaceEigenvalue_eq_of_isometry ellipsoidOneOneOneIsometry k).symm

/-- First smooth nonzero Laplace–Beltrami eigenvalue of `Ellipsoid one_pos one_pos one_pos` equals
that of `UnitSphereTwo`. -/
theorem firstLaplaceEigenvalue_ellipsoid_one_one_one :
    firstLaplaceEigenvalue (𝓡 2) (Ellipsoid one_pos one_pos one_pos) =
      firstLaplaceEigenvalue (𝓡 2) UnitSphereTwo :=
  (firstLaplaceEigenvalue_of_riemannianIsometry ellipsoidOneOneOneIsometry).symm

/-- Variational Laplace–Beltrami eigenvalues of an ellipsoid are invariant under permuting its
semi-axes. -/
theorem laplaceEigenvalue_ellipsoid_perm {A B C A' B' C' : ℝ}
    {hA : 0 < A} {hB : 0 < B} {hC : 0 < C}
    {hA' : 0 < A'} {hB' : 0 < B'} {hC' : 0 < C'}
    (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ i, ellipsoidWeight A' B' C' (σ i) = ellipsoidWeight A B C i) (k : ℕ) :
    laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) k =
      laplaceEigenvalue (𝓡 2) (Ellipsoid hA' hB' hC') k :=
  laplaceEigenvalue_eq_of_isometry (ellipsoidPermIsometry σ hσ) k

/-- First smooth nonzero Laplace–Beltrami eigenvalue of an ellipsoid is invariant under permuting
its semi-axes. -/
theorem firstLaplaceEigenvalue_ellipsoid_perm {A B C A' B' C' : ℝ}
    {hA : 0 < A} {hB : 0 < B} {hC : 0 < C}
    {hA' : 0 < A'} {hB' : 0 < B'} {hC' : 0 < C'}
    (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ i, ellipsoidWeight A' B' C' (σ i) = ellipsoidWeight A B C i) :
    firstLaplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) =
      firstLaplaceEigenvalue (𝓡 2) (Ellipsoid hA' hB' hC') :=
  firstLaplaceEigenvalue_of_riemannianIsometry (ellipsoidPermIsometry σ hσ)

end EllipsoidCarrier

/-! ### 2. Gaussian Curvature of `2`-Manifolds and Ellipsoids -/

section GaussianCurvature

section GeneralTwoManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Gaussian curvature `K_g(x) = (1 / 2) * Scal_g(x)` of a smooth Riemannian manifold `(M, g)`. -/
def gaussianCurvature (x : M) : ℝ :=
  (1 / 2 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x

/-- Definitional formula for `gaussianCurvature`. -/
theorem gaussianCurvature_def (x : M) :
    gaussianCurvature I M x =
      (1 / 2 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x :=
  (rfl)

/-- Gaussian curvature is preserved by smooth Riemannian isometries. -/
theorem gaussianCurvature_eq_of_isometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) (x : M) :
    gaussianCurvature J N (Φ x) = gaussianCurvature I M x := by
  rw [gaussianCurvature_def, gaussianCurvature_def,
    Φ.isLocalRiemannianIsometry.scalarCurvature_map x]

/-- On any smooth Riemannian `2`-manifold, the Ricci tensor equals `K_g(x) • g_x`:
`Ric_g(x)(u, v) = gaussianCurvature I M x * inner ℝ u v`. -/
theorem ricciTensor_eq_gaussianCurvature_smul
    (hn : Module.finrank ℝ E = 2) (x : M) (u v : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
      gaussianCurvature I M x * inner ℝ u v := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  change cov.ricciTensor x u v = gaussianCurvature I M x * inner ℝ u v
  have hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov :=
    CovariantDerivative.isMetricCompatible_leviCivitaConnection I
  let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr (by rw [TauCeti.finrank_tangentSpace, hn]))
  have he00 : inner ℝ (e 0) (e 0) = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 0, one_pow]
  have he11 : inner ℝ (e 1) (e 1) = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 1, one_pow]
  have he01 : inner ℝ (e 0) (e 1) = 0 := e.orthonormal.2 (by decide)
  have he10 : inner ℝ (e 1) (e 0) = 0 := e.orthonormal.2 (by decide)
  have h01 : cov.ricciTensor x (e 0) (e 1) = 0 := by
    rw [cov.ricciTensor_eq_sum_inner x e (e 0) (e 1), Fin.sum_univ_two, cov.curvatureTensor_self]
    simp only [LinearMap.zero_apply, inner_zero_right, zero_add]
    rw [real_inner_comm]
    have hneg := hcov.inner_curvatureTensor_eq_neg x (e 1) (e 0) (e 1) (e 1)
    rw [real_inner_comm (cov.curvatureTensor x (e 1) (e 0) (e 1)) (e 1)] at hneg
    linarith
  have h10 : cov.ricciTensor x (e 1) (e 0) = 0 := by
    rw [cov.ricciTensor_eq_sum_inner x e (e 1) (e 0), Fin.sum_univ_two, cov.curvatureTensor_self]
    simp only [LinearMap.zero_apply, inner_zero_right, add_zero]
    rw [real_inner_comm]
    have hneg := hcov.inner_curvatureTensor_eq_neg x (e 0) (e 1) (e 0) (e 0)
    rw [real_inner_comm (cov.curvatureTensor x (e 0) (e 1) (e 0)) (e 0)] at hneg
    linarith
  have h00_eq_11 : cov.ricciTensor x (e 0) (e 0) = cov.ricciTensor x (e 1) (e 1) := by
    rw [cov.ricciTensor_eq_sum_inner x e (e 0) (e 0), cov.ricciTensor_eq_sum_inner x e (e 1) (e 1),
      Fin.sum_univ_two, Fin.sum_univ_two, cov.curvatureTensor_self, cov.curvatureTensor_self]
    simp only [LinearMap.zero_apply, inner_zero_right, zero_add, add_zero]
    simpa only [real_inner_comm] using hcov.inner_curvatureTensor_swap_pairs
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) x (e 1) (e 0) (e 0) (e 1)
  have hK : cov.ricciTensor x (e 0) (e 0) = gaussianCurvature I M x := by
    rw [gaussianCurvature_def, cov.scalarCurvature_eq_sum x e, Fin.sum_univ_two, h00_eq_11]
    ring
  have hK1 : cov.ricciTensor x (e 1) (e 1) = gaussianCurvature I M x := h00_eq_11.symm.trans hK
  conv_lhs => rw [← e.sum_repr' u, ← e.sum_repr' v]
  conv_rhs => rw [← e.sum_repr' u, ← e.sum_repr' v]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    h01, h10, hK, hK1, he00, he11, he01, he10]
  ring

end GeneralTwoManifold

private lemma mvfderiv_ellipsoidCoe_apply {A B C : ℝ} {hA : 0 < A} {hB : 0 < B} {hC : 0 < C}
    (y : Ellipsoid hA hB hC) (z : TangentSpace (𝓡 2) y) :
    mvfderiv (𝓡 2) (ellipsoidCoe (hA := hA) (hB := hB) (hC := hC)) y z =
      ellipsoidScale A B C
        (mvfderiv (𝓡 2) (((↑) : UnitSphereTwo → EllipsoidAmbient) ∘ WithMetric.ofWithMetric)
          y z) := by
  have hf₁_md : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EllipsoidAmbient)
      (((↑) : UnitSphereTwo → EllipsoidAmbient) ∘ WithMetric.ofWithMetric) y :=
    (((contMDiff_coe_sphere (n := 2) (m := ∞)).comp
      WithMetric.contMDiff_ofWithMetric).mdifferentiable (by simp)) y
  change mvfderiv (𝓡 2) (⇑(ellipsoidScale A B C) ∘
    (((↑) : UnitSphereTwo → EllipsoidAmbient) ∘ WithMetric.ofWithMetric)) y z = _
  rw [mvfderiv_comp_apply y (mdifferentiableAt_ellipsoidScale A B C _) hf₁_md,
    mvfderiv_eq_fderiv, (ellipsoidScale A B C).fderiv]
  rfl

private def ellipsoidDualVec {A B C : ℝ} {hA : 0 < A} {hB : 0 < B} {hC : 0 < C}
    (p : Ellipsoid hA hB hC) : EllipsoidAmbient :=
  ellipsoidScale A⁻¹ B⁻¹ C⁻¹ (p.ofWithMetric : EllipsoidAmbient)

private def ellipsoidUnitNormal {A B C : ℝ} {hA : 0 < A} {hB : 0 < B} {hC : 0 < C}
    (p : Ellipsoid hA hB hC) :
    TangentSpace 𝓘(ℝ, EllipsoidAmbient) (ellipsoidCoe p) :=
  let w := ellipsoidDualVec p
  (NormedSpace.fromTangentSpace (ellipsoidCoe p)).symm (‖w‖⁻¹ • w)

private lemma ellipsoidCoe_inner_ellipsoidDualVec {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (p : Ellipsoid hA hB hC) :
    inner ℝ (ellipsoidCoe p) (ellipsoidDualVec p) = 1 := by
  have hu : ‖(p.ofWithMetric : EllipsoidAmbient)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp p.ofWithMetric.property
  change inner ℝ (ellipsoidScale A B C (p.ofWithMetric : EllipsoidAmbient))
    (ellipsoidScale A⁻¹ B⁻¹ C⁻¹ (p.ofWithMetric : EllipsoidAmbient)) = 1
  rw [ellipsoidScale_symm, ← ContinuousLinearMap.comp_apply, ellipsoidScale_comp,
    mul_inv_cancel₀ hA.ne', mul_inv_cancel₀ hB.ne', mul_inv_cancel₀ hC.ne', ellipsoidScale_one,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hu, one_pow]

private lemma ellipsoidDualVec_ne_zero {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (p : Ellipsoid hA hB hC) :
    ellipsoidDualVec p ≠ 0 := fun h ↦ by
  have h1 := ellipsoidCoe_inner_ellipsoidDualVec hA hB hC p
  simp [h] at h1

private lemma inner_mvfderiv_ellipsoidCoe_dual {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (y : Ellipsoid hA hB hC)
    (z : TangentSpace (𝓡 2) y) :
    inner ℝ (mvfderiv (𝓡 2) (ellipsoidCoe (hA := hA) (hB := hB) (hC := hC)) y z)
      (ellipsoidDualVec y) = 0 := by
  rw [mvfderiv_ellipsoidCoe_apply, ellipsoidDualVec, ellipsoidScale_symm]
  change inner ℝ _ ((ellipsoidScale A B C).comp (ellipsoidScale A⁻¹ B⁻¹ C⁻¹)
    (y.ofWithMetric : EllipsoidAmbient)) = 0
  rw [ellipsoidScale_comp, mul_inv_cancel₀ hA.ne', mul_inv_cancel₀ hB.ne',
    mul_inv_cancel₀ hC.ne', ellipsoidScale_one, ContinuousLinearMap.id_apply,
    WithMetric.mvfderiv_comp_ofWithMetric_apply, real_inner_comm]
  exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (n := 2) y.ofWithMetric _

private lemma ellipsoidUnitNormal_mem_orthogonal {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (p : Ellipsoid hA hB hC) :
    ellipsoidUnitNormal p ∈
      (LinearMap.range (mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient)
        (ellipsoidCoe (hA := hA) (hB := hB) (hC := hC)) p).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
  change inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) (ellipsoidCoe (hA := hA) (hB := hB)
    (hC := hC)) p v) (ellipsoidUnitNormal p) = 0
  rw [inner_tangentSpace_vectorSpace]
  dsimp only [ellipsoidUnitNormal]
  rw [ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_right,
    ← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    inner_mvfderiv_ellipsoidCoe_dual hA hB hC p v, mul_zero]

/-- Helper computing the scalar second fundamental form of `ellipsoidCoe` at `p` along
`ellipsoidUnitNormal p`. -/
private theorem scalarSecondFundamentalForm_ellipsoidCoe {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (p : Ellipsoid hA hB hC)
    (u₁ u₂ : TangentSpace (𝓡 2) p) :
    scalarSecondFundamentalForm (𝓡 2) 𝓘(ℝ, EllipsoidAmbient)
        (ellipsoidCoe (hA := hA) (hB := hB) (hC := hC)) p (ellipsoidUnitNormal p) u₁ u₂ =
      ‖ellipsoidDualVec p‖⁻¹ *
        inner ℝ
          (mvfderiv (𝓡 2) (((↑) : UnitSphereTwo → EllipsoidAmbient) ∘ WithMetric.ofWithMetric)
            p u₁)
          (mvfderiv (𝓡 2) (((↑) : UnitSphereTwo → EllipsoidAmbient) ∘ WithMetric.ofWithMetric)
            p u₂) := by
  set φ := ellipsoidCoe (hA := hA) (hB := hB) (hC := hC)
  set f₁ : Ellipsoid hA hB hC → EllipsoidAmbient :=
    (((↑) : UnitSphereTwo → EllipsoidAmbient) ∘ WithMetric.ofWithMetric)
  set g' : Ellipsoid hA hB hC → EllipsoidAmbient := ellipsoidDualVec
  have hf₁_cd : ContMDiff (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞ f₁ :=
    (contMDiff_coe_sphere (n := 2) (m := ∞)).comp WithMetric.contMDiff_ofWithMetric
  have hφ_cd : ContMDiff (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞ φ := contMDiff_ellipsoidCoe hA hB hC
  have hg'_cd : ContMDiff (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞ g' :=
    ((ellipsoidScale A⁻¹ B⁻¹ C⁻¹).contDiff.contMDiff.of_le le_top).comp hf₁_cd
  have hg'_mvf (z : TangentSpace (𝓡 2) p) :
      mvfderiv (𝓡 2) g' p z = ellipsoidScale A⁻¹ B⁻¹ C⁻¹ (mvfderiv (𝓡 2) f₁ p z) := by
    change mvfderiv (𝓡 2) (⇑(ellipsoidScale A⁻¹ B⁻¹ C⁻¹) ∘ f₁) p z = _
    rw [mvfderiv_comp_apply p (mdifferentiableAt_ellipsoidScale A⁻¹ B⁻¹ C⁻¹ _)
        (hf₁_cd.mdifferentiable (by simp) p),
      mvfderiv_eq_fderiv, (ellipsoidScale A⁻¹ B⁻¹ C⁻¹).fderiv]
    rfl
  obtain ⟨V, hV_cd, hVp⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 2)
    (EuclideanSpace ℝ (Fin 2)) (2 : ℕ∞ω) u₂
  have hV_md : MDifferentiableAt (𝓡 2) (𝓡 2).tangent (T% V) p :=
    (hV_cd.mdifferentiable (by norm_num)) p
  have hmvf_V_md : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EllipsoidAmbient)
      (fun y ↦ mvfderiv (𝓡 2) φ y (V y)) p := by
    have : IsManifold (𝓡 2) (minSmoothness ℝ 2) (Ellipsoid hA hB hC) :=
      IsManifold.of_le (n := ∞) (by simp)
    exact TauCeti.mdifferentiableAt_mvfderiv_apply (hφ_cd p) (by simp) hV_md
  have hprod := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hmvf_V_md
    (hg'_cd.mdifferentiable (by simp) p) u₁
  have hconst_zero : mvfderiv (𝓡 2)
      (fun y ↦ inner ℝ (mvfderiv (𝓡 2) φ y (V y)) (g' y)) p u₁ = 0 := by
    have hfun : (fun y ↦ inner ℝ (mvfderiv (𝓡 2) φ y (V y)) (g' y)) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ inner_mvfderiv_ellipsoidCoe_dual hA hB hC y (V y)
    rw [hfun, mvfderiv_const, zero_apply]
  rw [hconst_zero] at hprod
  have hcov_eq : ambientCovDerivAlong (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) φ V p u₁ =
      (NormedSpace.fromTangentSpace (φ p)).symm
        (mvfderiv (𝓡 2) (fun y ↦ mvfderiv (𝓡 2) φ y (V y)) p u₁) := by
    have hmem : φ p ∈ (trivializationAt EllipsoidAmbient
        (TangentSpace 𝓘(ℝ, EllipsoidAmbient)) (φ p)).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt _ _ _
    have hc := continuousLinearMapAt_ambientCovDerivAlong
      ((hφ_cd.of_le (by simp)).contMDiffAt) hV_md u₁
    apply ((trivializationAt EllipsoidAmbient
      (TangentSpace 𝓘(ℝ, EllipsoidAmbient)) (φ p)).continuousLinearEquivAt ℝ (φ p) hmem
      ).injective
    rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem, hc,
      christoffelMap_leviCivita_model_space, zero_apply, zero_apply, add_zero]
    simp; rfl
  rw [scalarSecondFundamentalForm_def, ← hVp,
    manifoldSecondFundamentalForm_eq_of_section ((hφ_cd.of_le (by simp)).contMDiffAt) hV_md u₁,
    Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (ellipsoidUnitNormal_mem_orthogonal hA hB hC p),
    inner_tangentSpace_vectorSpace]
  dsimp only [ellipsoidUnitNormal]
  rw [ContinuousLinearEquiv.apply_symm_apply, hcov_eq, ContinuousLinearEquiv.apply_symm_apply,
    real_inner_smul_right, hVp]
  have hinner_diff : inner ℝ (mvfderiv (𝓡 2) (fun y ↦ mvfderiv (𝓡 2) φ y (V y)) p u₁)
        (ellipsoidDualVec p) =
      -inner ℝ (mvfderiv (𝓡 2) φ p u₂) (mvfderiv (𝓡 2) g' p u₁) := by
    rw [hVp] at hprod; dsimp only [g'] at hprod; linarith
  rw [hinner_diff, mvfderiv_ellipsoidCoe_apply, hg'_mvf, ellipsoidScale_symm]
  have hcancel : ellipsoidScale A B C (ellipsoidScale A⁻¹ B⁻¹ C⁻¹ (mvfderiv (𝓡 2) f₁ p u₁)) =
      mvfderiv (𝓡 2) f₁ p u₁ := by
    rw [← ContinuousLinearMap.comp_apply, ellipsoidScale_comp, mul_inv_cancel₀ hA.ne',
      mul_inv_cancel₀ hB.ne', mul_inv_cancel₀ hC.ne', ellipsoidScale_one,
      ContinuousLinearMap.id_apply]
  rw [hcancel, real_inner_comm]; ring

private lemma matrixOf_mul_transpose_apply (r c : Fin 3 → EllipsoidAmbient) (i j : Fin 3) :
    ((Matrix.of fun a b ↦ r a b) * (Matrix.of fun a b ↦ c a b)ᵀ) i j = inner ℝ (r i) (c j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  ring

private lemma gaussianCurvature_ellipsoid_det_aux {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (p : Ellipsoid hA hB hC)
    (e : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p))
    (hφ : IsIsometricImmersion (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞
      (ellipsoidCoe (hA := hA) (hB := hB) (hC := hC))) :
    let v₀ : EllipsoidAmbient := mvfderiv (𝓡 2)
      (((↑) : UnitSphereTwo → EllipsoidAmbient) ∘ WithMetric.ofWithMetric) p (e 0)
    let v₁ : EllipsoidAmbient := mvfderiv (𝓡 2)
      (((↑) : UnitSphereTwo → EllipsoidAmbient) ∘ WithMetric.ofWithMetric) p (e 1)
    ‖ellipsoidDualVec p‖⁻¹ ^ 2 =
      (inner ℝ v₀ v₀ * inner ℝ v₁ v₁ - inner ℝ v₀ v₁ ^ 2) * (A * B * C) ^ 2 := by
  intro v₀ v₁
  set φ := ellipsoidCoe (hA := hA) (hB := hB) (hC := hC)
  set u : EllipsoidAmbient := (p.ofWithMetric : EllipsoidAmbient)
  set w : EllipsoidAmbient := ellipsoidDualVec p
  set ν₀ : EllipsoidAmbient := ‖w‖⁻¹ • w
  set e₀ : EllipsoidAmbient := mvfderiv (𝓡 2) φ p (e 0)
  set e₁ : EllipsoidAmbient := mvfderiv (𝓡 2) φ p (e 1)
  have hν₀_norm : ‖ν₀‖ = 1 := norm_smul_inv_norm (ellipsoidDualVec_ne_zero hA hB hC p)
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp p.ofWithMetric.property
  have he_inner (a b : Fin 2) :
      inner ℝ (mvfderiv (𝓡 2) φ p (e a)) (mvfderiv (𝓡 2) φ p (e b)) = inner ℝ (e a) (e b) := by
    rw [← inner_mfderiv_eq_inner_mvfderiv, hφ.inner_mfderiv]
  have he₀₀ : inner ℝ e₀ e₀ = 1 := by
    rw [he_inner 0 0, real_inner_self_eq_norm_sq, e.orthonormal.1 0, one_pow]
  have he₁₁ : inner ℝ e₁ e₁ = 1 := by
    rw [he_inner 1 1, real_inner_self_eq_norm_sq, e.orthonormal.1 1, one_pow]
  have he₀₁ : inner ℝ e₀ e₁ = 0 := by rw [he_inner 0 1, e.orthonormal.2 (by decide)]
  have he₁₀ : inner ℝ e₁ e₀ = 0 := by rw [real_inner_comm, he₀₁]
  have he_ν (a : Fin 2) : inner ℝ (mvfderiv (𝓡 2) φ p (e a)) ν₀ = 0 := by
    dsimp only [ν₀, w]
    rw [real_inner_smul_right, inner_mvfderiv_ellipsoidCoe_dual hA hB hC p (e a), mul_zero]
  have he₀ν : inner ℝ e₀ ν₀ = 0 := he_ν 0
  have he₁ν : inner ℝ e₁ ν₀ = 0 := he_ν 1
  have hνν : inner ℝ ν₀ ν₀ = 1 := by rw [real_inner_self_eq_norm_sq, hν₀_norm, one_pow]
  have hv_u (a : Fin 2) : inner ℝ (mvfderiv (𝓡 2)
      (((↑) : UnitSphereTwo → EllipsoidAmbient) ∘ WithMetric.ofWithMetric) p (e a)) u = 0 := by
    rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, real_inner_comm]
    exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (n := 2) p.ofWithMetric _
  have hv₀u : inner ℝ v₀ u = 0 := hv_u 0
  have hv₁u : inner ℝ v₁ u = 0 := hv_u 1
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  let M_V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦ ![v₀, v₁, u] a b
  let M_B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦ ![e₀, e₁, ν₀] a b
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (ellipsoidWeight A B C)
  have hdet_MB_sq : M_B.det ^ 2 = 1 := by
    have hMB_entry (i j : Fin 3) :
        (M_B * M_Bᵀ) i j = inner ℝ (![e₀, e₁, ν₀] i) (![e₀, e₁, ν₀] j) :=
      matrixOf_mul_transpose_apply ![e₀, e₁, ν₀] ![e₀, e₁, ν₀] i j
    have hMB_orth : M_B * M_Bᵀ = 1 := by
      ext i j; rw [hMB_entry, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> dsimp
      · exact he₀₀
      · exact he₀₁
      · exact he₀ν
      · exact he₁₀
      · exact he₁₁
      · exact he₁ν
      · rw [real_inner_comm]; exact he₀ν
      · rw [real_inner_comm]; exact he₁ν
      · exact hνν
    calc M_B.det ^ 2 = M_B.det * M_Bᵀ.det := by rw [Matrix.det_transpose, sq]
      _ = (M_B * M_Bᵀ).det := (Matrix.det_mul M_B M_Bᵀ).symm
      _ = 1 := by rw [hMB_orth, Matrix.det_one]
  let P : Matrix (Fin 3) (Fin 3) ℝ := (M_V * D) * M_Bᵀ
  have hMVD : ∀ i j : Fin 3, (M_V * D) i j = ![e₀, e₁, φ p] i j := by
    intro i j
    simp only [M_V, D, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.of_apply]
    fin_cases i
    · change v₀ j * ellipsoidWeight A B C j = e₀ j
      rw [show e₀ = ellipsoidScale A B C v₀ from mvfderiv_ellipsoidCoe_apply p (e 0),
        ellipsoidScale_apply, mul_comm]
    · change v₁ j * ellipsoidWeight A B C j = e₁ j
      rw [show e₁ = ellipsoidScale A B C v₁ from mvfderiv_ellipsoidCoe_apply p (e 1),
        ellipsoidScale_apply, mul_comm]
    · change u j * ellipsoidWeight A B C j = ellipsoidScale A B C u j
      rw [ellipsoidScale_apply, mul_comm]
  have hMVD_mat : M_V * D = Matrix.of fun a b ↦ ![e₀, e₁, φ p] a b := by
    ext i j; exact hMVD i j
  have hP_entry (i j : Fin 3) : P i j = inner ℝ (![e₀, e₁, φ p] i) (![e₀, e₁, ν₀] j) := by
    dsimp only [P]
    rw [hMVD_mat]
    exact matrixOf_mul_transpose_apply ![e₀, e₁, φ p] ![e₀, e₁, ν₀] i j
  have hpw' : inner ℝ (φ p) ν₀ = ‖w‖⁻¹ := by
    rw [show ν₀ = ‖w‖⁻¹ • w from rfl, real_inner_smul_right,
      ellipsoidCoe_inner_ellipsoidDualVec hA hB hC p, mul_one]
  have hP00 : P 0 0 = 1 := (hP_entry 0 0).trans he₀₀
  have hP01 : P 0 1 = 0 := (hP_entry 0 1).trans he₀₁
  have hP02 : P 0 2 = 0 := (hP_entry 0 2).trans he₀ν
  have hP10 : P 1 0 = 0 := (hP_entry 1 0).trans he₁₀
  have hP11 : P 1 1 = 1 := (hP_entry 1 1).trans he₁₁
  have hP12 : P 1 2 = 0 := (hP_entry 1 2).trans he₁ν
  have hP22 : P 2 2 = ‖w‖⁻¹ := (hP_entry 2 2).trans hpw'
  have hP_det : P.det = ‖w‖⁻¹ := by
    rw [Matrix.det_fin_three, hP00, hP01, hP02, hP10, hP11, hP12, hP22]
    ring
  have hdet_MV_sq : M_V.det ^ 2 = inner ℝ v₀ v₀ * inner ℝ v₁ v₁ - inner ℝ v₀ v₁ ^ 2 := by
    have hMV (i j : Fin 3) : (M_V * M_Vᵀ) i j = inner ℝ (![v₀, v₁, u] i) (![v₀, v₁, u] j) :=
      matrixOf_mul_transpose_apply ![v₀, v₁, u] ![v₀, v₁, u] i j
    have h00 : (M_V * M_Vᵀ) 0 0 = inner ℝ v₀ v₀ := hMV 0 0
    have h11 : (M_V * M_Vᵀ) 1 1 = inner ℝ v₁ v₁ := hMV 1 1
    have h01 : (M_V * M_Vᵀ) 0 1 = inner ℝ v₀ v₁ := hMV 0 1
    have h10 : (M_V * M_Vᵀ) 1 0 = inner ℝ v₀ v₁ := by
      rw [hMV 1 0]; change inner ℝ v₁ v₀ = inner ℝ v₀ v₁; exact real_inner_comm _ _
    have h02 : (M_V * M_Vᵀ) 0 2 = 0 := by rw [hMV 0 2]; exact hv₀u
    have h12 : (M_V * M_Vᵀ) 1 2 = 0 := by rw [hMV 1 2]; exact hv₁u
    have h20 : (M_V * M_Vᵀ) 2 0 = 0 := by
      rw [hMV 2 0]; change inner ℝ u v₀ = 0; rw [real_inner_comm]; exact hv₀u
    have h21 : (M_V * M_Vᵀ) 2 1 = 0 := by
      rw [hMV 2 1]; change inner ℝ u v₁ = 0; rw [real_inner_comm]; exact hv₁u
    have h22 : (M_V * M_Vᵀ) 2 2 = 1 := by rw [hMV 2 2]; exact huu
    have hsq : M_V.det ^ 2 = (M_V * M_Vᵀ).det := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    rw [hsq, Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    ring
  have hdet_D : D.det = A * B * C := by
    dsimp only [D]
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [ellipsoidWeight_zero, ellipsoidWeight_one, ellipsoidWeight_two]
  have hdet_P : P.det = M_V.det * D.det * M_B.det := by
    dsimp only [P]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  calc ‖w‖⁻¹ ^ 2 = P.det ^ 2 := by rw [hP_det]
    _ = M_V.det ^ 2 * D.det ^ 2 * M_B.det ^ 2 := by rw [hdet_P]; ring
    _ = (inner ℝ v₀ v₀ * inner ℝ v₁ v₁ - inner ℝ v₀ v₁ ^ 2) * (A * B * C) ^ 2 := by
      rw [hdet_MV_sq, hdet_D, hdet_MB_sq, mul_one]

/-- **Exact Gaussian curvature of an ellipsoid** `(E_{A,B,C}, g)` at every `p : Ellipsoid hA hB hC`:
`K(p) = 1 / (A² B² C² (x² / A⁴ + y² / B⁴ + z² / C⁴)²)`. -/
theorem gaussianCurvature_ellipsoid {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (p : Ellipsoid hA hB hC) :
    gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p =
      1 / (A ^ 2 * B ^ 2 * C ^ 2 *
        (ellipsoidCoe p 0 ^ 2 / A ^ 4 + ellipsoidCoe p 1 ^ 2 / B ^ 4 +
          ellipsoidCoe p 2 ^ 2 / C ^ 4) ^ 2) := by
  set φ := ellipsoidCoe (hA := hA) (hB := hB) (hC := hC)
  set w : EllipsoidAmbient := ellipsoidDualVec p
  set ν : TangentSpace 𝓘(ℝ, EllipsoidAmbient) (φ p) := ellipsoidUnitNormal p
  have hφ : IsIsometricImmersion (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞ φ :=
    isIsometricImmersion_ellipsoidCoe hA hB hC
  have hwn_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (ellipsoidDualVec_ne_zero hA hB hC p)
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_tangentSpace_vectorSpace]
    dsimp only [ν, ellipsoidUnitNormal]
    rw [ContinuousLinearEquiv.apply_symm_apply, ← norm_eq_sqrt_real_inner]
    exact norm_smul_inv_norm (ellipsoidDualVec_ne_zero hA hB hC p)
  have hcodim : Module.finrank ℝ EllipsoidAmbient =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hgauss := scalarCurvature_submanifold_eq_ambient_sub_two_ricci_add_sq_sub_normSq
    (hφ.of_le (by norm_num)) p hcodim (ellipsoidUnitNormal_mem_orthogonal hA hB hC p) hν_norm
  rw [scalarCurvature_leviCivitaConnection_model_space,
    ricciTensor_leviCivitaConnection_model_space] at hgauss
  simp only [LinearMap.zero_apply, mul_zero, sub_self, zero_add] at hgauss
  let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex
      (finCongr (by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]))
  have hφ2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) 2 φ p :=
    ((hφ.contMDiff.of_le (by norm_num)).contMDiffAt)
  have hH : scalarMeanCurvature (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) φ p ν =
      scalarSecondFundamentalForm (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) φ p ν (e 0) (e 0) +
        scalarSecondFundamentalForm (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) φ p ν (e 1) (e 1) := by
    rw [scalarMeanCurvature_eq_sum hφ2 ν e, Fin.sum_univ_two]
  have hAsq : scalarSecondFundamentalFormNormSq (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) φ p ν =
      (scalarSecondFundamentalForm (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) φ p ν (e 0) (e 0)) ^ 2 +
        2 * (scalarSecondFundamentalForm (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) φ p ν (e 0) (e 1)) ^ 2 +
        (scalarSecondFundamentalForm (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) φ p ν (e 1) (e 1)) ^ 2 := by
    rw [scalarSecondFundamentalFormNormSq_eq_sum hφ2 ν e, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, scalarSecondFundamentalForm_symm hφ2 ν (e 1) (e 0)]
    ring
  set v₀ : EllipsoidAmbient := mvfderiv (𝓡 2)
    (((↑) : UnitSphereTwo → EllipsoidAmbient) ∘ WithMetric.ofWithMetric) p (e 0)
  set v₁ : EllipsoidAmbient := mvfderiv (𝓡 2)
    (((↑) : UnitSphereTwo → EllipsoidAmbient) ∘ WithMetric.ofWithMetric) p (e 1)
  have hK_gram : gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p =
      ‖w‖⁻¹ ^ 2 * (inner ℝ v₀ v₀ * inner ℝ v₁ v₁ - inner ℝ v₀ v₁ ^ 2) := by
    rw [gaussianCurvature_def, hgauss, hH, hAsq,
      scalarSecondFundamentalForm_ellipsoidCoe hA hB hC p (e 0) (e 0),
      scalarSecondFundamentalForm_ellipsoidCoe hA hB hC p (e 0) (e 1),
      scalarSecondFundamentalForm_ellipsoidCoe hA hB hC p (e 1) (e 1)]
    ring
  have hdet_id := gaussianCurvature_ellipsoid_det_aux hA hB hC p e hφ
  have hw_sq : ‖w‖ ^ 2 = φ p 0 ^ 2 / A ^ 4 + φ p 1 ^ 2 / B ^ 4 + φ p 2 ^ 2 / C ^ 4 := by
    have hcoord (i : Fin 3) : (p.ofWithMetric : EllipsoidAmbient) i =
        φ p i / ellipsoidWeight A B C i := by
      change _ = ellipsoidScale A B C (p.ofWithMetric : EllipsoidAmbient) i /
        ellipsoidWeight A B C i
      rw [ellipsoidScale_apply]
      have hne : ellipsoidWeight A B C i ≠ 0 := by
        fin_cases i <;> [exact hA.ne'; exact hB.ne'; exact hC.ne']
      field_simp [hne]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [w, ellipsoidDualVec, ellipsoidScale_apply, ellipsoidWeight_zero,
      ellipsoidWeight_one, ellipsoidWeight_two, hcoord 0, hcoord 1, hcoord 2]
    field_simp [hA.ne', hB.ne', hC.ne']
  have hK_simp : gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p *
      (A ^ 2 * B ^ 2 * C ^ 2 * ‖w‖ ^ 4) = 1 := by
    have hrew : (A ^ 2 * B ^ 2 * C ^ 2 * ‖w‖ ^ 4) = ‖w‖ ^ 4 * (A * B * C) ^ 2 := by ring
    rw [hK_gram, hrew]
    calc (‖w‖⁻¹ ^ 2 * (inner ℝ v₀ v₀ * inner ℝ v₁ v₁ - inner ℝ v₀ v₁ ^ 2)) *
          (‖w‖ ^ 4 * (A * B * C) ^ 2)
        = (‖w‖⁻¹ ^ 2 * ‖w‖ ^ 4) *
            ((inner ℝ v₀ v₀ * inner ℝ v₁ v₁ - inner ℝ v₀ v₁ ^ 2) * (A * B * C) ^ 2) := by ring
      _ = (‖w‖⁻¹ ^ 2 * ‖w‖ ^ 4) * ‖ellipsoidDualVec p‖⁻¹ ^ 2 := by rw [← hdet_id]
      _ = (‖w‖ ^ 2 * ‖w‖⁻¹ ^ 2) ^ 2 := by
        dsimp only [w]; ring
      _ = 1 := by
        rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hwn_ne), one_pow]
  apply eq_one_div_of_mul_eq_one_left
  rw [← hw_sq, show (‖w‖ ^ 2) ^ 2 = ‖w‖ ^ 4 by ring]
  exact hK_simp

end GaussianCurvature

/-! ### 3. Full Variational Spectrum of `S²` and `Λ₁ = λ₁` on Closed Manifolds -/

section SphereTwoSpectrumAndLambdaOne

open PaperLib.Analysis.Sobolev.SharpSobolev

private abbrev SphereTwoSucc : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

private lemma finrank_sphericalHarmonicLpSubmodule_of_card_three {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = 3) (d : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule ι d) = 2 * d + 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [MvPolynomial.finrank_sphericalHarmonicLpSubmodule]
  rcases d with _ | _ | d
  · simp [MvPolynomial.finrank_harmonicSubmodule_of_le_one]
  · simp [MvPolynomial.finrank_harmonicSubmodule_of_le_one, hcard]
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two, hcard,
      Nat.multichoose_eq, Nat.multichoose_eq,
      show 3 + (d + 2) - 1 = d + 4 by omega, show 3 + d - 1 = d + 2 by omega,
      (Nat.choose_symm (show d + 2 ≤ d + 4 by omega)).symm,
      (Nat.choose_symm (show d ≤ d + 2 by omega)).symm,
      show d + 4 - (d + 2) = 2 by omega, show d + 2 - d = 2 by omega,
      Nat.choose_two_right, Nat.choose_two_right,
      show d + 4 - 1 = d + 3 by omega, show d + 2 - 1 = d + 1 by omega]
    have h1 : (d + 4) * (d + 3) = (d + 2) * (d + 1) + 2 * (2 * (d + 2) + 1) := by ring
    omega

/-- Exact dimension of the degree-`d` spherical harmonic `L²` subspace on `S² ⊂ ℝ³`:
`dim H_d(S²) = 2 d + 1`. -/
theorem finrank_sphericalHarmonicLpSubmodule_fin_three (d : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) d) = 2 * d + 1 :=
  finrank_sphericalHarmonicLpSubmodule_of_card_three (Fintype.card_fin 3) d

private lemma finrank_sphericalHarmonicLpSubmodule_fin_two_succ (d : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (2 + 1)) d) = 2 * d + 1 :=
  finrank_sphericalHarmonicLpSubmodule_of_card_three (Fintype.card_fin (2 + 1)) d

private def harmonicLpToSmooth (k : ℕ) :
    MvPolynomial.sphericalHarmonicLpSubmodule (Fin (2 + 1)) k →ₗ[ℝ]
      C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯ where
  toFun f :=
    ⟨((MvPolynomial.sphericalHarmonicEquivLp k).symm f : C(SphereTwoSucc, ℝ)),
      MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule
        ((MvPolynomial.sphericalHarmonicEquivLp k).symm f).property⟩
  map_add' f g := ContMDiffMap.ext fun x ↦ by
    change (((MvPolynomial.sphericalHarmonicEquivLp k).symm (f + g) :
        MvPolynomial.sphericalHarmonicSubmodule (Fin (2 + 1)) k) :
        C(SphereTwoSucc, ℝ)) x = _
    rw [map_add]; rfl
  map_smul' r f := ContMDiffMap.ext fun x ↦ by
    change (((MvPolynomial.sphericalHarmonicEquivLp k).symm (r • f) :
        MvPolynomial.sphericalHarmonicSubmodule (Fin (2 + 1)) k) :
        C(SphereTwoSucc, ℝ)) x = _
    rw [map_smul]; rfl

private lemma toLpProb_harmonicLpToSmooth (k : ℕ)
    (f : MvPolynomial.sphericalHarmonicLpSubmodule (Fin (2 + 1)) k) :
    toLpProb (SobolevH1.ofSmooth (harmonicLpToSmooth k f)) = (f : Lp ℝ 2 _) := by
  rw [toLpProb_ofSmooth]
  exact congrArg Subtype.val ((MvPolynomial.sphericalHarmonicEquivLp k).apply_symm_apply f)

private lemma harmonicLpToSmooth_injective (k : ℕ) :
    Function.Injective (harmonicLpToSmooth k) := by
  intro f g hfg
  have h := congrArg (fun u : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯ ↦
    toLpProb (SobolevH1.ofSmooth u)) hfg
  rw [toLpProb_harmonicLpToSmooth, toLpProb_harmonicLpToSmooth] at h
  exact Subtype.ext h

private def harmonicSmoothSubmoduleTwo (d : ℕ) :
    Submodule ℝ C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯ :=
  LinearMap.range (harmonicLpToSmooth d)

private lemma mem_harmonicSmoothSubmoduleTwo_iff {d : ℕ}
    {w : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯} :
    w ∈ harmonicSmoothSubmoduleTwo d ↔
      ∃ p ∈ MvPolynomial.harmonicSubmodule (Fin (2 + 1)) ℝ d,
        w = harmonicSmooth 2 p := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨p, hp, hpf⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
      ((MvPolynomial.sphericalHarmonicEquivLp d).symm f).property
    refine ⟨p, hp, ContMDiffMap.ext fun x ↦ ?_⟩
    rw [harmonicSmooth_apply]
    exact congrArg (fun Y : C(SphereTwoSucc, ℝ) ↦ Y x) hpf.symm
  · rintro ⟨p, hp, rfl⟩
    let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (2 + 1)) d :=
      ⟨MvPolynomial.sphereEval p, MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hp⟩
    refine ⟨MvPolynomial.sphericalHarmonicEquivLp d Y, ContMDiffMap.ext fun x ↦ ?_⟩
    change ((MvPolynomial.sphericalHarmonicEquivLp d).symm
        (MvPolynomial.sphericalHarmonicEquivLp d Y) : C(SphereTwoSucc, ℝ)) x =
      harmonicSmooth 2 p x
    rw [LinearEquiv.symm_apply_apply, harmonicSmooth_apply]

private lemma toLpProb_mem_of_mem_harmonicSmoothSubmoduleTwo {d : ℕ}
    {w : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯} (hw : w ∈ harmonicSmoothSubmoduleTwo d) :
    toLpProb (SobolevH1.ofSmooth w) ∈
      MvPolynomial.sphericalHarmonicLpSubmodule (Fin (2 + 1)) d := by
  obtain ⟨f, rfl⟩ := hw
  rw [toLpProb_harmonicLpToSmooth]
  exact f.property

private lemma finrank_harmonicSmoothSubmoduleTwo (d : ℕ) :
    Module.finrank ℝ (harmonicSmoothSubmoduleTwo d) = 2 * d + 1 := by
  rw [harmonicSmoothSubmoduleTwo, LinearMap.finrank_range_of_inj (harmonicLpToSmooth_injective d),
    finrank_sphericalHarmonicLpSubmodule_fin_two_succ]

private def harmonicSmoothSumTwo : ℕ → Submodule ℝ C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯
  | 0 => ⊥
  | k + 1 => harmonicSmoothSumTwo k ⊔ harmonicSmoothSubmoduleTwo k

private lemma closedMassBilinForm_sphereTwoSucc_eq (u v : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯) :
    closedMassBilinForm (𝓡 2) SphereTwoSucc u v =
      TauCeti.roundSphereVolume 2 *
        ⟪toLpProb (SobolevH1.ofSmooth u),
          toLpProb (SobolevH1.ofSmooth v)⟫_ℝ := by
  have hpos := TauCeti.roundSphereVolume_pos 2
  rw [inner_toLpProb_eq_div_roundSphereVolume zero_lt_two,
    SobolevH1.inner_toLp_ofSmooth, closedMassBilinForm_apply, mul_inv_cancel_left₀ hpos.ne']

private lemma harmonicSmoothSumTwo_orth_lp {k m : ℕ} (hkm : k ≤ m)
    {w : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯} (hw : w ∈ harmonicSmoothSumTwo k) :
    toLpProb (SobolevH1.ofSmooth w) ∈
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (2 + 1)) m)ᗮ := by
  induction k generalizing w with
  | zero =>
    rw [harmonicSmoothSumTwo, Submodule.mem_bot] at hw
    subst hw
    simp only [map_zero]
    exact Submodule.zero_mem _
  | succ k ih =>
    rw [harmonicSmoothSumTwo] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add, map_add]
    refine Submodule.add_mem _ (ih (by omega) hu) ?_
    rw [Submodule.mem_orthogonal]
    intro y hy
    exact MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule (by omega : m ≠ k)
      ⟨y, hy⟩ ⟨_, toLpProb_mem_of_mem_harmonicSmoothSubmoduleTwo hv⟩

private lemma harmonicSmoothSubmoduleTwo_le_harmonicSmoothSumTwo {d k : ℕ} (hdk : d < k) :
    harmonicSmoothSubmoduleTwo d ≤ harmonicSmoothSumTwo k := by
  induction k with
  | zero => exact absurd hdk (Nat.not_lt_zero d)
  | succ k ih =>
    rw [harmonicSmoothSumTwo]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hdk with hlt | rfl
    · exact (ih hlt).trans le_sup_left
    · exact le_sup_right

private lemma harmonicSmoothSumTwo_finrank (k : ℕ) :
    Module.Finite ℝ (harmonicSmoothSumTwo k) ∧
      Module.finrank ℝ (harmonicSmoothSumTwo k) = k ^ 2 := by
  induction k with
  | zero =>
    rw [harmonicSmoothSumTwo, zero_pow two_ne_zero]
    exact ⟨inferInstance, finrank_bot _ _⟩
  | succ k ih =>
    rcases ih with ⟨hfin, hdim⟩
    have hdisj : Disjoint (harmonicSmoothSumTwo k) (harmonicSmoothSubmoduleTwo k) := by
      rw [Submodule.disjoint_def]
      intro w hw1 hw2
      have hlp0 : ⟪toLpProb (SobolevH1.ofSmooth w),
          toLpProb (SobolevH1.ofSmooth w)⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp (harmonicSmoothSumTwo_orth_lp le_rfl hw1) _
          (toLpProb_mem_of_mem_harmonicSmoothSubmoduleTwo hw2)
      by_contra hwne
      have hpos := isPosDefOn_closedMassBilinForm w trivial hwne
      rw [closedMassBilinForm_sphereTwoSucc_eq, hlp0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hfin_k : Module.Finite ℝ (harmonicSmoothSubmoduleTwo k) :=
      LinearMap.finiteDimensional_range (harmonicLpToSmooth k)
    have hfin_sup :
        Module.Finite ℝ (harmonicSmoothSumTwo k ⊔ harmonicSmoothSubmoduleTwo k : Submodule ℝ _) :=
      Submodule.finite_sup (harmonicSmoothSumTwo k) (harmonicSmoothSubmoduleTwo k)
    have hsum :=
      Submodule.finrank_sup_add_finrank_inf_eq
        (harmonicSmoothSumTwo k) (harmonicSmoothSubmoduleTwo k)
    rw [hdisj.eq_bot, finrank_bot, add_zero, hdim, finrank_harmonicSmoothSubmoduleTwo] at hsum
    rw [harmonicSmoothSumTwo]
    exact ⟨hfin_sup, by rw [hsum]; ring⟩

private lemma harmonicSmoothSumTwo_dirichlet_le {k : ℕ}
    {w : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯} (hw : w ∈ harmonicSmoothSumTwo k) :
    closedDirichletBilinForm (𝓡 2) SphereTwoSucc w w ≤
      (k : ℝ) * ((k : ℝ) - 1) * closedMassBilinForm (𝓡 2) SphereTwoSucc w w := by
  induction k generalizing w with
  | zero =>
    rw [harmonicSmoothSumTwo, Submodule.mem_bot] at hw
    subst hw; simp
  | succ k ih =>
    rw [harmonicSmoothSumTwo] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨p, hp, rfl⟩ := mem_harmonicSmoothSubmoduleTwo_iff.mp hv
    set v₀ : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯ := harmonicSmooth 2 p
    let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 + 1)))
    have hv_lp_eq : toLpProb (SobolevH1.ofSmooth v₀) =
        ContinuousMap.toLp 2 μ ℝ (MvPolynomial.sphereEval p) := by
      rw [toLpProb_ofSmooth]
      exact congrArg (ContinuousMap.toLp 2 μ ℝ)
        (ContinuousMap.ext fun x ↦ harmonicSmooth_apply 2 p x)
    have hv_mem_lp : toLpProb (SobolevH1.ofSmooth v₀) ∈
        MvPolynomial.sphericalHarmonicLpSubmodule (Fin (2 + 1)) k := by
      rw [hv_lp_eq]
      exact (MvPolynomial.sphericalHarmonicEquivLp k
        ⟨MvPolynomial.sphereEval p, MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule
            hp⟩).property
    have horth_lp : ⟪toLpProb (SobolevH1.ofSmooth u),
        toLpProb (SobolevH1.ofSmooth v₀)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp (harmonicSmoothSumTwo_orth_lp le_rfl hu) _ hv_mem_lp
    have horth_mass : closedMassBilinForm (𝓡 2) SphereTwoSucc u v₀ = 0 := by
      rw [closedMassBilinForm_sphereTwoSucc_eq, horth_lp, mul_zero]
    have horth_dir : closedDirichletBilinForm (𝓡 2) SphereTwoSucc u v₀ = 0 := by
      rw [closedDirichletBilinForm_apply, ← SobolevH1.dirichletForm_ofSmooth,
        dirichletForm_ofSmooth_harmonicSmooth_eq_mul_inner hp (SobolevH1.ofSmooth u),
        ← hv_lp_eq, horth_lp, mul_zero]
    have hdiag_v : closedDirichletBilinForm (𝓡 2) SphereTwoSucc v₀ v₀ =
        (k : ℝ) * ((k : ℝ) + 1) * closedMassBilinForm (𝓡 2) SphereTwoSucc v₀ v₀ := by
      rw [closedDirichletBilinForm_apply, ← SobolevH1.dirichletForm_ofSmooth,
        dirichletForm_ofSmooth_harmonicSmooth_eq_mul_inner hp (SobolevH1.ofSmooth v₀),
        ← hv_lp_eq, closedMassBilinForm_sphereTwoSucc_eq,
        TauCeti.riemannianTotalVolume_sphere zero_lt_two]
      ring
    have hdir_add : closedDirichletBilinForm (𝓡 2) SphereTwoSucc (u + v₀) (u + v₀) =
        closedDirichletBilinForm (𝓡 2) SphereTwoSucc u u +
          closedDirichletBilinForm (𝓡 2) SphereTwoSucc v₀ v₀ := by
      simp only [map_add, LinearMap.add_apply, closedDirichletBilinForm_comm v₀ u, horth_dir]; ring
    have hmass_add : closedMassBilinForm (𝓡 2) SphereTwoSucc (u + v₀) (u + v₀) =
        closedMassBilinForm (𝓡 2) SphereTwoSucc u u +
          closedMassBilinForm (𝓡 2) SphereTwoSucc v₀ v₀ := by
      simp only [map_add, LinearMap.add_apply, closedMassBilinForm_comm v₀ u, horth_mass]; ring
    have hku := ih hu
    have hk_mono : (k : ℝ) * ((k : ℝ) - 1) ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hu_bound : closedDirichletBilinForm (𝓡 2) SphereTwoSucc u u ≤
        ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) *
          closedMassBilinForm (𝓡 2) SphereTwoSucc u u :=
      hku.trans (mul_le_mul_of_nonneg_right hk_mono (closedMassBilinForm_self_nonneg u))
    have hv_bound : closedDirichletBilinForm (𝓡 2) SphereTwoSucc v₀ v₀ ≤
        ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) *
          closedMassBilinForm (𝓡 2) SphereTwoSucc v₀ v₀ := by
      rw [hdiag_v]; push_cast; nlinarith [closedMassBilinForm_self_nonneg v₀]
    rw [hdir_add, hmass_add]; linarith [hu_bound, hv_bound]

private lemma sphericalHarmonicProj_eq_zero_of_ortho (l d : ℕ) (hd : d < l)
    (v : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯)
    (hv_orth : ∀ w ∈ harmonicSmoothSumTwo l, closedMassBilinForm (𝓡 2) SphereTwoSucc w v = 0) :
    sphericalHarmonicProj 2 d (toLpProb (SobolevH1.ofSmooth v)) = 0 := by
  have hvol := TauCeti.roundSphereVolume_pos 2
  rw [sphericalHarmonicProj_eq_zero_iff, sphericalHarmonicLpSubmoduleOn_euclideanSpace]
  intro y hy
  let wy : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯ := harmonicLpToSmooth d ⟨y, hy⟩
  have hmass_wy : closedMassBilinForm (𝓡 2) SphereTwoSucc wy v = 0 :=
    hv_orth wy (harmonicSmoothSubmoduleTwo_le_harmonicSmoothSumTwo hd ⟨⟨y, hy⟩, rfl⟩)
  rw [closedMassBilinForm_sphereTwoSucc_eq, toLpProb_harmonicLpToSmooth,
    real_inner_comm] at hmass_wy
  exact (mul_eq_zero.mp hmass_wy).resolve_left hvol.ne'

private lemma closedDirichletBilinForm_sphereTwoSucc_eq (v : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯) :
    closedDirichletBilinForm (𝓡 2) SphereTwoSucc v v =
      SobolevH1.dirichletForm (SobolevH1.ofSmooth v) (SobolevH1.ofSmooth v) := by
  rw [closedDirichletBilinForm_apply, ← SobolevH1.dirichletForm_ofSmooth]

private lemma spectral_sum_tail_sphereTwoSucc (l : ℕ) (v : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯)
    (hv_lp : ∀ d < l, sphericalHarmonicProj 2 d
      (toLpProb (SobolevH1.ofSmooth v)) = 0) :
    (l : ℝ) * ((l : ℝ) + 1) * ‖toLpProb (SobolevH1.ofSmooth v)‖ ^ 2 ≤
      (TauCeti.roundSphereVolume 2)⁻¹ *
        SobolevH1.dirichletForm (SobolevH1.ofSmooth v) (SobolevH1.ofSmooth v) := by
  let u := SobolevH1.ofSmooth v
  have hspec := dirichletForm_ge_spectral_sum_add_tail (d := 2) zero_lt_two u l
  have hsum0 : ∑ k ∈ Finset.range l, (k : ℝ) * ((k : ℝ) + ((2 : ℕ) : ℝ) - 1) *
      ‖sphericalHarmonicProj 2 k (toLpProb u)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [hv_lp k (Finset.mem_range.mp hk), norm_zero, zero_pow two_ne_zero, mul_zero]
  have hnorm0 : ∑ k ∈ Finset.range l,
      ‖sphericalHarmonicProj 2 k (toLpProb u)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [hv_lp k (Finset.mem_range.mp hk), norm_zero, zero_pow two_ne_zero]
  have hcast : ((l : ℝ) + ((2 : ℕ) : ℝ) - 1) = (l : ℝ) + 1 := by push_cast; ring
  have hlhs :
      (l : ℝ) * ((l : ℝ) + 1) * ‖toLpProb u‖ ^ 2 =
        (∑ k ∈ Finset.range l, (k : ℝ) * ((k : ℝ) + ((2 : ℕ) : ℝ) - 1) *
            ‖sphericalHarmonicProj 2 k (toLpProb u)‖ ^ 2) +
          (l : ℝ) * ((l : ℝ) + ((2 : ℕ) : ℝ) - 1) *
            (‖toLpProb u‖ ^ 2 -
              ∑ k ∈ Finset.range l,
                ‖sphericalHarmonicProj 2 k (toLpProb u)‖ ^ 2) := by
    rw [hsum0, hnorm0, hcast, zero_add, sub_zero]
  exact hlhs.trans_le hspec

private lemma harmonicSmoothSumTwo_lower_of_ortho (l : ℕ)
    (v : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯)
    (hv_orth : ∀ w ∈ harmonicSmoothSumTwo l, closedMassBilinForm (𝓡 2) SphereTwoSucc w v = 0) :
    (l : ℝ) * ((l : ℝ) + 1) * closedMassBilinForm (𝓡 2) SphereTwoSucc v v ≤
      closedDirichletBilinForm (𝓡 2) SphereTwoSucc v v := by
  have hvol := TauCeti.roundSphereVolume_pos 2
  have hspec := spectral_sum_tail_sphereTwoSucc l v fun d hd ↦
    sphericalHarmonicProj_eq_zero_of_ortho l d hd v hv_orth
  rw [← real_inner_self_eq_norm_sq] at hspec
  rw [closedMassBilinForm_sphereTwoSucc_eq, closedDirichletBilinForm_sphereTwoSucc_eq,
    mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hspec hvol.le).trans_eq (by
    rw [← mul_assoc, mul_inv_cancel₀ hvol.ne', one_mul])

private theorem laplaceEigenvalue_sphere_two_succ (l j : ℕ) (hj : j < 2 * l + 1) :
    laplaceEigenvalue (𝓡 2) SphereTwoSucc (l ^ 2 + j) = (l : ℝ) * ((l : ℝ) + 1) := by
  let Hlp := harmonicSmoothSumTwo (l + 1)
  obtain ⟨hfin_lp, hdim_lp⟩ := harmonicSmoothSumTwo_finrank (l + 1)
  have hle_lp : l ^ 2 + j + 1 ≤ Module.finrank ℝ Hlp := by rw [hdim_lp]; nlinarith [hj]
  obtain ⟨W, hWHlp, hfin_W, hdim_W⟩ :=
    @LinearMap.BilinForm.exists_submodule_le_finrank_eq C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯ _ _
      Hlp hfin_lp (l ^ 2 + j + 1) hle_lp
  have hne_smooth : ((closedDirichletBilinForm (𝓡 2) SphereTwoSucc).courantFischerSet
      (closedMassBilinForm (𝓡 2) SphereTwoSucc) ⊤ (l ^ 2 + j)).Nonempty :=
    ⟨_, W, ⟨le_top, hfin_W, hdim_W⟩, rfl⟩
  rw [laplaceEigenvalue_eq_smooth hne_smooth]
  have hupper : (closedDirichletBilinForm (𝓡 2) SphereTwoSucc).courantFischer
      (closedMassBilinForm (𝓡 2) SphereTwoSucc) ⊤ (l ^ 2 + j) ≤ (l : ℝ) * ((l : ℝ) + 1) := by
    refine LinearMap.BilinForm.courantFischer_le_of_subspace le_top hdim_W
      isPosDefOn_closedMassBilinForm
      (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
        closedDirichletBilinForm_isNonnegOn isPosDefOn_closedMassBilinForm _) fun w hw ↦ ?_
    have h1 := harmonicSmoothSumTwo_dirichlet_le (hWHlp hw)
    have h2 : (((l + 1 : ℕ) : ℝ) * (((l + 1 : ℕ) : ℝ) - 1)) = (l : ℝ) * ((l : ℝ) + 1) := by
      push_cast; ring
    rwa [h2] at h1
  let Hl := harmonicSmoothSumTwo l
  obtain ⟨hfin_l, hdim_l⟩ := harmonicSmoothSumTwo_finrank l
  have : Module.Finite ℝ Hl := hfin_l
  let b : Module.Basis (Fin (l ^ 2)) ℝ Hl := (Module.finBasis ℝ Hl).reindex (finCongr hdim_l)
  let e : Fin (l ^ 2 + j) → C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯ := fun i ↦
    if hi : (i : ℕ) < l ^ 2 then (b ⟨i, hi⟩ : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯) else 0
  have hlower : (l : ℝ) * ((l : ℝ) + 1) ≤
      (closedDirichletBilinForm (𝓡 2) SphereTwoSucc).courantFischer
        (closedMassBilinForm (𝓡 2) SphereTwoSucc) ⊤ (l ^ 2 + j) := by
    refine LinearMap.BilinForm.le_courantFischer_of_forall_ortho_le
      isPosDefOn_closedMassBilinForm hne_smooth e fun v _ hv_orth ↦ ?_
    refine harmonicSmoothSumTwo_lower_of_ortho l v fun w hw ↦ ?_
    have hwy_eq : w = ∑ i : Fin (l ^ 2),
        b.repr ⟨w, hw⟩ i • (b i : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯) := by
      have hrep := congrArg Hl.subtype (b.sum_repr ⟨w, hw⟩).symm
      rw [map_sum] at hrep
      simp_rw [map_smul, Submodule.coe_subtype] at hrep
      exact hrep
    rw [hwy_eq, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero]
    intro i _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hi := hv_orth (Fin.castLE (Nat.le_add_right _ j) i)
    have hei : e (Fin.castLE (Nat.le_add_right _ j) i) =
        (b i : C^∞⟮𝓡 2, SphereTwoSucc; ℝ⟯) := by simp [e, i.isLt]
    rw [hei] at hi
    rw [hi, mul_zero]
  exact le_antisymm hupper hlower

/-- **Complete variational Laplace–Beltrami spectrum of the unit `2`-sphere `S² ⊂ ℝ³`**:
for every `l : ℕ` and `j < 2 * l + 1`,
`laplaceEigenvalue (𝓡 2) UnitSphereTwo (l ^ 2 + j) = l * (l + 1)`. -/
theorem laplaceEigenvalue_sphere_two (l j : ℕ) (hj : j < 2 * l + 1) :
    laplaceEigenvalue (𝓡 2) UnitSphereTwo (l ^ 2 + j) = (l : ℝ) * ((l : ℝ) + 1) := by
  let e : EuclideanSpace ℝ (Fin (2 + 1)) ≃ₗᵢ[ℝ] EllipsoidAmbient :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega : 2 + 1 = 3))
  let Φ : RiemannianIsometry (𝓡 2) (𝓡 2) SphereTwoSucc UnitSphereTwo :=
    e.unitSphereRiemannianIsometry
  exact (laplaceEigenvalue_eq_of_isometry Φ (l ^ 2 + j)).symm.trans
    (laplaceEigenvalue_sphere_two_succ l j hj)

section FirstEigenvalueComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- On any nonempty closed smooth Riemannian manifold of positive dimension, the smooth mean-zero
Rayleigh infimum satisfies `Λ₁(M) ≤ λ₁(M)`. -/
theorem firstLaplaceEigenvalue_le_laplaceEigenvalue_one [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) :
    firstLaplaceEigenvalue I M ≤ laplaceEigenvalue I M 1 := by
  obtain ⟨f₀, hf₀_sm, hf₀_mean, hf₀_nz⟩ := exists_smooth_mean_zero_ne_zero (I := I) (M := M) hdim
  let f₀C : C^∞⟮I, M; ℝ⟯ := ⟨f₀, hf₀_sm⟩
  let u₁ : C^∞⟮I, M; ℝ⟯ := 1
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hx := DFunLike.congr_fun h0 x₀
    simp [u₁] at hx
  have hf₀_ne : f₀C ≠ 0 := fun h0 ↦ by
    obtain ⟨x₀, hx₀⟩ := hf₀_nz
    exact hx₀ (by simpa [f₀C] using DFunLike.congr_fun h0 x₀)
  have horth₀ : closedMassBilinForm I M u₁ f₀C = 0 := by
    rw [closedMassBilinForm_apply]
    simpa [u₁, f₀C] using hf₀_mean
  have hli : LinearIndependent ℝ ![u₁, f₀C] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h00 : 0 < closedMassBilinForm I M u₁ u₁ := isPosDefOn_closedMassBilinForm u₁ trivial hu₁_ne
    have h11 : 0 < closedMassBilinForm I M f₀C f₀C :=
      isPosDefOn_closedMassBilinForm f₀C trivial hf₀_ne
    have hval := congrArg (fun z ↦ closedMassBilinForm I M z z) hc
    have hexp : closedMassBilinForm I M (∑ j : Fin 2, c j • ![u₁, f₀C] j)
        (∑ j : Fin 2, c j • ![u₁, f₀C] j) =
        c 0 ^ 2 * closedMassBilinForm I M u₁ u₁ + c 1 ^ 2 * closedMassBilinForm I M f₀C f₀C := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, horth₀,
        closedMassBilinForm_comm f₀C u₁]
      ring
    rw [hexp, map_zero] at hval
    fin_cases i
    · have : c 0 ^ 2 * closedMassBilinForm I M u₁ u₁ = 0 := by
        nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), h11]
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_right h00.ne')
    · have : c 1 ^ 2 * closedMassBilinForm I M f₀C f₀C = 0 := by
        nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), h00]
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_right h11.ne')
  have hne : ((closedDirichletBilinForm I M).courantFischerSet
      (closedMassBilinForm I M) ⊤ 1).Nonempty := by
    refine ⟨_, Submodule.span ℝ (Set.range ![u₁, f₀C]),
      ⟨le_top, Module.Finite.span_of_finite ℝ (Set.finite_range _), ?_⟩, rfl⟩
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  rw [laplaceEigenvalue_eq_smooth hne]
  refine LinearMap.BilinForm.le_courantFischer_of_forall_ortho_le
    isPosDefOn_closedMassBilinForm hne ![u₁] fun v _ hv ↦ ?_
  have hmean : ∫ x, v x ∂riemannianVolume I M = 0 := by
    simpa [u₁] using hv 0
  have hpoinc := firstLaplaceEigenvalue_mul_integral_sq_le v.contMDiff hmean
  simpa only [closedDirichletBilinForm_apply, real_inner_self_eq_norm_sq, closedMassBilinForm_apply,
    ← sq] using hpoinc

/-- On any compact connected boundaryless oriented Riemannian manifold of positive dimension,
the smooth mean-zero Rayleigh infimum equals the first variational eigenvalue: `Λ₁(M) = λ₁(M)`. -/
theorem firstLaplaceEigenvalue_eq_laplaceEigenvalue_one [ConnectedSpace M] {m : ℕ} [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) :
    firstLaplaceEigenvalue I M = laplaceEigenvalue I M 1 := by
  have hdim : 0 < Module.finrank ℝ E := by
    have hcard : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
    rw [hcard]; exact Nat.pos_of_ne_zero (NeZero.ne m)
  apply le_antisymm (firstLaplaceEigenvalue_le_laplaceEigenvalue_one hdim)
  obtain ⟨-, f, hf_sm, ⟨x₀, hx₀⟩, hf_mean, hf_eig⟩ := exists_firstEigenfunction_laplaceBeltrami o
  let u₁ : C^∞⟮I, M; ℝ⟯ := 1
  let fC : C^∞⟮I, M; ℝ⟯ := ⟨f, hf_sm⟩
  let e : Fin 2 → SobolevH1 I M := ![SobolevH1.ofSmooth u₁, SobolevH1.ofSmooth fC]
  have hene : ∀ i, e i ≠ 0 := by
    intro i; fin_cases i
    · intro h0
      have h1 : u₁ = 0 := SobolevH1.ofSmooth_injective (by simpa [e] using h0)
      have hx := DFunLike.congr_fun h1 x₀
      simp [u₁] at hx
    · intro h0
      have h1 : fC = 0 := SobolevH1.ofSmooth_injective (by simpa [e] using h0)
      have hx := DFunLike.congr_fun h1 x₀
      exact hx₀ hx
  have hdiag_m : ∀ i j : Fin 2, i ≠ j →
      (SobolevH1.massForm (I := I) (M := M)).toBilinForm (e i) (e j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [ContinuousLinearMap.toBilinForm_apply]
      change SobolevH1.massForm (SobolevH1.ofSmooth u₁) (SobolevH1.ofSmooth fC) = 0
      rw [SobolevH1.massForm_ofSmooth]
      simpa [u₁, fC] using hf_mean
    · rw [ContinuousLinearMap.toBilinForm_apply, SobolevH1.massForm_comm]
      change SobolevH1.massForm (SobolevH1.ofSmooth u₁) (SobolevH1.ofSmooth fC) = 0
      rw [SobolevH1.massForm_ofSmooth]
      simpa [u₁, fC] using hf_mean
    · exact absurd rfl hij
  have hdir0 : SobolevH1.dirichletForm (SobolevH1.ofSmooth u₁) (SobolevH1.ofSmooth u₁) = 0 := by
    rw [SobolevH1.dirichletForm_ofSmooth]
    simp only [u₁, ContMDiffMap.coe_one, Pi.one_def, mgradient_const, Pi.zero_apply,
      inner_zero_left, integral_zero]
  have hdir01 : SobolevH1.dirichletForm (SobolevH1.ofSmooth u₁) (SobolevH1.ofSmooth fC) = 0 := by
    rw [SobolevH1.dirichletForm_ofSmooth]
    simp only [u₁, ContMDiffMap.coe_one, Pi.one_def, mgradient_const, Pi.zero_apply,
      inner_zero_left, integral_zero]
  have hdiag_d : ∀ i j : Fin 2, i ≠ j →
      (SobolevH1.dirichletForm (I := I) (M := M)).toBilinForm (e i) (e j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdir01
    · rw [ContinuousLinearMap.toBilinForm_apply, SobolevH1.dirichletForm_comm]; exact hdir01
    · exact absurd rfl hij
  have hray0 : (SobolevH1.dirichletForm (I := I) (M := M)).toBilinForm.rayleighQuotient
      (SobolevH1.massForm (I := I) (M := M)).toBilinForm (e 0) = 0 := by
    rw [LinearMap.BilinForm.rayleighQuotient_def]
    simp [e, hdir0]
  have hf_neg : ∀ x, -laplaceBeltrami I (fC : M → ℝ) x = firstLaplaceEigenvalue I M * fC x := by
    intro x
    change -laplaceBeltrami I f x = firstLaplaceEigenvalue I M * f x
    rw [hf_eig x]; ring
  have hdir_f := dirichletForm_ofSmooth_eq_mul_massForm_of_neg_laplaceBeltrami_eq hf_neg
  have hmass_f_pos : 0 < SobolevH1.massForm (SobolevH1.ofSmooth fC) (SobolevH1.ofSmooth fC) :=
    SobolevH1.isPosDefOn_massForm _ trivial (hene 1)
  have hray1 : (SobolevH1.dirichletForm (I := I) (M := M)).toBilinForm.rayleighQuotient
      (SobolevH1.massForm (I := I) (M := M)).toBilinForm (e 1) =
      firstLaplaceEigenvalue I M := by
    rw [LinearMap.BilinForm.rayleighQuotient_def]
    simp only [e, Matrix.cons_val_one, Matrix.cons_val_zero, ContinuousLinearMap.toBilinForm_apply]
    rw [hdir_f, mul_div_cancel_right₀ _ hmass_f_pos.ne']
  have hcf := LinearMap.BilinForm.courantFischer_le_of_diag e (fun _ ↦ Submodule.mem_top) hene
    SobolevH1.isPosDefOn_massForm hdiag_m hdiag_d
    (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
      SobolevH1.dirichletForm_isNonnegOn SobolevH1.isPosDefOn_massForm 1)
  rw [← laplaceEigenvalue_def] at hcf
  refine hcf.trans (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  fin_cases i
  · exact (le_of_eq hray0).trans (firstLaplaceEigenvalue_nonneg I M)
  · exact le_of_eq hray1

end FirstEigenvalueComparison

end SphereTwoSpectrumAndLambdaOne

end TauCeti.Manifold
