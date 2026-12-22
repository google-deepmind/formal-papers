/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Scalar Curvature of 1D and 2D Hessian Riemannian Metrics

This module constructs smooth Riemannian metrics on open subsets of `ℝ` and
`EuclideanSpace ℝ (Fin 2)` via `Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection`,
proves vanishing of scalar curvature in dimension one, establishes the coordinate-jet formula for
two-dimensional scalar curvature and the Janyszek–Mrugała determinant formula
`Scal = -det₃ / (2 det₂²)` for two-dimensional Hessian metrics, and derives row-proportionality
flatness and coordinate-reflection invariance.
-/

noncomputable section

public section

open Bundle FiberBundle Filter InnerProductSpace Matrix Set TopologicalSpace Topology
open scoped ContDiff Manifold Matrix RealInnerProductSpace Topology

namespace RiemannianGeometry

section HessianForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation of the Hessian bilinear form `D²ψ(x)(u, v)` of a scalar potential `ψ`. -/
def hessianMetricForm (ψ : E → ℝ) (x u v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ ψ) x u v

/-- Definitional equality for `hessianMetricForm`. -/
theorem hessianMetricForm_def (ψ : E → ℝ) (x u v : E) :
    hessianMetricForm ψ x u v = fderiv ℝ (fderiv ℝ ψ) x u v := by
  rw [hessianMetricForm]

/-- Symmetry of `hessianMetricForm` at points where `ψ` is `C²` (Schwarz's theorem). -/
theorem hessianMetricForm_comm {ψ : E → ℝ} {x : E} (hψ : ContDiffAt ℝ 2 ψ x) (u v : E) :
    hessianMetricForm ψ x u v = hessianMetricForm ψ x v u := by
  rw [hessianMetricForm_def, hessianMetricForm_def]
  exact hψ.isSymmSndFDerivAt (by simp) u v

/-- The Hessian cubic form `C_ψ(x)(u, v, w) = D(D²ψ)(x)(u)(v)(w)` of a scalar potential `ψ`. -/
def hessianCubicForm (ψ : E → ℝ) (x u v w : E) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y) x u v w

/-- Definitional equality for `hessianCubicForm`. -/
theorem hessianCubicForm_def (ψ : E → ℝ) (x u v w : E) :
    hessianCubicForm ψ x u v w = fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y) x u v w := by
  rw [hessianCubicForm]

end HessianForms

section OpenBilinearMetric

private theorem eventually_tangentSpaceCastModel_symmL_trivializationAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens E} (x : U) :
    ∀ᶠ y in 𝓝 x, ∀ z : E,
      tangentSpaceCastModel 𝓘(ℝ, E) y
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).symmL ℝ y z) = z := by
  filter_upwards [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓘(ℝ, E)) x] with y hy z
  have h1 := hy z
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at h1
  change ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).symmL ℝ y z : E) = z
  rw [h1, TangentBundle.symmL_trivializationAt_eq_core (by simp)]
  exact tangentCoordChange_self (I := 𝓘(ℝ, E)) (x := y.val) (by simp)

private def openBilinearSection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} (B : E → E →L[ℝ] E →L[ℝ] ℝ) (hB : ContDiffOn ℝ ∞ B U) :
    TauCeti.Manifold.BilinearSection 𝓘(ℝ, E) E
      (fun x : U ↦ TangentSpace 𝓘(ℝ, E) x) ℝ ∞ where
  toFun x :=
    let e := tangentSpaceCastModel 𝓘(ℝ, E) x
    e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (B x.val)
  contMDiff_toFun x := by
    rw [contMDiffAt_section_iff]
    have hBx : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (B ∘ Subtype.val) x :=
      (hB.contDiffAt
        (U.isOpen.mem_nhds x.property)).contMDiffAt.comp x contMDiff_subtypeVal.contMDiffAt
    refine hBx.congr_of_eventuallyEq ?_
    filter_upwards [
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt _ _ x),
      eventually_tangentSpaceCastModel_symmL_trivializationAt x] with y hy hsymm
    ext v w
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ hy hy (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.symm_symm, ← Trivialization.symmL_apply (R := ℝ) _ hy, hsymm]
    rfl

private def openRiemannianMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Opens E} (B : E → E →L[ℝ] E →L[ℝ] ℝ) (hB : ContDiffOn ℝ ∞ B U)
    (hsymm : ∀ x ∈ U, ∀ u v : E, B x u v = B x v u)
    (hpos : ∀ x ∈ U, ∀ u : E, u ≠ 0 → 0 < B x u u) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : U ↦ TangentSpace 𝓘(ℝ, E) x) :=
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection (openBilinearSection B hB)
    ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun x v w ↦
          hsymm x.val x.property (tangentSpaceCastModel 𝓘(ℝ, E) x v) (tangentSpaceCastModel 𝓘(ℝ,
            E) x w),
        fun x v hv ↦ hpos x.val x.property (tangentSpaceCastModel 𝓘(ℝ, E) x v)
          (fun h0 ↦ hv ((tangentSpaceCastModel 𝓘(ℝ, E) x).injective
            (h0.trans (map_zero _).symm)))⟩)

private theorem openRiemannianMetric_inner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Opens E} (B : E → E →L[ℝ] E →L[ℝ] ℝ) (hB : ContDiffOn ℝ ∞ B U)
    (hsymm : ∀ x ∈ U, ∀ u v : E, B x u v = B x v u)
    (hpos : ∀ x ∈ U, ∀ u : E, u ≠ 0 → 0 < B x u u)
    (x : U) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (openRiemannianMetric B hB hsymm hpos).inner x u v =
      B x.val (tangentSpaceCastModel 𝓘(ℝ, E) x u) (tangentSpaceCastModel 𝓘(ℝ, E) x v) := by
  rw [openRiemannianMetric, Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner,
    openBilinearSection]
  rfl

end OpenBilinearMetric

/-! ### One-dimensional Riemannian metrics -/

section OneDim

/-- Construct a smooth Riemannian metric `g₁₁(x) dx²` on an open subset `U ⊆ ℝ`. -/
def oneDimRiemannianMetric (U : Opens ℝ) (g11 : ℝ → ℝ) (hg : ContDiffOn ℝ ∞ g11 U)
    (hpos : ∀ x ∈ U, 0 < g11 x) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : U ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
  openRiemannianMetric
    (fun x : ℝ ↦ g11 x • ContinuousLinearMap.mul ℝ ℝ)
    (hg.smul_const (ContinuousLinearMap.mul ℝ ℝ))
    (fun x _ u v ↦ by simp only [smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]; ring)
    (fun x hx u hu ↦ by
      simp only [smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
      exact mul_pos (hpos x hx) (mul_self_pos.mpr hu))

/-- Pointwise inner product formula for `oneDimRiemannianMetric`. -/
@[simp]
theorem oneDimRiemannianMetric_inner (U : Opens ℝ) (g11 : ℝ → ℝ) (hg : ContDiffOn ℝ ∞ g11 U)
    (hpos : ∀ x ∈ U, 0 < g11 x) (x : U) (u v : TangentSpace 𝓘(ℝ, ℝ) x) :
    (oneDimRiemannianMetric U g11 hg hpos).inner x u v =
      g11 x * tangentSpaceCastModel 𝓘(ℝ, ℝ) x u * tangentSpaceCastModel 𝓘(ℝ, ℝ) x v := by
  rw [oneDimRiemannianMetric, openRiemannianMetric_inner]
  simp only [smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
  ring

/-- Every smooth Riemannian metric on an open subset of `ℝ` has vanishing scalar curvature. -/
theorem oneDimRiemannianMetric_scalarCurvature_eq_zero (U : Opens ℝ) (g11 : ℝ → ℝ)
    (hg : ContDiffOn ℝ ∞ g11 U) (hpos : ∀ x ∈ U, 0 < g11 x) (x : U) :
    (oneDimRiemannianMetric U g11 hg hpos).scalarCurvature x = 0 := by
  rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_def]
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, ℝ) y) :=
    ⟨(oneDimRiemannianMetric U g11 hg hpos).toRiemannianMetric⟩
  exact CovariantDerivative.scalarCurvature_eq_zero_of_ricciTensor_eq_zero _ x
    (CovariantDerivative.ricciTensor_eq_zero_of_finrank_le_one _ x (by simp))

end OneDim

/-! ### Two-dimensional Hessian Riemannian metrics -/

section TwoDimHessian

private theorem hessianMetricForm_fin2_expand (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hψ : ContDiffAt ℝ 2 ψ x)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    hessianMetricForm ψ x u v =
      u 0 * v 0 * hessianMetricForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        (u 0 * v 1 + u 1 * v 0) * hessianMetricForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
        u 1 * v 1 * hessianMetricForm ψ x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
  have hu : u = u 0 • EuclideanSpace.single 0 1 + u 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [hessianMetricForm_def]
  conv_lhs => rw [hu, hv]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    ← hessianMetricForm_def]
  rw [hessianMetricForm_comm hψ
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)]
  ring

private theorem hessianMetricForm_fin2_pos (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hψ : ContDiffAt ℝ 2 ψ x)
    (hg00 : 0 < hessianMetricForm ψ x
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1))
    (hdet : 0 < hessianMetricForm ψ x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) *
      hessianMetricForm ψ x
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) -
      (hessianMetricForm ψ x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) ^ 2)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    0 < hessianMetricForm ψ x u u := by
  rw [hessianMetricForm_fin2_expand ψ hψ u u]
  set g00 := hessianMetricForm ψ x
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  set g01 := hessianMetricForm ψ x
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  set g11 := hessianMetricForm ψ x
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
  by_cases hu1 : u 1 = 0
  · have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by ext i; fin_cases i <;> simp [h0, hu1])
    have hval : u 0 * u 0 * g00 + (u 0 * u 1 + u 1 * u 0) * g01 + u 1 * u 1 * g11 =
        g00 * (u 0) ^ 2 := by rw [hu1]; ring
    exact hval ▸ mul_pos hg00 (sq_pos_of_ne_zero hu0)
  · have hsq1 : 0 < (g00 * g11 - g01 ^ 2) * (u 1) ^ 2 :=
      mul_pos hdet (sq_pos_of_ne_zero hu1)
    have hsq0 : 0 ≤ (g00 * u 0 + g01 * u 1) ^ 2 := sq_nonneg _
    have hmul : 0 < g00 * (u 0 * u 0 * g00 + (u 0 * u 1 + u 1 * u 0) * g01 + u 1 * u 1 * g11) := by
      have hid : g00 * (u 0 * u 0 * g00 + (u 0 * u 1 + u 1 * u 0) * g01 + u 1 * u 1 * g11) =
          (g00 * u 0 + g01 * u 1) ^ 2 + (g00 * g11 - g01 ^ 2) * (u 1) ^ 2 := by ring
      linarith
    exact pos_of_mul_pos_right hmul hg00.le

/-- Construct the smooth 2D Hessian Riemannian metric `g = D²ψ` on an open subset `U ⊆ ℝ²`
where `ψ` is smooth and its Hessian satisfies Sylvester's positive-definiteness conditions
`ψ₀₀ > 0` and `ψ₀₀ ψ₁₁ - ψ₀₁² > 0`. -/
def hessianRiemannianMetric2D (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hpos : ∀ x ∈ U,
      0 < hessianMetricForm ψ x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) ∧
      0 < hessianMetricForm ψ x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) *
          hessianMetricForm ψ x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) -
        (hessianMetricForm ψ x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) ^ 2) :
    Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : U ↦ TangentSpace (𝓡 2) x) :=
  openRiemannianMetric
    (fun x ↦ fderiv ℝ (fderiv ℝ ψ) x)
    ((hψ.fderiv_of_isOpen (m := ∞) U.isOpen (by simp)).fderiv_of_isOpen
      (m := ∞) U.isOpen (by simp))
    (fun x hx u v ↦ by
      rw [← hessianMetricForm_def, ← hessianMetricForm_def]
      exact hessianMetricForm_comm
        ((hψ.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp)) u v)
    (fun x hx u hu ↦ by
      rw [← hessianMetricForm_def]
      exact hessianMetricForm_fin2_pos ψ ((hψ.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp))
        (hpos x hx).1 (hpos x hx).2 hu)

/-- Pointwise inner product formula for `hessianRiemannianMetric2D`. -/
@[simp]
theorem hessianRiemannianMetric2D_inner (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hpos : ∀ x ∈ U,
      0 < hessianMetricForm ψ x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) ∧
      0 < hessianMetricForm ψ x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) *
          hessianMetricForm ψ x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) -
        (hessianMetricForm ψ x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) ^ 2)
    (x : U) (u v : TangentSpace (𝓡 2) x) :
    (hessianRiemannianMetric2D U ψ hψ hpos).inner x u v =
      hessianMetricForm ψ x (tangentSpaceCastModel (𝓡 2) x u) (tangentSpaceCastModel (𝓡 2) x v)
        := by
  rw [hessianRiemannianMetric2D, openRiemannianMetric_inner,
    ← hessianMetricForm_def]

end TwoDimHessian

/-! ### Janyszek–Mrugała formula and 2D jet curvature identities -/

section JanyszekMrugala

/-- The Janyszek–Mrugała scalar curvature expression for a 2D Hessian metric in terms of
`(g₁₁, g₁₂, g₂₂)` and their first coordinate derivatives
`(g₁₁,₁, g₁₂,₁, g₂₂,₁, g₁₁,₂, g₁₂,₂, g₂₂,₂)`. -/
def janyszekMrugalaFormula (g11 g12 g22 g11_1 g12_1 g22_1 g11_2 g12_2 g22_2 : ℝ) : ℝ :=
  -(g11 * (g12_1 * g22_2 - g22_1 * g12_2) -
    g12 * (g11_1 * g22_2 - g22_1 * g11_2) +
    g22 * (g11_1 * g12_2 - g12_1 * g11_2)) /
    (2 * (g11 * g22 - g12 ^ 2) ^ 2)

/-- Definitional equality for `janyszekMrugalaFormula`. -/
theorem janyszekMrugalaFormula_def (g11 g12 g22 g11_1 g12_1 g22_1 g11_2 g12_2 g22_2 : ℝ) :
    janyszekMrugalaFormula g11 g12 g22 g11_1 g12_1 g22_1 g11_2 g12_2 g22_2 =
      -(g11 * (g12_1 * g22_2 - g22_1 * g12_2) -
        g12 * (g11_1 * g22_2 - g22_1 * g11_2) +
        g22 * (g11_1 * g12_2 - g12_1 * g11_2)) /
        (2 * (g11 * g22 - g12 ^ 2) ^ 2) := by
  rw [janyszekMrugalaFormula]

/-- Equivalence of `janyszekMrugalaFormula` with `-det₃ / (2 det₂²)` using `Matrix.det`. -/
theorem janyszekMrugalaFormula_eq_det3 (g11 g12 g22 g11_1 g12_1 g22_1 g11_2 g12_2 g22_2 : ℝ) :
    janyszekMrugalaFormula g11 g12 g22 g11_1 g12_1 g22_1 g11_2 g12_2 g22_2 =
      -(Matrix.of ![![g11, g12, g22],
        ![g11_1, g12_1, g22_1],
        ![g11_2, g12_2, g22_2]]).det /
        (2 * (Matrix.of ![![g11, g12], ![g12, g22]]).det ^ 2) := by
  simp only [janyszekMrugalaFormula_def, Matrix.det_fin_three, Matrix.det_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Invariance of `janyszekMrugalaFormula` under reflection of the second coordinate. -/
theorem janyszekMrugalaFormula_coord_flip
    (g11 g12 g22 g11_1 g12_1 g22_1 g11_2 g12_2 g22_2 : ℝ) :
    janyszekMrugalaFormula g11 (-g12) g22 g11_1 (-g12_1) g22_1 (-g11_2) g12_2 (-g22_2) =
      janyszekMrugalaFormula g11 g12 g22 g11_1 g12_1 g22_1 g11_2 g12_2 g22_2 := by
  simp only [janyszekMrugalaFormula_def]
  ring

private theorem fin2_inv_apply (g : Matrix (Fin 2) (Fin 2) ℝ) (hdet : g.det ≠ 0) (i j : Fin 2) :
    g⁻¹ i j = (g.det)⁻¹ * (Matrix.of ![![g 1 1, -g 0 1], ![-g 1 0, g 0 0]]) i j := by
  obtain ⟨d, hd_eq⟩ : ∃ d, g.det = d := ⟨g.det, rfl⟩
  have hd : d ≠ 0 := hd_eq ▸ hdet
  have hd_val : d = g 0 0 * g 1 1 - g 0 1 * g 1 0 := by rw [← hd_eq, Matrix.det_fin_two]
  have hinv : g⁻¹ = d⁻¹ • Matrix.of ![![g 1 1, -g 0 1], ![-g 1 0, g 0 0]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hd] <;>
      rw [hd_val] <;>
      ring
  rw [hd_eq, hinv, Matrix.smul_apply, smul_eq_mul]

/-- For an invertible symmetric 2×2 coordinate jet `(g, dg, ddg)` with `dg` symmetric in `(i, j)`
and `ddg` symmetric in `(m, k)` and `(i, j)`, the scalar curvature equals
`2 * (g 0 0 * R⁰₀₁₁ + g 0 1 * R¹₀₁₁) / g.det = 2 * R₀₁₀₁ / g.det`. -/
theorem scalarCurvatureOfJet_fin2_eq (g : Matrix (Fin 2) (Fin 2) ℝ)
    (dg : Fin 2 → Fin 2 → Fin 2 → ℝ) (ddg : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hdet : g.det ≠ 0) (hg : g 0 1 = g 1 0)
    (hdg : ∀ k i j, dg k i j = dg k j i)
    (hddg₁ : ∀ m k i j, ddg m k i j = ddg k m i j)
    (hddg₂ : ∀ m k i j, ddg m k i j = ddg m k j i) :
    TauCeti.Manifold.scalarCurvatureOfJet g dg ddg =
      2 * (g 0 0 * TauCeti.Manifold.riemannOfJet g dg ddg 0 1 1 0 +
        g 0 1 * TauCeti.Manifold.riemannOfJet g dg ddg 0 1 1 1) / g.det := by
  have h10 : g 1 0 = g 0 1 := hg.symm
  obtain ⟨d, hd_eq⟩ : ∃ d, g.det = d := ⟨g.det, rfl⟩
  have hd : d ≠ 0 := hd_eq ▸ hdet
  simp only [TauCeti.Manifold.scalarCurvatureOfJet_def, TauCeti.Manifold.riemannOfJet_def,
    TauCeti.Manifold.christoffelDerivOfJet_def, TauCeti.Manifold.christoffelOfJet_def,
    Fin.sum_univ_two, fin2_inv_apply g hdet, hd_eq, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [h10, hdg 0 1 0, hdg 1 1 0]
  simp only [fun i j ↦ hddg₁ 1 0 i j, fun m k ↦ hddg₂ m k 1 0]
  field_simp [hd]
  have hd_val : d = g 0 0 * g 1 1 - g 0 1 * g 0 1 := by rw [← hd_eq, Matrix.det_fin_two, h10]
  rw [hd_val]
  ring

/-- For an invertible symmetric 2×2 Hessian coordinate jet `(g, dg, ddg)` (symmetric in all
derivative and metric indices), `scalarCurvatureOfJet` equals `janyszekMrugalaFormula`. -/
theorem scalarCurvatureOfJet_fin2_hessian_eq (g : Matrix (Fin 2) (Fin 2) ℝ)
    (dg : Fin 2 → Fin 2 → Fin 2 → ℝ) (ddg : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hdet : g.det ≠ 0) (hg : g 0 1 = g 1 0)
    (hdg₁ : ∀ k i j, dg k i j = dg i k j)
    (hdg₂ : ∀ k i j, dg k i j = dg k j i)
    (hddg₁ : ∀ m k i j, ddg m k i j = ddg k m i j)
    (hddg₂ : ∀ m k i j, ddg m k i j = ddg m i k j)
    (hddg₃ : ∀ m k i j, ddg m k i j = ddg m k j i) :
    TauCeti.Manifold.scalarCurvatureOfJet g dg ddg =
      janyszekMrugalaFormula (g 0 0) (g 0 1) (g 1 1)
        (dg 0 0 0) (dg 0 0 1) (dg 0 1 1)
        (dg 1 0 0) (dg 1 0 1) (dg 1 1 1) := by
  rw [scalarCurvatureOfJet_fin2_eq g dg ddg hdet hg hdg₂ hddg₁ hddg₃]
  have h10 : g 1 0 = g 0 1 := hg.symm
  have hdg_c1 : dg 1 0 0 = dg 0 0 1 := (hdg₁ 1 0 0).trans (hdg₂ 0 1 0)
  have hddg_1100 : ddg 1 1 0 0 = ddg 0 0 1 1 :=
    ((hddg₂ 1 1 0 0).trans (hddg₁ 1 0 1 0)).trans ((hddg₃ 0 1 1 0).trans (hddg₂ 0 1 0 1))
  obtain ⟨d, hd_eq⟩ : ∃ d, g.det = d := ⟨g.det, rfl⟩
  have hd : d ≠ 0 := hd_eq ▸ hdet
  have hd_val : g 0 0 * g 1 1 - g 0 1 ^ 2 = d := by
    rw [← hd_eq, Matrix.det_fin_two, h10, sq]
  simp only [TauCeti.Manifold.riemannOfJet_def, TauCeti.Manifold.christoffelDerivOfJet_def,
    TauCeti.Manifold.christoffelOfJet_def, janyszekMrugalaFormula_def, Fin.sum_univ_two,
    fin2_inv_apply g hdet, hd_eq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [fun m k i j ↦ hddg₁ m k i j, fun m k i j ↦ hddg₃ m k i j]
  rw [h10, hdg₂ 0 1 0, hdg₂ 1 1 0, hdg_c1, hdg₁ 1 0 1, hddg₂ 0 1 0 1, hddg_1100, hd_val]
  field_simp [hd]
  rw [← hd_val]
  ring

end JanyszekMrugala

/-! ### Janyszek–Mrugała theorem for 2D Hessian Riemannian manifolds -/

section HessianScalarCurvature

private theorem hessianCubicForm_comm₁₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} {x : E} (hψ : ContDiffAt ℝ 3 ψ x) (u v w : E) :
    hessianCubicForm ψ x u v w =
      hessianCubicForm ψ x v u w := by
  let hw : E → ℝ := fun y ↦ fderiv ℝ ψ y w
  have hdf1 : ContDiffAt ℝ 2 (fderiv ℝ ψ) x := hψ.fderiv_right (m := 2) (by norm_num)
  have hwc2 : ContDiffAt ℝ 2 hw x := hdf1.clm_apply contDiffAt_const
  let Φ : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ w)
  have hfeq : fderiv ℝ hw =ᶠ[𝓝 x] fun y ↦ Φ (fderiv ℝ (fderiv ℝ ψ) y) := by
    filter_upwards [hdf1.eventually (by simp)] with y hy
    ext z
    rw [TauCeti.fderiv_clm_apply_const_apply (hy.differentiableAt (by norm_num))]
    rfl
  have hdf2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y) x :=
    ((hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm := hwc2.isSymmSndFDerivAt (by simp) u v
  have hcomp : fderiv ℝ (fun y ↦ Φ (fderiv ℝ (fderiv ℝ ψ) y)) x =
      Φ.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) x) :=
    (Φ.hasFDerivAt.comp x hdf2.hasFDerivAt).fderiv
  rw [hfeq.fderiv_eq, hcomp] at hsymm
  simpa [hessianCubicForm_def, Φ] using hsymm

private theorem hessianCubicForm_comm₂₃ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} {x : E} (hψ : ContDiffAt ℝ 3 ψ x) (u v w : E) :
    hessianCubicForm ψ x u v w =
      hessianCubicForm ψ x u w v := by
  have hdf2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y) x :=
    ((hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [hessianCubicForm_def, hessianCubicForm_def,
    ← TauCeti.fderiv_clm_apply_const_apply₂ hdf2, ← TauCeti.fderiv_clm_apply_const_apply₂ hdf2]
  have hev : (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y v w) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fderiv ℝ ψ) y w v := by
    filter_upwards [hψ.eventually (by simp)] with y hy
    exact (hy.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt (by simp) v w
  exact DFunLike.congr_fun hev.fderiv_eq u

private theorem fderiv_hessianMetricForm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} {x : E} (hψ : ContDiffAt ℝ 3 ψ x) (u v w : E) :
    fderiv ℝ (fun y ↦ hessianMetricForm ψ y u v) x w =
      hessianCubicForm ψ x w u v := by
  have hdf2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y) x :=
    ((hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simp only [hessianMetricForm_def, hessianCubicForm_def]
  rw [← TauCeti.fderiv_clm_apply_const_apply₂ hdf2]

private theorem fderiv₂_hessianMetricForm_symm₁₂
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens E}
    {ψ : E → ℝ} (hψ : ContDiffOn ℝ ∞ ψ U) {x : E} (hx : x ∈ U) (m k i j : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ hessianMetricForm ψ z' i j) z k) x m =
      fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ hessianMetricForm ψ z' i j) z m)
        x k := by
  let φ : E → ℝ := fun z' ↦ fderiv ℝ (fderiv ℝ ψ) z' i j
  have hH : ContDiffAt ℝ ∞ (fun z' ↦ fderiv ℝ (fderiv ℝ ψ) z') x :=
    ((hψ.fderiv_of_isOpen (m := ∞) U.isOpen (by simp)).fderiv_of_isOpen
      (m := ∞) U.isOpen (by simp)).contDiffAt (U.isOpen.mem_nhds hx)
  have hφc : ContDiffAt ℝ 2 φ x :=
    ((hH.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simp_rw [hessianMetricForm_def]
  change fderiv ℝ (fun z ↦ fderiv ℝ φ z k) x m = fderiv ℝ (fun z ↦ fderiv ℝ φ z m) x k
  rw [TauCeti.fderiv_clm_apply_const_apply hdiff, TauCeti.fderiv_clm_apply_const_apply hdiff]
  exact hφc.isSymmSndFDerivAt (by simp) m k

private theorem chartMetric_hessianRiemannianMetric2D_eventuallyEq
    (U : Opens (EuclideanSpace ℝ (Fin 2))) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ U)
    (hpos : ∀ x ∈ U,
      0 < hessianMetricForm ψ x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) ∧
      0 < hessianMetricForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) *
        hessianMetricForm ψ x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) -
        (hessianMetricForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) ^ 2)
    (x : U) (u w : EuclideanSpace ℝ (Fin 2)) :
    (fun z ↦ (hessianRiemannianMetric2D U ψ hψ hpos).toNondegenerateMetric.chartMetric
        x z u w) =ᶠ[𝓝 (extChartAt (𝓡 2) x x)]
      fun z ↦ hessianMetricForm ψ z u w := by
  have hint : extChartAt (𝓡 2) x x ∈ interior (range (𝓡 2)) := by
    rw [(𝓡 2).range_eq_univ, interior_univ]
    exact mem_univ _
  have htarget : (extChartAt (𝓡 2) x).target ∈ 𝓝 (extChartAt (𝓡 2) x x) := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin' (mem_extChartAt_source x)
  have hev_x : ∀ᶠ y in 𝓝 ((extChartAt (𝓡 2) x).symm (extChartAt (𝓡 2) x x)),
      ∀ v : EuclideanSpace ℝ (Fin 2),
        tangentSpaceCastModel (𝓡 2) y
          ((trivializationAt (EuclideanSpace ℝ (Fin 2))
            (TangentSpace (𝓡 2) : U → Type _) x).symmL ℝ y v) = v := by
    rw [(extChartAt (𝓡 2) x).left_inv (mem_extChartAt_source x)]
    exact eventually_tangentSpaceCastModel_symmL_trivializationAt x
  have hsymm : ∀ᶠ z in 𝓝 (extChartAt (𝓡 2) x x), ∀ v : EuclideanSpace ℝ (Fin 2),
      tangentSpaceCastModel (𝓡 2) ((extChartAt (𝓡 2) x).symm z)
        ((trivializationAt (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : U → Type _) x).symmL ℝ
          ((extChartAt (𝓡 2) x).symm z) v) = v :=
    (continuousAt_extChartAt_symm (I := 𝓡 2) x).eventually hev_x
  filter_upwards [htarget, hsymm] with z hz hsz
  have hbase : (extChartAt (𝓡 2) x).symm z ∈
      (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2) : U →
        Type _) x).baseSet := by
    simpa using (extChartAt (𝓡 2) x).map_target hz
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.chartMetric_apply _ hz u w,
    ← Trivialization.symmL_apply (R := ℝ) _ hbase,
    ← Trivialization.symmL_apply (R := ℝ) _ hbase,
    Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    hessianRiemannianMetric2D_inner, hsz u, hsz w]
  have hval : (((extChartAt (𝓡 2) x).symm z : U) : EuclideanSpace ℝ (Fin 2)) = z :=
    (extChartAt (𝓡 2) x).right_inv hz
  rw [hval]

/-- **Janyszek–Mrugała theorem for 2D Hessian Riemannian manifolds**: the scalar curvature of
`hessianRiemannianMetric2D` at `x ∈ U` equals `janyszekMrugalaFormula` evaluated on the second
partial derivatives `hessianMetricForm ψ x eᵢ eⱼ` and third partial derivatives
`hessianCubicForm ψ x eₖ eᵢ eⱼ`. -/
theorem hessianRiemannianMetric2D_scalarCurvature_eq
    (U : Opens (EuclideanSpace ℝ (Fin 2))) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ U)
    (hpos : ∀ x ∈ U,
      0 < hessianMetricForm ψ x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) ∧
      0 < hessianMetricForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) *
        hessianMetricForm ψ x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) -
        (hessianMetricForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) ^ 2)
    (x : U) :
    (hessianRiemannianMetric2D U ψ hψ hpos).scalarCurvature x =
      janyszekMrugalaFormula
        (hessianMetricForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1))
        (hessianMetricForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))
        (hessianMetricForm ψ x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1))
        (hessianCubicForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1))
        (hessianCubicForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))
        (hessianCubicForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1))
        (hessianCubicForm ψ x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1))
        (hessianCubicForm ψ x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))
        (hessianCubicForm ψ x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)) := by
  let g := hessianRiemannianMetric2D U ψ hψ hpos
  let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb : ∀ i : Fin 2, b i = EuclideanSpace.single i 1 := fun i ↦ by simp [b]
  have hint : extChartAt (𝓡 2) x x ∈ interior (range (𝓡 2)) := by
    rw [(𝓡 2).range_eq_univ, interior_univ]
    exact mem_univ _
  rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvatureOfJet g b
    (mem_extChartAt_source x) hint]
  let gMat := LinearMap.toMatrix₂ b b
    (g.toNondegenerateMetric.chartMetric x (extChartAt (𝓡 2) x x)).toBilinForm
  let dg := fun k i j ↦ fderiv ℝ
    (fun z ↦ g.toNondegenerateMetric.chartMetric x z (b i) (b j))
    (extChartAt (𝓡 2) x x) (b k)
  let ddg := fun m k i j ↦ fderiv ℝ (fun z ↦ fderiv ℝ
    (fun z' ↦ g.toNondegenerateMetric.chartMetric x z' (b i) (b j)) z (b k))
    (extChartAt (𝓡 2) x x) (b m)
  have hchart := chartMetric_hessianRiemannianMetric2D_eventuallyEq U ψ hψ hpos x
  have hx0 : extChartAt (𝓡 2) x x = (x : EuclideanSpace ℝ (Fin 2)) := rfl
  have hg_entry : ∀ i j, gMat i j = hessianMetricForm ψ x (b i) (b j) := by
    intro i j
    simp only [gMat, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]
    have h0 := (hchart (b i) (b j)).eq_of_nhds
    change g.toNondegenerateMetric.chartMetric x (extChartAt (𝓡 2) x x) (b i) (b j) =
      hessianMetricForm ψ (extChartAt (𝓡 2) x x) (b i) (b j) at h0
    exact h0
  have hdg_entry : ∀ k i j, dg k i j =
      hessianCubicForm ψ x (b k) (b i) (b j) := by
    intro k i j
    have hfd : fderiv ℝ (fun z ↦ g.toNondegenerateMetric.chartMetric x z (b i) (b j))
        (extChartAt (𝓡 2) x x) =
        fderiv ℝ (fun z ↦ hessianMetricForm ψ z (b i) (b j))
          (extChartAt (𝓡 2) x x) :=
      (hchart (b i) (b j)).fderiv_eq
    dsimp only [dg]
    rw [hfd, hx0]
    exact fderiv_hessianMetricForm_apply
      ((hψ.contDiffAt (U.isOpen.mem_nhds x.property)).of_le (by norm_num)) (b i) (b j) (b k)
  have hddg_eq : ∀ m k i j, ddg m k i j =
      fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ hessianMetricForm ψ z' (b i) (b j))
        z (b k)) x (b m) := by
    intro m k i j
    have hev : (fun z ↦ fderiv ℝ (fun z' ↦ g.toNondegenerateMetric.chartMetric x z' (b i) (b j))
        z (b k)) =ᶠ[𝓝 (x : EuclideanSpace ℝ (Fin 2))]
        fun z ↦ fderiv ℝ (fun z' ↦ hessianMetricForm ψ z' (b i) (b j))
          z (b k) := by
      filter_upwards [(hx0 ▸ hchart (b i) (b j)).eventuallyEq_nhds] with z hz
      rw [hz.fderiv_eq]
    dsimp only [ddg]
    rw [hx0, hev.fderiv_eq]
  have hψ2 : ContDiffAt ℝ 2 ψ x := (hψ.contDiffAt (U.isOpen.mem_nhds x.property)).of_le (by simp)
  have hψ3 : ContDiffAt ℝ 3 ψ x :=
    (hψ.contDiffAt (U.isOpen.mem_nhds x.property)).of_le (by norm_num)
  have hg_symm : gMat 0 1 = gMat 1 0 := by
    rw [hg_entry, hg_entry]
    exact hessianMetricForm_comm hψ2 (b 0) (b 1)
  have hg_det : gMat.det ≠ 0 := by
    rw [Matrix.det_fin_two, hg_entry, hg_entry, hg_entry, hg_entry,
      hessianMetricForm_comm hψ2 (b 1) (b 0), hb 0, hb 1]
    linarith [(hpos x.val x.property).2]
  have hddg₂ : ∀ m k i j, ddg m k i j = ddg m i k j := by
    intro m k i j
    rw [hddg_eq, hddg_eq]
    refine DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq ?_) (b m)
    filter_upwards [U.isOpen.mem_nhds x.property] with z hz
    have hz3 : ContDiffAt ℝ 3 ψ z := (hψ.contDiffAt (U.isOpen.mem_nhds hz)).of_le (by norm_num)
    rw [fderiv_hessianMetricForm_apply hz3, fderiv_hessianMetricForm_apply hz3,
      hessianCubicForm_comm₁₂ hz3]
  have hddg₃ : ∀ m k i j, ddg m k i j = ddg m k j i := by
    intro m k i j
    rw [hddg_eq, hddg_eq]
    refine DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq ?_) (b m)
    filter_upwards [U.isOpen.mem_nhds x.property] with z hz
    have hz3 : ContDiffAt ℝ 3 ψ z := (hψ.contDiffAt (U.isOpen.mem_nhds hz)).of_le (by norm_num)
    rw [fderiv_hessianMetricForm_apply hz3, fderiv_hessianMetricForm_apply hz3,
      hessianCubicForm_comm₂₃ hz3]
  change TauCeti.Manifold.scalarCurvatureOfJet gMat dg ddg = _
  rw [scalarCurvatureOfJet_fin2_hessian_eq gMat dg ddg hg_det hg_symm
    (fun k i j ↦ by rw [hdg_entry, hdg_entry]; exact hessianCubicForm_comm₁₂ hψ3 (b k) (b i) (b j))
    (fun k i j ↦ by rw [hdg_entry, hdg_entry]; exact hessianCubicForm_comm₂₃ hψ3 (b k) (b i) (b j))
    (fun m k i j ↦ by
      rw [hddg_eq, hddg_eq]; exact fderiv₂_hessianMetricForm_symm₁₂ hψ x.property (b m) (b k) (b i)
        (b j))
    hddg₂ hddg₃]
  simp only [hg_entry, hdg_entry, hb]

/-- Vanishing of scalar curvature for a 2D Hessian metric when the third-derivative row
`(ψ₁₀₀, ψ₁₀₁, ψ₁₁₁)` is proportional to `(ψ₀₀, ψ₀₁, ψ₁₁)` at `x`. -/
theorem hessianRiemannianMetric2D_scalarCurvature_eq_zero_of_proportional_row
    (U : Opens (EuclideanSpace ℝ (Fin 2))) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ U)
    (hpos : ∀ x ∈ U,
      0 < hessianMetricForm ψ x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) ∧
      0 < hessianMetricForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) *
        hessianMetricForm ψ x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) -
        (hessianMetricForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) ^ 2)
    (x : U) (c : ℝ)
    (hprop :
      (hessianCubicForm ψ x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1),
        hessianCubicForm ψ x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1),
        hessianCubicForm ψ x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)) =
      c •
        (hessianMetricForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1),
        hessianMetricForm ψ x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1),
        hessianMetricForm ψ x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1))) :
    (hessianRiemannianMetric2D U ψ hψ hpos).scalarCurvature x = 0 := by
  rw [hessianRiemannianMetric2D_scalarCurvature_eq U ψ hψ hpos x]
  have h1 := congrArg Prod.fst hprop
  have h2 := congrArg (fun p ↦ p.2.1) hprop
  have h3 := congrArg (fun p ↦ p.2.2) hprop
  simp only [Prod.smul_mk, smul_eq_mul] at h1 h2 h3
  rw [h1, h2, h3, janyszekMrugalaFormula_def]
  ring

end HessianScalarCurvature

end RiemannianGeometry
