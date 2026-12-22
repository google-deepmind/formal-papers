module

public import PaperLib.Geometry.Riemannian.ActionLength
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Geometry.Manifold.Riemannian.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Sectional
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Isothermal Surface Metrics, Gaussian Curvature, and Eikonal Calibration

Let `U ⊆ ℝ²` be an open domain in `EuclideanSpace ℝ (Fin 2)` equipped with a smooth positive
conformal factor `f : EuclideanSpace ℝ (Fin 2) → ℝ`. The planar **isothermal metric**
`g = f (du² + dv²)` is built canonically via `Bundle.ContMDiffRiemannianMetric.rescale` of the
restricted Euclidean metric `euclideanMetricOnOpen U`.

This module develops the curvature, eikonal calibration, and geodesic-flow theory of planar
isothermal metrics on `TauCeti`'s canonical Riemannian API:

1. **Metric, norm, and volume density**: fiberwise inner product `g_x(v, w) = f(x) ⟪v, w⟫`,
   tangent norm `‖v‖_g = √(f(x)) ‖v‖`, two-dimensional chart volume density scaling by `f(x)`,
   and canonical coordinate Gram determinant `√(det G) = f(x)`.
2. **Exact Gaussian curvature**: from `TauCeti`'s 2D conformal sectional curvature formula and
   flatness of `euclideanMetricOnOpen U`, for any linearly independent pair `u, v ∈ T_x U`,
   `K_g(u, v) = -(2 * f x)⁻¹ * euclidLaplacian2D (fun z ↦ Real.log (f z)) x`
   and equivalently
   `K_g(u, v) = -(f x * euclidLaplacian2D f x - ((∂₀ f x)² + (∂₁ f x)²)) / (2 * (f x)³)`,
   together with the positive-constant scaling law `K_{c g} = c⁻¹ K_g`.
3. **Eikonal calibration and gradient-flow length minimization**: a `C¹` function `S` on `U`
   solving `(∂₀ S)² + (∂₁ S)² = f` calibrates arc length,
   `|S(γ(b)) - S(γ(a))| ≤ ∫_a^b √(f(γ(t))) ‖γ'(t)‖ dt`, yielding
   `ENNReal.ofReal |S y - S x| ≤ riemannianEDist x y` on `WithMetric (isothermalMetric ...)`.
   Every integral curve of `γ' = f(γ)⁻¹ ∇S(γ)` has exact unit speed `√(f(γ)) ‖γ'‖ = 1`, achieves
   `S(γ(b)) - S(γ(a)) = b - a`, minimizes `Manifold.pathELength` among all piecewise `C¹`
   fixed-endpoint competitors (`IsLengthMinimizer`), realizes
   `riemannianEDist = ENNReal.ofReal (b - a)`, and solves the planar isothermal geodesic ODE
   `(2 * f(γ)) • γ'' + (2 * ⟪∇f(γ), γ'⟫) • γ' - ‖γ'‖² • ∇f(γ) = 0`. A separated-variables helper
   constructs eikonal solutions for additive conformal factors `f(u, v) = A(u) + B(v)`.
4. **Positive and negative witnesses**: flat Euclidean space (`f ≡ 1`, `K = 0`, `S(u, v) = u`
   calibrated vs. `S(u, v) = 2 u` failing eikonal, straight line vs. constant curve for the
   gradient flow) and the Poincaré half-plane (`U = {x | 0 < x 0}`, `f(x) = (x 0)⁻²`, `K = -1`,
   `S(x) = log (x 0)` calibrated).

## Main declarations

* `TauCeti.Manifold.euclideanMetricOnOpen`, `TauCeti.Manifold.euclideanMetricOnOpen_inner`:
  restriction of the standard Euclidean Riemannian metric to an open subset.
* `TauCeti.Manifold.isothermalMetric`, `TauCeti.Manifold.isothermalMetric_inner`,
  `TauCeti.Manifold.isothermalMetric_norm`, `TauCeti.Manifold.isothermalMetric_volumeDensity`,
  `TauCeti.Manifold.isothermalMetric_coordVolumeDensity`: the planar isothermal metric
  `f (du² + dv²)` and its inner product, norm, and 2D volume density.
* `TauCeti.Manifold.euclidLaplacian2D`, `TauCeti.Manifold.euclidLaplacian2D_eq_laplacian`,
  `TauCeti.Manifold.euclidLaplacian2D_log`: planar Euclidean Laplacian and its logarithmic rule.
* `TauCeti.Manifold.sectionalCurvature_isothermalMetric`,
  `TauCeti.Manifold.sectionalCurvature_isothermalMetric_quotient`,
  `TauCeti.Manifold.sectionalCurvature_isothermalMetric_const_mul`: exact Gaussian curvature
  formulas and scaling law for planar isothermal metrics.
* `TauCeti.Manifold.IsIsothermalEikonal`, `TauCeti.Manifold.IsIsothermalGradientCurve`:
  isothermal eikonal and gradient-flow predicates with `_def` and `@[grind =] _iff` lemmas.
* `TauCeti.Manifold.abs_sub_le_isothermalLength_of_isIsothermalEikonal`,
  `TauCeti.Manifold.ofReal_abs_sub_le_pathELength_isothermal`,
  `TauCeti.Manifold.ofReal_abs_sub_le_riemannianEDist_isothermal`: eikonal calibration bounds on
  integral length, `Manifold.pathELength`, and `Manifold.riemannianEDist`.
* `TauCeti.Manifold.isothermalSpeed_eq_one_of_isIsothermalGradientCurve`,
  `TauCeti.Manifold.sub_eq_of_isIsothermalGradientCurve`,
  `TauCeti.Manifold.isothermalLength_eq_of_isIsothermalGradientCurve`,
  `TauCeti.Manifold.isLengthMinimizer_of_isIsothermalGradientCurve`,
  `TauCeti.Manifold.riemannianEDist_eq_of_isIsothermalGradientCurve`,
  `TauCeti.Manifold.isothermalGeodesicODE_of_isIsothermalGradientCurve`: exact unit speed,
  calibration equality, `IsLengthMinimizer`, exact `riemannianEDist`, and geodesic ODE.
* `TauCeti.Manifold.isIsothermalEikonal_add_sep`: separated-variables eikonal construction.
* `TauCeti.Manifold.sectionalCurvature_isothermalMetric_one`,
  `TauCeti.Manifold.isIsothermalEikonal_flat_coord0`,
  `TauCeti.Manifold.not_isIsothermalEikonal_flat_two_mul_coord0`,
  `TauCeti.Manifold.isIsothermalGradientCurve_flat_line`,
  `TauCeti.Manifold.not_isIsothermalGradientCurve_flat_const`,
  `TauCeti.Manifold.sectionalCurvature_isothermalMetric_poincareHalfPlane`,
  `TauCeti.Manifold.isIsothermalEikonal_poincareHalfPlane`: flat and Poincaré witnesses.

## References

* M. P. do Carmo, *Differential Geometry of Curves and Surfaces*, Prentice–Hall, 1976, §4-2, §4-3.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018, Ch. 2, 7.
-/

public section

open Bundle MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Manifold
  RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
local notation "e0" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
local notation "e1" => (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-! ### Part 1: Restricted Euclidean Metric and Planar Isothermal Metrics -/

section IsothermalMetric

/-- Restriction of the standard smooth Euclidean Riemannian metric on a real inner product space
`F` to an open subset `U : Opens F`. -/
@[expose] def euclideanMetricOnOpen {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : Opens F) :
    ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x) :=
  ((riemannianMetricVectorSpace F).ofLE le_top).restrictOpenTangentSpace U

/-- Unfolding identity for `euclideanMetricOnOpen`. -/
theorem euclideanMetricOnOpen_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : Opens F) :
    euclideanMetricOnOpen U =
      ((riemannianMetricVectorSpace F).ofLE le_top).restrictOpenTangentSpace U := by
  rfl

/-- The fiberwise inner product of `euclideanMetricOnOpen U` is the ambient inner product on `F`. -/
@[simp, grind =]
theorem euclideanMetricOnOpen_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : Opens F) (x : U) (v w : TangentSpace 𝓘(ℝ, F) x) :
    (euclideanMetricOnOpen U).inner x v w =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F) x v) (tangentSpaceCastModel 𝓘(ℝ, F) x w) := by
  have h := Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner
    ((riemannianMetricVectorSpace F).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)) U x v w
  have ev := tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, F)) x v
  have ew := tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, F)) x w
  have hle : ((riemannianMetricVectorSpace F).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).inner x.val v w =
      (riemannianMetricVectorSpace F).inner x.val v w := by
    have ht := Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE
      (riemannianMetricVectorSpace F) (le_top : (∞ : ℕ∞ω) ≤ ω)
    exact DFunLike.congr_fun
      (DFunLike.congr_fun (congrFun (congrArg Bundle.RiemannianMetric.inner ht) x.val) v) w
  rw [euclideanMetricOnOpen_def, h, ev, ew, hle]
  rfl

/-- Smoothness of `f ∘ Subtype.val` on an open domain `U ⊆ ℝ²` from `ContDiffOn ℝ ∞ f U`. -/
theorem contMDiff_comp_subtype_val_of_contDiffOn {U : Opens E2} {f : E2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) :
    ContMDiff I2 𝓘(ℝ) ∞ (fun x : U ↦ f x.val) := fun x ↦
  (hf.contDiffAt (U.isOpen.mem_nhds x.property)).contMDiffAt.comp x
    contMDiff_subtypeVal.contMDiffAt

/-- The planar **isothermal Riemannian metric** `g = f (du² + dv²)` on an open domain
`U ⊆ EuclideanSpace ℝ (Fin 2)` with smooth positive conformal factor `f`. -/
def isothermalMetric (U : Opens E2) (f : E2 → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hf_pos : ∀ x ∈ U, 0 < f x) :
    ContMDiffRiemannianMetric I2 ∞ E2 (fun x : U ↦ TangentSpace I2 x) :=
  (euclideanMetricOnOpen U).rescale (fun x : U ↦ f x.val)
    (contMDiff_comp_subtype_val_of_contDiffOn hf) (fun x ↦ hf_pos x.val x.property)

/-- Unfolding identity for `isothermalMetric`. -/
theorem isothermalMetric_def (U : Opens E2) (f : E2 → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hf_pos : ∀ x ∈ U, 0 < f x) :
    isothermalMetric U f hf hf_pos =
      (euclideanMetricOnOpen U).rescale (fun x : U ↦ f x.val)
        (contMDiff_comp_subtype_val_of_contDiffOn hf) (fun x ↦ hf_pos x.val x.property) := by
  rfl

/-- The fiberwise inner product of `isothermalMetric U f hf hf_pos` is `f x` times the Euclidean
inner product on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem isothermalMetric_inner (U : Opens E2) (f : E2 → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hf_pos : ∀ x ∈ U, 0 < f x) (x : U) (v w : TangentSpace I2 x) :
    (isothermalMetric U f hf hf_pos).inner x v w =
      f x.val * inner ℝ (tangentSpaceCastModel I2 x v) (tangentSpaceCastModel I2 x w) := by
  rw [isothermalMetric_def, Bundle.ContMDiffRiemannianMetric.rescale_inner,
    euclideanMetricOnOpen_inner]

/-- Inner product on `TauCeti.WithMetric (isothermalMetric U f hf hf_pos)`. -/
@[simp, grind =]
theorem withMetric_isothermalMetric_inner {U : Opens E2} {f : E2 → ℝ} {hf : ContDiffOn ℝ ∞ f U}
    {hf_pos : ∀ x ∈ U, 0 < f x} (x : WithMetric (isothermalMetric U f hf hf_pos))
    (v w : TangentSpace I2 x) :
    inner ℝ v w =
      f x.ofWithMetric.val *
        inner ℝ
          (tangentSpaceCastModel I2 x.ofWithMetric
            (mfderiv I2 I2 WithMetric.ofWithMetric x v))
          (tangentSpaceCastModel I2 x.ofWithMetric
            (mfderiv I2 I2 WithMetric.ofWithMetric x w)) := by
  rw [WithMetric.inner_def, isothermalMetric_inner]

/-- Tangent norm on `TauCeti.WithMetric (isothermalMetric U f hf hf_pos)`:
`‖v‖ = √(f x) * ‖v‖_eucl`. -/
@[simp, grind =]
theorem isothermalMetric_norm {U : Opens E2} {f : E2 → ℝ} {hf : ContDiffOn ℝ ∞ f U}
    {hf_pos : ∀ x ∈ U, 0 < f x} (x : WithMetric (isothermalMetric U f hf hf_pos))
    (v : TangentSpace I2 x) :
    ‖v‖ = Real.sqrt (f x.ofWithMetric.val) *
      ‖tangentSpaceCastModel I2 x.ofWithMetric (mfderiv I2 I2 WithMetric.ofWithMetric x v)‖ := by
  rw [norm_eq_sqrt_real_inner, withMetric_isothermalMetric_inner, real_inner_self_eq_norm_sq,
    Real.sqrt_mul (hf_pos x.ofWithMetric.val x.ofWithMetric.property).le,
    Real.sqrt_sq (norm_nonneg _)]

/-- Two-dimensional chart volume density of `isothermalMetric`: in dimension `2`, the conformal
rescaling factor `f ^ (2 / 2)` simplifies to `f`. -/
theorem isothermalMetric_volumeDensity (U : Opens E2) (f : E2 → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hf_pos : ∀ x ∈ U, 0 < f x) (α x : U) :
    TauCeti.chartVolumeDensity (I := I2)
        (WithMetric.toWithMetric (isothermalMetric U f hf hf_pos) α)
        (WithMetric.toWithMetric (isothermalMetric U f hf hf_pos) x) =
      f x.val *
        TauCeti.chartVolumeDensity (I := I2)
          (WithMetric.toWithMetric (euclideanMetricOnOpen U) α)
          (WithMetric.toWithMetric (euclideanMetricOnOpen U) x) := by
  have h := WithMetric.chartVolumeDensity_rescale (g := euclideanMetricOnOpen U)
    (f := fun y : U ↦ f y.val) (hf := contMDiff_comp_subtype_val_of_contDiffOn hf)
    (hf_pos := fun y ↦ hf_pos y.val y.property) α x
  have hdim : (Module.finrank ℝ E2 : ℝ) / 2 = 1 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  rw [hdim, Real.rpow_one] at h
  exact h

/-- In the canonical orthonormal coordinate frame `(e₀, e₁)` of `EuclideanSpace ℝ (Fin 2)`, the
isothermal metric volume element `√(det G)` equals `f x`. -/
theorem isothermalMetric_coordVolumeDensity (U : Opens E2) (f : E2 → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hf_pos : ∀ x ∈ U, 0 < f x) (x : U) :
    let _ : RiemannianBundle (fun y : U ↦ TangentSpace I2 y) :=
      ⟨(isothermalMetric U f hf hf_pos).toRiemannianMetric⟩
    Real.sqrt (Matrix.gram ℝ ![(tangentSpaceCastModel I2 x).symm e0,
      (tangentSpaceCastModel I2 x).symm e1]).det = f x.val := by
  intro _
  have h00 : inner ℝ (E := E2) e0 e0 = 1 := by simp
  have h11 : inner ℝ (E := E2) e1 e1 = 1 := by simp
  have h01 : inner ℝ (E := E2) e0 e1 = 0 := by simp [EuclideanSpace.inner_single_left]
  have h10 : inner ℝ (E := E2) e1 e0 = 0 := by simp [EuclideanSpace.inner_single_left]
  have hdet :
      (Matrix.gram ℝ ![(tangentSpaceCastModel I2 x).symm e0,
        (tangentSpaceCastModel I2 x).symm e1]).det = f x.val ^ 2 := by
    simp only [Matrix.det_fin_two, Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle, isothermalMetric_inner,
      ContinuousLinearEquiv.apply_symm_apply, h00, h11, h01, h10]
    ring
  rw [hdet, Real.sqrt_sq (hf_pos x.val x.property).le]

end IsothermalMetric

/-! ### Part 2: Planar Euclidean Laplacian and Exact Gaussian Curvature -/

section Curvature

/-- The planar Euclidean Laplacian `Δ φ = ∂₀² φ + ∂₁² φ` on `EuclideanSpace ℝ (Fin 2)`. -/
def euclidLaplacian2D (φ : E2 → ℝ) (x : E2) : ℝ :=
  iteratedFDeriv ℝ 2 φ x ![e0, e0] + iteratedFDeriv ℝ 2 φ x ![e1, e1]

/-- Unfolding identity for `euclidLaplacian2D`. -/
theorem euclidLaplacian2D_def (φ : E2 → ℝ) (x : E2) :
    euclidLaplacian2D φ x =
      iteratedFDeriv ℝ 2 φ x ![e0, e0] + iteratedFDeriv ℝ 2 φ x ![e1, e1] := by
  rfl

/-- `euclidLaplacian2D` agrees unconditionally with Mathlib's coordinate-free Laplacian `Δ` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem euclidLaplacian2D_eq_laplacian (φ : E2 → ℝ) (x : E2) :
    euclidLaplacian2D φ x = Δ φ x := by
  have hb := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 2) ℝ)
  have hbx : Δ φ x = ∑ i : Fin 2, iteratedFDeriv ℝ 2 φ x
      ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i] :=
    congrFun hb x
  rw [hbx, Fin.sum_univ_two]
  simp [euclidLaplacian2D_def, EuclideanSpace.basisFun_apply]

/-- The planar Euclidean Laplacian of a constant function vanishes. -/
@[simp]
theorem euclidLaplacian2D_const (c : ℝ) (x : E2) :
    euclidLaplacian2D (fun _ : E2 ↦ c) x = 0 := by
  rw [euclidLaplacian2D_eq_laplacian]
  exact congrFun InnerProductSpace.laplacian_const x

/-- Directional second derivative identity for a function whose Fréchet derivative is
differentiable at `x`. -/
private theorem iteratedFDeriv_two_eq_fderiv_eval {φ : E2 → ℝ} {x : E2}
    (hφ : DifferentiableAt ℝ (fderiv ℝ φ) x) (v : E2) :
    iteratedFDeriv ℝ 2 φ x ![v, v] = fderiv ℝ (fun z ↦ fderiv ℝ φ z v) x v := by
  rw [iteratedFDeriv_two_apply]
  have hcomp : HasFDerivAt (fun z ↦ fderiv ℝ φ z v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hφ.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

/-- Expression of `euclidLaplacian2D` as the sum of directional derivatives of partial derivatives
at a `C²` point. -/
theorem euclidLaplacian2D_eq_fderiv_sum {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x) :
    euclidLaplacian2D φ x =
      fderiv ℝ (fun z ↦ fderiv ℝ φ z e0) x e0 + fderiv ℝ (fun z ↦ fderiv ℝ φ z e1) x e1 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [euclidLaplacian2D_def, iteratedFDeriv_two_eq_fderiv_eval hd e0,
    iteratedFDeriv_two_eq_fderiv_eval hd e1]

/-- Coordinate expansion of a vector in `EuclideanSpace ℝ (Fin 2)`. -/
private theorem euclid2_eq_coord_sum (v : E2) : v = v 0 • e0 + v 1 • e1 := by
  ext i
  fin_cases i <;> simp

/-- Norm squared of a vector in `EuclideanSpace ℝ (Fin 2)` in coordinates. -/
private theorem euclid2_norm_sq (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Coordinate formula for the Euclidean gradient on `EuclideanSpace ℝ (Fin 2)`. -/
theorem gradient_euclid2_eq (φ : E2 → ℝ) (x : E2) :
    gradient φ x = fderiv ℝ φ x e0 • e0 + fderiv ℝ φ x e1 • e1 := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left]
  conv_lhs => rw [euclid2_eq_coord_sum v]
  simp only [map_add, map_smul, inner_add_left, real_inner_smul_left, smul_eq_mul]
  have h0 : inner ℝ (E := E2) e0 v = v 0 := by simp [EuclideanSpace.inner_single_left]
  have h1 : inner ℝ (E := E2) e1 v = v 1 := by simp [EuclideanSpace.inner_single_left]
  rw [h0, h1]
  ring

/-- Planar Euclidean Laplacian of a `C²` function depending only on coordinate `i : Fin 2`. -/
private theorem euclidLaplacian2D_coord (i : Fin 2) {h : ℝ → ℝ} {x : E2}
    (hh : ContDiffAt ℝ 2 h (x i)) :
    euclidLaplacian2D (fun z : E2 ↦ h (z i)) x = deriv (deriv h) (x i) := by
  let pi : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hcomp : ContDiffAt ℝ 2 (fun z : E2 ↦ h (z i)) x := hh.comp x pi.contDiff.contDiffAt
  have hderiv1 : DifferentiableAt ℝ (deriv h) (x i) := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ h) (x i) :=
      (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (x i) hfd
  have hderiv_ev : ∀ᶠ z in 𝓝 x, fderiv ℝ (fun w : E2 ↦ h (w i)) z = deriv h (z i) • pi := by
    have hnhds : ∀ᶠ t in 𝓝 (x i), DifferentiableAt ℝ h t :=
      (hh.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp)
    filter_upwards [pi.continuous.continuousAt.tendsto hnhds] with z hz
    exact (hz.hasDerivAt.comp_hasFDerivAt z pi.hasFDerivAt).fderiv
  have hdir (j : Fin 2) :
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w : E2 ↦ h (w i)) z (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) = if j = i then deriv (deriv h) (x i) else 0 := by
    by_cases hji : j = i
    · subst hji
      have hev :
          (fun z ↦ fderiv ℝ (fun w : E2 ↦ h (w j)) z (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
            (fun z ↦ deriv h (z j)) := by
        filter_upwards [hderiv_ev] with z hz
        simp [hz, pi]
      have hfd2 : fderiv ℝ (fun z : E2 ↦ deriv h (z j)) x = deriv (deriv h) (x j) • pi :=
        (hderiv1.hasDerivAt.comp_hasFDerivAt (f := fun z : E2 ↦ z j) x pi.hasFDerivAt).fderiv
      rw [hev.fderiv_eq, hfd2]
      simp [pi]
    · have hzero : pi (EuclideanSpace.single j 1) = 0 := by
        fin_cases i <;> fin_cases j <;> simp [pi] at hji ⊢
      have hev :
          (fun z ↦ fderiv ℝ (fun w : E2 ↦ h (w i)) z (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
            (fun _ : E2 ↦ (0 : ℝ)) := by
        filter_upwards [hderiv_ev] with z hz
        simp [hz, hzero]
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp [hji]
  rw [euclidLaplacian2D_eq_fderiv_sum hcomp, hdir 0, hdir 1]
  fin_cases i <;> simp

/-- Planar Euclidean Laplacian of a `C²` function depending only on the first coordinate `z 0`. -/
theorem euclidLaplacian2D_coord0 {h : ℝ → ℝ} {x : E2} (hh : ContDiffAt ℝ 2 h (x 0)) :
    euclidLaplacian2D (fun z : E2 ↦ h (z 0)) x = deriv (deriv h) (x 0) :=
  euclidLaplacian2D_coord 0 hh

/-- Planar Euclidean Laplacian of a `C²` function depending only on the second coordinate `z 1`. -/
theorem euclidLaplacian2D_coord1 {h : ℝ → ℝ} {x : E2} (hh : ContDiffAt ℝ 2 h (x 1)) :
    euclidLaplacian2D (fun z : E2 ↦ h (z 1)) x = deriv (deriv h) (x 1) :=
  euclidLaplacian2D_coord 1 hh

/-- Logarithmic Laplacian identity: for a `C²` function `f` positive at `x`,
`Δ (log f)(x) = (f(x) Δ f(x) - ((∂₀ f(x))² + (∂₁ f(x))²)) / f(x)²`. -/
theorem euclidLaplacian2D_log {f : E2 → ℝ} {x : E2} (hf : ContDiffAt ℝ 2 f x) (hfx : 0 < f x) :
    euclidLaplacian2D (fun z ↦ Real.log (f z)) x =
      (f x * euclidLaplacian2D f x -
        (fderiv ℝ f x e0 ^ 2 + fderiv ℝ f x e1 ^ 2)) / f x ^ 2 := by
  have hlog_cd : ContDiffAt ℝ 2 (fun z ↦ Real.log (f z)) x :=
    (Real.contDiffAt_log.mpr hfx.ne').comp x hf
  have hdiff_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z ∧ f z ≠ 0 := by
    have h1 := (hf.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
    have h2 : ∀ᶠ z in 𝓝 x, f z ≠ 0 := hf.continuousAt.eventually_ne hfx.ne'
    exact h1.and h2
  have hdir : ∀ v : E2,
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ Real.log (f w)) z v) x v =
        (f x * fderiv ℝ (fun z ↦ fderiv ℝ f z v) x v - fderiv ℝ f x v ^ 2) / f x ^ 2 := by
    intro v
    have hev : (fun z ↦ fderiv ℝ (fun w ↦ Real.log (f w)) z v) =ᶠ[𝓝 x]
        (fun z ↦ fderiv ℝ f z v * (f z)⁻¹) := by
      filter_upwards [hdiff_ev] with z ⟨hdz, hfz⟩
      have hcomp : HasFDerivAt (fun w ↦ Real.log (f w)) ((f z)⁻¹ • fderiv ℝ f z) z :=
        (Real.hasDerivAt_log hfz).comp_hasFDerivAt z hdz.hasFDerivAt
      rw [hcomp.fderiv]
      simp [mul_comm]
    rw [hev.fderiv_eq]
    have hnum : DifferentiableAt ℝ (fun z ↦ fderiv ℝ f z v) x := by
      have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
        (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp x hf1
    have hden : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
    have hinv : HasFDerivAt (fun z ↦ (f z)⁻¹) ((-(f x ^ 2)⁻¹) • fderiv ℝ f x) x :=
      (hasDerivAt_inv hfx.ne').comp_hasFDerivAt x hden.hasFDerivAt
    have hprod_fd : fderiv ℝ (fun z ↦ fderiv ℝ f z v * (f z)⁻¹) x =
        fderiv ℝ f x v • ((-(f x ^ 2)⁻¹) • fderiv ℝ f x) +
          (f x)⁻¹ • fderiv ℝ (fun z ↦ fderiv ℝ f z v) x :=
      (hnum.hasFDerivAt.mul hinv).fderiv
    rw [hprod_fd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hne : f x ≠ 0 := hfx.ne'
    field_simp [hne]
    ring
  rw [euclidLaplacian2D_eq_fderiv_sum hlog_cd, euclidLaplacian2D_eq_fderiv_sum hf,
    hdir e0, hdir e1]
  have hne : f x ≠ 0 := hfx.ne'
  field_simp [hne]
  ring

/-- The flat Euclidean metric restricted to an open set `U ⊆ ℝ²` has zero sectional curvature on
every linearly independent pair. -/
private theorem sectionalCurvature_euclideanMetricOnOpen_eq_zero (U : Opens E2) (x : U)
    (u v : TangentSpace I2 x) (huv : LinearIndependent ℝ ![u, v]) :
    (let _ : RiemannianBundle (fun y : U ↦ TangentSpace I2 y) :=
        ⟨(euclideanMetricOnOpen U).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I2 U).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I2) x u v) = 0 := by
  have hdim : Module.finrank ℝ (TangentSpace I2 x) = 2 := by
    rw [TauCeti.finrank_tangentSpace]
    simp
  have hK :
      (let _ : RiemannianBundle (fun y : U ↦ TangentSpace I2 y) :=
          ⟨(euclideanMetricOnOpen U).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I2 U).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I2) x u v) =
        (euclideanMetricOnOpen U).scalarCurvature x / 2 := by
    let _ : RiemannianBundle (fun y : U ↦ TangentSpace I2 y) :=
      ⟨(euclideanMetricOnOpen U).toRiemannianMetric⟩
    rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_def]
    let cov := CovariantDerivative.leviCivitaConnection I2 U
    exact (cov.hasSectionalCurvatureAt_scalarCurvature_div_two
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I2) hdim).sectionalCurvature_eq
      u v huv
  have hscal : (euclideanMetricOnOpen U).scalarCurvature x = 0 := by
    rw [euclideanMetricOnOpen_def,
      Bundle.ContMDiffRiemannianMetric.scalarCurvature_restrictOpenTangentSpace,
      Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection _
        (by rw [Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]; rfl),
      scalarCurvature_leviCivitaConnection_model_space]
  rw [hK, hscal, zero_div]

/-- The Laplace–Beltrami operator of `euclideanMetricOnOpen U` agrees with `euclidLaplacian2D`
for any function `φ : E2 → ℝ` that is `C²` at `x ∈ U`. -/
private theorem laplaceBeltrami_euclideanMetricOnOpen_eq (U : Opens E2) {φ : E2 → ℝ} {x : U}
    (hφ : ContDiffAt ℝ 2 φ x.val) :
    (let _ : RiemannianBundle (fun y : U ↦ TangentSpace I2 y) :=
        ⟨(euclideanMetricOnOpen U).toRiemannianMetric⟩;
      laplaceBeltrami I2 (fun y : U ↦ φ y.val) x) = euclidLaplacian2D φ x.val := by
  let gE := (riemannianMetricVectorSpace E2).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace I2 y) :=
    ⟨(euclideanMetricOnOpen U).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I2 ∞ E2 (fun y : U ↦ TangentSpace I2 y) :=
    Bundle.instIsContMDiffRiemannianBundle (euclideanMetricOnOpen U)
  let _ : IsContMDiffRiemannianBundle I2 1 E2 (fun y : U ↦ TangentSpace I2 y) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hlap :
      laplaceBeltrami I2 (φ ∘ (Subtype.val : U → E2)) x =
        (let _ : RiemannianBundle (fun y : E2 ↦ TangentSpace I2 y) := ⟨gE.toRiemannianMetric⟩;
          laplaceBeltrami I2 φ x.val) := by
    let _ : RiemannianBundle (fun y : E2 ↦ TangentSpace I2 y) := ⟨gE.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I2 ∞ E2 (fun y : E2 ↦ TangentSpace I2 y) :=
      Bundle.instIsContMDiffRiemannianBundle gE
    let _ : IsContMDiffRiemannianBundle I2 1 E2 (fun y : E2 ↦ TangentSpace I2 y) :=
      IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hι : IsLocalRiemannianIsometry I2 I2 (Subtype.val : U → E2) :=
      gE.isLocalRiemannianIsometry_restrictOpenTangentSpace U
    obtain ⟨e, he⟩ := hι.exists_linearIsometryEquiv_eq_mfderiv x
    let b := stdOrthonormalBasis ℝ (TangentSpace I2 x.val)
    rw [laplaceBeltrami_eq_sum_hessian I2 (φ ∘ (Subtype.val : U → E2)) x (b.map e.symm),
      laplaceBeltrami_eq_sum_hessian I2 φ x.val b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hι.hessian_comp hφ.contMDiffAt, OrthonormalBasis.map_apply, ← he, e.apply_symm_apply]
  have hgrad : DifferentiableAt ℝ (∇ φ) x.val :=
    (hφ.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hm := Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE
    (riemannianMetricVectorSpace E2) (le_top : (∞ : ℕ∞ω) ≤ ω)
  have hflat :
      (let _ : RiemannianBundle (fun y : E2 ↦ TangentSpace I2 y) := ⟨gE.toRiemannianMetric⟩;
        laplaceBeltrami I2 φ x.val) = Δ φ x.val := by
    let _ : RiemannianBundle (fun y : E2 ↦ TangentSpace I2 y) := ⟨gE.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I2 ∞ E2 (fun y : E2 ↦ TangentSpace I2 y) :=
      Bundle.instIsContMDiffRiemannianBundle gE
    let _ : IsContMDiffRiemannianBundle I2 1 E2 (fun y : E2 ↦ TangentSpace I2 y) :=
      IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    exact laplaceBeltrami_eq_laplacian_of_eq hm hgrad
  rw [show (fun y : U ↦ φ y.val) = φ ∘ (Subtype.val : U → E2) from rfl, hlap, hflat,
    ← euclidLaplacian2D_eq_laplacian]

/-- **Exact Gaussian curvature of a planar isothermal metric.**
For `g = f (du² + dv²)` on an open domain `U ⊆ EuclideanSpace ℝ (Fin 2)` and any linearly
independent tangent vectors `u, v` at `x : U`, the Levi-Civita sectional curvature equals
`-(2 * f x)⁻¹ * Δ (log f)(x)`. -/
theorem sectionalCurvature_isothermalMetric (U : Opens E2) (f : E2 → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hf_pos : ∀ x ∈ U, 0 < f x) (x : U) (u v : TangentSpace I2 x)
    (huv : LinearIndependent ℝ ![u, v]) :
    (let _ : RiemannianBundle (fun y : U ↦ TangentSpace I2 y) :=
        ⟨(isothermalMetric U f hf hf_pos).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I2 U).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I2) x u v) =
      -(2 * f x.val)⁻¹ * euclidLaplacian2D (fun z ↦ Real.log (f z)) x.val := by
  have hdim : Module.finrank ℝ E2 = 2 := by simp
  have hfφ : ∀ y : U, f y.val = Real.exp (2 * (2⁻¹ * Real.log (f y.val))) := fun y ↦ by
    rw [← mul_assoc, mul_inv_cancel₀ (two_ne_zero' ℝ), one_mul,
      Real.exp_log (hf_pos y.val y.property)]
  have hconf :=
    (euclideanMetricOnOpen U).sectionalCurvature_leviCivitaConnection_rescale_of_finrank_eq_two
      hdim (contMDiff_comp_subtype_val_of_contDiffOn hf)
      (fun y ↦ hf_pos y.val y.property) hfφ x u v huv
  rw [isothermalMetric_def, hconf, sectionalCurvature_euclideanMetricOnOpen_eq_zero U x u v huv,
    zero_sub]
  have hf2 : ContDiffAt ℝ 2 f x.val :=
    (hf.contDiffAt (U.isOpen.mem_nhds x.property)).of_le (by simp)
  have hlog2 : ContDiffAt ℝ 2 (fun z ↦ Real.log (f z)) x.val :=
    (Real.contDiffAt_log.mpr (hf_pos x.val x.property).ne').comp x.val hf2
  have hφ2 : ContDiffAt ℝ 2 (fun z ↦ (2 : ℝ)⁻¹ * Real.log (f z)) x.val :=
    contDiffAt_const.mul hlog2
  rw [laplaceBeltrami_euclideanMetricOnOpen_eq U hφ2]
  have hlap_smul : euclidLaplacian2D (fun z ↦ (2 : ℝ)⁻¹ * Real.log (f z)) x.val =
      (2 : ℝ)⁻¹ * euclidLaplacian2D (fun z ↦ Real.log (f z)) x.val := by
    rw [euclidLaplacian2D_eq_laplacian, euclidLaplacian2D_eq_laplacian]
    have hsm : (fun z ↦ (2 : ℝ)⁻¹ * Real.log (f z)) = (2 : ℝ)⁻¹ • (fun z ↦ Real.log (f z)) := rfl
    rw [hsm, InnerProductSpace.laplacian_smul (2 : ℝ)⁻¹ hlog2, smul_eq_mul]
  rw [hlap_smul]
  have hfx : f x.val ≠ 0 := (hf_pos x.val x.property).ne'
  field_simp [hfx]

/-- **Quotient form of the Gaussian curvature of a planar isothermal metric:**
`K(x) = -(f(x) Δ f(x) - ((∂₀ f(x))² + (∂₁ f(x))²)) / (2 f(x)³)`. -/
theorem sectionalCurvature_isothermalMetric_quotient (U : Opens E2) (f : E2 → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (hf_pos : ∀ x ∈ U, 0 < f x) (x : U) (u v : TangentSpace I2 x)
    (huv : LinearIndependent ℝ ![u, v]) :
    (let _ : RiemannianBundle (fun y : U ↦ TangentSpace I2 y) :=
        ⟨(isothermalMetric U f hf hf_pos).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I2 U).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I2) x u v) =
      -(f x.val * euclidLaplacian2D f x.val - (fderiv ℝ f x.val e0 ^ 2 + fderiv ℝ f x.val e1 ^ 2)) /
        (2 * f x.val ^ 3) := by
  have hf2 : ContDiffAt ℝ 2 f x.val :=
    (hf.contDiffAt (U.isOpen.mem_nhds x.property)).of_le (by simp)
  rw [sectionalCurvature_isothermalMetric U f hf hf_pos x u v huv,
    euclidLaplacian2D_log hf2 (hf_pos x.val x.property)]
  have hfx : f x.val ≠ 0 := (hf_pos x.val x.property).ne'
  field_simp [hfx]

/-- **Constant-scaling law for planar isothermal Gaussian curvature:** multiplying the conformal
factor `f` by a positive constant `c` divides the Gaussian curvature by `c`. -/
theorem sectionalCurvature_isothermalMetric_const_mul (U : Opens E2) (f : E2 → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (hf_pos : ∀ x ∈ U, 0 < f x) {c : ℝ} (hc : 0 < c)
    (hcf : ContDiffOn ℝ ∞ (fun z ↦ c * f z) U) (hcf_pos : ∀ x ∈ U, 0 < c * f x)
    (x : U) (u v : TangentSpace I2 x) (huv : LinearIndependent ℝ ![u, v]) :
    (let _ : RiemannianBundle (fun y : U ↦ TangentSpace I2 y) :=
        ⟨(isothermalMetric U (fun z ↦ c * f z) hcf hcf_pos).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I2 U).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I2) x u v) =
      c⁻¹ *
        (let _ : RiemannianBundle (fun y : U ↦ TangentSpace I2 y) :=
            ⟨(isothermalMetric U f hf hf_pos).toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I2 U).sectionalCurvature
            (CovariantDerivative.isMetricCompatible_leviCivitaConnection I2) x u v) := by
  rw [sectionalCurvature_isothermalMetric U (fun z ↦ c * f z) hcf hcf_pos x u v huv,
    sectionalCurvature_isothermalMetric U f hf hf_pos x u v huv]
  have hev : (fun z ↦ Real.log (c * f z)) =ᶠ[𝓝 x.val] (fun z ↦ Real.log c + Real.log (f z)) := by
    filter_upwards [U.isOpen.mem_nhds x.property] with z hz
    exact Real.log_mul hc.ne' (hf_pos z hz).ne'
  have hlog2 : ContDiffAt ℝ 2 (fun z ↦ Real.log (f z)) x.val :=
    (Real.contDiffAt_log.mpr (hf_pos x.val x.property).ne').comp x.val
      ((hf.contDiffAt (U.isOpen.mem_nhds x.property)).of_le (by simp))
  have hlap : euclidLaplacian2D (fun z ↦ Real.log (c * f z)) x.val =
      euclidLaplacian2D (fun z ↦ Real.log (f z)) x.val := by
    rw [euclidLaplacian2D_eq_laplacian, euclidLaplacian2D_eq_laplacian,
      (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
    have hadd : (fun z ↦ Real.log c + Real.log (f z)) =
        (fun _ : E2 ↦ Real.log c) + (fun z ↦ Real.log (f z)) := rfl
    rw [hadd, (contDiffAt_const (c := Real.log c)).laplacian_add hlog2,
      ← euclidLaplacian2D_eq_laplacian, euclidLaplacian2D_const, zero_add]
  rw [hlap]
  have hfx : f x.val ≠ 0 := (hf_pos x.val x.property).ne'
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hfx, hc0]

end Curvature

/-! ### Part 3: Eikonal Calibration, Gradient-Flow Minimization, and Geodesic ODE -/

section EikonalCalibration

/-- A function `S : EuclideanSpace ℝ (Fin 2) → ℝ` solves the **isothermal eikonal equation** for
the conformal factor `f` on `U` if `S` is `C¹` on `U` and `(∂₀ S)² + (∂₁ S)² = f` throughout `U`. -/
def IsIsothermalEikonal (U : Set E2) (f S : E2 → ℝ) : Prop :=
  ContDiffOn ℝ 1 S U ∧ ∀ x ∈ U, fderiv ℝ S x e0 ^ 2 + fderiv ℝ S x e1 ^ 2 = f x

/-- Unfolding identity for `IsIsothermalEikonal`. -/
theorem isIsothermalEikonal_def (U : Set E2) (f S : E2 → ℝ) :
    IsIsothermalEikonal U f S ↔
      ContDiffOn ℝ 1 S U ∧ ∀ x ∈ U, fderiv ℝ S x e0 ^ 2 + fderiv ℝ S x e1 ^ 2 = f x := by
  rfl

/-- Characterization of `IsIsothermalEikonal`. -/
@[grind =]
theorem isIsothermalEikonal_iff {U : Set E2} {f S : E2 → ℝ} :
    IsIsothermalEikonal U f S ↔
      ContDiffOn ℝ 1 S U ∧ ∀ x ∈ U, fderiv ℝ S x e0 ^ 2 + fderiv ℝ S x e1 ^ 2 = f x := by
  rfl

/-- Pointwise Cauchy–Schwarz calibration inequality for an isothermal eikonal function:
`|DS_x(v)| ≤ √(f x) * ‖v‖`. -/
theorem abs_fderiv_le_sqrt_mul_norm_of_isIsothermalEikonal {U : Set E2} {f S : E2 → ℝ}
    (hS : IsIsothermalEikonal U f S) {x : E2} (hx : x ∈ U) (v : E2) :
    |fderiv ℝ S x v| ≤ Real.sqrt (f x) * ‖v‖ := by
  have heik := hS.2 x hx
  have hf_nn : 0 ≤ f x := by nlinarith [sq_nonneg (fderiv ℝ S x e0), sq_nonneg (fderiv ℝ S x e1)]
  have hval : fderiv ℝ S x v = fderiv ℝ S x e0 * v 0 + fderiv ℝ S x e1 * v 1 := by
    conv_lhs => rw [euclid2_eq_coord_sum v]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hsq : (fderiv ℝ S x v) ^ 2 ≤ (Real.sqrt (f x) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hf_nn, euclid2_norm_sq, hval, ← heik]
    nlinarith [sq_nonneg (fderiv ℝ S x e0 * v 1 - fderiv ℝ S x e1 * v 0)]
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- **Eikonal Cauchy–Schwarz calibration bound (Euclidean integral form).**
For an open domain `U ⊆ ℝ²`, continuous `f` on `U`, an isothermal eikonal solution `S` on `U`,
and any `C¹` curve `γ` staying in `U` on `[a, b]` (`a ≤ b`),
`|S (γ b) - S (γ a)| ≤ ∫ t in a..b, √(f (γ t)) * ‖γ'(t)‖`. -/
theorem abs_sub_le_isothermalLength_of_isIsothermalEikonal {U : Set E2} (hU : IsOpen U)
    {f S : E2 → ℝ} (hf : ContinuousOn f U) (hS : IsIsothermalEikonal U f S)
    {γ : ℝ → E2} {a b : ℝ} (hab : a ≤ b) (hγ_mem : MapsTo γ (Icc a b) U)
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    |S (γ b) - S (γ a)| ≤ ∫ t in a..b, Real.sqrt (f (γ t)) * ‖deriv γ t‖ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hcont_Sγ : ContinuousOn (S ∘ γ) (Icc a b) :=
    hS.1.continuousOn.comp hγ.continuousOn hγ_mem
  have hderiv_Sγ : ∀ t ∈ Ioo a b, HasDerivAt (S ∘ γ) (fderiv ℝ S (γ t) (deriv γ t)) t := by
    intro t ht
    have ht_mem : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hγd : HasDerivAt γ (deriv γ t) t :=
      ((hγ.contDiffAt ht_mem).differentiableAt one_ne_zero).hasDerivAt
    have hSd : HasFDerivAt S (fderiv ℝ S (γ t)) (γ t) :=
      ((hS.1.contDiffAt (hU.mem_nhds (hγ_mem (Ioo_subset_Icc_self ht)))).differentiableAt
        one_ne_zero).hasFDerivAt
    exact hSd.comp_hasDerivAt t hγd
  have hcont_dγ : ContinuousOn (derivWithin γ (Icc a b)) (Icc a b) := by
    have hfd : ContinuousOn (fderivWithin ℝ γ (Icc a b)) (Icc a b) :=
      hγ.continuousOn_fderivWithin (uniqueDiffOn_Icc hlt) le_rfl
    have heq : EqOn (derivWithin γ (Icc a b))
        (fun t ↦ fderivWithin ℝ γ (Icc a b) t 1) (Icc a b) := fun t _ ↦ rfl
    exact ((ContinuousLinearMap.apply ℝ E2 (1 : ℝ)).continuous.comp_continuousOn hfd).congr heq
  have hcont_dS : ContinuousOn (fderiv ℝ S) U := hS.1.continuousOn_fderiv_of_isOpen hU le_rfl
  have hcont_lhs : ContinuousOn (fun t ↦ fderiv ℝ S (γ t) (derivWithin γ (Icc a b) t)) (Icc a b) :=
    (hcont_dS.comp hγ.continuousOn hγ_mem).clm_apply hcont_dγ
  have hint_lhs : IntervalIntegrable (fun t ↦ fderiv ℝ S (γ t) (deriv γ t)) volume a b := by
    refine (hcont_lhs.intervalIntegrable_of_Icc hlt.le).congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le hlt.le] at ht
    dsimp only
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hcont_rhs :
      ContinuousOn (fun t ↦ Real.sqrt (f (γ t)) * ‖derivWithin γ (Icc a b) t‖) (Icc a b) :=
    (Real.continuous_sqrt.comp_continuousOn (hf.comp hγ.continuousOn hγ_mem)).mul hcont_dγ.norm
  have hint_rhs : IntervalIntegrable (fun t ↦ Real.sqrt (f (γ t)) * ‖deriv γ t‖) volume a b := by
    refine (hcont_rhs.intervalIntegrable_of_Icc hlt.le).congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le hlt.le] at ht
    dsimp only
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hcont_Sγ hderiv_Sγ
    hint_lhs
  calc |S (γ b) - S (γ a)|
      = |∫ t in a..b, fderiv ℝ S (γ t) (deriv γ t)| := by
        change |(S ∘ γ) b - (S ∘ γ) a| = _
        rw [← hftc]
    _ ≤ ∫ t in a..b, |fderiv ℝ S (γ t) (deriv γ t)| :=
        intervalIntegral.abs_integral_le_integral_abs hlt.le
    _ ≤ ∫ t in a..b, Real.sqrt (f (γ t)) * ‖deriv γ t‖ := by
        refine intervalIntegral.integral_mono_on hlt.le hint_lhs.abs hint_rhs fun t ht ↦ ?_
        exact abs_fderiv_le_sqrt_mul_norm_of_isIsothermalEikonal hS (hγ_mem ht) (deriv γ t)

/-- Speed of a curve in `WithMetric (isothermalMetric U f hf hf_pos)` equals
`√(f(γ(t))) * ‖(γ_eucl)'(t)‖` at every differentiability point. -/
private theorem norm_curveVelocity_isothermal {U : Opens E2} {f : E2 → ℝ}
    {hf : ContDiffOn ℝ ∞ f U} {hf_pos : ∀ x ∈ U, 0 < f x}
    {γ : ℝ → WithMetric (isothermalMetric U f hf hf_pos)} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I2 γ t) :
    ‖curveVelocity I2 γ t‖ =
      Real.sqrt (f (γ t).ofWithMetric.val) * ‖deriv (fun r ↦ (γ r).ofWithMetric.val) t‖ := by
  rw [isothermalMetric_norm]
  congr 1
  have h1 : mfderiv I2 I2 WithMetric.ofWithMetric (γ t) (curveVelocity I2 γ t) =
      curveVelocity I2 (WithMetric.ofWithMetric ∘ γ) t := by
    rw [curveVelocity_apply, curveVelocity_apply]
    have hc := mfderiv_comp t (WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt hγ
    exact (DFunLike.congr_fun hc (1 : ℝ)).symm
  rw [h1]
  have h2 : mfderiv I2 I2 (Subtype.val : U → E2) (γ t).ofWithMetric
      (curveVelocity I2 (WithMetric.ofWithMetric ∘ γ) t) =
      curveVelocity I2 (fun r ↦ (γ r).ofWithMetric.val) t := by
    rw [curveVelocity_apply, curveVelocity_apply]
    have hsub_mdiff : MDifferentiableAt I2 I2 (Subtype.val : U → E2) (γ t).ofWithMetric :=
      (contMDiff_subtypeVal (n := (∞ : ℕ∞ω)) (U := U)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp t hsub_mdiff
      ((WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt.comp t hγ)
    exact (DFunLike.congr_fun hc (1 : ℝ)).symm
  have h3 : tangentSpaceCastModel I2 (γ t).ofWithMetric
      (curveVelocity I2 (WithMetric.ofWithMetric ∘ γ) t) =
      curveVelocity I2 (fun r ↦ (γ r).ofWithMetric.val) t := by
    have hval := mfderiv_subtype_val (I := I2) (γ t).ofWithMetric
    have hcongr := DFunLike.congr_fun hval (curveVelocity I2 (WithMetric.ofWithMetric ∘ γ) t)
    rw [h2, ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply] at hcongr
    exact hcongr.symm
  rw [h3, curveVelocity_eq_deriv]

/-- The `Manifold.pathELength` of a `C¹` curve in `WithMetric (isothermalMetric U f hf hf_pos)`
equals `ENNReal.ofReal` of the Euclidean isothermal length integral. -/
theorem pathELength_eq_ofReal_integral_isothermal {U : Opens E2} {f : E2 → ℝ}
    {hf : ContDiffOn ℝ ∞ f U} {hf_pos : ∀ x ∈ U, 0 < f x}
    {γ : ℝ → WithMetric (isothermalMetric U f hf hf_pos)} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I2 1 γ (Icc a b)) :
    Manifold.pathELength I2 γ a b =
      ENNReal.ofReal
        (∫ t in a..b, Real.sqrt (f (γ t).ofWithMetric.val) *
          ‖deriv (fun r ↦ (γ r).ofWithMetric.val) t‖) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  rw [hγ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin Subset.rfl]
  congr 1
  rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hmem : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  rw [curveVelocityWithin_of_mem_nhds hmem]
  exact norm_curveVelocity_isothermal ((hγ.contMDiffAt hmem).mdifferentiableAt one_ne_zero)

/-- Eikonal calibration lower bound on `Manifold.pathELength` for any `C¹` curve in
`WithMetric (isothermalMetric U f hf hf_pos)`. -/
theorem ofReal_abs_sub_le_pathELength_isothermal {U : Opens E2} {f S : E2 → ℝ}
    {hf : ContDiffOn ℝ ∞ f U} {hf_pos : ∀ x ∈ U, 0 < f x}
    (hS : IsIsothermalEikonal (U : Set E2) f S)
    {γ : ℝ → WithMetric (isothermalMetric U f hf hf_pos)} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I2 1 γ (Icc a b)) :
    ENNReal.ofReal |S (γ b).ofWithMetric.val - S (γ a).ofWithMetric.val| ≤
      Manifold.pathELength I2 γ a b := by
  rw [pathELength_eq_ofReal_integral_isothermal hab hγ]
  refine ENNReal.ofReal_le_ofReal ?_
  have hγ_eucl : ContDiffOn ℝ 1 (fun t ↦ (γ t).ofWithMetric.val) (Icc a b) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiff_subtypeVal (U := U)).comp_contMDiffOn
      (WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγ)
  exact abs_sub_le_isothermalLength_of_isIsothermalEikonal U.isOpen hf.continuousOn hS hab
    (fun t _ ↦ (γ t).ofWithMetric.property) hγ_eucl

/-- Eikonal calibration lower bound on `Manifold.pathELength` for any piecewise `C¹` curve in
`WithMetric (isothermalMetric U f hf hf_pos)`. -/
theorem ofReal_abs_sub_le_pathELength_isothermal_piecewise {U : Opens E2} {f S : E2 → ℝ}
    {hf : ContDiffOn ℝ ∞ f U} {hf_pos : ∀ x ∈ U, 0 < f x}
    (hS : IsIsothermalEikonal (U : Set E2) f S)
    {γ : ℝ → WithMetric (isothermalMetric U f hf hf_pos)} {a b : ℝ}
    (hγ : IsPiecewiseContMDiffOn I2 1 γ a b) :
    ENNReal.ofReal |S (γ b).ofWithMetric.val - S (γ a).ofWithMetric.val| ≤
      Manifold.pathELength I2 γ a b := by
  refine hγ.induction_on (fun u v huv hpiece ↦
      ofReal_abs_sub_le_pathELength_isothermal hS huv.le hpiece)
    (fun u v w huv hvw h1 h2 ↦ ?_)
  have htri : |S (γ w).ofWithMetric.val - S (γ u).ofWithMetric.val| ≤
      |S (γ v).ofWithMetric.val - S (γ u).ofWithMetric.val| +
        |S (γ w).ofWithMetric.val - S (γ v).ofWithMetric.val| := by
    have : S (γ w).ofWithMetric.val - S (γ u).ofWithMetric.val =
        (S (γ v).ofWithMetric.val - S (γ u).ofWithMetric.val) +
          (S (γ w).ofWithMetric.val - S (γ v).ofWithMetric.val) := by ring
    rw [this]
    exact abs_add_le _ _
  calc ENNReal.ofReal |S (γ w).ofWithMetric.val - S (γ u).ofWithMetric.val|
      ≤ ENNReal.ofReal (|S (γ v).ofWithMetric.val - S (γ u).ofWithMetric.val| +
          |S (γ w).ofWithMetric.val - S (γ v).ofWithMetric.val|) :=
        ENNReal.ofReal_le_ofReal htri
    _ = ENNReal.ofReal |S (γ v).ofWithMetric.val - S (γ u).ofWithMetric.val| +
          ENNReal.ofReal |S (γ w).ofWithMetric.val - S (γ v).ofWithMetric.val| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ Manifold.pathELength I2 γ u v + Manifold.pathELength I2 γ v w := add_le_add h1 h2
    _ = Manifold.pathELength I2 γ u w := Manifold.pathELength_add huv.le hvw.le

/-- **Eikonal calibration bound on the Riemannian distance:**
for any isothermal eikonal solution `S` on `U` and any two points `x, y` of
`WithMetric (isothermalMetric U f hf hf_pos)`,
`ENNReal.ofReal |S y - S x| ≤ riemannianEDist x y`. -/
theorem ofReal_abs_sub_le_riemannianEDist_isothermal {U : Opens E2} {f S : E2 → ℝ}
    {hf : ContDiffOn ℝ ∞ f U} {hf_pos : ∀ x ∈ U, 0 < f x}
    (hS : IsIsothermalEikonal (U : Set E2) f S)
    (x y : WithMetric (isothermalMetric U f hf hf_pos)) :
    ENNReal.ofReal |S y.ofWithMetric.val - S x.ofWithMetric.val| ≤
      Manifold.riemannianEDist I2 x y := by
  refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
  rw [← h0, ← h1]
  exact ofReal_abs_sub_le_pathELength_isothermal hS zero_le_one hγ

/-- A curve `γ : ℝ → EuclideanSpace ℝ (Fin 2)` is an **isothermal gradient-flow curve** of `S`
with respect to conformal factor `f` on `s ⊆ ℝ` if `γ'(t) = f(γ(t))⁻¹ • ∇S(γ(t))` for all
`t ∈ s`. -/
def IsIsothermalGradientCurve (f S : E2 → ℝ) (γ : ℝ → E2) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt γ
    ((f (γ t))⁻¹ • (fderiv ℝ S (γ t) e0 • e0 + fderiv ℝ S (γ t) e1 • e1)) t

/-- Unfolding identity for `IsIsothermalGradientCurve`. -/
theorem isIsothermalGradientCurve_def (f S : E2 → ℝ) (γ : ℝ → E2) (s : Set ℝ) :
    IsIsothermalGradientCurve f S γ s ↔
      ∀ t ∈ s, HasDerivAt γ
        ((f (γ t))⁻¹ • (fderiv ℝ S (γ t) e0 • e0 + fderiv ℝ S (γ t) e1 • e1)) t := by
  rfl

/-- Characterization of `IsIsothermalGradientCurve`. -/
@[grind =]
theorem isIsothermalGradientCurve_iff {f S : E2 → ℝ} {γ : ℝ → E2} {s : Set ℝ} :
    IsIsothermalGradientCurve f S γ s ↔
      ∀ t ∈ s, HasDerivAt γ
        ((f (γ t))⁻¹ • (fderiv ℝ S (γ t) e0 • e0 + fderiv ℝ S (γ t) e1 • e1)) t := by
  rfl

/-- Every integral curve of the isothermal gradient flow of an eikonal solution `S` has exact unit
Riemannian speed `√(f (γ t)) * ‖γ'(t)‖ = 1` at every point of `s`. -/
theorem isothermalSpeed_eq_one_of_isIsothermalGradientCurve {U : Set E2} {f S : E2 → ℝ}
    (hf_pos : ∀ x ∈ U, 0 < f x) (hS : IsIsothermalEikonal U f S)
    {γ : ℝ → E2} {s : Set ℝ} (hγ_mem : MapsTo γ s U)
    (hγ : IsIsothermalGradientCurve f S γ s) {t : ℝ} (ht : t ∈ s) :
    Real.sqrt (f (γ t)) * ‖deriv γ t‖ = 1 := by
  have hd := hγ t ht
  have hfpos : 0 < f (γ t) := hf_pos (γ t) (hγ_mem ht)
  have hv_sq : ‖fderiv ℝ S (γ t) e0 • e0 + fderiv ℝ S (γ t) e1 • e1‖ ^ 2 = f (γ t) := by
    rw [euclid2_norm_sq]
    simp [hS.2 (γ t) (hγ_mem ht)]
  have hv_norm : ‖fderiv ℝ S (γ t) e0 • e0 + fderiv ℝ S (γ t) e1 • e1‖ = Real.sqrt (f (γ t)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hv_sq]
  rw [hd.deriv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfpos), hv_norm]
  have hsq : Real.sqrt (f (γ t)) * Real.sqrt (f (γ t)) = f (γ t) := Real.mul_self_sqrt hfpos.le
  calc Real.sqrt (f (γ t)) * ((f (γ t))⁻¹ * Real.sqrt (f (γ t)))
      = (f (γ t))⁻¹ * (Real.sqrt (f (γ t)) * Real.sqrt (f (γ t))) := by ring
    _ = (f (γ t))⁻¹ * f (γ t) := by rw [hsq]
    _ = 1 := inv_mul_cancel₀ hfpos.ne'

/-- Along an eikonal isothermal gradient-flow curve on `[a, b]` (`a ≤ b`),
`S (γ b) - S (γ a) = b - a`. -/
theorem sub_eq_of_isIsothermalGradientCurve {U : Set E2} (hU : IsOpen U) {f S : E2 → ℝ}
    (hf_pos : ∀ x ∈ U, 0 < f x) (hS : IsIsothermalEikonal U f S)
    {γ : ℝ → E2} {a b : ℝ} (hab : a ≤ b) (hγ_mem : MapsTo γ (Icc a b) U)
    (hγ : IsIsothermalGradientCurve f S γ (Icc a b)) :
    S (γ b) - S (γ a) = b - a := by
  have hderiv : ∀ t ∈ Icc a b, HasDerivAt (S ∘ γ) 1 t := by
    intro t ht
    have hSd : HasFDerivAt S (fderiv ℝ S (γ t)) (γ t) :=
      ((hS.1.contDiffAt (hU.mem_nhds (hγ_mem ht))).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := hSd.comp_hasDerivAt t (hγ t ht)
    have heval : fderiv ℝ S (γ t)
        ((f (γ t))⁻¹ • (fderiv ℝ S (γ t) e0 • e0 + fderiv ℝ S (γ t) e1 • e1)) = 1 := by
      simp only [map_smul, map_add, smul_eq_mul]
      have heik := hS.2 (γ t) (hγ_mem ht)
      have hne := (hf_pos (γ t) (hγ_mem ht)).ne'
      calc (f (γ t))⁻¹ * (fderiv ℝ S (γ t) e0 * fderiv ℝ S (γ t) e0 +
              fderiv ℝ S (γ t) e1 * fderiv ℝ S (γ t) e1)
          = (f (γ t))⁻¹ * (fderiv ℝ S (γ t) e0 ^ 2 + fderiv ℝ S (γ t) e1 ^ 2) := by ring
        _ = (f (γ t))⁻¹ * f (γ t) := by rw [heik]
        _ = 1 := inv_mul_cancel₀ hne
    rwa [heval] at hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hderiv t (by rwa [uIcc_of_le hab] at ht)) intervalIntegrable_const
  simpa only [Function.comp_apply, intervalIntegral.integral_const, smul_eq_mul, mul_one] using
    hftc.symm

/-- Along an eikonal isothermal gradient-flow curve on `[a, b]` (`a ≤ b`), the Euclidean isothermal
length integral equals `b - a`. -/
theorem isothermalLength_eq_of_isIsothermalGradientCurve {U : Set E2} {f S : E2 → ℝ}
    (hf_pos : ∀ x ∈ U, 0 < f x) (hS : IsIsothermalEikonal U f S)
    {γ : ℝ → E2} {a b : ℝ} (hab : a ≤ b) (hγ_mem : MapsTo γ (Icc a b) U)
    (hγ : IsIsothermalGradientCurve f S γ (Icc a b)) :
    ∫ t in a..b, Real.sqrt (f (γ t)) * ‖deriv γ t‖ = b - a := by
  have hcongr : EqOn (fun t ↦ Real.sqrt (f (γ t)) * ‖deriv γ t‖) (fun _ ↦ (1 : ℝ)) (uIcc a b) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact isothermalSpeed_eq_one_of_isIsothermalGradientCurve hf_pos hS hγ_mem hγ ht
  rw [intervalIntegral.integral_congr hcongr]
  simp

/-- Automatic `C¹` manifold regularity of a curve in `WithMetric (isothermalMetric ...)` solving
the isothermal gradient-flow ODE on `[a, b]` (`a < b`). -/
private theorem contMDiffOn_withMetric_of_isIsothermalGradientCurve {U : Opens E2} {f S : E2 → ℝ}
    {hf : ContDiffOn ℝ ∞ f U} {hf_pos : ∀ x ∈ U, 0 < f x}
    (hS : IsIsothermalEikonal (U : Set E2) f S)
    {γ : ℝ → WithMetric (isothermalMetric U f hf hf_pos)} {a b : ℝ} (hab : a < b)
    (hγ : IsIsothermalGradientCurve f S (fun t ↦ (γ t).ofWithMetric.val) (Icc a b)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I2 1 γ (Icc a b) := by
  let γ0 : ℝ → E2 := fun t ↦ (γ t).ofWithMetric.val
  have hcont_γ : ContinuousOn γ0 (Icc a b) := fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt
  have hcont_dS : ContinuousOn (fderiv ℝ S) U := hS.1.continuousOn_fderiv_of_isOpen U.isOpen le_rfl
  let V : E2 → E2 := fun z ↦ (f z)⁻¹ • (fderiv ℝ S z e0 • e0 + fderiv ℝ S z e1 • e1)
  have hcont_V : ContinuousOn V U := by
    have h0 : ContinuousOn (fun z ↦ fderiv ℝ S z e0) U :=
      (ContinuousLinearMap.apply ℝ ℝ e0).continuous.comp_continuousOn hcont_dS
    have h1 : ContinuousOn (fun z ↦ fderiv ℝ S z e1) U :=
      (ContinuousLinearMap.apply ℝ ℝ e1).continuous.comp_continuousOn hcont_dS
    exact (hf.continuousOn.inv₀ fun z hz ↦ (hf_pos z hz).ne').smul
      ((h0.smul continuousOn_const).add (h1.smul continuousOn_const))
  have hγ_c1_eucl : ContDiffOn ℝ 1 γ0 (Icc a b) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun t ht ↦ (hγ t ht).differentiableAt.differentiableWithinAt, ?_⟩
    have heq : EqOn (derivWithin γ0 (Icc a b)) (V ∘ γ0) (Icc a b) := fun t ht ↦
      ((hγ t ht).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab t ht)
    exact (hcont_V.comp hcont_γ (fun t _ ↦ (γ t).ofWithMetric.property)).congr heq
  have hsub : ContMDiffOn 𝓘(ℝ, ℝ) I2 1 (fun t ↦ (γ t).ofWithMetric) (Icc a b) := fun t ht ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).mp
      ((contMDiffOn_iff_contDiffOn.mpr hγ_c1_eucl) t ht)
  exact WithMetric.contMDiff_toWithMetric.comp_contMDiffOn hsub

/-- **Length minimization for eikonal gradient-flow curves:**
on `WithMetric (isothermalMetric U f hf hf_pos)`, any isothermal gradient-flow curve of an eikonal
solution `S` on `[a, b]` (`a < b`) is an `IsLengthMinimizer` among all piecewise `C¹`
fixed-endpoint competitors. -/
theorem isLengthMinimizer_of_isIsothermalGradientCurve {U : Opens E2} {f S : E2 → ℝ}
    {hf : ContDiffOn ℝ ∞ f U} {hf_pos : ∀ x ∈ U, 0 < f x}
    (hS : IsIsothermalEikonal (U : Set E2) f S)
    {γ : ℝ → WithMetric (isothermalMetric U f hf hf_pos)} {a b : ℝ} (hab : a < b)
    (hγ : IsIsothermalGradientCurve f S (fun t ↦ (γ t).ofWithMetric.val) (Icc a b)) :
    IsLengthMinimizer I2 γ a b := by
  have hγ_c1 := contMDiffOn_withMetric_of_isIsothermalGradientCurve hS hab hγ
  have hlen : Manifold.pathELength I2 γ a b = ENNReal.ofReal (b - a) := by
    rw [pathELength_eq_ofReal_integral_isothermal hab.le hγ_c1,
      isothermalLength_eq_of_isIsothermalGradientCurve hf_pos hS hab.le
        (fun t _ ↦ (γ t).ofWithMetric.property) hγ]
  have hSsub : S (γ b).ofWithMetric.val - S (γ a).ofWithMetric.val = b - a :=
    sub_eq_of_isIsothermalGradientCurve U.isOpen hf_pos hS hab.le
      (fun t _ ↦ (γ t).ofWithMetric.property) hγ
  refine ⟨.of_contMDiffOn hab hγ_c1, fun σ hσ hσa hσb ↦ ?_⟩
  rw [hlen, ← abs_of_nonneg (sub_nonneg.mpr hab.le), ← hSsub, ← hσa, ← hσb]
  exact ofReal_abs_sub_le_pathELength_isothermal_piecewise hS hσ

/-- **Exact Riemannian distance realized by an eikonal gradient-flow curve:**
if `γ` is an isothermal gradient-flow curve of an eikonal solution `S` staying in `U` on `[a, b]`
(`a ≤ b`), then the Riemannian extended distance between its endpoints in
`WithMetric (isothermalMetric U f hf hf_pos)` equals `ENNReal.ofReal (b - a)`. -/
theorem riemannianEDist_eq_of_isIsothermalGradientCurve {U : Opens E2} {f S : E2 → ℝ}
    {hf : ContDiffOn ℝ ∞ f U} {hf_pos : ∀ x ∈ U, 0 < f x}
    (hS : IsIsothermalEikonal (U : Set E2) f S)
    {γ : ℝ → WithMetric (isothermalMetric U f hf hf_pos)} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsIsothermalGradientCurve f S (fun t ↦ (γ t).ofWithMetric.val) (Icc a b)) :
    Manifold.riemannianEDist I2 (γ a) (γ b) = ENNReal.ofReal (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [Manifold.riemannianEDist_self]
  have hγ_c1 := contMDiffOn_withMetric_of_isIsothermalGradientCurve hS hlt hγ
  have hle : Manifold.riemannianEDist I2 (γ a) (γ b) ≤ ENNReal.ofReal (b - a) := by
    calc Manifold.riemannianEDist I2 (γ a) (γ b)
        ≤ Manifold.pathELength I2 γ a b :=
          Manifold.riemannianEDist_le_pathELength hγ_c1 rfl rfl hlt.le
      _ = ENNReal.ofReal (b - a) := by
          rw [pathELength_eq_ofReal_integral_isothermal hlt.le hγ_c1,
            isothermalLength_eq_of_isIsothermalGradientCurve hf_pos hS hlt.le
              (fun t _ ↦ (γ t).ofWithMetric.property) hγ]
  have hge : ENNReal.ofReal (b - a) ≤ Manifold.riemannianEDist I2 (γ a) (γ b) := by
    have hSsub : S (γ b).ofWithMetric.val - S (γ a).ofWithMetric.val = b - a :=
      sub_eq_of_isIsothermalGradientCurve U.isOpen hf_pos hS hlt.le
        (fun t _ ↦ (γ t).ofWithMetric.property) hγ
    rw [← abs_of_nonneg (sub_nonneg.mpr hlt.le), ← hSsub]
    exact ofReal_abs_sub_le_riemannianEDist_isothermal hS (γ a) (γ b)
  exact le_antisymm hle hge

/-- **Eikonal gradient-flow geodesic theorem:** if `f` is `C¹` and positive on open `U ⊆ ℝ²`,
`S` is `C²` on `U` satisfying `IsIsothermalEikonal U f S`, and `γ` is an
`IsIsothermalGradientCurve` staying in `U` on an open set `s ⊆ ℝ`, then `γ` satisfies the planar
isothermal geodesic ODE
`(2 * f (γ t)) • γ''(t) + (2 * ⟪∇f (γ t), γ'(t)⟫) • γ'(t) - ‖γ'(t)‖² • ∇f (γ t) = 0`
at every `t ∈ s`. -/
theorem isothermalGeodesicODE_of_isIsothermalGradientCurve {U : Set E2} (hU : IsOpen U)
    {f S : E2 → ℝ} (hf : ContDiffOn ℝ 1 f U) (hf_pos : ∀ x ∈ U, 0 < f x)
    (hS2 : ContDiffOn ℝ 2 S U) (hS : IsIsothermalEikonal U f S)
    {γ : ℝ → E2} {s : Set ℝ} (hs : IsOpen s) (hγ_mem : MapsTo γ s U)
    (hγ : IsIsothermalGradientCurve f S γ s) {t : ℝ} (ht : t ∈ s) :
    (2 * f (γ t)) • deriv (deriv γ) t +
      (2 * inner ℝ (gradient f (γ t)) (deriv γ t)) • deriv γ t -
      ‖deriv γ t‖ ^ 2 • gradient f (γ t) = 0 := by
  have hxU : γ t ∈ U := hγ_mem ht
  have hfpos : 0 < f (γ t) := hf_pos (γ t) hxU
  have hγt := hγ t ht
  have hS_cd2 : ContDiffAt ℝ 2 S (γ t) := hS2.contDiffAt (hU.mem_nhds hxU)
  have hf_cd1 : ContDiffAt ℝ 1 f (γ t) := hf.contDiffAt (hU.mem_nhds hxU)
  have hfdS_diff : DifferentiableAt ℝ (fderiv ℝ S) (γ t) :=
    (hS_cd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  -- Step 1: Differentiate `(∂₀ S)² + (∂₁ S)² = f` at `γ t` using Hessian symmetry.
  have heik_ev : (fun z ↦ fderiv ℝ S z e0 ^ 2 + fderiv ℝ S z e1 ^ 2) =ᶠ[𝓝 (γ t)] f := by
    filter_upwards [hU.mem_nhds hxU] with z hz
    exact hS.2 z hz
  have hpart_diff : ∀ v : E2, DifferentiableAt ℝ (fun z ↦ fderiv ℝ S z v) (γ t) := fun v ↦
    (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp (γ t) hfdS_diff
  have hpart_fderiv : ∀ v w : E2,
      fderiv ℝ (fun z ↦ fderiv ℝ S z v) (γ t) w = fderiv ℝ (fderiv ℝ S) (γ t) w v := fun v w ↦ by
    have hcomp : HasFDerivAt (fun z ↦ fderiv ℝ S z v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ S) (γ t))) (γ t) :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (γ t) hfdS_diff.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  have hsymm : ∀ u w : E2, fderiv ℝ (fderiv ℝ S) (γ t) u w = fderiv ℝ (fderiv ℝ S) (γ t) w u :=
    fun u w ↦ hS_cd2.isSymmSndFDerivAt (by simp) u w
  have heik_df : ∀ w : E2,
      2 * (fderiv ℝ S (γ t) e0 * fderiv ℝ (fderiv ℝ S) (γ t) e0 w +
          fderiv ℝ S (γ t) e1 * fderiv ℝ (fderiv ℝ S) (γ t) e1 w) = fderiv ℝ f (γ t) w := by
    intro w
    have h0 := ((hpart_diff e0).hasFDerivAt.mul (hpart_diff e0).hasFDerivAt).add
      ((hpart_diff e1).hasFDerivAt.mul (hpart_diff e1).hasFDerivAt)
    have hsq_eq : (fun z ↦ fderiv ℝ S z e0 * fderiv ℝ S z e0 + fderiv ℝ S z e1 * fderiv ℝ S z e1)
        =ᶠ[𝓝 (γ t)] f := by
      filter_upwards [heik_ev] with z hz
      simpa only [sq] using hz
    have hfd_eq := hsq_eq.fderiv_eq (𝕜 := ℝ)
    have hcongr := DFunLike.congr_fun (h0.fderiv.symm.trans hfd_eq) w
    simp only [add_apply, smul_apply, smul_eq_mul, hpart_fderiv, hsymm w] at hcongr
    linarith
  -- Step 2: Differentiate `r ↦ f (γ r) • deriv γ r = ∇S (γ r)` at `t`.
  have hprod_ev : (fun r ↦ f (γ r) • deriv γ r) =ᶠ[𝓝 t]
      (fun r ↦ fderiv ℝ S (γ r) e0 • e0 + fderiv ℝ S (γ r) e1 • e1) := by
    filter_upwards [hs.mem_nhds ht] with r hr
    rw [(hγ r hr).deriv, smul_smul, mul_inv_cancel₀ (hf_pos (γ r) (hγ_mem hr)).ne', one_smul]
  have hRHS_deriv : HasDerivAt
      (fun r ↦ fderiv ℝ S (γ r) e0 • e0 + fderiv ℝ S (γ r) e1 • e1)
      ((fderiv ℝ (fderiv ℝ S) (γ t) (deriv γ t) e0) • e0 +
        (fderiv ℝ (fderiv ℝ S) (γ t) (deriv γ t) e1) • e1) t := by
    have hd0 : HasDerivAt (fun r ↦ fderiv ℝ S (γ r) e0)
        (fderiv ℝ (fderiv ℝ S) (γ t) (deriv γ t) e0) t := by
      have h := (hpart_diff e0).hasFDerivAt.comp_hasDerivAt t hγt.differentiableAt.hasDerivAt
      rwa [hpart_fderiv] at h
    have hd1 : HasDerivAt (fun r ↦ fderiv ℝ S (γ r) e1)
        (fderiv ℝ (fderiv ℝ S) (γ t) (deriv γ t) e1) t := by
      have h := (hpart_diff e1).hasFDerivAt.comp_hasDerivAt t hγt.differentiableAt.hasDerivAt
      rwa [hpart_fderiv] at h
    exact (hd0.smul_const e0).add (hd1.smul_const e1)
  have hRHS_simp :
      (fderiv ℝ (fderiv ℝ S) (γ t) (deriv γ t) e0) • e0 +
        (fderiv ℝ (fderiv ℝ S) (γ t) (deriv γ t) e1) • e1 =
      (2 * f (γ t))⁻¹ • gradient f (γ t) := by
    have hcomp_i : ∀ w : E2,
        fderiv ℝ (fderiv ℝ S) (γ t) (deriv γ t) w = (2 * f (γ t))⁻¹ * fderiv ℝ f (γ t) w := by
      intro w
      rw [hγt.deriv, map_smul, map_add, map_smul, map_smul]
      simp only [smul_apply, add_apply, smul_eq_mul]
      have h2 := heik_df w
      have hne := hfpos.ne'
      field_simp [hne]
      linarith
    rw [hcomp_i e0, hcomp_i e1, gradient_euclid2_eq, smul_add, smul_smul, smul_smul]
  rw [hRHS_simp] at hRHS_deriv
  have hprod_deriv : HasDerivAt (fun r ↦ f (γ r) • deriv γ r)
      ((2 * f (γ t))⁻¹ • gradient f (γ t)) t :=
    hRHS_deriv.congr_of_eventuallyEq hprod_ev
  have hfγ_deriv : HasDerivAt (fun r ↦ f (γ r)) (fderiv ℝ f (γ t) (deriv γ t)) t :=
    (hf_cd1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      hγt.differentiableAt.hasDerivAt
  have hdγ_diff : DifferentiableAt ℝ (deriv γ) t := by
    have heq : deriv γ =ᶠ[𝓝 t]
        (fun r ↦ (f (γ r))⁻¹ • (fderiv ℝ S (γ r) e0 • e0 + fderiv ℝ S (γ r) e1 • e1)) := by
      filter_upwards [hs.mem_nhds ht] with r hr
      exact (hγ r hr).deriv
    exact ((hfγ_deriv.inv hfpos.ne').smul hRHS_deriv).differentiableAt.congr_of_eventuallyEq heq
  have hLHS_deriv : HasDerivAt (fun r ↦ f (γ r) • deriv γ r)
      (f (γ t) • deriv (deriv γ) t + fderiv ℝ f (γ t) (deriv γ t) • deriv γ t) t :=
    hfγ_deriv.smul hdγ_diff.hasDerivAt
  have hvec_eq := hLHS_deriv.unique hprod_deriv
  have hspeed := isothermalSpeed_eq_one_of_isIsothermalGradientCurve hf_pos hS hγ_mem hγ ht
  have hnorm_sq : ‖deriv γ t‖ ^ 2 = (f (γ t))⁻¹ := by
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hspeed
    rw [mul_pow, Real.sq_sqrt hfpos.le, one_pow] at hsq
    have hne := hfpos.ne'
    field_simp [hne]
    linarith
  have hinner : inner ℝ (gradient f (γ t)) (deriv γ t) = fderiv ℝ f (γ t) (deriv γ t) :=
    inner_gradient_left
  rw [hnorm_sq, hinner]
  have hscaled := congrArg (fun v : E2 ↦ (2 : ℝ) • v) hvec_eq
  simp only [smul_add, smul_smul] at hscaled
  have h2f : (2 : ℝ) * (2 * f (γ t))⁻¹ = (f (γ t))⁻¹ := by
    have hne := hfpos.ne'
    field_simp [hne]
  rw [h2f] at hscaled
  rw [hscaled, sub_self]

/-- **Separated-variables eikonal construction:** if `f(u, v) = A(u) + B(v)` on `U` and
`S(u, v) = F(u) + H(v)` with `F, H` locally `C¹` satisfying `F'(u)² = A(u)` and `H'(v)² = B(v)`
throughout `U`, then `S` solves `IsIsothermalEikonal U f S`. -/
theorem isIsothermalEikonal_add_sep {U : Set E2} {f : E2 → ℝ} {A B F H : ℝ → ℝ}
    (hf_eq : ∀ x ∈ U, f x = A (x 0) + B (x 1))
    (hF : ∀ x ∈ U, ContDiffAt ℝ 1 F (x 0)) (hH : ∀ x ∈ U, ContDiffAt ℝ 1 H (x 1))
    (hFA : ∀ x ∈ U, deriv F (x 0) ^ 2 = A (x 0))
    (hHB : ∀ x ∈ U, deriv H (x 1) ^ 2 = B (x 1)) :
    IsIsothermalEikonal U f (fun z ↦ F (z 0) + H (z 1)) := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (((hF x hx).comp x p0.contDiff.contDiffAt).add
      ((hH x hx).comp x p1.contDiff.contDiffAt)).contDiffWithinAt
  · have hdF : HasFDerivAt (fun z : E2 ↦ F (z 0)) (deriv F (x 0) • p0) x :=
      ((hF x hx).differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt x p0.hasFDerivAt
    have hdH : HasFDerivAt (fun z : E2 ↦ H (z 1)) (deriv H (x 1) • p1) x :=
      ((hH x hx).differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt x p1.hasFDerivAt
    have hfd : fderiv ℝ (fun z : E2 ↦ F (z 0) + H (z 1)) x =
        deriv F (x 0) • p0 + deriv H (x 1) • p1 := (hdF.add hdH).fderiv
    rw [hfd]
    simp [p0, p1, hFA x hx, hHB x hx, hf_eq x hx]

end EikonalCalibration

/-! ### Part 4: Positive and Negative `[Nontrivial]` Witnesses -/

section Witnesses

/-- **Flat Euclidean curvature witness:** the isothermal metric with constant conformal factor
`f ≡ 1` on `⊤ : Opens (EuclideanSpace ℝ (Fin 2))` has Gaussian curvature `0`. -/
theorem sectionalCurvature_isothermalMetric_one (x : (⊤ : Opens E2))
    (u v : TangentSpace I2 x) (huv : LinearIndependent ℝ ![u, v]) :
    (let _ : RiemannianBundle (fun y : (⊤ : Opens E2) ↦ TangentSpace I2 y) :=
        ⟨(isothermalMetric ⊤ (fun _ ↦ (1 : ℝ)) contDiffOn_const
          fun _ _ ↦ one_pos).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I2 (⊤ : Opens E2)).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I2) x u v) = 0 := by
  rw [sectionalCurvature_isothermalMetric ⊤ (fun _ ↦ (1 : ℝ)) contDiffOn_const
    (fun _ _ ↦ one_pos) x u v huv]
  simp [Real.log_one]

/-- Positive eikonal witness on flat `ℝ²`: `S(u, v) = u` solves `IsIsothermalEikonal univ 1 S`. -/
theorem isIsothermalEikonal_flat_coord0 :
    IsIsothermalEikonal (univ : Set E2) (fun _ ↦ (1 : ℝ)) (fun z ↦ z 0) := by
  have h := isIsothermalEikonal_add_sep (U := (univ : Set E2)) (f := fun _ ↦ (1 : ℝ))
    (A := fun _ ↦ 1) (B := fun _ ↦ 0) (F := id) (H := fun _ ↦ 0)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ contDiffAt_id) (fun _ _ ↦ contDiffAt_const)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  simpa only [id_eq, add_zero] using h

/-- Negative eikonal witness on flat `ℝ²`: `S(u, v) = 2 * u` fails `IsIsothermalEikonal univ 1 S`
since `2² + 0² = 4 ≠ 1`. -/
theorem not_isIsothermalEikonal_flat_two_mul_coord0 :
    ¬ IsIsothermalEikonal (univ : Set E2) (fun _ ↦ (1 : ℝ)) (fun z ↦ 2 * z 0) := by
  intro h
  have h0 := h.2 0 (mem_univ 0)
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hd : HasFDerivAt (fun z : E2 ↦ 2 * z 0) ((2 : ℝ) • p0) (0 : E2) :=
    p0.hasFDerivAt.const_mul 2
  rw [hd.fderiv] at h0
  simp [p0] at h0
  norm_num at h0

/-- Positive gradient-flow witness on flat `ℝ²`: `γ(t) = t • e₀` is an isothermal gradient-flow
curve for `f ≡ 1`, `S(u, v) = u`. -/
theorem isIsothermalGradientCurve_flat_line :
    IsIsothermalGradientCurve (fun _ ↦ (1 : ℝ)) (fun z ↦ z 0) (fun t ↦ t • e0) univ := by
  intro t _
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hfd : fderiv ℝ (fun z : E2 ↦ z 0) (t • e0) = p0 := p0.hasFDerivAt.fderiv
  rw [hfd]
  simpa [p0] using (hasDerivAt_id t).smul_const e0

/-- Negative gradient-flow witness on flat `ℝ²`: the constant curve `γ(t) = 0` is not an
isothermal gradient-flow curve for `f ≡ 1`, `S(u, v) = u`. -/
theorem not_isIsothermalGradientCurve_flat_const :
    ¬ IsIsothermalGradientCurve (fun _ ↦ (1 : ℝ)) (fun z ↦ z 0) (fun _ ↦ (0 : E2)) univ := by
  intro h
  have h0 := h 0 (mem_univ 0)
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hfd : fderiv ℝ (fun z : E2 ↦ z 0) (0 : E2) = p0 := p0.hasFDerivAt.fderiv
  rw [hfd] at h0
  have heq := (hasDerivAt_const (0 : ℝ) (0 : E2)).unique h0
  have hcoord := congrFun (congrArg WithLp.ofLp heq) (0 : Fin 2)
  simp [p0] at hcoord

/-- The open right half-plane `U = {x ∈ ℝ² | 0 < x 0}` used for the Poincaré half-plane model. -/
def poincareRightHalfPlane : Opens E2 :=
  ⟨{x : E2 | 0 < x 0},
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous⟩

/-- Membership characterization for `poincareRightHalfPlane`. -/
@[simp, grind =]
theorem mem_poincareRightHalfPlane {x : E2} : x ∈ poincareRightHalfPlane ↔ 0 < x 0 := by
  rfl

/-- Smoothness of `x ↦ (x 0 ^ 2)⁻¹` on `poincareRightHalfPlane`. -/
theorem contDiffOn_poincareHalfPlane_factor :
    ContDiffOn ℝ ∞ (fun x : E2 ↦ (x 0 ^ 2)⁻¹) poincareRightHalfPlane := by
  intro x hx
  have hne : x 0 ^ 2 ≠ 0 := pow_ne_zero 2 (mem_poincareRightHalfPlane.mp hx).ne'
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.pow 2).inv
    hne).contDiffWithinAt

/-- Positivity of `x ↦ (x 0 ^ 2)⁻¹` on `poincareRightHalfPlane`. -/
theorem poincareHalfPlane_factor_pos {x : E2} (hx : x ∈ poincareRightHalfPlane) :
    0 < (x 0 ^ 2)⁻¹ :=
  inv_pos.mpr (pow_pos (mem_poincareRightHalfPlane.mp hx) 2)

/-- **Poincaré half-plane curvature witness:** the isothermal metric `g = (x 0)⁻² (dx₀² + dx₁²)`
on `{x ∈ ℝ² | 0 < x 0}` has constant Gaussian curvature `-1`. -/
theorem sectionalCurvature_isothermalMetric_poincareHalfPlane (x : poincareRightHalfPlane)
    (u v : TangentSpace I2 x) (huv : LinearIndependent ℝ ![u, v]) :
    (let _ : RiemannianBundle (fun y : poincareRightHalfPlane ↦ TangentSpace I2 y) :=
        ⟨(isothermalMetric poincareRightHalfPlane (fun z ↦ (z 0 ^ 2)⁻¹)
          contDiffOn_poincareHalfPlane_factor
          (fun _ hz ↦ poincareHalfPlane_factor_pos hz)).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I2 poincareRightHalfPlane).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I2) x u v) = -1 := by
  rw [sectionalCurvature_isothermalMetric poincareRightHalfPlane (fun z ↦ (z 0 ^ 2)⁻¹)
    contDiffOn_poincareHalfPlane_factor (fun _ hz ↦ poincareHalfPlane_factor_pos hz) x u v huv]
  have hx0 : 0 < x.val 0 := mem_poincareRightHalfPlane.mp x.property
  have hlog_eq : (fun z : E2 ↦ Real.log ((z 0 ^ 2)⁻¹)) =ᶠ[𝓝 x.val]
      (fun z : E2 ↦ (-2 : ℝ) * Real.log (z 0)) := by
    filter_upwards [poincareRightHalfPlane.isOpen.mem_nhds x.property] with z hz
    have hz0 : 0 < z 0 := mem_poincareRightHalfPlane.mp hz
    rw [Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hlap : euclidLaplacian2D (fun z : E2 ↦ Real.log ((z 0 ^ 2)⁻¹)) x.val =
      2 * (x.val 0 ^ 2)⁻¹ := by
    rw [euclidLaplacian2D_eq_laplacian,
      (InnerProductSpace.laplacian_congr_nhds hlog_eq).eq_of_nhds,
      ← euclidLaplacian2D_eq_laplacian,
      euclidLaplacian2D_coord0 (contDiffAt_const.mul (Real.contDiffAt_log.mpr hx0.ne'))]
    have hd1 : deriv (fun t : ℝ ↦ (-2 : ℝ) * Real.log t) =ᶠ[𝓝 (x.val 0)]
        (fun t : ℝ ↦ (-2 : ℝ) * t⁻¹) := by
      filter_upwards [Ioi_mem_nhds hx0] with t ht
      exact ((Real.hasDerivAt_log (Set.mem_Ioi.mp ht).ne').const_mul (-2)).deriv
    rw [hd1.deriv_eq]
    have hd2 : HasDerivAt (fun t : ℝ ↦ (-2 : ℝ) * t⁻¹) ((-2 : ℝ) * (-(x.val 0 ^ 2)⁻¹)) (x.val 0) :=
      (hasDerivAt_inv hx0.ne').const_mul (-2)
    rw [hd2.deriv]
    ring
  rw [hlap]
  have hne : x.val 0 ≠ 0 := hx0.ne'
  field_simp [hne]

/-- **Poincaré half-plane eikonal witness:** `S(x) = log (x 0)` solves the isothermal eikonal
equation for `f(x) = (x 0)⁻²` on `{x ∈ ℝ² | 0 < x 0}`. -/
theorem isIsothermalEikonal_poincareHalfPlane :
    IsIsothermalEikonal (poincareRightHalfPlane : Set E2)
      (fun x ↦ (x 0 ^ 2)⁻¹) (fun x ↦ Real.log (x 0)) := by
  have h := isIsothermalEikonal_add_sep (U := (poincareRightHalfPlane : Set E2))
    (f := fun x ↦ (x 0 ^ 2)⁻¹) (A := fun t ↦ (t ^ 2)⁻¹) (B := fun _ ↦ 0)
    (F := Real.log) (H := fun _ ↦ 0)
    (fun _ _ ↦ by ring)
    (fun x hx ↦ Real.contDiffAt_log.mpr (mem_poincareRightHalfPlane.mp hx).ne')
    (fun _ _ ↦ contDiffAt_const)
    (fun x _ ↦ by rw [Real.deriv_log, inv_pow])
    (fun _ _ ↦ by simp)
  simpa only [add_zero] using h

end Witnesses

end TauCeti.Manifold
