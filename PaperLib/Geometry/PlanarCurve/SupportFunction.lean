/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Support-Parametrized `C²` Strictly Convex Planar Curves

This module develops the support-function differential geometry of `C²` strictly convex closed
planar curves in `EuclideanSpace ℝ (Fin 2)`.

Given a `2π`-periodic `C²` function `h : ℝ → ℝ` with strictly positive radius of curvature
`ρ(ψ) = h(ψ) + h''(ψ) > 0`, the envelope curve `γ(ψ) = h(ψ) • u(ψ) + h'(ψ) • t(ψ)` (where
`u(ψ) = (cos ψ, sin ψ)` is the unit outer normal and `t(ψ) = (-sin ψ, cos ψ)` is the unit tangent)
bounds the convex body `{x | ∀ ψ, ⟪x, u(ψ)⟫ ≤ h(ψ)}`.

## Main declarations

* `Geometry.unitOuterNormal`, `Geometry.unitTangent`: planar unit outer normal and tangent frame.
* `Geometry.SupportConvexCurve`: `C²` strictly convex closed planar curve parametrized by its
  support function `h`.
* `Geometry.SupportConvexCurve.hasDerivAt_point`,
  `Geometry.SupportConvexCurve.inner_point_unitOuterNormal_le`,
  `Geometry.SupportConvexCurve.point_injOn`,
  `Geometry.SupportConvexCurve.sSup_inner_body_eq_h`: support-curve differential calculus.
* `Geometry.SupportConvexCurve.isCentrallySymmetric_iff_point_add_pi_eq_neg`,
  `Geometry.SupportConvexCurve.isCentrallySymmetric_iff_neg_mem_body`,
  `Geometry.SupportConvexCurve.isCircle_iff_exists_affine_trig`: symmetry and circle criteria.
* `Geometry.SupportConvexCurve.perimeter_eq_integral_norm_deriv`,
  `Geometry.SupportConvexCurve.area_eq_half_integral_cross`,
  `Geometry.SupportConvexCurve.perimeter_pos`, `Geometry.SupportConvexCurve.area_pos`: perimeter
  and area identities.
* `Geometry.SupportConvexCurve.body_subset_rollingDisk`,
  `Geometry.SupportConvexCurve.diameter_le_two_div_minCurvature`: Blaschke's rolling disk theorem
  and diameter bound.
* `Geometry.SupportConvexCurve.isoperimetric_defect_nonneg`,
  `Geometry.SupportConvexCurve.isoperimetric_defect_eq_zero_iff_isCircle`,
  `Geometry.SupportConvexCurve.isoperimetric_defect_le_two_pi_mul_integral_deriv_sq`: planar
  isoperimetric inequality and equality characterization via Wirtinger's inequality.
* `Geometry.SupportConvexCurve.circle`, `Geometry.SupportConvexCurve.ellipse`: concrete circle and
  ellipse witnesses.

## References

* Misha Bialy, *Effective rigidity away from the boundary for centrally-symmetric billiards*,
  arXiv:2209.12743 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Real RealInnerProductSpace

namespace Geometry

/-! ### Part 1: Unit Outer Normal and Tangent Frame -/

/-- The planar unit outer normal vector `(cos ψ, sin ψ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitOuterNormal (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ]

/-- Definitional unfolding of `Geometry.unitOuterNormal`. -/
theorem unitOuterNormal_def (ψ : ℝ) :
    unitOuterNormal ψ = WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ] :=
  rfl

@[simp, grind =]
theorem unitOuterNormal_ofLp_zero (ψ : ℝ) : (unitOuterNormal ψ).ofLp 0 = Real.cos ψ :=
  rfl

@[simp, grind =]
theorem unitOuterNormal_ofLp_one (ψ : ℝ) : (unitOuterNormal ψ).ofLp 1 = Real.sin ψ :=
  rfl

/-- The planar unit tangent vector `(-sin ψ, cos ψ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitTangent (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ]

/-- Definitional unfolding of `Geometry.unitTangent`. -/
theorem unitTangent_def (ψ : ℝ) :
    unitTangent ψ = WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ] :=
  rfl

@[simp, grind =]
theorem unitTangent_ofLp_zero (ψ : ℝ) : (unitTangent ψ).ofLp 0 = -Real.sin ψ :=
  rfl

@[simp, grind =]
theorem unitTangent_ofLp_one (ψ : ℝ) : (unitTangent ψ).ofLp 1 = Real.cos ψ :=
  rfl

private theorem euclideanFinTwo_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private theorem euclideanFinTwo_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclideanFinTwo_inner_eq]
  ring

private theorem euclideanFinTwo_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The unit outer normal vector has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_unitOuterNormal (ψ : ℝ) : ‖unitOuterNormal ψ‖ = 1 := by
  have hsq : ‖unitOuterNormal ψ‖ ^ 2 = 1 ^ 2 := by
    rw [euclideanFinTwo_norm_sq, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one,
      Real.cos_sq_add_sin_sq, one_pow]
  nlinarith [norm_nonneg (unitOuterNormal ψ)]

/-- The unit tangent vector has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_unitTangent (ψ : ℝ) : ‖unitTangent ψ‖ = 1 := by
  have hsq : ‖unitTangent ψ‖ ^ 2 = 1 ^ 2 := by
    rw [euclideanFinTwo_norm_sq, unitTangent_ofLp_zero, unitTangent_ofLp_one, neg_sq,
      Real.sin_sq_add_cos_sq, one_pow]
  nlinarith [norm_nonneg (unitTangent ψ)]

/-- The unit outer normal and unit tangent vectors at angle `ψ` are orthogonal. -/
@[simp, grind =]
theorem inner_unitOuterNormal_unitTangent (ψ : ℝ) :
    ⟪unitOuterNormal ψ, unitTangent ψ⟫ = 0 := by
  rw [euclideanFinTwo_inner_eq]
  simp [mul_comm]

/-- Inner product of two unit outer normals: `⟪u(ψ), u(α)⟫ = cos(α - ψ)`. -/
@[simp, grind =]
theorem inner_unitOuterNormal_unitOuterNormal (ψ α : ℝ) :
    ⟪unitOuterNormal ψ, unitOuterNormal α⟫ = Real.cos (α - ψ) := by
  rw [euclideanFinTwo_inner_eq, Real.cos_sub]
  simp [mul_comm]

/-- Inner product of a unit tangent and a unit outer normal: `⟪t(ψ), u(α)⟫ = sin(α - ψ)`. -/
@[simp, grind =]
theorem inner_unitTangent_unitOuterNormal (ψ α : ℝ) :
    ⟪unitTangent ψ, unitOuterNormal α⟫ = Real.sin (α - ψ) := by
  rw [euclideanFinTwo_inner_eq, Real.sin_sub]
  simp
  ring

/-- Inner product of two unit tangents: `⟪t(ψ), t(α)⟫ = cos(α - ψ)`. -/
@[simp, grind =]
theorem inner_unitTangent_unitTangent (ψ α : ℝ) :
    ⟪unitTangent ψ, unitTangent α⟫ = Real.cos (α - ψ) := by
  rw [euclideanFinTwo_inner_eq, Real.cos_sub]
  simp
  ring

/-- The derivative of `unitOuterNormal` at `ψ` is `unitTangent ψ`. -/
theorem hasDerivAt_unitOuterNormal (ψ : ℝ) :
    HasDerivAt unitOuterNormal (unitTangent ψ) ψ := by
  have hpi : HasDerivAt (fun t : ℝ ↦ (![Real.cos t, Real.sin t] : Fin 2 → ℝ))
      ![-Real.sin ψ, Real.cos ψ] ψ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact Real.hasDerivAt_cos ψ
    · exact Real.hasDerivAt_sin ψ
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt ψ hpi

/-- The derivative of `unitTangent` at `ψ` is `-unitOuterNormal ψ`. -/
theorem hasDerivAt_unitTangent (ψ : ℝ) :
    HasDerivAt unitTangent (-unitOuterNormal ψ) ψ := by
  have hpi : HasDerivAt (fun t : ℝ ↦ (![-Real.sin t, Real.cos t] : Fin 2 → ℝ))
      ![-Real.cos ψ, -Real.sin ψ] ψ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_sin ψ).neg
    · exact Real.hasDerivAt_cos ψ
  have h := (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt ψ hpi
  exact h.congr_deriv (euclideanFinTwo_ext rfl rfl)

/-- Shifting the angle of `unitOuterNormal` by `π` negates the vector. -/
@[simp, grind =]
theorem unitOuterNormal_add_pi (ψ : ℝ) :
    unitOuterNormal (ψ + Real.pi) = -unitOuterNormal ψ :=
  euclideanFinTwo_ext (by simp [Real.cos_add_pi]) (by simp [Real.sin_add_pi])

/-- `unitOuterNormal` is `2π`-periodic. -/
@[simp, grind =]
theorem unitOuterNormal_add_two_pi (ψ : ℝ) :
    unitOuterNormal (ψ + 2 * Real.pi) = unitOuterNormal ψ :=
  euclideanFinTwo_ext (by simp [Real.cos_add_two_pi]) (by simp [Real.sin_add_two_pi])

/-- Shifting the angle of `unitTangent` by `π` negates the vector. -/
@[simp, grind =]
theorem unitTangent_add_pi (ψ : ℝ) :
    unitTangent (ψ + Real.pi) = -unitTangent ψ :=
  euclideanFinTwo_ext (by simp [Real.sin_add_pi]) (by simp [Real.cos_add_pi])

/-- `unitTangent` is `2π`-periodic. -/
@[simp, grind =]
theorem unitTangent_add_two_pi (ψ : ℝ) :
    unitTangent (ψ + 2 * Real.pi) = unitTangent ψ :=
  euclideanFinTwo_ext (by simp [Real.sin_add_two_pi]) (by simp [Real.cos_add_two_pi])

/-- Shifting the angle of `unitOuterNormal` by `π / 2` yields `unitTangent`. -/
@[simp, grind =]
theorem unitOuterNormal_add_pi_div_two (ψ : ℝ) :
    unitOuterNormal (ψ + Real.pi / 2) = unitTangent ψ :=
  euclideanFinTwo_ext (by simp [Real.cos_add_pi_div_two]) (by simp [Real.sin_add_pi_div_two])

/-- Shifting the angle of `unitTangent` by `π / 2` yields `-unitOuterNormal`. -/
@[simp, grind =]
theorem unitTangent_add_pi_div_two (ψ : ℝ) :
    unitTangent (ψ + Real.pi / 2) = -unitOuterNormal ψ :=
  euclideanFinTwo_ext (by simp [Real.sin_add_pi_div_two]) (by simp [Real.cos_add_pi_div_two])

private theorem continuous_unitOuterNormal : Continuous unitOuterNormal :=
  continuous_iff_continuousAt.mpr fun ψ ↦ (hasDerivAt_unitOuterNormal ψ).continuousAt

private theorem continuous_unitTangent : Continuous unitTangent :=
  continuous_iff_continuousAt.mpr fun ψ ↦ (hasDerivAt_unitTangent ψ).continuousAt

private theorem exists_inner_unitOuterNormal_eq_norm (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ α : ℝ, ⟪v, unitOuterNormal α⟫ = ‖v‖ := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv]⟩
  · let z : ℂ := ⟨v.ofLp 0, v.ofLp 1⟩
    have hz_norm : ‖z‖ = ‖v‖ := by
      have hsq : ‖z‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, euclideanFinTwo_norm_sq]
        dsimp only [z]
        ring
      nlinarith [norm_nonneg z, norm_nonneg v]
    have hz_ne : z ≠ 0 := fun h0 ↦ hv (norm_eq_zero.mp (by rw [← hz_norm, h0, norm_zero]))
    refine ⟨Complex.arg z, ?_⟩
    rw [euclideanFinTwo_inner_eq, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one,
      Complex.cos_arg hz_ne, Complex.sin_arg, hz_norm]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hsq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = ‖v‖ ^ 2 := (euclideanFinTwo_norm_sq v).symm
    dsimp only [z]
    field_simp [hv_pos.ne']
    nlinarith

/-! ### Part 2: Support-Parametrized `C²` Strictly Convex Planar Curves -/

/-- A `C²` strictly convex closed planar curve parametrized by its `2π`-periodic support function
`h : ℝ → ℝ` with strictly positive radius of curvature `h(ψ) + h''(ψ) > 0`. -/
@[ext]
structure SupportConvexCurve where
  /-- The `2π`-periodic `C²` support function `h : ℝ → ℝ`. -/
  h : ℝ → ℝ
  /-- `C²` regularity of the support function. -/
  contDiff_h : ContDiff ℝ 2 h
  /-- `2π`-periodicity of the support function. -/
  periodic_h : Function.Periodic h (2 * Real.pi)
  /-- Strict positivity of the radius of curvature `h(ψ) + h''(ψ) > 0`. -/
  radiusOfCurvature_pos : ∀ ψ : ℝ, 0 < h ψ + deriv (deriv h) ψ

namespace SupportConvexCurve

/-- The radius of curvature `ρ(ψ) = h(ψ) + h''(ψ)` at outer-normal angle `ψ`. -/
def radiusOfCurvature (γ : SupportConvexCurve) (ψ : ℝ) : ℝ :=
  γ.h ψ + deriv (deriv γ.h) ψ

/-- Definitional unfolding of `SupportConvexCurve.radiusOfCurvature`. -/
theorem radiusOfCurvature_def (γ : SupportConvexCurve) :
    γ.radiusOfCurvature = fun ψ ↦ γ.h ψ + deriv (deriv γ.h) ψ :=
  rfl

/-- Evaluation formula for `SupportConvexCurve.radiusOfCurvature`. -/
@[simp, grind =]
theorem radiusOfCurvature_apply (γ : SupportConvexCurve) (ψ : ℝ) :
    γ.radiusOfCurvature ψ = γ.h ψ + deriv (deriv γ.h) ψ :=
  rfl

/-- The curvature `κ(ψ) = ρ(ψ)⁻¹` at outer-normal angle `ψ`. -/
def curvature (γ : SupportConvexCurve) (ψ : ℝ) : ℝ :=
  (γ.radiusOfCurvature ψ)⁻¹

/-- Definitional unfolding of `SupportConvexCurve.curvature`. -/
theorem curvature_def (γ : SupportConvexCurve) :
    γ.curvature = fun ψ ↦ (γ.radiusOfCurvature ψ)⁻¹ :=
  rfl

/-- Evaluation formula for `SupportConvexCurve.curvature`. -/
@[simp, grind =]
theorem curvature_apply (γ : SupportConvexCurve) (ψ : ℝ) :
    γ.curvature ψ = (γ.radiusOfCurvature ψ)⁻¹ :=
  rfl

/-- The minimum curvature `κ_min = inf_{ψ ∈ [0, 2π]} κ(ψ)` of a support-parametrized curve. -/
def minCurvature (γ : SupportConvexCurve) : ℝ :=
  sInf (γ.curvature '' Set.Icc 0 (2 * Real.pi))

/-- Definitional unfolding of `SupportConvexCurve.minCurvature`. -/
theorem minCurvature_def (γ : SupportConvexCurve) :
    γ.minCurvature = sInf (γ.curvature '' Set.Icc 0 (2 * Real.pi)) :=
  rfl

/-- The boundary point `γ(ψ) = h(ψ) • u(ψ) + h'(ψ) • t(ψ)` with outer normal `u(ψ)`. -/
def point (γ : SupportConvexCurve) (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  γ.h ψ • unitOuterNormal ψ + deriv γ.h ψ • unitTangent ψ

/-- Definitional unfolding of `SupportConvexCurve.point`. -/
theorem point_def (γ : SupportConvexCurve) :
    γ.point = fun ψ ↦ γ.h ψ • unitOuterNormal ψ + deriv γ.h ψ • unitTangent ψ :=
  rfl

/-- Evaluation formula for `SupportConvexCurve.point`. -/
@[simp, grind =]
theorem point_apply (γ : SupportConvexCurve) (ψ : ℝ) :
    γ.point ψ = γ.h ψ • unitOuterNormal ψ + deriv γ.h ψ • unitTangent ψ :=
  rfl

/-- The closed convex body enclosed by `γ`, defined as the intersection of supporting half-planes
`{x | ∀ ψ, ⟪x, u(ψ)⟫ ≤ h(ψ)}`. -/
def body (γ : SupportConvexCurve) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ ψ : ℝ, ⟪x, unitOuterNormal ψ⟫ ≤ γ.h ψ}

/-- Definitional unfolding of `SupportConvexCurve.body`. -/
theorem body_def (γ : SupportConvexCurve) :
    γ.body = {x | ∀ ψ : ℝ, ⟪x, unitOuterNormal ψ⟫ ≤ γ.h ψ} :=
  rfl

/-- Membership criterion for `SupportConvexCurve.body`. -/
@[simp, grind =]
theorem mem_body {γ : SupportConvexCurve} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ γ.body ↔ ∀ ψ : ℝ, ⟪x, unitOuterNormal ψ⟫ ≤ γ.h ψ :=
  Iff.rfl

/-- A support-parametrized curve is centrally symmetric (about the origin) if its support function
is `π`-periodic. -/
def IsCentrallySymmetric (γ : SupportConvexCurve) : Prop :=
  Function.Periodic γ.h Real.pi

/-- Definitional unfolding of `SupportConvexCurve.IsCentrallySymmetric`. -/
theorem isCentrallySymmetric_def (γ : SupportConvexCurve) :
    γ.IsCentrallySymmetric = Function.Periodic γ.h Real.pi :=
  rfl

/-- Characterization of `SupportConvexCurve.IsCentrallySymmetric`. -/
@[simp, grind =]
theorem isCentrallySymmetric_iff {γ : SupportConvexCurve} :
    γ.IsCentrallySymmetric ↔ Function.Periodic γ.h Real.pi :=
  Iff.rfl

/-- A support-parametrized curve is a circle if its image lies on `Metric.sphere c r` for some
center `c` and radius `r > 0`. -/
def IsCircle (γ : SupportConvexCurve) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ ∀ ψ, γ.point ψ ∈ Metric.sphere c r

/-- Definitional unfolding of `SupportConvexCurve.IsCircle`. -/
theorem isCircle_def (γ : SupportConvexCurve) :
    γ.IsCircle =
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ ∀ ψ, γ.point ψ ∈ Metric.sphere c r :=
  rfl

/-- Characterization of `SupportConvexCurve.IsCircle`. -/
@[simp, grind =]
theorem isCircle_iff {γ : SupportConvexCurve} :
    γ.IsCircle ↔
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ ∀ ψ, γ.point ψ ∈ Metric.sphere c r :=
  Iff.rfl

/-- The perimeter `L = ∫₀²π h(ψ) dψ` of a support-parametrized convex curve. -/
def perimeter (γ : SupportConvexCurve) : ℝ :=
  ∫ ψ in (0 : ℝ)..(2 * Real.pi), γ.h ψ

/-- Definitional unfolding of `SupportConvexCurve.perimeter`. -/
theorem perimeter_def (γ : SupportConvexCurve) :
    γ.perimeter = ∫ ψ in (0 : ℝ)..(2 * Real.pi), γ.h ψ :=
  rfl

/-- The enclosed area `A = (1 / 2) ∫₀²π (h(ψ)² - h'(ψ)²) dψ` of a support-parametrized curve. -/
def area (γ : SupportConvexCurve) : ℝ :=
  (1 / 2 : ℝ) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (γ.h ψ ^ 2 - deriv γ.h ψ ^ 2)

/-- Definitional unfolding of `SupportConvexCurve.area`. -/
theorem area_def (γ : SupportConvexCurve) :
    γ.area = (1 / 2 : ℝ) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (γ.h ψ ^ 2 - deriv γ.h ψ ^ 2) :=
  rfl

/-- The metric diameter `diam (range γ.point)` of a support-parametrized convex curve. -/
def diameter (γ : SupportConvexCurve) : ℝ :=
  Metric.diam (Set.range γ.point)

/-- Definitional unfolding of `SupportConvexCurve.diameter`. -/
theorem diameter_def (γ : SupportConvexCurve) :
    γ.diameter = Metric.diam (Set.range γ.point) :=
  rfl

/-! ### Part 3: Regularity and Periodicity -/

private theorem periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun t ↦ by
  rw [← deriv_comp_add_const f T t]
  exact congrArg (fun g ↦ deriv g t) (funext hper)

private theorem contDiff_one_h (γ : SupportConvexCurve) : ContDiff ℝ 1 γ.h :=
  γ.contDiff_h.of_le (by norm_num)

private theorem contDiff_deriv_h (γ : SupportConvexCurve) : ContDiff ℝ 1 (deriv γ.h) :=
  (contDiff_succ_iff_deriv.mp γ.contDiff_h).2.2

private theorem differentiable_h (γ : SupportConvexCurve) : Differentiable ℝ γ.h :=
  γ.contDiff_one_h.differentiable one_ne_zero

private theorem differentiable_deriv_h (γ : SupportConvexCurve) : Differentiable ℝ (deriv γ.h) :=
  γ.contDiff_deriv_h.differentiable one_ne_zero

/-- The support function `γ.h` is continuous. -/
theorem continuous_h (γ : SupportConvexCurve) : Continuous γ.h :=
  γ.contDiff_h.continuous

/-- The first derivative `deriv γ.h` is continuous. -/
theorem continuous_deriv_h (γ : SupportConvexCurve) : Continuous (deriv γ.h) :=
  γ.contDiff_one_h.continuous_deriv le_rfl

/-- The second derivative `deriv (deriv γ.h)` is continuous. -/
theorem continuous_deriv_deriv_h (γ : SupportConvexCurve) : Continuous (deriv (deriv γ.h)) :=
  γ.contDiff_deriv_h.continuous_deriv le_rfl

/-- The first derivative `deriv γ.h` is `2π`-periodic. -/
theorem periodic_deriv_h (γ : SupportConvexCurve) :
    Function.Periodic (deriv γ.h) (2 * Real.pi) :=
  periodic_deriv γ.periodic_h

/-- The second derivative `deriv (deriv γ.h)` is `2π`-periodic. -/
theorem periodic_deriv_deriv_h (γ : SupportConvexCurve) :
    Function.Periodic (deriv (deriv γ.h)) (2 * Real.pi) :=
  periodic_deriv γ.periodic_deriv_h

/-- The radius of curvature `γ.radiusOfCurvature` is `2π`-periodic. -/
theorem periodic_radiusOfCurvature (γ : SupportConvexCurve) :
    Function.Periodic γ.radiusOfCurvature (2 * Real.pi) := fun ψ ↦ by
  simp only [radiusOfCurvature_apply, γ.periodic_h ψ, γ.periodic_deriv_deriv_h ψ]

/-- The curvature `γ.curvature` is `2π`-periodic. -/
theorem periodic_curvature (γ : SupportConvexCurve) :
    Function.Periodic γ.curvature (2 * Real.pi) := fun ψ ↦ by
  simp only [curvature_apply, γ.periodic_radiusOfCurvature ψ]

/-- The curve parametrization `γ.point` is `2π`-periodic. -/
theorem periodic_point (γ : SupportConvexCurve) :
    Function.Periodic γ.point (2 * Real.pi) := fun ψ ↦ by
  simp only [point_apply, γ.periodic_h ψ, γ.periodic_deriv_h ψ,
    unitOuterNormal_add_two_pi, unitTangent_add_two_pi]

private theorem continuous_radiusOfCurvature (γ : SupportConvexCurve) :
    Continuous γ.radiusOfCurvature :=
  γ.continuous_h.add γ.continuous_deriv_deriv_h

private theorem continuous_curvature (γ : SupportConvexCurve) :
    Continuous γ.curvature :=
  γ.continuous_radiusOfCurvature.inv₀ fun ψ ↦ (γ.radiusOfCurvature_pos ψ).ne'

/-! ### Part 4: Curve Calculus and Support Property -/

/-- The velocity of `γ.point` at angle `ψ` is `γ.radiusOfCurvature ψ • unitTangent ψ`. -/
theorem hasDerivAt_point (γ : SupportConvexCurve) (ψ : ℝ) :
    HasDerivAt γ.point (γ.radiusOfCurvature ψ • unitTangent ψ) ψ := by
  have h1 := (γ.differentiable_h ψ).hasDerivAt.smul (hasDerivAt_unitOuterNormal ψ)
  have h2 := (γ.differentiable_deriv_h ψ).hasDerivAt.smul (hasDerivAt_unitTangent ψ)
  refine (h1.add h2).congr_deriv ?_
  rw [radiusOfCurvature_apply, add_smul, smul_neg]
  abel

/-- Explicit derivative formula `deriv γ.point ψ = γ.radiusOfCurvature ψ • unitTangent ψ`. -/
theorem deriv_point (γ : SupportConvexCurve) (ψ : ℝ) :
    deriv γ.point ψ = γ.radiusOfCurvature ψ • unitTangent ψ :=
  (γ.hasDerivAt_point ψ).deriv

/-- The speed `‖deriv γ.point ψ‖` equals the radius of curvature `γ.radiusOfCurvature ψ`. -/
theorem norm_deriv_point (γ : SupportConvexCurve) (ψ : ℝ) :
    ‖deriv γ.point ψ‖ = γ.radiusOfCurvature ψ := by
  have hpos : 0 ≤ γ.radiusOfCurvature ψ := (γ.radiusOfCurvature_pos ψ).le
  rw [deriv_point, norm_smul, Real.norm_of_nonneg hpos, norm_unitTangent, mul_one]

/-- Inner product of `γ.point ψ` with the unit outer normal `unitOuterNormal α`. -/
theorem inner_point_unitOuterNormal (γ : SupportConvexCurve) (ψ α : ℝ) :
    ⟪γ.point ψ, unitOuterNormal α⟫ =
      γ.h ψ * Real.cos (α - ψ) + deriv γ.h ψ * Real.sin (α - ψ) := by
  rw [point_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_unitOuterNormal_unitOuterNormal, inner_unitTangent_unitOuterNormal]

private theorem inner_point_unitOuterNormal_self (γ : SupportConvexCurve) (ψ : ℝ) :
    ⟪γ.point ψ, unitOuterNormal ψ⟫ = γ.h ψ := by
  rw [inner_point_unitOuterNormal, sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
    add_zero]

private theorem shift_to_Ico_sub_pi_add_pi (ψ α : ℝ) :
    ∃ k : ℤ, ψ - (k : ℝ) * (2 * Real.pi) ∈ Set.Ico (α - Real.pi) (α + Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(ψ - (α - Real.pi)) / (2 * Real.pi)⌋
  refine ⟨k, ?_, ?_⟩
  · have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le ((ψ - (α - Real.pi)) / (2 * Real.pi)))
    linarith
  · have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((ψ - (α - Real.pi)) / (2 * Real.pi)))
    linarith

/-- Strict supporting-halfspace inequality: if `ψ` is not congruent to `α` modulo `2π`, then
`⟪γ.point ψ, unitOuterNormal α⟫ < γ.h α`. -/
theorem inner_point_unitOuterNormal_lt (γ : SupportConvexCurve) {ψ α : ℝ}
    (h : ¬ ∃ k : ℤ, ψ = α + (k : ℝ) * (2 * Real.pi)) :
    ⟪γ.point ψ, unitOuterNormal α⟫ < γ.h α := by
  obtain ⟨k, hs_mem⟩ := shift_to_Ico_sub_pi_add_pi ψ α
  set s : ℝ := ψ - (k : ℝ) * (2 * Real.pi)
  have hpt_eq : γ.point ψ = γ.point s := by
    conv_lhs => rw [show ψ = s + (k : ℝ) * (2 * Real.pi) by dsimp [s]; ring]
    exact γ.periodic_point.int_mul k s
  rw [hpt_eq]
  have hs_ne : s ≠ α := fun heq ↦ h ⟨k, by dsimp [s] at heq; linarith⟩
  let φ : ℝ → ℝ := fun t ↦ ⟪γ.point t, unitOuterNormal α⟫
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (γ.radiusOfCurvature t * Real.sin (α - t)) t := fun t ↦ by
    have hd := (γ.hasDerivAt_point t).inner ℝ (hasDerivAt_const t (unitOuterNormal α))
    refine hd.congr_deriv ?_
    simp only [inner_zero_right, zero_add, real_inner_smul_left, inner_unitTangent_unitOuterNormal]
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt
  change φ s < γ.h α
  rw [← γ.inner_point_unitOuterNormal_self α]
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt
  · have hmono : StrictMonoOn φ (Set.Icc s α) :=
      strictMonoOn_of_deriv_pos (convex_Icc s α) hφ_cont.continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hφ_deriv t).deriv]
        exact mul_pos (γ.radiusOfCurvature_pos t)
          (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.2) (by linarith [hs_mem.1, ht.1]))
    exact hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  · have hanti : StrictAntiOn φ (Set.Icc α s) :=
      strictAntiOn_of_deriv_neg (convex_Icc α s) hφ_cont.continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hφ_deriv t).deriv]
        have hsin : Real.sin (α - t) < 0 := by
          rw [show α - t = -(t - α) by ring, Real.sin_neg]
          exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
            (sub_pos.mpr ht.1) (by linarith [hs_mem.2, ht.2]))
        exact mul_neg_of_pos_of_neg (γ.radiusOfCurvature_pos t) hsin
    exact hanti (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt

/-- Supporting-halfspace inequality: every curve point satisfies `⟪γ.point ψ, u(α)⟫ ≤ γ.h α`. -/
theorem inner_point_unitOuterNormal_le (γ : SupportConvexCurve) (ψ α : ℝ) :
    ⟪γ.point ψ, unitOuterNormal α⟫ ≤ γ.h α := by
  by_cases h : ∃ k : ℤ, ψ = α + (k : ℝ) * (2 * Real.pi)
  · obtain ⟨k, rfl⟩ := h
    rw [γ.periodic_point.int_mul k α, γ.inner_point_unitOuterNormal_self α]
  · exact (γ.inner_point_unitOuterNormal_lt h).le

/-- Every curve point `γ.point ψ` belongs to the enclosed convex body `γ.body`. -/
theorem point_mem_body (γ : SupportConvexCurve) (ψ : ℝ) : γ.point ψ ∈ γ.body :=
  fun α ↦ γ.inner_point_unitOuterNormal_le ψ α

/-- The support parametrization `γ.point` is injective on `[0, 2π)`. -/
theorem point_injOn (γ : SupportConvexCurve) : Set.InjOn γ.point (Set.Ico 0 (2 * Real.pi)) := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ hEq
  by_contra hne
  have hnot : ¬ ∃ k : ℤ, ψ₁ = ψ₂ + (k : ℝ) * (2 * Real.pi) := by
    rintro ⟨k, hk⟩
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hk_lt : k < 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right (by linarith [hψ₁.2, hψ₂.1] :
        (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi)) h2pi.le
    have hk_gt : -1 < k := by
      exact_mod_cast lt_of_mul_lt_mul_right (by linarith [hψ₁.1, hψ₂.2] :
        (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi)) h2pi.le
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero] at hk
    exact hne hk
  have hlt := γ.inner_point_unitOuterNormal_lt hnot
  rw [hEq, γ.inner_point_unitOuterNormal_self ψ₂] at hlt
  exact lt_irrefl _ hlt

/-- The supremum of `⟪x, unitOuterNormal ψ⟫` over the curve `Set.range γ.point` equals `γ.h ψ`. -/
theorem sSup_inner_range_point_eq_h (γ : SupportConvexCurve) (ψ : ℝ) :
    sSup ((fun x ↦ ⟪x, unitOuterNormal ψ⟫) '' Set.range γ.point) = γ.h ψ := by
  have hbdd : BddAbove ((fun x ↦ ⟪x, unitOuterNormal ψ⟫) '' Set.range γ.point) := by
    refine ⟨γ.h ψ, ?_⟩
    rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
    exact γ.inner_point_unitOuterNormal_le α ψ
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨γ.h ψ, γ.point ψ, ⟨ψ, rfl⟩, γ.inner_point_unitOuterNormal_self ψ⟩ ?_
    rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
    exact γ.inner_point_unitOuterNormal_le α ψ
  · exact le_csSup hbdd ⟨γ.point ψ, ⟨ψ, rfl⟩, γ.inner_point_unitOuterNormal_self ψ⟩

/-- The supremum of `⟪x, unitOuterNormal ψ⟫` over the convex body `γ.body` equals `γ.h ψ`. -/
theorem sSup_inner_body_eq_h (γ : SupportConvexCurve) (ψ : ℝ) :
    sSup ((fun x ↦ ⟪x, unitOuterNormal ψ⟫) '' γ.body) = γ.h ψ := by
  have hbdd : BddAbove ((fun x ↦ ⟪x, unitOuterNormal ψ⟫) '' γ.body) := by
    refine ⟨γ.h ψ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx ψ
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨γ.h ψ, γ.point ψ, γ.point_mem_body ψ, γ.inner_point_unitOuterNormal_self ψ⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx ψ
  · exact le_csSup hbdd ⟨γ.point ψ, γ.point_mem_body ψ, γ.inner_point_unitOuterNormal_self ψ⟩

/-! ### Part 5: Central Symmetry and Circle Characterizations -/

/-- A curve is centrally symmetric if and only if shifting the normal angle by `π` negates the
boundary point. -/
theorem isCentrallySymmetric_iff_point_add_pi_eq_neg (γ : SupportConvexCurve) :
    γ.IsCentrallySymmetric ↔ ∀ ψ, γ.point (ψ + Real.pi) = -γ.point ψ := by
  constructor
  · intro hcs ψ
    have hd_per : Function.Periodic (deriv γ.h) Real.pi := periodic_deriv hcs
    rw [point_apply, point_apply, hcs ψ, hd_per ψ, unitOuterNormal_add_pi, unitTangent_add_pi,
      smul_neg, smul_neg, neg_add]
  · intro hpt ψ
    have h1 := congrArg (fun x ↦ ⟪x, unitOuterNormal (ψ + Real.pi)⟫) (hpt ψ)
    rw [γ.inner_point_unitOuterNormal_self (ψ + Real.pi), unitOuterNormal_add_pi,
      inner_neg_left, inner_neg_right, neg_neg, γ.inner_point_unitOuterNormal_self ψ] at h1
    exact h1

/-- A curve is centrally symmetric if and only if its convex body is symmetric under `x ↦ -x`. -/
theorem isCentrallySymmetric_iff_neg_mem_body (γ : SupportConvexCurve) :
    γ.IsCentrallySymmetric ↔ ∀ x, x ∈ γ.body ↔ -x ∈ γ.body := by
  constructor
  · intro hcs x
    have hdir : ∀ y ∈ γ.body, -y ∈ γ.body := fun y hy ψ ↦ by
      rw [inner_neg_left, ← inner_neg_right, ← unitOuterNormal_add_pi, ← hcs ψ]
      exact hy (ψ + Real.pi)
    exact ⟨hdir x, fun hneg ↦ by simpa using hdir (-x) hneg⟩
  · intro hsym ψ
    have hle : ∀ α, γ.h α ≤ γ.h (α + Real.pi) := fun α ↦ by
      have hneg : -γ.point α ∈ γ.body := (hsym (γ.point α)).mp (γ.point_mem_body α)
      have h1 := hneg (α + Real.pi)
      rw [unitOuterNormal_add_pi, inner_neg_left, inner_neg_right, neg_neg,
        γ.inner_point_unitOuterNormal_self α] at h1
      exact h1
    have h2 : γ.h (ψ + Real.pi) ≤ γ.h ψ := by
      have hstep := hle (ψ + Real.pi)
      rw [show ψ + Real.pi + Real.pi = ψ + 2 * Real.pi by ring, γ.periodic_h ψ] at hstep
      exact hstep
    exact le_antisymm h2 (hle ψ)

/-- A support-parametrized curve is a circle if and only if its support function has the first-mode
trigonometric form `r + a cos ψ + b sin ψ` with `r > 0`. -/
theorem isCircle_iff_exists_affine_trig (γ : SupportConvexCurve) :
    γ.IsCircle ↔
      ∃ a b r : ℝ, 0 < r ∧ ∀ ψ, γ.h ψ = r + a * Real.cos ψ + b * Real.sin ψ := by
  constructor
  · rintro ⟨c, r, _, hsph⟩
    have hsq_const : ∀ ψ, ⟪γ.point ψ - c, γ.point ψ - c⟫ = r ^ 2 := fun ψ ↦ by
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, Metric.mem_sphere.mp (hsph ψ)]
    have horth : ∀ ψ, ⟪γ.point ψ - c, unitTangent ψ⟫ = 0 := fun ψ ↦ by
      have hd_const : HasDerivAt (fun t ↦ ⟪γ.point t - c, γ.point t - c⟫) 0 ψ := by
        rw [show (fun t ↦ ⟪γ.point t - c, γ.point t - c⟫) = fun _ ↦ r ^ 2 from funext hsq_const]
        exact hasDerivAt_const ψ (r ^ 2)
      have hd_calc : HasDerivAt (fun t ↦ ⟪γ.point t - c, γ.point t - c⟫)
          (2 * γ.radiusOfCurvature ψ * ⟪γ.point ψ - c, unitTangent ψ⟫) ψ := by
        have hsub : HasDerivAt (fun t ↦ γ.point t - c)
            (γ.radiusOfCurvature ψ • unitTangent ψ) ψ :=
          (γ.hasDerivAt_point ψ).sub_const c
        refine (hsub.inner ℝ hsub).congr_deriv ?_
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (unitTangent ψ)]
        ring
      have h0 := hd_calc.unique hd_const
      have hpos : 0 < 2 * γ.radiusOfCurvature ψ :=
        mul_pos two_pos (γ.radiusOfCurvature_pos ψ)
      exact (mul_eq_zero.mp h0).resolve_left hpos.ne'
    let s : ℝ → ℝ := fun ψ ↦ ⟪γ.point ψ - c, unitOuterNormal ψ⟫
    have hs_deriv : ∀ ψ, HasDerivAt s 0 ψ := fun ψ ↦ by
      have hsub : HasDerivAt (fun t ↦ γ.point t - c)
          (γ.radiusOfCurvature ψ • unitTangent ψ) ψ :=
        (γ.hasDerivAt_point ψ).sub_const c
      refine (hsub.inner ℝ (hasDerivAt_unitOuterNormal ψ)).congr_deriv ?_
      rw [horth ψ, zero_add, real_inner_smul_left, real_inner_comm,
        inner_unitOuterNormal_unitTangent, mul_zero]
    have hs_const : ∀ ψ, s ψ = s 0 :=
      fun ψ ↦ is_const_of_deriv_eq_zero
        (fun t ↦ (hs_deriv t).differentiableAt) (fun t ↦ (hs_deriv t).deriv) ψ 0
    have h_eq : ∀ ψ, γ.h ψ = s 0 + c.ofLp 0 * Real.cos ψ + c.ofLp 1 * Real.sin ψ := fun ψ ↦ by
      have hs := hs_const ψ
      dsimp only [s] at hs
      rw [inner_sub_left, γ.inner_point_unitOuterNormal_self ψ, euclideanFinTwo_inner_eq,
        unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one] at hs
      linarith
    have hs0_eq : s 0 = γ.radiusOfCurvature 0 := by
      have hd1 : ∀ ψ, HasDerivAt γ.h (-c.ofLp 0 * Real.sin ψ + c.ofLp 1 * Real.cos ψ) ψ :=
        fun ψ ↦ by
          rw [show γ.h = fun t ↦ s 0 + c.ofLp 0 * Real.cos t + c.ofLp 1 * Real.sin t from
            funext h_eq]
          exact (((Real.hasDerivAt_cos ψ).const_mul (c.ofLp 0)).const_add (s 0)).add
            ((Real.hasDerivAt_sin ψ).const_mul (c.ofLp 1)) |>.congr_deriv (by ring)
      have hd1_eq : deriv γ.h = fun t ↦ -c.ofLp 0 * Real.sin t + c.ofLp 1 * Real.cos t :=
        funext fun t ↦ (hd1 t).deriv
      have hd2 : HasDerivAt (deriv γ.h) (-c.ofLp 0 * Real.cos 0 - c.ofLp 1 * Real.sin 0) 0 := by
        rw [hd1_eq]
        exact ((Real.hasDerivAt_sin 0).const_mul (-c.ofLp 0)).add
          ((Real.hasDerivAt_cos 0).const_mul (c.ofLp 1)) |>.congr_deriv (by ring)
      rw [radiusOfCurvature_apply, h_eq 0, hd2.deriv]
      ring
    exact ⟨c.ofLp 0, c.ofLp 1, s 0, hs0_eq ▸ γ.radiusOfCurvature_pos 0, h_eq⟩
  · rintro ⟨a, b, r, hr, h_eq⟩
    refine ⟨WithLp.toLp 2 ![a, b], r, hr, fun ψ ↦ ?_⟩
    have hd : HasDerivAt γ.h (-a * Real.sin ψ + b * Real.cos ψ) ψ := by
      rw [show γ.h = fun t ↦ r + a * Real.cos t + b * Real.sin t from funext h_eq]
      exact (((Real.hasDerivAt_cos ψ).const_mul a).const_add r).add
        ((Real.hasDerivAt_sin ψ).const_mul b) |>.congr_deriv (by ring)
    have hdiff : γ.point ψ - WithLp.toLp 2 ![a, b] = r • unitOuterNormal ψ := by
      refine euclideanFinTwo_ext ?_ ?_
      · simp only [PiLp.sub_apply, point_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          unitOuterNormal_ofLp_zero, unitTangent_ofLp_zero, Matrix.cons_val_zero,
          h_eq ψ, hd.deriv]
        have hcs := Real.sin_sq_add_cos_sq ψ
        linear_combination a * hcs
      · simp only [PiLp.sub_apply, point_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          unitOuterNormal_ofLp_one, unitTangent_ofLp_one, Matrix.cons_val_one,
          Matrix.cons_val_zero, h_eq ψ, hd.deriv]
        have hcs := Real.sin_sq_add_cos_sq ψ
        linear_combination b * hcs
    rw [Metric.mem_sphere, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hr.le,
      norm_unitOuterNormal, mul_one]

/-- A centrally symmetric curve is a circle if and only if its support function is a positive
constant. -/
theorem IsCentrallySymmetric.isCircle_iff_const {γ : SupportConvexCurve}
    (hcs : γ.IsCentrallySymmetric) :
    γ.IsCircle ↔ ∃ r : ℝ, 0 < r ∧ ∀ ψ, γ.h ψ = r := by
  rw [isCircle_iff_exists_affine_trig]
  constructor
  · rintro ⟨a, b, r, hr, h_eq⟩
    have ha : a = 0 := by
      have h0 := hcs 0
      rw [zero_add, h_eq Real.pi, h_eq 0, Real.cos_pi, Real.sin_pi, Real.cos_zero,
        Real.sin_zero] at h0
      linarith
    have hb : b = 0 := by
      have h1 := hcs (Real.pi / 2)
      rw [h_eq (Real.pi / 2 + Real.pi), h_eq (Real.pi / 2), Real.cos_add_pi, Real.sin_add_pi,
        Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
      linarith
    exact ⟨r, hr, fun ψ ↦ by rw [h_eq ψ, ha, hb]; ring⟩
  · rintro ⟨r, hr, h_eq⟩
    exact ⟨0, 0, r, hr, fun ψ ↦ by rw [h_eq ψ]; ring⟩

/-- A centrally symmetric curve is a circle if and only if `deriv γ.h` vanishes identically. -/
theorem IsCentrallySymmetric.isCircle_iff_deriv_eq_zero {γ : SupportConvexCurve}
    (hcs : γ.IsCentrallySymmetric) :
    γ.IsCircle ↔ ∀ ψ, deriv γ.h ψ = 0 := by
  rw [hcs.isCircle_iff_const]
  constructor
  · rintro ⟨r, _, h_eq⟩ ψ
    rw [show γ.h = fun _ ↦ r from funext h_eq]
    exact deriv_const ψ r
  · intro hd
    have hconst : ∀ ψ, γ.h ψ = γ.h 0 := fun ψ ↦
      is_const_of_deriv_eq_zero γ.differentiable_h hd ψ 0
    have hdd0 : deriv (deriv γ.h) 0 = 0 := by
      rw [show deriv γ.h = fun _ ↦ (0 : ℝ) from funext hd]
      exact deriv_const 0 0
    have hr_pos : 0 < γ.h 0 := by
      have hpos := γ.radiusOfCurvature_pos 0
      rw [hdd0, add_zero] at hpos
      exact hpos
    exact ⟨γ.h 0, hr_pos, hconst⟩

/-! ### Part 6: Perimeter and Area Identities -/

/-- Cauchy's perimeter formula: `γ.perimeter = ∫₀²π ‖deriv γ.point ψ‖ dψ`. -/
theorem perimeter_eq_integral_norm_deriv (γ : SupportConvexCurve) :
    γ.perimeter = ∫ ψ in (0 : ℝ)..(2 * Real.pi), ‖deriv γ.point ψ‖ := by
  have hint_dd : ∫ ψ in (0 : ℝ)..(2 * Real.pi), deriv (deriv γ.h) ψ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ψ _ ↦ (γ.differentiable_deriv_h ψ).hasDerivAt)
      (γ.continuous_deriv_deriv_h.intervalIntegrable 0 (2 * Real.pi))]
    have hper := γ.periodic_deriv_h 0
    rw [zero_add] at hper
    linarith
  have hrew : (fun ψ ↦ ‖deriv γ.point ψ‖) = fun ψ ↦ γ.h ψ + deriv (deriv γ.h) ψ :=
    funext fun ψ ↦ by rw [γ.norm_deriv_point ψ, radiusOfCurvature_apply]
  rw [hrew, intervalIntegral.integral_add
    (γ.continuous_h.intervalIntegrable 0 (2 * Real.pi))
    (γ.continuous_deriv_deriv_h.intervalIntegrable 0 (2 * Real.pi)),
    hint_dd, add_zero, perimeter_def]

/-- The perimeter of a support-parametrized strictly convex curve is strictly positive. -/
theorem perimeter_pos (γ : SupportConvexCurve) : 0 < γ.perimeter := by
  rw [perimeter_eq_integral_norm_deriv]
  have hrew : (fun ψ ↦ ‖deriv γ.point ψ‖) = γ.radiusOfCurvature :=
    funext γ.norm_deriv_point
  rw [hrew]
  exact intervalIntegral.integral_pos (by positivity)
    γ.continuous_radiusOfCurvature.continuousOn
    (fun ψ _ ↦ (γ.radiusOfCurvature_pos ψ).le)
    ⟨0, left_mem_Icc.mpr (by positivity), γ.radiusOfCurvature_pos 0⟩

/-- Green's area formula: `γ.area` equals `(1 / 2) ∫₀²π (γ₀ γ'₁ - γ₁ γ'₀) dψ`. -/
theorem area_eq_half_integral_cross (γ : SupportConvexCurve) :
    γ.area = (1 / 2 : ℝ) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      ((γ.point ψ).ofLp 0 * (deriv γ.point ψ).ofLp 1 -
        (γ.point ψ).ofLp 1 * (deriv γ.point ψ).ofLp 0) := by
  have hcross : ∀ ψ,
      (γ.point ψ).ofLp 0 * (deriv γ.point ψ).ofLp 1 -
        (γ.point ψ).ofLp 1 * (deriv γ.point ψ).ofLp 0 =
      γ.h ψ * γ.radiusOfCurvature ψ := fun ψ ↦ by
    rw [deriv_point]
    simp only [point_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one,
      unitTangent_ofLp_zero, unitTangent_ofLp_one]
    have hcs := Real.sin_sq_add_cos_sq ψ
    linear_combination γ.h ψ * γ.radiusOfCurvature ψ * hcs
  have hrew : (fun ψ ↦ (γ.point ψ).ofLp 0 * (deriv γ.point ψ).ofLp 1 -
      (γ.point ψ).ofLp 1 * (deriv γ.point ψ).ofLp 0) =
      fun ψ ↦ (γ.h ψ ^ 2 - deriv γ.h ψ ^ 2) +
        (deriv γ.h ψ ^ 2 + γ.h ψ * deriv (deriv γ.h) ψ) :=
    funext fun ψ ↦ by rw [hcross ψ, radiusOfCurvature_apply]; ring
  have hint_prod : ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (deriv γ.h ψ ^ 2 + γ.h ψ * deriv (deriv γ.h) ψ) = 0 := by
    have hd : ∀ ψ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ γ.h t * deriv γ.h t)
          (deriv γ.h ψ ^ 2 + γ.h ψ * deriv (deriv γ.h) ψ) ψ := fun ψ _ ↦
      ((γ.differentiable_h ψ).hasDerivAt.mul (γ.differentiable_deriv_h ψ).hasDerivAt).congr_deriv
        (by ring)
    have hcont : Continuous (fun ψ ↦ deriv γ.h ψ ^ 2 + γ.h ψ * deriv (deriv γ.h) ψ) :=
      (γ.continuous_deriv_h.pow 2).add (γ.continuous_h.mul γ.continuous_deriv_deriv_h)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    have h1 := γ.periodic_h 0
    have h2 := γ.periodic_deriv_h 0
    rw [zero_add] at h1 h2
    rw [h1, h2, sub_self]
  have hcont1 : Continuous (fun ψ ↦ γ.h ψ ^ 2 - deriv γ.h ψ ^ 2) :=
    (γ.continuous_h.pow 2).sub (γ.continuous_deriv_h.pow 2)
  have hcont2 : Continuous (fun ψ ↦ deriv γ.h ψ ^ 2 + γ.h ψ * deriv (deriv γ.h) ψ) :=
    (γ.continuous_deriv_h.pow 2).add (γ.continuous_h.mul γ.continuous_deriv_deriv_h)
  rw [area_def, hrew, intervalIntegral.integral_add (hcont1.intervalIntegrable _ _)
    (hcont2.intervalIntegrable _ _), hint_prod, add_zero]

/-- The area enclosed by a support-parametrized strictly convex curve is strictly positive. -/
theorem area_pos (γ : SupportConvexCurve) : 0 < γ.area := by
  let c : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (γ.point 0 + γ.point Real.pi)
  let l : ℝ → ℝ := fun ψ ↦ ⟪c, unitOuterNormal ψ⟫
  let l' : ℝ → ℝ := fun ψ ↦ ⟪c, unitTangent ψ⟫
  have hl_d : ∀ ψ, HasDerivAt l (l' ψ) ψ := fun ψ ↦
    ((hasDerivAt_const ψ c).inner ℝ (hasDerivAt_unitOuterNormal ψ)).congr_deriv (by simp [l'])
  have hl'_d : ∀ ψ, HasDerivAt l' (-l ψ) ψ := fun ψ ↦
    ((hasDerivAt_const ψ c).inner ℝ (hasDerivAt_unitTangent ψ)).congr_deriv
      (by simp [l, inner_neg_right])
  have hl_per : Function.Periodic l (2 * Real.pi) := fun ψ ↦ by
    simp [l, unitOuterNormal_add_two_pi]
  have hl'_per : Function.Periodic l' (2 * Real.pi) := fun ψ ↦ by
    simp [l', unitTangent_add_two_pi]
  have hl_cont : Continuous l := continuous_const.inner continuous_unitOuterNormal
  have hhc_pos : ∀ ψ, 0 < γ.h ψ - l ψ := fun ψ ↦ by
    have h0_le : ⟪γ.point 0, unitOuterNormal ψ⟫ ≤ γ.h ψ := γ.inner_point_unitOuterNormal_le 0 ψ
    have hpi_le : ⟪γ.point Real.pi, unitOuterNormal ψ⟫ ≤ γ.h ψ :=
      γ.inner_point_unitOuterNormal_le Real.pi ψ
    have hl_eq : l ψ = (1 / 2 : ℝ) *
        (⟪γ.point 0, unitOuterNormal ψ⟫ + ⟪γ.point Real.pi, unitOuterNormal ψ⟫) := by
      dsimp only [l, c]
      rw [real_inner_smul_left, inner_add_left]
    rw [hl_eq]
    by_cases h0 : ∃ k : ℤ, (0 : ℝ) = ψ + (k : ℝ) * (2 * Real.pi)
    · have hnot : ¬ ∃ m : ℤ, Real.pi = ψ + (m : ℝ) * (2 * Real.pi) := by
        obtain ⟨k, hk⟩ := h0
        rintro ⟨m, hm⟩
        have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
        have heq : (1 : ℝ) = 2 * ((m - k : ℤ) : ℝ) := by push_cast; nlinarith
        have h1 : (1 : ℤ) = 2 * (m - k) := by exact_mod_cast heq
        omega
      linarith [γ.inner_point_unitOuterNormal_lt hnot]
    · linarith [γ.inner_point_unitOuterNormal_lt h0]
  have hshift_eq : ∫ ψ in (0 : ℝ)..(2 * Real.pi), (γ.h ψ ^ 2 - deriv γ.h ψ ^ 2) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), ((γ.h ψ - l ψ) * γ.radiusOfCurvature ψ) := by
    let F : ℝ → ℝ := fun ψ ↦ (γ.h ψ - l ψ) * deriv γ.h ψ + γ.h ψ * l' ψ
    have hF_d : ∀ ψ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F ((γ.h ψ - l ψ) * γ.radiusOfCurvature ψ -
          (γ.h ψ ^ 2 - deriv γ.h ψ ^ 2)) ψ := fun ψ _ ↦ by
      have hd1 := ((γ.differentiable_h ψ).hasDerivAt.sub (hl_d ψ)).mul
        (γ.differentiable_deriv_h ψ).hasDerivAt
      have hd2 := (γ.differentiable_h ψ).hasDerivAt.mul (hl'_d ψ)
      refine (hd1.add hd2).congr_deriv ?_
      change (deriv γ.h ψ - l' ψ) * deriv γ.h ψ + (γ.h ψ - l ψ) * deriv (deriv γ.h) ψ +
          (deriv γ.h ψ * l' ψ + γ.h ψ * (-l ψ)) =
        (γ.h ψ - l ψ) * γ.radiusOfCurvature ψ - (γ.h ψ ^ 2 - deriv γ.h ψ ^ 2)
      rw [radiusOfCurvature_apply]
      ring
    have hcont_diff : Continuous
        (fun ψ ↦ (γ.h ψ - l ψ) * γ.radiusOfCurvature ψ - (γ.h ψ ^ 2 - deriv γ.h ψ ^ 2)) :=
      ((γ.continuous_h.sub hl_cont).mul γ.continuous_radiusOfCurvature).sub
        ((γ.continuous_h.pow 2).sub (γ.continuous_deriv_h.pow 2))
    have hint0 : ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ((γ.h ψ - l ψ) * γ.radiusOfCurvature ψ - (γ.h ψ ^ 2 - deriv γ.h ψ ^ 2)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d (hcont_diff.intervalIntegrable _ _)]
      have h1 := γ.periodic_h 0
      have h2 := γ.periodic_deriv_h 0
      have h3 := hl_per 0
      have h4 := hl'_per 0
      rw [zero_add] at h1 h2 h3 h4
      dsimp only [F]
      rw [h1, h2, h3, h4, sub_self]
    have hsub := intervalIntegral.integral_sub (μ := volume)
      (((γ.continuous_h.sub hl_cont).mul γ.continuous_radiusOfCurvature).intervalIntegrable
        0 (2 * Real.pi))
      (((γ.continuous_h.pow 2).sub (γ.continuous_deriv_h.pow 2)).intervalIntegrable
        0 (2 * Real.pi))
    exact (sub_eq_zero.mp (hsub.symm.trans hint0)).symm
  rw [area_def, hshift_eq]
  have hint_pos : 0 < ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      ((γ.h ψ - l ψ) * γ.radiusOfCurvature ψ) :=
    intervalIntegral.integral_pos (by positivity)
      ((γ.continuous_h.sub hl_cont).mul γ.continuous_radiusOfCurvature).continuousOn
      (fun ψ _ ↦ (mul_pos (hhc_pos ψ) (γ.radiusOfCurvature_pos ψ)).le)
      ⟨0, left_mem_Icc.mpr (by positivity), mul_pos (hhc_pos 0) (γ.radiusOfCurvature_pos 0)⟩
  positivity

/-! ### Part 7: Minimal Curvature and Blaschke's Rolling Disk Theorem -/

/-- The minimum curvature `γ.minCurvature` is strictly positive. -/
theorem minCurvature_pos (γ : SupportConvexCurve) : 0 < γ.minCurvature := by
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, left_mem_Icc.mpr (by positivity)⟩
  obtain ⟨ψ₀, hψ₀_mem, hψ₀_min⟩ :=
    isCompact_Icc.exists_isMinOn hne γ.continuous_curvature.continuousOn
  have hbdd : BddBelow (γ.curvature '' Set.Icc 0 (2 * Real.pi)) := by
    refine ⟨γ.curvature ψ₀, ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hψ₀_min hψ
  have heq : γ.minCurvature = γ.curvature ψ₀ := by
    rw [minCurvature_def]
    refine le_antisymm (csInf_le hbdd ⟨ψ₀, hψ₀_mem, rfl⟩) (le_csInf (hne.image _) ?_)
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hψ₀_min hψ
  rw [heq, curvature_apply]
  exact inv_pos.mpr (γ.radiusOfCurvature_pos ψ₀)

/-- Every curvature value `γ.curvature ψ` is at least `γ.minCurvature`. -/
theorem minCurvature_le_curvature (γ : SupportConvexCurve) (ψ : ℝ) :
    γ.minCurvature ≤ γ.curvature ψ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊ψ / (2 * Real.pi)⌋
  set s : ℝ := ψ - (k : ℝ) * (2 * Real.pi)
  have hs_mem : s ∈ Set.Icc 0 (2 * Real.pi) := by
    have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (ψ / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (ψ / (2 * Real.pi)))
    exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hcurv_eq : γ.curvature ψ = γ.curvature s := by
    conv_lhs => rw [show ψ = s + (k : ℝ) * (2 * Real.pi) by dsimp [s]; ring]
    exact γ.periodic_curvature.int_mul k s
  have hbdd : BddBelow (γ.curvature '' Set.Icc 0 (2 * Real.pi)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact (inv_pos.mpr (γ.radiusOfCurvature_pos t)).le
  rw [hcurv_eq, minCurvature_def]
  exact csInf_le hbdd ⟨s, hs_mem, rfl⟩

/-- The radius of curvature is uniformly bounded above by `γ.minCurvature⁻¹`. -/
theorem radiusOfCurvature_le_inv_minCurvature (γ : SupportConvexCurve) (ψ : ℝ) :
    γ.radiusOfCurvature ψ ≤ γ.minCurvature⁻¹ := by
  have h := γ.minCurvature_le_curvature ψ
  rw [curvature_apply] at h
  have h1 := inv_anti₀ γ.minCurvature_pos h
  rwa [inv_inv] at h1

/-- **Blaschke's rolling disk theorem**: for every angle `ψ₀`, the enclosed convex body `γ.body`
is contained in the closed disk of radius `γ.minCurvature⁻¹` tangent to `γ` at `γ.point ψ₀`. -/
theorem body_subset_rollingDisk (γ : SupportConvexCurve) (ψ₀ : ℝ) :
    γ.body ⊆
      Metric.closedBall (γ.point ψ₀ - γ.minCurvature⁻¹ • unitOuterNormal ψ₀)
        γ.minCurvature⁻¹ := by
  set R : ℝ := γ.minCurvature⁻¹
  set c : EuclideanSpace ℝ (Fin 2) := γ.point ψ₀ - R • unitOuterNormal ψ₀
  let u : ℝ → ℝ := fun α ↦ R + ⟪c, unitOuterNormal α⟫ - γ.h α
  let u' : ℝ → ℝ := fun α ↦ ⟪c, unitTangent α⟫ - deriv γ.h α
  have hu_d : ∀ α, HasDerivAt u (u' α) α := fun α ↦
    (((hasDerivAt_const α c).inner ℝ (hasDerivAt_unitOuterNormal α)).const_add R).sub
      (γ.differentiable_h α).hasDerivAt |>.congr_deriv (by simp [u'])
  have hu'_d : ∀ α, HasDerivAt u' (-⟪c, unitOuterNormal α⟫ - deriv (deriv γ.h) α) α :=
    fun α ↦ ((hasDerivAt_const α c).inner ℝ (hasDerivAt_unitTangent α)).sub
      (γ.differentiable_deriv_h α).hasDerivAt |>.congr_deriv (by simp [inner_neg_right])
  have hu_0 : u ψ₀ = 0 := by
    dsimp only [u, c]
    rw [inner_sub_left, real_inner_smul_left, γ.inner_point_unitOuterNormal_self ψ₀,
      inner_unitOuterNormal_unitOuterNormal, sub_self, Real.cos_zero, mul_one]
    ring
  have hu'_0 : u' ψ₀ = 0 := by
    dsimp only [u', c]
    rw [inner_sub_left, real_inner_smul_left, point_apply, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_unitOuterNormal_unitTangent, inner_unitTangent_unitTangent,
      sub_self, Real.cos_zero]
    ring
  have hu_per : Function.Periodic u (2 * Real.pi) := fun α ↦ by
    simp only [u, unitOuterNormal_add_two_pi, γ.periodic_h α]
  have hu_eq_int : ∀ α : ℝ,
      u α = ∫ t in ψ₀..α, (R - γ.radiusOfCurvature t) * Real.sin (α - t) := fun α ↦ by
    let F : ℝ → ℝ := fun t ↦ u' t * Real.sin (α - t) + u t * Real.cos (α - t)
    have hF_d : ∀ t ∈ Set.uIcc ψ₀ α,
        HasDerivAt F ((R - γ.radiusOfCurvature t) * Real.sin (α - t)) t := fun t _ ↦ by
      have hsub : HasDerivAt (fun s : ℝ ↦ α - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub α
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (α - s)) (-Real.cos (α - t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (α - t)).comp t hsub
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (α - s)) (Real.sin (α - t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cos (α - t)).comp t hsub
      refine (((hu'_d t).mul hsin).add ((hu_d t).mul hcos)).congr_deriv ?_
      dsimp only [u]
      rw [radiusOfCurvature_apply]
      ring
    have hcont : Continuous (fun t ↦ (R - γ.radiusOfCurvature t) * Real.sin (α - t)) :=
      (continuous_const.sub γ.continuous_radiusOfCurvature).mul
        (Real.continuous_sin.comp (continuous_const.sub continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d (hcont.intervalIntegrable _ _)]
    simp [F, hu_0, hu'_0]
  have hu_nonneg : ∀ α : ℝ, 0 ≤ u α := fun α ↦ by
    obtain ⟨k, hs_mem⟩ := shift_to_Ico_sub_pi_add_pi α ψ₀
    set s : ℝ := α - (k : ℝ) * (2 * Real.pi)
    have hus : u α = u s := by
      conv_lhs => rw [show α = s + (k : ℝ) * (2 * Real.pi) by dsimp [s]; ring]
      exact hu_per.int_mul k s
    rw [hus, hu_eq_int s]
    rcases le_total ψ₀ s with hle | hge
    · refine intervalIntegral.integral_nonneg hle fun t ht ↦ mul_nonneg
        (sub_nonneg.mpr (γ.radiusOfCurvature_le_inv_minCurvature t))
        (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2) (by linarith [hs_mem.2, ht.1]))
    · rw [intervalIntegral.integral_symm s ψ₀, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hge fun t ht ↦ ?_
      have hsin : -((R - γ.radiusOfCurvature t) * Real.sin (s - t)) =
          (R - γ.radiusOfCurvature t) * Real.sin (t - s) := by
        rw [show s - t = -(t - s) by ring, Real.sin_neg]
        ring
      rw [hsin]
      exact mul_nonneg (sub_nonneg.mpr (γ.radiusOfCurvature_le_inv_minCurvature t))
        (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.1) (by linarith [hs_mem.1, ht.2]))
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  obtain ⟨α, hα⟩ := exists_inner_unitOuterNormal_eq_norm (x - c)
  rw [← hα, inner_sub_left]
  have h1 : ⟪x, unitOuterNormal α⟫ ≤ γ.h α := hx α
  have h2 : 0 ≤ u α := hu_nonneg α
  dsimp only [u] at h2
  linarith

/-- The diameter of a support-parametrized convex curve is at most `2 / γ.minCurvature`. -/
theorem diameter_le_two_div_minCurvature (γ : SupportConvexCurve) :
    γ.diameter ≤ 2 / γ.minCurvature := by
  rw [diameter_def]
  have hnonneg : 0 ≤ 2 / γ.minCurvature := div_nonneg (by norm_num) γ.minCurvature_pos.le
  refine Metric.diam_le_of_forall_dist_le hnonneg ?_
  rintro x ⟨ψ₁, rfl⟩ y ⟨ψ₂, rfl⟩
  set c : EuclideanSpace ℝ (Fin 2) := γ.point 0 - γ.minCurvature⁻¹ • unitOuterNormal 0
  have hx : dist (γ.point ψ₁) c ≤ γ.minCurvature⁻¹ :=
    Metric.mem_closedBall.mp (γ.body_subset_rollingDisk 0 (γ.point_mem_body ψ₁))
  have hy : dist (γ.point ψ₂) c ≤ γ.minCurvature⁻¹ :=
    Metric.mem_closedBall.mp (γ.body_subset_rollingDisk 0 (γ.point_mem_body ψ₂))
  calc dist (γ.point ψ₁) (γ.point ψ₂)
      ≤ dist (γ.point ψ₁) c + dist c (γ.point ψ₂) := dist_triangle _ _ _
    _ = dist (γ.point ψ₁) c + dist (γ.point ψ₂) c := by rw [dist_comm c]
    _ ≤ γ.minCurvature⁻¹ + γ.minCurvature⁻¹ := add_le_add hx hy
    _ = 2 / γ.minCurvature := by ring

/-- A centrally symmetric support-parametrized curve has strictly positive support function. -/
theorem IsCentrallySymmetric.h_pos {γ : SupportConvexCurve}
    (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) : 0 < γ.h ψ := by
  have hnot : ¬ ∃ k : ℤ, ψ + Real.pi = ψ + (k : ℝ) * (2 * Real.pi) := by
    rintro ⟨k, hk⟩
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have heq : (1 : ℝ) = 2 * (k : ℝ) := by nlinarith
    have h1 : (1 : ℤ) = 2 * k := by exact_mod_cast heq
    omega
  have hlt := γ.inner_point_unitOuterNormal_lt hnot
  rw [(γ.isCentrallySymmetric_iff_point_add_pi_eq_neg.mp hcs) ψ, inner_neg_left,
    γ.inner_point_unitOuterNormal_self ψ] at hlt
  linarith

/-- For a centrally symmetric curve, `γ.h ψ ≤ γ.diameter / 2`. -/
theorem IsCentrallySymmetric.h_le_half_diameter {γ : SupportConvexCurve}
    (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) : γ.h ψ ≤ γ.diameter / 2 := by
  have hbdd : Bornology.IsBounded (Set.range γ.point) := by
    refine (Metric.isBounded_closedBall (x := γ.point 0 - γ.minCurvature⁻¹ • unitOuterNormal 0)
      (r := γ.minCurvature⁻¹)).subset ?_
    rintro _ ⟨α, rfl⟩
    exact γ.body_subset_rollingDisk 0 (γ.point_mem_body α)
  have hdist : dist (γ.point ψ) (γ.point (ψ + Real.pi)) ≤ γ.diameter := by
    rw [diameter_def]
    exact Metric.dist_le_diam_of_mem hbdd ⟨ψ, rfl⟩ ⟨ψ + Real.pi, rfl⟩
  rw [(γ.isCentrallySymmetric_iff_point_add_pi_eq_neg.mp hcs) ψ, dist_eq_norm, sub_neg_eq_add,
    ← two_smul ℝ (γ.point ψ), norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hdist
  have hcs_norm : γ.h ψ ≤ ‖γ.point ψ‖ := by
    rw [← γ.inner_point_unitOuterNormal_self ψ]
    calc ⟪γ.point ψ, unitOuterNormal ψ⟫
        ≤ ‖γ.point ψ‖ * ‖unitOuterNormal ψ‖ := real_inner_le_norm _ _
      _ = ‖γ.point ψ‖ := by rw [norm_unitOuterNormal, mul_one]
  linarith

/-- For a centrally symmetric curve, `γ.h ψ ≤ γ.minCurvature⁻¹`. -/
theorem IsCentrallySymmetric.h_le_inv_minCurvature {γ : SupportConvexCurve}
    (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) : γ.h ψ ≤ γ.minCurvature⁻¹ := by
  have h1 := hcs.h_le_half_diameter ψ
  have h2 := γ.diameter_le_two_div_minCurvature
  have h3 : 2 / γ.minCurvature / 2 = γ.minCurvature⁻¹ := by ring
  linarith

/-- Second-derivative bound in terms of diameter and minimal curvature for centrally symmetric
curves: `|deriv (deriv γ.h) ψ| ≤ γ.diameter / 2 + γ.minCurvature⁻¹`. -/
theorem IsCentrallySymmetric.abs_deriv_deriv_h_le_half_diameter_add_inv_minCurvature
    {γ : SupportConvexCurve} (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    |deriv (deriv γ.h) ψ| ≤ γ.diameter / 2 + γ.minCurvature⁻¹ := by
  have hpos_h : 0 < γ.h ψ := hcs.h_pos ψ
  have hle_d : γ.h ψ ≤ γ.diameter / 2 := hcs.h_le_half_diameter ψ
  have hpos_ρ : 0 < γ.radiusOfCurvature ψ := γ.radiusOfCurvature_pos ψ
  have hle_R : γ.radiusOfCurvature ψ ≤ γ.minCurvature⁻¹ :=
    γ.radiusOfCurvature_le_inv_minCurvature ψ
  have hpos_R : 0 < γ.minCurvature⁻¹ := inv_pos.mpr γ.minCurvature_pos
  have heq : deriv (deriv γ.h) ψ = γ.radiusOfCurvature ψ - γ.h ψ := by
    rw [radiusOfCurvature_apply]; ring
  rw [heq, abs_le]
  constructor <;> linarith

/-- Second-derivative bound in terms of minimal curvature for centrally symmetric curves:
`|deriv (deriv γ.h) ψ| ≤ 2 / γ.minCurvature`. -/
theorem IsCentrallySymmetric.abs_deriv_deriv_h_le_two_div_minCurvature
    {γ : SupportConvexCurve} (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    |deriv (deriv γ.h) ψ| ≤ 2 / γ.minCurvature := by
  have h1 := hcs.abs_deriv_deriv_h_le_half_diameter_add_inv_minCurvature ψ
  have h2 := γ.diameter_le_two_div_minCurvature
  have h3 : 2 / γ.minCurvature / 2 + γ.minCurvature⁻¹ = 2 / γ.minCurvature := by ring
  linarith

/-! ### Part 8: Isoperimetric Inequality and Equality Rigidity -/

private theorem isoperimetric_defect_eq_two_pi_mul_sub (γ : SupportConvexCurve) :
    γ.perimeter ^ 2 - 4 * Real.pi * γ.area =
      2 * Real.pi *
        ((∫ ψ in (0 : ℝ)..(2 * Real.pi), deriv γ.h ψ ^ 2) -
          ∫ ψ in (0 : ℝ)..(2 * Real.pi),
            (γ.h ψ - ⨍ t in (0 : ℝ)..(2 * Real.pi), γ.h t) ^ 2) := by
  set m : ℝ := ⨍ t in (0 : ℝ)..(2 * Real.pi), γ.h t
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hm_eq : m = γ.perimeter / (2 * Real.pi) := by
    dsimp only [m]
    rw [interval_average_eq, sub_zero, smul_eq_mul, perimeter_def, div_eq_inv_mul]
  have hdev : ∫ ψ in (0 : ℝ)..(2 * Real.pi), (γ.h ψ - m) ^ 2 =
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), γ.h ψ ^ 2) - γ.perimeter ^ 2 / (2 * Real.pi) := by
    have hrew : (fun ψ ↦ (γ.h ψ - m) ^ 2) =
        fun ψ ↦ (γ.h ψ ^ 2 - (2 * m) * γ.h ψ) + m ^ 2 := funext fun ψ ↦ by ring
    have h1 : IntervalIntegrable (fun ψ ↦ γ.h ψ ^ 2) volume 0 (2 * Real.pi) :=
      (γ.continuous_h.pow 2).intervalIntegrable 0 (2 * Real.pi)
    have h2 : IntervalIntegrable (fun ψ ↦ (2 * m) * γ.h ψ) volume 0 (2 * Real.pi) :=
      (continuous_const.mul γ.continuous_h).intervalIntegrable 0 (2 * Real.pi)
    rw [hrew, intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← perimeter_def, hm_eq]
    field_simp [h2pi_ne]
    ring
  have harea : 4 * Real.pi * γ.area =
      2 * Real.pi * ((∫ ψ in (0 : ℝ)..(2 * Real.pi), γ.h ψ ^ 2) -
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), deriv γ.h ψ ^ 2) := by
    have h1 : IntervalIntegrable (fun ψ ↦ γ.h ψ ^ 2) volume 0 (2 * Real.pi) :=
      (γ.continuous_h.pow 2).intervalIntegrable 0 (2 * Real.pi)
    have h2 : IntervalIntegrable (fun ψ ↦ deriv γ.h ψ ^ 2) volume 0 (2 * Real.pi) :=
      (γ.continuous_deriv_h.pow 2).intervalIntegrable 0 (2 * Real.pi)
    rw [area_def, intervalIntegral.integral_sub h1 h2]
    ring
  rw [harea, hdev]
  field_simp [h2pi_ne]
  ring

private theorem absCont_h (γ : SupportConvexCurve) :
    AbsolutelyContinuousOnInterval γ.h 0 (2 * Real.pi) :=
  γ.continuous_h.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    Set.countable_empty
    (fun t _ ↦ (γ.differentiable_h t).hasDerivAt)
    (γ.continuous_deriv_h.intervalIntegrable 0 (2 * Real.pi))

private theorem memLp_deriv_h (γ : SupportConvexCurve) :
    MemLp (deriv γ.h) 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
  γ.continuous_deriv_h.continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self 2

/-- **Planar isoperimetric inequality**: `L² - 4πA ≥ 0` for every support-parametrized `C²`
strictly convex closed planar curve. -/
theorem isoperimetric_defect_nonneg (γ : SupportConvexCurve) :
    0 ≤ γ.perimeter ^ 2 - 4 * Real.pi * γ.area := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hw := TauCeti.integral_norm_sub_average_sq_le h2pi γ.absCont_h
    (Filter.Eventually.of_forall fun t _ ↦ (γ.differentiable_h t).hasDerivAt)
    (by simpa using (γ.periodic_h 0).symm) γ.memLp_deriv_h
  have hconst : ((2 * Real.pi - 0) / (2 * Real.pi)) ^ 2 = 1 := by
    rw [sub_zero, div_self h2pi.ne', one_pow]
  rw [hconst, one_mul] at hw
  simp only [Real.norm_eq_abs, sq_abs] at hw
  rw [γ.isoperimetric_defect_eq_two_pi_mul_sub]
  exact mul_nonneg h2pi.le (sub_nonneg.mpr hw)

/-- **Isoperimetric equality rigidity**: `L² - 4πA = 0` if and only if `γ` is a circle. -/
theorem isoperimetric_defect_eq_zero_iff_isCircle (γ : SupportConvexCurve) :
    γ.perimeter ^ 2 - 4 * Real.pi * γ.area = 0 ↔ γ.IsCircle := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set m : ℝ := ⨍ t in (0 : ℝ)..(2 * Real.pi), γ.h t
  have hm_eq : m = γ.perimeter / (2 * Real.pi) := by
    dsimp only [m]
    rw [interval_average_eq, sub_zero, smul_eq_mul, perimeter_def, div_eq_inv_mul]
  have hm_pos : 0 < m := by rw [hm_eq]; exact div_pos γ.perimeter_pos h2pi
  have hweq := TauCeti.integral_norm_sub_average_sq_eq_iff h2pi γ.absCont_h
    (Filter.Eventually.of_forall fun t _ ↦ (γ.differentiable_h t).hasDerivAt)
    (by simpa using (γ.periodic_h 0).symm) γ.memLp_deriv_h
  have hconst : ((2 * Real.pi - 0) / (2 * Real.pi)) ^ 2 = 1 := by
    rw [sub_zero, div_self h2pi.ne', one_pow]
  rw [hconst, one_mul] at hweq
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul, sub_zero,
    mul_div_cancel_left₀ _ h2pi.ne'] at hweq
  rw [γ.isoperimetric_defect_eq_two_pi_mul_sub, mul_eq_zero, or_iff_right h2pi.ne', sub_eq_zero,
    eq_comm, hweq, isCircle_iff_exists_affine_trig]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b, m, hm_pos, fun ψ ↦ ?_⟩
    let k : ℤ := ⌊ψ / (2 * Real.pi)⌋
    set s : ℝ := ψ - (k : ℝ) * (2 * Real.pi)
    have hs_mem : s ∈ Set.Icc 0 (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (ψ / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (ψ / (2 * Real.pi)))
      exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hψ_eq : ψ = s + (k : ℝ) * (2 * Real.pi) := by dsimp [s]; ring
    have hh_eq : γ.h ψ = γ.h s := by rw [hψ_eq]; exact γ.periodic_h.int_mul k s
    have hcos_eq : Real.cos ψ = Real.cos s := by
      rw [hψ_eq]; exact Real.cos_periodic.int_mul k s
    have hsin_eq : Real.sin ψ = Real.sin s := by
      rw [hψ_eq]; exact Real.sin_periodic.int_mul k s
    have hs_eq := hab s hs_mem
    rw [hh_eq, hcos_eq, hsin_eq]
    linarith
  · rintro ⟨a, b, r, _, h_eq⟩
    have hint_cos : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t = 0 := by
      rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self]
    have hint_sin : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t = 0 := by
      rw [integral_sin, Real.cos_two_pi, Real.cos_zero, sub_self]
    have hper_eq : γ.perimeter = 2 * Real.pi * r := by
      rw [perimeter_def, show γ.h = fun t ↦ (r + a * Real.cos t) + b * Real.sin t from
        funext h_eq]
      have h1 : IntervalIntegrable (fun t ↦ a * Real.cos t) volume 0 (2 * Real.pi) :=
        (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun t ↦ b * Real.sin t) volume 0 (2 * Real.pi) :=
        (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (intervalIntegrable_const.add h1) h2,
        intervalIntegral.integral_add intervalIntegrable_const h1,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hint_cos, hint_sin]
      simp [mul_comm]
    have hmr : m = r := by
      rw [hm_eq, hper_eq, mul_div_cancel_left₀ r h2pi.ne']
    refine ⟨a, b, fun t _ ↦ ?_⟩
    change γ.h t - m = Real.cos t * a + Real.sin t * b
    rw [h_eq t, hmr]
    ring

/-- Upper bound on the isoperimetric defect in terms of the `L²` energy of `deriv γ.h`:
`L² - 4πA ≤ 2π ∫₀²π (h')² dψ`. -/
theorem isoperimetric_defect_le_two_pi_mul_integral_deriv_sq (γ : SupportConvexCurve) :
    γ.perimeter ^ 2 - 4 * Real.pi * γ.area ≤
      2 * Real.pi * ∫ ψ in (0 : ℝ)..(2 * Real.pi), deriv γ.h ψ ^ 2 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hnonneg : 0 ≤ ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (γ.h ψ - ⨍ t in (0 : ℝ)..(2 * Real.pi), γ.h t) ^ 2 :=
    intervalIntegral.integral_nonneg h2pi fun _ _ ↦ sq_nonneg _
  rw [γ.isoperimetric_defect_eq_two_pi_mul_sub]
  nlinarith

/-! ### Part 9: Concrete Witnesses (Circles and Ellipses) -/

/-- The circle of radius `r > 0` centered at the origin, represented as a `SupportConvexCurve`. -/
def circle (r : ℝ) (hr : 0 < r) : SupportConvexCurve where
  h := fun _ ↦ r
  contDiff_h := contDiff_const
  periodic_h := fun _ ↦ rfl
  radiusOfCurvature_pos := fun ψ ↦ by
    have hd : deriv (fun _ : ℝ ↦ r) = fun _ ↦ (0 : ℝ) := funext fun t ↦ deriv_const t r
    rw [hd, deriv_const, add_zero]
    exact hr

/-- Support function of `SupportConvexCurve.circle`. -/
@[simp, grind =]
theorem circle_h (r : ℝ) (hr : 0 < r) (ψ : ℝ) : (circle r hr).h ψ = r :=
  rfl

/-- Every circle centered at the origin is centrally symmetric. -/
theorem circle_isCentrallySymmetric (r : ℝ) (hr : 0 < r) :
    (circle r hr).IsCentrallySymmetric :=
  fun _ ↦ rfl

/-- `SupportConvexCurve.circle r hr` satisfies `IsCircle`. -/
theorem circle_isCircle (r : ℝ) (hr : 0 < r) : (circle r hr).IsCircle :=
  (circle_isCentrallySymmetric r hr).isCircle_iff_const.mpr ⟨r, hr, fun _ ↦ rfl⟩

/-- The perimeter of `circle r hr` is `2πr`. -/
@[simp, grind =]
theorem circle_perimeter (r : ℝ) (hr : 0 < r) :
    (circle r hr).perimeter = 2 * Real.pi * r := by
  rw [perimeter_def]
  simp [circle_h]

/-- The area of `circle r hr` is `πr²`. -/
@[simp, grind =]
theorem circle_area (r : ℝ) (hr : 0 < r) :
    (circle r hr).area = Real.pi * r ^ 2 := by
  have hd : deriv (circle r hr).h = fun _ ↦ (0 : ℝ) :=
    funext fun t ↦ deriv_const t r
  rw [area_def, hd]
  simp only [circle_h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The minimum curvature of `circle r hr` is `r⁻¹`. -/
@[simp, grind =]
theorem circle_minCurvature (r : ℝ) (hr : 0 < r) :
    (circle r hr).minCurvature = r⁻¹ := by
  have hd : deriv (circle r hr).h = fun _ ↦ (0 : ℝ) :=
    funext fun t ↦ deriv_const t r
  have hcurv : ∀ ψ, (circle r hr).curvature ψ = r⁻¹ := fun ψ ↦ by
    rw [curvature_apply, radiusOfCurvature_apply, circle_h, hd, deriv_const, add_zero]
  have himg : (circle r hr).curvature '' Set.Icc 0 (2 * Real.pi) = {r⁻¹} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff, hcurv]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, left_mem_Icc.mpr (by positivity), h.symm⟩⟩
  rw [minCurvature_def, himg, csInf_singleton]

private theorem ellipse_quad_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    0 < a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2 := by
  have hcs := Real.sin_sq_add_cos_sq ψ
  have hm : 0 < min (a ^ 2) (b ^ 2) := lt_min (pow_pos ha 2) (pow_pos hb 2)
  have h1 : min (a ^ 2) (b ^ 2) * Real.cos ψ ^ 2 ≤ a ^ 2 * Real.cos ψ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min (a ^ 2) (b ^ 2) * Real.sin ψ ^ 2 ≤ b ^ 2 * Real.sin ψ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  nlinarith

private theorem ellipse_radiusOfCurvature_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    Real.sqrt (a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2) +
      deriv (deriv (fun t ↦ Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2))) ψ =
    a ^ 2 * b ^ 2 / Real.sqrt (a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2) ^ 3 := by
  let q : ℝ → ℝ := fun t ↦ a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2
  let q' : ℝ → ℝ := fun t ↦ 2 * (b ^ 2 - a ^ 2) * Real.sin t * Real.cos t
  let q'' : ℝ → ℝ := fun t ↦ 2 * (b ^ 2 - a ^ 2) * (Real.cos t ^ 2 - Real.sin t ^ 2)
  let f : ℝ → ℝ := fun t ↦ Real.sqrt (q t)
  have hq_pos : ∀ t, 0 < q t := ellipse_quad_pos ha hb
  have hf_pos : ∀ t, 0 < f t := fun t ↦ Real.sqrt_pos.mpr (hq_pos t)
  have hq_d : ∀ t, HasDerivAt q (q' t) t := fun t ↦ by
    have h1 := ((Real.hasDerivAt_cos t).pow 2).const_mul (a ^ 2)
    have h2 := ((Real.hasDerivAt_sin t).pow 2).const_mul (b ^ 2)
    refine (h1.add h2).congr_deriv ?_
    dsimp only [q']
    ring
  have hq'_d : ∀ t, HasDerivAt q' (q'' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ 2 * (b ^ 2 - a ^ 2) * (Real.sin s * Real.cos s))
        (2 * (b ^ 2 - a ^ 2) * (Real.cos t * Real.cos t + Real.sin t * (-Real.sin t))) t :=
      ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).const_mul (2 * (b ^ 2 - a ^ 2))
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [q']; ring)).congr_deriv ?_
    dsimp only [q'']
    ring
  have hf_d : ∀ t, HasDerivAt f (q' t / (2 * f t)) t := fun t ↦
    (hq_d t).sqrt (hq_pos t).ne'
  have hdf_eq : deriv f = fun t ↦ q' t / (2 * f t) := funext fun t ↦ (hf_d t).deriv
  have hddf : HasDerivAt (deriv f)
      ((2 * q'' ψ * q ψ - q' ψ ^ 2) / (4 * f ψ ^ 3)) ψ := by
    rw [hdf_eq]
    have hdenom : (2 * f ψ) ≠ 0 := (mul_pos two_pos (hf_pos ψ)).ne'
    have hd : HasDerivAt (fun t ↦ q' t / (2 * f t))
        ((q'' ψ * (2 * f ψ) - q' ψ * (2 * (q' ψ / (2 * f ψ)))) / (2 * f ψ) ^ 2) ψ :=
      (hq'_d ψ).div ((hf_d ψ).const_mul 2) hdenom
    refine hd.congr_deriv ?_
    have hfsq : f ψ ^ 2 = q ψ := Real.sq_sqrt (hq_pos ψ).le
    have hfne : f ψ ≠ 0 := (hf_pos ψ).ne'
    calc (q'' ψ * (2 * f ψ) - q' ψ * (2 * (q' ψ / (2 * f ψ)))) / (2 * f ψ) ^ 2
        = (2 * q'' ψ * f ψ ^ 2 - q' ψ ^ 2) / (4 * f ψ ^ 3) := by
            field_simp [hfne]
            ring
      _ = (2 * q'' ψ * q ψ - q' ψ ^ 2) / (4 * f ψ ^ 3) := by rw [hfsq]
  change f ψ + deriv (deriv f) ψ = a ^ 2 * b ^ 2 / f ψ ^ 3
  rw [hddf.deriv]
  have hfsq : f ψ ^ 2 = q ψ := Real.sq_sqrt (hq_pos ψ).le
  have hfne : f ψ ≠ 0 := (hf_pos ψ).ne'
  have halg : 4 * q ψ ^ 2 + 2 * q'' ψ * q ψ - q' ψ ^ 2 = 4 * a ^ 2 * b ^ 2 := by
    have hcs := Real.sin_sq_add_cos_sq ψ
    dsimp only [q, q', q'']
    linear_combination 4 * a ^ 2 * b ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2 + 1) * hcs
  field_simp [hfne]
  have hf4 : f ψ ^ 4 = q ψ ^ 2 := by
    calc f ψ ^ 4 = (f ψ ^ 2) ^ 2 := by ring
      _ = q ψ ^ 2 := by rw [hfsq]
  linarith

/-- The axis-aligned ellipse with semi-axes `a, b > 0`, represented via its support function
`h(ψ) = √(a² cos² ψ + b² sin² ψ)`. -/
def ellipse (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : SupportConvexCurve where
  h := fun ψ ↦ Real.sqrt (a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2)
  contDiff_h := by
    have hq : ContDiff ℝ 2 (fun ψ ↦ a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2) :=
      (contDiff_const.mul (Real.contDiff_cos.pow 2)).add
        (contDiff_const.mul (Real.contDiff_sin.pow 2))
    exact hq.sqrt fun ψ ↦ (ellipse_quad_pos ha hb ψ).ne'
  periodic_h := fun ψ ↦ by
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  radiusOfCurvature_pos := fun ψ ↦ by
    rw [ellipse_radiusOfCurvature_eq ha hb ψ]
    exact div_pos (mul_pos (pow_pos ha 2) (pow_pos hb 2))
      (pow_pos (Real.sqrt_pos.mpr (ellipse_quad_pos ha hb ψ)) 3)

/-- Support function of `SupportConvexCurve.ellipse`. -/
@[simp, grind =]
theorem ellipse_h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    (ellipse a b ha hb).h ψ = Real.sqrt (a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2) :=
  rfl

/-- Every origin-centered ellipse is centrally symmetric. -/
theorem ellipse_isCentrallySymmetric (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (ellipse a b ha hb).IsCentrallySymmetric := fun ψ ↦ by
  simp only [ellipse_h, Real.cos_add_pi, Real.sin_add_pi, neg_sq]

/-- Orthogonal-angle Pythagorean identity for an ellipse's support function:
`h(ψ)² + h(ψ + π / 2)² = a² + b²`. -/
theorem ellipse_h_sq_add_shift (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    (ellipse a b ha hb).h ψ ^ 2 + (ellipse a b ha hb).h (ψ + Real.pi / 2) ^ 2 =
      a ^ 2 + b ^ 2 := by
  rw [ellipse_h, ellipse_h,
    Real.sq_sqrt (ellipse_quad_pos ha hb ψ).le,
    Real.sq_sqrt (ellipse_quad_pos ha hb (ψ + Real.pi / 2)).le,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq]
  have hcs := Real.sin_sq_add_cos_sq ψ
  linear_combination (a ^ 2 + b ^ 2) * hcs

/-- A non-circular ellipse (`a ≠ b`) does not satisfy `IsCircle`. -/
theorem not_isCircle_ellipse_of_ne (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    ¬ (ellipse a b ha hb).IsCircle := by
  intro hc
  obtain ⟨r, _, hr⟩ := (ellipse_isCentrallySymmetric a b ha hb).isCircle_iff_const.mp hc
  have h0 : r = a := by
    have := hr 0
    rw [ellipse_h, Real.cos_zero, Real.sin_zero] at this
    simpa [Real.sqrt_sq ha.le] using this.symm
  have h1 : r = b := by
    have := hr (Real.pi / 2)
    rw [ellipse_h, Real.cos_pi_div_two, Real.sin_pi_div_two] at this
    simpa [Real.sqrt_sq hb.le] using this.symm
  exact hne (h0.symm.trans h1)

/-- A non-circular ellipse (`a ≠ b`) has strictly positive isoperimetric defect `L² - 4πA > 0`. -/
theorem isoperimetric_defect_pos_ellipse_of_ne (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) :
    0 < (ellipse a b ha hb).perimeter ^ 2 - 4 * Real.pi * (ellipse a b ha hb).area :=
  lt_of_le_of_ne (ellipse a b ha hb).isoperimetric_defect_nonneg
    fun h0 ↦ not_isCircle_ellipse_of_ne a b ha hb hne
      (((ellipse a b ha hb).isoperimetric_defect_eq_zero_iff_isCircle).mp h0.symm)

end SupportConvexCurve

end Geometry
