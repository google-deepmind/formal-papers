/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Hemispherical Cap Charts and the Smooth Spherical Morrey Oscillation Inequality

Let `E` be a finite-dimensional real inner product space of dimension `n = Module.finrank ℝ E`
equipped with normalized `(n - 1)`-dimensional Euclidean Hausdorff measure `μHE[n - 1]`. This
module develops hemispherical graph charts on spheres `Metric.sphere x₀ r` and proves the smooth
spherical Morrey oscillation inequality in the supercritical regime `p > n - 1` (`n ≥ 2`).

For a unit vector `e ∈ Metric.sphere (0 : E) 1`, the hemispherical graph map
`Metric.hemisphericalGraphMap x₀ r e` lifts the orthogonal hyperplane `(Submodule.span ℝ {e})ᗮ`
onto `Metric.sphere x₀ r` via `z ↦ x₀ + z + √(r² - ‖z‖²) • e`. On the collar ball
`Metric.ball 0 (√3 / 2)` inside `(Submodule.span ℝ {e})ᗮ` (for `x₀ = 0, r = 1`), this chart is
`C¹`, `1`-expanding, surjective onto the open spherical cap `Metric.sphericalCap 0 1 e`, and
satisfies the uniform derivative bound `‖fderiv ℝ (hemisphericalGraphMap 0 1 e) z‖ ≤ 3`.

Covering the compact connected unit sphere `Metric.sphere (0 : E) 1` (`n ≥ 2`) by finitely many
such collar caps, pulling `v ∘ Ψ_m` back to the `(n - 1)`-dimensional Euclidean ball
`Metric.ball 0 (√3 / 2)` where `TauCeti.enorm_sub_le_of_mem_ball_of_finrank_lt` applies, using
the `1`-Lipschitz orthogonal projection `x ↦ proj_{H_e}(x)` to compare hyperplane Lebesgue measure
with `μHE[n - 1]` on the sphere, chaining across overlapping caps by connectedness, and rescaling
via `TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one` yield the homogeneous
spherical oscillation bound with prefactor `r ^ (1 - (n - 1) / p)`.

## Main declarations

* `Metric.hemisphericalGraphMap`, `Metric.hemisphericalGraphMap_def`: hemispherical graph chart
  from `(Submodule.span ℝ {e})ᗮ` to `Metric.sphere x₀ r`.
* `Metric.sphericalCap`, `Metric.sphericalCap_def`, `Metric.mem_sphericalCap_iff`: open
  spherical cap `{x ∈ Metric.sphere x₀ r | r / 2 < ⟪x - x₀, e⟫_ℝ}`.
* `Metric.hemisphericalGraphMap_mem_sphere`,
  `Metric.mapsTo_hemisphericalGraphMap_sphericalCap`,
  `Metric.surjOn_hemisphericalGraphMap_sphericalCap`,
  `Metric.dist_le_dist_hemisphericalGraphMap`,
  `Metric.contDiffOn_hemisphericalGraphMap`,
  `Metric.opNorm_fderiv_hemisphericalGraphMap_le`: geometric, metric, and `C¹` derivative
  estimates for the collar hemispherical cap chart.
* `Metric.exists_spherical_morrey_oscillation_const`,
  `Metric.spherical_morrey_oscillation_of_contDiff`: smooth spherical Morrey oscillation
  inequality on `Metric.sphere x₀ r` for `2 ≤ Module.finrank ℝ E` and `n - 1 < p`.
* `Metric.spherical_morrey_witness_fin2`: concrete `ℝ²` positive witness verifying the collar
  cap chart and spherical Morrey oscillation bound on `EuclideanSpace ℝ (Fin 2)`.

## References

* Stanislav Hencl, Yi Ru-Ya Zhang, *Bounded continuous weak quasiregular mappings that fail to
  be quasiregular*, arXiv:2605.01535 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Metric

/-! ### 1. Hemispherical Cap Charts -/

section CapCharts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Hemispherical graph map.** For center `x₀ : E`, radius `r : ℝ`, and direction `e : E`,
lifts a vector `z` in the orthogonal hyperplane `(Submodule.span ℝ {e})ᗮ` onto the hemisphere
centered at `x₀ + r • e` via `z ↦ x₀ + z + √(r² - ‖z‖²) • e`. -/
def hemisphericalGraphMap (x₀ : E) (r : ℝ) (e : E) (z : (Submodule.span ℝ {e})ᗮ) : E :=
  x₀ + (z : E) + Real.sqrt (r ^ 2 - ‖(z : E)‖ ^ 2) • e

/-- Unfolding identity for `Metric.hemisphericalGraphMap`. -/
theorem hemisphericalGraphMap_def (x₀ : E) (r : ℝ) (e : E) (z : (Submodule.span ℝ {e})ᗮ) :
    hemisphericalGraphMap x₀ r e z =
      x₀ + (z : E) + Real.sqrt (r ^ 2 - ‖(z : E)‖ ^ 2) • e := by
  rw [hemisphericalGraphMap]

/-- **Open spherical cap.** The cap on `Metric.sphere x₀ r` of aperture `r / 2 < ⟪x - x₀, e⟫_ℝ`
about direction `e : E`. -/
def sphericalCap (x₀ : E) (r : ℝ) (e : E) : Set E :=
  {x ∈ Metric.sphere x₀ r | r / 2 < ⟪x - x₀, e⟫_ℝ}

/-- Unfolding identity for `Metric.sphericalCap`. -/
theorem sphericalCap_def (x₀ : E) (r : ℝ) (e : E) :
    sphericalCap x₀ r e = {x ∈ Metric.sphere x₀ r | r / 2 < ⟪x - x₀, e⟫_ℝ} := by
  rw [sphericalCap]

/-- Membership characterization for `Metric.sphericalCap`. -/
@[simp, grind =]
theorem mem_sphericalCap_iff {x₀ e x : E} {r : ℝ} :
    x ∈ sphericalCap x₀ r e ↔ x ∈ Metric.sphere x₀ r ∧ r / 2 < ⟪x - x₀, e⟫_ℝ := by
  rw [sphericalCap]; rfl

/-- Every spherical cap is a subset of the ambient sphere. -/
theorem sphericalCap_subset_sphere (x₀ : E) (r : ℝ) (e : E) :
    sphericalCap x₀ r e ⊆ Metric.sphere x₀ r :=
  fun _ hx ↦ hx.1

/-- For a unit vector `e`, the center point `x₀ + r • e` lies in `sphericalCap x₀ r e` whenever
`0 < r`. -/
theorem add_smul_mem_sphericalCap {x₀ e : E} {r : ℝ} (he : ‖e‖ = 1) (hr : 0 < r) :
    x₀ + r • e ∈ sphericalCap x₀ r e := by
  refine ⟨?_, ?_⟩
  · rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, he, mul_one]
  · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    linarith

/-- For a unit vector `e`, the inner product of `hemisphericalGraphMap x₀ r e z - x₀` with `e`
equals `√(r² - ‖z‖²)`. -/
@[simp]
theorem inner_hemisphericalGraphMap_sub_eq {x₀ e : E} (he : ‖e‖ = 1) (r : ℝ)
    (z : (Submodule.span ℝ {e})ᗮ) :
    ⟪hemisphericalGraphMap x₀ r e z - x₀, e⟫_ℝ = Real.sqrt (r ^ 2 - ‖(z : E)‖ ^ 2) := by
  have hz : ⟪(z : E), e⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property)
  rw [hemisphericalGraphMap_def, add_assoc, add_sub_cancel_left, inner_add_left, hz, zero_add,
    real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]

/-- For a unit vector `e`, `0 ≤ r`, and `‖z‖ ≤ r`, `hemisphericalGraphMap x₀ r e z` lies on
`Metric.sphere x₀ r`. -/
theorem hemisphericalGraphMap_mem_sphere {x₀ e : E} {r : ℝ} (he : ‖e‖ = 1) (hr : 0 ≤ r)
    {z : (Submodule.span ℝ {e})ᗮ} (hz : ‖z‖ ≤ r) :
    hemisphericalGraphMap x₀ r e z ∈ Metric.sphere x₀ r := by
  have hzn : ‖(z : E)‖ ≤ r := hz
  have hsub : 0 ≤ r ^ 2 - ‖(z : E)‖ ^ 2 := by nlinarith [norm_nonneg (z : E)]
  have horth : ⟪(z : E), e⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
  rw [mem_sphere_iff_norm, hemisphericalGraphMap_def, add_assoc, add_sub_cancel_left]
  have hsq : ‖(z : E) + Real.sqrt (r ^ 2 - ‖(z : E)‖ ^ 2) • e‖ ^ 2 = r ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), he, mul_one, Real.sq_sqrt hsub]
    ring
  nlinarith [norm_nonneg ((z : E) + Real.sqrt (r ^ 2 - ‖(z : E)‖ ^ 2) • e)]

/-- For a unit vector `e`, the unit hemispherical graph map sends the open collar ball
`Metric.ball 0 (√3 / 2)` into `sphericalCap 0 1 e`. -/
theorem mapsTo_hemisphericalGraphMap_sphericalCap {e : E} (he : ‖e‖ = 1) :
    MapsTo (hemisphericalGraphMap 0 1 e) (Metric.ball 0 (Real.sqrt 3 / 2))
      (sphericalCap 0 1 e) := by
  intro z hz
  have hzn : ‖(z : E)‖ < Real.sqrt 3 / 2 := by simpa [mem_ball_zero_iff] using hz
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_sq : ‖(z : E)‖ ^ 2 < 3 / 4 := by
    have h1 : ‖(z : E)‖ ^ 2 < (Real.sqrt 3 / 2) ^ 2 :=
      pow_lt_pow_left₀ hzn (norm_nonneg _) two_ne_zero
    nlinarith
  have hz1 : ‖z‖ ≤ 1 := by
    change ‖(z : E)‖ ≤ 1
    have : ‖(z : E)‖ ^ 2 ≤ 1 ^ 2 := by linarith
    nlinarith [norm_nonneg (z : E)]
  refine ⟨hemisphericalGraphMap_mem_sphere he zero_le_one hz1, ?_⟩
  rw [inner_hemisphericalGraphMap_sub_eq he, one_pow]
  have hgt : (1 / 2 : ℝ) ^ 2 < 1 - ‖(z : E)‖ ^ 2 := by linarith
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) ^ 2) < Real.sqrt (1 - ‖(z : E)‖ ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hgt
  simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2)] using hsqrt

/-- For a unit vector `e`, the unit hemispherical graph map on `Metric.ball 0 (√3 / 2)` is
surjective onto `sphericalCap 0 1 e`. -/
theorem surjOn_hemisphericalGraphMap_sphericalCap {e : E} (he : ‖e‖ = 1) :
    SurjOn (hemisphericalGraphMap 0 1 e) (Metric.ball 0 (Real.sqrt 3 / 2))
      (sphericalCap 0 1 e) := by
  intro x hx
  rcases hx with ⟨hxS, hxI⟩
  have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hxS
  have hxinner : 1 / 2 < ⟪x, e⟫_ℝ := by simpa using hxI
  let zval : E := x - ⟪x, e⟫_ℝ • e
  have hzmem : zval ∈ (Submodule.span ℝ {e})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp only [zval, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one, sub_self]
  let z : (Submodule.span ℝ {e})ᗮ := ⟨zval, hzmem⟩
  have hzsq : ‖(z : E)‖ ^ 2 = 1 - ⟪x, e⟫_ℝ ^ 2 := by
    simp only [z, zval, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      hxnorm, he, mul_one, sq_abs]
    ring
  have hball : z ∈ Metric.ball (0 : (Submodule.span ℝ {e})ᗮ) (Real.sqrt 3 / 2) := by
    rw [mem_ball_zero_iff]
    change ‖(z : E)‖ < Real.sqrt 3 / 2
    have hlt : ‖(z : E)‖ ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
      rw [hzsq, div_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    have hpos : 0 ≤ Real.sqrt 3 / 2 := by positivity
    nlinarith [norm_nonneg (z : E)]
  refine ⟨z, hball, ?_⟩
  rw [hemisphericalGraphMap_def, zero_add, one_pow, hzsq]
  have hsimp : 1 - (1 - ⟪x, e⟫_ℝ ^ 2) = ⟪x, e⟫_ℝ ^ 2 := by ring
  rw [hsimp, Real.sqrt_sq (by linarith)]
  simp [z, zval]

/-- The unit hemispherical graph map is `1`-expanding:
`dist z₁ z₂ ≤ dist (hemisphericalGraphMap 0 1 e z₁) (hemisphericalGraphMap 0 1 e z₂)`. -/
theorem dist_le_dist_hemisphericalGraphMap (e : E)
    (z₁ z₂ : (Submodule.span ℝ {e})ᗮ) :
    dist z₁ z₂ ≤ dist (hemisphericalGraphMap 0 1 e z₁) (hemisphericalGraphMap 0 1 e z₂) := by
  have hsub : hemisphericalGraphMap 0 1 e z₁ - hemisphericalGraphMap 0 1 e z₂ =
      ((z₁ : E) - (z₂ : E)) +
        (Real.sqrt (1 - ‖(z₁ : E)‖ ^ 2) - Real.sqrt (1 - ‖(z₂ : E)‖ ^ 2)) • e := by
    simp only [hemisphericalGraphMap_def, zero_add, one_pow, sub_smul]
    abel
  have horth : ⟪(z₁ : E) - (z₂ : E), e⟫_ℝ = 0 := by
    rw [inner_sub_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp z₁.property,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp z₂.property, sub_self]
  have hsq : ‖(z₁ : E) - (z₂ : E)‖ ^ 2 ≤
      ‖hemisphericalGraphMap 0 1 e z₁ - hemisphericalGraphMap 0 1 e z₂‖ ^ 2 := by
    rw [hsub, norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero]
    linarith [sq_nonneg ‖(Real.sqrt (1 - ‖(z₁ : E)‖ ^ 2) - Real.sqrt (1 - ‖(z₂ : E)‖ ^ 2)) • e‖]
  rw [dist_eq_norm, dist_eq_norm]
  have hnorm_eq : ‖z₁ - z₂‖ = ‖(z₁ : E) - (z₂ : E)‖ := rfl
  rw [hnorm_eq]
  nlinarith [norm_nonneg ((z₁ : E) - (z₂ : E)),
    norm_nonneg (hemisphericalGraphMap 0 1 e z₁ - hemisphericalGraphMap 0 1 e z₂)]

/-- Explicit Fréchet derivative of `hemisphericalGraphMap 0 1 e` on the open unit ball
`Metric.ball 0 1`. -/
private theorem hasFDerivAt_hemisphericalGraphMap {e : E} {z : (Submodule.span ℝ {e})ᗮ}
    (hz : z ∈ Metric.ball (0 : (Submodule.span ℝ {e})ᗮ) 1) :
    HasFDerivAt (hemisphericalGraphMap 0 1 e)
      ((Submodule.span ℝ {e})ᗮ.subtypeL -
        ((Real.sqrt (1 - ‖(z : E)‖ ^ 2))⁻¹ •
          ((innerSL ℝ (z : E)).comp (Submodule.span ℝ {e})ᗮ.subtypeL)).smulRight e) z := by
  have hzlt : ‖(z : E)‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  have hpos : 0 < 1 - ‖(z : E)‖ ^ 2 := by nlinarith [norm_nonneg (z : E)]
  have hcoe : HasFDerivAt (fun w : (Submodule.span ℝ {e})ᗮ ↦ (w : E))
      (Submodule.span ℝ {e})ᗮ.subtypeL z :=
    (Submodule.span ℝ {e})ᗮ.subtypeL.hasFDerivAt
  have hsq : HasFDerivAt (fun w : (Submodule.span ℝ {e})ᗮ ↦ 1 - ‖(w : E)‖ ^ 2)
      ((-2 : ℝ) • ((innerSL ℝ (z : E)).comp (Submodule.span ℝ {e})ᗮ.subtypeL)) z := by
    have h1 := (hasFDerivAt_const (1 : ℝ) z).sub hcoe.norm_sq
    refine h1.congr_fderiv ?_
    ext w
    simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, innerSL_apply_apply, smul_eq_mul]
    ring
  have hsqrt : HasFDerivAt (fun w : (Submodule.span ℝ {e})ᗮ ↦ Real.sqrt (1 - ‖(w : E)‖ ^ 2))
      (-(Real.sqrt (1 - ‖(z : E)‖ ^ 2))⁻¹ •
        ((innerSL ℝ (z : E)).comp (Submodule.span ℝ {e})ᗮ.subtypeL)) z := by
    have hcomp := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z hsq
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, innerSL_apply_apply, smul_eq_mul]
    have hsq_pos : Real.sqrt (1 - ‖(z : E)‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsq_pos]
  have htotal := hcoe.add (hsqrt.smul_const e)
  refine (htotal.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
    simp [hemisphericalGraphMap_def])).congr_fderiv ?_
  ext w
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply,
    neg_smul, sub_eq_add_neg]

/-- The unit hemispherical graph map is `C¹` on the open unit ball `Metric.ball 0 1` in
`(Submodule.span ℝ {e})ᗮ`. -/
theorem contDiffOn_hemisphericalGraphMap (e : E) :
    ContDiffOn ℝ 1 (hemisphericalGraphMap 0 1 e) (Metric.ball 0 1) := by
  intro z hz
  have hzlt : ‖(z : E)‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  have hpos : 0 < 1 - ‖(z : E)‖ ^ 2 := by nlinarith [norm_nonneg (z : E)]
  have hcoe : ContDiffAt ℝ 1 (fun w : (Submodule.span ℝ {e})ᗮ ↦ (w : E)) z :=
    (Submodule.span ℝ {e})ᗮ.subtypeL.contDiff.contDiffAt
  have hinner : ContDiffAt ℝ 1 (fun w : (Submodule.span ℝ {e})ᗮ ↦ 1 - ‖(w : E)‖ ^ 2) z :=
    contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.comp z hcoe)
  have hsqrt : ContDiffAt ℝ 1 (fun w : (Submodule.span ℝ {e})ᗮ ↦ Real.sqrt (1 - ‖(w : E)‖ ^ 2)) z :=
    (Real.contDiffAt_sqrt hpos.ne').comp z hinner
  have hmap : ContDiffAt ℝ 1 (hemisphericalGraphMap 0 1 e) z := by
    refine (hcoe.add (hsqrt.smul (contDiffAt_const (c := e)))).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun w ↦ by simp [hemisphericalGraphMap_def]
  exact hmap.contDiffWithinAt

/-- On the collar ball `Metric.ball 0 (√3 / 2)`, the Fréchet derivative of the unit hemispherical
graph map has operator norm at most `3`. -/
theorem opNorm_fderiv_hemisphericalGraphMap_le {e : E} (he : ‖e‖ = 1)
    {z : (Submodule.span ℝ {e})ᗮ} (hz : z ∈ Metric.ball 0 (Real.sqrt 3 / 2)) :
    ‖fderiv ℝ (hemisphericalGraphMap 0 1 e) z‖ ≤ 3 := by
  have hzn : ‖(z : E)‖ < Real.sqrt 3 / 2 := by simpa [mem_ball_zero_iff] using hz
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_sq : ‖(z : E)‖ ^ 2 < 3 / 4 := by
    have h1 : ‖(z : E)‖ ^ 2 < (Real.sqrt 3 / 2) ^ 2 :=
      pow_lt_pow_left₀ hzn (norm_nonneg _) two_ne_zero
    nlinarith
  have hz1 : z ∈ Metric.ball (0 : (Submodule.span ℝ {e})ᗮ) 1 := by
    rw [mem_ball_zero_iff]
    change ‖(z : E)‖ < 1
    have : ‖(z : E)‖ ^ 2 < 1 ^ 2 := by linarith
    nlinarith [norm_nonneg (z : E)]
  have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (1 - ‖(z : E)‖ ^ 2) := by
    have h1 : (1 / 2 : ℝ) ^ 2 < 1 - ‖(z : E)‖ ^ 2 := by linarith
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2)] using h2
  have hsqrt_pos : 0 < Real.sqrt (1 - ‖(z : E)‖ ^ 2) := by linarith
  have hfd := (hasFDerivAt_hemisphericalGraphMap hz1).fderiv
  rw [hfd]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    innerSL_apply_apply, smul_eq_mul]
  have h1 : ‖(w : E) - ((Real.sqrt (1 - ‖(z : E)‖ ^ 2))⁻¹ * ⟪(z : E), (w : E)⟫_ℝ) • e‖ ≤
      ‖(w : E)‖ + |(Real.sqrt (1 - ‖(z : E)‖ ^ 2))⁻¹ * ⟪(z : E), (w : E)⟫_ℝ| * ‖e‖ := by
    calc ‖(w : E) - ((Real.sqrt (1 - ‖(z : E)‖ ^ 2))⁻¹ * ⟪(z : E), (w : E)⟫_ℝ) • e‖
        ≤ ‖(w : E)‖ + ‖((Real.sqrt (1 - ‖(z : E)‖ ^ 2))⁻¹ * ⟪(z : E), (w : E)⟫_ℝ) • e‖ :=
          norm_sub_le _ _
      _ = ‖(w : E)‖ + |(Real.sqrt (1 - ‖(z : E)‖ ^ 2))⁻¹ * ⟪(z : E), (w : E)⟫_ℝ| * ‖e‖ := by
          rw [norm_smul, Real.norm_eq_abs]
  have h2 : |(Real.sqrt (1 - ‖(z : E)‖ ^ 2))⁻¹ * ⟪(z : E), (w : E)⟫_ℝ| ≤
      2 * (Real.sqrt 3 / 2) * ‖w‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos)]
    have hinv : (Real.sqrt (1 - ‖(z : E)‖ ^ 2))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hsqrt_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hcs : |⟪(z : E), (w : E)⟫_ℝ| ≤ ‖(z : E)‖ * ‖(w : E)‖ := abs_real_inner_le_norm _ _
    have hzw : |⟪(z : E), (w : E)⟫_ℝ| ≤ (Real.sqrt 3 / 2) * ‖w‖ :=
      hcs.trans (mul_le_mul_of_nonneg_right hzn.le (norm_nonneg _))
    exact (mul_le_mul hinv hzw (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hsqrt3_le : Real.sqrt 3 ≤ 2 := by
    have : Real.sqrt 3 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using this
  have hw_eq : ‖(w : E)‖ = ‖w‖ := rfl
  rw [he, mul_one, hw_eq] at h1
  nlinarith [norm_nonneg w]

end CapCharts

/-! ### 2. Measure Comparison, Connected Chaining, and Spherical Morrey Inequality -/

section SphericalMorrey

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The orthogonal hyperplane `(Submodule.span ℝ {e})ᗮ` of a unit vector `e` has dimension
`finrank ℝ E - 1`. -/
private lemma finrank_orthogonal_span_singleton {e : E} (he : ‖e‖ = 1) :
    finrank ℝ (Submodule.span ℝ {e})ᗮ = finrank ℝ E - 1 := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hadd := (Submodule.span ℝ {e}).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton he0] at hadd
  omega

/-- Measure-dominance pushforward estimate for the collar hemispherical graph chart: for any
nonnegative measurable function `g : E → ℝ≥0∞`, the Lebesgue integral of `g ∘ Ψ` over
`Metric.ball 0 (√3 / 2)` is bounded by the `μHE[n - 1]` integral of `g` over
`Metric.sphere 0 1`. -/
private lemma setLIntegral_comp_hemisphericalGraphMap_le {e : E} (he : ‖e‖ = 1)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in Metric.ball (0 : (Submodule.span ℝ {e})ᗮ) (Real.sqrt 3 / 2),
        g (hemisphericalGraphMap 0 1 e z) ≤
      ∫⁻ x in Metric.sphere (0 : E) 1, g x ∂μHE[finrank ℝ E - 1] := by
  set H := (Submodule.span ℝ {e})ᗮ
  set B : Set H := Metric.ball 0 (Real.sqrt 3 / 2)
  set Ψ : H → E := hemisphericalGraphMap 0 1 e
  have hΨ_cont : Continuous Ψ := by
    have hcoe : Continuous (fun z : H ↦ (z : E)) := continuous_subtypeVal
    have hsqrt : Continuous (fun z : H ↦ Real.sqrt (1 ^ 2 - ‖(z : E)‖ ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (hcoe.norm.pow 2))
    exact (continuous_const.add hcoe).add (hsqrt.smul continuous_const)
  have hΨ_meas : Measurable Ψ := hΨ_cont.measurable
  have hdim : finrank ℝ H = finrank ℝ E - 1 := finrank_orthogonal_span_singleton he
  let π : E → H := H.orthogonalProjectionOnto
  have hπ_lip : LipschitzWith 1 π := H.lipschitzWith_orthogonalProjectionOnto
  have hπΨ : ∀ z : H, π (Ψ z) = z := fun z ↦ by
    have he_orth : e ∈ Hᗮ := by
      rw [Submodule.orthogonal_orthogonal]
      exact Submodule.subset_span (Set.mem_singleton e)
    have hπe : π e = 0 := H.orthogonalProjectionOnto_eq_zero_iff.mpr he_orth
    simp only [π, Ψ, hemisphericalGraphMap_def, zero_add, map_add, map_smul, hπe, smul_zero,
      add_zero]
    exact H.orthogonalProjectionOnto_mem_subspace_eq_self z
  have hmap_le : (volume.restrict B).map Ψ ≤
      (μHE[finrank ℝ E - 1] : Measure E).restrict (Metric.sphere 0 1) := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.map_apply hΨ_meas hs, Measure.restrict_apply (hΨ_meas hs),
      Measure.restrict_apply hs]
    have hpre_eq : π '' (Ψ '' (Ψ ⁻¹' s ∩ B)) = Ψ ⁻¹' s ∩ B := by
      rw [image_image]
      simpa only [hπΨ] using image_id' (Ψ ⁻¹' s ∩ B)
    have himg_sub : Ψ '' (Ψ ⁻¹' s ∩ B) ⊆ s ∩ Metric.sphere 0 1 := by
      rintro x ⟨z, ⟨hzs, hzB⟩, rfl⟩
      exact ⟨hzs, (mapsTo_hemisphericalGraphMap_sphericalCap he hzB).1⟩
    calc (volume : Measure H) (Ψ ⁻¹' s ∩ B)
        = μHE[finrank ℝ H] (π '' (Ψ '' (Ψ ⁻¹' s ∩ B))) := by
          rw [hpre_eq, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      _ ≤ (1 : ℝ≥0∞) ^ finrank ℝ H * μHE[finrank ℝ H] (Ψ '' (Ψ ⁻¹' s ∩ B)) := by
          simpa using hπ_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le (finrank ℝ H)
            (s := Ψ '' (Ψ ⁻¹' s ∩ B))
      _ = μHE[finrank ℝ E - 1] (Ψ '' (Ψ ⁻¹' s ∩ B)) := by rw [one_pow, one_mul, hdim]
      _ ≤ μHE[finrank ℝ E - 1] (s ∩ Metric.sphere 0 1) := measure_mono himg_sub
  calc ∫⁻ z in B, g (Ψ z)
      = ∫⁻ x, g x ∂((volume.restrict B).map Ψ) :=
        (lintegral_map hg hΨ_meas).symm
    _ ≤ ∫⁻ x in Metric.sphere 0 1, g x ∂μHE[finrank ℝ E - 1] :=
        lintegral_mono' hmap_le le_rfl

omit [NormedSpace ℝ F] in
/-- Finite chaining across an open cover of a preconnected set `S`: if `S` is covered by `V 0, ...,
V (M - 1)` with `V i = S ∩ W i` (`W i` open) and `u` oscillates by at most `δ` on each `V i`,
then `‖u x - u y‖ ≤ M * δ` for all `x, y ∈ S`. -/
private lemma norm_sub_le_of_isPreconnected_finite_cover {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {M : ℕ} {W : Fin M → Set X}
    (hWopen : ∀ i, IsOpen (W i)) (hcov : S ⊆ ⋃ i, W i)
    {u : X → F} {δ : ℝ} (hδ : 0 ≤ δ)
    (hcap : ∀ i, ∀ a ∈ S ∩ W i, ∀ b ∈ S ∩ W i, ‖u a - u b‖ ≤ δ)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    ‖u x - u y‖ ≤ (M : ℝ) * δ := by
  classical
  -- Inductively define the sets of indices reachable from `x` in at most `k` cap steps.
  let I : ℕ → Finset (Fin M) := Nat.rec
    (Finset.univ.filter fun i ↦ x ∈ W i)
    (fun _ prev ↦ prev ∪ Finset.univ.filter fun j ↦
      ∃ i ∈ prev, (S ∩ W i ∩ W j).Nonempty)
  have hI_mono : ∀ k, I k ⊆ I (k + 1) := fun _ ↦ Finset.subset_union_left
  have hI_bound : ∀ k, ∀ i ∈ I k, ∀ z ∈ S ∩ W i, ‖u x - u z‖ ≤ ((k + 1 : ℕ) : ℝ) * δ := by
    intro k
    induction k with
    | zero =>
      intro i hi z hz
      have hxi : x ∈ W i := (Finset.mem_filter.mp hi).2
      simpa using hcap i x ⟨hx, hxi⟩ z hz
    | succ k ih =>
      intro j hj z hz
      rcases Finset.mem_union.mp hj with hj_prev | hj_new
      · exact (ih j hj_prev z hz).trans (by
          push_cast; nlinarith)
      · obtain ⟨i, hi, ⟨w, ⟨hwS, hwi⟩, hwj⟩⟩ := (Finset.mem_filter.mp hj_new).2
        have h1 : ‖u x - u w‖ ≤ ((k + 1 : ℕ) : ℝ) * δ := ih i hi w ⟨hwS, hwi⟩
        have h2 : ‖u w - u z‖ ≤ δ := hcap j w ⟨hwS, hwj⟩ z hz
        calc ‖u x - u z‖
            = ‖(u x - u w) + (u w - u z)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖u x - u w‖ + ‖u w - u z‖ := norm_add_le _ _
          _ ≤ ((k + 1 : ℕ) : ℝ) * δ + δ := add_le_add h1 h2
          _ = ((k + 1 + 1 : ℕ) : ℝ) * δ := by push_cast; ring
  -- Stabilization: by pigeonhole on `Fin M`, `I k = I (k + 1)` for some `k < M` (or `I (M - 1)`).
  have hstab : ∀ k, I k = I (k + 1) → I k = Finset.univ.filter fun i ↦ (S ∩ W i).Nonempty := by
    intro k hk
    let U : Set X := ⋃ i ∈ I k, W i
    let V : Set X := ⋃ j ∈ (Finset.univ \ I k), W j
    have hUopen : IsOpen U := isOpen_biUnion fun i _ ↦ hWopen i
    have hVopen : IsOpen V := isOpen_biUnion fun j _ ↦ hWopen j
    have hSUV : S ⊆ U ∪ V := fun z hz ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hz)
      by_cases hiI : i ∈ I k
      · exact Or.inl (mem_biUnion hiI hi)
      · exact Or.inr (mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiI⟩) hi)
    have hdisj : Disjoint (S ∩ U) (S ∩ V) := by
      rw [Set.disjoint_left]
      rintro z ⟨hzS, hzU⟩ ⟨_, hzV⟩
      obtain ⟨i, hiI, hzi⟩ := mem_iUnion₂.mp hzU
      obtain ⟨j, hjI, hzj⟩ := mem_iUnion₂.mp hzV
      have hj_next : j ∈ I (k + 1) := Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hiI, z, ⟨hzS, hzi⟩, hzj⟩)
      rw [← hk] at hj_next
      exact (Finset.mem_sdiff.mp hjI).2 hj_next
    have hxU : x ∈ S ∩ U := by
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov hx)
      have hi₀0 : i₀ ∈ I 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
      have h0_all : ∀ m, I 0 ⊆ I m := by
        intro m
        induction m with
        | zero => exact Finset.Subset.rfl
        | succ m ihm => exact ihm.trans (hI_mono m)
      exact ⟨hx, mem_biUnion (h0_all k hi₀0) hi₀⟩
    have hSV_empty : S ∩ V = ∅ := by
      by_contra hne
      obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.mp hne
      have hconn := hS U V hUopen hVopen hSUV ⟨x, hxU⟩ ⟨w, hw⟩
      obtain ⟨z, hzS, hzU, hzV⟩ := hconn
      exact Set.disjoint_left.mp hdisj ⟨hzS, hzU⟩ ⟨hzS, hzV⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      -- Every index in `I k` has `S ∩ W j` nonempty by induction on `k`.
      have hne_I : ∀ m, ∀ i ∈ I m, (S ∩ W i).Nonempty := by
        intro m
        induction m with
        | zero => intro i hi; exact ⟨x, hx, (Finset.mem_filter.mp hi).2⟩
        | succ m ihm =>
          intro i hi
          rcases Finset.mem_union.mp hi with hi1 | hi2
          · exact ihm i hi1
          · obtain ⟨_, _, ⟨w, ⟨hwS, _⟩, hwi⟩⟩ := (Finset.mem_filter.mp hi2).2
            exact ⟨w, hwS, hwi⟩
      exact hne_I k j hj
    · rintro ⟨w, hwS, hwj⟩
      exact Classical.byContradiction fun hj ↦ by
        have hwV : w ∈ S ∩ V :=
          ⟨hwS, mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩) hwj⟩
        rw [hSV_empty] at hwV
        exact hwV
  have hMpos : 0 < M := by
    obtain ⟨i₀, _⟩ := mem_iUnion.mp (hcov hx)
    exact Fin.pos i₀
  have hex_stab : ∃ k < M, I k = I (k + 1) := by
    refine Classical.byContradiction fun hno ↦ ?_
    push Not at hno
    have hstrict : ∀ k < M, (I k).card < (I (k + 1)).card := fun k hk ↦
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hI_mono k, hno k hk⟩)
    have hcard0 : 1 ≤ (I 0).card := by
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov hx)
      exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    have hcard_ge : ∀ k ≤ M, k + 1 ≤ (I k).card := by
      intro k hk
      induction k with
      | zero => exact hcard0
      | succ m ihm =>
        have hlt := hstrict m (by omega)
        have hle := ihm (by omega)
        omega
    have hleM : (I M).card ≤ M := by
      simpa using Finset.card_le_univ (I M)
    have hgeM : M + 1 ≤ (I M).card := hcard_ge M le_rfl
    omega
  obtain ⟨k, hkM, hkstab⟩ := hex_stab
  obtain ⟨j, hjy⟩ := mem_iUnion.mp (hcov hy)
  have hjI : j ∈ I k := by
    rw [hstab k hkstab]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, y, hy, hjy⟩
  have hbd := hI_bound k j hjI y ⟨hy, hjy⟩
  have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
  exact hbd.trans (mul_le_mul_of_nonneg_right hk_le hδ)

/-- Unit-sphere smooth Morrey oscillation estimate: for `2 ≤ finrank ℝ E` and
`(finrank ℝ E : ℝ) - 1 < p`, there exists `C > 0` such that every `C¹` function `v : E → F` on
an open neighborhood of `Metric.sphere (0 : E) 1` satisfies
`‖v x - v y‖ ≤ C * (∫ z in Metric.sphere 0 1, ‖fderiv ℝ v z‖ ^ p ∂μHE[finrank ℝ E - 1]) ^ (1 / p)`
for all `x, y ∈ Metric.sphere 0 1`. -/
private lemma exists_unit_sphere_morrey_oscillation_const [CompleteSpace F]
    (hdim : 2 ≤ finrank ℝ E) {p : ℝ} (hp : (finrank ℝ E : ℝ) - 1 < p) :
    ∃ C > 0, ∀ (U : Set E), IsOpen U → Metric.sphere (0 : E) 1 ⊆ U →
      ∀ (v : E → F), ContDiffOn ℝ 1 v U →
        ∀ x ∈ Metric.sphere (0 : E) 1, ∀ y ∈ Metric.sphere (0 : E) 1,
          ‖v x - v y‖ ≤
            C * (∫ z in Metric.sphere (0 : E) 1,
              ‖fderiv ℝ v z‖ ^ p ∂μHE[finrank ℝ E - 1]) ^ (1 / p) := by
  classical
  set n := finrank ℝ E
  have hn1 : 1 ≤ n - 1 := by omega
  have hp_pos : 0 < p := by
    have : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hdim
      linarith
    linarith
  let pNN : ℝ≥0 := ⟨p, hp_pos.le⟩
  have hpNN_val : (pNN : ℝ) = p := rfl
  have hpNN_ne : pNN ≠ 0 := by
    intro h
    have : (pNN : ℝ) = 0 := congrArg NNReal.toReal h
    linarith
  -- Step 1: Cover the compact unit sphere by finitely many open caps `W_e = {x | 1/2 < ⟪x, e⟫}`.
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  let W_of : E → Set E := fun e ↦ {x : E | 1 / 2 < ⟪x, e⟫_ℝ}
  have hW_open : ∀ e : E, IsOpen (W_of e) := fun e ↦
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hcov_all : Metric.sphere (0 : E) 1 ⊆ ⋃ e ∈ Metric.sphere (0 : E) 1, W_of e := by
    intro x hx
    refine mem_biUnion hx ?_
    change 1 / 2 < ⟪x, x⟫_ℝ
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx, one_pow]
    norm_num
  obtain ⟨tSet, htSet_sub, htSet_fin, htSet_cov⟩ :=
    hcomp.elim_finite_subcover_image (fun e _ ↦ hW_open e) hcov_all
  let t : Finset E := htSet_fin.toFinset
  let M := t.card
  let eFin : Fin M → E := fun i ↦ (t.equivFin.symm i : E)
  have heFin_norm : ∀ i : Fin M, ‖eFin i‖ = 1 := fun i ↦
    mem_sphere_zero_iff_norm.mp (htSet_sub (htSet_fin.mem_toFinset.mp (t.equivFin.symm i).property))
  have hcov_fin : Metric.sphere (0 : E) 1 ⊆ ⋃ i : Fin M, W_of (eFin i) := by
    intro x hx
    obtain ⟨e, het, hxe⟩ := mem_iUnion₂.mp (htSet_cov hx)
    have het' : e ∈ t := htSet_fin.mem_toFinset.mpr het
    refine mem_iUnion.mpr ⟨t.equivFin ⟨e, het'⟩, ?_⟩
    simpa [eFin] using hxe
  -- Step 2: Uniform Morrey constant across the `M` cap hyperplanes (they all have the same
  -- dimension `n - 1`, hence the same unit-ball volume `ω_{n-1}`).
  let ω₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
  have hω₀_pos : 0 < ω₀ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (n - 1))) one_pos).ne'
      measure_ball_lt_top.ne
  have hω_eq : ∀ i : Fin M,
      volume.real (Metric.ball (0 : (Submodule.span ℝ {eFin i})ᗮ) 1) = ω₀ := fun i ↦ by
    have hfr : finrank ℝ (Submodule.span ℝ {eFin i})ᗮ = n - 1 :=
      finrank_orthogonal_span_singleton (heFin_norm i)
    let iso : (Submodule.span ℝ {eFin i})ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
      (stdOrthonormalBasis ℝ (Submodule.span ℝ {eFin i})ᗮ).repr.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfr))
    have hpre : iso ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by ext z; simp
    rw [measureReal_def, ← hpre,
      iso.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet,
      ← measureReal_def]
  have hn1_lt_p : ((n - 1 : ℕ) : ℝ) < p := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hp
  set C₀ : ℝ := 2 ^ ((n - 1) + 1) / ((n - 1 : ℕ) * ω₀) *
      (((n - 1 : ℕ) * ω₀ * (p - 1) / (p - (n - 1 : ℕ))) ^ (1 - 1 / p)) *
      (2 * (Real.sqrt 3 / 2)) ^ (1 - ((n - 1 : ℕ) : ℝ) / p)
  have hC0_pos : 0 < C₀ := by
    have h1 : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
    have h2 : 0 < p - 1 := by
      have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
      linarith
    have h3 : 0 < p - ((n - 1 : ℕ) : ℝ) := by linarith
    exact mul_pos (mul_pos (div_pos (by positivity) (mul_pos h1 hω₀_pos))
      (Real.rpow_pos_of_pos (div_pos (mul_pos (mul_pos h1 hω₀_pos) h2) h3) _))
      (Real.rpow_pos_of_pos (by positivity) _)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (show 0 < finrank ℝ E by omega)
  have hMpos : 0 < M := by
    obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
    obtain ⟨i₀, _⟩ := mem_iUnion.mp (hcov_fin (mem_sphere_zero_iff_norm.mpr hv))
    exact Fin.pos i₀
  refine ⟨(M : ℝ) * (3 * C₀), by positivity, fun U hU hSU v hv x hx y hy ↦ ?_⟩
  set I_sph : ℝ := ∫ z in Metric.sphere (0 : E) 1, ‖fderiv ℝ v z‖ ^ p ∂μHE[n - 1]
  have hDv_cont : ContinuousOn (fderiv ℝ v) (Metric.sphere (0 : E) 1) :=
    (hv.continuousOn_fderiv_of_isOpen hU le_rfl).mono hSU
  have hDv_int : IntegrableOn (fun z ↦ ‖fderiv ℝ v z‖ ^ p)
      (Metric.sphere (0 : E) 1) μHE[n - 1] := by
    rw [IntegrableOn, euclideanHausdorffMeasure_restrict_sphere,
      (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integrable_map_iff]
    exact ((hDv_cont.norm.rpow_const fun _ _ ↦ Or.inr hp_pos.le).comp_continuous
      continuous_subtypeVal fun θ ↦ θ.property).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hI_nn : 0 ≤ I_sph :=
    setIntegral_nonneg isClosed_sphere.measurableSet fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) p
  have hI_lint : ∫⁻ z in Metric.sphere (0 : E) 1, ‖fderiv ℝ v z‖ₑ ^ p ∂μHE[n - 1] =
      ENNReal.ofReal I_sph := by
    rw [ofReal_integral_eq_lintegral_ofReal hDv_int
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact lintegral_congr fun z ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  -- Step 3: On each cap `S ∩ W_of (eFin i)`, apply Morrey's inequality to `v ∘ Ψ_i`.
  have hcap_bd : ∀ i : Fin M, ∀ a ∈ Metric.sphere (0 : E) 1 ∩ W_of (eFin i),
      ∀ b ∈ Metric.sphere (0 : E) 1 ∩ W_of (eFin i),
        ‖v a - v b‖ ≤ 3 * C₀ * I_sph ^ (1 / p) := by
    intro i a ha b hb
    set e := eFin i; have he : ‖e‖ = 1 := heFin_norm i
    set H := (Submodule.span ℝ {e})ᗮ
    set B : Set H := Metric.ball 0 (Real.sqrt 3 / 2)
    set Ψ : H → E := hemisphericalGraphMap 0 1 e
    obtain ⟨za, hzaB, hza_eq⟩ :=
      surjOn_hemisphericalGraphMap_sphericalCap he ⟨ha.1, by simpa [W_of] using ha.2⟩
    obtain ⟨zb, hzbB, hzb_eq⟩ :=
      surjOn_hemisphericalGraphMap_sphericalCap he ⟨hb.1, by simpa [W_of] using hb.2⟩
    have hB_sub_ball1 : B ⊆ Metric.ball (0 : H) 1 := Metric.ball_subset_ball <| by
      have : Real.sqrt 3 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this; linarith
    have hMapsU : MapsTo Ψ B U := fun z hz ↦
      hSU (mapsTo_hemisphericalGraphMap_sphericalCap he hz).1
    have hcomp_c1 : ContDiffOn ℝ 1 (v ∘ Ψ) B :=
      hv.comp ((contDiffOn_hemisphericalGraphMap e).mono hB_sub_ball1) hMapsU
    have hfrH : finrank ℝ H = n - 1 := finrank_orthogonal_span_singleton he
    have hfr_lt : (finrank ℝ H : ℝ≥0) < pNN := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_natCast, hpNN_val, hfrH]; exact hn1_lt_p
    have hmorrey := enorm_sub_le_of_mem_ball_of_finrank_lt (μ := (volume : Measure H))
      hcomp_c1 hzaB hzbB hfr_lt
    simp only [Function.comp_apply, Ψ, hza_eq, hzb_eq] at hmorrey
    have hC_eq : 2 ^ (finrank ℝ H + 1) / ((finrank ℝ H : ℝ) * volume.real (Metric.ball (0 : H) 1)) *
        ((finrank ℝ H : ℝ) * volume.real (Metric.ball (0 : H) 1) * ((pNN : ℝ) - 1) /
          ((pNN : ℝ) - finrank ℝ H)) ^ (1 - 1 / (pNN : ℝ)) *
        (2 * (Real.sqrt 3 / 2)) ^ (1 - (finrank ℝ H : ℝ) / (pNN : ℝ)) = C₀ := by
      rw [hfrH, hω_eq i, hpNN_val]
    rw [hC_eq] at hmorrey
    have hcont_fcomp := hcomp_c1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    have heLp_eq : eLpNorm (fderiv ℝ (v ∘ Ψ)) pNN (volume.restrict B) =
        (∫⁻ z in B, ‖fderiv ℝ (v ∘ Ψ) z‖ₑ ^ p) ^ (1 / p) := by
      rw [eLpNorm_nnreal_eq_lintegral hpNN_ne
        (hcont_fcomp.aestronglyMeasurable isOpen_ball.measurableSet), hpNN_val]
    have hchain_pt : ∀ z ∈ B, ‖fderiv ℝ (v ∘ Ψ) z‖ₑ ≤ 3 * ‖fderiv ℝ v (Ψ z)‖ₑ := fun z hz ↦ by
      have hv_diff : DifferentiableAt ℝ v (Ψ z) :=
        (hv.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hMapsU hz))
      have hΨ_diff : DifferentiableAt ℝ Ψ z :=
        ((contDiffOn_hemisphericalGraphMap e).differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (hB_sub_ball1 hz))
      have hnorm_le : ‖fderiv ℝ (v ∘ Ψ) z‖ ≤ 3 * ‖fderiv ℝ v (Ψ z)‖ := by
        rw [fderiv_comp z hv_diff hΨ_diff]
        calc ‖(fderiv ℝ v (Ψ z)).comp (fderiv ℝ Ψ z)‖
            ≤ ‖fderiv ℝ v (Ψ z)‖ * ‖fderiv ℝ Ψ z‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ v (Ψ z)‖ * 3 :=
              mul_le_mul_of_nonneg_left (opNorm_fderiv_hemisphericalGraphMap_le he hz)
                (norm_nonneg _)
          _ = 3 * ‖fderiv ℝ v (Ψ z)‖ := mul_comm _ _
      simpa [← ofReal_norm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)] using
        ENNReal.ofReal_le_ofReal hnorm_le
    let g_sph : E → ℝ≥0∞ := (Metric.sphere (0 : E) 1).indicator fun x ↦ ‖fderiv ℝ v x‖ₑ ^ p
    have hg_meas : Measurable g_sph := by
      rw [show g_sph = Set.piecewise (Metric.sphere (0 : E) 1)
        (fun x ↦ ‖fderiv ℝ v x‖ₑ ^ p) 0 from piecewise_eq_indicator.symm]
      exact (ENNReal.continuous_rpow_const.comp_continuousOn hDv_cont.eNorm).measurable_piecewise
        continuousOn_const isClosed_sphere.measurableSet
    have hlint_le : ∫⁻ z in B, ‖fderiv ℝ (v ∘ Ψ) z‖ₑ ^ p ≤
        (3 : ℝ≥0∞) ^ p * ENNReal.ofReal I_sph := by
      calc ∫⁻ z in B, ‖fderiv ℝ (v ∘ Ψ) z‖ₑ ^ p
          ≤ ∫⁻ z in B, (3 : ℝ≥0∞) ^ p * g_sph (Ψ z) := by
            refine setLIntegral_mono' isOpen_ball.measurableSet fun z hz ↦ ?_
            dsimp only [g_sph]
            rw [indicator_of_mem (mapsTo_hemisphericalGraphMap_sphericalCap he hz).1,
              ← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
            exact ENNReal.rpow_le_rpow (hchain_pt z hz) hp_pos.le
        _ = (3 : ℝ≥0∞) ^ p * ∫⁻ z in B, g_sph (Ψ z) :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le (by simp))
        _ ≤ (3 : ℝ≥0∞) ^ p * ∫⁻ x in Metric.sphere (0 : E) 1, g_sph x ∂μHE[n - 1] :=
            mul_le_mul_right (setLIntegral_comp_hemisphericalGraphMap_le he hg_meas) _
        _ = (3 : ℝ≥0∞) ^ p * ∫⁻ x in Metric.sphere (0 : E) 1, ‖fderiv ℝ v x‖ₑ ^ p ∂μHE[n - 1] := by
            congr 1
            exact setLIntegral_congr_fun isClosed_sphere.measurableSet fun _ hx ↦
              indicator_of_mem hx _
        _ = (3 : ℝ≥0∞) ^ p * ENNReal.ofReal I_sph := by rw [hI_lint]
    have heLp_le : eLpNorm (fderiv ℝ (v ∘ Ψ)) pNN (volume.restrict B) ≤
        ENNReal.ofReal (3 * I_sph ^ (1 / p)) := by
      rw [heLp_eq]
      calc (∫⁻ z in B, ‖fderiv ℝ (v ∘ Ψ) z‖ₑ ^ p) ^ (1 / p)
          ≤ ((3 : ℝ≥0∞) ^ p * ENNReal.ofReal I_sph) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hlint_le (by positivity)
        _ = ((3 : ℝ≥0∞) ^ p) ^ (1 / p) * (ENNReal.ofReal I_sph) ^ (1 / p) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ = (3 : ℝ≥0∞) * ENNReal.ofReal (I_sph ^ (1 / p)) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
              ENNReal.ofReal_rpow_of_nonneg hI_nn (by positivity)]
        _ = ENNReal.ofReal (3 * I_sph ^ (1 / p)) := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
    have hfinal : ‖v a - v b‖ₑ ≤ ENNReal.ofReal (3 * C₀ * I_sph ^ (1 / p)) := by
      calc ‖v a - v b‖ₑ
          ≤ ENNReal.ofReal C₀ * eLpNorm (fderiv ℝ (v ∘ Ψ)) pNN (volume.restrict B) := hmorrey
        _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (3 * I_sph ^ (1 / p)) :=
            mul_le_mul_right heLp_le _
        _ = ENNReal.ofReal (3 * C₀ * I_sph ^ (1 / p)) := by
            rw [← ENNReal.ofReal_mul hC0_pos.le]; congr 1; ring
    rw [← ofReal_norm] at hfinal
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfinal
  -- Step 4: Chain across at most `M` overlapping caps using connectedness of `Metric.sphere 0 1`.
  have hrank : 1 < Module.rank ℝ E := by
    rw [← finrank_eq_rank]; exact_mod_cast (by omega : 1 < finrank ℝ E)
  have hchain := norm_sub_le_of_isPreconnected_finite_cover (isPreconnected_sphere hrank 0 1)
    (fun i ↦ hW_open (eFin i)) hcov_fin (by positivity : 0 ≤ 3 * C₀ * I_sph ^ (1 / p))
    hcap_bd hx hy
  linarith

/-- **Smooth Spherical Morrey Oscillation Inequality.**
Let `E` be a finite-dimensional real inner product space with `2 ≤ Module.finrank ℝ E`, let `F` be
a real Banach space, and let `(Module.finrank ℝ E : ℝ) - 1 < p`. There exists a constant `C > 0`
depending only on `E` and `p` such that for every center `x₀ : E`, every radius `0 < r`, every open
neighborhood `U` of `Metric.sphere x₀ r`, every `u : E → F` of class `C¹` on `U`, and all
`x, y ∈ Metric.sphere x₀ r`,
`‖u x - u y‖ ≤ C * r ^ (1 - (n - 1) / p) * (∫ z in S, ‖fderiv ℝ u z‖ ^ p ∂μHE[n - 1]) ^ (1 / p)`
where `S = Metric.sphere x₀ r`. -/
theorem exists_spherical_morrey_oscillation_const [CompleteSpace F]
    (hdim : 2 ≤ finrank ℝ E) {p : ℝ} (hp : (finrank ℝ E : ℝ) - 1 < p) :
    ∃ C > 0, ∀ (x₀ : E) (r : ℝ), 0 < r → ∀ (U : Set E), IsOpen U → Metric.sphere x₀ r ⊆ U →
      ∀ (u : E → F), ContDiffOn ℝ 1 u U →
        ∀ x ∈ Metric.sphere x₀ r, ∀ y ∈ Metric.sphere x₀ r,
          ‖u x - u y‖ ≤
            C * r ^ (1 - ((finrank ℝ E : ℝ) - 1) / p) *
              (∫ z in Metric.sphere x₀ r,
                ‖fderiv ℝ u z‖ ^ p ∂μHE[finrank ℝ E - 1]) ^ (1 / p) := by
  obtain ⟨C, hCpos, hunit⟩ := exists_unit_sphere_morrey_oscillation_const (E := E) (F := F) hdim hp
  refine ⟨C, hCpos, fun x₀ r hr U hU hSU u hu x hx y hy ↦ ?_⟩
  have hp_pos : 0 < p := by
    have : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hdim
    linarith
  let φ : E → E := fun ω ↦ x₀ + r • ω
  have hφ_cont : Continuous φ := continuous_const.add (continuous_const.smul continuous_id)
  let U₀ : Set E := φ ⁻¹' U
  have hU₀ : IsOpen U₀ := hU.preimage hφ_cont
  have hSU₀ : Metric.sphere (0 : E) 1 ⊆ U₀ := fun ω hω ↦ by
    apply hSU
    rw [mem_sphere_iff_norm]
    simp only [φ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
      mem_sphere_zero_iff_norm.mp hω, mul_one]
  let v : E → F := u ∘ φ
  have hφ_c1 : ContDiff ℝ 1 φ := contDiff_const.add (contDiff_const.smul contDiff_id)
  have hv : ContDiffOn ℝ 1 v U₀ := hu.comp hφ_c1.contDiffOn (mapsTo_preimage φ U)
  let x' : E := r⁻¹ • (x - x₀)
  let y' : E := r⁻¹ • (y - x₀)
  have hx' : x' ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      mem_sphere_iff_norm.mp hx, inv_mul_cancel₀ hr.ne']
  have hy' : y' ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      mem_sphere_iff_norm.mp hy, inv_mul_cancel₀ hr.ne']
  have hbound := hunit U₀ hU₀ hSU₀ v hv x' hx' y' hy'
  rw [show v x' = u x by simp [v, φ, x', smul_inv_smul₀ hr.ne'],
    show v y' = u y by simp [v, φ, y', smul_inv_smul₀ hr.ne']] at hbound
  -- Compute `fderiv ℝ v ω = r • fderiv ℝ u (x₀ + r • ω)` on `Metric.sphere 0 1`.
  have hφ_fd : ∀ ω : E, HasFDerivAt φ (r • ContinuousLinearMap.id ℝ E) ω := fun ω ↦ by
    have h1 : HasFDerivAt (fun z : E ↦ x₀ + r • z) (0 + r • ContinuousLinearMap.id ℝ E) ω :=
      (hasFDerivAt_const x₀ ω).add ((hasFDerivAt_id (𝕜 := ℝ) ω).const_smul r)
    simpa only [zero_add] using h1
  have hfd_v : ∀ ω ∈ Metric.sphere (0 : E) 1,
      ‖fderiv ℝ v ω‖ ^ p = r ^ p * ‖fderiv ℝ u (x₀ + r • ω)‖ ^ p := fun ω hω ↦ by
    have hu_diff : DifferentiableAt ℝ u (φ ω) :=
      (hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hSU₀ hω))
    have hcomp_eq : fderiv ℝ v ω = r • fderiv ℝ u (φ ω) := by
      rw [(hu_diff.hasFDerivAt.comp ω (hφ_fd ω)).fderiv]; ext w; simp
    rw [hcomp_eq, norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _)]
  -- Compare the unit-sphere integral with the radius-`r` sphere integral.
  have hrescale := setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (E := E)
    (finrank ℝ E - 1) x₀ hr (fun z ↦ ‖fderiv ℝ u z‖ ^ p)
  rw [smul_eq_mul] at hrescale
  have hunit_int : ∫ ω in Metric.sphere (0 : E) 1, ‖fderiv ℝ v ω‖ ^ p ∂μHE[finrank ℝ E - 1] =
      r ^ (p - ((finrank ℝ E : ℝ) - 1)) *
        ∫ z in Metric.sphere x₀ r, ‖fderiv ℝ u z‖ ^ p ∂μHE[finrank ℝ E - 1] := by
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hfd_v, integral_const_mul, hrescale,
      show r ^ (finrank ℝ E - 1) = r ^ ((finrank ℝ E : ℝ) - 1) by
        rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one],
      ← mul_assoc, ← Real.rpow_add hr]
    congr 2; ring
  have hI_nn : 0 ≤ ∫ z in Metric.sphere x₀ r, ‖fderiv ℝ u z‖ ^ p ∂μHE[finrank ℝ E - 1] :=
    setIntegral_nonneg isClosed_sphere.measurableSet fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [hunit_int, Real.mul_rpow (Real.rpow_nonneg hr.le _) hI_nn, ← Real.rpow_mul hr.le,
    show (p - ((finrank ℝ E : ℝ) - 1)) * (1 / p) = 1 - ((finrank ℝ E : ℝ) - 1) / p by
      field_simp [hp_pos.ne'], ← mul_assoc] at hbound
  exact hbound

/-- Convenience specialization of `Metric.exists_spherical_morrey_oscillation_const` for globally
`C¹` maps `u : E → F`. -/
theorem spherical_morrey_oscillation_of_contDiff [CompleteSpace F]
    (hdim : 2 ≤ finrank ℝ E) {p : ℝ} (hp : (finrank ℝ E : ℝ) - 1 < p) :
    ∃ C > 0, ∀ (x₀ : E) (r : ℝ), 0 < r → ∀ (u : E → F), ContDiff ℝ 1 u →
      ∀ x ∈ Metric.sphere x₀ r, ∀ y ∈ Metric.sphere x₀ r,
        ‖u x - u y‖ ≤
          C * r ^ (1 - ((finrank ℝ E : ℝ) - 1) / p) *
            (∫ z in Metric.sphere x₀ r,
              ‖fderiv ℝ u z‖ ^ p ∂μHE[finrank ℝ E - 1]) ^ (1 / p) := by
  obtain ⟨C, hCpos, hbound⟩ :=
    exists_spherical_morrey_oscillation_const (E := E) (F := F) hdim hp
  exact ⟨C, hCpos, fun x₀ r hr u hu x hx y hy ↦
    hbound x₀ r hr Set.univ isOpen_univ (subset_univ _) u hu.contDiffOn x hx y hy⟩

/-! ### 3. Concrete `ℝ²` Positive Witness -/

/-- Concrete positive witness on `EuclideanSpace ℝ (Fin 2)` (`n = 2`, `p = 2 > 1`) verifying
joint satisfiability of the collar hemispherical cap chart properties and the smooth spherical
Morrey oscillation inequality on a non-constant smooth map with oscillation `2`. -/
theorem spherical_morrey_witness_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let e : E := EuclideanSpace.single 0 1
    (‖e‖ = 1 ∧
      hemisphericalGraphMap (0 : E) 1 e 0 ∈ sphericalCap (0 : E) 1 e ∧
      ‖fderiv ℝ (hemisphericalGraphMap (0 : E) 1 e) 0‖ ≤ 3) ∧
    ∃ C > 0,
      let u : E → ℝ := fun x ↦ x 0
      ‖u e - u (-e)‖ = 2 ∧
      ∀ x ∈ Metric.sphere (0 : E) 1, ∀ y ∈ Metric.sphere (0 : E) 1,
        ‖u x - u y‖ ≤
          C * (1 : ℝ) ^ (1 - ((finrank ℝ E : ℝ) - 1) / (2 : ℝ)) *
            (∫ z in Metric.sphere (0 : E) 1,
              ‖fderiv ℝ u z‖ ^ (2 : ℝ) ∂μHE[finrank ℝ E - 1]) ^ (1 / (2 : ℝ)) := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin 2)
  set e : E := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e]
  have hzero_ball : (0 : (Submodule.span ℝ {e})ᗮ) ∈ Metric.ball 0 (Real.sqrt 3 / 2) :=
    Metric.mem_ball_self (by positivity)
  have hdim : 2 ≤ finrank ℝ E := by simp [E]
  have hp : ((finrank ℝ E : ℝ) - 1) < (2 : ℝ) := by rw [finrank_euclideanSpace_fin]; norm_num
  obtain ⟨C, hCpos, hosc⟩ :=
    spherical_morrey_oscillation_of_contDiff (E := E) (F := ℝ) hdim hp
  have hu : ContDiff ℝ 1 (fun x : E ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hosc_val : ‖e 0 - (-e) 0‖ = 2 := by
    have he0 : e 0 = 1 := by simp [e]
    rw [WithLp.ofLp_neg, Pi.neg_apply, he0]
    norm_num
  refine ⟨⟨he, mapsTo_hemisphericalGraphMap_sphericalCap he hzero_ball,
    opNorm_fderiv_hemisphericalGraphMap_le he hzero_ball⟩,
    C, hCpos, hosc_val, fun x hx y hy ↦ hosc 0 1 zero_lt_one (fun z : E ↦ z 0) hu x hx y hy⟩

end SphericalMorrey

end Metric
