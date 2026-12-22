/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Euclidean.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Geometry.Euclidean.ApolloniusSphere

/-!
# Circles and Spheres of Apollonius and Forward-Ray Interception

Coordinate-free Euclidean affine theory of the locus, center, radius, and harmonic diameter of
spheres of Apollonius in real Euclidean affine spaces, together with the equal-ratio
perpendicular-bisector specialization, affine isometry invariance, and the forward-ray interception
cone and tangency right-angle characterization, factored onto the canonical carrier
`EuclideanGeometry.apolloniusCenter`, `EuclideanGeometry.apolloniusRadius`, and
`EuclideanGeometry.apolloniusSphere` from `PaperLib.Geometry.Euclidean.ApolloniusSphere`:

* **Apollonius locus, center, radius, sphere, and harmonic diameter**: `Sphere.apolloniusLocus`,
  `Sphere.apolloniusCenter`, `Sphere.apolloniusRadius`, `Sphere.apollonius`, and the internal and
  external harmonic division vertices `Sphere.apolloniusInnerVertex` and
  `Sphere.apolloniusOuterVertex` forming a diameter via `Sphere.isDiameter_apollonius`.
* **Completion of squares, sphere/ball characterizations, equal-ratio limit, and isometries**:
  the identity `Sphere.dist_sq_sub_mul_dist_sq_eq`, exact sphere/ball equivalences
  `Sphere.mem_apollonius_iff`, `Sphere.mem_closedBall_apollonius_iff`,
  `Sphere.mem_ball_apollonius_iff`, and `Sphere.mem_closedBall_apollonius_iff_of_one_lt`, the
  equal-ratio hyperplane identity `Sphere.apolloniusLocus_one` and
  `Sphere.setOf_dist_eq_eq_coe_perpBisector`, and `AffineIsometryEquiv` transport lemmas
  `Sphere.apolloniusCenter_map`, `Sphere.apolloniusRadius_map`, `Sphere.apollonius_map`, and
  `Sphere.mem_apollonius_map_iff`.
* **Forward-ray interception cone and tangency right-angle geometry**: the ray quadratic identity
  `Sphere.ray_apollonius_quad_eq`, the forward-ray cone criterion
  `Sphere.exists_nonneg_ray_mem_closedBall_apollonius_iff`, the unique-interception tangency
  criterion `Sphere.existsUnique_nonneg_ray_mem_closedBall_apollonius_iff`, the tangency and focal
  right-angle specification `Sphere.ray_apollonius_tangent_spec` together with radial-ray
  orthogonality `Sphere.inner_ray_apollonius_tangent_center_eq_zero`, and the strict interior chord
  interval characterization `Sphere.ray_mem_closedBall_apollonius_iff_mem_Icc`.

## Main declarations

* `EuclideanGeometry.Sphere.apolloniusLocus`, `EuclideanGeometry.Sphere.apolloniusCenter`,
  `EuclideanGeometry.Sphere.apolloniusRadius`, `EuclideanGeometry.Sphere.apollonius`,
  `EuclideanGeometry.Sphere.apolloniusInnerVertex`,
  `EuclideanGeometry.Sphere.apolloniusOuterVertex`.
* `EuclideanGeometry.Sphere.dist_sq_sub_mul_dist_sq_eq`,
  `EuclideanGeometry.Sphere.mem_apollonius_iff`,
  `EuclideanGeometry.Sphere.mem_closedBall_apollonius_iff`,
  `EuclideanGeometry.Sphere.mem_ball_apollonius_iff`,
  `EuclideanGeometry.Sphere.mem_closedBall_apollonius_iff_of_one_lt`,
  `EuclideanGeometry.Sphere.isDiameter_apollonius`,
  `EuclideanGeometry.Sphere.apolloniusLocus_one`,
  `EuclideanGeometry.Sphere.setOf_dist_eq_eq_coe_perpBisector`,
  `EuclideanGeometry.Sphere.apolloniusCenter_map`,
  `EuclideanGeometry.Sphere.apolloniusRadius_map`,
  `EuclideanGeometry.Sphere.mem_apollonius_map_iff`.
* `EuclideanGeometry.Sphere.ray_apollonius_quad_eq`,
  `EuclideanGeometry.Sphere.exists_nonneg_ray_mem_closedBall_apollonius_iff`,
  `EuclideanGeometry.Sphere.existsUnique_nonneg_ray_mem_closedBall_apollonius_iff`,
  `EuclideanGeometry.Sphere.ray_apollonius_tangent_spec`,
  `EuclideanGeometry.Sphere.inner_ray_apollonius_tangent_center_eq_zero`,
  `EuclideanGeometry.Sphere.ray_mem_closedBall_apollonius_iff_mem_Icc`.

## References

* Isaac E. Weintraub, Alexander Von Moll, Eloy Garcia, David W. Casbeer, Meir Pachter,
  *Surveillance of a Faster Fixed-Course Target*, arXiv:2209.11289 (2022) (source licensed under
  CC0 1.0).
-/

public section

open scoped Affine EuclideanSpace Real RealInnerProductSpace

namespace EuclideanGeometry

namespace Sphere

/-! ### Section 1: Apollonius Locus, Center, Radius, and Basic API -/

section ApolloniusMetric

variable {P : Type*} [MetricSpace P]

/-- The Apollonius distance-ratio locus `{p : P | dist p z = α * dist p t}` associated with foci
`z, t : P` and ratio `α : ℝ`. -/
def apolloniusLocus (z t : P) (α : ℝ) : Set P :=
  {p : P | dist p z = α * dist p t}

/-- Definitional formula for `Sphere.apolloniusLocus`. -/
theorem apolloniusLocus_def (z t : P) (α : ℝ) :
    apolloniusLocus z t α = {p : P | dist p z = α * dist p t} := by
  rfl

/-- Membership in `Sphere.apolloniusLocus` is characterized by `dist p z = α * dist p t`. -/
@[simp, grind =]
theorem mem_apolloniusLocus_iff {p z t : P} {α : ℝ} :
    p ∈ apolloniusLocus z t α ↔ dist p z = α * dist p t := by
  rfl

/-- The radius `|α| * dist z t / |1 - α ^ 2|` of the Apollonius sphere of `(z, t)` at ratio `α`. -/
noncomputable def apolloniusRadius (z t : P) (α : ℝ) : ℝ :=
  EuclideanGeometry.apolloniusRadius z t α

/-- Definitional formula for `Sphere.apolloniusRadius`. -/
theorem apolloniusRadius_def (z t : P) (α : ℝ) :
    apolloniusRadius z t α = |α| * dist z t / |1 - α ^ 2| := by
  rw [apolloniusRadius, EuclideanGeometry.apolloniusRadius_def, abs_div, div_mul_eq_mul_div]

/-- The Apollonius radius is always nonnegative. -/
theorem apolloniusRadius_nonneg (z t : P) (α : ℝ) : 0 ≤ apolloniusRadius z t α :=
  EuclideanGeometry.apolloniusRadius_nonneg z t α

/-- At ratio `0`, the Apollonius radius vanishes. -/
@[simp, grind =]
theorem apolloniusRadius_zero (z t : P) : apolloniusRadius z t 0 = 0 :=
  EuclideanGeometry.apolloniusRadius_zero z t

/-- For coinciding foci `z = t`, the Apollonius radius vanishes. -/
@[simp, grind =]
theorem apolloniusRadius_same (t : P) (α : ℝ) : apolloniusRadius t t α = 0 :=
  EuclideanGeometry.apolloniusRadius_self t α

/-- For `0 ≤ α < 1`, the Apollonius radius simplifies to `α * dist z t / (1 - α ^ 2)`. -/
theorem apolloniusRadius_of_nonneg_of_lt_one {z t : P} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    apolloniusRadius z t α = α * dist z t / (1 - α ^ 2) := by
  rw [apolloniusRadius, EuclideanGeometry.apolloniusRadius_of_nonneg_of_lt_one z t hα₀ hα₁,
    mul_div_right_comm]

/-- For `0 < α`, `1 - α ^ 2 ≠ 0`, and distinct foci `z ≠ t`, the Apollonius radius is strictly
positive. -/
theorem apolloniusRadius_pos {z t : P} {α : ℝ} (hα₀ : 0 < α) (hα : 1 - α ^ 2 ≠ 0)
    (hzt : z ≠ t) : 0 < apolloniusRadius z t α :=
  EuclideanGeometry.apolloniusRadius_pos hzt hα₀.ne' (fun h ↦ hα (by linarith))

end ApolloniusMetric

section ApolloniusGeneral

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The center `((α ^ 2 / (1 - α ^ 2)) • (z -ᵥ t)) +ᵥ z` of the Apollonius sphere of foci `z, t`
at ratio `α`. -/
noncomputable def apolloniusCenter (z t : P) (α : ℝ) : P :=
  EuclideanGeometry.apolloniusCenter z t α

/-- Definitional formula for `Sphere.apolloniusCenter`. -/
theorem apolloniusCenter_def (z t : P) (α : ℝ) :
    apolloniusCenter z t α = ((α ^ 2 / (1 - α ^ 2)) • (z -ᵥ t)) +ᵥ z :=
  EuclideanGeometry.apolloniusCenter_def z t α

/-- At ratio `0`, the Apollonius center coincides with the first focus `z`. -/
@[simp, grind =]
theorem apolloniusCenter_zero (z t : P) : apolloniusCenter z t 0 = z :=
  EuclideanGeometry.apolloniusCenter_zero z t

/-- For coinciding foci `z = t`, the Apollonius center equals `t`. -/
@[simp, grind =]
theorem apolloniusCenter_same (t : P) (α : ℝ) : apolloniusCenter t t α = t :=
  EuclideanGeometry.apolloniusCenter_self t α

/-- Displacement of `apolloniusCenter z t α` from the first focus `z`. -/
theorem apolloniusCenter_vsub_left (z t : P) (α : ℝ) :
    apolloniusCenter z t α -ᵥ z = (α ^ 2 / (1 - α ^ 2)) • (z -ᵥ t) :=
  EuclideanGeometry.apolloniusCenter_vsub_left z t α

/-- Displacement of `apolloniusCenter z t α` from the second focus `t` when `1 - α ^ 2 ≠ 0`. -/
theorem apolloniusCenter_vsub_right {z t : P} {α : ℝ} (hα : 1 - α ^ 2 ≠ 0) :
    apolloniusCenter z t α -ᵥ t = (1 / (1 - α ^ 2)) • (z -ᵥ t) :=
  EuclideanGeometry.apolloniusCenter_vsub_right (fun h ↦ hα (by linarith))

/-- Distance from the first focus `z` to `apolloniusCenter z t α`. -/
theorem dist_left_apolloniusCenter (z t : P) (α : ℝ) :
    dist z (apolloniusCenter z t α) = α ^ 2 * dist z t / |1 - α ^ 2| := by
  rw [dist_comm, apolloniusCenter, EuclideanGeometry.dist_apolloniusCenter_left, abs_div,
    abs_sq, div_mul_eq_mul_div]

/-- Distance from the second focus `t` to `apolloniusCenter z t α` when `1 - α ^ 2 ≠ 0`. -/
theorem dist_right_apolloniusCenter {z t : P} {α : ℝ} (hα : 1 - α ^ 2 ≠ 0) :
    dist t (apolloniusCenter z t α) = dist z t / |1 - α ^ 2| := by
  rw [dist_comm, apolloniusCenter,
    EuclideanGeometry.dist_apolloniusCenter_right (fun h ↦ hα (by linarith)), abs_div, abs_one,
    one_div_mul_eq_div]

/-- The Apollonius sphere of foci `z, t : P` at distance ratio `α : ℝ`, with center
`apolloniusCenter z t α` and radius `apolloniusRadius z t α`. -/
noncomputable def apollonius (z t : P) (α : ℝ) : Sphere P :=
  EuclideanGeometry.apolloniusSphere z t α

/-- Definitional formula for `Sphere.apollonius`. -/
theorem apollonius_def (z t : P) (α : ℝ) :
    apollonius z t α = ⟨apolloniusCenter z t α, apolloniusRadius z t α⟩ := by
  rw [apollonius, EuclideanGeometry.apolloniusSphere_def, apolloniusCenter, apolloniusRadius]

/-- Center projection of `Sphere.apollonius`. -/
@[simp, grind =]
theorem center_apollonius (z t : P) (α : ℝ) :
    (apollonius z t α).center = apolloniusCenter z t α :=
  EuclideanGeometry.apolloniusSphere_center z t α

/-- Radius projection of `Sphere.apollonius`. -/
@[simp, grind =]
theorem radius_apollonius (z t : P) (α : ℝ) :
    (apollonius z t α).radius = apolloniusRadius z t α :=
  EuclideanGeometry.apolloniusSphere_radius z t α

/-- The internal harmonic division vertex `(α / (1 + α)) • (t -ᵥ z) +ᵥ z` on the segment joining
`z` and `t`. -/
noncomputable def apolloniusInnerVertex (z t : P) (α : ℝ) : P :=
  EuclideanGeometry.apolloniusInternalPoint z t α

/-- Definitional formula for `Sphere.apolloniusInnerVertex`. -/
theorem apolloniusInnerVertex_def (z t : P) (α : ℝ) :
    apolloniusInnerVertex z t α = (α / (1 + α)) • (t -ᵥ z) +ᵥ z :=
  EuclideanGeometry.apolloniusInternalPoint_def z t α

/-- The external harmonic division vertex `(α / (1 - α)) • (z -ᵥ t) +ᵥ z` on the line through `z`
and `t`. -/
noncomputable def apolloniusOuterVertex (z t : P) (α : ℝ) : P :=
  EuclideanGeometry.apolloniusExternalPoint z t α

/-- Definitional formula for `Sphere.apolloniusOuterVertex`. -/
theorem apolloniusOuterVertex_def (z t : P) (α : ℝ) :
    apolloniusOuterVertex z t α = (α / (1 - α)) • (z -ᵥ t) +ᵥ z :=
  EuclideanGeometry.apolloniusExternalPoint_def z t α

/-! ### Section 2: Completion of Squares, Sphere/Ball Loci, Equal-Ratio Limit, and Isometries -/

/-- Completion-of-squares identity expressing `dist p z ^ 2 - α ^ 2 * dist p t ^ 2` in terms of the
squared distance to `apolloniusCenter z t α` and `apolloniusRadius z t α`. -/
theorem dist_sq_sub_mul_dist_sq_eq {p z t : P} {α : ℝ} (hα : 1 - α ^ 2 ≠ 0) :
    dist p z ^ 2 - α ^ 2 * dist p t ^ 2 =
      (1 - α ^ 2) * (dist p (apolloniusCenter z t α) ^ 2 - apolloniusRadius z t α ^ 2) :=
  @EuclideanGeometry.dist_sq_sub_mul_dist_sq_eq V P _ _ _ _ p z t α (fun h ↦ hα (by linarith))

/-- For `0 ≤ α` and `1 - α ^ 2 ≠ 0`, a point lies on `apollonius z t α` if and only if its distance
to `z` equals `α` times its distance to `t`. -/
theorem mem_apollonius_iff {p z t : P} {α : ℝ} (hα₀ : 0 ≤ α) (hα : 1 - α ^ 2 ≠ 0) :
    p ∈ apollonius z t α ↔ dist p z = α * dist p t :=
  @EuclideanGeometry.mem_apolloniusSphere_iff V P _ _ _ _ p z t α hα₀
    (fun h ↦ hα (by rw [h, one_pow, sub_self]))

/-- For `0 ≤ α` and `1 - α ^ 2 ≠ 0`, the carrier of `apollonius z t α` coincides with
`apolloniusLocus z t α`. -/
theorem coe_apollonius_eq_apolloniusLocus {z t : P} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : 1 - α ^ 2 ≠ 0) :
    (apollonius z t α : Set P) = apolloniusLocus z t α :=
  @EuclideanGeometry.coe_apolloniusSphere_eq V P _ _ _ _ z t α hα₀
    (fun h ↦ hα (by rw [h, one_pow, sub_self]))

/-- For `0 ≤ α` and `1 - α ^ 2 ≠ 0`, the internal and external harmonic division points
`apolloniusInnerVertex z t α` and `apolloniusOuterVertex z t α` form a diameter of
`apollonius z t α`. -/
theorem isDiameter_apollonius {z t : P} {α : ℝ} (hα₀ : 0 ≤ α) (hα : 1 - α ^ 2 ≠ 0) :
    (apollonius z t α).IsDiameter (apolloniusInnerVertex z t α) (apolloniusOuterVertex z t α) :=
  @EuclideanGeometry.isDiameter_apolloniusSphere_internal_external V P _ _ _ _ z t α hα₀
    (fun h ↦ hα (by rw [h, one_pow, sub_self]))

/-- For `0 ≤ α < 1`, a point lies in the closed Apollonius ball if and only if
`dist p z ≤ α * dist p t`. -/
theorem mem_closedBall_apollonius_iff {p z t : P} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    p ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) ↔
      dist p z ≤ α * dist p t :=
  @EuclideanGeometry.mem_closedBall_apollonius_iff V P _ _ _ _ p z t α hα₀ hα₁

/-- For `0 ≤ α < 1`, a point lies in the open Apollonius ball if and only if
`dist p z < α * dist p t`. -/
theorem mem_ball_apollonius_iff {p z t : P} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    p ∈ Metric.ball (apolloniusCenter z t α) (apolloniusRadius z t α) ↔
      dist p z < α * dist p t :=
  @EuclideanGeometry.mem_ball_apollonius_iff V P _ _ _ _ p z t α hα₀ hα₁

/-- For `0 < α < 1` and distinct foci `z ≠ t`, the focus `z` lies strictly inside the open
Apollonius ball. -/
theorem left_mem_ball_apollonius {z t : P} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hzt : z ≠ t) :
    z ∈ Metric.ball (apolloniusCenter z t α) (apolloniusRadius z t α) :=
  @EuclideanGeometry.mem_ball_apollonius_left V P _ _ _ _ z t α hzt hα₀ hα₁

/-- For `0 ≤ α < 1` and distinct foci `z ≠ t`, the focus `t` lies strictly outside the closed
Apollonius ball. -/
theorem right_notMem_closedBall_apollonius {z t : P} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hzt : z ≠ t) :
    t ∉ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) := by
  rw [mem_closedBall_apollonius_iff hα₀ hα₁, dist_self, mul_zero, not_le, dist_comm]
  exact dist_pos.mpr hzt

/-- For `1 < α`, the sign of `1 - α ^ 2` flips and the closed Apollonius ball consists of all
points satisfying `α * dist p t ≤ dist p z`. -/
theorem mem_closedBall_apollonius_iff_of_one_lt {p z t : P} {α : ℝ} (hα₁ : 1 < α) :
    p ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) ↔
      α * dist p t ≤ dist p z :=
  @EuclideanGeometry.mem_closedBall_apollonius_iff_of_one_lt V P _ _ _ _ p z t α hα₁

/-- Equal-ratio perpendicular-bisector identity: at ratio `α = 1`, `apolloniusLocus z t 1` equals
the perpendicular bisector `AffineSubspace.perpBisector z t`. -/
theorem apolloniusLocus_one (z t : P) :
    apolloniusLocus z t 1 = (AffineSubspace.perpBisector z t : Set P) := by
  ext p
  simp [apolloniusLocus_def, AffineSubspace.mem_perpBisector_iff_dist_eq]

/-- Equal-ratio locus `{p : P | dist p z = dist p t}` equals the carrier of
`AffineSubspace.perpBisector z t`. -/
theorem setOf_dist_eq_eq_coe_perpBisector (z t : P) :
    {p : P | dist p z = dist p t} = (AffineSubspace.perpBisector z t : Set P) := by
  simpa only [apolloniusLocus_def, one_mul] using apolloniusLocus_one z t

/-- At ratio `α = 1`, the internal harmonic vertex `apolloniusInnerVertex z t 1` equals the
midpoint `midpoint ℝ z t` on `AffineSubspace.perpBisector z t`. -/
@[simp, grind =]
theorem apolloniusInnerVertex_one (z t : P) :
    apolloniusInnerVertex z t 1 = midpoint ℝ z t :=
  EuclideanGeometry.apolloniusInternalPoint_one z t

section IsometryTransport

variable {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂]
  [NormedAddTorsor V₂ P₂]

/-- Affine isometry equivalences commute with `apolloniusCenter`. -/
@[simp, grind =]
theorem apolloniusCenter_map (e : P ≃ᵃⁱ[ℝ] P₂) (z t : P) (α : ℝ) :
    apolloniusCenter (e z) (e t) α = e (apolloniusCenter z t α) :=
  (EuclideanGeometry.map_apolloniusCenter e z t α).symm

/-- Affine isometry equivalences preserve `apolloniusRadius`. -/
@[simp, grind =]
theorem apolloniusRadius_map (e : P ≃ᵃⁱ[ℝ] P₂) (z t : P) (α : ℝ) :
    apolloniusRadius (e z) (e t) α = apolloniusRadius z t α :=
  EuclideanGeometry.apolloniusRadius_map e z t α

/-- Transport formula for the bundled `apollonius` sphere under an affine isometry equivalence. -/
theorem apollonius_map (e : P ≃ᵃⁱ[ℝ] P₂) (z t : P) (α : ℝ) :
    apollonius (e z) (e t) α = ⟨e (apolloniusCenter z t α), apolloniusRadius z t α⟩ :=
  EuclideanGeometry.apolloniusSphere_map e z t α

/-- Affine isometry equivalences preserve membership in `apollonius`. -/
@[simp, grind =]
theorem mem_apollonius_map_iff (e : P ≃ᵃⁱ[ℝ] P₂) (p z t : P) (α : ℝ) :
    e p ∈ apollonius (e z) (e t) α ↔ p ∈ apollonius z t α :=
  EuclideanGeometry.mem_apolloniusSphere_map_iff e p z t α

end IsometryTransport

/-! ### Section 3: Forward-Ray Interception Cone and Tangency Geometry -/

/-- Along the unit ray `s ↦ (s • v) +ᵥ t` (`‖v‖ = 1`), the quantity
`dist ((s • v) +ᵥ t) z ^ 2 - (α * s) ^ 2` expands as the quadratic
`(1 - α ^ 2) * s ^ 2 - 2 * ⟪z -ᵥ t, v⟫ * s + dist z t ^ 2`. -/
theorem ray_apollonius_quad_eq {z t : P} {α : ℝ} {v : V} (hv : ‖v‖ = 1) (s : ℝ) :
    dist ((s • v) +ᵥ t) z ^ 2 - (α * s) ^ 2 =
      (1 - α ^ 2) * s ^ 2 - 2 * ⟪z -ᵥ t, v⟫ * s + dist z t ^ 2 :=
  EuclideanGeometry.ray_apollonius_quad_eq hv s

/-- For `0 ≤ α < 1`, a unit vector `‖v‖ = 1`, and `0 ≤ s`, the ray point `(s • v) +ᵥ t` lies in the
closed Apollonius ball if and only if `dist ((s • v) +ᵥ t) z ≤ α * s`. -/
theorem ray_mem_closedBall_apollonius_iff {z t : P} {α s : ℝ} {v : V} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hv : ‖v‖ = 1) (hs : 0 ≤ s) :
    (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) ↔
      dist ((s • v) +ᵥ t) z ≤ α * s :=
  EuclideanGeometry.ray_mem_closedBall_apollonius_iff hα₀ hα₁ hv hs

/-- Forward-ray interception cone characterization: for `0 < α < 1` and a unit vector `‖v‖ = 1`,
some nonnegative ray parameter `s ≥ 0` enters the closed Apollonius ball if and only if
`Real.sqrt (1 - α ^ 2) * dist z t ≤ ⟪z -ᵥ t, v⟫`. -/
theorem exists_nonneg_ray_mem_closedBall_apollonius_iff {z t : P} {α : ℝ} {v : V}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hv : ‖v‖ = 1) :
    (∃ s : ℝ, 0 ≤ s ∧
        (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α)) ↔
      Real.sqrt (1 - α ^ 2) * dist z t ≤ ⟪z -ᵥ t, v⟫ :=
  EuclideanGeometry.exists_nonneg_ray_mem_closedBall_apollonius_iff hα₀ hα₁ hv

/-- Forward-ray tangency and focal right-angle specification: when `0 < α < 1`, `‖v‖ = 1`, and
`⟪z -ᵥ t, v⟫ = Real.sqrt (1 - α ^ 2) * dist z t`, the parameter
`s₀ = dist z t / Real.sqrt (1 - α ^ 2)` is nonnegative, places `(s₀ • v) +ᵥ t` on `apollonius z t α`
at distance `α * s₀` from `z`, is the unique `s ≥ 0` satisfying `dist ((s • v) +ᵥ t) z ≤ α * s`,
and satisfies the right-angle identity `⟪((s₀ • v) +ᵥ t) -ᵥ z, t -ᵥ z⟫ = 0`. -/
theorem ray_apollonius_tangent_spec {z t : P} {α : ℝ} {v : V} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hv : ‖v‖ = 1) (htan : ⟪z -ᵥ t, v⟫ = Real.sqrt (1 - α ^ 2) * dist z t) :
    let s₀ : ℝ := dist z t / Real.sqrt (1 - α ^ 2)
    0 ≤ s₀ ∧
      (s₀ • v) +ᵥ t ∈ apollonius z t α ∧
      dist ((s₀ • v) +ᵥ t) z = α * s₀ ∧
      (∀ s : ℝ, 0 ≤ s → dist ((s • v) +ᵥ t) z ≤ α * s → s = s₀) ∧
      ⟪((s₀ • v) +ᵥ t) -ᵥ z, t -ᵥ z⟫ = 0 :=
  EuclideanGeometry.ray_apollonius_tangent_spec hα₀ hα₁ hv htan

/-- At forward-ray tangency `⟪z -ᵥ t, v⟫ = Real.sqrt (1 - α ^ 2) * dist z t`, the radius vector of
`apollonius z t α` at the point of tangency `((dist z t / Real.sqrt (1 - α ^ 2)) • v) +ᵥ t` is
orthogonal to the ray direction `v`. -/
theorem inner_ray_apollonius_tangent_center_eq_zero {z t : P} {α : ℝ} {v : V} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hv : ‖v‖ = 1) (htan : ⟪z -ᵥ t, v⟫ = Real.sqrt (1 - α ^ 2) * dist z t) :
    let s₀ : ℝ := dist z t / Real.sqrt (1 - α ^ 2)
    ⟪((s₀ • v) +ᵥ t) -ᵥ apolloniusCenter z t α, v⟫ = 0 :=
  EuclideanGeometry.inner_ray_apollonius_tangent_center_eq_zero hα₀ hα₁ hv htan

/-- Strict interior forward-ray chord characterization: when `0 < α < 1`, `‖v‖ = 1`, and
`Real.sqrt (1 - α ^ 2) * dist z t < ⟪z -ᵥ t, v⟫`, the entry and exit parameters
`s₁, s₂ = (⟪z -ᵥ t, v⟫ ∓ δ) / (1 - α ^ 2)` with
`δ = Real.sqrt (⟪z -ᵥ t, v⟫ ^ 2 - (1 - α ^ 2) * dist z t ^ 2)` satisfy `0 ≤ s₁ < s₂`, place both
ray points on `apollonius z t α`, and cut out `[s₁, s₂]` as the exact closed-ball interception
interval on `[0, ∞)`. -/
theorem ray_mem_closedBall_apollonius_iff_mem_Icc {z t : P} {α : ℝ} {v : V} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hv : ‖v‖ = 1) (hlt : Real.sqrt (1 - α ^ 2) * dist z t < ⟪z -ᵥ t, v⟫) :
    let c : ℝ := 1 - α ^ 2
    let δ : ℝ := Real.sqrt (⟪z -ᵥ t, v⟫ ^ 2 - c * dist z t ^ 2)
    let s₁ : ℝ := (⟪z -ᵥ t, v⟫ - δ) / c
    let s₂ : ℝ := (⟪z -ᵥ t, v⟫ + δ) / c
    0 ≤ s₁ ∧ s₁ < s₂ ∧
      (s₁ • v) +ᵥ t ∈ apollonius z t α ∧
      (s₂ • v) +ᵥ t ∈ apollonius z t α ∧
      ∀ s : ℝ, 0 ≤ s →
        ((s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) ↔
          s ∈ Set.Icc s₁ s₂) :=
  EuclideanGeometry.ray_mem_closedBall_apollonius_iff_mem_Icc hα₀ hα₁ hv hlt

/-- Unique forward-ray interception characterization: for `0 < α < 1` and a unit vector `‖v‖ = 1`,
there exists a unique `s ≥ 0` on the forward ray entering the closed Apollonius ball if and only if
`⟪z -ᵥ t, v⟫ = Real.sqrt (1 - α ^ 2) * dist z t`. -/
theorem existsUnique_nonneg_ray_mem_closedBall_apollonius_iff {z t : P} {α : ℝ} {v : V}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hv : ‖v‖ = 1) :
    (∃! s : ℝ, 0 ≤ s ∧
        (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α)) ↔
      ⟪z -ᵥ t, v⟫ = Real.sqrt (1 - α ^ 2) * dist z t :=
  EuclideanGeometry.existsUnique_nonneg_ray_mem_closedBall_apollonius_iff hα₀ hα₁ hv

end ApolloniusGeneral

/-! ### Section 4: Planar Benchmark Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- Concrete planar benchmark on `EuclideanSpace ℝ (Fin 2)`: with `t = 0`, `z = (3, 4)`,
`z' = (4, 3)`, `α = 3 / 5`, and unit ray direction `v = (0, 1)`, the Apollonius circle of `(z, t)`
has center `(75 / 16, 25 / 4)` and radius `75 / 16`, meets the forward ray `s ↦ (s • v) +ᵥ t`
(`s ≥ 0`) at the unique parameter `s₀ = 25 / 4` where the focal right-angle identity holds, while
for `z' = (4, 3)` no `s ≥ 0` on the forward ray enters the closed Apollonius ball. -/
private theorem planar_ray_apollonius_tangent_and_miss_witness :
    let t : EuclideanSpace ℝ (Fin 2) := 0
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let z' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 3]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let α : ℝ := 3 / 5
    z ≠ t ∧ z' ≠ t ∧ ‖v‖ = 1 ∧
      apolloniusCenter z t α = WithLp.toLp 2 ![75 / 16, 25 / 4] ∧
      apolloniusRadius z t α = 75 / 16 ∧
      (∃! s : ℝ, 0 ≤ s ∧
        (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α)) ∧
      (((25 / 4 : ℝ) • v) +ᵥ t) ∈ apollonius z t α ∧
      ⟪(((25 / 4 : ℝ) • v) +ᵥ t) -ᵥ z, t -ᵥ z⟫ = 0 ∧
      ¬ ∃ s : ℝ, 0 ≤ s ∧
        (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z' t α) (apolloniusRadius z' t α) := by
  let t : EuclideanSpace ℝ (Fin 2) := 0
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  let z' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 3]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let α : ℝ := 3 / 5
  have hα₀ : 0 < α := by norm_num [α]
  have hα₁ : α < 1 := by norm_num [α]
  have hzt : z ≠ t := by
    intro h
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [z, t] at h0
  have hz't : z' ≠ t := by
    intro h
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [z', t] at h0
  have hv : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [v, Fin.sum_univ_two]
  have hdist_z : dist z t = 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp only [PiLp.zero_apply, dist_zero_right, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, t, z]
    norm_num
  have hdist_z' : dist z' t = 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp only [PiLp.zero_apply, dist_zero_right, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, t, z']
    norm_num
  have hsqrt : Real.sqrt (1 - α ^ 2) = 4 / 5 := by
    have h1 : 1 - α ^ 2 = (4 / 5 : ℝ) ^ 2 := by norm_num [α]
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hinner_z : ⟪z -ᵥ t, v⟫ = 4 := by
    rw [vsub_eq_sub, EuclideanSpace.inner_eq_star_dotProduct]
    simp [z, t, v, dotProduct, Fin.sum_univ_two]
  have hinner_z' : ⟪z' -ᵥ t, v⟫ = 3 := by
    rw [vsub_eq_sub, EuclideanSpace.inner_eq_star_dotProduct]
    simp [z', t, v, dotProduct, Fin.sum_univ_two]
  have htan : ⟪z -ᵥ t, v⟫ = Real.sqrt (1 - α ^ 2) * dist z t := by
    rw [hinner_z, hsqrt, hdist_z]
    norm_num
  have hcenter : apolloniusCenter z t α = WithLp.toLp 2 ![75 / 16, 25 / 4] := by
    ext i
    rw [apolloniusCenter_def]
    fin_cases i
    · simp only [vsub_eq_sub, sub_zero, vadd_eq_add, Fin.zero_eta, Fin.isValue, PiLp.add_apply,
        PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
        α, z, t]
      norm_num
    · simp only [vsub_eq_sub, sub_zero, vadd_eq_add, Fin.mk_one, Fin.isValue, PiLp.add_apply,
        PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        Nat.succ_eq_add_one, Nat.reduceAdd, α, z, t]
      norm_num
  have hradius : apolloniusRadius z t α = 75 / 16 := by
    rw [apolloniusRadius_of_nonneg_of_lt_one hα₀.le hα₁, hdist_z]
    norm_num [α]
  have hexu : ∃! s : ℝ, 0 ≤ s ∧
      (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z t α) (apolloniusRadius z t α) :=
    (existsUnique_nonneg_ray_mem_closedBall_apollonius_iff hα₀ hα₁ hv).mpr htan
  obtain ⟨-, hmem_s₀, -, -, horth⟩ := ray_apollonius_tangent_spec hα₀ hα₁ hv htan
  have hs₀_eq : dist z t / Real.sqrt (1 - α ^ 2) = (25 / 4 : ℝ) := by
    rw [hdist_z, hsqrt]
    norm_num
  rw [hs₀_eq] at hmem_s₀ horth
  have hmiss : ¬ ∃ s : ℝ, 0 ≤ s ∧
      (s • v) +ᵥ t ∈ Metric.closedBall (apolloniusCenter z' t α) (apolloniusRadius z' t α) := by
    rw [exists_nonneg_ray_mem_closedBall_apollonius_iff hα₀ hα₁ hv, hsqrt, hdist_z', hinner_z']
    norm_num
  exact ⟨hzt, hz't, hv, hcenter, hradius, hexu, hmem_s₀, horth, hmiss⟩

end PlanarWitnesses

end Sphere

end EuclideanGeometry
