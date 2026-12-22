/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.RadicalAxis

import Mathlib.Topology.Order.IntermediateValue

/-!
# Apollonius Spheres, Sublevel Balls, and Forward-Ray Interception

Coordinate-free affine and metric theory of Apollonius spheres, sublevel and superlevel distance
ratio balls, harmonic division along the line of anchors, ball-containment and sphere-intersection
criteria in real normed affine spaces, forward-ray interception cone and tangency right-angle
geometry, and explicit planar coordinate formulas:

* **Apollonius centers, radii, spheres, and harmonic division**: `apolloniusCenter`,
  `apolloniusRadius`, `apolloniusSphere`, `apolloniusInternalPoint`, and
  `apolloniusExternalPoint`, together with sign symmetry, anchor displacement formulas,
  collinearity on the line of anchors, anchor-swap ratio-inversion symmetry, and the harmonic
  diameter property `isDiameter_apolloniusSphere_internal_external`.
* **Exact quadratic locus identity and sublevel balls**: the inner-product identity
  `dist_sq_sub_mul_dist_sq_eq`, sphere membership `mem_apolloniusSphere_iff` and
  `coe_apolloniusSphere_eq`, open/closed sublevel and superlevel ball characterizations
  `dist_lt_apolloniusRadius_iff`, `dist_le_apolloniusRadius_iff`,
  `apolloniusRadius_lt_dist_iff`, and `mem_closedBall_apollonius_iff_of_one_lt`, strict separation
  of the anchors `left_mem_ball_apollonius` and `right_outside_apollonius`, the equal-ratio `k = 1`
  perpendicular-bisector / radical-axis limit and non-sphericity in dimension `≥ 2`, and
  `AffineIsometryEquiv` invariance.
* **Ball containment, sphere-ball intersection, and planar symmetric frames**: sharp metric
  characterizations `closedBall_subset_ball_iff`, `closedBall_subset_closedBall_iff`,
  `ball_subset_closedBall_iff`, `ball_subset_ball_iff`, intermediate-value sphere-ball
  intersection criteria `exists_dist_eq_and_dist_le_iff` and `exists_dist_eq_and_dist_lt_iff` in
  nontrivial real normed affine spaces, coordinate formulas on `EuclideanSpace ℝ (Fin n)` and
  `EuclideanSpace ℝ (Fin 2)`, and symmetric horizontal-anchor formulas.
* **Forward-ray interception cone and tangency geometry**: the ray quadratic identity
  `ray_apollonius_quad_eq`, forward-ray closed-ball characterization
  `ray_mem_closedBall_apollonius_iff`, interception cone criterion
  `exists_nonneg_ray_mem_closedBall_apollonius_iff`, unique tangency criterion
  `existsUnique_nonneg_ray_mem_closedBall_apollonius_iff`, tangency and focal right-angle
  specification `ray_apollonius_tangent_spec`, radial-ray orthogonality
  `inner_ray_apollonius_tangent_center_eq_zero`, and strict interior chord interval
  `ray_mem_closedBall_apollonius_iff_mem_Icc`.

## Main declarations

* `EuclideanGeometry.apolloniusCenter`, `EuclideanGeometry.apolloniusRadius`,
  `EuclideanGeometry.apolloniusSphere`, `EuclideanGeometry.apolloniusInternalPoint`,
  `EuclideanGeometry.apolloniusExternalPoint`,
  `EuclideanGeometry.collinear_pair_apolloniusCenter`,
  `EuclideanGeometry.apolloniusSphere_swap_inv`,
  `EuclideanGeometry.isDiameter_apolloniusSphere_internal_external`,
  `EuclideanGeometry.apolloniusInternalPoint_one`.
* `EuclideanGeometry.dist_sq_sub_mul_dist_sq_eq`, `EuclideanGeometry.mem_apolloniusSphere_iff`,
  `EuclideanGeometry.coe_apolloniusSphere_eq`,
  `EuclideanGeometry.dist_lt_apolloniusRadius_iff`, `EuclideanGeometry.mem_ball_apollonius_iff`,
  `EuclideanGeometry.dist_le_apolloniusRadius_iff`,
  `EuclideanGeometry.mem_closedBall_apollonius_iff`,
  `EuclideanGeometry.apolloniusRadius_lt_dist_iff`,
  `EuclideanGeometry.mem_closedBall_apollonius_iff_of_one_lt`,
  `EuclideanGeometry.left_mem_ball_apollonius`, `EuclideanGeometry.right_outside_apollonius`,
  `EuclideanGeometry.not_exists_sphere_eq_setOf_dist_eq`,
  `EuclideanGeometry.map_apolloniusCenter`, `EuclideanGeometry.apolloniusRadius_map`,
  `EuclideanGeometry.apolloniusSphere_map`, `EuclideanGeometry.mem_apolloniusSphere_map_iff`.
* `EuclideanGeometry.closedBall_subset_ball_iff`, `EuclideanGeometry.ball_subset_closedBall_iff`,
  `EuclideanGeometry.exists_dist_eq_and_dist_le_iff`,
  `EuclideanGeometry.exists_dist_eq_and_dist_lt_iff`,
  `EuclideanGeometry.apolloniusCenter_apply`, `EuclideanGeometry.apolloniusCenter_symm_xAxis`,
  `EuclideanGeometry.apolloniusRadius_symm_xAxis`.
* `EuclideanGeometry.ray_apollonius_quad_eq`, `EuclideanGeometry.ray_mem_closedBall_apollonius_iff`,
  `EuclideanGeometry.exists_nonneg_ray_mem_closedBall_apollonius_iff`,
  `EuclideanGeometry.existsUnique_nonneg_ray_mem_closedBall_apollonius_iff`,
  `EuclideanGeometry.ray_apollonius_tangent_spec`,
  `EuclideanGeometry.inner_ray_apollonius_tangent_center_eq_zero`,
  `EuclideanGeometry.ray_mem_closedBall_apollonius_iff_mem_Icc`.

## References

* Eloy Garcia, David W. Casbeer, Meir Pachter, *Active Target Defense Differential Game with a
  Fast Defender*, arXiv:1502.02747 (2015) (source licensed under CC-PDDC).
-/

public section

open scoped Affine EuclideanSpace Real RealInnerProductSpace

namespace EuclideanGeometry

/-! ### Section 1: Apollonius Centers, Radii, Spheres, and Harmonic Division -/

section AffineDefs

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The Apollonius center associated with anchors `p₁, p₂` and ratio parameter `k`:
`p₁ +ᵥ (k ^ 2 / (1 - k ^ 2)) • (p₁ -ᵥ p₂)`. -/
noncomputable def apolloniusCenter (p₁ p₂ : P) (k : ℝ) : P :=
  (k ^ 2 / (1 - k ^ 2)) • (p₁ -ᵥ p₂) +ᵥ p₁

/-- Definitional formula for `apolloniusCenter`. -/
theorem apolloniusCenter_def (p₁ p₂ : P) (k : ℝ) :
    apolloniusCenter p₁ p₂ k = (k ^ 2 / (1 - k ^ 2)) • (p₁ -ᵥ p₂) +ᵥ p₁ := by rfl

/-- The internal harmonic division point on the line joining `p₁` and `p₂` for ratio `k`:
`p₁ +ᵥ (k / (1 + k)) • (p₂ -ᵥ p₁)`. -/
noncomputable def apolloniusInternalPoint (p₁ p₂ : P) (k : ℝ) : P :=
  (k / (1 + k)) • (p₂ -ᵥ p₁) +ᵥ p₁

/-- Definitional formula for `apolloniusInternalPoint`. -/
theorem apolloniusInternalPoint_def (p₁ p₂ : P) (k : ℝ) :
    apolloniusInternalPoint p₁ p₂ k = (k / (1 + k)) • (p₂ -ᵥ p₁) +ᵥ p₁ := by rfl

/-- The external harmonic division point on the line joining `p₁` and `p₂` for ratio `k`:
`p₁ +ᵥ (k / (1 - k)) • (p₁ -ᵥ p₂)`. -/
noncomputable def apolloniusExternalPoint (p₁ p₂ : P) (k : ℝ) : P :=
  (k / (1 - k)) • (p₁ -ᵥ p₂) +ᵥ p₁

/-- Definitional formula for `apolloniusExternalPoint`. -/
theorem apolloniusExternalPoint_def (p₁ p₂ : P) (k : ℝ) :
    apolloniusExternalPoint p₁ p₂ k = (k / (1 - k)) • (p₁ -ᵥ p₂) +ᵥ p₁ := by rfl

/-- At ratio `k = 0`, the Apollonius center equals the first anchor `p₁`. -/
@[simp, grind =]
theorem apolloniusCenter_zero (p₁ p₂ : P) : apolloniusCenter p₁ p₂ 0 = p₁ := by
  simp [apolloniusCenter]

/-- For coinciding anchors `p₁ = p₂`, the Apollonius center is `p`. -/
@[simp, grind =]
theorem apolloniusCenter_self (p : P) (k : ℝ) : apolloniusCenter p p k = p := by
  simp [apolloniusCenter]

/-- Sign symmetry of `apolloniusCenter` in the ratio parameter `k`. -/
@[simp, grind =]
theorem apolloniusCenter_neg (p₁ p₂ : P) (k : ℝ) :
    apolloniusCenter p₁ p₂ (-k) = apolloniusCenter p₁ p₂ k := by
  simp [apolloniusCenter]

/-- Displacement of `apolloniusCenter p₁ p₂ k` from the first anchor `p₁`. -/
@[simp, grind =]
theorem apolloniusCenter_vsub_left (p₁ p₂ : P) (k : ℝ) :
    apolloniusCenter p₁ p₂ k -ᵥ p₁ = (k ^ 2 / (1 - k ^ 2)) • (p₁ -ᵥ p₂) :=
  vadd_vsub _ _

/-- Displacement of `apolloniusCenter p₁ p₂ k` from the second anchor `p₂` when `k ^ 2 ≠ 1`. -/
theorem apolloniusCenter_vsub_right {p₁ p₂ : P} {k : ℝ} (hk : k ^ 2 ≠ 1) :
    apolloniusCenter p₁ p₂ k -ᵥ p₂ = (1 / (1 - k ^ 2)) • (p₁ -ᵥ p₂) := by
  have h1k : 1 - k ^ 2 ≠ 0 := sub_ne_zero.mpr hk.symm
  calc
    apolloniusCenter p₁ p₂ k -ᵥ p₂ =
        (apolloniusCenter p₁ p₂ k -ᵥ p₁) + (p₁ -ᵥ p₂) := (vsub_add_vsub_cancel _ _ _).symm
    _ = (k ^ 2 / (1 - k ^ 2)) • (p₁ -ᵥ p₂) + (1 : ℝ) • (p₁ -ᵥ p₂) := by
      rw [apolloniusCenter_vsub_left, one_smul]
    _ = (k ^ 2 / (1 - k ^ 2) + 1) • (p₁ -ᵥ p₂) := (add_smul _ _ _).symm
    _ = (1 / (1 - k ^ 2)) • (p₁ -ᵥ p₂) := by
      congr 1
      field_simp [h1k]
      ring

/-- Representation of `apolloniusCenter p₁ p₂ k` relative to the second anchor `p₂` when
`k ^ 2 ≠ 1`. -/
theorem apolloniusCenter_eq_vadd_right {p₁ p₂ : P} {k : ℝ} (hk : k ^ 2 ≠ 1) :
    apolloniusCenter p₁ p₂ k = (1 / (1 - k ^ 2)) • (p₁ -ᵥ p₂) +ᵥ p₂ := by
  rw [← apolloniusCenter_vsub_right hk, vsub_vadd]

/-- The Apollonius center lies on the affine line `line[ℝ, p₁, p₂]` spanned by `p₁` and `p₂`. -/
theorem apolloniusCenter_mem_affineSpan (p₁ p₂ : P) (k : ℝ) :
    apolloniusCenter p₁ p₂ k ∈ line[ℝ, p₁, p₂] :=
  AffineSubspace.smul_vsub_vadd_mem _ _
    (left_mem_affineSpan_pair ℝ p₁ p₂)
    (right_mem_affineSpan_pair ℝ p₁ p₂)
    (left_mem_affineSpan_pair ℝ p₁ p₂)

/-- The anchors `p₁, p₂` and their Apollonius center `apolloniusCenter p₁ p₂ k` are collinear. -/
theorem collinear_pair_apolloniusCenter (p₁ p₂ : P) (k : ℝ) :
    Collinear ℝ ({p₁, p₂, apolloniusCenter p₁ p₂ k} : Set P) := by
  have hmem : apolloniusCenter p₁ p₂ k ∈ line[ℝ, p₁, p₂] := apolloniusCenter_mem_affineSpan p₁ p₂ k
  have hcol : Collinear ℝ ({apolloniusCenter p₁ p₂ k, p₁, p₂} : Set P) :=
    collinear_insert_of_mem_affineSpan_pair hmem
  refine hcol.subset ?_
  intro x hx
  rcases hx with rfl | rfl | rfl <;> simp

/-- Anchor-swap and ratio-inversion symmetry of `apolloniusCenter` when `k ≠ 0` and `k ^ 2 ≠ 1`. -/
theorem apolloniusCenter_swap_inv {p₁ p₂ : P} {k : ℝ} (hk0 : k ≠ 0) (hk1 : k ^ 2 ≠ 1) :
    apolloniusCenter p₂ p₁ k⁻¹ = apolloniusCenter p₁ p₂ k := by
  have h1k : 1 - k ^ 2 ≠ 0 := sub_ne_zero.mpr hk1.symm
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0
  have h1kinv : 1 - (k⁻¹) ^ 2 ≠ 0 := by
    rw [inv_pow]
    intro h
    have : k ^ 2 = 1 := by
      have h' : (k ^ 2)⁻¹ = 1 := by linarith
      exact inv_eq_one.mp h'
    exact hk1 this
  have hcoef : (k⁻¹) ^ 2 / (1 - (k⁻¹) ^ 2) = -(1 / (1 - k ^ 2)) := by
    rw [inv_pow]
    field_simp [h1k, hk2, h1kinv]
    ring
  rw [apolloniusCenter_def, hcoef, neg_smul, ← smul_neg, neg_vsub_eq_vsub_rev,
    ← apolloniusCenter_eq_vadd_right hk1]

/-- For `k ^ 2 ≠ 1`, the midpoint of the internal and external harmonic division points equals
`apolloniusCenter p₁ p₂ k`. -/
theorem midpoint_apolloniusInternalPoint_apolloniusExternalPoint {p₁ p₂ : P} {k : ℝ}
    (hk : k ^ 2 ≠ 1) :
    midpoint ℝ (apolloniusInternalPoint p₁ p₂ k) (apolloniusExternalPoint p₁ p₂ k) =
      apolloniusCenter p₁ p₂ k := by
  have h1k : 1 - k ^ 2 ≠ 0 := sub_ne_zero.mpr hk.symm
  have h1pk : 1 + k ≠ 0 := fun h ↦ hk (by linear_combination (k - 1) * h)
  have h1mk : 1 - k ≠ 0 := fun h ↦ hk (by linear_combination -(k + 1) * h)
  let q₁ := apolloniusInternalPoint p₁ p₂ k
  let q₂ := apolloniusExternalPoint p₁ p₂ k
  have hq₁ : q₁ = (-(k / (1 + k))) • (p₁ -ᵥ p₂) +ᵥ p₁ := by
    dsimp [q₁, apolloniusInternalPoint]
    rw [neg_smul, ← smul_neg, neg_vsub_eq_vsub_rev]
  have hmid : midpoint ℝ q₁ q₂ -ᵥ p₁ = (k ^ 2 / (1 - k ^ 2)) • (p₁ -ᵥ p₂) := by
    calc
      midpoint ℝ q₁ q₂ -ᵥ p₁ =
          (2⁻¹ : ℝ) • ((q₁ -ᵥ p₁) + (q₂ -ᵥ p₁)) := by
        rw [midpoint, AffineMap.lineMap_apply, vadd_vsub_assoc,
          ← vsub_sub_vsub_cancel_right q₂ q₁ p₁, invOf_eq_inv, smul_sub]
        module
      _ = (2⁻¹ * (-(k / (1 + k)) + k / (1 - k))) • (p₁ -ᵥ p₂) := by
        dsimp [q₂]
        rw [hq₁, vadd_vsub, apolloniusExternalPoint_def, vadd_vsub, ← add_smul, smul_smul]
      _ = (k ^ 2 / (1 - k ^ 2)) • (p₁ -ᵥ p₂) := by
        congr 1
        field_simp [h1k, h1pk, h1mk]
        ring
  rw [← vsub_vadd (midpoint ℝ q₁ q₂) p₁, hmid, apolloniusCenter_def]

/-- At ratio `k = 1`, the internal harmonic division point `apolloniusInternalPoint p₁ p₂ 1`
equals the midpoint `midpoint ℝ p₁ p₂`. -/
@[simp, grind =]
theorem apolloniusInternalPoint_one (p₁ p₂ : P) :
    apolloniusInternalPoint p₁ p₂ 1 = midpoint ℝ p₁ p₂ := by
  rw [apolloniusInternalPoint_def, midpoint, AffineMap.lineMap_apply, invOf_eq_inv]
  norm_num

end AffineDefs

section MetricDefs

variable {P : Type*} [MetricSpace P]

/-- The Apollonius radius associated with anchors `p₁, p₂` and ratio parameter `k`:
`|k / (1 - k ^ 2)| * dist p₁ p₂`. -/
noncomputable def apolloniusRadius (p₁ p₂ : P) (k : ℝ) : ℝ :=
  |k / (1 - k ^ 2)| * dist p₁ p₂

/-- Definitional formula for `apolloniusRadius`. -/
theorem apolloniusRadius_def (p₁ p₂ : P) (k : ℝ) :
    apolloniusRadius p₁ p₂ k = |k / (1 - k ^ 2)| * dist p₁ p₂ := by rfl

/-- At ratio `k = 0`, the Apollonius radius vanishes. -/
@[simp, grind =]
theorem apolloniusRadius_zero (p₁ p₂ : P) : apolloniusRadius p₁ p₂ 0 = 0 := by
  simp [apolloniusRadius]

/-- For coinciding anchors `p₁ = p₂`, the Apollonius radius vanishes. -/
@[simp, grind =]
theorem apolloniusRadius_self (p : P) (k : ℝ) : apolloniusRadius p p k = 0 := by
  simp [apolloniusRadius]

/-- Sign symmetry of `apolloniusRadius` in the ratio parameter `k`. -/
@[simp, grind =]
theorem apolloniusRadius_neg (p₁ p₂ : P) (k : ℝ) :
    apolloniusRadius p₁ p₂ (-k) = apolloniusRadius p₁ p₂ k := by
  simp [apolloniusRadius, neg_div]

/-- Symmetry of `apolloniusRadius` in its two anchor points. -/
theorem apolloniusRadius_comm (p₁ p₂ : P) (k : ℝ) :
    apolloniusRadius p₁ p₂ k = apolloniusRadius p₂ p₁ k := by
  simp [apolloniusRadius, dist_comm]

/-- Nonnegativity of `apolloniusRadius`. -/
theorem apolloniusRadius_nonneg (p₁ p₂ : P) (k : ℝ) : 0 ≤ apolloniusRadius p₁ p₂ k :=
  mul_nonneg (abs_nonneg _) dist_nonneg

/-- Strict positivity of `apolloniusRadius` when `p₁ ≠ p₂`, `k ≠ 0`, and `k ^ 2 ≠ 1`. -/
theorem apolloniusRadius_pos {p₁ p₂ : P} {k : ℝ} (hp : p₁ ≠ p₂) (hk0 : k ≠ 0) (hk1 : k ^ 2 ≠ 1) :
    0 < apolloniusRadius p₁ p₂ k :=
  mul_pos (abs_pos.mpr (div_ne_zero hk0 (sub_ne_zero.mpr hk1.symm))) (dist_pos.mpr hp)

/-- Formula for `apolloniusRadius` without absolute values when `0 ≤ k` and `k < 1`. -/
theorem apolloniusRadius_of_nonneg_of_lt_one (p₁ p₂ : P) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    apolloniusRadius p₁ p₂ k = (k / (1 - k ^ 2)) * dist p₁ p₂ := by
  have h1k : 0 < 1 - k ^ 2 := by nlinarith
  rw [apolloniusRadius, abs_of_nonneg (div_nonneg hk0 h1k.le)]

/-- Formula for `apolloniusRadius` without absolute values when `0 < k` and `k < 1`. -/
theorem apolloniusRadius_of_pos_of_lt_one (p₁ p₂ : P) {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    apolloniusRadius p₁ p₂ k = (k / (1 - k ^ 2)) * dist p₁ p₂ :=
  apolloniusRadius_of_nonneg_of_lt_one p₁ p₂ hk0.le hk1

/-- Formula for `apolloniusRadius` without absolute values when `1 < k`. -/
theorem apolloniusRadius_of_one_lt (p₁ p₂ : P) {k : ℝ} (hk1 : 1 < k) :
    apolloniusRadius p₁ p₂ k = (k / (k ^ 2 - 1)) * dist p₁ p₂ := by
  have hk0 : 0 ≤ k := by linarith
  have hk2 : 0 < k ^ 2 - 1 := by nlinarith
  have hneg : k / (1 - k ^ 2) = -(k / (k ^ 2 - 1)) := by
    field_simp [hk2.ne', (show 1 - k ^ 2 ≠ 0 by linarith)]
    ring
  rw [apolloniusRadius, hneg, abs_neg, abs_of_nonneg (div_nonneg hk0 hk2.le)]

/-- Anchor-swap and ratio-inversion symmetry of `apolloniusRadius` for `k ≠ 0`. -/
theorem apolloniusRadius_swap_inv (p₁ p₂ : P) {k : ℝ} (hk0 : k ≠ 0) :
    apolloniusRadius p₂ p₁ k⁻¹ = apolloniusRadius p₁ p₂ k := by
  by_cases hk1 : k ^ 2 = 1
  · have hkinv : (k⁻¹) ^ 2 = 1 := by rw [inv_pow, hk1, inv_one]
    simp [apolloniusRadius, hk1, hkinv]
  · have h1k : 1 - k ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hk1)
    have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0
    have h1kinv : 1 - (k⁻¹) ^ 2 ≠ 0 := by
      rw [inv_pow]
      intro h
      exact hk1 (inv_eq_one.mp (by linarith))
    have hcoef : k⁻¹ / (1 - (k⁻¹) ^ 2) = -(k / (1 - k ^ 2)) := by
      rw [inv_pow]
      field_simp [hk0, hk2, h1k, h1kinv]
      ring
    rw [apolloniusRadius, apolloniusRadius, hcoef, abs_neg, dist_comm]

end MetricDefs

section NormedTorsorBasic

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The Apollonius sphere in `P` with center `apolloniusCenter p₁ p₂ k` and radius
`apolloniusRadius p₁ p₂ k`. -/
noncomputable def apolloniusSphere (p₁ p₂ : P) (k : ℝ) : Sphere P :=
  ⟨apolloniusCenter p₁ p₂ k, apolloniusRadius p₁ p₂ k⟩

/-- Definitional formula for `apolloniusSphere`. -/
theorem apolloniusSphere_def (p₁ p₂ : P) (k : ℝ) :
    apolloniusSphere p₁ p₂ k = ⟨apolloniusCenter p₁ p₂ k, apolloniusRadius p₁ p₂ k⟩ := by rfl

/-- Center of `apolloniusSphere p₁ p₂ k`. -/
@[simp, grind =]
theorem apolloniusSphere_center (p₁ p₂ : P) (k : ℝ) :
    (apolloniusSphere p₁ p₂ k).center = apolloniusCenter p₁ p₂ k := by rfl

/-- Radius of `apolloniusSphere p₁ p₂ k`. -/
@[simp, grind =]
theorem apolloniusSphere_radius (p₁ p₂ : P) (k : ℝ) :
    (apolloniusSphere p₁ p₂ k).radius = apolloniusRadius p₁ p₂ k := by rfl

/-- Sign symmetry of `apolloniusSphere` in the ratio parameter `k`. -/
@[simp, grind =]
theorem apolloniusSphere_neg (p₁ p₂ : P) (k : ℝ) :
    apolloniusSphere p₁ p₂ (-k) = apolloniusSphere p₁ p₂ k := by
  ext <;> simp

/-- Distance from `apolloniusCenter p₁ p₂ k` to the first anchor `p₁`. -/
theorem dist_apolloniusCenter_left (p₁ p₂ : P) (k : ℝ) :
    dist (apolloniusCenter p₁ p₂ k) p₁ = |k ^ 2 / (1 - k ^ 2)| * dist p₁ p₂ := by
  rw [dist_eq_norm_vsub V, apolloniusCenter_vsub_left, norm_smul, Real.norm_eq_abs,
    ← dist_eq_norm_vsub V]

/-- Distance from `apolloniusCenter p₁ p₂ k` to `p₁` when `k ^ 2 < 1`. -/
theorem dist_apolloniusCenter_left_of_lt_one (p₁ p₂ : P) {k : ℝ} (hk : k ^ 2 < 1) :
    dist (apolloniusCenter p₁ p₂ k) p₁ = (k ^ 2 / (1 - k ^ 2)) * dist p₁ p₂ := by
  have hnonneg : 0 ≤ k ^ 2 / (1 - k ^ 2) := div_nonneg (sq_nonneg k) (sub_nonneg.mpr hk.le)
  rw [dist_apolloniusCenter_left, abs_of_nonneg hnonneg]

/-- Distance from `apolloniusCenter p₁ p₂ k` to the second anchor `p₂` when `k ^ 2 ≠ 1`. -/
theorem dist_apolloniusCenter_right {p₁ p₂ : P} {k : ℝ} (hk : k ^ 2 ≠ 1) :
    dist (apolloniusCenter p₁ p₂ k) p₂ = |1 / (1 - k ^ 2)| * dist p₁ p₂ := by
  rw [dist_eq_norm_vsub V, apolloniusCenter_vsub_right hk, norm_smul, Real.norm_eq_abs,
    ← dist_eq_norm_vsub V]

/-- Distance from `apolloniusCenter p₁ p₂ k` to `p₂` when `k ^ 2 < 1`. -/
theorem dist_apolloniusCenter_right_of_lt_one (p₁ p₂ : P) {k : ℝ} (hk : k ^ 2 < 1) :
    dist (apolloniusCenter p₁ p₂ k) p₂ = (1 / (1 - k ^ 2)) * dist p₁ p₂ := by
  have hpos : 0 < 1 - k ^ 2 := sub_pos.mpr hk
  rw [dist_apolloniusCenter_right hk.ne, abs_of_nonneg (div_nonneg zero_le_one hpos.le)]

/-- Anchor-swap and ratio-inversion symmetry of `apolloniusSphere` when `k ≠ 0` and `k ^ 2 ≠ 1`. -/
theorem apolloniusSphere_swap_inv {p₁ p₂ : P} {k : ℝ} (hk0 : k ≠ 0) (hk1 : k ^ 2 ≠ 1) :
    apolloniusSphere p₂ p₁ k⁻¹ = apolloniusSphere p₁ p₂ k :=
  Sphere.ext (apolloniusCenter_swap_inv hk0 hk1) (apolloniusRadius_swap_inv p₁ p₂ hk0)

/-- For `0 ≤ k` and `k ≠ 1`, the internal harmonic division point lies on `apolloniusSphere`. -/
theorem apolloniusInternalPoint_mem_apolloniusSphere {p₁ p₂ : P} {k : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k ≠ 1) : apolloniusInternalPoint p₁ p₂ k ∈ apolloniusSphere p₁ p₂ k := by
  have hk2 : k ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with rfl | rfl
    · exact hk1 rfl
    · linarith
  have h1k : 1 - k ^ 2 ≠ 0 := sub_ne_zero.mpr hk2.symm
  have h1pk : 1 + k ≠ 0 := by linarith
  rw [mem_sphere, apolloniusSphere_center, apolloniusSphere_radius, dist_eq_norm_vsub V]
  have hv :
      apolloniusInternalPoint p₁ p₂ k -ᵥ apolloniusCenter p₁ p₂ k =
        (-(k / (1 - k ^ 2))) • (p₁ -ᵥ p₂) := by
    calc
      apolloniusInternalPoint p₁ p₂ k -ᵥ apolloniusCenter p₁ p₂ k =
          (apolloniusInternalPoint p₁ p₂ k -ᵥ p₁) - (apolloniusCenter p₁ p₂ k -ᵥ p₁) :=
        (vsub_sub_vsub_cancel_right _ _ _).symm
      _ = (-(k / (1 + k)) - k ^ 2 / (1 - k ^ 2)) • (p₁ -ᵥ p₂) := by
        rw [apolloniusInternalPoint_def, vadd_vsub, apolloniusCenter_vsub_left,
          ← neg_vsub_eq_vsub_rev p₁ p₂, smul_neg, ← neg_smul, sub_smul]
      _ = (-(k / (1 - k ^ 2))) • (p₁ -ᵥ p₂) := by
        congr 1
        field_simp [h1k, h1pk]
        ring
  rw [hv, norm_smul, Real.norm_eq_abs, abs_neg, ← dist_eq_norm_vsub V, apolloniusRadius]

/-- For `0 ≤ k` and `k ≠ 1`, the internal and external harmonic division points form a diameter of
`apolloniusSphere p₁ p₂ k`. -/
theorem isDiameter_apolloniusSphere_internal_external {p₁ p₂ : P} {k : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k ≠ 1) :
    (apolloniusSphere p₁ p₂ k).IsDiameter (apolloniusInternalPoint p₁ p₂ k)
      (apolloniusExternalPoint p₁ p₂ k) := by
  have hk2 : k ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with rfl | rfl
    · exact hk1 rfl
    · linarith
  exact ⟨apolloniusInternalPoint_mem_apolloniusSphere hk0 hk1,
    midpoint_apolloniusInternalPoint_apolloniusExternalPoint hk2⟩

/-- For `0 ≤ k` and `k ≠ 1`, the external harmonic division point lies on `apolloniusSphere`. -/
theorem apolloniusExternalPoint_mem_apolloniusSphere {p₁ p₂ : P} {k : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k ≠ 1) : apolloniusExternalPoint p₁ p₂ k ∈ apolloniusSphere p₁ p₂ k :=
  (isDiameter_apolloniusSphere_internal_external hk0 hk1).right_mem

section IsometryInvariance

variable {V' P' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [MetricSpace P']
  [NormedAddTorsor V' P']

/-- Affine isometry equivalences commute with `apolloniusCenter`. -/
@[simp]
theorem map_apolloniusCenter (Phi : P ≃ᵃⁱ[ℝ] P') (p₁ p₂ : P) (k : ℝ) :
    Phi (apolloniusCenter p₁ p₂ k) = apolloniusCenter (Phi p₁) (Phi p₂) k := by
  rw [apolloniusCenter_def, apolloniusCenter_def]
  change Phi.toAffineMap ((k ^ 2 / (1 - k ^ 2)) • (p₁ -ᵥ p₂) +ᵥ p₁) = _
  rw [AffineMap.map_vadd, LinearMap.map_smul, AffineMap.linear_apply_vsub]
  rfl

/-- Affine isometry equivalences preserve `apolloniusRadius`. -/
@[simp]
theorem apolloniusRadius_map (Phi : P ≃ᵃⁱ[ℝ] P') (p₁ p₂ : P) (k : ℝ) :
    apolloniusRadius (Phi p₁) (Phi p₂) k = apolloniusRadius p₁ p₂ k := by
  simp [apolloniusRadius, Phi.dist_map]

/-- An affine isometry equivalence maps `apolloniusSphere p₁ p₂ k` onto
`apolloniusSphere (Phi p₁) (Phi p₂) k`. -/
theorem image_apolloniusSphere (Phi : P ≃ᵃⁱ[ℝ] P') (p₁ p₂ : P) (k : ℝ) :
    Phi '' (apolloniusSphere p₁ p₂ k : Set P) =
      (apolloniusSphere (Phi p₁) (Phi p₂) k : Set P') := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change dist (Phi x) (apolloniusCenter (Phi p₁) (Phi p₂) k) =
      apolloniusRadius (Phi p₁) (Phi p₂) k
    rw [← map_apolloniusCenter, Phi.dist_map, apolloniusRadius_map]
    exact Metric.mem_sphere.mp hx
  · intro hy
    refine ⟨Phi.symm y, ?_, Phi.apply_symm_apply y⟩
    rw [Metric.mem_sphere, apolloniusSphere_center, apolloniusSphere_radius]
    have hy' : dist y (Phi (apolloniusCenter p₁ p₂ k)) = apolloniusRadius p₁ p₂ k := by
      simpa only [Metric.mem_sphere, apolloniusSphere_center, apolloniusSphere_radius,
        map_apolloniusCenter, apolloniusRadius_map] using hy
    rwa [← Phi.dist_map (Phi.symm y) (apolloniusCenter p₁ p₂ k), Phi.apply_symm_apply]

/-- Transport formula for `apolloniusSphere` under an affine isometry equivalence. -/
theorem apolloniusSphere_map (Phi : P ≃ᵃⁱ[ℝ] P') (p₁ p₂ : P) (k : ℝ) :
    apolloniusSphere (Phi p₁) (Phi p₂) k =
      ⟨Phi (apolloniusCenter p₁ p₂ k), apolloniusRadius p₁ p₂ k⟩ := by
  ext
  · rw [apolloniusSphere_center, map_apolloniusCenter]
  · rw [apolloniusSphere_radius, apolloniusRadius_map]

/-- Affine isometry equivalences preserve membership in `apolloniusSphere`. -/
@[simp, grind =]
theorem mem_apolloniusSphere_map_iff (Phi : P ≃ᵃⁱ[ℝ] P') (x p₁ p₂ : P) (k : ℝ) :
    Phi x ∈ apolloniusSphere (Phi p₁) (Phi p₂) k ↔ x ∈ apolloniusSphere p₁ p₂ k := by
  rw [mem_sphere, mem_sphere, apolloniusSphere_center, apolloniusSphere_radius,
    apolloniusSphere_center, apolloniusSphere_radius, ← map_apolloniusCenter, Phi.dist_map,
    apolloniusRadius_map]

end IsometryInvariance

end NormedTorsorBasic

/-! ### Section 2: Quadratic Locus Identity, Sublevel Balls, and Equal-Ratio Limit -/

section EuclideanLocus

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Exact quadratic Apollonius identity: for `k ^ 2 ≠ 1` and every `x : P`,
`dist x p₁ ^ 2 - k ^ 2 * dist x p₂ ^ 2 =
  (1 - k ^ 2) * (dist x (apolloniusCenter p₁ p₂ k) ^ 2 - apolloniusRadius p₁ p₂ k ^ 2)`. -/
theorem dist_sq_sub_mul_dist_sq_eq (x p₁ p₂ : P) {k : ℝ} (hk : k ^ 2 ≠ 1) :
    dist x p₁ ^ 2 - k ^ 2 * dist x p₂ ^ 2 =
      (1 - k ^ 2) * (dist x (apolloniusCenter p₁ p₂ k) ^ 2 - apolloniusRadius p₁ p₂ k ^ 2) := by
  have h1k : 1 - k ^ 2 ≠ 0 := sub_ne_zero.mpr hk.symm
  let u : V := x -ᵥ p₁
  let v : V := p₁ -ᵥ p₂
  let t : ℝ := k ^ 2 / (1 - k ^ 2)
  have hx₂ : x -ᵥ p₂ = u + v := (vsub_add_vsub_cancel x p₁ p₂).symm
  have hxc : x -ᵥ apolloniusCenter p₁ p₂ k = u - t • v := by
    rw [← vsub_sub_vsub_cancel_right x (apolloniusCenter p₁ p₂ k) p₁, apolloniusCenter_vsub_left]
  have hd₁ : dist x p₁ ^ 2 = ‖u‖ ^ 2 := by rw [dist_eq_norm_vsub V]
  have hd₂ : dist x p₂ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := by
    rw [dist_eq_norm_vsub V, hx₂, norm_add_sq_real]
  have hdc :
      dist x (apolloniusCenter p₁ p₂ k) ^ 2 = ‖u‖ ^ 2 - 2 * t * ⟪u, v⟫ + t ^ 2 * ‖v‖ ^ 2 := by
    rw [dist_eq_norm_vsub V, hxc, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hdr : apolloniusRadius p₁ p₂ k ^ 2 = (k ^ 2 / (1 - k ^ 2) ^ 2) * ‖v‖ ^ 2 := by
    rw [apolloniusRadius, mul_pow, sq_abs, div_pow, dist_eq_norm_vsub V]
  rw [hd₁, hd₂, hdc, hdr]
  dsimp [t]
  field_simp [h1k]
  ring

private lemma nonneg_lt_iff_sq_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a < b ↔ a ^ 2 < b ^ 2 := by
  rw [← not_le, ← not_le, sq_le_sq₀ hb ha]

/-- For `0 ≤ k` and `k ≠ 1`, a point `x` lies on `apolloniusSphere p₁ p₂ k` if and only if
`dist x p₁ = k * dist x p₂`. -/
theorem mem_apolloniusSphere_iff {x p₁ p₂ : P} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≠ 1) :
    x ∈ apolloniusSphere p₁ p₂ k ↔ dist x p₁ = k * dist x p₂ := by
  have hk2 : k ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with rfl | rfl
    · exact hk1 rfl
    · linarith
  have h1k : 1 - k ^ 2 ≠ 0 := sub_ne_zero.mpr hk2.symm
  have hr0 : 0 ≤ apolloniusRadius p₁ p₂ k := apolloniusRadius_nonneg p₁ p₂ k
  have hkd0 : 0 ≤ k * dist x p₂ := mul_nonneg hk0 dist_nonneg
  rw [mem_sphere, apolloniusSphere_center, apolloniusSphere_radius,
    ← sq_eq_sq₀ dist_nonneg hr0, ← sq_eq_sq₀ dist_nonneg hkd0, mul_pow,
    ← sub_eq_zero (a := dist x p₁ ^ 2), dist_sq_sub_mul_dist_sq_eq x p₁ p₂ hk2,
    mul_eq_zero, or_iff_right h1k, sub_eq_zero]

/-- For `0 ≤ k` and `k ≠ 1`, the carrier of `apolloniusSphere p₁ p₂ k` equals
`{x : P | dist x p₁ = k * dist x p₂}`. -/
theorem coe_apolloniusSphere_eq {p₁ p₂ : P} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≠ 1) :
    (apolloniusSphere p₁ p₂ k : Set P) = {x : P | dist x p₁ = k * dist x p₂} := by
  ext x
  exact mem_apolloniusSphere_iff hk0 hk1

/-- For `0 ≤ k` and `k < 1`, `dist x (apolloniusCenter p₁ p₂ k) < apolloniusRadius p₁ p₂ k` holds if
and only if `dist x p₁ < k * dist x p₂`. -/
theorem dist_lt_apolloniusRadius_iff {x p₁ p₂ : P} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    dist x (apolloniusCenter p₁ p₂ k) < apolloniusRadius p₁ p₂ k ↔
      dist x p₁ < k * dist x p₂ := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have h1k : 0 < 1 - k ^ 2 := sub_pos.mpr hk2
  rw [nonneg_lt_iff_sq_lt dist_nonneg (apolloniusRadius_nonneg p₁ p₂ k),
    nonneg_lt_iff_sq_lt dist_nonneg (mul_nonneg hk0 dist_nonneg), mul_pow,
    ← sub_neg, ← sub_neg (a := dist x p₁ ^ 2), dist_sq_sub_mul_dist_sq_eq x p₁ p₂ hk2.ne,
    mul_neg_iff]
  constructor
  · intro h
    exact Or.inl ⟨h1k, h⟩
  · rintro (⟨-, h⟩ | ⟨hfalse, -⟩)
    · exact h
    · linarith

/-- Open-ball form of `dist_lt_apolloniusRadius_iff`: for `0 ≤ k` and `k < 1`, membership in
`Metric.ball (apolloniusCenter p₁ p₂ k) (apolloniusRadius p₁ p₂ k)` is equivalent to
`dist x p₁ < k * dist x p₂`. -/
theorem mem_ball_apollonius_iff {x p₁ p₂ : P} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    x ∈ Metric.ball (apolloniusCenter p₁ p₂ k) (apolloniusRadius p₁ p₂ k) ↔
      dist x p₁ < k * dist x p₂ := by
  rw [Metric.mem_ball, dist_lt_apolloniusRadius_iff hk0 hk1]

/-- For `0 ≤ k` and `k < 1`, `dist x (apolloniusCenter p₁ p₂ k) ≤ apolloniusRadius p₁ p₂ k` holds if
and only if `dist x p₁ ≤ k * dist x p₂`. -/
theorem dist_le_apolloniusRadius_iff {x p₁ p₂ : P} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    dist x (apolloniusCenter p₁ p₂ k) ≤ apolloniusRadius p₁ p₂ k ↔
      dist x p₁ ≤ k * dist x p₂ := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have h1k : 0 < 1 - k ^ 2 := sub_pos.mpr hk2
  rw [← sq_le_sq₀ dist_nonneg (apolloniusRadius_nonneg p₁ p₂ k),
    ← sq_le_sq₀ dist_nonneg (mul_nonneg hk0 dist_nonneg), mul_pow,
    ← sub_nonpos, ← sub_nonpos (a := dist x p₁ ^ 2), dist_sq_sub_mul_dist_sq_eq x p₁ p₂ hk2.ne,
    mul_nonpos_iff]
  constructor
  · intro h
    exact Or.inl ⟨h1k.le, h⟩
  · rintro (⟨-, h⟩ | ⟨hfalse, -⟩)
    · exact h
    · linarith

/-- Closed-ball form of `dist_le_apolloniusRadius_iff`: for `0 ≤ k` and `k < 1`, membership in
`Metric.closedBall (apolloniusCenter p₁ p₂ k) (apolloniusRadius p₁ p₂ k)` is equivalent to
`dist x p₁ ≤ k * dist x p₂`. -/
theorem mem_closedBall_apollonius_iff {x p₁ p₂ : P} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    x ∈ Metric.closedBall (apolloniusCenter p₁ p₂ k) (apolloniusRadius p₁ p₂ k) ↔
      dist x p₁ ≤ k * dist x p₂ := by
  rw [Metric.mem_closedBall, dist_le_apolloniusRadius_iff hk0 hk1]

/-- Strict exterior characterization for `0 ≤ k` and `k < 1`:
`apolloniusRadius p₁ p₂ k < dist x (apolloniusCenter p₁ p₂ k) ↔ k * dist x p₂ < dist x p₁`. -/
theorem apolloniusRadius_lt_dist_iff {x p₁ p₂ : P} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    apolloniusRadius p₁ p₂ k < dist x (apolloniusCenter p₁ p₂ k) ↔
      k * dist x p₂ < dist x p₁ := by
  rw [← not_le, dist_le_apolloniusRadius_iff hk0 hk1, not_le]

/-- Weak exterior characterization for `0 ≤ k` and `k < 1`:
`apolloniusRadius p₁ p₂ k ≤ dist x (apolloniusCenter p₁ p₂ k) ↔ k * dist x p₂ ≤ dist x p₁`. -/
theorem apolloniusRadius_le_dist_iff {x p₁ p₂ : P} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    apolloniusRadius p₁ p₂ k ≤ dist x (apolloniusCenter p₁ p₂ k) ↔
      k * dist x p₂ ≤ dist x p₁ := by
  rw [← not_lt, dist_lt_apolloniusRadius_iff hk0 hk1, not_lt]

/-- Superlevel open-ball characterization when `1 < k`:
`dist x (apolloniusCenter p₁ p₂ k) < apolloniusRadius p₁ p₂ k ↔ k * dist x p₂ < dist x p₁`. -/
theorem dist_lt_apolloniusRadius_iff_of_one_lt {x p₁ p₂ : P} {k : ℝ} (hk1 : 1 < k) :
    dist x (apolloniusCenter p₁ p₂ k) < apolloniusRadius p₁ p₂ k ↔
      k * dist x p₂ < dist x p₁ := by
  have hk0 : 0 < k := by linarith
  have hinv_lt : k⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk1
  have hk2 : k ^ 2 ≠ 1 := by nlinarith
  rw [← apolloniusCenter_swap_inv hk0.ne' hk2, ← apolloniusRadius_swap_inv p₁ p₂ hk0.ne',
    dist_lt_apolloniusRadius_iff (inv_nonneg.mpr hk0.le) hinv_lt]
  constructor <;> intro h
  · have h' := mul_lt_mul_of_pos_left h hk0
    rwa [← mul_assoc, mul_inv_cancel₀ hk0.ne', one_mul] at h'
  · have h' := mul_lt_mul_of_pos_left h (inv_pos.mpr hk0)
    rwa [← mul_assoc, inv_mul_cancel₀ hk0.ne', one_mul] at h'

/-- Superlevel closed-ball characterization when `1 < k`:
`dist x (apolloniusCenter p₁ p₂ k) ≤ apolloniusRadius p₁ p₂ k ↔ k * dist x p₂ ≤ dist x p₁`. -/
theorem dist_le_apolloniusRadius_iff_of_one_lt {x p₁ p₂ : P} {k : ℝ} (hk1 : 1 < k) :
    dist x (apolloniusCenter p₁ p₂ k) ≤ apolloniusRadius p₁ p₂ k ↔
      k * dist x p₂ ≤ dist x p₁ := by
  have hk0 : 0 < k := by linarith
  have hinv_lt : k⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk1
  have hk2 : k ^ 2 ≠ 1 := by nlinarith
  rw [← apolloniusCenter_swap_inv hk0.ne' hk2, ← apolloniusRadius_swap_inv p₁ p₂ hk0.ne',
    dist_le_apolloniusRadius_iff (inv_nonneg.mpr hk0.le) hinv_lt]
  constructor <;> intro h
  · have h' := mul_le_mul_of_nonneg_left h hk0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hk0.ne', one_mul] at h'
  · have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hk0.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hk0.ne', one_mul] at h'

/-- Closed-ball form of `dist_le_apolloniusRadius_iff_of_one_lt`: for `1 < k`, membership in
`Metric.closedBall (apolloniusCenter p₁ p₂ k) (apolloniusRadius p₁ p₂ k)` is equivalent to
`k * dist x p₂ ≤ dist x p₁`. -/
theorem mem_closedBall_apollonius_iff_of_one_lt {x p₁ p₂ : P} {k : ℝ} (hk1 : 1 < k) :
    x ∈ Metric.closedBall (apolloniusCenter p₁ p₂ k) (apolloniusRadius p₁ p₂ k) ↔
      k * dist x p₂ ≤ dist x p₁ := by
  rw [Metric.mem_closedBall, dist_le_apolloniusRadius_iff_of_one_lt hk1]

/-- For distinct anchors `p₁ ≠ p₂` and `0 < k < 1`, the first anchor `p₁` lies strictly inside the
Apollonius open ball. -/
theorem left_mem_ball_apollonius {p₁ p₂ : P} {k : ℝ} (hp : p₁ ≠ p₂) (hk0 : 0 < k) (hk1 : k < 1) :
    dist p₁ (apolloniusCenter p₁ p₂ k) < apolloniusRadius p₁ p₂ k := by
  rw [dist_lt_apolloniusRadius_iff hk0.le hk1, dist_self]
  exact mul_pos hk0 (dist_pos.mpr hp)

/-- Set-membership form of `left_mem_ball_apollonius`. -/
theorem mem_ball_apollonius_left {p₁ p₂ : P} {k : ℝ} (hp : p₁ ≠ p₂) (hk0 : 0 < k) (hk1 : k < 1) :
    p₁ ∈ Metric.ball (apolloniusCenter p₁ p₂ k) (apolloniusRadius p₁ p₂ k) :=
  left_mem_ball_apollonius hp hk0 hk1

/-- For distinct anchors `p₁ ≠ p₂` and `0 < k < 1`, the second anchor `p₂` lies strictly outside
the closed Apollonius ball. -/
theorem right_outside_apollonius {p₁ p₂ : P} {k : ℝ} (hp : p₁ ≠ p₂) (hk0 : 0 < k) (hk1 : k < 1) :
    apolloniusRadius p₁ p₂ k < dist p₂ (apolloniusCenter p₁ p₂ k) := by
  rw [apolloniusRadius_lt_dist_iff hk0.le hk1, dist_self, mul_zero]
  exact dist_pos.mpr hp.symm

/-- Equal-ratio (`k = 1`) limit: `dist x p₁ = 1 * dist x p₂` holds if and only if `x` belongs to the
perpendicular bisector `AffineSubspace.perpBisector p₁ p₂`. -/
theorem dist_eq_one_mul_iff_mem_perpBisector (x p₁ p₂ : P) :
    dist x p₁ = 1 * dist x p₂ ↔ x ∈ AffineSubspace.perpBisector p₁ p₂ := by
  rw [one_mul, ← AffineSubspace.mem_perpBisector_iff_dist_eq]

/-- Set equality between the equal-distance locus `{x | dist x p₁ = dist x p₂}` and
`AffineSubspace.perpBisector p₁ p₂`, equivalently characterized by midpoint orthogonality
`⟪x -ᵥ midpoint ℝ p₁ p₂, p₂ -ᵥ p₁⟫ = 0`. -/
theorem setOf_dist_eq_eq_perpBisector (p₁ p₂ : P) :
    {x : P | dist x p₁ = dist x p₂} = (AffineSubspace.perpBisector p₁ p₂ : Set P) := by
  ext x
  exact AffineSubspace.mem_perpBisector_iff_dist_eq.symm

/-- The radical axis of the zero-radius spheres centered at `p₁` and `p₂` equals
`AffineSubspace.perpBisector p₁ p₂`. -/
theorem radicalAxis_zero_radius_eq_perpBisector (p₁ p₂ : P) :
    (Sphere.radicalAxis ⟨p₁, 0⟩ ⟨p₂, 0⟩ : AffineSubspace ℝ P) =
      AffineSubspace.perpBisector p₁ p₂ :=
  Sphere.radicalAxis_eq_perpBisector_of_radius_sq_eq rfl

/-- In a real Euclidean affine space of dimension at least `2` (`2 ≤ Module.rank ℝ V`), for
distinct anchors `p₁ ≠ p₂`, the equal-ratio locus `{x | dist x p₁ = dist x p₂}` is unbounded. -/
theorem not_isBounded_setOf_dist_eq {p₁ p₂ : P} (hdim : 2 ≤ Module.rank ℝ V) (hp : p₁ ≠ p₂) :
    ¬ Bornology.IsBounded {x : P | dist x p₁ = dist x p₂} := by
  let v : V := p₂ -ᵥ p₁
  have hv : v ≠ 0 := vsub_ne_zero.mpr hp.symm
  let K : Submodule ℝ V := ℝ ∙ v
  have hK_rank : Module.rank ℝ K ≤ 1 := by
    simpa [K] using rank_span_le (R := ℝ) ({v} : Set V)
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hV_le : Module.rank ℝ V ≤ 1 := by
      rw [← rank_top ℝ V, ← htop]
      exact hK_rank
    have h21 : (2 : Cardinal) ≤ 1 := hdim.trans hV_le
    exact (by norm_num : ¬ ((2 : Cardinal) ≤ 1)) h21
  have hex : ∃ u : V, u ∉ K := by
    by_contra hnot
    push Not at hnot
    exact hK_ne_top (Submodule.eq_top_iff'.mpr hnot)
  obtain ⟨u, hu⟩ := hex
  let c : ℝ := ⟪v, u⟫ / ⟪v, v⟫
  let w : V := u - c • v
  have hw0 : w ≠ 0 := by
    intro hw
    have hu_eq : u = c • v := sub_eq_zero.mp hw
    apply hu
    rw [hu_eq]
    exact Submodule.smul_mem K c (Submodule.subset_span (Set.mem_singleton v))
  have hvv_ne : ⟪v, v⟫ ≠ 0 := inner_self_eq_zero.not.mpr hv
  have hw_orth : ⟪w, v⟫ = 0 := by
    dsimp [w, c]
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm v u, div_mul_cancel₀ _ hvv_ne,
      sub_self]
  have hw_norm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let m := midpoint ℝ p₁ p₂
  intro hbdd
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall m |>.mp hbdd
  let t : ℝ := (max R 0 + 1) / ‖w‖
  let x : P := (t • w) +ᵥ m
  have hx_mem : x ∈ {z : P | dist z p₁ = dist z p₂} := by
    rw [setOf_dist_eq_eq_perpBisector, AffineSubspace.mem_coe,
      AffineSubspace.mem_perpBisector_iff_inner_eq_zero]
    dsimp [x]
    rw [vadd_vsub, real_inner_smul_left, hw_orth, mul_zero]
  have hx_le : dist x m ≤ R := Metric.mem_closedBall.mp (hR hx_mem)
  have ht_pos : 0 < t := div_pos (by positivity) hw_norm
  have hx_dist : dist x m = max R 0 + 1 := by
    dsimp [x]
    rw [dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp [t]
    exact div_mul_cancel₀ _ hw_norm.ne'
  linarith [le_max_left R 0]

/-- Threshold sharpness at `k = 1`: in a real Euclidean affine space of dimension at least `2`
(`2 ≤ Module.rank ℝ V`), for distinct anchors `p₁ ≠ p₂`, the equal-ratio locus
`{x | dist x p₁ = dist x p₂}` does not coincide with any sphere in `P`. -/
theorem not_exists_sphere_eq_setOf_dist_eq {p₁ p₂ : P} (hdim : 2 ≤ Module.rank ℝ V)
    (hp : p₁ ≠ p₂) : ¬ ∃ s : Sphere P, {x : P | dist x p₁ = dist x p₂} = (s : Set P) := by
  rintro ⟨s, hs⟩
  exact not_isBounded_setOf_dist_eq hdim hp (hs.symm ▸ Metric.isBounded_sphere)

end EuclideanLocus

/-! ### Section 3: Ball Containment, Sphere Intersection, and Planar Coordinates -/

section BallContainmentAndIntersection

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Nontrivial V]

include V

/-- Farthest-point existence on a sphere in a nontrivial real normed affine space: for any centers
`c₁, c₂ : P` and radius `0 ≤ r₁`, there exists `q : P` with `dist q c₁ = r₁` and
`dist q c₂ = dist c₁ c₂ + r₁`. -/
theorem exists_mem_sphere_dist_eq_add (c₁ c₂ : P) {r₁ : ℝ} (hr₁ : 0 ≤ r₁) :
    ∃ q : P, dist q c₁ = r₁ ∧ dist q c₂ = dist c₁ c₂ + r₁ := by
  by_cases hc : c₁ = c₂
  · subst hc
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : V := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
    refine ⟨(r₁ • u) +ᵥ c₁, ?_, ?_⟩
    · rw [dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_of_nonneg hr₁, hu, mul_one]
    · rw [dist_self, zero_add, dist_eq_norm_vsub V, vadd_vsub, norm_smul,
        Real.norm_of_nonneg hr₁, hu, mul_one]
  · let d := dist c₁ c₂
    have hd : 0 < d := dist_pos.mpr hc
    let u : V := d⁻¹ • (c₁ -ᵥ c₂)
    have hu : ‖u‖ = 1 := by
      dsimp [u, d]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm_vsub V,
        inv_mul_cancel₀ hd.ne']
    let q : P := (r₁ • u) +ᵥ c₁
    refine ⟨q, ?_, ?_⟩
    · dsimp [q]
      rw [dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_of_nonneg hr₁, hu, mul_one]
    · have hqc₂ : q -ᵥ c₂ = (1 + r₁ * d⁻¹) • (c₁ -ᵥ c₂) := by
        dsimp [q, u]
        rw [vadd_vsub_assoc, smul_smul, add_smul, one_smul, add_comm]
      have hpos : 0 ≤ 1 + r₁ * d⁻¹ :=
        add_nonneg zero_le_one (mul_nonneg hr₁ (inv_nonneg.mpr hd.le))
      rw [dist_eq_norm_vsub V, hqc₂, norm_smul, Real.norm_of_nonneg hpos, ← dist_eq_norm_vsub V]
      change (1 + r₁ * d⁻¹) * d = d + r₁
      field_simp [hd.ne']

/-- In a nontrivial real normed affine space, for `0 ≤ r₁`, `Metric.closedBall c₁ r₁` is contained
in `Metric.ball c₂ r₂` if and only if `dist c₁ c₂ + r₁ < r₂`. -/
theorem closedBall_subset_ball_iff {c₁ c₂ : P} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    Metric.closedBall c₁ r₁ ⊆ Metric.ball c₂ r₂ ↔ dist c₁ c₂ + r₁ < r₂ := by
  constructor
  · intro hsub
    obtain ⟨q, hq₁, hq₂⟩ := exists_mem_sphere_dist_eq_add c₁ c₂ hr₁
    have hq_in : q ∈ Metric.ball c₂ r₂ := hsub (Metric.mem_closedBall.mpr hq₁.le)
    rw [Metric.mem_ball, hq₂] at hq_in
    exact hq_in
  · intro hlt x hx
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    linarith [dist_triangle x c₁ c₂]

/-- In a nontrivial real normed affine space, for `0 ≤ r₁`, `Metric.closedBall c₁ r₁` is contained
in `Metric.closedBall c₂ r₂` if and only if `dist c₁ c₂ + r₁ ≤ r₂`. -/
theorem closedBall_subset_closedBall_iff {c₁ c₂ : P} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    Metric.closedBall c₁ r₁ ⊆ Metric.closedBall c₂ r₂ ↔ dist c₁ c₂ + r₁ ≤ r₂ := by
  constructor
  · intro hsub
    obtain ⟨q, hq₁, hq₂⟩ := exists_mem_sphere_dist_eq_add c₁ c₂ hr₁
    have hq_in : q ∈ Metric.closedBall c₂ r₂ := hsub (Metric.mem_closedBall.mpr hq₁.le)
    rw [Metric.mem_closedBall, hq₂] at hq_in
    exact hq_in
  · intro hle x hx
    rw [Metric.mem_closedBall] at hx ⊢
    linarith [dist_triangle x c₁ c₂]

/-- In a nontrivial real normed affine space, for `0 < r₁`, `Metric.ball c₁ r₁` is contained in
`Metric.closedBall c₂ r₂` if and only if `dist c₁ c₂ + r₁ ≤ r₂`. -/
theorem ball_subset_closedBall_iff {c₁ c₂ : P} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    Metric.ball c₁ r₁ ⊆ Metric.closedBall c₂ r₂ ↔ dist c₁ c₂ + r₁ ≤ r₂ := by
  constructor
  · intro hsub
    by_contra hnot
    push Not at hnot
    let ε : ℝ := min (r₁ / 2) ((dist c₁ c₂ + r₁ - r₂) / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_le₁ : ε ≤ r₁ / 2 := min_le_left _ _
    have hε_le₂ : ε ≤ (dist c₁ c₂ + r₁ - r₂) / 2 := min_le_right _ _
    let r' : ℝ := r₁ - ε
    have hr'_nonneg : 0 ≤ r' := by dsimp [r']; linarith
    have hr'_lt : r' < r₁ := by dsimp [r']; linarith
    obtain ⟨q, hq₁, hq₂⟩ := exists_mem_sphere_dist_eq_add c₁ c₂ hr'_nonneg
    have hq_in : q ∈ Metric.closedBall c₂ r₂ := hsub (Metric.mem_ball.mpr (hq₁.trans_lt hr'_lt))
    rw [Metric.mem_closedBall, hq₂] at hq_in
    dsimp [r'] at hq_in
    linarith
  · intro hle x hx
    rw [Metric.mem_ball] at hx
    rw [Metric.mem_closedBall]
    linarith [dist_triangle x c₁ c₂]

/-- In a nontrivial real normed affine space, for `0 < r₁`, `Metric.ball c₁ r₁` is contained in
`Metric.ball c₂ r₂` if and only if `dist c₁ c₂ + r₁ ≤ r₂`. -/
theorem ball_subset_ball_iff {c₁ c₂ : P} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    Metric.ball c₁ r₁ ⊆ Metric.ball c₂ r₂ ↔ dist c₁ c₂ + r₁ ≤ r₂ := by
  constructor
  · intro hsub
    exact (ball_subset_closedBall_iff hr₁).mp (hsub.trans Metric.ball_subset_closedBall)
  · intro hle x hx
    rw [Metric.mem_ball] at hx ⊢
    linarith [dist_triangle x c₁ c₂]

/-- Sphere-closedBall intersection criterion: if `closedBall c₁ r₁` and `closedBall c₂ r₂` share at
least one point `p`, then `sphere c₂ r₂` meets `closedBall c₁ r₁` if and only if
`r₂ ≤ dist c₁ c₂ + r₁`. -/
theorem exists_dist_eq_and_dist_le_iff {c₁ c₂ : P} {r₁ r₂ : ℝ}
    (hp : ∃ p, dist p c₁ ≤ r₁ ∧ dist p c₂ ≤ r₂) :
    (∃ x, dist x c₂ = r₂ ∧ dist x c₁ ≤ r₁) ↔ r₂ ≤ dist c₁ c₂ + r₁ := by
  constructor
  · rintro ⟨x, hx₂, hx₁⟩
    linarith [dist_triangle x c₁ c₂]
  · intro hhi
    rcases hp with ⟨p, hp₁, hp₂⟩
    have hr₁ : 0 ≤ r₁ := dist_nonneg.trans hp₁
    obtain ⟨q, hq₁, hq₂⟩ := exists_mem_sphere_dist_eq_add c₁ c₂ hr₁
    let γ : ℝ → P := AffineMap.lineMap p q
    have hcont : Continuous (fun t : ℝ ↦ dist (γ t) c₂) :=
      (lipschitzWith_lineMap p q).continuous.dist continuous_const
    have h0 : dist (γ 0) c₂ ≤ r₂ := by simpa [γ] using hp₂
    have h1 : r₂ ≤ dist (γ 1) c₂ := by simpa [γ, hq₂] using hhi
    obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ :=
      intermediate_value_Icc zero_le_one hcont.continuousOn ⟨h0, h1⟩
    refine ⟨γ t, ht_eq, ?_⟩
    have hv : γ t -ᵥ c₁ = (1 - t) • (p -ᵥ c₁) + t • (q -ᵥ c₁) := by
      dsimp [γ]
      rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right q p c₁,
        smul_sub, sub_smul, one_smul]
      abel
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    calc
      dist (γ t) c₁ = ‖γ t -ᵥ c₁‖ := dist_eq_norm_vsub V _ _
      _ ≤ ‖(1 - t) • (p -ᵥ c₁)‖ + ‖t • (q -ᵥ c₁)‖ := by rw [hv]; exact norm_add_le _ _
      _ = (1 - t) * dist p c₁ + t * dist q c₁ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0,
          ← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V]
      _ ≤ (1 - t) * r₁ + t * r₁ :=
        add_le_add (mul_le_mul_of_nonneg_left hp₁ h1t) (mul_le_mul_of_nonneg_left hq₁.le ht0)
      _ = r₁ := by ring

/-- Sphere-openBall intersection criterion under `dist p c₁ < r₁ ∧ dist p c₂ ≤ r₂`: `sphere c₂ r₂`
meets `ball c₁ r₁` if and only if `r₂ < dist c₁ c₂ + r₁`. -/
theorem exists_dist_eq_and_dist_lt_iff_of_le {c₁ c₂ : P} {r₁ r₂ : ℝ}
    (hp : ∃ p, dist p c₁ < r₁ ∧ dist p c₂ ≤ r₂) :
    (∃ x, dist x c₂ = r₂ ∧ dist x c₁ < r₁) ↔ r₂ < dist c₁ c₂ + r₁ := by
  constructor
  · rintro ⟨x, hx₂, hx₁⟩
    linarith [dist_triangle x c₁ c₂]
  · intro hhi
    rcases hp with ⟨p, hp₁, hp₂⟩
    let r' : ℝ := max (dist p c₁) ((r₁ + (r₂ - dist c₁ c₂)) / 2)
    have hpr' : dist p c₁ ≤ r' := le_max_left _ _
    have hr'_lt : r' < r₁ := max_lt hp₁ (by linarith)
    have hhi' : r₂ ≤ dist c₁ c₂ + r' := by
      have hle : (r₁ + (r₂ - dist c₁ c₂)) / 2 ≤ r' := le_max_right _ _
      linarith
    obtain ⟨x, hx₂, hx₁⟩ := (exists_dist_eq_and_dist_le_iff ⟨p, hpr', hp₂⟩).mpr hhi'
    exact ⟨x, hx₂, hx₁.trans_lt hr'_lt⟩

/-- Sphere-openBall intersection criterion when `ball c₁ r₁` and `ball c₂ r₂` overlap:
`(∃ x, dist x c₂ = r₂ ∧ dist x c₁ < r₁) ↔ r₂ < dist c₁ c₂ + r₁`. -/
theorem exists_dist_eq_and_dist_lt_iff {c₁ c₂ : P} {r₁ r₂ : ℝ}
    (hp : ∃ p, dist p c₁ < r₁ ∧ dist p c₂ < r₂) :
    (∃ x, dist x c₂ = r₂ ∧ dist x c₁ < r₁) ↔ r₂ < dist c₁ c₂ + r₁ := by
  rcases hp with ⟨p, hp₁, hp₂⟩
  exact exists_dist_eq_and_dist_lt_iff_of_le ⟨p, hp₁, hp₂.le⟩

end BallContainmentAndIntersection

section PlanarCoordinates

/-- Coordinate formula for `apolloniusCenter` in `EuclideanSpace ℝ (Fin n)` when `k ^ 2 ≠ 1`. -/
theorem apolloniusCenter_apply {n : ℕ} (p₁ p₂ : EuclideanSpace ℝ (Fin n)) {k : ℝ}
    (hk : k ^ 2 ≠ 1) (i : Fin n) :
    apolloniusCenter p₁ p₂ k i = (p₁ i - k ^ 2 * p₂ i) / (1 - k ^ 2) := by
  have h1k : 1 - k ^ 2 ≠ 0 := sub_ne_zero.mpr hk.symm
  change ((k ^ 2 / (1 - k ^ 2)) • (p₁ - p₂) + p₁) i = _
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [h1k]
  ring

/-- First coordinate of `apolloniusCenter` in `EuclideanSpace ℝ (Fin 2)` when `k ^ 2 ≠ 1`. -/
theorem apolloniusCenter_fin_two_zero (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) {k : ℝ}
    (hk : k ^ 2 ≠ 1) :
    apolloniusCenter p₁ p₂ k 0 = (p₁ 0 - k ^ 2 * p₂ 0) / (1 - k ^ 2) :=
  apolloniusCenter_apply p₁ p₂ hk 0

/-- Second coordinate of `apolloniusCenter` in `EuclideanSpace ℝ (Fin 2)` when `k ^ 2 ≠ 1`. -/
theorem apolloniusCenter_fin_two_one (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) {k : ℝ}
    (hk : k ^ 2 ≠ 1) :
    apolloniusCenter p₁ p₂ k 1 = (p₁ 1 - k ^ 2 * p₂ 1) / (1 - k ^ 2) :=
  apolloniusCenter_apply p₁ p₂ hk 1

/-- Explicit `WithLp.toLp 2` coordinate vector for `apolloniusCenter` in `EuclideanSpace ℝ (Fin 2)`
when `k ^ 2 ≠ 1`. -/
theorem apolloniusCenter_eq_toLp (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) {k : ℝ} (hk : k ^ 2 ≠ 1) :
    apolloniusCenter p₁ p₂ k =
      WithLp.toLp 2 ![(p₁ 0 - k ^ 2 * p₂ 0) / (1 - k ^ 2),
        (p₁ 1 - k ^ 2 * p₂ 1) / (1 - k ^ 2)] := by
  ext i
  fin_cases i
  · simpa using apolloniusCenter_fin_two_zero p₁ p₂ hk
  · simpa using apolloniusCenter_fin_two_one p₁ p₂ hk

/-- Apollonius center for symmetric horizontal anchors `(a₀, 0)` and `(-a₀, 0)` in
`EuclideanSpace ℝ (Fin 2)` when `k ^ 2 ≠ 1`. -/
theorem apolloniusCenter_symm_xAxis (a₀ : ℝ) {k : ℝ} (hk : k ^ 2 ≠ 1) :
    apolloniusCenter (WithLp.toLp 2 ![a₀, 0] : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![-a₀, 0]) k =
      WithLp.toLp 2 ![((1 + k ^ 2) / (1 - k ^ 2)) * a₀, 0] := by
  have h1k : 1 - k ^ 2 ≠ 0 := sub_ne_zero.mpr hk.symm
  rw [apolloniusCenter_eq_toLp _ _ hk]
  ext i
  fin_cases i
  · change ((![a₀, 0] 0 - k ^ 2 * ![-a₀, 0] 0) / (1 - k ^ 2)) =
      ((1 + k ^ 2) / (1 - k ^ 2)) * a₀
    simp only [Matrix.cons_val_zero]
    field_simp [h1k]
    ring
  · simp

/-- Euclidean distance between symmetric horizontal anchors `(a₀, 0)` and `(-a₀, 0)`. -/
theorem dist_symm_xAxis (a₀ : ℝ) :
    dist (WithLp.toLp 2 ![a₀, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-a₀, 0]) =
      2 * |a₀| := by
  have hsq :
      dist (WithLp.toLp 2 ![a₀, 0] : EuclideanSpace ℝ (Fin 2))
          (WithLp.toLp 2 ![-a₀, 0]) ^ 2 = (2 * |a₀|) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs, mul_pow]
    ring
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

/-- Apollonius radius for symmetric horizontal anchors `(a₀, 0)` and `(-a₀, 0)` when `0 ≤ a₀`,
`0 ≤ k`, and `k < 1`. -/
theorem apolloniusRadius_symm_xAxis {a₀ k : ℝ} (ha₀ : 0 ≤ a₀) (hk0 : 0 ≤ k) (hk1 : k < 1) :
    apolloniusRadius (WithLp.toLp 2 ![a₀, 0] : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![-a₀, 0]) k = (2 * k / (1 - k ^ 2)) * a₀ := by
  rw [apolloniusRadius_of_nonneg_of_lt_one _ _ hk0 hk1, dist_symm_xAxis, abs_of_nonneg ha₀]
  ring

/-- Internal horizontal diameter endpoint for symmetric anchors `(a₀, 0)` and `(-a₀, 0)` when
`1 + k ≠ 0`. -/
theorem apolloniusInternalPoint_symm_xAxis (a₀ : ℝ) {k : ℝ} (hk : 1 + k ≠ 0) :
    apolloniusInternalPoint (WithLp.toLp 2 ![a₀, 0] : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![-a₀, 0]) k =
      WithLp.toLp 2 ![((1 - k) / (1 + k)) * a₀, 0] := by
  ext i
  change ((k / (1 + k)) • (WithLp.toLp 2 ![-a₀, 0] - WithLp.toLp 2 ![a₀, 0]) +
    WithLp.toLp 2 ![a₀, 0]) i = _
  fin_cases i
  · change (k / (1 + k)) * (![-a₀, 0] 0 - ![a₀, 0] 0) + ![a₀, 0] 0 =
      ((1 - k) / (1 + k)) * a₀
    simp only [Matrix.cons_val_zero]
    field_simp [hk]
    ring
  · simp

/-- External horizontal diameter endpoint for symmetric anchors `(a₀, 0)` and `(-a₀, 0)` when
`1 - k ≠ 0`. -/
theorem apolloniusExternalPoint_symm_xAxis (a₀ : ℝ) {k : ℝ} (hk : 1 - k ≠ 0) :
    apolloniusExternalPoint (WithLp.toLp 2 ![a₀, 0] : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![-a₀, 0]) k =
      WithLp.toLp 2 ![((1 + k) / (1 - k)) * a₀, 0] := by
  ext i
  change ((k / (1 - k)) • (WithLp.toLp 2 ![a₀, 0] - WithLp.toLp 2 ![-a₀, 0]) +
    WithLp.toLp 2 ![a₀, 0]) i = _
  fin_cases i
  · change (k / (1 - k)) * (![a₀, 0] 0 - ![-a₀, 0] 0) + ![a₀, 0] 0 =
      ((1 + k) / (1 - k)) * a₀
    simp only [Matrix.cons_val_zero]
    field_simp [hk]
    ring
  · simp

end PlanarCoordinates

/-! ### Section 4: Forward-Ray Interception Cone and Tangency Geometry -/

section ForwardRay

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Along the unit ray `s ↦ (s • v) +ᵥ p₂` (`‖v‖ = 1`), the quantity
`dist ((s • v) +ᵥ p₂) p₁ ^ 2 - (k * s) ^ 2` expands as the quadratic
`(1 - k ^ 2) * s ^ 2 - 2 * ⟪p₁ -ᵥ p₂, v⟫ * s + dist p₁ p₂ ^ 2`. -/
theorem ray_apollonius_quad_eq {p₁ p₂ : P} {k : ℝ} {v : V} (hv : ‖v‖ = 1) (s : ℝ) :
    dist ((s • v) +ᵥ p₂) p₁ ^ 2 - (k * s) ^ 2 =
      (1 - k ^ 2) * s ^ 2 - 2 * ⟪p₁ -ᵥ p₂, v⟫ * s + dist p₁ p₂ ^ 2 := by
  have hvsub : ((s • v) +ᵥ p₂) -ᵥ p₁ = s • v - (p₁ -ᵥ p₂) := by
    rw [vadd_vsub_assoc, sub_eq_add_neg, neg_vsub_eq_vsub_rev]
  rw [dist_eq_norm_vsub V ((s • v) +ᵥ p₂) p₁, hvsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, hv, one_pow, mul_one, real_inner_smul_left, real_inner_comm v (p₁ -ᵥ p₂),
    ← dist_eq_norm_vsub V p₁ p₂]
  ring

/-- For `0 ≤ k < 1`, a unit vector `‖v‖ = 1`, and `0 ≤ s`, the ray point `(s • v) +ᵥ p₂` lies in
the closed Apollonius ball if and only if `dist ((s • v) +ᵥ p₂) p₁ ≤ k * s`. -/
theorem ray_mem_closedBall_apollonius_iff {p₁ p₂ : P} {k s : ℝ} {v : V} (hk0 : 0 ≤ k)
    (hk1 : k < 1) (hv : ‖v‖ = 1) (hs : 0 ≤ s) :
    (s • v) +ᵥ p₂ ∈ Metric.closedBall (apolloniusCenter p₁ p₂ k) (apolloniusRadius p₁ p₂ k) ↔
      dist ((s • v) +ᵥ p₂) p₁ ≤ k * s := by
  have hdist_r : dist ((s • v) +ᵥ p₂) p₂ = s := by
    rw [dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_of_nonneg hs, hv, mul_one]
  rw [mem_closedBall_apollonius_iff hk0 hk1, hdist_r]

private theorem ray_mem_closedBall_apollonius_iff_quad_nonpos {p₁ p₂ : P} {k s : ℝ} {v : V}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hv : ‖v‖ = 1) (hs : 0 ≤ s) :
    (s • v) +ᵥ p₂ ∈ Metric.closedBall (apolloniusCenter p₁ p₂ k) (apolloniusRadius p₁ p₂ k) ↔
      (1 - k ^ 2) * s ^ 2 - 2 * ⟪p₁ -ᵥ p₂, v⟫ * s + dist p₁ p₂ ^ 2 ≤ 0 := by
  rw [ray_mem_closedBall_apollonius_iff hk0 hk1 hv hs,
    ← sq_le_sq₀ dist_nonneg (mul_nonneg hk0 hs), ← sub_nonpos, ray_apollonius_quad_eq hv s]

/-- Forward-ray interception cone characterization: for `0 < k < 1` and a unit vector `‖v‖ = 1`,
some nonnegative ray parameter `s ≥ 0` enters the closed Apollonius ball if and only if
`Real.sqrt (1 - k ^ 2) * dist p₁ p₂ ≤ ⟪p₁ -ᵥ p₂, v⟫`. -/
theorem exists_nonneg_ray_mem_closedBall_apollonius_iff {p₁ p₂ : P} {k : ℝ} {v : V}
    (hk0 : 0 < k) (hk1 : k < 1) (hv : ‖v‖ = 1) :
    (∃ s : ℝ, 0 ≤ s ∧
        (s • v) +ᵥ p₂ ∈
          Metric.closedBall (apolloniusCenter p₁ p₂ k) (apolloniusRadius p₁ p₂ k)) ↔
      Real.sqrt (1 - k ^ 2) * dist p₁ p₂ ≤ ⟪p₁ -ᵥ p₂, v⟫ := by
  let c : ℝ := 1 - k ^ 2
  let A : ℝ := ⟪p₁ -ᵥ p₂, v⟫
  let D : ℝ := dist p₁ p₂
  have hc : 0 < c := sub_pos.mpr (sq_lt_one_iff₀ hk0.le |>.mpr hk1)
  have hsq_c : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  constructor
  · rintro ⟨s, hs, hmem⟩
    have hq : c * s ^ 2 - 2 * A * s + D ^ 2 ≤ 0 :=
      (ray_mem_closedBall_apollonius_iff_quad_nonpos hk0.le hk1 hv hs).mp hmem
    have hcomp : (c * s - A) ^ 2 + (c * D ^ 2 - A ^ 2) ≤ 0 := by
      have hid : (c * s - A) ^ 2 + (c * D ^ 2 - A ^ 2) = c * (c * s ^ 2 - 2 * A * s + D ^ 2) := by
        ring
      nlinarith
    have hdisc : (Real.sqrt c * D) ^ 2 ≤ A ^ 2 := by
      rw [mul_pow, hsq_c]
      nlinarith [sq_nonneg (c * s - A)]
    have hA_nonneg : 0 ≤ A := by
      by_contra hA_neg
      push Not at hA_neg
      rcases eq_or_ne p₁ p₂ with rfl | hp
      · simp [A] at hA_neg
      · nlinarith [sq_nonneg s, sq_pos_of_pos (dist_pos.mpr hp)]
    exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg c) dist_nonneg) hA_nonneg).mp hdisc
  · intro hcone
    have hA_nonneg : 0 ≤ A := le_trans (mul_nonneg (Real.sqrt_nonneg c) dist_nonneg) hcone
    have hdisc : c * D ^ 2 ≤ A ^ 2 := by
      have hsq := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg c) dist_nonneg) hA_nonneg).mpr hcone
      rwa [mul_pow, hsq_c] at hsq
    refine ⟨A / c, div_nonneg hA_nonneg hc.le, ?_⟩
    rw [ray_mem_closedBall_apollonius_iff_quad_nonpos hk0.le hk1 hv (div_nonneg hA_nonneg hc.le)]
    have hid : c * (c * (A / c) ^ 2 - 2 * A * (A / c) + D ^ 2) = c * D ^ 2 - A ^ 2 := by
      field_simp [hc.ne']
      ring
    nlinarith

/-- Forward-ray tangency and focal right-angle specification: when `0 < k < 1`, `‖v‖ = 1`, and
`⟪p₁ -ᵥ p₂, v⟫ = Real.sqrt (1 - k ^ 2) * dist p₁ p₂`, the parameter
`s₀ = dist p₁ p₂ / Real.sqrt (1 - k ^ 2)` is nonnegative, places `(s₀ • v) +ᵥ p₂` on
`apolloniusSphere p₁ p₂ k` at distance `k * s₀` from `p₁`, is the unique `s ≥ 0` satisfying
`dist ((s • v) +ᵥ p₂) p₁ ≤ k * s`, and satisfies the right-angle identity
`⟪((s₀ • v) +ᵥ p₂) -ᵥ p₁, p₂ -ᵥ p₁⟫ = 0`. -/
theorem ray_apollonius_tangent_spec {p₁ p₂ : P} {k : ℝ} {v : V} (hk0 : 0 < k) (hk1 : k < 1)
    (hv : ‖v‖ = 1) (htan : ⟪p₁ -ᵥ p₂, v⟫ = Real.sqrt (1 - k ^ 2) * dist p₁ p₂) :
    let s₀ : ℝ := dist p₁ p₂ / Real.sqrt (1 - k ^ 2)
    0 ≤ s₀ ∧
      (s₀ • v) +ᵥ p₂ ∈ apolloniusSphere p₁ p₂ k ∧
      dist ((s₀ • v) +ᵥ p₂) p₁ = k * s₀ ∧
      (∀ s : ℝ, 0 ≤ s → dist ((s • v) +ᵥ p₂) p₁ ≤ k * s → s = s₀) ∧
      ⟪((s₀ • v) +ᵥ p₂) -ᵥ p₁, p₂ -ᵥ p₁⟫ = 0 := by
  let β : ℝ := Real.sqrt (1 - k ^ 2)
  have hc : 0 < 1 - k ^ 2 := sub_pos.mpr (sq_lt_one_iff₀ hk0.le |>.mpr hk1)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hc
  have hβ_sq : β ^ 2 = 1 - k ^ 2 := Real.sq_sqrt hc.le
  let s₀ : ℝ := dist p₁ p₂ / β
  have hs₀ : 0 ≤ s₀ := div_nonneg dist_nonneg hβ_pos.le
  have hquad_zero : dist ((s₀ • v) +ᵥ p₂) p₁ ^ 2 - (k * s₀) ^ 2 = 0 := by
    rw [ray_apollonius_quad_eq hv s₀, htan]
    dsimp [s₀, β]
    field_simp [hβ_pos.ne']
    rw [Real.sq_sqrt hc.le]
    ring
  have hdist_s₀ : dist ((s₀ • v) +ᵥ p₂) p₁ = k * s₀ :=
    (sq_eq_sq₀ dist_nonneg (mul_nonneg hk0.le hs₀)).mp (sub_eq_zero.mp hquad_zero)
  have hmem_s₀ : (s₀ • v) +ᵥ p₂ ∈ apolloniusSphere p₁ p₂ k := by
    rw [mem_apolloniusSphere_iff hk0.le hk1.ne, hdist_s₀, dist_eq_norm_vsub V, vadd_vsub,
      norm_smul, Real.norm_of_nonneg hs₀, hv, mul_one]
  refine ⟨hs₀, hmem_s₀, hdist_s₀, ?_, ?_⟩
  · intro s hs hle
    have hq_le : (1 - k ^ 2) * s ^ 2 - 2 * ⟪p₁ -ᵥ p₂, v⟫ * s + dist p₁ p₂ ^ 2 ≤ 0 := by
      rw [← ray_apollonius_quad_eq hv s]
      linarith [(sq_le_sq₀ dist_nonneg (mul_nonneg hk0.le hs)).mpr hle]
    have hsq_le : (β * s - dist p₁ p₂) ^ 2 ≤ 0 := by
      have hid : (β * s - dist p₁ p₂) ^ 2 =
          (1 - k ^ 2) * s ^ 2 - 2 * ⟪p₁ -ᵥ p₂, v⟫ * s + dist p₁ p₂ ^ 2 := by
        rw [htan]
        dsimp [β]
        calc
          (Real.sqrt (1 - k ^ 2) * s - dist p₁ p₂) ^ 2 =
              Real.sqrt (1 - k ^ 2) ^ 2 * s ^ 2 -
                2 * (Real.sqrt (1 - k ^ 2) * dist p₁ p₂) * s + dist p₁ p₂ ^ 2 := by ring
          _ = (1 - k ^ 2) * s ^ 2 - 2 * (Real.sqrt (1 - k ^ 2) * dist p₁ p₂) * s +
              dist p₁ p₂ ^ 2 := by rw [hβ_sq]
      linarith
    have hlin : β * s = dist p₁ p₂ := by nlinarith [sq_nonneg (β * s - dist p₁ p₂)]
    exact eq_div_of_mul_eq hβ_pos.ne' (by linarith)
  · have hvsub₁ : ((s₀ • v) +ᵥ p₂) -ᵥ p₁ = s₀ • v - (p₁ -ᵥ p₂) := by
      rw [vadd_vsub_assoc, sub_eq_add_neg, neg_vsub_eq_vsub_rev]
    have hvsub₂ : p₂ -ᵥ p₁ = -(p₁ -ᵥ p₂) := (neg_vsub_eq_vsub_rev p₁ p₂).symm
    rw [hvsub₁, hvsub₂, inner_neg_right, inner_sub_left, real_inner_smul_left,
      real_inner_comm (p₁ -ᵥ p₂) v, real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V p₁ p₂, htan]
    dsimp [s₀, β]
    field_simp [hβ_pos.ne']
    ring

/-- At forward-ray tangency `⟪p₁ -ᵥ p₂, v⟫ = Real.sqrt (1 - k ^ 2) * dist p₁ p₂`, the radius
vector of `apolloniusSphere p₁ p₂ k` at `((dist p₁ p₂ / Real.sqrt (1 - k ^ 2)) • v) +ᵥ p₂` is
orthogonal to the ray direction `v`. -/
theorem inner_ray_apollonius_tangent_center_eq_zero {p₁ p₂ : P} {k : ℝ} {v : V} (hk0 : 0 < k)
    (hk1 : k < 1) (hv : ‖v‖ = 1) (htan : ⟪p₁ -ᵥ p₂, v⟫ = Real.sqrt (1 - k ^ 2) * dist p₁ p₂) :
    let s₀ : ℝ := dist p₁ p₂ / Real.sqrt (1 - k ^ 2)
    ⟪((s₀ • v) +ᵥ p₂) -ᵥ apolloniusCenter p₁ p₂ k, v⟫ = 0 := by
  let β : ℝ := Real.sqrt (1 - k ^ 2)
  have hc : 0 < 1 - k ^ 2 := sub_pos.mpr (sq_lt_one_iff₀ hk0.le |>.mpr hk1)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hc
  let s₀ : ℝ := dist p₁ p₂ / β
  have hvsub : ((s₀ • v) +ᵥ p₂) -ᵥ apolloniusCenter p₁ p₂ k =
      s₀ • v - (1 / (1 - k ^ 2)) • (p₁ -ᵥ p₂) := by
    rw [← vsub_sub_vsub_cancel_right ((s₀ • v) +ᵥ p₂) (apolloniusCenter p₁ p₂ k) p₂, vadd_vsub,
      apolloniusCenter_vsub_right (sub_ne_zero.mp hc.ne').symm]
  change ⟪((s₀ • v) +ᵥ p₂) -ᵥ apolloniusCenter p₁ p₂ k, v⟫ = 0
  rw [hvsub, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hv, one_pow, mul_one, htan]
  dsimp [s₀, β]
  field_simp [hc.ne', hβ_pos.ne']
  rw [Real.sq_sqrt hc.le]
  ring

/-- Strict interior forward-ray chord characterization: when `0 < k < 1`, `‖v‖ = 1`, and
`Real.sqrt (1 - k ^ 2) * dist p₁ p₂ < ⟪p₁ -ᵥ p₂, v⟫`, the entry and exit parameters
`s₁, s₂ = (⟪p₁ -ᵥ p₂, v⟫ ∓ δ) / (1 - k ^ 2)` with
`δ = Real.sqrt (⟪p₁ -ᵥ p₂, v⟫ ^ 2 - (1 - k ^ 2) * dist p₁ p₂ ^ 2)` satisfy `0 ≤ s₁ < s₂`, place
both ray points on `apolloniusSphere p₁ p₂ k`, and cut out `[s₁, s₂]` as the exact closed-ball
interception interval on `[0, ∞)`. -/
theorem ray_mem_closedBall_apollonius_iff_mem_Icc {p₁ p₂ : P} {k : ℝ} {v : V} (hk0 : 0 < k)
    (hk1 : k < 1) (hv : ‖v‖ = 1) (hlt : Real.sqrt (1 - k ^ 2) * dist p₁ p₂ < ⟪p₁ -ᵥ p₂, v⟫) :
    let c : ℝ := 1 - k ^ 2
    let δ : ℝ := Real.sqrt (⟪p₁ -ᵥ p₂, v⟫ ^ 2 - c * dist p₁ p₂ ^ 2)
    let s₁ : ℝ := (⟪p₁ -ᵥ p₂, v⟫ - δ) / c
    let s₂ : ℝ := (⟪p₁ -ᵥ p₂, v⟫ + δ) / c
    0 ≤ s₁ ∧ s₁ < s₂ ∧
      (s₁ • v) +ᵥ p₂ ∈ apolloniusSphere p₁ p₂ k ∧
      (s₂ • v) +ᵥ p₂ ∈ apolloniusSphere p₁ p₂ k ∧
      ∀ s : ℝ, 0 ≤ s →
        ((s • v) +ᵥ p₂ ∈
            Metric.closedBall (apolloniusCenter p₁ p₂ k) (apolloniusRadius p₁ p₂ k) ↔
          s ∈ Set.Icc s₁ s₂) := by
  let c : ℝ := 1 - k ^ 2
  let A : ℝ := ⟪p₁ -ᵥ p₂, v⟫
  let D : ℝ := dist p₁ p₂
  have hc : 0 < c := sub_pos.mpr (sq_lt_one_iff₀ hk0.le |>.mpr hk1)
  have hA_pos : 0 < A := lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg c) dist_nonneg) hlt
  have hdisc_pos : 0 < A ^ 2 - c * D ^ 2 := by
    have hsq := (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg c) dist_nonneg) hA_pos.le).mpr hlt
    rw [mul_pow, Real.sq_sqrt hc.le] at hsq
    linarith
  let δ : ℝ := Real.sqrt (A ^ 2 - c * D ^ 2)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hdisc_pos
  have hδ_sq : δ ^ 2 = A ^ 2 - c * D ^ 2 := Real.sq_sqrt hdisc_pos.le
  have hδ_le_A : δ ≤ A := by
    refine (sq_le_sq₀ hδ_pos.le hA_pos.le).mp ?_
    rw [hδ_sq]
    nlinarith [sq_nonneg D]
  let s₁ : ℝ := (A - δ) / c
  let s₂ : ℝ := (A + δ) / c
  have hs₁_nonneg : 0 ≤ s₁ := div_nonneg (sub_nonneg.mpr hδ_le_A) hc.le
  have hs₂_nonneg : 0 ≤ s₂ := div_nonneg (by linarith) hc.le
  have hs₁₂ : s₁ < s₂ := div_lt_div_of_pos_right (by linarith) hc
  have hfac : ∀ s : ℝ, c * (c * s ^ 2 - 2 * A * s + D ^ 2) = c ^ 2 * (s - s₁) * (s - s₂) := by
    intro s
    have h1 : (c * s - A) ^ 2 - δ ^ 2 = c * (c * s ^ 2 - 2 * A * s + D ^ 2) := by
      rw [hδ_sq]; ring
    have h2 : c ^ 2 * (s - (A - δ) / c) * (s - (A + δ) / c) = (c * s - A) ^ 2 - δ ^ 2 := by
      field_simp [hc.ne']; ring
    exact h1.symm.trans h2.symm
  have hmem_root : ∀ s : ℝ, 0 ≤ s → (s = s₁ ∨ s = s₂) →
      (s • v) +ᵥ p₂ ∈ apolloniusSphere p₁ p₂ k := by
    intro s hs hroot
    have hq0 : c * s ^ 2 - 2 * A * s + D ^ 2 = 0 := by
      have hmul := hfac s
      rcases hroot with rfl | rfl
      · simp only [sub_self, mul_zero, zero_mul, mul_eq_zero] at hmul
        exact hmul.resolve_left hc.ne'
      · simp only [sub_self, mul_zero, mul_eq_zero] at hmul
        exact hmul.resolve_left hc.ne'
    have hd_z : dist ((s • v) +ᵥ p₂) p₁ = k * s := by
      refine (sq_eq_sq₀ dist_nonneg (mul_nonneg hk0.le hs)).mp ?_
      have hray := ray_apollonius_quad_eq (p₁ := p₁) (p₂ := p₂) (k := k) hv s
      linarith
    have hd_t : dist ((s • v) +ᵥ p₂) p₂ = s := by
      rw [dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_of_nonneg hs, hv, mul_one]
    rw [mem_apolloniusSphere_iff hk0.le hk1.ne, hd_z, hd_t]
  refine ⟨hs₁_nonneg, hs₁₂, hmem_root s₁ hs₁_nonneg (Or.inl rfl),
    hmem_root s₂ hs₂_nonneg (Or.inr rfl), ?_⟩
  intro s hs
  rw [ray_mem_closedBall_apollonius_iff_quad_nonpos hk0.le hk1 hv hs, Set.mem_Icc]
  constructor
  · intro hq
    have hprod : c ^ 2 * (s - s₁) * (s - s₂) ≤ 0 := by
      rw [← hfac s]; exact mul_nonpos_of_nonneg_of_nonpos hc.le hq
    constructor
    · by_contra hlt₁
      push Not at hlt₁
      have hpos : 0 < c ^ 2 * (s - s₁) * (s - s₂) := by
        have hpos₁₂ : 0 < (s - s₁) * (s - s₂) :=
          mul_pos_of_neg_of_neg (sub_neg.mpr hlt₁) (sub_neg.mpr (lt_trans hlt₁ hs₁₂))
        nlinarith [sq_pos_of_pos hc]
      linarith
    · by_contra hgt₂
      push Not at hgt₂
      have hpos : 0 < c ^ 2 * (s - s₁) * (s - s₂) := by
        have hpos₁₂ : 0 < (s - s₁) * (s - s₂) :=
          mul_pos (sub_pos.mpr (lt_trans hs₁₂ hgt₂)) (sub_pos.mpr hgt₂)
        nlinarith [sq_pos_of_pos hc]
      linarith
  · rintro ⟨hs₁_le, hs_le₂⟩
    have hcq : c * (c * s ^ 2 - 2 * A * s + D ^ 2) ≤ 0 := by
      rw [hfac s]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hs₁_le)) (sub_nonpos.mpr hs_le₂)
    exact nonpos_of_mul_nonpos_right hcq hc

/-- Unique forward-ray interception characterization: for `0 < k < 1` and a unit vector `‖v‖ = 1`,
there exists a unique `s ≥ 0` on the forward ray entering the closed Apollonius ball if and only if
`⟪p₁ -ᵥ p₂, v⟫ = Real.sqrt (1 - k ^ 2) * dist p₁ p₂`. -/
theorem existsUnique_nonneg_ray_mem_closedBall_apollonius_iff {p₁ p₂ : P} {k : ℝ} {v : V}
    (hk0 : 0 < k) (hk1 : k < 1) (hv : ‖v‖ = 1) :
    (∃! s : ℝ, 0 ≤ s ∧
        (s • v) +ᵥ p₂ ∈
          Metric.closedBall (apolloniusCenter p₁ p₂ k) (apolloniusRadius p₁ p₂ k)) ↔
      ⟪p₁ -ᵥ p₂, v⟫ = Real.sqrt (1 - k ^ 2) * dist p₁ p₂ := by
  constructor
  · rintro ⟨s, hs, huniq⟩
    have hle : Real.sqrt (1 - k ^ 2) * dist p₁ p₂ ≤ ⟪p₁ -ᵥ p₂, v⟫ :=
      (exists_nonneg_ray_mem_closedBall_apollonius_iff hk0 hk1 hv).mp ⟨s, hs⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨hs₁, hs₁₂, -, -, hIcc⟩ := ray_mem_closedBall_apollonius_iff_mem_Icc hk0 hk1 hv hlt
      let c : ℝ := 1 - k ^ 2
      let δ : ℝ := Real.sqrt (⟪p₁ -ᵥ p₂, v⟫ ^ 2 - c * dist p₁ p₂ ^ 2)
      let s₁ : ℝ := (⟪p₁ -ᵥ p₂, v⟫ - δ) / c
      let s₂ : ℝ := (⟪p₁ -ᵥ p₂, v⟫ + δ) / c
      have hs₂ : 0 ≤ s₂ := le_trans hs₁ hs₁₂.le
      have heq₁ : s₁ = s := huniq s₁ ⟨hs₁, (hIcc s₁ hs₁).mpr ⟨le_rfl, hs₁₂.le⟩⟩
      have heq₂ : s₂ = s := huniq s₂ ⟨hs₂, (hIcc s₂ hs₂).mpr ⟨hs₁₂.le, le_rfl⟩⟩
      exact False.elim (hs₁₂.ne (heq₁.trans heq₂.symm))
    · exact heq.symm
  · intro htan
    obtain ⟨hs₀, -, hd₀, huniq, -⟩ := ray_apollonius_tangent_spec hk0 hk1 hv htan
    let s₀ : ℝ := dist p₁ p₂ / Real.sqrt (1 - k ^ 2)
    refine ⟨s₀, ⟨hs₀, (ray_mem_closedBall_apollonius_iff hk0.le hk1 hv hs₀).mpr hd₀.le⟩, ?_⟩
    rintro s ⟨hs, hmem⟩
    exact huniq s hs ((ray_mem_closedBall_apollonius_iff hk0.le hk1 hv hs).mp hmem)

end ForwardRay

/-! ### Section 5: Planar Benchmark Witnesses and Threshold Sharpness -/

section PlanarWitnesses

/-- Rational planar benchmark witness for `apolloniusSphere` with anchors `(4, 0)` and `(-4, 0)` and
ratio `k = 4 / 5`: center `(164 / 9, 0)`, radius `160 / 9`, horizontal diameter endpoints
`(4 / 9, 0)` and `(36, 0)`, interior point `(3, 0)`, off-axis boundary point `(4, 32 / 3)`, and
exterior point `(0, 4)`. -/
private theorem exists_apolloniusSphere_planar_witness :
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, 0]
    let s := apolloniusSphere p₁ p₂ (4 / 5)
    s.center = WithLp.toLp 2 ![164 / 9, 0] ∧
    s.radius = 160 / 9 ∧
    s.IsDiameter (WithLp.toLp 2 ![4 / 9, 0]) (WithLp.toLp 2 ![36, 0]) ∧
    WithLp.toLp 2 ![3, 0] ∈ Metric.ball s.center s.radius ∧
    WithLp.toLp 2 ![4 / 9, 0] ∈ s ∧
    WithLp.toLp 2 ![4, 32 / 3] ∈ s ∧
    s.radius < dist (WithLp.toLp 2 ![0, 4]) s.center := by
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, 0]
  have hk0 : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hk1 : (4 / 5 : ℝ) < 1 := by norm_num
  have hk2 : (4 / 5 : ℝ) ^ 2 ≠ 1 := by norm_num
  have hc : apolloniusCenter p₁ p₂ (4 / 5) = WithLp.toLp 2 ![164 / 9, 0] := by
    rw [apolloniusCenter_symm_xAxis 4 hk2]
    ext i
    fin_cases i <;> norm_num
  have hr : apolloniusRadius p₁ p₂ (4 / 5) = 160 / 9 := by
    rw [apolloniusRadius_symm_xAxis (by norm_num) hk0 hk1]
    norm_num
  have hint : apolloniusInternalPoint p₁ p₂ (4 / 5) = WithLp.toLp 2 ![4 / 9, 0] := by
    rw [apolloniusInternalPoint_symm_xAxis 4 (by norm_num)]
    ext i
    fin_cases i <;> norm_num
  have hext : apolloniusExternalPoint p₁ p₂ (4 / 5) = WithLp.toLp 2 ![36, 0] := by
    rw [apolloniusExternalPoint_symm_xAxis 4 (by norm_num)]
    ext i
    fin_cases i <;> norm_num
  have hdiam : (apolloniusSphere p₁ p₂ (4 / 5)).IsDiameter
      (WithLp.toLp 2 ![4 / 9, 0]) (WithLp.toLp 2 ![36, 0]) := by
    rw [← hint, ← hext]
    exact isDiameter_apolloniusSphere_internal_external hk0 hk1.ne
  refine ⟨hc, hr, hdiam, ?_, hdiam.left_mem, ?_, ?_⟩
  · rw [apolloniusSphere_center, apolloniusSphere_radius, mem_ball_apollonius_iff hk0 hk1]
    have hd₁ : dist (WithLp.toLp 2 ![3, 0] : EuclideanSpace ℝ (Fin 2)) p₁ = 1 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
      simp [p₁, Fin.sum_univ_two, Real.dist_eq, sq_abs]
      norm_num
    have hd₂ : dist (WithLp.toLp 2 ![3, 0] : EuclideanSpace ℝ (Fin 2)) p₂ = 7 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
      simp [p₂, Fin.sum_univ_two, Real.dist_eq, sq_abs]
      norm_num
    rw [hd₁, hd₂]
    norm_num
  · rw [mem_apolloniusSphere_iff hk0 hk1.ne]
    have hd₁ : dist (WithLp.toLp 2 ![4, 32 / 3] : EuclideanSpace ℝ (Fin 2)) p₁ = 32 / 3 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
      simp [p₁, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    have hd₂ : dist (WithLp.toLp 2 ![4, 32 / 3] : EuclideanSpace ℝ (Fin 2)) p₂ = 40 / 3 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
      simp [p₂, Fin.sum_univ_two, Real.dist_eq, sq_abs]
      norm_num
    rw [hd₁, hd₂]
    norm_num
  · rw [apolloniusSphere_center, apolloniusSphere_radius, apolloniusRadius_lt_dist_iff hk0 hk1]
    have hd_eq :
        dist (WithLp.toLp 2 ![0, 4] : EuclideanSpace ℝ (Fin 2)) p₁ =
          dist (WithLp.toLp 2 ![0, 4] : EuclideanSpace ℝ (Fin 2)) p₂ := by
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq,
        EuclideanSpace.dist_sq_eq]
      simp [p₁, p₂, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    have hd_pos : 0 < dist (WithLp.toLp 2 ![0, 4] : EuclideanSpace ℝ (Fin 2)) p₂ := by
      rw [dist_pos]
      intro h
      have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
      simp [p₂] at h1
    rw [hd_eq]
    linarith

/-- Planar circle-disk intersection witness: for `p₁ = (4, 0)`, `p₂ = (-4, 0)`, and `k = 4 / 5`,
`apolloniusSphere p₁ p₂ (4 / 5)` intersects the open disk `Metric.ball p₁ 5`. -/
private theorem exists_apolloniusSphere_inter_ball_witness :
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, 0]
    let s := apolloniusSphere p₁ p₂ (4 / 5)
    ∃ x : EuclideanSpace ℝ (Fin 2), x ∈ s ∧ x ∈ Metric.ball p₁ 5 := by
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, 0]
  have hp : p₁ ≠ p₂ := by
    intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [p₁, p₂] at h0
    norm_num at h0
  have hoverlap :
      ∃ p : EuclideanSpace ℝ (Fin 2),
        dist p p₁ < 5 ∧ dist p (apolloniusCenter p₁ p₂ (4 / 5)) < apolloniusRadius p₁ p₂ (4 / 5) :=
    ⟨p₁, by simp, left_mem_ball_apollonius hp (by norm_num) (by norm_num)⟩
  have hlt : apolloniusRadius p₁ p₂ (4 / 5) < dist p₁ (apolloniusCenter p₁ p₂ (4 / 5)) + 5 := by
    rw [dist_comm, dist_apolloniusCenter_left_of_lt_one p₁ p₂ (by norm_num),
      apolloniusRadius_of_pos_of_lt_one p₁ p₂ (by norm_num) (by norm_num), dist_symm_xAxis]
    norm_num
  obtain ⟨x, hx_sph, hx_ball⟩ := (exists_dist_eq_and_dist_lt_iff hoverlap).mpr hlt
  exact ⟨x, hx_sph, hx_ball⟩

/-- Planar threshold sharpness witness at `k = 1`: for `p₁ = (4, 0)` and `p₂ = (-4, 0)` in
`EuclideanSpace ℝ (Fin 2)`, the equal-ratio locus `{x | dist x p₁ = dist x p₂}` is the vertical
axis `{x | x 0 = 0}` and does not equal any sphere in `EuclideanSpace ℝ (Fin 2)`. -/
private theorem not_exists_sphere_eq_perpBisector_planar_witness :
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, 0]
    (∀ x : EuclideanSpace ℝ (Fin 2), dist x p₁ = dist x p₂ ↔ x 0 = 0) ∧
      ¬ ∃ s : Sphere (EuclideanSpace ℝ (Fin 2)),
        {x : EuclideanSpace ℝ (Fin 2) | dist x p₁ = dist x p₂} = (s : Set _) := by
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, 0]
  have hp : p₁ ≠ p₂ := by
    intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [p₁, p₂] at h0
    norm_num at h0
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
    constructor <;> intro h <;> linarith
  · refine not_exists_sphere_eq_setOf_dist_eq ?_ hp
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num

end PlanarWitnesses

end EuclideanGeometry
