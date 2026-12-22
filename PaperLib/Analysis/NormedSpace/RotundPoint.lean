module

public import PaperLib.Analysis.NormedSpace.FullRotundity
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.Normed.Module.Ray

/-!
# Pointwise Rotundity, Same-Direction Triangle Equality, and $\ell^2$-Product Spheres

This module develops the pointwise geometry of spheres and closed balls in real normed spaces:
the additive same-direction relation `NormedSpace.IsSameDirection` (`‖u + v‖ = ‖u‖ + ‖v‖`),
pointwise rotundity `NormedSpace.IsRotundPoint` (nonzero extreme points of closed balls), their
exact characterizations on $\ell^2$-products `WithLp 2 (U × V)`, and the generalization of Arthan's
theorem on line segments in spheres of $U \times_2 V$ from inner product spaces to arbitrary
strictly convex spaces (`StrictConvexSpace ℝ V`).

## Main declarations

* `NormedSpace.IsSameDirection`, `NormedSpace.isSameDirection_iff`,
  `NormedSpace.isSameDirection_comm`, `NormedSpace.isSameDirection_smul_smul_iff`,
  `NormedSpace.isSameDirection_iff_sameRay_of_strictConvexSpace`,
  `NormedSpace.isSameDirection_withLpTwo_iff`: triangle equality, ray/segment criteria,
  strict-convexity coincidence with `SameRay`, and the $\ell^2$-product Cauchy--Schwarz law.
* `NormedSpace.IsRotundPoint`, `NormedSpace.isRotundPoint_iff_mem_extremePoints_closedBall`,
  `NormedSpace.isRotundPoint_iff_unit_mem_extremePoints`,
  `NormedSpace.isRotundPoint_iff_forall_midpoint_eq`,
  `NormedSpace.isRotundPoint_iff_forall_add_norm_eq_sameRay`,
  `NormedSpace.isRotundPoint_smul_iff`, `NormedSpace.isRotundPoint_neg_iff`,
  `NormedSpace.strictConvexSpace_iff_forall_ne_zero_isRotundPoint`,
  `NormedSpace.IsRotundPoint.of_strictConvexSpace`: pointwise rotundity and equivalences.
* `NormedSpace.isRotundPoint_withLpTwo_iff`,
  `NormedSpace.isRotundPoint_toLp_two_iff_of_strictConvexSpace`,
  `NormedSpace.strictConvexSpace_withLpTwo_iff`: rotund points and strict convexity of
  `WithLp 2 (U × V)`.
* `NormedSpace.segment_fst_subset_sphere_of_segment_subset_sphere_withLpTwo`,
  `NormedSpace.segment_snd_subset_sphere_of_segment_subset_sphere_withLpTwo`,
  `NormedSpace.snd_eq_of_segment_subset_sphere_withLpTwo`,
  `NormedSpace.snd_eq_zero_of_segment_subset_unitSphere_withLpTwo_of_max_length`,
  `NormedSpace.forall_segment_subset_sphere_eq_withLpTwo_iff`: projection and parallelism of
  sphere segments in `WithLp 2 (U × V)` with `StrictConvexSpace ℝ V`.
* `NormedSpace.exists_isRotundPoint_and_isSameDirection_not_sameRay`,
  `NormedSpace.isRotundPoint_withLpTwo_top_one_one`,
  `NormedSpace.isRotundPoint_withLpTwo_top_zero_one`,
  `NormedSpace.not_isRotundPoint_withLpTwo_top_one_zero`: positive and sharpness witnesses.
-/

public section

open Metric Set

namespace NormedSpace

private lemma withLp_ext {p : ENNReal} {α β : Type*} {x y : WithLp p (α × β)}
    (hf : x.fst = y.fst) (hs : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective p (Prod.ext hf hs)

/-! ### Same-direction triangle equality -/

section SameDirection

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Two vectors `u` and `v` in a seminormed group are in the **same norm direction**
(attain equality in the triangle inequality) if `‖u + v‖ = ‖u‖ + ‖v‖`. -/
def IsSameDirection (u v : E) : Prop :=
  ‖u + v‖ = ‖u‖ + ‖v‖

/-- Defining characterization of `NormedSpace.IsSameDirection`. -/
@[grind =]
theorem isSameDirection_iff {u v : E} : IsSameDirection u v ↔ ‖u + v‖ = ‖u‖ + ‖v‖ :=
  Iff.rfl

theorem IsSameDirection.symm {u v : E} (h : IsSameDirection u v) : IsSameDirection v u := by
  rw [isSameDirection_iff] at h ⊢; rw [add_comm, h, add_comm]

/-- Triangle equality `IsSameDirection` is symmetric. -/
theorem isSameDirection_comm {u v : E} : IsSameDirection u v ↔ IsSameDirection v u :=
  ⟨IsSameDirection.symm, IsSameDirection.symm⟩

@[simp, grind .]
theorem isSameDirection_zero_left (v : E) : IsSameDirection 0 v := by
  rw [isSameDirection_iff, zero_add, norm_zero, zero_add]

@[simp, grind .]
theorem isSameDirection_zero_right (u : E) : IsSameDirection u 0 := by
  rw [isSameDirection_iff, add_zero, norm_zero, add_zero]

@[simp, grind =]
theorem isSameDirection_neg_iff {u v : E} : IsSameDirection (-u) (-v) ↔ IsSameDirection u v := by
  rw [isSameDirection_iff, isSameDirection_iff, ← neg_add, norm_neg, norm_neg, norm_neg]

variable [NormedSpace ℝ E]

@[simp, grind .]
theorem isSameDirection_self (u : E) : IsSameDirection u u := by
  rw [isSameDirection_iff, ← two_smul ℝ u, norm_smul_of_nonneg zero_le_two, two_mul]

/-- Any two vectors lying on the same real ray satisfy `NormedSpace.IsSameDirection`. -/
theorem _root_.SameRay.isSameDirection {u v : E} (h : SameRay ℝ u v) : IsSameDirection u v :=
  h.norm_add

theorem isSameDirection_smul_right_of_nonneg (u : E) {c : ℝ} (hc : 0 ≤ c) :
    IsSameDirection u (c • u) :=
  (SameRay.sameRay_nonneg_smul_right u hc).isSameDirection

theorem isSameDirection_smul_left_of_nonneg (u : E) {c : ℝ} (hc : 0 ≤ c) :
    IsSameDirection (c • u) u :=
  (isSameDirection_smul_right_of_nonneg u hc).symm

/-- If `u` and `v` satisfy `IsSameDirection`, then every nonnegative linear combination
`a • u + b • v` achieves triangle equality: `‖a • u + b • v‖ = a * ‖u‖ + b * ‖v‖`. -/
theorem IsSameDirection.norm_smul_add_smul {u v : E} (h : IsSameDirection u v) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : ‖a • u + b • v‖ = a * ‖u‖ + b * ‖v‖ := by
  have aux : ∀ {x y : E} {r s : ℝ}, IsSameDirection x y → 0 ≤ r → r ≤ s →
      ‖r • x + s • y‖ = r * ‖x‖ + s * ‖y‖ := by
    intro x y r s hxy hr hrs
    have hs : 0 ≤ s := hr.trans hrs
    apply le_antisymm
    · calc
        ‖r • x + s • y‖ ≤ ‖r • x‖ + ‖s • y‖ := norm_add_le _ _
        _ = r * ‖x‖ + s * ‖y‖ := by rw [norm_smul_of_nonneg hr, norm_smul_of_nonneg hs]
    · have htri : ‖s • (x + y)‖ ≤ ‖r • x + s • y‖ + ‖(s - r) • x‖ := by
        rw [show s • (x + y) = (r • x + s • y) + (s - r) • x by module]; exact norm_add_le _ _
      rw [norm_smul_of_nonneg hs, isSameDirection_iff.mp hxy,
        norm_smul_of_nonneg (sub_nonneg.mpr hrs)] at htri
      linarith
  rcases le_total a b with hab | hba
  · exact aux h ha hab
  · rw [add_comm, aux h.symm hb hba, add_comm]

/-- Nonnegative scaling preserves `NormedSpace.IsSameDirection`. -/
theorem IsSameDirection.smul_of_nonneg {u v : E} (h : IsSameDirection u v) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IsSameDirection (a • u) (b • v) := by
  rw [isSameDirection_iff, h.norm_smul_add_smul ha hb, norm_smul_of_nonneg ha,
    norm_smul_of_nonneg hb]

/-- Positive scaling preserves and reflects `NormedSpace.IsSameDirection`. -/
theorem isSameDirection_smul_smul_iff {u v : E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsSameDirection (a • u) (b • v) ↔ IsSameDirection u v :=
  ⟨fun h ↦ by simpa only [inv_smul_smul₀ ha.ne', inv_smul_smul₀ hb.ne'] using
      h.smul_of_nonneg (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le),
    fun h ↦ h.smul_of_nonneg ha.le hb.le⟩

/-- Any real-linear isometry preserves and reflects `NormedSpace.IsSameDirection`. -/
theorem _root_.LinearIsometry.isSameDirection_iff {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E →ₗᵢ[ℝ] F) (u v : E) :
    IsSameDirection (f u) (f v) ↔ IsSameDirection u v := by
  rw [NormedSpace.isSameDirection_iff, NormedSpace.isSameDirection_iff, ← map_add,
    f.norm_map, f.norm_map, f.norm_map]

/-- Any real-linear isometric equivalence preserves and reflects `NormedSpace.IsSameDirection`. -/
theorem _root_.LinearIsometryEquiv.isSameDirection_iff {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (u v : E) :
    IsSameDirection (e u) (e v) ↔ IsSameDirection u v :=
  e.toLinearIsometry.isSameDirection_iff u v

private lemma segment_subset_sphere_zero_of_norm_combo_eq {x y : E} {r a b : ℝ} (hx : ‖x‖ = r)
    (hy : ‖y‖ = r) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hxy : ‖a • x + b • y‖ = r) :
    segment ℝ x y ⊆ sphere (0 : E) r := by
  have hsd : IsSameDirection x y := (isSameDirection_smul_smul_iff ha hb).mp <| by
    rw [isSameDirection_iff, hxy, norm_smul_of_nonneg ha.le, norm_smul_of_nonneg hb.le, hx, hy,
      ← add_mul, hab, one_mul]
  rintro z ⟨s, t, hs, ht, hst, rfl⟩
  rw [mem_sphere_zero_iff_norm, hsd.norm_smul_add_smul hs ht, hx, hy, ← add_mul, hst, one_mul]

/-- A closed line segment `[x, y]` lies in the sphere of radius `r` about `0` if and only if both
endpoints and their midpoint have norm `r`. -/
theorem segment_subset_sphere_zero_iff_midpoint {x y : E} {r : ℝ} :
    segment ℝ x y ⊆ sphere (0 : E) r ↔
      ‖x‖ = r ∧ ‖y‖ = r ∧ ‖(1 / 2 : ℝ) • (x + y)‖ = r := by
  constructor
  · intro h
    refine ⟨mem_sphere_zero_iff_norm.mp (h (left_mem_segment ℝ x y)),
      mem_sphere_zero_iff_norm.mp (h (right_mem_segment ℝ x y)), ?_⟩
    simpa only [smul_add] using mem_sphere_zero_iff_norm.mp
      (h ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, rfl⟩)
  · rintro ⟨hx, hy, hmid⟩
    refine segment_subset_sphere_zero_of_norm_combo_eq hx hy (a := 1 / 2) (b := 1 / 2)
      (by positivity) (by positivity) (by norm_num) (by simpa only [smul_add] using hmid)

/-- Any real-linear isometry preserves and reflects inclusion of a closed segment in a sphere
centered at the origin. -/
theorem _root_.LinearIsometry.segment_subset_sphere_zero_iff {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗᵢ[ℝ] F) (x y : E) (r : ℝ) :
    segment ℝ (f x) (f y) ⊆ sphere (0 : F) r ↔ segment ℝ x y ⊆ sphere (0 : E) r := by
  rw [segment_subset_sphere_zero_iff_midpoint, segment_subset_sphere_zero_iff_midpoint,
    ← map_add, ← map_smul, f.norm_map, f.norm_map, f.norm_map]

end SameDirection

section SameDirectionNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For nonzero vectors `u` and `v`, `IsSameDirection u v` holds if and only if the closed segment
from `u` to `(‖u‖ / ‖v‖) • v` lies in the sphere of radius `‖u‖` about `0`. -/
theorem isSameDirection_iff_segment_subset_sphere {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    IsSameDirection u v ↔ segment ℝ u ((‖u‖ / ‖v‖) • v) ⊆ sphere (0 : E) ‖u‖ := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsum : 0 < ‖u‖ + ‖v‖ := add_pos hun hvn
  have hscaled : ‖(‖u‖ / ‖v‖) • v‖ = ‖u‖ := by
    rw [norm_smul_of_nonneg (by positivity), div_mul_cancel₀ _ hvn.ne']
  have hcombo : (‖u‖ / (‖u‖ + ‖v‖)) • u + (‖v‖ / (‖u‖ + ‖v‖)) • ((‖u‖ / ‖v‖) • v) =
      (‖u‖ / (‖u‖ + ‖v‖)) • (u + v) := by
    rw [smul_smul, show ‖v‖ / (‖u‖ + ‖v‖) * (‖u‖ / ‖v‖) = ‖u‖ / (‖u‖ + ‖v‖) by field_simp [hvn.ne'],
      ← smul_add]
  constructor
  · intro hsd
    have hnorm : ‖(‖u‖ / (‖u‖ + ‖v‖)) • u + (‖v‖ / (‖u‖ + ‖v‖)) • ((‖u‖ / ‖v‖) • v)‖ = ‖u‖ := by
      rw [hcombo, norm_smul_of_nonneg (by positivity), isSameDirection_iff.mp hsd,
        div_mul_cancel₀ _ hsum.ne']
    exact segment_subset_sphere_zero_of_norm_combo_eq rfl hscaled (div_pos hun hsum)
      (div_pos hvn hsum) (by rw [← add_div, div_self hsum.ne']) hnorm
  · intro hseg
    have hmem : (‖u‖ / (‖u‖ + ‖v‖)) • (u + v) ∈ segment ℝ u ((‖u‖ / ‖v‖) • v) := by
      rw [← hcombo]
      exact ⟨_, _, by positivity, by positivity, by rw [← add_div, div_self hsum.ne'], rfl⟩
    have hnorm := mem_sphere_zero_iff_norm.mp (hseg hmem)
    rw [norm_smul_of_nonneg (by positivity), div_mul_eq_mul_div, div_eq_iff hsum.ne'] at hnorm
    exact isSameDirection_iff.mpr (mul_left_cancel₀ hun.ne' hnorm)

/-- For nonzero vectors `u` and `v`, `IsSameDirection u v` holds if and only if the closed segment
joining their unit normalizations `‖u‖⁻¹ • u` and `‖v‖⁻¹ • v` lies in the unit sphere. -/
theorem isSameDirection_iff_unitSegment_subset_sphere {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    IsSameDirection u v ↔ segment ℝ (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) ⊆ sphere (0 : E) 1 := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu1 : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hun.ne']
  have hv1 : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hvn.ne']
  rw [← isSameDirection_smul_smul_iff (inv_pos.mpr hun) (inv_pos.mpr hvn),
    isSameDirection_iff_segment_subset_sphere (smul_ne_zero (inv_ne_zero hun.ne') hu)
      (smul_ne_zero (inv_ne_zero hvn.ne') hv), hu1, hv1, div_one, one_smul]

/-- In a strictly convex real normed space, triangle equality `IsSameDirection` coincides with
`SameRay ℝ`. -/
theorem isSameDirection_iff_sameRay_of_strictConvexSpace [StrictConvexSpace ℝ E] {u v : E} :
    IsSameDirection u v ↔ SameRay ℝ u v :=
  sameRay_iff_norm_add.symm

end SameDirectionNormed

section SameDirectionWithLpTwo

/-- **Cauchy--Schwarz characterization of triangle equality in $\ell^2$-products**: two vectors
`x, y : WithLp 2 (U × V)` satisfy `IsSameDirection x y` if and only if both coordinate pairs
satisfy `IsSameDirection` and their coordinate norms are proportional
(`‖x.fst‖ * ‖y.snd‖ = ‖x.snd‖ * ‖y.fst‖`). -/
theorem isSameDirection_withLpTwo_iff {U V : Type*}
    [SeminormedAddCommGroup U] [SeminormedAddCommGroup V] (x y : WithLp 2 (U × V)) :
    IsSameDirection x y ↔
      IsSameDirection x.fst y.fst ∧ IsSameDirection x.snd y.snd ∧
        ‖x.fst‖ * ‖y.snd‖ = ‖x.snd‖ * ‖y.fst‖ := by
  have hx_sq : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x
  have hy_sq : ‖y‖ ^ 2 = ‖y.fst‖ ^ 2 + ‖y.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 y
  have hxy_sq : ‖x + y‖ ^ 2 = ‖x.fst + y.fst‖ ^ 2 + ‖x.snd + y.snd‖ ^ 2 := by
    simpa only [WithLp.add_fst, WithLp.add_snd] using WithLp.prod_norm_sq_eq_of_L2 (x + y)
  have hlagrange :
      (‖x‖ * ‖y‖) ^ 2 =
        (‖x.fst‖ * ‖y.fst‖ + ‖x.snd‖ * ‖y.snd‖) ^ 2 +
          (‖x.fst‖ * ‖y.snd‖ - ‖x.snd‖ * ‖y.fst‖) ^ 2 := by
    calc
      (‖x‖ * ‖y‖) ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ 2
      _ = (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) * (‖y.fst‖ ^ 2 + ‖y.snd‖ ^ 2) := by rw [hx_sq, hy_sq]
      _ = (‖x.fst‖ * ‖y.fst‖ + ‖x.snd‖ * ‖y.snd‖) ^ 2 +
            (‖x.fst‖ * ‖y.snd‖ - ‖x.snd‖ * ‖y.fst‖) ^ 2 := by ring
  have hcs : ‖x.fst‖ * ‖y.fst‖ + ‖x.snd‖ * ‖y.snd‖ ≤ ‖x‖ * ‖y‖ :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
      nlinarith [sq_nonneg (‖x.fst‖ * ‖y.snd‖ - ‖x.snd‖ * ‖y.fst‖)]
  constructor
  · intro hsd
    have hsq_eq : ‖x.fst + y.fst‖ ^ 2 + ‖x.snd + y.snd‖ ^ 2 = (‖x‖ + ‖y‖) ^ 2 := by
      rw [← hxy_sq, isSameDirection_iff.mp hsd]
    have htri₁ : ‖x.fst + y.fst‖ ≤ ‖x.fst‖ + ‖y.fst‖ := norm_add_le _ _
    have htri₂ : ‖x.snd + y.snd‖ ≤ ‖x.snd‖ + ‖y.snd‖ := norm_add_le _ _
    have hsq₁ : ‖x.fst + y.fst‖ ^ 2 ≤ (‖x.fst‖ + ‖y.fst‖) ^ 2 := by gcongr
    have hsq₂ : ‖x.snd + y.snd‖ ^ 2 ≤ (‖x.snd‖ + ‖y.snd‖) ^ 2 := by gcongr
    have hcs_eq : ‖x.fst‖ * ‖y.fst‖ + ‖x.snd‖ * ‖y.snd‖ = ‖x‖ * ‖y‖ := by linarith
    refine ⟨isSameDirection_iff.mpr ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith)),
      isSameDirection_iff.mpr ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith)),
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        (by nlinarith : (‖x.fst‖ * ‖y.snd‖ - ‖x.snd‖ * ‖y.fst‖) ^ 2 = 0))⟩
  · rintro ⟨hfst, hsnd, hprop⟩
    have hcs_eq : ‖x‖ * ‖y‖ = ‖x.fst‖ * ‖y.fst‖ + ‖x.snd‖ * ‖y.snd‖ :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
        rw [hlagrange, hprop, sub_self, zero_pow two_ne_zero, add_zero]
    have hsum_sq : ‖x + y‖ ^ 2 = (‖x‖ + ‖y‖) ^ 2 := by
      rw [hxy_sq, isSameDirection_iff.mp hfst, isSameDirection_iff.mp hsnd]; nlinarith
    exact isSameDirection_iff.mpr ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsum_sq)

/-- In `WithLp 2 (U × V)`, if `y ≠ 0` has `y.snd = 0`, then `IsSameDirection x y` holds if and only
if `x.snd = 0` and `IsSameDirection x.fst y.fst`. -/
theorem isSameDirection_withLpTwo_of_snd_eq_zero_iff {U V : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] {x y : WithLp 2 (U × V)}
    (hy : y ≠ 0) (hy_snd : y.snd = 0) :
    IsSameDirection x y ↔ x.snd = 0 ∧ IsSameDirection x.fst y.fst := by
  have hy_fst : y.fst ≠ 0 := fun h0 ↦ hy (withLp_ext h0 hy_snd)
  rw [isSameDirection_withLpTwo_iff, hy_snd, norm_zero, mul_zero,
    eq_comm (a := (0 : ℝ)), mul_eq_zero, norm_eq_zero, norm_eq_zero]
  simp only [isSameDirection_zero_right, true_and, hy_fst, or_false, and_comm]

/-- In `WithLp 2 (U × V)`, if `y ≠ 0` has `y.fst = 0`, then `IsSameDirection x y` holds if and only
if `x.fst = 0` and `IsSameDirection x.snd y.snd`. -/
theorem isSameDirection_withLpTwo_of_fst_eq_zero_iff {U V : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] {x y : WithLp 2 (U × V)}
    (hy : y ≠ 0) (hy_fst : y.fst = 0) :
    IsSameDirection x y ↔ x.fst = 0 ∧ IsSameDirection x.snd y.snd := by
  have hy_snd : y.snd ≠ 0 := fun h0 ↦ hy (withLp_ext hy_fst h0)
  rw [isSameDirection_withLpTwo_iff, hy_fst, norm_zero, mul_zero, mul_eq_zero, norm_eq_zero,
    norm_eq_zero]
  simp only [isSameDirection_zero_right, true_and, hy_snd, or_false, and_comm]

end SameDirectionWithLpTwo

/-! ### Pointwise rotundity (extreme points of closed balls) -/

section RotundPoint

variable {E : Type*}

/-- A vector `x` in a real seminormed space is a **rotund point** (pointwise rotund) if `x ≠ 0`
and `x` is an extreme point of the closed ball `Metric.closedBall 0 ‖x‖`. -/
def IsRotundPoint [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : Prop :=
  x ≠ 0 ∧ x ∈ extremePoints ℝ (closedBall (0 : E) ‖x‖)

/-- Defining characterization of `NormedSpace.IsRotundPoint` via `extremePoints`. -/
@[grind =]
theorem isRotundPoint_iff_mem_extremePoints_closedBall
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x : E} :
    IsRotundPoint x ↔ x ≠ 0 ∧ x ∈ extremePoints ℝ (closedBall (0 : E) ‖x‖) :=
  Iff.rfl

theorem IsRotundPoint.ne_zero [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : IsRotundPoint x) : x ≠ 0 :=
  hx.1

theorem IsRotundPoint.mem_extremePoints_closedBall [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : IsRotundPoint x) : x ∈ extremePoints ℝ (closedBall (0 : E) ‖x‖) :=
  hx.2

@[simp, grind .]
theorem not_isRotundPoint_zero [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ¬ IsRotundPoint (0 : E) :=
  fun h ↦ h.1 rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mem_extremePoints_closedBall_smul_iff {x : E} {r c : ℝ} (hc : c ≠ 0) :
    c • x ∈ extremePoints ℝ (closedBall (0 : E) (|c| * r)) ↔
      x ∈ extremePoints ℝ (closedBall (0 : E) r) := by
  have hca : 0 < |c| := abs_pos.mpr hc
  have hmem (y : E) : c • y ∈ closedBall (0 : E) (|c| * r) ↔ y ∈ closedBall (0 : E) r := by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      mul_le_mul_iff_right₀ hca]
  refine ⟨fun h ↦ mem_extremePoints_iff_left.mpr ⟨(hmem x).mp h.1, fun y hy z hz hseg ↦ ?_⟩,
    fun h ↦ mem_extremePoints_iff_left.mpr ⟨(hmem x).mpr h.1, fun y hy z hz hseg ↦ ?_⟩⟩
  · rcases hseg with ⟨a, b, ha, hb, hab, hxy⟩
    have hcseg : c • x ∈ openSegment ℝ (c • y) (c • z) :=
      ⟨a, b, ha, hb, hab, by rw [← hxy, smul_add, smul_comm c a, smul_comm c b]⟩
    exact smul_right_injective E hc <|
      (mem_extremePoints_iff_left.mp h).2 _ ((hmem y).mpr hy) _ ((hmem z).mpr hz) hcseg
  · rcases hseg with ⟨a, b, ha, hb, hab, hxy⟩
    have hy' : c⁻¹ • y ∈ closedBall (0 : E) r := (hmem _).mp (by rwa [smul_inv_smul₀ hc])
    have hz' : c⁻¹ • z ∈ closedBall (0 : E) r := (hmem _).mp (by rwa [smul_inv_smul₀ hc])
    have hseg' : x ∈ openSegment ℝ (c⁻¹ • y) (c⁻¹ • z) :=
      ⟨a, b, ha, hb, hab, by
        rw [smul_comm a c⁻¹, smul_comm b c⁻¹, ← smul_add, hxy, inv_smul_smul₀ hc]⟩
    rw [← (mem_extremePoints_iff_left.mp h).2 _ hy' _ hz' hseg', smul_inv_smul₀ hc]

/-- A vector `x` is a rotund point if and only if `x ≠ 0` and its unit normalization `‖x‖⁻¹ • x`
is an extreme point of the closed unit ball `Metric.closedBall 0 1`. -/
theorem isRotundPoint_iff_unit_mem_extremePoints {x : E} :
    IsRotundPoint x ↔ x ≠ 0 ∧ ‖x‖⁻¹ • x ∈ extremePoints ℝ (closedBall (0 : E) 1) := by
  rw [isRotundPoint_iff_mem_extremePoints_closedBall]
  refine and_congr_right fun hx ↦ ?_
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hrad : |‖x‖⁻¹| * ‖x‖ = 1 := by
    rw [abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  simpa only [hrad] using (mem_extremePoints_closedBall_smul_iff (x := x) (r := ‖x‖)
    (inv_ne_zero hpos.ne')).symm

/-- **Midpoint characterization of pointwise rotundity**: `x` is a rotund point if and only if
`x ≠ 0` and `x` is not the midpoint of two distinct vectors in `Metric.closedBall 0 ‖x‖`. -/
theorem isRotundPoint_iff_forall_midpoint_eq {x : E} :
    IsRotundPoint x ↔
      x ≠ 0 ∧ ∀ ⦃y z : E⦄, ‖y‖ ≤ ‖x‖ → ‖z‖ ≤ ‖x‖ → (2 : ℝ) • x = y + z → y = z := by
  rw [isRotundPoint_iff_unit_mem_extremePoints]
  refine and_congr_right fun hx ↦ ?_
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  rw [mem_extremePoints_closedBall_iff_forall_midpoint_eq hunit]
  refine ⟨fun h y z hy hz hmid ↦ smul_right_injective E (inv_ne_zero hpos.ne')
    (h (by rw [norm_smul_of_nonneg (inv_nonneg.mpr hpos.le)]; exact (inv_mul_le_one₀ hpos).mpr hy)
      (by rw [norm_smul_of_nonneg (inv_nonneg.mpr hpos.le)]; exact (inv_mul_le_one₀ hpos).mpr hz)
      (by rw [smul_comm (2 : ℝ) ‖x‖⁻¹, hmid, smul_add])),
    fun h y z hy hz hmid ↦ smul_right_injective E hpos.ne'
    (h (by rw [norm_smul_of_nonneg hpos.le]; exact mul_le_of_le_one_right hpos.le hy)
      (by rw [norm_smul_of_nonneg hpos.le]; exact mul_le_of_le_one_right hpos.le hz)
      (by rw [← smul_add, ← hmid, smul_comm ‖x‖ (2 : ℝ), smul_inv_smul₀ hpos.ne']))⟩

/-- Sphere-midpoint characterization of pointwise rotundity: `x` is a rotund point if and only if
`x ≠ 0` and any two vectors of norm `‖x‖` whose midpoint is `x` are equal. -/
theorem isRotundPoint_iff_forall_norm_eq_midpoint_eq {x : E} :
    IsRotundPoint x ↔
      x ≠ 0 ∧ ∀ ⦃y z : E⦄, ‖y‖ = ‖x‖ → ‖z‖ = ‖x‖ → (2 : ℝ) • x = y + z → y = z := by
  rw [isRotundPoint_iff_forall_midpoint_eq]
  refine and_congr_right fun _ ↦
    ⟨fun h y z hy hz hmid ↦ h hy.le hz.le hmid, fun h y z hy hz hmid ↦ ?_⟩
  have hsum : 2 * ‖x‖ ≤ ‖y‖ + ‖z‖ := by
    rw [← norm_smul_of_nonneg zero_le_two, hmid]; exact norm_add_le y z
  exact h (le_antisymm hy (by linarith)) (le_antisymm hz (by linarith)) hmid

/-- **Additive-ray characterization of pointwise rotundity**: `x` is a rotund point if and only if
`x ≠ 0` and every decomposition `u + v = x` attaining triangle equality `‖u‖ + ‖v‖ = ‖x‖` forces
both summands onto the ray of `x`. -/
theorem isRotundPoint_iff_forall_add_norm_eq_sameRay {x : E} :
    IsRotundPoint x ↔
      x ≠ 0 ∧ ∀ ⦃u v : E⦄, u + v = x → ‖u‖ + ‖v‖ = ‖x‖ → SameRay ℝ u x ∧ SameRay ℝ v x := by
  constructor
  · intro hx
    refine ⟨hx.ne_zero, fun u v huv hnorm ↦ ?_⟩
    rcases eq_or_ne u 0 with rfl | hu
    · rw [zero_add] at huv; subst huv; exact ⟨SameRay.zero_left _, SameRay.rfl⟩
    · rcases eq_or_ne v 0 with rfl | hv
      · rw [add_zero] at huv; subst huv; exact ⟨SameRay.rfl, SameRay.zero_left _⟩
      · have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx.ne_zero
        have hy : (‖x‖ / ‖u‖) • u ∈ closedBall (0 : E) ‖x‖ := by
          rw [mem_closedBall_zero_iff, norm_smul_of_nonneg (by positivity),
            div_mul_cancel₀ _ hup.ne']
        have hz : (‖x‖ / ‖v‖) • v ∈ closedBall (0 : E) ‖x‖ := by
          rw [mem_closedBall_zero_iff, norm_smul_of_nonneg (by positivity),
            div_mul_cancel₀ _ hvp.ne']
        have hseg : x ∈ openSegment ℝ ((‖x‖ / ‖u‖) • u) ((‖x‖ / ‖v‖) • v) := by
          refine ⟨‖u‖ / ‖x‖, ‖v‖ / ‖x‖, div_pos hup hxp, div_pos hvp hxp,
            by rw [← add_div, hnorm, div_self hxp.ne'], ?_⟩
          rw [smul_smul, smul_smul, div_mul_div_cancel₀ hxp.ne', div_self hup.ne', one_smul,
            div_mul_div_cancel₀ hxp.ne', div_self hvp.ne', one_smul, huv]
        have hmem := (mem_extremePoints.mp hx.mem_extremePoints_closedBall).2 _ hy _ hz hseg
        have hu_eq : u = (‖u‖ / ‖x‖) • x := by
          nth_rw 2 [← hmem.1]
          rw [smul_smul, div_mul_div_cancel₀ hxp.ne', div_self hup.ne', one_smul]
        have hv_eq : v = (‖v‖ / ‖x‖) • x := by
          nth_rw 2 [← hmem.2]
          rw [smul_smul, div_mul_div_cancel₀ hxp.ne', div_self hvp.ne', one_smul]
        rw [hu_eq, hv_eq]
        exact ⟨SameRay.sameRay_nonneg_smul_left x (by positivity),
          SameRay.sameRay_nonneg_smul_left x (by positivity)⟩
  · rintro ⟨hx, hray⟩
    rw [isRotundPoint_iff_forall_midpoint_eq]
    refine ⟨hx, fun y z hy hz hmid ↦ ?_⟩
    have huv : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x := by
      rw [← smul_add, ← hmid, smul_smul]; norm_num
    have hu_n : ‖(1 / 2 : ℝ) • y‖ = ‖y‖ / 2 := by
      rw [norm_smul_of_nonneg (by positivity), one_div, inv_mul_eq_div]
    have hv_n : ‖(1 / 2 : ℝ) • z‖ = ‖z‖ / 2 := by
      rw [norm_smul_of_nonneg (by positivity), one_div, inv_mul_eq_div]
    have htri : ‖x‖ ≤ ‖(1 / 2 : ℝ) • y‖ + ‖(1 / 2 : ℝ) • z‖ := huv ▸ norm_add_le _ _
    obtain ⟨hru, hrv⟩ := hray huv (by linarith)
    have hy_ray : SameRay ℝ y x := by
      simpa only [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using
        hru.nonneg_smul_left (zero_le_two (α := ℝ))
    have hz_ray : SameRay ℝ z x := by
      simpa only [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using
        hrv.nonneg_smul_left (zero_le_two (α := ℝ))
    exact (hy_ray.eq_of_norm_eq (by linarith)).trans (hz_ray.eq_of_norm_eq (by linarith)).symm

/-- Nonzero scalar multiplication preserves and reflects `NormedSpace.IsRotundPoint`. -/
theorem isRotundPoint_smul_iff {x : E} {c : ℝ} (hc : c ≠ 0) :
    IsRotundPoint (c • x) ↔ IsRotundPoint x := by
  rw [isRotundPoint_iff_mem_extremePoints_closedBall,
    isRotundPoint_iff_mem_extremePoints_closedBall, norm_smul, Real.norm_eq_abs,
    mem_extremePoints_closedBall_smul_iff hc]
  exact and_congr_left fun _ ↦ ⟨fun h hx ↦ h (by rw [hx, smul_zero]), smul_ne_zero hc⟩

@[simp, grind =]
theorem isRotundPoint_neg_iff {x : E} : IsRotundPoint (-x) ↔ IsRotundPoint x := by
  simpa only [neg_one_smul] using isRotundPoint_smul_iff (x := x) (c := -1) (by norm_num)

/-- Every nonzero vector in a strictly convex real normed space is a rotund point. -/
theorem IsRotundPoint.of_strictConvexSpace [StrictConvexSpace ℝ E] {x : E} (hx : x ≠ 0) :
    IsRotundPoint x := by
  rw [isRotundPoint_iff_unit_mem_extremePoints]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  exact ⟨hx, (strictConvexSpace_iff_sphere_subset_extremePoints.mp inferInstance)
    (mem_sphere_zero_iff_norm.mpr hunit)⟩

/-- A real normed space is strictly convex if and only if every nonzero vector is a rotund point. -/
theorem strictConvexSpace_iff_forall_ne_zero_isRotundPoint :
    StrictConvexSpace ℝ E ↔ ∀ ⦃x : E⦄, x ≠ 0 → IsRotundPoint x := by
  refine ⟨fun _ _ hx ↦ IsRotundPoint.of_strictConvexSpace hx, fun h ↦ ?_⟩
  refine strictConvexSpace_iff_sphere_subset_extremePoints.mpr fun x hx ↦ ?_
  rw [mem_sphere_zero_iff_norm] at hx
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; norm_num at hx
  simpa only [hx] using (h hx0).mem_extremePoints_closedBall

/-- A real-linear isometry reflects `NormedSpace.IsRotundPoint`. -/
theorem _root_.LinearIsometry.isRotundPoint_of_map {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E →ₗᵢ[ℝ] F) {x : E} (hf : IsRotundPoint (f x)) : IsRotundPoint x := by
  rw [isRotundPoint_iff_forall_midpoint_eq] at hf ⊢
  refine ⟨fun hx ↦ hf.1 (by rw [hx, map_zero]), fun y z hy hz hmid ↦ f.injective ?_⟩
  exact hf.2 (by rwa [f.norm_map, f.norm_map]) (by rwa [f.norm_map, f.norm_map])
    (by rw [← map_smul, ← map_add, hmid])

/-- A real-linear isometric equivalence preserves and reflects `NormedSpace.IsRotundPoint`. -/
theorem _root_.LinearIsometryEquiv.isRotundPoint_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (x : E) : IsRotundPoint (e x) ↔ IsRotundPoint x :=
  ⟨e.toLinearIsometry.isRotundPoint_of_map, fun hx ↦
    e.symm.toLinearIsometry.isRotundPoint_of_map (x := e x) (by simpa using hx)⟩

/-- A vector `x` is not an endpoint of any non-degenerate closed segment in `Metric.sphere 0 ‖x‖`
if and only if triangle equality with `x` coincides with `SameRay ℝ`. -/
theorem forall_segment_subset_sphere_eq_iff_forall_isSameDirection_sameRay (x : E) :
    (∀ u : E, segment ℝ u x ⊆ sphere (0 : E) ‖x‖ → u = x) ↔
      ∀ u : E, IsSameDirection u x ↔ SameRay ℝ u x := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨fun _ u ↦ by simp [SameRay.zero_right], fun _ u hseg ↦ norm_eq_zero.mp ?_⟩
    simpa using mem_sphere_zero_iff_norm.mp (hseg (left_mem_segment ℝ u 0))
  · refine ⟨fun h u ↦ ⟨fun hsd ↦ ?_, SameRay.isSameDirection⟩, fun h u hseg ↦ ?_⟩
    · rcases eq_or_ne u 0 with rfl | hu
      · exact SameRay.zero_left x
      · have heq : (‖x‖ / ‖u‖) • u = x := h _ <| by
          rw [segment_symm]; exact (isSameDirection_iff_segment_subset_sphere hx hu).mp hsd.symm
        have hu_eq : u = (‖u‖ / ‖x‖) • x := by
          nth_rw 2 [← heq]
          rw [smul_smul, div_mul_div_cancel₀ (norm_ne_zero_iff.mpr hx),
            div_self (norm_ne_zero_iff.mpr hu), one_smul]
        rw [hu_eq]; exact SameRay.sameRay_nonneg_smul_left x (by positivity)
    · obtain ⟨hu, _, hmid⟩ := segment_subset_sphere_zero_iff_midpoint.mp hseg
      rw [norm_smul_of_nonneg (by positivity)] at hmid
      exact ((h u).mp (isSameDirection_iff.mpr (by linarith))).eq_of_norm_eq hu

/-- Any nonzero vector for which triangle equality coincides with `SameRay ℝ` (equivalently,
which is not an endpoint of any non-degenerate segment in `Metric.sphere 0 ‖x‖`) is a rotund
point. (The converse fails in general, e.g. at `(1, 1)` in `WithLp ∞ (ℝ × ℝ)`.) -/
theorem isRotundPoint_of_forall_isSameDirection_sameRay {x : E} (hx : x ≠ 0)
    (h : ∀ u : E, IsSameDirection u x ↔ SameRay ℝ u x) : IsRotundPoint x := by
  rw [isRotundPoint_iff_forall_norm_eq_midpoint_eq]
  refine ⟨hx, fun y z hy hz hmid ↦ ?_⟩
  have h1 : ‖y + x‖ ≤ 2 * ‖x‖ := by linarith [norm_add_le y x]
  have h2 : ‖z + x‖ ≤ 2 * ‖x‖ := by linarith [norm_add_le z x]
  have h4 : 4 * ‖x‖ ≤ ‖y + x‖ + ‖z + x‖ := by
    have h4eq : (4 : ℝ) • x = (y + x) + (z + x) := by
      have : (4 : ℝ) • x = (2 : ℝ) • x + (2 : ℝ) • x := by module
      rw [this]; nth_rw 1 [hmid]; module
    rw [← norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), h4eq]; exact norm_add_le _ _
  have hyx : IsSameDirection y x := isSameDirection_iff.mpr (by linarith)
  have hzx : IsSameDirection z x := isSameDirection_iff.mpr (by linarith)
  exact (((h y).mp hyx).eq_of_norm_eq hy).trans (((h z).mp hzx).eq_of_norm_eq hz).symm

end RotundPoint

/-! ### $\ell^2$-Product Spheres, Rotundity, and Line Segments -/

section WithLpTwo

/-- The norm of a vector `w` in `WithLp 2 (U × V)` equals the Euclidean norm of the real pair
`(‖w.fst‖, ‖w.snd‖)` in `WithLp 2 (ℝ × ℝ)`. -/
theorem norm_withLpTwo_eq_norm_pair {U V : Type*}
    [SeminormedAddCommGroup U] [SeminormedAddCommGroup V] (w : WithLp 2 (U × V)) :
    ‖w‖ = ‖WithLp.toLp 2 (‖w.fst‖, ‖w.snd‖)‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]

private lemma withLpTwo_midpoint_norm_eq {U V : Type*}
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {w w₁ w₂ : WithLp 2 (U × V)}
    (h₁ : ‖w₁‖ ≤ ‖w‖) (h₂ : ‖w₂‖ ≤ ‖w‖) (hmid : (2 : ℝ) • w = w₁ + w₂) :
    ‖w₁.fst‖ = ‖w.fst‖ ∧ ‖w₂.fst‖ = ‖w.fst‖ ∧ ‖w₁.snd‖ = ‖w.snd‖ ∧ ‖w₂.snd‖ = ‖w.snd‖ := by
  have hsq_w := WithLp.prod_norm_sq_eq_of_L2 w
  have hsq₁ := WithLp.prod_norm_sq_eq_of_L2 w₁
  have hsq₂ := WithLp.prod_norm_sq_eq_of_L2 w₂
  have hsq_le₁ : ‖w₁‖ ^ 2 ≤ ‖w‖ ^ 2 := by gcongr
  have hsq_le₂ : ‖w₂‖ ^ 2 ≤ ‖w‖ ^ 2 := by gcongr
  have htri_fst : 2 * ‖w.fst‖ ≤ ‖w₁.fst‖ + ‖w₂.fst‖ := by
    rw [← norm_smul_of_nonneg zero_le_two,
      show (2 : ℝ) • w.fst = w₁.fst + w₂.fst by
        simpa only [WithLp.smul_fst, WithLp.add_fst] using congrArg WithLp.fst hmid]
    exact norm_add_le _ _
  have htri_snd : 2 * ‖w.snd‖ ≤ ‖w₁.snd‖ + ‖w₂.snd‖ := by
    rw [← norm_smul_of_nonneg zero_le_two,
      show (2 : ℝ) • w.snd = w₁.snd + w₂.snd by
        simpa only [WithLp.smul_snd, WithLp.add_snd] using congrArg WithLp.snd hmid]
    exact norm_add_le _ _
  have hsq_fst : (2 * ‖w.fst‖) ^ 2 ≤ (‖w₁.fst‖ + ‖w₂.fst‖) ^ 2 := by gcongr
  have hsq_snd : (2 * ‖w.snd‖) ^ 2 ≤ (‖w₁.snd‖ + ‖w₂.snd‖) ^ 2 := by gcongr
  have hfst_eq : ‖w₁.fst‖ = ‖w₂.fst‖ := by
    nlinarith [sq_nonneg (‖w₁.fst‖ - ‖w₂.fst‖), sq_nonneg (‖w₁.snd‖ - ‖w₂.snd‖)]
  have hsnd_eq : ‖w₁.snd‖ = ‖w₂.snd‖ := by
    nlinarith [sq_nonneg (‖w₁.fst‖ - ‖w₂.fst‖), sq_nonneg (‖w₁.snd‖ - ‖w₂.snd‖)]
  rw [hfst_eq] at hsq_fst; rw [hsnd_eq] at hsq_snd
  have hf2 : ‖w₂.fst‖ = ‖w.fst‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hs2 : ‖w₂.snd‖ = ‖w.snd‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  exact ⟨hfst_eq.trans hf2, hf2, hsnd_eq.trans hs2, hs2⟩

section SegmentsSeminormed

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- If a closed segment `[w₁, w₂]` lies in a sphere about `0` in `WithLp 2 (U × V)`, then its
endpoints have equal first-coordinate norms. -/
theorem norm_fst_eq_of_segment_subset_sphere_withLpTwo {w₁ w₂ : WithLp 2 (U × V)} {r : ℝ}
    (hseg : segment ℝ w₁ w₂ ⊆ sphere (0 : WithLp 2 (U × V)) r) : ‖w₁.fst‖ = ‖w₂.fst‖ := by
  obtain ⟨hw₁, hw₂, hmid⟩ := segment_subset_sphere_zero_iff_midpoint.mp hseg
  obtain ⟨hf₁, hf₂, _, _⟩ := withLpTwo_midpoint_norm_eq (w := (1 / 2 : ℝ) • (w₁ + w₂))
    (by rw [hw₁, hmid]) (by rw [hw₂, hmid]) (by rw [smul_smul]; norm_num)
  exact hf₁.trans hf₂.symm

/-- If a closed segment `[w₁, w₂]` lies in a sphere about `0` in `WithLp 2 (U × V)`, then its
endpoints have equal second-coordinate norms. -/
theorem norm_snd_eq_of_segment_subset_sphere_withLpTwo {w₁ w₂ : WithLp 2 (U × V)} {r : ℝ}
    (hseg : segment ℝ w₁ w₂ ⊆ sphere (0 : WithLp 2 (U × V)) r) : ‖w₁.snd‖ = ‖w₂.snd‖ :=
  norm_fst_eq_of_segment_subset_sphere_withLpTwo
    (((LinearIsometryEquiv.withLpProdComm 2 ℝ U V).toLinearIsometry.segment_subset_sphere_zero_iff
      w₁ w₂ r).mpr hseg)

/-- If a closed segment `[w₁, w₂]` lies in a sphere about `0` in `WithLp 2 (U × V)`, then its
first-coordinate projection `[w₁.fst, w₂.fst]` lies in `Metric.sphere 0 ‖w₁.fst‖` in `U`. -/
theorem segment_fst_subset_sphere_of_segment_subset_sphere_withLpTwo
    {w₁ w₂ : WithLp 2 (U × V)} {r : ℝ}
    (hseg : segment ℝ w₁ w₂ ⊆ sphere (0 : WithLp 2 (U × V)) r) :
    segment ℝ w₁.fst w₂.fst ⊆ sphere (0 : U) ‖w₁.fst‖ := by
  obtain ⟨hw₁, hw₂, hmid⟩ := segment_subset_sphere_zero_iff_midpoint.mp hseg
  obtain ⟨hf₁, hf₂, _, _⟩ := withLpTwo_midpoint_norm_eq (w := (1 / 2 : ℝ) • (w₁ + w₂))
    (by rw [hw₁, hmid]) (by rw [hw₂, hmid]) (by rw [smul_smul]; norm_num)
  simp only [WithLp.smul_fst, WithLp.add_fst] at hf₁ hf₂
  exact segment_subset_sphere_zero_iff_midpoint.mpr ⟨rfl, hf₂.trans hf₁.symm, hf₁.symm⟩

/-- If a closed segment `[w₁, w₂]` lies in a sphere about `0` in `WithLp 2 (U × V)`, then its
second-coordinate projection `[w₁.snd, w₂.snd]` lies in `Metric.sphere 0 ‖w₁.snd‖` in `V`. -/
theorem segment_snd_subset_sphere_of_segment_subset_sphere_withLpTwo
    {w₁ w₂ : WithLp 2 (U × V)} {r : ℝ}
    (hseg : segment ℝ w₁ w₂ ⊆ sphere (0 : WithLp 2 (U × V)) r) :
    segment ℝ w₁.snd w₂.snd ⊆ sphere (0 : V) ‖w₁.snd‖ :=
  segment_fst_subset_sphere_of_segment_subset_sphere_withLpTwo
    (((LinearIsometryEquiv.withLpProdComm 2 ℝ U V).toLinearIsometry.segment_subset_sphere_zero_iff
      w₁ w₂ r).mpr hseg)

end SegmentsSeminormed

section RotundityWithLpTwo

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma isRotundPoint_fst_of_withLpTwo {w : WithLp 2 (U × V)} (hw : IsRotundPoint w)
    (hfst : w.fst ≠ 0) : IsRotundPoint w.fst := by
  rw [isRotundPoint_iff_forall_norm_eq_midpoint_eq] at hw ⊢
  refine ⟨hfst, fun u₁ u₂ hu₁ hu₂ hmid ↦ ?_⟩
  have hnorm (u : U) (hu : ‖u‖ = ‖w.fst‖) : ‖WithLp.toLp 2 (u, w.snd)‖ = ‖w‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, hu]
  have hmidz : (2 : ℝ) • w = WithLp.toLp 2 (u₁, w.snd) + WithLp.toLp 2 (u₂, w.snd) := withLp_ext
    (by simpa only [WithLp.smul_fst, WithLp.add_fst, WithLp.toLp_fst] using hmid)
    (by simp only [WithLp.smul_snd, WithLp.add_snd, WithLp.toLp_snd]; module)
  exact congrArg WithLp.fst (hw.2 (hnorm u₁ hu₁) (hnorm u₂ hu₂) hmidz)

/-- **Exact characterization of rotund points in $\ell^2$-products**: a vector `w` in
`WithLp 2 (U × V)` is a rotund point if and only if `w ≠ 0` and each nonzero coordinate of `w` is
a rotund point in its factor space. -/
theorem isRotundPoint_withLpTwo_iff (w : WithLp 2 (U × V)) :
    IsRotundPoint w ↔
      w ≠ 0 ∧ (w.fst = 0 ∨ IsRotundPoint w.fst) ∧ (w.snd = 0 ∨ IsRotundPoint w.snd) := by
  refine ⟨fun hw ↦ ⟨hw.ne_zero,
    by_cases Or.inl fun hf ↦ Or.inr (isRotundPoint_fst_of_withLpTwo hw hf),
    by_cases Or.inl fun hs ↦ Or.inr (isRotundPoint_fst_of_withLpTwo
      (((LinearIsometryEquiv.withLpProdComm 2 ℝ U V).isRotundPoint_iff w).mpr hw) hs)⟩, ?_⟩
  rintro ⟨hw0, hfst, hsnd⟩
  rw [isRotundPoint_iff_forall_midpoint_eq]
  refine ⟨hw0, fun w₁ w₂ h₁ h₂ hmid ↦ ?_⟩
  obtain ⟨hf₁, hf₂, hs₁, hs₂⟩ := withLpTwo_midpoint_norm_eq h₁ h₂ hmid
  refine withLp_ext ?_ ?_
  · rcases hfst with hf0 | hfrot
    · rw [hf0, norm_zero, norm_eq_zero] at hf₁ hf₂; exact hf₁.trans hf₂.symm
    · exact (isRotundPoint_iff_forall_norm_eq_midpoint_eq.mp hfrot).2 hf₁ hf₂
        (by simpa only [WithLp.smul_fst, WithLp.add_fst] using congrArg WithLp.fst hmid)
  · rcases hsnd with hs0 | hsrot
    · rw [hs0, norm_zero, norm_eq_zero] at hs₁ hs₂; exact hs₁.trans hs₂.symm
    · exact (isRotundPoint_iff_forall_norm_eq_midpoint_eq.mp hsrot).2 hs₁ hs₂
        (by simpa only [WithLp.smul_snd, WithLp.add_snd] using congrArg WithLp.snd hmid)

/-- **Rotundity of `WithLp 2 (U × V)` when the second factor is strictly convex**: a pair `(u, v)`
is a rotund point of `WithLp 2 (U × V)` if and only if either `u = 0` and `v ≠ 0`, or `u` is a
rotund point of `U`. -/
theorem isRotundPoint_toLp_two_iff_of_strictConvexSpace [StrictConvexSpace ℝ V] (u : U) (v : V) :
    IsRotundPoint (WithLp.toLp 2 (u, v)) ↔ (u = 0 ∧ v ≠ 0) ∨ IsRotundPoint u := by
  rw [isRotundPoint_withLpTwo_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hv_rot : v = 0 ∨ IsRotundPoint v :=
    by_cases Or.inl fun hv ↦ Or.inr (IsRotundPoint.of_strictConvexSpace hv)
  refine ⟨fun ⟨huv, hu, _⟩ ↦ hu.elim
    (fun h0 ↦ Or.inl ⟨h0, fun hv ↦ huv (withLp_ext h0 hv)⟩) Or.inr, ?_⟩
  rintro (⟨rfl, hv⟩ | hurot)
  · exact ⟨fun h ↦ hv (congrArg WithLp.snd h), Or.inl rfl, hv_rot⟩
  · exact ⟨fun h ↦ hurot.ne_zero (congrArg WithLp.fst h), Or.inr hurot, hv_rot⟩

/-- An $\ell^2$-product `WithLp 2 (U × V)` is strictly convex if and only if both factors `U` and
`V` are strictly convex. -/
theorem strictConvexSpace_withLpTwo_iff :
    StrictConvexSpace ℝ (WithLp 2 (U × V)) ↔ StrictConvexSpace ℝ U ∧ StrictConvexSpace ℝ V := by
  simp only [strictConvexSpace_iff_forall_ne_zero_isRotundPoint]
  refine ⟨fun h ↦ ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩, fun ⟨hU, hV⟩ w hw ↦ ?_⟩
  · exact ((isRotundPoint_withLpTwo_iff _).mp
      (h (x := WithLp.toLp 2 (u, (0 : V))) (fun h0 ↦ hu (congrArg WithLp.fst h0)))).2.1.resolve_left
      hu
  · exact ((isRotundPoint_withLpTwo_iff _).mp
      (h (x := WithLp.toLp 2 ((0 : U), v)) (fun h0 ↦ hv (congrArg WithLp.snd h0)))).2.2.resolve_left
      hv
  · rw [isRotundPoint_withLpTwo_iff]
    exact ⟨hw, by_cases Or.inl fun hf ↦ Or.inr (hU hf), by_cases Or.inl fun hs ↦ Or.inr (hV hs)⟩

end RotundityWithLpTwo

section StrictConvexSecondFactor

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]

/-- **Generalized Arthan theorem on $\ell^2$-product spheres**: if `V` is strictly convex and a
closed line segment `[w₁, w₂]` lies in a sphere about `0` in `WithLp 2 (U × V)`, then `w₁` and
`w₂` have the same second coordinate (`w₁.snd = w₂.snd`). -/
theorem snd_eq_of_segment_subset_sphere_withLpTwo {w₁ w₂ : WithLp 2 (U × V)} {r : ℝ}
    (hseg : segment ℝ w₁ w₂ ⊆ sphere (0 : WithLp 2 (U × V)) r) : w₁.snd = w₂.snd := by
  obtain ⟨_, hs2, hmid⟩ := segment_subset_sphere_zero_iff_midpoint.mp
    (segment_snd_subset_sphere_of_segment_subset_sphere_withLpTwo hseg)
  rw [norm_smul_of_nonneg (by positivity)] at hmid
  exact eq_of_norm_eq_of_norm_add_eq hs2.symm (by linarith)

/-- If `V` is strictly convex and `[w₁, w₂]` lies in a sphere about `0` in `WithLp 2 (U × V)`, then
every point `z ∈ [w₁, w₂]` has the same second coordinate as `w₁`. -/
theorem snd_eq_of_mem_segment_subset_sphere_withLpTwo {w₁ w₂ z : WithLp 2 (U × V)} {r : ℝ}
    (hseg : segment ℝ w₁ w₂ ⊆ sphere (0 : WithLp 2 (U × V)) r) (hz : z ∈ segment ℝ w₁ w₂) :
    z.snd = w₁.snd :=
  snd_eq_of_segment_subset_sphere_withLpTwo
    (((convex_segment w₁ w₂).segment_subset hz (left_mem_segment ℝ w₁ w₂)).trans hseg)

/-- If `V` is strictly convex and `[w₁, w₂]` lies in a sphere about `0` in `WithLp 2 (U × V)`, then
`[w₁, w₂]` is parallel to the first factor `U × {0}`: `(x - y).snd = 0` for all `x, y ∈ [w₁, w₂]`.
-/
theorem sub_snd_eq_zero_of_segment_subset_sphere_withLpTwo {w₁ w₂ x y : WithLp 2 (U × V)} {r : ℝ}
    (hseg : segment ℝ w₁ w₂ ⊆ sphere (0 : WithLp 2 (U × V)) r) (hx : x ∈ segment ℝ w₁ w₂)
    (hy : y ∈ segment ℝ w₁ w₂) : (x - y).snd = 0 := by
  rw [WithLp.sub_snd, snd_eq_of_mem_segment_subset_sphere_withLpTwo hseg hx,
    snd_eq_of_mem_segment_subset_sphere_withLpTwo hseg hy, sub_self]

/-- If `V` is strictly convex, `[w₁, w₂]` lies in a sphere about `0` in `WithLp 2 (U × V)`, and
`w₁.snd = 0`, then every point `z ∈ [w₁, w₂]` satisfies `z.snd = 0`. -/
theorem snd_eq_zero_of_mem_segment_subset_sphere_withLpTwo_left {w₁ w₂ z : WithLp 2 (U × V)} {r : ℝ}
    (hseg : segment ℝ w₁ w₂ ⊆ sphere (0 : WithLp 2 (U × V)) r) (hw₁ : w₁.snd = 0)
    (hz : z ∈ segment ℝ w₁ w₂) : z.snd = 0 := by
  rw [snd_eq_of_mem_segment_subset_sphere_withLpTwo hseg hz, hw₁]

end StrictConvexSecondFactor

section MaximalSegmentWithLpTwo

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]

/-- **Maximal-length unit-sphere segment confinement**: if `V` is strictly convex and every closed
segment in the unit sphere of `U` has length at most `L > 0`, then any closed segment `[w₁, w₂]`
in the unit sphere of `WithLp 2 (U × V)` of length at least `L` has `w₁.snd = 0`. -/
theorem snd_eq_zero_of_segment_subset_unitSphere_withLpTwo_of_max_length
    {w₁ w₂ : WithLp 2 (U × V)} {L : ℝ} (hL : 0 < L)
    (hmax : ∀ u₁ u₂ : U, segment ℝ u₁ u₂ ⊆ sphere (0 : U) 1 → ‖u₁ - u₂‖ ≤ L)
    (hseg : segment ℝ w₁ w₂ ⊆ sphere (0 : WithLp 2 (U × V)) 1) (hlen : L ≤ ‖w₁ - w₂‖) :
    w₁.snd = 0 := by
  have hsnd_eq : w₁.snd = w₂.snd := snd_eq_of_segment_subset_sphere_withLpTwo hseg
  have hnorm_diff : ‖w₁ - w₂‖ = ‖w₁.fst - w₂.fst‖ := by
    rw [show w₁ - w₂ = WithLp.toLp 2 (w₁.fst - w₂.fst, 0) from
      withLp_ext rfl (by simp [hsnd_eq]), WithLp.norm_toLp_fst]
  have hfst_len : L ≤ ‖w₁.fst - w₂.fst‖ := hnorm_diff ▸ hlen
  have hw₁_norm : ‖w₁‖ = 1 := mem_sphere_zero_iff_norm.mp (hseg (left_mem_segment ℝ w₁ w₂))
  have hsq₁ : ‖w₁.fst‖ ^ 2 + ‖w₁.snd‖ ^ 2 = 1 := by
    simpa only [hw₁_norm, one_pow] using (WithLp.prod_norm_sq_eq_of_L2 w₁).symm
  have hr_pos : 0 < ‖w₁.fst‖ := by
    by_contra hr_le
    have hr0 : ‖w₁.fst‖ = 0 := le_antisymm (not_lt.mp hr_le) (norm_nonneg _)
    have hr2 : ‖w₂.fst‖ = 0 :=
      (norm_fst_eq_of_segment_subset_sphere_withLpTwo hseg).symm.trans hr0
    rw [norm_eq_zero.mp hr0, norm_eq_zero.mp hr2, sub_self, norm_zero] at hfst_len; linarith
  have hseg_fst := segment_fst_subset_sphere_of_segment_subset_sphere_withLpTwo hseg
  have hseg_unit : segment ℝ (‖w₁.fst‖⁻¹ • w₁.fst) (‖w₁.fst‖⁻¹ • w₂.fst) ⊆ sphere (0 : U) 1 := by
    rintro u ⟨a, b, ha, hb, hab, rfl⟩
    have hmem := mem_sphere_zero_iff_norm.mp (hseg_fst ⟨a, b, ha, hb, hab, rfl⟩)
    rw [mem_sphere_zero_iff_norm, show a • ‖w₁.fst‖⁻¹ • w₁.fst + b • ‖w₁.fst‖⁻¹ • w₂.fst =
      ‖w₁.fst‖⁻¹ • (a • w₁.fst + b • w₂.fst) by
        rw [smul_add, smul_comm a ‖w₁.fst‖⁻¹, smul_comm b ‖w₁.fst‖⁻¹],
      norm_smul_of_nonneg (by positivity), hmem, inv_mul_cancel₀ hr_pos.ne']
  have hscaled_le : ‖‖w₁.fst‖⁻¹ • w₁.fst - ‖w₁.fst‖⁻¹ • w₂.fst‖ ≤ L := hmax _ _ hseg_unit
  rw [← smul_sub, norm_smul_of_nonneg (by positivity)] at hscaled_le
  have hmul_le : ‖w₁.fst - w₂.fst‖ ≤ ‖w₁.fst‖ * L := by
    simpa only [mul_inv_cancel_left₀ hr_pos.ne'] using
      mul_le_mul_of_nonneg_left hscaled_le hr_pos.le
  have hr_ge_one : 1 ≤ ‖w₁.fst‖ := by nlinarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))

/-- Under the hypotheses of `snd_eq_zero_of_segment_subset_unitSphere_withLpTwo_of_max_length`,
every point of the maximal-length unit-sphere segment `[w₁, w₂]` lies in `U × {0}` (`z.snd = 0`).
-/
theorem snd_eq_zero_of_mem_segment_subset_unitSphere_withLpTwo_of_max_length
    {w₁ w₂ z : WithLp 2 (U × V)} {L : ℝ} (hL : 0 < L)
    (hmax : ∀ u₁ u₂ : U, segment ℝ u₁ u₂ ⊆ sphere (0 : U) 1 → ‖u₁ - u₂‖ ≤ L)
    (hseg : segment ℝ w₁ w₂ ⊆ sphere (0 : WithLp 2 (U × V)) 1) (hlen : L ≤ ‖w₁ - w₂‖)
    (hz : z ∈ segment ℝ w₁ w₂) : z.snd = 0 :=
  snd_eq_zero_of_mem_segment_subset_sphere_withLpTwo_left hseg
    (snd_eq_zero_of_segment_subset_unitSphere_withLpTwo_of_max_length hL hmax hseg hlen) hz

/-- In `WithLp 2 (U × V)` with `V` strictly convex, a vector `w` is not an endpoint of any
non-degenerate segment in `Metric.sphere 0 ‖w‖` if and only if `w.fst` has the same property in
`U`. -/
theorem forall_segment_subset_sphere_eq_withLpTwo_iff (w : WithLp 2 (U × V)) :
    (∀ z : WithLp 2 (U × V), segment ℝ z w ⊆ sphere (0 : WithLp 2 (U × V)) ‖w‖ → z = w) ↔
      ∀ u : U, segment ℝ u w.fst ⊆ sphere (0 : U) ‖w.fst‖ → u = w.fst := by
  constructor
  · intro h u hseg
    obtain ⟨hu, _, hmid⟩ := segment_subset_sphere_zero_iff_midpoint.mp hseg
    let z : WithLp 2 (U × V) := WithLp.toLp 2 (u, w.snd)
    have hz_norm : ‖z‖ = ‖w‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, hu]
    have hz_mid : ‖(1 / 2 : ℝ) • (z + w)‖ = ‖w‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        have hsnd_mid : (1 / 2 : ℝ) • (w.snd + w.snd) = w.snd := by
          rw [← two_smul ℝ w.snd, smul_smul]; norm_num
        simp only [z, WithLp.smul_fst, WithLp.smul_snd, WithLp.add_fst, WithLp.add_snd,
          WithLp.toLp_fst, WithLp.toLp_snd, hmid, hsnd_mid]
    exact congrArg WithLp.fst
      (h z (segment_subset_sphere_zero_iff_midpoint.mpr ⟨hz_norm, rfl, hz_mid⟩))
  · intro h z hseg
    have hsnd : z.snd = w.snd := snd_eq_of_segment_subset_sphere_withLpTwo hseg
    have hseg_fst : segment ℝ z.fst w.fst ⊆ sphere (0 : U) ‖w.fst‖ :=
      norm_fst_eq_of_segment_subset_sphere_withLpTwo hseg ▸
        segment_fst_subset_sphere_of_segment_subset_sphere_withLpTwo hseg
    exact withLp_ext (h z.fst hseg_fst) hsnd

end MaximalSegmentWithLpTwo

end WithLpTwo

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: distinct vectors in `WithLp 2 (ℝ × ℝ)` satisfying `IsSameDirection`. -/
theorem exists_ne_isSameDirection :
    ∃ u v : WithLp 2 (ℝ × ℝ), u ≠ v ∧ IsSameDirection u v :=
  ⟨WithLp.toLp 2 (1, 0), (2 : ℝ) • WithLp.toLp 2 (1, 0),
    fun h ↦ by have := congrArg WithLp.fst h; norm_num at this,
    isSameDirection_smul_right_of_nonneg _ (by norm_num)⟩

/-- Non-tautology witness: orthogonal basis vectors in `WithLp 2 (ℝ × ℝ)` failing
`IsSameDirection`. -/
theorem exists_ne_not_isSameDirection :
    ∃ u v : WithLp 2 (ℝ × ℝ), u ≠ v ∧ ¬ IsSameDirection u v := by
  refine ⟨WithLp.toLp 2 (1, 0), WithLp.toLp 2 (0, 1),
    fun h ↦ by have := congrArg WithLp.fst h; norm_num at this, ?_⟩
  rw [isSameDirection_withLpTwo_iff]; rintro ⟨_, _, hprop⟩; norm_num at hprop

/-- Positive witness in `WithLp ∞ (ℝ × ℝ)`: the corner `(1, 1)` of the unit square is a rotund
point. -/
theorem isRotundPoint_toLp_top_one_one :
    IsRotundPoint (WithLp.toLp ⊤ ((1 : ℝ), (1 : ℝ))) := by
  rw [isRotundPoint_iff_forall_midpoint_eq]
  refine ⟨fun h ↦ by simpa using congrArg WithLp.fst h, fun y z hy hz hmid ↦ ?_⟩
  have h1 : ‖WithLp.toLp ⊤ ((1 : ℝ), (1 : ℝ))‖ = 1 := by rw [WithLp.prod_norm_eq_sup]; norm_num
  rw [h1, WithLp.prod_norm_eq_sup] at hy hz
  have hf : y.fst + z.fst = 2 := by
    have := congrArg WithLp.fst hmid
    simpa only [WithLp.smul_fst, WithLp.add_fst, WithLp.toLp_fst, smul_eq_mul, mul_one] using
      this.symm
  have hs : y.snd + z.snd = 2 := by
    have := congrArg WithLp.snd hmid
    simpa only [WithLp.smul_snd, WithLp.add_snd, WithLp.toLp_snd, smul_eq_mul, mul_one] using
      this.symm
  exact withLp_ext
    (by linarith [(abs_le.mp ((le_max_left _ _).trans hy)).2,
      (abs_le.mp ((le_max_left _ _).trans hz)).2])
    (by linarith [(abs_le.mp ((le_max_right _ _).trans hy)).2,
      (abs_le.mp ((le_max_right _ _).trans hz)).2])

/-- Negative witness in `WithLp ∞ (ℝ × ℝ)`: the edge midpoint `(1, 0)` of the unit square is not
a rotund point. -/
theorem not_isRotundPoint_toLp_top_one_zero :
    ¬ IsRotundPoint (WithLp.toLp ⊤ ((1 : ℝ), (0 : ℝ))) := by
  rw [isRotundPoint_iff_forall_midpoint_eq]
  rintro ⟨_, hmid⟩
  have heq := hmid (y := WithLp.toLp ⊤ ((1 : ℝ), (1 : ℝ)))
    (z := WithLp.toLp ⊤ ((1 : ℝ), (-1 : ℝ)))
    (by rw [WithLp.prod_norm_eq_sup, WithLp.prod_norm_eq_sup]; norm_num)
    (by rw [WithLp.prod_norm_eq_sup, WithLp.prod_norm_eq_sup]; norm_num)
    (withLp_ext (by norm_num) (by norm_num))
  have hs := congrArg WithLp.snd heq; norm_num at hs

/-- **Sharpness counterexample in `WithLp ∞ (ℝ × ℝ)`**: pointwise rotundity `IsRotundPoint u`
together with triangle equality `IsSameDirection u v` does not imply `SameRay ℝ u v`. -/
theorem exists_isRotundPoint_and_isSameDirection_not_sameRay :
    ∃ u v : WithLp ⊤ (ℝ × ℝ), IsRotundPoint u ∧ IsSameDirection u v ∧ ¬ SameRay ℝ u v := by
  refine ⟨WithLp.toLp ⊤ (1, 1), WithLp.toLp ⊤ (1, 0), isRotundPoint_toLp_top_one_one, ?_, ?_⟩
  · rw [isSameDirection_iff, WithLp.prod_norm_eq_sup, WithLp.prod_norm_eq_sup,
      WithLp.prod_norm_eq_sup]; norm_num
  · rintro (hu | hv | ⟨r, s, hr, _, hEq⟩)
    · have := congrArg WithLp.fst hu; norm_num at this
    · have := congrArg WithLp.fst hv; norm_num at this
    · have hsnd := congrArg WithLp.snd hEq
      simp only [WithLp.smul_snd, WithLp.toLp_snd, smul_eq_mul, mul_one, mul_zero] at hsnd
      linarith

/-- Positive witness on `WithLp 2 (WithLp ∞ (ℝ × ℝ) × ℝ)`: `((1, 1), 1)` is a rotund point since
`(1, 1)` is rotund in `WithLp ∞ (ℝ × ℝ)`. -/
theorem isRotundPoint_withLpTwo_top_one_one :
    IsRotundPoint (WithLp.toLp 2 (WithLp.toLp ⊤ ((1 : ℝ), (1 : ℝ)), (1 : ℝ))) :=
  (isRotundPoint_toLp_two_iff_of_strictConvexSpace _ _).mpr (Or.inr isRotundPoint_toLp_top_one_one)

/-- Positive witness on `WithLp 2 (WithLp ∞ (ℝ × ℝ) × ℝ)`: `(0, 1)` is a rotund point since its
first coordinate vanishes and its second coordinate is nonzero in the strictly convex factor `ℝ`.
-/
theorem isRotundPoint_withLpTwo_top_zero_one :
    IsRotundPoint (WithLp.toLp 2 ((0 : WithLp ⊤ (ℝ × ℝ)), (1 : ℝ))) :=
  (isRotundPoint_toLp_two_iff_of_strictConvexSpace _ _).mpr (Or.inl ⟨rfl, one_ne_zero⟩)

/-- Negative sharpness witness on `WithLp 2 (WithLp ∞ (ℝ × ℝ) × ℝ)`: `((1, 0), 1)` is not a rotund
point even though its second coordinate is nonzero in the strictly convex factor `ℝ`. -/
theorem not_isRotundPoint_withLpTwo_top_one_zero :
    ¬ IsRotundPoint (WithLp.toLp 2 (WithLp.toLp ⊤ ((1 : ℝ), (0 : ℝ)), (1 : ℝ))) := by
  rw [isRotundPoint_toLp_two_iff_of_strictConvexSpace]
  rintro (⟨h0, _⟩ | hrot)
  · have := congrArg WithLp.fst h0; norm_num at this
  · exact not_isRotundPoint_toLp_top_one_zero hrot

end Witnesses

end NormedSpace
