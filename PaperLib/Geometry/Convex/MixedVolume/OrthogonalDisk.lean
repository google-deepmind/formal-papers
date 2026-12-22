module

public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume
public import PaperLib.Geometry.Convex.MixedVolume.ZonalTransform

import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Orthogonal Unit Disks and Smooth Oblate-Ellipsoid Regularizations

This module develops the geometric and analytic infrastructure for orthogonal unit disks
$D_u = B \cap u^\perp$ and their smooth $C^2_+$ oblate-ellipsoid regularizations
$D_{u, \varepsilon}$ in `EuclideanSpace ℝ (Fin n)`:

- The orthogonal unit disk `ConvexBody.orthDisk`, with membership, scaling, negation,
  support-function formulas, $O(n)$-equivariance, and Hausdorff-metric Lipschitz continuity on
  the unit sphere.
- The smooth oblate-ellipsoid regularization `ConvexBody.orthEllipsoid` defined as the image of
  `ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin n))` under the self-adjoint linear operator
  `ConvexBody.orthEllipsoidCLM`, establishing its exact support function, `C²_+` regularity for
  `ε > 0`, exact tangential Hessian eigenvalues away from the poles `±u`, and Hausdorff
  convergence to `orthDisk u` as `ε → 0⁺`.
- Meridional orthonormal bases of `(ℝ ∙ v)ᗮ` away from `±u`, showing that in any meridional
  orthonormal basis the tangential Hessians of `orthEllipsoid ε u`, `Convex.zonalHomogExt g u`,
  and `Convex.zonalHomogExt (Convex.zonalTransform k f) u` take the exact diagonal forms
  `(1 + ε²) • Matrix.zonalEllipsoidDMat`, `Matrix.zonalFMat`, and `Matrix.zonalGMat`.
- Concrete `[Nontrivial]` witnesses in `EuclideanSpace ℝ (Fin 2)` evaluating the support function
  of an orthogonal disk and separating smooth ellipsoids (`IsC2Plus`) from flat disks
  (`¬ IsC2Plus`).

## Main declarations

- `ConvexBody.orthDisk`, `ConvexBody.orthDisk_def`, `ConvexBody.coe_orthDisk`,
  `ConvexBody.mem_orthDisk`, `ConvexBody.orthDisk_zero`, `ConvexBody.orthDisk_neg`,
  `ConvexBody.orthDisk_smul_of_ne_zero`, `ConvexBody.orthDisk_le_closedUnitBall`: orthogonal unit
  disk $D_u = B \cap u^\perp$ and basic algebraic/order API.
- `ConvexBody.innerSupportFun_orthDisk`, `ConvexBody.innerSupportFun_orthDisk_eq_sqrt`,
  `ConvexBody.orthDisk_map_linearIsometryEquiv`, `ConvexBody.dist_orthDisk_le`,
  `ConvexBody.continuous_orthDisk_sphere`: exact support function, $O(n)$-equivariance, and
  spherical Hausdorff continuity of `orthDisk`.
- `ConvexBody.orthEllipsoidCLM`, `ConvexBody.orthEllipsoid`, `ConvexBody.orthEllipsoid_zero`,
  `ConvexBody.innerSupportFun_orthEllipsoid`, `ConvexBody.innerSupportFun_orthEllipsoid_eq_sqrt`,
  `ConvexBody.isC2Plus_orthEllipsoid`, `ConvexBody.dist_orthEllipsoid_orthDisk_le`,
  `ConvexBody.tendsto_orthEllipsoid_nhdsGT`: smooth $C^2_+$ oblate-ellipsoid regularization and
  Hausdorff convergence to `orthDisk u`.
- `ConvexBody.exists_meridional_orthonormalBasis`,
  `ConvexBody.toMatrix_tangentialHessian_orthEllipsoid`,
  `ConvexBody.toMatrix_tangentialHessian_zonalHomogExt`,
  `ConvexBody.toMatrix_tangentialHessian_zonalTransform`: meridional orthonormal basis of
  `(ℝ ∙ v)ᗮ` and exact diagonal matrix representations of zonal tangential Hessians.
- `ConvexBody.innerSupportFun_orthDisk_fin_two_e0`,
  `ConvexBody.innerSupportFun_orthDisk_fin_two_e1`,
  `ConvexBody.isC2Plus_orthEllipsoid_fin_two_witness`,
  `ConvexBody.not_isC2Plus_orthDisk_fin_two_witness`: planar nontrivial witnesses.
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped ContDiff Gradient Matrix RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: Orthogonal unit disk `D_u = B ∩ u^\perp` -/

section OrthDisk

/-- The orthogonal unit disk $D_u = \{x \in \mathbb{R}^n \mid \|x\| \le 1,\; \langle u, x \rangle
= 0\}$ perpendicular to `u`, bundled as a convex body in `EuclideanSpace ℝ (Fin n)`. When `u = 0`,
this reduces to `ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin n))`. -/
def orthDisk {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1 ∧ ⟪u, x⟫ = 0}
  convex' := fun x hx y hy a b ha hb hab ↦ by
    refine ⟨?_, ?_⟩
    · calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
          (mul_le_mul_of_nonneg_left hy.1 hb)
        _ = 1 := by linarith
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.2, hy.2]
      ring
  isCompact' := by
    have hEq : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1 ∧ ⟪u, x⟫ = 0} =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {x | ⟪u, x⟫ = 0} := by
      ext x; simp [Metric.mem_closedBall, dist_zero_right]
    rw [hEq]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  nonempty' := ⟨0, by simp⟩

/-- Definitional unfolding of `ConvexBody.orthDisk`. -/
theorem orthDisk_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (orthDisk u : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1 ∧ ⟪u, x⟫ = 0} := (rfl)

@[simp, grind =]
theorem coe_orthDisk {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (orthDisk u : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1 ∧ ⟪u, x⟫ = 0} := (rfl)

@[simp, grind =]
theorem mem_orthDisk {n : ℕ} {u x : EuclideanSpace ℝ (Fin n)} :
    x ∈ orthDisk u ↔ ‖x‖ ≤ 1 ∧ ⟪u, x⟫ = 0 := Iff.rfl

theorem zero_mem_orthDisk {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ orthDisk u := by
  simp

@[simp, grind =]
theorem orthDisk_zero (n : ℕ) :
    orthDisk (0 : EuclideanSpace ℝ (Fin n)) = closedUnitBall (EuclideanSpace ℝ (Fin n)) := by
  ext x; simp

@[simp, grind =]
theorem orthDisk_neg {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    orthDisk (-u) = orthDisk u := by
  ext x; simp

/-- Scaling the normal direction by a nonzero real scalar leaves `orthDisk u` unchanged. -/
theorem orthDisk_smul_of_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (u : EuclideanSpace ℝ (Fin n)) : orthDisk (c • u) = orthDisk u := by
  ext x; simp [real_inner_smul_left, hc]

/-- Every orthogonal unit disk is contained in
`ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin n))`. -/
theorem orthDisk_le_closedUnitBall {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    orthDisk u ≤ closedUnitBall (EuclideanSpace ℝ (Fin n)) :=
  fun _ hx ↦ mem_closedUnitBall.mpr hx.1

private lemma norm_sub_inner_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (v : E) :
    ‖v - ⟪u, v⟫ • u‖ ^ 2 = ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm v u]
  ring

/-- Exact inner support function of the orthogonal unit disk `orthDisk u` for a unit vector `u`:
`h_{D_u}(v) = ‖v - ⟪u, v⟫ • u‖`. -/
theorem innerSupportFun_orthDisk {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    (orthDisk u).innerSupportFun v = ‖v - ⟪u, v⟫ • u‖ := by
  set w : EuclideanSpace ℝ (Fin n) := v - ⟪u, v⟫ • u
  have huw : ⟪u, w⟫ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  refine le_antisymm ((orthDisk u).innerSupportFun_le_iff.mpr fun x hx ↦ ?_) ?_
  · have hxv : ⟪x, v⟫ = ⟪x, w⟫ := by
      have hxu : ⟪x, u⟫ = 0 := by rw [real_inner_comm u x]; exact hx.2
      simp only [w, inner_sub_right, real_inner_smul_right, hxu]
      ring
    rw [hxv]
    calc ⟪x, w⟫ ≤ |⟪x, w⟫| := le_abs_self _
      _ ≤ ‖x‖ * ‖w‖ := abs_real_inner_le_norm x w
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hx.1 (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  · by_cases hw : w = 0
    · rw [hw, norm_zero]
      simpa using (orthDisk u).inner_le_innerSupportFun v (zero_mem_orthDisk u)
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      set x : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
      have hx_mem : x ∈ orthDisk u := by
        refine ⟨?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
            inv_mul_cancel₀ hw_pos.ne']
        · rw [real_inner_smul_right, huw, mul_zero]
      have hxv : ⟪x, v⟫ = ‖w‖ := by
        have hdecomp : v = w + ⟪u, v⟫ • u := by simp [w]
        have hxu : ⟪x, u⟫ = 0 := by rw [real_inner_comm u x]; exact hx_mem.2
        rw [hdecomp, inner_add_right, real_inner_smul_right, hxu, mul_zero, add_zero,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hw_pos.ne']
      rw [← hxv]
      exact (orthDisk u).inner_le_innerSupportFun v hx_mem

/-- Square-root form of the support function of `orthDisk u` for a unit vector `u`:
`h_{D_u}(v) = √(‖v‖² - ⟪u, v⟫²)`. -/
theorem innerSupportFun_orthDisk_eq_sqrt {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    (orthDisk u).innerSupportFun v = Real.sqrt (‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by
  rw [innerSupportFun_orthDisk hu v, ← norm_sub_inner_smul_sq hu v, Real.sqrt_sq (norm_nonneg _)]

/-- Orthogonal equivariance of `orthDisk`: any linear isometry equivalence `Q` sends `orthDisk u`
to `orthDisk (Q u)`. -/
@[simp, grind =]
theorem orthDisk_map_linearIsometryEquiv {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) :
    (orthDisk u).map Q.toContinuousLinearMap = orthDisk (Q u) := by
  refine ConvexBody.ext ?_
  ext y
  simp only [coe_map, coe_orthDisk, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hy1, hy2⟩ ↦ ⟨Q.symm y, ⟨?_, ?_⟩, Q.apply_symm_apply y⟩⟩
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨by simpa using hx1, by simpa [Q.inner_map_map] using hx2⟩
  · simpa using hy1
  · rw [← Q.inner_map_map u (Q.symm y), Q.apply_symm_apply]; exact hy2

/-- Hausdorff-metric Lipschitz bound for `orthDisk` on the unit sphere:
`dist (orthDisk u₁) (orthDisk u₂) ≤ 2 * ‖u₁ - u₂‖`. -/
theorem dist_orthDisk_le {n : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin n)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    dist (orthDisk u₁) (orthDisk u₂) ≤ 2 * ‖u₁ - u₂‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  let v : E := (InnerProductSpace.toDual ℝ E).symm f
  have hv_norm : ‖v‖ ≤ 1 := by
    have hfv : ‖v‖ = ‖f‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map f
    rw [hfv]; exact mem_closedBall_zero_iff.mp hf
  have hfeq : f = InnerProductSpace.toDual ℝ E v :=
    ((InnerProductSpace.toDual ℝ E).apply_symm_apply f).symm
  dsimp only
  rw [hfeq, ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual,
    innerSupportFun_orthDisk hu₁ v, innerSupportFun_orthDisk hu₂ v]
  have hsub : (v - ⟪u₁, v⟫ • u₁) - (v - ⟪u₂, v⟫ • u₂) =
      ⟪u₂ - u₁, v⟫ • u₂ + ⟪u₁, v⟫ • (u₂ - u₁) := by
    rw [inner_sub_left]; module
  calc |‖v - ⟪u₁, v⟫ • u₁‖ - ‖v - ⟪u₂, v⟫ • u₂‖|
      ≤ ‖(v - ⟪u₁, v⟫ • u₁) - (v - ⟪u₂, v⟫ • u₂)‖ := abs_norm_sub_norm_le _ _
    _ = ‖⟪u₂ - u₁, v⟫ • u₂ + ⟪u₁, v⟫ • (u₂ - u₁)‖ := by rw [hsub]
    _ ≤ ‖⟪u₂ - u₁, v⟫ • u₂‖ + ‖⟪u₁, v⟫ • (u₂ - u₁)‖ := norm_add_le _ _
    _ = |⟪u₂ - u₁, v⟫| * 1 + |⟪u₁, v⟫| * ‖u₂ - u₁‖ := by
      rw [norm_smul, norm_smul, hu₂, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (‖u₂ - u₁‖ * ‖v‖) * 1 + (1 * ‖v‖) * ‖u₂ - u₁‖ := by
      refine add_le_add (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) zero_le_one)
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      simpa [hu₁] using abs_real_inner_le_norm u₁ v
    _ = 2 * ‖u₁ - u₂‖ * ‖v‖ := by rw [norm_sub_rev]; ring
    _ ≤ 2 * ‖u₁ - u₂‖ * 1 :=
      mul_le_mul_of_nonneg_left hv_norm (by positivity)
    _ = 2 * ‖u₁ - u₂‖ := mul_one _

/-- The map `u ↦ orthDisk u` is Hausdorff-continuous on the Euclidean unit sphere. -/
@[continuity, fun_prop]
theorem continuous_orthDisk_sphere {n : ℕ} :
    Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      orthDisk (u : EuclideanSpace ℝ (Fin n)) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / 2, half_pos hε, fun v hvu ↦ ?_⟩
  have hle := dist_orthDisk_le (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere u)
  have hdist : ‖(v : EuclideanSpace ℝ (Fin n)) - (u : EuclideanSpace ℝ (Fin n))‖ < ε / 2 := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hvu
  linarith

end OrthDisk

/-! ### Section 2: Smooth oblate-ellipsoid regularization `orthEllipsoid` -/

section OrthEllipsoid

/-- The self-adjoint continuous linear operator
`x ↦ √(1 + ε²) • (x - ⟪u, x⟫ • u) + ε • ⟪u, x⟫ • u` on `EuclideanSpace ℝ (Fin n)` whose image of
`closedUnitBall (EuclideanSpace ℝ (Fin n))` is the smooth oblate ellipsoid `orthEllipsoid ε u`. -/
def orthEllipsoidCLM {n : ℕ} (ε : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Real.sqrt (1 + ε ^ 2) •
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - (innerSL ℝ u).smulRight u) +
    ε • (innerSL ℝ u).smulRight u

/-- Definitional unfolding of `ConvexBody.orthEllipsoidCLM`. -/
theorem orthEllipsoidCLM_def {n : ℕ} (ε : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    orthEllipsoidCLM ε u =
      Real.sqrt (1 + ε ^ 2) •
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - (innerSL ℝ u).smulRight u) +
        ε • (innerSL ℝ u).smulRight u := (rfl)

@[simp, grind =]
theorem orthEllipsoidCLM_apply {n : ℕ} (ε : ℝ) (u x : EuclideanSpace ℝ (Fin n)) :
    orthEllipsoidCLM ε u x =
      Real.sqrt (1 + ε ^ 2) • (x - ⟪u, x⟫ • u) + ε • ⟪u, x⟫ • u := by
  simp [orthEllipsoidCLM_def]

/-- `orthEllipsoidCLM ε u` is self-adjoint for all `ε` and `u`. -/
theorem inner_orthEllipsoidCLM_left {n : ℕ} (ε : ℝ) (u x y : EuclideanSpace ℝ (Fin n)) :
    ⟪orthEllipsoidCLM ε u x, y⟫ = ⟪x, orthEllipsoidCLM ε u y⟫ := by
  simp only [orthEllipsoidCLM_apply, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm x u,
    real_inner_comm y u]
  ring

/-- For a unit vector `u`, applying `orthEllipsoidCLM ε u` twice gives
`(1 + ε²) • x - ⟪u, x⟫ • u`. -/
theorem orthEllipsoidCLM_comp_self {n : ℕ} (ε : ℝ) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    orthEllipsoidCLM ε u (orthEllipsoidCLM ε u x) = (1 + ε ^ 2) • x - ⟪u, x⟫ • u := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have h1 : ⟪u, orthEllipsoidCLM ε u x⟫ = ε * ⟪u, x⟫ := by
    simp only [orthEllipsoidCLM_apply, inner_add_right, inner_sub_right, real_inner_smul_right,
      huu]
    ring
  have hsq : Real.sqrt (1 + ε ^ 2) * Real.sqrt (1 + ε ^ 2) = 1 + ε ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  rw [orthEllipsoidCLM_apply, h1, orthEllipsoidCLM_apply]
  have hstep : Real.sqrt (1 + ε ^ 2) •
      (Real.sqrt (1 + ε ^ 2) • (x - ⟪u, x⟫ • u) + ε • ⟪u, x⟫ • u - (ε * ⟪u, x⟫) • u) =
      (1 + ε ^ 2) • (x - ⟪u, x⟫ • u) := by
    rw [show Real.sqrt (1 + ε ^ 2) • (x - ⟪u, x⟫ • u) + ε • ⟪u, x⟫ • u - (ε * ⟪u, x⟫) • u =
        Real.sqrt (1 + ε ^ 2) • (x - ⟪u, x⟫ • u) by module,
      smul_smul, hsq]
  rw [hstep]
  module

/-- Exact squared norm of `orthEllipsoidCLM ε u x` for a unit vector `u`. -/
theorem norm_orthEllipsoidCLM_sq {n : ℕ} (ε : ℝ) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖orthEllipsoidCLM ε u x‖ ^ 2 = ‖x - ⟪u, x⟫ • u‖ ^ 2 + ε ^ 2 * ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_orthEllipsoidCLM_left, orthEllipsoidCLM_comp_self ε hu,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_sub_inner_smul_sq hu x, real_inner_comm u x]
  ring

/-- For a unit vector `u` and nonzero `ε`, `orthEllipsoidCLM ε u` is injective (`A x ≠ 0` for
`x ≠ 0`). -/
theorem orthEllipsoidCLM_ne_zero {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    orthEllipsoidCLM ε u x ≠ 0 := by
  intro h0
  have hsq := norm_orthEllipsoidCLM_sq ε hu x
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos : 0 < ε ^ 2 * ‖x‖ ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hε) (sq_pos_of_pos (norm_pos_iff.mpr hx))
  linarith [sq_nonneg ‖x - ⟪u, x⟫ • u‖]

/-- The smooth oblate-ellipsoid regularization $D_{u, \varepsilon}$ of the orthogonal unit disk
`orthDisk u`, defined as the image of `closedUnitBall (EuclideanSpace ℝ (Fin n))` under
`orthEllipsoidCLM ε u`. -/
def orthEllipsoid {n : ℕ} (ε : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  (closedUnitBall (EuclideanSpace ℝ (Fin n))).map (orthEllipsoidCLM ε u)

/-- Definitional unfolding of `ConvexBody.orthEllipsoid`. -/
theorem orthEllipsoid_def {n : ℕ} (ε : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    orthEllipsoid ε u =
      (closedUnitBall (EuclideanSpace ℝ (Fin n))).map (orthEllipsoidCLM ε u) := (rfl)

/-- Exact inner support function of `orthEllipsoid ε u`:
`h_{D_{u,ε}}(v) = ‖orthEllipsoidCLM ε u v‖`. -/
@[simp, grind =]
theorem innerSupportFun_orthEllipsoid {n : ℕ} (ε : ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    (orthEllipsoid ε u).innerSupportFun v = ‖orthEllipsoidCLM ε u v‖ := by
  rw [orthEllipsoid_def, innerSupportFun_eq_supportFun_toDual, supportFun_map]
  have hcomp : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).comp
      (orthEllipsoidCLM ε u) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (orthEllipsoidCLM ε u v) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    exact (inner_orthEllipsoidCLM_left ε u v x).symm
  rw [hcomp, ← innerSupportFun_eq_supportFun_toDual, innerSupportFun_closedUnitBall]

/-- Square-root formula for the support function of `orthEllipsoid ε u` for a unit vector `u`:
`h_{D_{u,ε}}(v) = √(‖v‖² - ⟪u, v⟫² + ε² ‖v‖²)`. -/
theorem innerSupportFun_orthEllipsoid_eq_sqrt {n : ℕ} (ε : ℝ)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (v : EuclideanSpace ℝ (Fin n)) :
    (orthEllipsoid ε u).innerSupportFun v =
      Real.sqrt (‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 + ε ^ 2 * ‖v‖ ^ 2) := by
  rw [innerSupportFun_orthEllipsoid, ← Real.sqrt_sq (norm_nonneg _),
    norm_orthEllipsoidCLM_sq ε hu v, norm_sub_inner_smul_sq hu v]

/-- For a unit vector `u`, the support function of `orthEllipsoid ε u` agrees everywhere with the
homogeneous zonal extension of `s ↦ √(1 + ε² - s²)`. -/
theorem innerSupportFun_orthEllipsoid_eq_zonalHomogExt {n : ℕ} (ε : ℝ)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (v : EuclideanSpace ℝ (Fin n)) :
    (orthEllipsoid ε u).innerSupportFun v =
      Convex.zonalHomogExt (fun s : ℝ ↦ Real.sqrt (1 + ε ^ 2 - s ^ 2)) u v := by
  by_cases hv : v = 0
  · subst hv; simp [Convex.zonalHomogExt_zero_right]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    calc (orthEllipsoid ε u).innerSupportFun v
        = Real.sqrt (‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 + ε ^ 2 * ‖v‖ ^ 2) :=
          innerSupportFun_orthEllipsoid_eq_sqrt ε hu v
      _ = Real.sqrt (‖v‖ ^ 2 * (1 + ε ^ 2 - (⟪u, v⟫ / ‖v‖) ^ 2)) := by
          congr 1; field_simp [hv_pos.ne']; ring
      _ = Real.sqrt (‖v‖ ^ 2) * Real.sqrt (1 + ε ^ 2 - (⟪u, v⟫ / ‖v‖) ^ 2) :=
          Real.sqrt_mul (sq_nonneg ‖v‖) _
      _ = Convex.zonalHomogExt (fun s : ℝ ↦ Real.sqrt (1 + ε ^ 2 - s ^ 2)) u v := by
          rw [Real.sqrt_sq hv_pos.le, Convex.zonalHomogExt_def]

/-- At `ε = 0` and unit `u`, `orthEllipsoid 0 u` coincides with `orthDisk u`. -/
theorem orthEllipsoid_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    orthEllipsoid 0 u = orthDisk u := by
  rw [eq_iff_innerSupportFun_eq]
  ext v
  rw [innerSupportFun_orthEllipsoid_eq_sqrt 0 hu v, innerSupportFun_orthDisk_eq_sqrt hu v]
  simp

/-- Hausdorff distance bound between `orthEllipsoid ε u` and `orthDisk u` for `0 ≤ ε` and `‖u‖ = 1`.
-/
theorem dist_orthEllipsoid_orthDisk_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    dist (orthEllipsoid ε u) (orthDisk u) ≤ ε := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  let v : E := (InnerProductSpace.toDual ℝ E).symm f
  have hv_norm : ‖v‖ ≤ 1 := by
    have hfv : ‖v‖ = ‖f‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map f
    rw [hfv]; exact mem_closedBall_zero_iff.mp hf
  have hfeq : f = InnerProductSpace.toDual ℝ E v :=
    ((InnerProductSpace.toDual ℝ E).apply_symm_apply f).symm
  dsimp only
  rw [hfeq, ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual,
    innerSupportFun_orthEllipsoid, ← Real.sqrt_sq (norm_nonneg (orthEllipsoidCLM ε u v)),
    norm_orthEllipsoidCLM_sq ε hu v, innerSupportFun_orthDisk hu v]
  set a : ℝ := ‖v - ⟪u, v⟫ • u‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hlo : a ≤ Real.sqrt (a ^ 2 + ε ^ 2 * ‖v‖ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq ha0]
    exact Real.sqrt_le_sqrt (by linarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖v‖)])
  have hhi : Real.sqrt (a ^ 2 + ε ^ 2 * ‖v‖ ^ 2) ≤ a + ε * ‖v‖ := by
    rw [← Real.sqrt_sq (add_nonneg ha0 (mul_nonneg hε (norm_nonneg v)))]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg ha0 (mul_nonneg hε (norm_nonneg v))])
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  calc Real.sqrt (a ^ 2 + ε ^ 2 * ‖v‖ ^ 2) - a ≤ ε * ‖v‖ := by linarith
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hv_norm hε
    _ = ε := mul_one _

/-- As `ε → 0⁺`, `orthEllipsoid ε u` converges to `orthDisk u` in the Hausdorff metric. -/
theorem tendsto_orthEllipsoid_nhdsGT {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    Tendsto (fun ε : ℝ ↦ orthEllipsoid ε u) (𝓝[>] 0) (𝓝 (orthDisk u)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  exact (dist_orthEllipsoid_orthDisk_le hε.1.le hu).trans_lt hε.2

private lemma hasFDerivAt_norm_comp_selfAdj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : E →L[ℝ] E) (hA_sym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    {x : E} (hAx : A x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖A y‖) (‖A x‖⁻¹ • innerSL ℝ (A (A x))) x := by
  have hpos : 0 < ‖A x‖ := norm_pos_iff.mpr hAx
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖) (‖A x‖⁻¹ • innerSL ℝ (A x)) (A x) := by
    have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt (A x)
      (hasStrictFDerivAt_norm_sq (A x)).hasFDerivAt
    change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ (A x) at hcomp
    rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ from
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le] at hcomp
    convert hcomp using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hpos.ne']
  have hcompA := hnorm.comp x A.hasFDerivAt
  change HasFDerivAt (fun y : E ↦ ‖A y‖) _ x at hcompA
  convert hcompA using 1
  ext v
  change ‖A x‖⁻¹ * ⟪A (A x), v⟫ = ‖A x‖⁻¹ * ⟪A x, A v⟫
  rw [hA_sym]

private lemma gradient_norm_comp_selfAdj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E)
    (hA_sym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {x : E} (hAx : A x ≠ 0) :
    gradient (fun y : E ↦ ‖A y‖) x = ‖A x‖⁻¹ • A (A x) := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  convert hasFDerivAt_norm_comp_selfAdj A hA_sym hAx using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

private lemma fderiv_gradient_norm_comp_selfAdj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E)
    (hA_sym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hA_inj : ∀ y : E, y ≠ 0 → A y ≠ 0)
    {x : E} (hx : x ≠ 0) :
    fderiv ℝ (gradient (fun y : E ↦ ‖A y‖)) x =
      ‖A x‖⁻¹ • (A.comp A) -
        (‖A x‖ ^ 3)⁻¹ • (innerSL ℝ (A (A x))).smulRight (A (A x)) := by
  have hAx : A x ≠ 0 := hA_inj x hx
  have hpos : 0 < ‖A x‖ := norm_pos_iff.mpr hAx
  have hev : gradient (fun y : E ↦ ‖A y‖) =ᶠ[𝓝 x] fun y : E ↦ ‖A y‖⁻¹ • A (A y) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy using
      gradient_norm_comp_selfAdj A hA_sym (hA_inj y hy)
  have hinv := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x
    (hasFDerivAt_norm_comp_selfAdj A hA_sym hAx)
  have hsm := hinv.smul (A.comp A).hasFDerivAt
  change HasFDerivAt (fun y : E ↦ ‖A y‖⁻¹ • A (A y)) _ x at hsm
  have hsm' : HasFDerivAt (fun y : E ↦ ‖A y‖⁻¹ • A (A y))
      (‖A x‖⁻¹ • (A.comp A) - (‖A x‖ ^ 3)⁻¹ • (innerSL ℝ (A (A x))).smulRight (A (A x))) x := by
    convert hsm using 1
    ext v
    change ‖A x‖⁻¹ • A (A v) - (‖A x‖ ^ 3)⁻¹ • ⟪A (A x), v⟫ • A (A x) =
      ‖A x‖⁻¹ • A (A v) + (-(‖A x‖ ^ 2)⁻¹ * (‖A x‖⁻¹ * ⟪A (A x), v⟫)) • A (A x)
    rw [sub_eq_add_neg, ← neg_smul, smul_smul]
    congr 2
    field_simp [hpos.ne']
  rw [hev.fderiv_eq, hsm'.fderiv]

/-- Closed-form Hessian of `(orthEllipsoid ε u).innerSupportFun` at any nonzero `x` when `ε ≠ 0`
and `‖u‖ = 1`. -/
theorem fderiv_gradient_orthEllipsoid {n : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (w : EuclideanSpace ℝ (Fin n)) :
    let A := orthEllipsoidCLM ε u
    fderiv ℝ (gradient (orthEllipsoid ε u).innerSupportFun) x w =
      ‖A x‖⁻¹ • A (A w) - ((‖A x‖ ^ 3)⁻¹ * ⟪A (A x), w⟫) • A (A x) := by
  intro A
  rw [show (orthEllipsoid ε u).innerSupportFun = fun y ↦ ‖A y‖ from
      funext (innerSupportFun_orthEllipsoid ε u),
    fderiv_gradient_norm_comp_selfAdj A (inner_orthEllipsoidCLM_left ε u)
      (fun _ hy ↦ orthEllipsoidCLM_ne_zero hε hu hy) hx]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

/-- For every `ε > 0` and unit vector `u`, the oblate ellipsoid `orthEllipsoid ε u` is `C²_+`. -/
theorem isC2Plus_orthEllipsoid {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    (orthEllipsoid ε u).IsC2Plus := by
  let E := EuclideanSpace ℝ (Fin n)
  let A : E →L[ℝ] E := orthEllipsoidCLM ε u
  have hfun : (orthEllipsoid ε u).innerSupportFun = fun y : E ↦ ‖A y‖ :=
    funext (innerSupportFun_orthEllipsoid ε u)
  rw [isC2Plus_iff]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    intro x hx
    exact ((contDiffAt_norm (n := 2) ℝ (orthEllipsoidCLM_ne_zero hε.ne' hu hx)).comp x
      A.contDiff.contDiffAt).contDiffWithinAt
  · intro v w hw
    have hv_ne : (v : E) ≠ 0 := fun h0 ↦ by
      have := norm_eq_of_mem_sphere v; rw [h0, norm_zero] at this; norm_num at this
    have hw_ne : (w : E) ≠ 0 := Subtype.coe_ne_coe.mpr hw
    have hAv_pos : 0 < ‖A (v : E)‖ :=
      norm_pos_iff.mpr (orthEllipsoidCLM_ne_zero hε.ne' hu hv_ne)
    have hvw : ⟪(v : E), (w : E)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
    rw [fderiv_gradient_orthEllipsoid hε.ne' hu hv_ne (w : E)]
    change 0 < ⟪‖A (v : E)‖⁻¹ • A (A (w : E)) -
        ((‖A (v : E)‖ ^ 3)⁻¹ * ⟪A (A (v : E)), (w : E)⟫) • A (A (v : E)), (w : E)⟫
    have hAw : ⟪A (A (w : E)), (w : E)⟫ = ‖A (w : E)‖ ^ 2 := by
      rw [inner_orthEllipsoidCLM_left, real_inner_self_eq_norm_sq]
    have hAvw : ⟪A (A (v : E)), (w : E)⟫ = ⟪A (v : E), A (w : E)⟫ :=
      inner_orthEllipsoidCLM_left ε u (A (v : E)) (w : E)
    have hquad : ⟪‖A (v : E)‖⁻¹ • A (A (w : E)) -
          ((‖A (v : E)‖ ^ 3)⁻¹ * ⟪A (A (v : E)), (w : E)⟫) • A (A (v : E)), (w : E)⟫ =
        (‖A (v : E)‖ ^ 3)⁻¹ * (‖A (v : E)‖ ^ 2 * ‖A (w : E)‖ ^ 2 - ⟪A (v : E), A (w : E)⟫ ^ 2) := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hAw, hAvw]
      field_simp [hAv_pos.ne']
    rw [hquad]
    refine mul_pos (inv_pos.mpr (pow_pos hAv_pos 3)) ?_
    let z : E := ‖A (v : E)‖ ^ 2 • (w : E) - ⟪A (v : E), A (w : E)⟫ • (v : E)
    have hz_ne : z ≠ 0 := fun hz0 ↦ by
      have hzw : ⟪z, (w : E)⟫ = 0 := by rw [hz0, inner_zero_left]
      have hzw' : ⟪z, (w : E)⟫ = ‖A (v : E)‖ ^ 2 * ‖(w : E)‖ ^ 2 := by
        simp only [z, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hvw,
          mul_zero, sub_zero]
      have hpos : 0 < ‖A (v : E)‖ ^ 2 * ‖(w : E)‖ ^ 2 :=
        mul_pos (pow_pos hAv_pos 2) (pow_pos (norm_pos_iff.mpr hw_ne) 2)
      linarith
    have hAz_pos : 0 < ‖A z‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (orthEllipsoidCLM_ne_zero hε.ne' hu hz_ne)) 2
    have hAz_sq : ‖A z‖ ^ 2 =
        ‖A (v : E)‖ ^ 2 * (‖A (v : E)‖ ^ 2 * ‖A (w : E)‖ ^ 2 - ⟪A (v : E), A (w : E)⟫ ^ 2) := by
      have hAz : A z = ‖A (v : E)‖ ^ 2 • A (w : E) - ⟪A (v : E), A (w : E)⟫ • A (v : E) := by
        simp [z, map_sub, map_smul]
      rw [hAz, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (A (w : E)) (A (v : E))]
      ring
    nlinarith [pow_pos hAv_pos 2]

/-- Azimuthal eigenvalue of the Hessian of `(orthEllipsoid ε u).innerSupportFun` at `v ∈ S^{n-1}`:
on `{u, v}ᗮ`, it scales by `(1 + ε²) * ρ⁻¹` where `ρ = √(1 - ⟪u, v⟫² + ε²)`. -/
theorem fderiv_gradient_orthEllipsoid_apply_orth {n : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    {u v w : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hwu : ⟪u, w⟫ = 0) (hwv : ⟪v, w⟫ = 0) :
    let r := Real.sqrt (1 - ⟪u, v⟫ ^ 2)
    let ρ := Real.sqrt (r ^ 2 + ε ^ 2)
    fderiv ℝ (gradient (orthEllipsoid ε u).innerSupportFun) v w =
      ((1 + ε ^ 2) * ρ⁻¹) • w := by
  intro r ρ
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; norm_num at hv
  have h1s : 0 ≤ 1 - ⟪u, v⟫ ^ 2 := by
    have hcs : |⟪u, v⟫| ≤ 1 := by simpa [hu, hv] using abs_real_inner_le_norm u v
    nlinarith [sq_abs ⟪u, v⟫, abs_nonneg ⟪u, v⟫]
  have hAv_eq : ‖orthEllipsoidCLM ε u v‖ = ρ := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_orthEllipsoidCLM_sq ε hu v,
      norm_sub_inner_smul_sq hu v, hv, one_pow, mul_one, ← Real.sq_sqrt h1s]
  rw [fderiv_gradient_orthEllipsoid hε hu hv_ne w, hAv_eq,
    orthEllipsoidCLM_comp_self ε hu v, orthEllipsoidCLM_comp_self ε hu w]
  have hMv_w : ⟪(1 + ε ^ 2) • v - ⟪u, v⟫ • u, w⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hwv, hwu]
    ring
  rw [hMv_w, hwu, zero_smul, sub_zero, mul_zero, zero_smul, sub_zero, smul_smul, mul_comm]

/-- Meridional eigenvalue of the Hessian of `(orthEllipsoid ε u).innerSupportFun` at `v ∈ S^{n-1}`
with `|⟪u, v⟫| < 1`: along `e_θ = r⁻¹ • (u - ⟪u, v⟫ • v)`, it scales by
`(1 + ε²) * (ε² / ρ³)` where `r = √(1 - ⟪u, v⟫²)` and `ρ = √(r² + ε²)`. -/
theorem fderiv_gradient_orthEllipsoid_apply_meridian {n : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hs : |⟪u, v⟫| < 1) :
    let s := ⟪u, v⟫
    let r := Real.sqrt (1 - s ^ 2)
    let ρ := Real.sqrt (r ^ 2 + ε ^ 2)
    let eθ := r⁻¹ • (u - s • v)
    fderiv ℝ (gradient (orthEllipsoid ε u).innerSupportFun) v eθ =
      ((1 + ε ^ 2) * (ε ^ 2 / ρ ^ 3)) • eθ := by
  intro s r ρ eθ
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; norm_num at hv
  have h1s_pos : 0 < 1 - s ^ 2 := by
    have hlt := abs_lt.mp hs; nlinarith [hlt.1, hlt.2]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1s_pos
  have hr_sq : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1s_pos.le
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρ_sq : ρ ^ 2 = r ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hAv_eq : ‖orthEllipsoidCLM ε u v‖ = ρ := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_orthEllipsoidCLM_sq ε hu v,
      norm_sub_inner_smul_sq hu v, hv, one_pow, mul_one, ← hr_sq]
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hveθ : ⟪v, eθ⟫ = 0 := by
    simp only [eθ, real_inner_smul_right, inner_sub_right, hvv]
    rw [real_inner_comm u v]
    change r⁻¹ * (s - s * 1) = 0; ring
  have hueθ : ⟪u, eθ⟫ = r := by
    simp only [eθ, real_inner_smul_right, inner_sub_right, huu]
    change r⁻¹ * (1 - s * s) = r
    rw [← sq, ← hr_sq]; field_simp [hr_pos.ne']
  have hu_decomp : u = r • eθ + s • v := by
    simp only [eθ, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    abel
  rw [fderiv_gradient_orthEllipsoid hε hu hv_ne eθ, hAv_eq,
    orthEllipsoidCLM_comp_self ε hu v, orthEllipsoidCLM_comp_self ε hu eθ, hueθ]
  have hMv_eθ : ⟪(1 + ε ^ 2) • v - s • u, eθ⟫ = -(s * r) := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hveθ, hueθ]
    ring
  change ρ⁻¹ • ((1 + ε ^ 2) • eθ - r • u) -
      ((ρ ^ 3)⁻¹ * ⟪(1 + ε ^ 2) • v - s • u, eθ⟫) • ((1 + ε ^ 2) • v - s • u) = _
  rw [hMv_eθ, hu_decomp]
  have hcomb :
      ρ⁻¹ • ((1 + ε ^ 2) • eθ - r • (r • eθ + s • v)) -
        ((ρ ^ 3)⁻¹ * -(s * r)) • ((1 + ε ^ 2) • v - s • (r • eθ + s • v)) =
      (ρ⁻¹ * (1 + ε ^ 2 - r ^ 2) - (ρ ^ 3)⁻¹ * (s ^ 2 * r ^ 2)) • eθ +
        ((ρ ^ 3)⁻¹ * (s * r) * (1 + ε ^ 2 - s ^ 2) - ρ⁻¹ * (r * s)) • v := by
    module
  rw [hcomb]
  have hcoeff_v : (ρ ^ 3)⁻¹ * (s * r) * (1 + ε ^ 2 - s ^ 2) - ρ⁻¹ * (r * s) = 0 := by
    have h1 : 1 + ε ^ 2 - s ^ 2 = ρ ^ 2 := by linarith
    rw [h1]; field_simp [hρ_pos.ne']; ring
  have hcoeff_e :
      ρ⁻¹ * (1 + ε ^ 2 - r ^ 2) - (ρ ^ 3)⁻¹ * (s ^ 2 * r ^ 2) =
        (1 + ε ^ 2) * (ε ^ 2 / ρ ^ 3) := by
    field_simp [hρ_pos.ne']
    nlinarith [hr_sq, hρ_sq]
  rw [hcoeff_v, zero_smul, add_zero, hcoeff_e]

end OrthEllipsoid

/-! ### Section 3: Meridional orthonormal bases and diagonal matrix representations -/

section MeridionalBasis

private lemma tangentialHessian_eq_smul_of_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {v : E} (x : (ℝ ∙ v)ᗮ) (c : ℝ)
    (hf : fderiv ℝ (gradient h) v (x : E) = c • (x : E)) :
    tangentialHessian h v x = c • x := by
  apply Subtype.ext
  rw [coe_tangentialHessian_apply, hf]
  exact (ℝ ∙ v)ᗮ.starProjection_eq_self_iff.mpr ((ℝ ∙ v)ᗮ.smul_mem c x.property)

private lemma toMatrix_eq_diagonal_of_apply {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ W)
    (T : W →ₗ[ℝ] W) (d : Fin m → ℝ) (hT : ∀ j, T (b j) = d j • b j) :
    LinearMap.toMatrix b.toBasis b.toBasis T = Matrix.diagonal d := by
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hT j, map_smul,
    smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis_repr_apply,
    b.repr_self, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, EuclideanSpace.single]

/-- Any basis vector `b j` (`j.val ≠ 0`) of a meridional orthonormal basis of `(ℝ ∙ v)ᗮ` is
orthogonal to the pole `u`. -/
theorem inner_meridional_orthonormalBasis_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {u v : EuclideanSpace ℝ (Fin n)} (hs : |⟪u, v⟫| < 1)
    (b : OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ v)ᗮ)
    (hb0 : (b ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin n)) =
      (Real.sqrt (1 - ⟪u, v⟫ ^ 2))⁻¹ • (u - ⟪u, v⟫ • v))
    {j : Fin (n - 1)} (hj : j.val ≠ 0) :
    ⟪u, (b j : EuclideanSpace ℝ (Fin n))⟫ = 0 := by
  set s := ⟪u, v⟫
  set r := Real.sqrt (1 - s ^ 2)
  have h1s_pos : 0 < 1 - s ^ 2 := by
    have hlt := abs_lt.mp hs; nlinarith [hlt.1, hlt.2]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1s_pos
  have hu_decomp : u = r • (b ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin n)) + s • v := by
    rw [hb0, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    abel
  have h0j : (⟨0, by omega⟩ : Fin (n - 1)) ≠ j := fun h ↦ hj (by rw [← h])
  have hbj_0 : ⟪(b ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin n)),
      (b j : EuclideanSpace ℝ (Fin n))⟫ = 0 := b.orthonormal.2 h0j
  have hbj_v : ⟪v, (b j : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b j).property
  rw [hu_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left, hbj_0, hbj_v]
  ring

/-- Existence of a meridional orthonormal basis of `(ℝ ∙ v)ᗮ` for `n ≥ 2` and unit vectors `u, v`
with `|⟪u, v⟫| < 1`: its `0`-th vector is the unit meridian
`(√(1 - ⟪u, v⟫²))⁻¹ • (u - ⟪u, v⟫ • v)`, and all remaining basis vectors are orthogonal to `u`. -/
theorem exists_meridional_orthonormalBasis {n : ℕ} (hn : 2 ≤ n)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hs : |⟪u, v⟫| < 1) :
    ∃ b : OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ v)ᗮ,
      (b ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin n)) =
        (Real.sqrt (1 - ⟪u, v⟫ ^ 2))⁻¹ • (u - ⟪u, v⟫ • v) ∧
      ∀ j : Fin (n - 1), j.val ≠ 0 → ⟪u, (b j : EuclideanSpace ℝ (Fin n))⟫ = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  set s := ⟪u, v⟫
  set r := Real.sqrt (1 - s ^ 2)
  have h1s_pos : 0 < 1 - s ^ 2 := by
    have hlt := abs_lt.mp hs; nlinarith [hlt.1, hlt.2]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1s_pos
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have heθ_mem : r⁻¹ • (u - s • v) ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, hvv, real_inner_comm u v]
    change r⁻¹ * (s - s * 1) = 0; ring
  let eθ : (ℝ ∙ v)ᗮ := ⟨r⁻¹ • (u - s • v), heθ_mem⟩
  have heθ_norm : ‖eθ‖ = 1 := by
    change ‖r⁻¹ • (u - s • v)‖ = 1
    have hsub_sq : ‖u - s • v‖ ^ 2 = 1 - s ^ 2 := by
      rw [norm_sub_sq_real, hu, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_right]
      ring
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), ← Real.sqrt_sq (norm_nonneg _),
      hsub_sq, inv_mul_cancel₀ hr_pos.ne']
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  have hcard : Module.finrank ℝ (ℝ ∙ v)ᗮ = Fintype.card (Fin (n - 1)) := by
    rw [Fintype.card_fin]
    exact finrank_orth_span_sphere (by omega) ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  have horth : Orthonormal ℝ (({i₀} : Set (Fin (n - 1))).domRestrict fun _ ↦ eθ) := by
    refine ⟨fun _ ↦ heθ_norm, fun a b hab ↦ ?_⟩
    exact absurd (Subtype.ext (by
      have ha : (a : Fin (n - 1)) = i₀ := Set.mem_singleton_iff.mp a.property
      have hb : (b : Fin (n - 1)) = i₀ := Set.mem_singleton_iff.mp b.property
      rw [ha, hb])) hab
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : (b i₀ : E) = r⁻¹ • (u - s • v) := congrArg Subtype.val (hb i₀ (Set.mem_singleton i₀))
  exact ⟨b, hb0, fun j hj ↦ inner_meridional_orthonormalBasis_eq_zero hn hs b hb0 hj⟩

/-- In any meridional orthonormal basis of `(ℝ ∙ v)ᗮ`, the matrix of the tangential Hessian of
`(orthEllipsoid ε u).innerSupportFun` equals `(1 + ε²) • Matrix.zonalEllipsoidDMat (n - 1) r ε`
with `r = √(1 - ⟪u, v⟫²)`. -/
theorem toMatrix_tangentialHessian_orthEllipsoid {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε : ε ≠ 0) {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hs : |⟪u, v⟫| < 1) (b : OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ v)ᗮ)
    (hb0 : (b ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin n)) =
      (Real.sqrt (1 - ⟪u, v⟫ ^ 2))⁻¹ • (u - ⟪u, v⟫ • v)) :
    LinearMap.toMatrix b.toBasis b.toBasis
        (tangentialHessian (orthEllipsoid ε u).innerSupportFun v) =
      (1 + ε ^ 2) • Matrix.zonalEllipsoidDMat (n - 1) (Real.sqrt (1 - ⟪u, v⟫ ^ 2)) ε := by
  set r := Real.sqrt (1 - ⟪u, v⟫ ^ 2)
  set ρ := Real.sqrt (r ^ 2 + ε ^ 2)
  have hdiag := toMatrix_eq_diagonal_of_apply b
    (tangentialHessian (orthEllipsoid ε u).innerSupportFun v)
    (fun j : Fin (n - 1) ↦ if j.val = 0 then (1 + ε ^ 2) * (ε ^ 2 / ρ ^ 3) else (1 + ε ^ 2) * ρ⁻¹)
    fun j ↦ by
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hj0]
        simp only [↓reduceIte]
        refine tangentialHessian_eq_smul_of_fderiv _ _ ?_
        rw [hb0]
        exact fderiv_gradient_orthEllipsoid_apply_meridian hε hu hv hs
      · simp only [hj, ↓reduceIte]
        refine tangentialHessian_eq_smul_of_fderiv _ _ ?_
        exact fderiv_gradient_orthEllipsoid_apply_orth hε hu hv
          (inner_meridional_orthonormalBasis_eq_zero hn hs b hb0 hj)
          (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b j).property)
  rw [hdiag]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.zonalEllipsoidDMat_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- In any meridional orthonormal basis of `(ℝ ∙ v)ᗮ`, the matrix of the tangential Hessian of
`Convex.zonalHomogExt g u` at `v` equals
`Matrix.zonalFMat (n - 1) (g s - s * g'(s)) ((1 - s²) * g''(s))` where `s = ⟪u, v⟫`. -/
theorem toMatrix_tangentialHessian_zonalHomogExt {n : ℕ} (hn : 2 ≤ n)
    {g : ℝ → ℝ} {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hs : |⟪u, v⟫| < 1) (hg : ContDiffAt ℝ 2 g ⟪u, v⟫)
    (b : OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ v)ᗮ)
    (hb0 : (b ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin n)) =
      (Real.sqrt (1 - ⟪u, v⟫ ^ 2))⁻¹ • (u - ⟪u, v⟫ • v)) :
    let s := ⟪u, v⟫
    LinearMap.toMatrix b.toBasis b.toBasis (tangentialHessian (Convex.zonalHomogExt g u) v) =
      Matrix.zonalFMat (n - 1) (g s - s * deriv g s) ((1 - s ^ 2) * deriv (deriv g) s) := by
  intro s
  rw [Matrix.zonalFMat_def]
  refine toMatrix_eq_diagonal_of_apply b (tangentialHessian (Convex.zonalHomogExt g u) v) _
    fun j ↦ ?_
  by_cases hj : j.val = 0
  · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [hj0]
    simp only [↓reduceIte]
    refine tangentialHessian_eq_smul_of_fderiv _ _ ?_
    rw [hb0]
    exact Convex.fderiv_gradient_zonalHomogExt_apply_meridian hu hv hs hg
  · simp only [hj, ↓reduceIte]
    refine tangentialHessian_eq_smul_of_fderiv _ _ ?_
    exact Convex.fderiv_gradient_zonalHomogExt_apply_orth hv hg
      (inner_meridional_orthonormalBasis_eq_zero hn hs b hb0 hj)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b j).property)

/-- In any meridional orthonormal basis of `(ℝ ∙ v)ᗮ`, the matrix of the tangential Hessian of
`Convex.zonalHomogExt (Convex.zonalTransform k f) u` at `v` equals
`Matrix.zonalGMat (n - 1) k (f s - s * f'(s)) ((1 - s²) * f''(s)) (√(1 - s²))` where `s = ⟪u, v⟫`.
-/
theorem toMatrix_tangentialHessian_zonalTransform {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hs : |⟪u, v⟫| < 1) (b : OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ v)ᗮ)
    (hb0 : (b ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin n)) =
      (Real.sqrt (1 - ⟪u, v⟫ ^ 2))⁻¹ • (u - ⟪u, v⟫ • v)) :
    let s := ⟪u, v⟫
    LinearMap.toMatrix b.toBasis b.toBasis
        (tangentialHessian (Convex.zonalHomogExt (Convex.zonalTransform (k : ℝ) f) u) v) =
      Matrix.zonalGMat (n - 1) k
        (f s - s * deriv f s) ((1 - s ^ 2) * deriv (deriv f) s) (Real.sqrt (1 - s ^ 2)) := by
  intro s
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [Nat.cast_zero, Convex.zonalTransform_zero,
      toMatrix_tangentialHessian_zonalHomogExt hn hu hv hs hf.contDiffAt b hb0]
    ext i j
    simp only [Matrix.zonalFMat_apply, Matrix.zonalGMat_apply, pow_zero, one_mul, Nat.cast_zero,
      zero_add]
    split_ifs <;> ring
  · have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hs_Ioo : s ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hs
    have h1s_pos : 0 < 1 - s ^ 2 := by nlinarith [hs_Ioo.1, hs_Ioo.2]
    have hg_diff : ContDiffAt ℝ 2 (Convex.zonalTransform (k : ℝ) f) s :=
      (Convex.contDiffOn_zonalTransform hk hf).contDiffAt (isOpen_Ioo.mem_nhds hs_Ioo)
    rw [toMatrix_tangentialHessian_zonalHomogExt hn hu hv hs hg_diff b hb0,
      Convex.zonalTransform_sub_mul_deriv hk hf hs_Ioo,
      (Convex.hasDerivAt_deriv_zonalTransform hk hf hs_Ioo).deriv]
    have hrpow_k : (1 - s ^ 2) ^ ((k : ℝ) / 2) = Real.sqrt (1 - s ^ 2) ^ k := by
      have hr0 : 0 ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_nonneg _
      calc (1 - s ^ 2) ^ ((k : ℝ) / 2)
          = (Real.sqrt (1 - s ^ 2) ^ (2 : ℝ)) ^ ((k : ℝ) / 2) := by
            rw [Real.rpow_two, Real.sq_sqrt h1s_pos.le]
        _ = Real.sqrt (1 - s ^ 2) ^ (2 * ((k : ℝ) / 2)) := (Real.rpow_mul hr0 _ _).symm
        _ = Real.sqrt (1 - s ^ 2) ^ (k : ℝ) := by ring_nf
        _ = Real.sqrt (1 - s ^ 2) ^ k := Real.rpow_natCast _ k
    have hrpow_shift :
        (1 - s ^ 2) * (1 - s ^ 2) ^ (((k : ℝ) - 2) / 2) = Real.sqrt (1 - s ^ 2) ^ k := by
      calc (1 - s ^ 2) * (1 - s ^ 2) ^ (((k : ℝ) - 2) / 2)
          = (1 - s ^ 2) ^ (1 : ℝ) * (1 - s ^ 2) ^ (((k : ℝ) - 2) / 2) := by rw [Real.rpow_one]
        _ = (1 - s ^ 2) ^ (1 + ((k : ℝ) - 2) / 2) := (Real.rpow_add h1s_pos _ _).symm
        _ = (1 - s ^ 2) ^ ((k : ℝ) / 2) := by ring_nf
        _ = Real.sqrt (1 - s ^ 2) ^ k := hrpow_k
    ext i j
    simp only [Matrix.zonalFMat_apply, Matrix.zonalGMat_apply]
    rw [hrpow_k, ← mul_assoc, hrpow_shift]
    split_ifs <;> ring

end MeridionalBasis

/-! ### Section 4: Concrete planar witnesses -/

section Witnesses

/-- Planar evaluation witness: in `EuclideanSpace ℝ (Fin 2)`, the orthogonal disk to `e₀` has
support value `0` in direction `e₀`. -/
theorem innerSupportFun_orthDisk_fin_two_e0 :
    (orthDisk (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).innerSupportFun
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  rw [innerSupportFun_orthDisk he0]
  simp

/-- Planar evaluation witness: in `EuclideanSpace ℝ (Fin 2)`, the orthogonal disk to `e₀` has
support value `1` in direction `e₁`. -/
theorem innerSupportFun_orthDisk_fin_two_e1 :
    (orthDisk (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).innerSupportFun
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1 := by
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  rw [innerSupportFun_orthDisk he0]
  simp [EuclideanSpace.inner_single_left]

/-- Nontrivial `IsC2Plus` witness on `EuclideanSpace ℝ (Fin 2)`: the oblate ellipsoid
`orthEllipsoid 1 e₀` is `C²_+`. -/
theorem isC2Plus_orthEllipsoid_fin_two_witness :
    (orthEllipsoid 1 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).IsC2Plus :=
  isC2Plus_orthEllipsoid zero_lt_one (by simp)

/-- Nontrivial negative `IsC2Plus` witness on `EuclideanSpace ℝ (Fin 2)`: the flat orthogonal disk
`orthDisk e₀` is not `C²_+` because its support function `v ↦ |v 1|` is nondifferentiable at `e₀`.
-/
theorem not_isC2Plus_orthDisk_fin_two_witness :
    ¬ (orthDisk (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).IsC2Plus := by
  intro hC2
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_ne : e0 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he0_norm; norm_num at he0_norm
  have hdiff_h : DifferentiableAt ℝ (orthDisk e0).innerSupportFun (e0 + (0 : ℝ) • e1) := by
    rw [zero_smul, add_zero]
    exact ((isC2Plus_iff.mp hC2).1.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds he0_ne)).differentiableAt (by simp)
  have hdiff_line : DifferentiableAt ℝ (fun t : ℝ ↦ e0 + t • e1) 0 := by fun_prop
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ (orthDisk e0).innerSupportFun (e0 + t • e1)) 0 :=
    hdiff_h.comp 0 hdiff_line
  have hfn : (fun t : ℝ ↦ (orthDisk e0).innerSupportFun (e0 + t • e1)) = abs := by
    funext t
    rw [innerSupportFun_orthDisk he0_norm, inner_add_right, real_inner_smul_right]
    have h00 : ⟪e0, e0⟫ = 1 := by simp [e0]
    have h01 : ⟪e0, e1⟫ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
    rw [h00, h01, mul_zero, add_zero, one_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    simp [e1]
  rw [hfn] at hcomp
  exact not_differentiableAt_abs_zero hcomp

end Witnesses

end ConvexBody
