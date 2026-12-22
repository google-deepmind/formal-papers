module

public import PaperLib.Geometry.Hyperbolic.KleinBall
public import PaperLib.Geometry.Hyperbolic.Simplex.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Geodesic Hyperplane Polarity and Generalized Lorentzian Gram Duality

This module develops the coordinate-free Beltrami–Klein polarity of totally geodesic hyperplanes
over an arbitrary real inner product space `E`, together with the generalized four-face Lorentzian
Gram duality in `ℝ × EuclideanSpace ℝ (Fin 3)` allowing proper, ideal, and ultra-ideal vertices.

## Main declarations

- **Beltrami–Klein half-spaces, hyperplanes, and exterior polarity**: `kleinHalfSpace`,
  `kleinHyperplane`, `kleinExterior`, `polarUnitNormal`, `hyperboloidGeodesic_neg`,
  `kleinHyperplane_neg`, `mem_kleinHalfSpace_hyperboloidToKlein_iff`,
  `mem_kleinHyperplane_hyperboloidToKlein_iff`,
  `mem_hyperboloidHalfSpace_hyperboloidToKlein_symm_iff`,
  `mem_hyperboloidGeodesic_hyperboloidToKlein_symm_iff`, `isSpacelikeUnit_polarUnitNormal`,
  `hyperboloidGeodesic_neg_polarUnitNormal`.
- **Mutual-position iff characterizations** (in any real inner product space `E`, with zero
  dimension hypothesis): `nonempty_inter_hyperboloidGeodesic_iff`,
  `nonempty_inter_kleinHyperplane_ball_iff`, `inter_kleinHyperplane_closedBall_eq_empty_iff`,
  `asymptotic_hyperplanes_iff`, `ultraparallelFootLeft`, `ultraparallelFootRight`,
  `ultraparallelFootLeft_mem_geodesic`, `ultraparallelFootRight_mem_geodesic`,
  `cosh_hyperboloidDist_ultraparallelFeet`, `hyperboloidDist_ultraparallelFeet`,
  `geodesicProj_ultraparallelFootRight`, `geodesicProj_ultraparallelFootLeft`,
  `hyperboloidDist_ultraparallelFeet_le`, `one_lt_lorentzForm_iff_halfSpace_subset`,
  `lorentzForm_lt_neg_one_iff_disjoint_or_union_univ`.
- **Point-to-hyperplane distance**: `sinh_hyperboloidDist_geodesicProj_of_nonpos`,
  `sinh_hyperboloidDist_geodesicProj_kleinBall`,
  `sinh_hyperboloidDist_geodesicProj_kleinBall_of_nonpos`.
- **Generalized four-face Lorentzian Gram duality in dimension `3`**: `normalCoordMatrix`,
  `normalGramMatrix`, `det_normalGramMatrix`, `det_normalGramMatrix_neg`, `dualFaceVec`,
  `lorentzForm_dualFaceVec_normal`, `dualFaceVec_eq_of_lorentzForm`,
  `lorentzForm_dualFaceVec_dualFaceVec`, `lorentzForm_dualFaceVec_self_neg_iff`,
  `lorentzForm_dualFaceVec_self_eq_zero_iff`, `lorentzForm_dualFaceVec_self_pos_iff`,
  `cosh_hyperboloidDist_properDual`, `sinh_hyperboloidDist_ultraIdealProperDual`,
  `lorentzForm_ultraIdealDual`.
- **Witnesses**: `exists_ultraparallel_union_univ_nonempty_inter`,
  `exists_kleinBall_geodesicProj_factor_ne_one`, `exists_dualFaceVec_vertexTypes`.
-/

public section

open Set Matrix
open scoped InnerProductSpace

namespace TauCeti.Hyperboloid
open PaperLib.Geometry.Hyperbolic.Hyperboloid
open PaperLib.Geometry.Hyperbolic

/-! ### 1. Beltrami–Klein half-spaces, hyperplanes, and exterior polarity -/

section KleinPolarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed Beltrami–Klein half-space `{x : E | lorentzForm (1, x) u ≤ 0}` associated to `u`. -/
def kleinHalfSpace (u : ℝ × E) : Set E := {x : E | lorentzForm ((1 : ℝ), x) u ≤ 0}

lemma kleinHalfSpace_def (u : ℝ × E) :
    kleinHalfSpace u = {x : E | lorentzForm ((1 : ℝ), x) u ≤ 0} := by rfl

@[simp, grind =]
theorem mem_kleinHalfSpace {u : ℝ × E} {x : E} :
    x ∈ kleinHalfSpace u ↔ lorentzForm ((1 : ℝ), x) u ≤ 0 := Iff.rfl

/-- Affine Beltrami–Klein hyperplane `{x : E | lorentzForm (1, x) u = 0}` associated to `u`. -/
def kleinHyperplane (u : ℝ × E) : Set E := {x : E | lorentzForm ((1 : ℝ), x) u = 0}

lemma kleinHyperplane_def (u : ℝ × E) :
    kleinHyperplane u = {x : E | lorentzForm ((1 : ℝ), x) u = 0} := by rfl

@[simp, grind =]
theorem mem_kleinHyperplane {u : ℝ × E} {x : E} :
    x ∈ kleinHyperplane u ↔ lorentzForm ((1 : ℝ), x) u = 0 := Iff.rfl

/-- Every Beltrami–Klein hyperplane lies in its closed half-space. -/
theorem kleinHyperplane_subset_kleinHalfSpace (u : ℝ × E) :
    kleinHyperplane u ⊆ kleinHalfSpace u :=
  fun _ hx ↦ (mem_kleinHyperplane.mp hx).le

/-- Negating the normal leaves `hyperboloidGeodesic` invariant. -/
@[simp]
theorem hyperboloidGeodesic_neg (u : ℝ × E) :
    hyperboloidGeodesic (-u) = hyperboloidGeodesic u := by
  ext p; rw [mem_hyperboloidGeodesic, mem_hyperboloidGeodesic, map_neg, neg_eq_zero]

/-- Negating the normal leaves `kleinHyperplane` invariant. -/
@[simp]
theorem kleinHyperplane_neg (u : ℝ × E) : kleinHyperplane (-u) = kleinHyperplane u := by
  ext x; rw [mem_kleinHyperplane, mem_kleinHyperplane, map_neg, neg_eq_zero]

private lemma lorentzForm_hyperboloid_eq_time_mul_klein (p : hyperboloid E) (u : ℝ × E) :
    lorentzForm (p : ℝ × E) u =
      (p : ℝ × E).1 *
        lorentzForm ((1 : ℝ), (hyperboloidToKlein (HyperboloidSpace.ofHyperboloid p)).toBall.val)
          u := by
  have ht : (p : ℝ × E).1 ≠ 0 := (time_pos p).ne'
  have hsmul : (p : ℝ × E) = (p : ℝ × E).1 •
      ((1 : ℝ), (hyperboloidToKlein (HyperboloidSpace.ofHyperboloid p)).toBall.val) := by
    apply Prod.ext
    · simp
    · simp [val_hyperboloidToKlein, smul_smul, ht]
  conv_lhs => rw [hsmul]
  simp only [map_smul, smul_apply, smul_eq_mul]

/-- Gnomonic projection carries `hyperboloidHalfSpace u` to `kleinHalfSpace u`. -/
theorem mem_kleinHalfSpace_hyperboloidToKlein_iff (p : hyperboloid E) (u : ℝ × E) :
    (hyperboloidToKlein (HyperboloidSpace.ofHyperboloid p)).toBall.val ∈ kleinHalfSpace u ↔
      p ∈ hyperboloidHalfSpace u := by
  rw [mem_kleinHalfSpace, mem_hyperboloidHalfSpace,
    lorentzForm_hyperboloid_eq_time_mul_klein p u]
  exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos (time_pos p).le h,
    fun h ↦ nonpos_of_mul_nonpos_right h (time_pos p)⟩

/-- Gnomonic projection carries `hyperboloidGeodesic u` to `kleinHyperplane u`. -/
theorem mem_kleinHyperplane_hyperboloidToKlein_iff (p : hyperboloid E) (u : ℝ × E) :
    (hyperboloidToKlein (HyperboloidSpace.ofHyperboloid p)).toBall.val ∈ kleinHyperplane u ↔
      p ∈ hyperboloidGeodesic u := by
  rw [mem_kleinHyperplane, mem_hyperboloidGeodesic,
    lorentzForm_hyperboloid_eq_time_mul_klein p u]
  exact ⟨fun h ↦ by rw [h, mul_zero],
    fun h ↦ (mul_eq_zero.mp h).resolve_left (time_pos p).ne'⟩

/-- Inverse gnomonic lift carries `kleinHalfSpace u` to `hyperboloidHalfSpace u`. -/
theorem mem_hyperboloidHalfSpace_hyperboloidToKlein_symm_iff (x : KleinBall E) (u : ℝ × E) :
    (hyperboloidToKlein.symm x).toHyperboloid ∈ hyperboloidHalfSpace u ↔
      x.toBall.val ∈ kleinHalfSpace u := by
  simpa using (mem_kleinHalfSpace_hyperboloidToKlein_iff
    (hyperboloidToKlein.symm x).toHyperboloid u).symm

/-- Inverse gnomonic lift carries `kleinHyperplane u` to `hyperboloidGeodesic u`. -/
theorem mem_hyperboloidGeodesic_hyperboloidToKlein_symm_iff (x : KleinBall E) (u : ℝ × E) :
    (hyperboloidToKlein.symm x).toHyperboloid ∈ hyperboloidGeodesic u ↔
      x.toBall.val ∈ kleinHyperplane u := by
  simpa using (mem_kleinHyperplane_hyperboloidToKlein_iff
    (hyperboloidToKlein.symm x).toHyperboloid u).symm

/-- The exterior `{x : F | 1 < ‖x‖}` of the closed Beltrami–Klein unit ball. -/
def kleinExterior (F : Type*) [SeminormedAddCommGroup F] : Set F := {x : F | 1 < ‖x‖}

lemma kleinExterior_def (F : Type*) [SeminormedAddCommGroup F] :
    kleinExterior F = {x : F | 1 < ‖x‖} := by rfl

@[simp, grind =]
theorem mem_kleinExterior {F : Type*} [SeminormedAddCommGroup F] {x : F} :
    x ∈ kleinExterior F ↔ 1 < ‖x‖ := Iff.rfl

/-- Unit spacelike polar normal `(√(‖v‖² - 1))⁻¹ • (1, v)` associated to an exterior point `v`. -/
noncomputable def polarUnitNormal (v : E) : ℝ × E :=
  (Real.sqrt (‖v‖ ^ 2 - 1))⁻¹ • ((1 : ℝ), v)

lemma polarUnitNormal_def (v : E) :
    polarUnitNormal v = (Real.sqrt (‖v‖ ^ 2 - 1))⁻¹ • ((1 : ℝ), v) := by rfl

/-- Every exterior point `v ∈ kleinExterior E` yields a unit spacelike normal
`polarUnitNormal v`. -/
theorem isSpacelikeUnit_polarUnitNormal {v : E} (hv : v ∈ kleinExterior E) :
    IsSpacelikeUnit (polarUnitNormal v) := by
  have h1 : 1 < ‖v‖ := mem_kleinExterior.mp hv
  have hpos : 0 < ‖v‖ ^ 2 - 1 := by nlinarith
  rw [isSpacelikeUnit_iff, polarUnitNormal_def]
  simp only [map_smul, smul_apply, smul_eq_mul, lorentzForm_apply,
    real_inner_self_eq_norm_sq, one_mul]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
  rw [Real.sq_sqrt hpos.le]

/-- Both unit spacelike lifts `±polarUnitNormal v` define the same polar geodesic hyperplane. -/
theorem hyperboloidGeodesic_neg_polarUnitNormal (v : E) :
    hyperboloidGeodesic (-polarUnitNormal v) = hyperboloidGeodesic (polarUnitNormal v) :=
  hyperboloidGeodesic_neg (polarUnitNormal v)

end KleinPolarity

/-! ### 2. Mutual-position iff characterizations and common perpendiculars -/

section MutualPosition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any nonzero vector orthogonal to a strictly timelike vector is strictly spacelike. -/
private lemma lorentzForm_pos_of_orthogonal_timelike {t ξ : ℝ × E}
    (ht : lorentzForm t t < 0) (horth : lorentzForm ξ t = 0) (hξ : ξ ≠ 0) :
    0 < lorentzForm ξ ξ := by
  rw [lorentzForm_apply, real_inner_self_eq_norm_sq] at ht ⊢
  rw [lorentzForm_apply] at horth
  have ht_norm : ‖t.2‖ ^ 2 < t.1 ^ 2 := by linarith
  have ht1 : t.1 ^ 2 > 0 := lt_of_le_of_lt (sq_nonneg ‖t.2‖) ht_norm
  have hcs : ⟪ξ.2, t.2⟫_ℝ ^ 2 ≤ ‖ξ.2‖ ^ 2 * ‖t.2‖ ^ 2 := by
    have h := real_inner_mul_inner_self_le ξ.2 t.2
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    linarith [sq ⟪ξ.2, t.2⟫_ℝ]
  have hξ2 : 0 < ‖ξ.2‖ ^ 2 := by
    by_contra hle
    have h0 : ξ.2 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (not_lt.mp hle) (sq_nonneg _)))
    have h1 : ξ.1 * t.1 = 0 := by rw [h0, inner_zero_left] at horth; linarith
    have ht1_ne : t.1 ≠ 0 := fun h ↦ by rw [h] at ht1; norm_num at ht1
    exact hξ (Prod.ext ((mul_eq_zero.mp h1).resolve_right ht1_ne) h0)
  have hprod : ξ.1 ^ 2 * t.1 ^ 2 < ‖ξ.2‖ ^ 2 * t.1 ^ 2 := by
    have heq : (ξ.1 * t.1) ^ 2 = ⟪ξ.2, t.2⟫_ℝ ^ 2 := by
      rw [show ξ.1 * t.1 = ⟪ξ.2, t.2⟫_ℝ by linarith]
    calc ξ.1 ^ 2 * t.1 ^ 2 = (ξ.1 * t.1) ^ 2 := by ring
      _ = ⟪ξ.2, t.2⟫_ℝ ^ 2 := heq
      _ ≤ ‖ξ.2‖ ^ 2 * ‖t.2‖ ^ 2 := hcs
      _ < ‖ξ.2‖ ^ 2 * t.1 ^ 2 := mul_lt_mul_of_pos_left ht_norm hξ2
  nlinarith

/-- **Intersecting hyperplanes characterization**: for non-collinear unit spacelike normals `u, v`
over any real inner product space `E`, `hyperboloidGeodesic u` and `hyperboloidGeodesic v`
intersect if and only if `|lorentzForm u v| < 1`. -/
theorem nonempty_inter_hyperboloidGeodesic_iff {u v : ℝ × E}
    (hu : IsSpacelikeUnit u) (hv : IsSpacelikeUnit v) (hne : u ≠ v) (hne_neg : u ≠ -v) :
    (hyperboloidGeodesic u ∩ hyperboloidGeodesic v).Nonempty ↔ |lorentzForm u v| < 1 := by
  have huu := isSpacelikeUnit_iff.mp hu
  have hvv := isSpacelikeUnit_iff.mp hv
  set c : ℝ := lorentzForm u v
  constructor
  · rintro ⟨p, hpu, hpv⟩
    have hu_t : u ∈ tangent p := by
      rw [mem_tangent]
      have h := mem_hyperboloidGeodesic.mp hpu; rw [lorentzForm_apply] at h; linarith
    have hv_t : v ∈ tangent p := by
      rw [mem_tangent]
      have h := mem_hyperboloidGeodesic.mp hpv; rw [lorentzForm_apply] at h; linarith
    have hcs := lorentzForm_tangent_sq_le p ⟨u, hu_t⟩ ⟨v, hv_t⟩
    dsimp only at hcs
    rw [huu, hvv, mul_one] at hcs
    have hle1 : |c| ≤ 1 := by
      have hsq : c ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [c] using hcs
      simpa [abs_one] using sq_le_sq.mp hsq
    refine lt_of_le_of_ne hle1 fun heq ↦ ?_
    have hc2 : c ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
    let w : tangent p := ⟨u, hu_t⟩ - c • ⟨v, hv_t⟩
    have hw0 : w = 0 := by
      by_contra hw_ne
      refine (lorentzForm_self_pos p w hw_ne).ne' ?_
      change lorentzForm (u - c • v) (u - c • v) = 0
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        huu, hvv, lorentzForm_comm v u]
      dsimp only [c]; nlinarith [hc2]
    have hcol : u = c • v := sub_eq_zero.mp (congrArg Subtype.val hw0)
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp heq with hc1 | hcm1
    · exact hne (by rw [hcol, hc1, one_smul])
    · exact hne_neg (by rw [hcol, hcm1, neg_one_smul])
  · intro hlt
    have h1c : 0 < 1 - c ^ 2 := by nlinarith [abs_lt.mp hlt]
    let e₀ : ℝ × E := (1, 0)
    let a : ℝ := lorentzForm e₀ u
    let b : ℝ := lorentzForm e₀ v
    let α : ℝ := (a - c * b) / (1 - c ^ 2)
    let β : ℝ := (b - c * a) / (1 - c ^ 2)
    let w : ℝ × E := e₀ - α • u - β • v
    have he₀_self : lorentzForm e₀ e₀ = -1 := by simp [e₀, lorentzForm_apply]
    have hwu : lorentzForm w u = 0 := by
      simp only [w, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        huu, lorentzForm_comm v u]
      change a - α * 1 - β * c = 0
      dsimp only [α, β]; field_simp [h1c.ne']; ring
    have hwv : lorentzForm w v = 0 := by
      simp only [w, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hvv]
      change b - α * c - β * 1 = 0
      dsimp only [α, β]; field_simp [h1c.ne']; ring
    have hquad : 0 ≤ α * a + β * b := by
      have hnum : 0 ≤ (a - c * b) ^ 2 + (1 - c ^ 2) * b ^ 2 := by
        nlinarith [sq_nonneg (a - c * b), sq_nonneg b]
      have heq : α * a + β * b = ((a - c * b) ^ 2 + (1 - c ^ 2) * b ^ 2) / (1 - c ^ 2) := by
        dsimp only [α, β]; field_simp [h1c.ne']; ring
      rw [heq]; exact div_nonneg hnum h1c.le
    have hwe₀ : lorentzForm w e₀ = -1 - (α * a + β * b) := by
      simp only [w, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        he₀_self, lorentzForm_comm u e₀, lorentzForm_comm v e₀]
      dsimp only [a, b]; ring
    have hww : lorentzForm w w = -1 - (α * a + β * b) := by
      have h1 : lorentzForm w w = lorentzForm w e₀ - α * lorentzForm w u - β * lorentzForm w v := by
        simp only [w, map_sub, map_smul, smul_eq_mul]
      rw [h1, hwu, hwv, hwe₀]; ring
    have hw1 : 1 ≤ w.1 := by
      have h : lorentzForm w e₀ = -w.1 := by simp [e₀, lorentzForm_apply]
      linarith
    have hw_cone : w ∈ futureCone E := by
      rw [TauCeti.mem_futureCone]
      have hmink : 1 ≤ w.1 ^ 2 - ‖w.2‖ ^ 2 := by
        rw [lorentzForm_apply, real_inner_self_eq_norm_sq] at hww; linarith
      exact (sq_lt_sq₀ (norm_nonneg w.2) (by linarith)).mp (by linarith)
    let p : hyperboloid E := ⟨hyperboloidNormalize w, hyperboloidNormalize_mem hw_cone⟩
    refine ⟨p, ?_, ?_⟩
    · rw [mem_hyperboloidGeodesic]
      change lorentzForm (hyperboloidNormalize w) u = 0
      rw [hyperboloidNormalize_def, map_smul, smul_apply, smul_eq_mul, hwu, mul_zero]
    · rw [mem_hyperboloidGeodesic]
      change lorentzForm (hyperboloidNormalize w) v = 0
      rw [hyperboloidNormalize_def, map_smul, smul_apply, smul_eq_mul, hwv, mul_zero]

/-- Beltrami–Klein form of `nonempty_inter_hyperboloidGeodesic_iff`. -/
theorem nonempty_inter_kleinHyperplane_ball_iff {u v : ℝ × E}
    (hu : IsSpacelikeUnit u) (hv : IsSpacelikeUnit v) (hne : u ≠ v) (hne_neg : u ≠ -v) :
    (kleinHyperplane u ∩ kleinHyperplane v ∩ Metric.ball (0 : E) 1).Nonempty ↔
      |lorentzForm u v| < 1 := by
  rw [← nonempty_inter_hyperboloidGeodesic_iff hu hv hne hne_neg]
  constructor
  · rintro ⟨x, ⟨hxu, hxv⟩, hx_ball⟩
    let kb : KleinBall E := KleinBall.ofBall ⟨x, hx_ball⟩
    exact ⟨(hyperboloidToKlein.symm kb).toHyperboloid,
      (mem_hyperboloidGeodesic_hyperboloidToKlein_symm_iff kb u).mpr hxu,
      (mem_hyperboloidGeodesic_hyperboloidToKlein_symm_iff kb v).mpr hxv⟩
  · rintro ⟨p, hpu, hpv⟩
    let kb := hyperboloidToKlein (HyperboloidSpace.ofHyperboloid p)
    exact ⟨kb.toBall.val,
      ⟨(mem_kleinHyperplane_hyperboloidToKlein_iff p u).mpr hpu,
       (mem_kleinHyperplane_hyperboloidToKlein_iff p v).mpr hpv⟩, kb.toBall.property⟩

/-- For intersecting polar normals `u, v`, the dihedral angle `arccos (-lorentzForm u v)` lies in
`(0, π)` and satisfies `cos θ = -lorentzForm u v`. -/
theorem arccos_neg_lorentzForm_mem_Ioo_of_areIntersectingPolar {u v : ℝ × E}
    (h : AreIntersectingPolar u v) :
    Real.arccos (-lorentzForm u v) ∈ Ioo 0 Real.pi ∧
      Real.cos (Real.arccos (-lorentzForm u v)) = -lorentzForm u v := by
  have habs := abs_lt.mp h.2.2
  exact ⟨⟨Real.arccos_pos.mpr (by linarith), Real.arccos_lt_pi.mpr (by linarith)⟩,
    Real.cos_arccos (by linarith) (by linarith)⟩

/-- Any intersection point of two ultraparallel Klein hyperplanes lies strictly outside the closed
unit ball (`1 < ‖x‖`). -/
theorem mem_kleinExterior_of_mem_inter_kleinHyperplane_of_areUltraparallelPolar {u v : ℝ × E}
    (h : AreUltraparallelPolar u v) {x : E}
    (hxu : x ∈ kleinHyperplane u) (hxv : x ∈ kleinHyperplane v) :
    x ∈ kleinExterior E := by
  have huu := isSpacelikeUnit_iff.mp h.1
  have hvv := isSpacelikeUnit_iff.mp h.2.1
  set c : ℝ := lorentzForm u v
  have hc2 : 1 < c ^ 2 := by nlinarith [sq_abs c, h.2.2]
  let t : ℝ × E := v - c • u
  have ht : lorentzForm t t < 0 := by
    simp only [t, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      huu, hvv, lorentzForm_comm v u]
    dsimp only [c]; nlinarith
  have horth : lorentzForm ((1 : ℝ), x) t = 0 := by
    simp only [t, map_sub, map_smul, smul_eq_mul, mem_kleinHyperplane.mp hxu,
      mem_kleinHyperplane.mp hxv, mul_zero, sub_self]
  have hne : ((1 : ℝ), x) ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)
  have hpos := lorentzForm_pos_of_orthogonal_timelike ht horth hne
  rw [lorentzForm_apply, real_inner_self_eq_norm_sq, one_mul] at hpos
  rw [mem_kleinExterior]
  nlinarith [norm_nonneg x]

/-- **Asymptotic / parallel hyperplanes characterization**: for non-collinear unit spacelike normals
`u, v` over any real inner product space `E`, `hyperboloidGeodesic u` and `hyperboloidGeodesic v`
are disjoint while their Klein hyperplanes meet on the ideal sphere `Metric.sphere 0 1` if and only
if `|lorentzForm u v| = 1`. -/
theorem asymptotic_hyperplanes_iff {u v : ℝ × E}
    (hu : IsSpacelikeUnit u) (hv : IsSpacelikeUnit v) (hne : u ≠ v) (hne_neg : u ≠ -v) :
    ((hyperboloidGeodesic u ∩ hyperboloidGeodesic v = ∅) ∧
      (kleinHyperplane u ∩ kleinHyperplane v ∩ Metric.sphere (0 : E) 1).Nonempty) ↔
      |lorentzForm u v| = 1 := by
  have huu := isSpacelikeUnit_iff.mp hu
  have hvv := isSpacelikeUnit_iff.mp hv
  set c : ℝ := lorentzForm u v
  constructor
  · rintro ⟨hempty, ⟨x, ⟨hxu, hxv⟩, hx_sph⟩⟩
    rcases lt_trichotomy |c| 1 with hlt | heq | hgt
    · obtain ⟨p, hp⟩ := (nonempty_inter_hyperboloidGeodesic_iff hu hv hne hne_neg).mpr hlt
      rw [hempty] at hp; exact hp.elim
    · exact heq
    · have hout := mem_kleinExterior_of_mem_inter_kleinHyperplane_of_areUltraparallelPolar
        ⟨hu, hv, hgt⟩ hxu hxv
      rw [mem_kleinExterior] at hout
      rw [mem_sphere_zero_iff_norm] at hx_sph
      linarith
  · intro heq
    refine ⟨?_, ?_⟩
    · rw [Set.eq_empty_iff_forall_notMem]
      intro p hp
      have hlt := (nonempty_inter_hyperboloidGeodesic_iff hu hv hne hne_neg).mp ⟨p, hp⟩
      linarith
    · let w : ℝ × E := v - c • u
      have hw_ne : w ≠ 0 := fun h0 ↦ by
        have hcol : v = c • u := sub_eq_zero.mp h0
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp heq with hc1 | hcm1
        · exact hne (by rw [hcol, hc1, one_smul])
        · exact hne_neg (by rw [hcol, hcm1, neg_one_smul, neg_neg])
      have hc2 : c ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
      have hwu : lorentzForm w u = 0 := by
        simp only [w, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
          huu, lorentzForm_comm v u]
        dsimp only [c]; ring
      have hwv : lorentzForm w v = 0 := by
        simp only [w, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hvv]
        dsimp only [c]; nlinarith [hc2]
      have hww : lorentzForm w w = 0 := by
        simp only [w, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
          huu, hvv, lorentzForm_comm v u]
        dsimp only [c]; nlinarith [hc2]
      rw [lorentzForm_apply, real_inner_self_eq_norm_sq] at hww
      have hw1_ne : w.1 ≠ 0 := fun h1 ↦ by
        have h2 : w.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [h1]))
        exact hw_ne (Prod.ext h1 h2)
      let x : E := w.1⁻¹ • w.2
      have h1x : ((1 : ℝ), x) = w.1⁻¹ • w := by
        apply Prod.ext
        · simp [hw1_ne]
        · rfl
      refine ⟨x, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_kleinHyperplane, h1x, map_smul, smul_apply, smul_eq_mul, hwu, mul_zero]
      · rw [mem_kleinHyperplane, h1x, map_smul, smul_apply, smul_eq_mul, hwv, mul_zero]
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv]
        have hnorm : ‖w.2‖ = |w.1| := by
          rw [← Real.sqrt_sq (norm_nonneg w.2), ← Real.sqrt_sq_eq_abs]; congr 1; linarith
        rw [hnorm, inv_mul_cancel₀ (abs_ne_zero.mpr hw1_ne)]

/-- **Ultraparallel hyperplanes characterization**: for non-collinear unit spacelike normals `u, v`
over any real inner product space `E`, their Klein hyperplanes are disjoint on the closed unit ball
`Metric.closedBall 0 1` if and only if `1 < |lorentzForm u v|`. -/
theorem inter_kleinHyperplane_closedBall_eq_empty_iff {u v : ℝ × E}
    (hu : IsSpacelikeUnit u) (hv : IsSpacelikeUnit v) (hne : u ≠ v) (hne_neg : u ≠ -v) :
    (kleinHyperplane u ∩ kleinHyperplane v ∩ Metric.closedBall (0 : E) 1 = ∅) ↔
      1 < |lorentzForm u v| := by
  constructor
  · intro hempty
    rcases lt_trichotomy |lorentzForm u v| 1 with hlt | heq | hgt
    · obtain ⟨x, ⟨hxu, hxv⟩, hx_ball⟩ :=
        (nonempty_inter_kleinHyperplane_ball_iff hu hv hne hne_neg).mpr hlt
      have hx : x ∈ kleinHyperplane u ∩ kleinHyperplane v ∩ Metric.closedBall (0 : E) 1 :=
        ⟨⟨hxu, hxv⟩, Metric.ball_subset_closedBall hx_ball⟩
      rw [hempty] at hx; exact hx.elim
    · obtain ⟨_, ⟨x, ⟨hxu, hxv⟩, hx_sph⟩⟩ :=
        (asymptotic_hyperplanes_iff hu hv hne hne_neg).mpr heq
      have hx : x ∈ kleinHyperplane u ∩ kleinHyperplane v ∩ Metric.closedBall (0 : E) 1 :=
        ⟨⟨hxu, hxv⟩, Metric.sphere_subset_closedBall hx_sph⟩
      rw [hempty] at hx; exact hx.elim
    · exact hgt
  · intro hgt
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hxu, hxv⟩, hx_cb⟩
    have hout := mem_kleinExterior_of_mem_inter_kleinHyperplane_of_areUltraparallelPolar
      ⟨hu, hv, hgt⟩ hxu hxv
    rw [mem_kleinExterior] at hout
    rw [mem_closedBall_zero_iff] at hx_cb
    linarith

/-! #### Explicit common perpendicular feet and half-space sign criterion -/

private lemma ultraparallel_foot_vec_mem_hyperboloid {u v : ℝ × E}
    (h : AreUltraparallelPolar u v) :
    let c := lorentzForm u v
    let w := v - c • u
    let σ : ℝ := if 0 < w.1 then 1 else -1
    (Real.sqrt (c ^ 2 - 1))⁻¹ • (σ • w) ∈ hyperboloid E := by
  dsimp only
  have huu := isSpacelikeUnit_iff.mp h.1
  have hvv := isSpacelikeUnit_iff.mp h.2.1
  set c := lorentzForm u v
  set w := v - c • u
  set σ : ℝ := if 0 < w.1 then 1 else -1
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith [sq_abs c, h.2.2]
  have hs_pos : 0 < Real.sqrt (c ^ 2 - 1) := Real.sqrt_pos.mpr hc2
  have hww : lorentzForm w w = 1 - c ^ 2 := by
    simp only [w, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      huu, hvv, lorentzForm_comm v u]
    dsimp only [c]; ring
  have hmink_w : minkowskiNormSq w = c ^ 2 - 1 := by linarith [lorentzForm_self w]
  have hw1_ne : w.1 ≠ 0 := fun h1 ↦ by
    rw [minkowskiNormSq_def, h1, zero_pow two_ne_zero] at hmink_w
    nlinarith [sq_nonneg ‖w.2‖]
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσw1 : 0 < σ * w.1 := by
    dsimp only [σ]; split_ifs with hpos
    · linarith
    · have hneg : w.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw1_ne; linarith
  rw [mem_hyperboloid]
  refine ⟨?_, ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hs_pos) hσw1
  · rw [minkowskiNormSq_smul, minkowskiNormSq_smul, hσ_sq, one_mul, hmink_w, inv_pow,
      Real.sq_sqrt hc2.le, inv_mul_cancel₀ hc2.ne']

/-- The unique foot on `hyperboloidGeodesic u` of the common perpendicular to `hyperboloidGeodesic`
`u` and `v`, for any ultraparallel polar normals `u, v` over any real inner product space `E`. -/
noncomputable def ultraparallelFootLeft {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    hyperboloid E :=
  let c := lorentzForm u v
  let w := v - c • u
  let σ : ℝ := if 0 < w.1 then 1 else -1
  ⟨(Real.sqrt (c ^ 2 - 1))⁻¹ • (σ • w), ultraparallel_foot_vec_mem_hyperboloid h⟩

/-- The unique foot on `hyperboloidGeodesic v` of the common perpendicular to `hyperboloidGeodesic`
`u` and `v`. -/
noncomputable def ultraparallelFootRight {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    hyperboloid E :=
  ultraparallelFootLeft h.symm

lemma ultraparallelFootLeft_def {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    (ultraparallelFootLeft h : ℝ × E) =
      (Real.sqrt (lorentzForm u v ^ 2 - 1))⁻¹ •
        ((if 0 < (v - lorentzForm u v • u).1 then (1 : ℝ) else -1) •
          (v - lorentzForm u v • u)) := by rfl

lemma ultraparallelFootRight_def {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    ultraparallelFootRight h = ultraparallelFootLeft h.symm := by rfl

/-- `ultraparallelFootLeft h` lies on `hyperboloidGeodesic u`. -/
theorem ultraparallelFootLeft_mem_geodesic {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    ultraparallelFootLeft h ∈ hyperboloidGeodesic u := by
  rw [mem_hyperboloidGeodesic, ultraparallelFootLeft_def]
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul,
    isSpacelikeUnit_iff.mp h.1, lorentzForm_comm v u, mul_one, sub_self, mul_zero]

/-- `ultraparallelFootRight h` lies on `hyperboloidGeodesic v`. -/
theorem ultraparallelFootRight_mem_geodesic {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    ultraparallelFootRight h ∈ hyperboloidGeodesic v :=
  ultraparallelFootLeft_mem_geodesic h.symm

private lemma lorentzForm_ultraparallelFeet_eq {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    lorentzForm (ultraparallelFootLeft h : ℝ × E) (ultraparallelFootRight h) =
      (if 0 < (v - lorentzForm u v • u).1 then (1 : ℝ) else -1) *
        (if 0 < (u - lorentzForm u v • v).1 then (1 : ℝ) else -1) * lorentzForm u v := by
  have huu := isSpacelikeUnit_iff.mp h.1
  have hvv := isSpacelikeUnit_iff.mp h.2.1
  set c := lorentzForm u v
  set σu : ℝ := if 0 < (v - c • u).1 then 1 else -1
  set σv : ℝ := if 0 < (u - c • v).1 then 1 else -1
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith [sq_abs c, h.2.2]
  rw [ultraparallelFootRight_def, ultraparallelFootLeft_def, ultraparallelFootLeft_def]
  simp only [lorentzForm_comm v u, map_smul, map_sub, smul_apply, sub_apply,
    smul_eq_mul, huu, hvv]
  change (Real.sqrt (c ^ 2 - 1))⁻¹ * (σv * ((Real.sqrt (c ^ 2 - 1))⁻¹ *
      (σu * (c - c * 1)) - c * ((Real.sqrt (c ^ 2 - 1))⁻¹ * (σu * (1 - c * c))))) =
    σu * σv * c
  field_simp [(Real.sqrt_pos.mpr hc2).ne']
  rw [Real.sq_sqrt hc2.le]; ring

private lemma ultraparallel_sign_prod {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    (if 0 < (v - lorentzForm u v • u).1 then (1 : ℝ) else -1) *
      (if 0 < (u - lorentzForm u v • v).1 then (1 : ℝ) else -1) * lorentzForm u v =
      -|lorentzForm u v| := by
  set c := lorentzForm u v
  set σu : ℝ := if 0 < (v - c • u).1 then 1 else -1
  set σv : ℝ := if 0 < (u - c • v).1 then 1 else -1
  have hle : σu * σv * c ≤ -1 :=
    (lorentzForm_ultraparallelFeet_eq h) ▸ lorentzForm_le_neg_one _ _
  have habs : |σu * σv * c| = |c| := by
    have h1 : |σu| = 1 := by dsimp only [σu]; split_ifs <;> norm_num
    have h2 : |σv| = 1 := by dsimp only [σv]; split_ifs <;> norm_num
    rw [abs_mul, abs_mul, h1, h2, one_mul, one_mul]
  rw [← habs, abs_of_neg (by linarith), neg_neg]

/-- Hyperbolic cosine of the distance between the common perpendicular feet equals
`|lorentzForm u v|`. -/
theorem cosh_hyperboloidDist_ultraparallelFeet {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    Real.cosh (hyperboloidDist (ultraparallelFootLeft h) (ultraparallelFootRight h)) =
      |lorentzForm u v| := by
  rw [cosh_hyperboloidDist, lorentzForm_ultraparallelFeet_eq h, ultraparallel_sign_prod h, neg_neg]

/-- Exact common-perpendicular distance `hyperboloidDist p q = arcosh |lorentzForm u v|`. -/
theorem hyperboloidDist_ultraparallelFeet {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    hyperboloidDist (ultraparallelFootLeft h) (ultraparallelFootRight h) =
      Real.arcosh |lorentzForm u v| := by
  rw [← cosh_hyperboloidDist_ultraparallelFeet h,
    Real.arcosh_cosh (hyperboloidDist_nonneg _ _)]

/-- The common perpendicular feet realize the global minimum distance between
`hyperboloidGeodesic u` and `hyperboloidGeodesic v`. -/
theorem hyperboloidDist_ultraparallelFeet_le {u v : ℝ × E} (h : AreUltraparallelPolar u v)
    {p q : hyperboloid E} (hp : p ∈ hyperboloidGeodesic u) (hq : q ∈ hyperboloidGeodesic v) :
    hyperboloidDist (ultraparallelFootLeft h) (ultraparallelFootRight h) ≤ hyperboloidDist p q := by
  have hle := abs_lorentzForm_le_cosh_hyperboloidDist_of_mem_geodesic h.1 h.2.1 hp hq
  rw [← cosh_hyperboloidDist_ultraparallelFeet h] at hle
  have habs := Real.cosh_le_cosh.mp hle
  rwa [abs_of_nonneg (hyperboloidDist_nonneg _ _),
    abs_of_nonneg (hyperboloidDist_nonneg _ _)] at habs

/-- `ultraparallelFootLeft h` is the orthogonal projection of `ultraparallelFootRight h` onto
`hyperboloidGeodesic u`. -/
theorem geodesicProj_ultraparallelFootRight {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    geodesicProj h.1 (ultraparallelFootRight h) = ultraparallelFootLeft h := by
  have h1 := hyperboloidDist_geodesicProj_le h.1 (ultraparallelFootRight h)
    (ultraparallelFootLeft_mem_geodesic h)
  have h2 := hyperboloidDist_ultraparallelFeet_le h
    (geodesicProj_mem_hyperboloidGeodesic h.1 (ultraparallelFootRight h))
    (ultraparallelFootRight_mem_geodesic h)
  rw [hyperboloidDist_comm (ultraparallelFootLeft h),
    hyperboloidDist_comm (geodesicProj h.1 (ultraparallelFootRight h))] at h2
  have heq : hyperboloidDist (ultraparallelFootRight h) (ultraparallelFootLeft h) =
      hyperboloidDist (ultraparallelFootRight h) (geodesicProj h.1 (ultraparallelFootRight h)) :=
    le_antisymm h2 h1
  exact ((hyperboloidDist_eq_hyperboloidDist_geodesicProj_iff h.1 (ultraparallelFootRight h)
    (ultraparallelFootLeft_mem_geodesic h)).mp heq).symm

/-- `ultraparallelFootRight h` is the orthogonal projection of `ultraparallelFootLeft h` onto
`hyperboloidGeodesic v`. -/
theorem geodesicProj_ultraparallelFootLeft {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    geodesicProj h.2.1 (ultraparallelFootLeft h) = ultraparallelFootRight h :=
  geodesicProj_ultraparallelFootRight h.symm

private lemma exists_mem_hyperboloidHalfSpace {u : ℝ × E} (hu : IsSpacelikeUnit u) :
    (hyperboloidHalfSpace u).Nonempty := by
  have h0 : ((1 : ℝ), (0 : E)) ∈ hyperboloid E := by
    rw [mem_hyperboloid, minkowskiNormSq_def]; simp
  exact ⟨geodesicProj hu ⟨(1, 0), h0⟩,
    hyperboloidGeodesic_subset_halfSpace u (geodesicProj_mem_hyperboloidGeodesic hu _)⟩

private lemma exists_notMem_hyperboloidHalfSpace {u : ℝ × E} (hu : IsSpacelikeUnit u) :
    ∃ p : hyperboloid E, p ∉ hyperboloidHalfSpace u := by
  have h0 : ((1 : ℝ), (0 : E)) ∈ hyperboloid E := by
    rw [mem_hyperboloid, minkowskiNormSq_def]; simp
  let q : hyperboloid E := geodesicProj hu ⟨(1, 0), h0⟩
  have hqu : lorentzForm (q : ℝ × E) u = 0 :=
    mem_hyperboloidGeodesic.mp (geodesicProj_mem_hyperboloidGeodesic hu _)
  have hu_t : u ∈ tangent q := by
    rw [mem_tangent]; rw [lorentzForm_apply] at hqu; linarith
  let p : HyperboloidSpace E :=
    HyperboloidSpace.geodesicLine (HyperboloidSpace.ofHyperboloid q) ⟨u, hu_t⟩
      (isSpacelikeUnit_iff.mp hu) 1
  refine ⟨p.toHyperboloid, ?_⟩
  rw [mem_hyperboloidHalfSpace, not_le]
  have hp : (p.toHyperboloid : ℝ × E) = Real.cosh 1 • (q : ℝ × E) + Real.sinh 1 • u := by
    simpa [p] using HyperboloidSpace.val_geodesicLine (HyperboloidSpace.ofHyperboloid q)
      ⟨u, hu_t⟩ (isSpacelikeUnit_iff.mp hu) 1
  rw [hp, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, hqu, isSpacelikeUnit_iff.mp hu]
  simp only [mul_zero, mul_one, zero_add]
  exact Real.sinh_pos_iff.mpr zero_lt_one

private lemma ultraparallel_halfSpace_cases {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    (1 < lorentzForm u v →
      hyperboloidHalfSpace u ⊆ hyperboloidHalfSpace v ∨
        hyperboloidHalfSpace v ⊆ hyperboloidHalfSpace u) ∧
    (lorentzForm u v < -1 →
      Disjoint (hyperboloidHalfSpace u) (hyperboloidHalfSpace v) ∨
        hyperboloidHalfSpace u ∪ hyperboloidHalfSpace v = Set.univ) := by
  set c := lorentzForm u v
  set σu : ℝ := if 0 < (v - c • u).1 then 1 else -1
  set σv : ℝ := if 0 < (u - c • v).1 then 1 else -1
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith [sq_abs c, h.2.2]
  have hs_pos : 0 < Real.sqrt (c ^ 2 - 1) := Real.sqrt_pos.mpr hc2
  have hprod : σu * σv * c = -|c| := ultraparallel_sign_prod h
  have hineq_u : ∀ x : hyperboloid E,
      σu * (lorentzForm (x : ℝ × E) v - c * lorentzForm (x : ℝ × E) u) < 0 := fun x ↦ by
    have hle := lorentzForm_le_neg_one x (ultraparallelFootLeft h)
    rw [ultraparallelFootLeft_def] at hle
    simp only [map_smul, map_sub, smul_eq_mul] at hle
    have hneg : (Real.sqrt (c ^ 2 - 1))⁻¹ *
        (σu * (lorentzForm (x : ℝ × E) v - c * lorentzForm (x : ℝ × E) u)) < 0 := by linarith
    exact (mul_neg_iff.mp hneg).resolve_right (fun hc ↦ (inv_pos.mpr hs_pos).not_gt hc.1) |>.2
  have hineq_v : ∀ x : hyperboloid E,
      σv * (lorentzForm (x : ℝ × E) u - c * lorentzForm (x : ℝ × E) v) < 0 := fun x ↦ by
    have hle := lorentzForm_le_neg_one x (ultraparallelFootRight h)
    rw [ultraparallelFootRight_def, ultraparallelFootLeft_def] at hle
    simp only [lorentzForm_comm v u, map_smul, map_sub, smul_eq_mul] at hle
    have hneg : (Real.sqrt (c ^ 2 - 1))⁻¹ *
        (σv * (lorentzForm (x : ℝ × E) u - c * lorentzForm (x : ℝ × E) v)) < 0 := by linarith
    exact (mul_neg_iff.mp hneg).resolve_right (fun hc ↦ (inv_pos.mpr hs_pos).not_gt hc.1) |>.2
  have hσu_cases : σu = 1 ∨ σu = -1 := by dsimp only [σu]; split_ifs <;> simp
  have hσv_cases : σv = 1 ∨ σv = -1 := by dsimp only [σv]; split_ifs <;> simp
  constructor
  · intro hc_gt
    rw [abs_of_pos (by linarith)] at hprod
    rcases hσu_cases with h1 | h1
    · refine Or.inl fun x hx ↦ ?_
      have hx' := hineq_u x; rw [h1, one_mul] at hx'
      rw [mem_hyperboloidHalfSpace] at hx ⊢; nlinarith
    · have h2 : σv = 1 := by
        rcases hσv_cases with hv1 | hv1
        · exact hv1
        · rw [h1, hv1] at hprod; linarith
      refine Or.inr fun x hx ↦ ?_
      have hx' := hineq_v x; rw [h2, one_mul] at hx'
      rw [mem_hyperboloidHalfSpace] at hx ⊢; nlinarith
  · intro hc_lt
    rcases hσu_cases with h1 | h1
    · refine Or.inr ?_
      rw [Set.eq_univ_iff_forall]
      intro x
      have hx' := hineq_u x; rw [h1, one_mul] at hx'
      by_cases hxu : lorentzForm (x : ℝ × E) u ≤ 0
      · exact Or.inl hxu
      · exact Or.inr (by rw [mem_hyperboloidHalfSpace]; nlinarith [not_le.mp hxu])
    · refine Or.inl (disjoint_left.mpr fun x hxu hxv ↦ ?_)
      have hx' := hineq_u x; rw [h1] at hx'
      rw [mem_hyperboloidHalfSpace] at hxu hxv; nlinarith

private lemma not_subset_and_disjoint_or_union_univ {u v : ℝ × E}
    (hu : IsSpacelikeUnit u) (hv : IsSpacelikeUnit v) :
    ¬ ((hyperboloidHalfSpace u ⊆ hyperboloidHalfSpace v ∨
        hyperboloidHalfSpace v ⊆ hyperboloidHalfSpace u) ∧
      (Disjoint (hyperboloidHalfSpace u) (hyperboloidHalfSpace v) ∨
        hyperboloidHalfSpace u ∪ hyperboloidHalfSpace v = Set.univ)) := by
  rintro ⟨hsub | hsub, hdisj | huniv⟩
  · obtain ⟨p, hp⟩ := exists_mem_hyperboloidHalfSpace hu
    exact disjoint_left.mp hdisj hp (hsub hp)
  · obtain ⟨p, hp⟩ := exists_notMem_hyperboloidHalfSpace hv
    have hmem : p ∈ hyperboloidHalfSpace u ∪ hyperboloidHalfSpace v := by rw [huniv]; trivial
    exact hmem.elim (fun h ↦ hp (hsub h)) hp
  · obtain ⟨p, hp⟩ := exists_mem_hyperboloidHalfSpace hv
    exact disjoint_right.mp hdisj hp (hsub hp)
  · obtain ⟨p, hp⟩ := exists_notMem_hyperboloidHalfSpace hu
    have hmem : p ∈ hyperboloidHalfSpace u ∪ hyperboloidHalfSpace v := by rw [huniv]; trivial
    exact hmem.elim hp (fun h ↦ hp (hsub h))

/-- **Exact half-space sign criterion (nested case)**: for ultraparallel polar normals `u, v`,
`1 < lorentzForm u v` holds if and only if one closed half-space is contained in the other. -/
theorem one_lt_lorentzForm_iff_halfSpace_subset {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    1 < lorentzForm u v ↔
      hyperboloidHalfSpace u ⊆ hyperboloidHalfSpace v ∨
        hyperboloidHalfSpace v ⊆ hyperboloidHalfSpace u := by
  have hcases := ultraparallel_halfSpace_cases h
  refine ⟨hcases.1, fun hsub ↦ ?_⟩
  rcases lt_or_gt_of_ne (show lorentzForm u v ≠ 0 by
      intro h0; have := h.2.2; rw [h0, abs_zero] at this; norm_num at this) with hneg | hpos
  · have hlt : lorentzForm u v < -1 := by
      have := h.2.2; rw [abs_of_neg hneg] at this; linarith
    exact (not_subset_and_disjoint_or_union_univ h.1 h.2.1 ⟨hsub, hcases.2 hlt⟩).elim
  · have := h.2.2; rwa [abs_of_pos hpos] at this

/-- **Exact half-space sign criterion (disjoint / covering case)**: for ultraparallel polar normals
`u, v`, `lorentzForm u v < -1` holds if and only if the two closed half-spaces are either disjoint
or cover all of `hyperboloid E`. -/
theorem lorentzForm_lt_neg_one_iff_disjoint_or_union_univ {u v : ℝ × E}
    (h : AreUltraparallelPolar u v) :
    lorentzForm u v < -1 ↔
      Disjoint (hyperboloidHalfSpace u) (hyperboloidHalfSpace v) ∨
        hyperboloidHalfSpace u ∪ hyperboloidHalfSpace v = Set.univ := by
  have hcases := ultraparallel_halfSpace_cases h
  refine ⟨hcases.2, fun hdu ↦ ?_⟩
  rcases lt_or_gt_of_ne (show lorentzForm u v ≠ 0 by
      intro h0; have := h.2.2; rw [h0, abs_zero] at this; norm_num at this) with hneg | hpos
  · have := h.2.2; rw [abs_of_neg hneg] at this; linarith
  · have hgt : 1 < lorentzForm u v := by
      have := h.2.2; rwa [abs_of_pos hpos] at this
    exact (not_subset_and_disjoint_or_union_univ h.1 h.2.1 ⟨hcases.1 hgt, hdu⟩).elim

end MutualPosition

/-! ### 3. Point-to-hyperplane distance on the hyperboloid and Beltrami–Klein ball -/

section PointToHyperplane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On `hyperboloid E`, if `p ∈ hyperboloidHalfSpace v` (i.e. `lorentzForm p v ≤ 0`), then
`sinh d(p, π_v(p)) = -lorentzForm p v`. -/
theorem sinh_hyperboloidDist_geodesicProj_of_nonpos {v : ℝ × E} (hv : IsSpacelikeUnit v)
    {p : hyperboloid E} (hpv : lorentzForm (p : ℝ × E) v ≤ 0) :
    Real.sinh (hyperboloidDist p (geodesicProj hv p)) = -lorentzForm (p : ℝ × E) v := by
  rw [sinh_hyperboloidDist_geodesicProj hv p, abs_of_nonpos hpv]

/-- On `KleinBall E`, `sinh d(x, Π_v) = |lorentzForm (1, x) v| / √(1 - ‖x‖²)`. -/
theorem sinh_hyperboloidDist_geodesicProj_kleinBall {v : ℝ × E} (hv : IsSpacelikeUnit v)
    (x : KleinBall E) :
    Real.sinh (hyperboloidDist (hyperboloidToKlein.symm x).toHyperboloid
      (geodesicProj hv (hyperboloidToKlein.symm x).toHyperboloid)) =
      |lorentzForm ((1 : ℝ), x.toBall.val) v| / Real.sqrt (1 - ‖x.toBall.val‖ ^ 2) := by
  rw [sinh_hyperboloidDist_geodesicProj hv, val_hyperboloidToKlein_symm]
  have hs_pos : 0 < Real.sqrt (1 - ‖x.toBall.val‖ ^ 2) := Real.sqrt_pos.mpr x.one_sub_norm_sq_pos
  have hsmul : ((Real.sqrt (1 - ‖x.toBall.val‖ ^ 2))⁻¹,
      (Real.sqrt (1 - ‖x.toBall.val‖ ^ 2))⁻¹ • x.toBall.val) =
      (Real.sqrt (1 - ‖x.toBall.val‖ ^ 2))⁻¹ • ((1 : ℝ), x.toBall.val) := by
    apply Prod.ext <;> simp
  rw [hsmul, map_smul, smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hs_pos,
    inv_mul_eq_div]

/-- On `KleinBall E`, if `x ∈ kleinHalfSpace v`, then
`sinh d(x, Π_v) = -lorentzForm (1, x) v / √(1 - ‖x‖²)`. -/
theorem sinh_hyperboloidDist_geodesicProj_kleinBall_of_nonpos {v : ℝ × E} (hv : IsSpacelikeUnit v)
    {x : KleinBall E} (hxv : lorentzForm ((1 : ℝ), x.toBall.val) v ≤ 0) :
    Real.sinh (hyperboloidDist (hyperboloidToKlein.symm x).toHyperboloid
      (geodesicProj hv (hyperboloidToKlein.symm x).toHyperboloid)) =
      -lorentzForm ((1 : ℝ), x.toBall.val) v / Real.sqrt (1 - ‖x.toBall.val‖ ^ 2) := by
  rw [sinh_hyperboloidDist_geodesicProj_kleinBall hv x, abs_of_nonpos hxv]

end PointToHyperplane

/-! ### 4. Generalized four-face Lorentzian Gram duality in dimension `3` -/

section GramDuality

variable (n : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3))

/-- Matrix whose rows are the ambient coordinates of the four normal vectors `n`. -/
def normalCoordMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦ ambientCoord (n i) j

lemma normalCoordMatrix_def : normalCoordMatrix n = fun i j ↦ ambientCoord (n i) j := by rfl

@[simp, grind =]
lemma normalCoordMatrix_apply (i j : Fin 4) :
    normalCoordMatrix n i j = ambientCoord (n i) j := by rfl

/-- Symmetric `4 × 4` Lorentzian Gram matrix `(lorentzForm (n i) (n j))`. -/
noncomputable def normalGramMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦ lorentzForm (n i) (n j)

lemma normalGramMatrix_def : normalGramMatrix n = fun i j ↦ lorentzForm (n i) (n j) := by rfl

@[simp, grind =]
lemma normalGramMatrix_apply (i j : Fin 4) :
    normalGramMatrix n i j = lorentzForm (n i) (n j) := by rfl

/-- `normalGramMatrix n` is symmetric. -/
theorem isSymm_normalGramMatrix : (normalGramMatrix n).IsSymm := by
  ext i j; exact lorentzForm_comm (n j) (n i)

/-- Gram factorization of `normalGramMatrix n` via `normalCoordMatrix n` and `lorentzDiag 3`. -/
theorem normalGramMatrix_eq_neg_mul_lorentzDiag :
    normalGramMatrix n =
      -(normalCoordMatrix n * lorentzDiag 3 * (normalCoordMatrix n)ᵀ) := by
  ext i j
  rw [normalGramMatrix_apply, Matrix.neg_apply, ← neg_eq_iff_eq_neg,
    ← dotProduct_lorentzDiag_mulVec, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mulVec, dotProduct, Matrix.mul_apply]

/-- Determinant formula `(normalGramMatrix n).det = -(normalCoordMatrix n).det ^ 2`. -/
theorem det_normalGramMatrix :
    (normalGramMatrix n).det = -(normalCoordMatrix n).det ^ 2 := by
  rw [normalGramMatrix_eq_neg_mul_lorentzDiag, det_neg, Fintype.card_fin, det_mul, det_mul,
    det_transpose, det_lorentzDiag]
  norm_num; ring

variable {n}

/-- Four ambient vectors in `ℝ × EuclideanSpace ℝ (Fin 3)` are linearly independent iff
`(normalCoordMatrix n).det ≠ 0`. -/
theorem linearIndependent_iff_det_normalCoordMatrix_ne_zero :
    LinearIndependent ℝ n ↔ (normalCoordMatrix n).det ≠ 0 := by
  have hrow : ((ambientCoordEquiv 3).toLinearMap ∘ n) = (normalCoordMatrix n).row := by
    ext i j; simp [normalCoordMatrix_apply]
  rw [← LinearMap.linearIndependent_iff (ambientCoordEquiv 3).toLinearMap
      (LinearMap.ker_eq_bot.mpr (ambientCoordEquiv 3).injective), hrow,
    Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- For four linearly independent vectors in `ℝ × EuclideanSpace ℝ (Fin 3)`, the Lorentzian Gram
determinant is strictly negative. -/
theorem det_normalGramMatrix_neg (hn : LinearIndependent ℝ n) :
    (normalGramMatrix n).det < 0 := by
  have hne := linearIndependent_iff_det_normalCoordMatrix_ne_zero.mp hn
  rw [det_normalGramMatrix]
  exact neg_lt_zero.mpr (sq_pos_of_ne_zero hne)

variable (n)

/-- The `i`-th **Lorentz-dual vertex vector** of the four normals `n`, uniquely characterized when
`n` is linearly independent by `lorentzForm (dualFaceVec n i) (n j) = if i = j then -1 else 0`. -/
noncomputable def dualFaceVec (i : Fin 4) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (ambientCoordEquiv 3).symm (fun k ↦ (lorentzDiag 3 * (normalCoordMatrix n)⁻¹) k i)

lemma dualFaceVec_def (i : Fin 4) :
    dualFaceVec n i =
      (ambientCoordEquiv 3).symm (fun k ↦ (lorentzDiag 3 * (normalCoordMatrix n)⁻¹) k i) := by rfl

lemma ambientCoord_dualFaceVec (i : Fin 4) :
    ambientCoord (dualFaceVec n i) = fun k ↦ (lorentzDiag 3 * (normalCoordMatrix n)⁻¹) k i := by
  rw [dualFaceVec_def, ← ambientCoordEquiv_apply, LinearEquiv.apply_symm_apply]

private lemma lorentzDiag_mulVec_dualFaceCol (i : Fin 4) :
    lorentzDiag 3 *ᵥ (fun k ↦ (lorentzDiag 3 * (normalCoordMatrix n)⁻¹) k i) =
      fun m ↦ (normalCoordMatrix n)⁻¹ m i := by
  ext m
  simpa [mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun
    (by rw [← Matrix.mul_assoc, lorentzDiag_mul_self, Matrix.one_mul] :
      lorentzDiag 3 * (lorentzDiag 3 * (normalCoordMatrix n)⁻¹) =
        (normalCoordMatrix n)⁻¹) m) i

variable {n}

/-- Pairing `dualFaceVec n i` with `n j` gives `-1` if `i = j` and `0` otherwise. -/
theorem lorentzForm_dualFaceVec_normal (hn : LinearIndependent ℝ n) (i j : Fin 4) :
    lorentzForm (dualFaceVec n i) (n j) = if i = j then -1 else 0 := by
  have hdet := linearIndependent_iff_det_normalCoordMatrix_ne_zero.mp hn
  have hneg : -lorentzForm (dualFaceVec n i) (n j) = if i = j then 1 else 0 := by
    rw [lorentzForm_comm, ← dotProduct_lorentzDiag_mulVec,
      ambientCoord_dualFaceVec, lorentzDiag_mulVec_dualFaceCol]
    change (normalCoordMatrix n * (normalCoordMatrix n)⁻¹) j i = _
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  by_cases h : i = j <;> simp only [h, ↓reduceIte] at hneg ⊢ <;> linarith

/-- Uniqueness of `dualFaceVec n i` from its Lorentz pairings with `n 0, n 1, n 2, n 3`. -/
theorem dualFaceVec_eq_of_lorentzForm (hn : LinearIndependent ℝ n) {i : Fin 4}
    {u : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ j : Fin 4, lorentzForm u (n j) = if i = j then -1 else 0) :
    u = dualFaceVec n i := (ambientCoordEquiv 3).injective <| by
  have hdet := linearIndependent_iff_det_normalCoordMatrix_ne_zero.mp hn
  have hzero :
      normalCoordMatrix n *ᵥ (lorentzDiag 3 *ᵥ ambientCoord (u - dualFaceVec n i)) = 0 := by
    ext j
    change dotProduct (ambientCoord (n j)) (lorentzDiag 3 *ᵥ ambientCoord (u - dualFaceVec n i)) = 0
    rw [dotProduct_lorentzDiag_mulVec, lorentzForm_comm, map_sub, sub_apply,
      hu j, lorentzForm_dualFaceVec_normal hn i j, sub_self, neg_zero]
  have h1 := congrArg ((normalCoordMatrix n)⁻¹ *ᵥ ·) hzero
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    one_mulVec, mulVec_zero] at h1
  have h2 := congrArg (lorentzDiag 3 *ᵥ ·) h1
  rw [mulVec_mulVec, lorentzDiag_mul_self, one_mulVec, mulVec_zero] at h2
  rw [ambientCoordEquiv_apply, ambientCoordEquiv_apply]
  exact sub_eq_zero.mp (by rwa [← ambientCoordEquiv_apply, map_sub, ambientCoordEquiv_apply,
    ambientCoordEquiv_apply] at h2)

/-- Inverse of `normalGramMatrix n` via `(normalCoordMatrix n)⁻¹` and `lorentzDiag 3`. -/
theorem inv_normalGramMatrix_eq (hn : LinearIndependent ℝ n) :
    (normalGramMatrix n)⁻¹ =
      -((normalCoordMatrix n)⁻¹ᵀ * lorentzDiag 3 * (normalCoordMatrix n)⁻¹) := by
  have hU := isUnit_iff_ne_zero.mpr (linearIndependent_iff_det_normalCoordMatrix_ne_zero.mp hn)
  refine inv_eq_right_inv ?_
  rw [normalGramMatrix_eq_neg_mul_lorentzDiag, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  calc _ = normalCoordMatrix n * lorentzDiag 3 *
            ((normalCoordMatrix n)ᵀ * (normalCoordMatrix n)⁻¹ᵀ) *
            (lorentzDiag 3 * (normalCoordMatrix n)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = normalCoordMatrix n * (lorentzDiag 3 * lorentzDiag 3) * (normalCoordMatrix n)⁻¹ := by
        rw [← transpose_mul, nonsing_inv_mul _ hU, transpose_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [lorentzDiag_mul_self, Matrix.mul_one, mul_nonsing_inv _ hU]

/-- **Generalized Lorentzian Gram duality**:
`lorentzForm (dualFaceVec n i) (dualFaceVec n j) = G.cofactor i j / G.det`. -/
theorem lorentzForm_dualFaceVec_dualFaceVec (hn : LinearIndependent ℝ n) (i j : Fin 4) :
    lorentzForm (dualFaceVec n i) (dualFaceVec n j) =
      (normalGramMatrix n).cofactor i j / (normalGramMatrix n).det := by
  have hinv : lorentzForm (dualFaceVec n i) (dualFaceVec n j) = (normalGramMatrix n)⁻¹ i j := by
    rw [inv_normalGramMatrix_eq hn, Matrix.neg_apply, ← neg_eq_iff_eq_neg,
      ← dotProduct_lorentzDiag_mulVec, ambientCoord_dualFaceVec, ambientCoord_dualFaceVec,
      lorentzDiag_mulVec_dualFaceCol]
    change ∑ m, (lorentzDiag 3 * (normalCoordMatrix n)⁻¹) m i * (normalCoordMatrix n)⁻¹ m j = _
    simp only [← transpose_apply (lorentzDiag 3 * (normalCoordMatrix n)⁻¹) i,
      transpose_mul, lorentzDiag_transpose]
    rfl
  rw [hinv, inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    ← Matrix.cofactor_eq_adjugate_of_isSymm (isSymm_normalGramMatrix n), div_eq_inv_mul]

/-- **Vertex-type classification (proper / timelike)**:
`dualFaceVec n i` is timelike if and only if `0 < (normalGramMatrix n).cofactor i i`. -/
theorem lorentzForm_dualFaceVec_self_neg_iff (hn : LinearIndependent ℝ n) (i : Fin 4) :
    lorentzForm (dualFaceVec n i) (dualFaceVec n i) < 0 ↔
      0 < (normalGramMatrix n).cofactor i i := by
  rw [lorentzForm_dualFaceVec_dualFaceVec hn i i, div_lt_iff_of_neg (det_normalGramMatrix_neg hn),
    zero_mul]

/-- **Vertex-type classification (ideal / null)**:
`dualFaceVec n i` is null if and only if `(normalGramMatrix n).cofactor i i = 0`. -/
theorem lorentzForm_dualFaceVec_self_eq_zero_iff (hn : LinearIndependent ℝ n) (i : Fin 4) :
    lorentzForm (dualFaceVec n i) (dualFaceVec n i) = 0 ↔
      (normalGramMatrix n).cofactor i i = 0 := by
  rw [lorentzForm_dualFaceVec_dualFaceVec hn i i, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (det_normalGramMatrix_neg hn).ne, Or.inl⟩

/-- **Vertex-type classification (ultra-ideal / spacelike)**:
`dualFaceVec n i` is spacelike if and only if `(normalGramMatrix n).cofactor i i < 0`. -/
theorem lorentzForm_dualFaceVec_self_pos_iff (hn : LinearIndependent ℝ n) (i : Fin 4) :
    0 < lorentzForm (dualFaceVec n i) (dualFaceVec n i) ↔
      (normalGramMatrix n).cofactor i i < 0 := by
  rw [lorentzForm_dualFaceVec_dualFaceVec hn i i, lt_div_iff_of_neg (det_normalGramMatrix_neg hn),
    zero_mul]

/-- **Normalized proper–proper dual pairing**: if `dualFaceVec n i` and `dualFaceVec n j` are
future-pointing timelike (`0 < cᵢᵢ, 0 < cⱼⱼ`) with hyperboloid normalizations `vᵢ, vⱼ`, then
`cosh d(vᵢ, vⱼ) = cᵢⱼ / √(cᵢᵢ cⱼⱼ)`. -/
theorem cosh_hyperboloidDist_properDual (hn : LinearIndependent ℝ n) {i j : Fin 4}
    (hci : 0 < (normalGramMatrix n).cofactor i i) (hcj : 0 < (normalGramMatrix n).cofactor j j)
    {vi vj : hyperboloid (EuclideanSpace ℝ (Fin 3))}
    (hvi : (vi : ℝ × EuclideanSpace ℝ (Fin 3)) =
      (Real.sqrt ((normalGramMatrix n).cofactor i i / -(normalGramMatrix n).det))⁻¹ •
        dualFaceVec n i)
    (hvj : (vj : ℝ × EuclideanSpace ℝ (Fin 3)) =
      (Real.sqrt ((normalGramMatrix n).cofactor j j / -(normalGramMatrix n).det))⁻¹ •
        dualFaceVec n j) :
    Real.cosh (hyperboloidDist vi vj) =
      (normalGramMatrix n).cofactor i j /
        Real.sqrt ((normalGramMatrix n).cofactor i i * (normalGramMatrix n).cofactor j j) := by
  have hD : 0 < -(normalGramMatrix n).det := neg_pos.mpr (det_normalGramMatrix_neg hn)
  rw [cosh_hyperboloidDist, hvi, hvj]
  simp only [map_smul, smul_apply, smul_eq_mul, lorentzForm_dualFaceVec_dualFaceVec hn i j,
    Real.sqrt_div hci.le, Real.sqrt_div hcj.le, Real.sqrt_mul hci.le]
  field_simp [(Real.sqrt_pos.mpr hci).ne', (Real.sqrt_pos.mpr hcj).ne',
    (Real.sqrt_pos.mpr hD).ne', (det_normalGramMatrix_neg hn).ne]
  rw [Real.sq_sqrt hD.le]; ring

/-- **Normalized ultra-ideal–proper dual pairing**: if `dualFaceVec n i` is spacelike (`cᵢᵢ < 0`)
with unit normal `uᵢ` and `dualFaceVec n j` is future-pointing timelike (`0 < cⱼⱼ`) with
hyperboloid point `vⱼ`, then `sinh d(vⱼ, Π_{uᵢ}) = |cᵢⱼ| / √(-cᵢᵢ cⱼⱼ)`. -/
theorem sinh_hyperboloidDist_ultraIdealProperDual (hn : LinearIndependent ℝ n) {i j : Fin 4}
    (hci : (normalGramMatrix n).cofactor i i < 0) (hcj : 0 < (normalGramMatrix n).cofactor j j)
    {ui : ℝ × EuclideanSpace ℝ (Fin 3)} (hui_unit : IsSpacelikeUnit ui)
    (hui : ui = (Real.sqrt (-(normalGramMatrix n).cofactor i i / -(normalGramMatrix n).det))⁻¹ •
      dualFaceVec n i)
    {vj : hyperboloid (EuclideanSpace ℝ (Fin 3))}
    (hvj : (vj : ℝ × EuclideanSpace ℝ (Fin 3)) =
      (Real.sqrt ((normalGramMatrix n).cofactor j j / -(normalGramMatrix n).det))⁻¹ •
        dualFaceVec n j) :
    Real.sinh (hyperboloidDist vj (geodesicProj hui_unit vj)) =
      |(normalGramMatrix n).cofactor i j| /
        Real.sqrt (-(normalGramMatrix n).cofactor i i * (normalGramMatrix n).cofactor j j) := by
  have hD : 0 < -(normalGramMatrix n).det := neg_pos.mpr (det_normalGramMatrix_neg hn)
  have hni : 0 < -(normalGramMatrix n).cofactor i i := neg_pos.mpr hci
  rw [sinh_hyperboloidDist_geodesicProj hui_unit vj, lorentzForm_comm, hui, hvj]
  simp only [map_smul, smul_apply, smul_eq_mul, lorentzForm_dualFaceVec_dualFaceVec hn i j,
    Real.sqrt_div hni.le, Real.sqrt_div hcj.le, Real.sqrt_mul hni.le]
  have hval :
      (Real.sqrt ((normalGramMatrix n).cofactor j j) / Real.sqrt (-(normalGramMatrix n).det))⁻¹ *
        ((Real.sqrt (-(normalGramMatrix n).cofactor i i) /
            Real.sqrt (-(normalGramMatrix n).det))⁻¹ *
          ((normalGramMatrix n).cofactor i j / (normalGramMatrix n).det)) =
        -((normalGramMatrix n).cofactor i j /
          (Real.sqrt (-(normalGramMatrix n).cofactor i i) *
            Real.sqrt ((normalGramMatrix n).cofactor j j))) := by
    field_simp [(Real.sqrt_pos.mpr hni).ne', (Real.sqrt_pos.mpr hcj).ne',
      (Real.sqrt_pos.mpr hD).ne', (det_normalGramMatrix_neg hn).ne]
    rw [Real.sq_sqrt hD.le]; ring
  rw [hval, abs_neg, abs_div, abs_of_pos (mul_pos (Real.sqrt_pos.mpr hni) (Real.sqrt_pos.mpr hcj))]

/-- **Normalized ultra-ideal–ultra-ideal dual pairing**: if `cᵢᵢ < 0` and `cⱼⱼ < 0` with normalized
unit spacelike normals `uᵢ, uⱼ`, then `lorentzForm uᵢ uⱼ = -cᵢⱼ / √(cᵢᵢ cⱼⱼ)`. -/
theorem lorentzForm_ultraIdealDual (hn : LinearIndependent ℝ n) {i j : Fin 4}
    (hci : (normalGramMatrix n).cofactor i i < 0) (hcj : (normalGramMatrix n).cofactor j j < 0)
    {ui uj : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hui : ui = (Real.sqrt (-(normalGramMatrix n).cofactor i i / -(normalGramMatrix n).det))⁻¹ •
      dualFaceVec n i)
    (huj : uj = (Real.sqrt (-(normalGramMatrix n).cofactor j j / -(normalGramMatrix n).det))⁻¹ •
      dualFaceVec n j) :
    lorentzForm ui uj =
      -(normalGramMatrix n).cofactor i j /
        Real.sqrt ((normalGramMatrix n).cofactor i i * (normalGramMatrix n).cofactor j j) := by
  have hD : 0 < -(normalGramMatrix n).det := neg_pos.mpr (det_normalGramMatrix_neg hn)
  have hni : 0 < -(normalGramMatrix n).cofactor i i := neg_pos.mpr hci
  have hnj : 0 < -(normalGramMatrix n).cofactor j j := neg_pos.mpr hcj
  have hprod : (normalGramMatrix n).cofactor i i * (normalGramMatrix n).cofactor j j =
      (-(normalGramMatrix n).cofactor i i) * (-(normalGramMatrix n).cofactor j j) := by ring
  rw [hui, huj, hprod]
  simp only [map_smul, smul_apply, smul_eq_mul, lorentzForm_dualFaceVec_dualFaceVec hn i j,
    Real.sqrt_div hni.le, Real.sqrt_div hnj.le, Real.sqrt_mul hni.le]
  field_simp [(Real.sqrt_pos.mpr hni).ne', (Real.sqrt_pos.mpr hnj).ne',
    (Real.sqrt_pos.mpr hD).ne', (det_normalGramMatrix_neg hn).ne]
  rw [Real.sq_sqrt hD.le]; ring

end GramDuality

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma lorentzForm_fin2 (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm x y = x.2 0 * y.2 0 + x.2 1 * y.2 1 - x.1 * y.1 := by
  rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Sharpness witness for the half-space sign criterion: there exist ultraparallel polar normals
`u, v` with `lorentzForm u v < -1` whose closed half-spaces cover `hyperboloid` and have nonempty
intersection (showing that `lorentzForm u v < -1` does NOT force `Disjoint H_u H_v`). -/
theorem exists_ultraparallel_union_univ_nonempty_inter :
    ∃ u v : ℝ × EuclideanSpace ℝ (Fin 2),
      AreUltraparallelPolar u v ∧ lorentzForm u v < -1 ∧
        hyperboloidHalfSpace u ∪ hyperboloidHalfSpace v = Set.univ ∧
        (hyperboloidHalfSpace u ∩ hyperboloidHalfSpace v).Nonempty := by
  let u : ℝ × EuclideanSpace ℝ (Fin 2) := (0, WithLp.toLp 2 ![-1, 0])
  let v : ℝ × EuclideanSpace ℝ (Fin 2) := (4 / 3, WithLp.toLp 2 ![5 / 3, 0])
  have hu : IsSpacelikeUnit u := by
    rw [isSpacelikeUnit_iff, lorentzForm_fin2]; simp [u]
  have hv : IsSpacelikeUnit v := by
    rw [isSpacelikeUnit_iff, lorentzForm_fin2]; simp [v]; norm_num
  have huv : lorentzForm u v = -5 / 3 := by
    rw [lorentzForm_fin2]; simp [u, v]; norm_num
  have hult : AreUltraparallelPolar u v := ⟨hu, hv, by rw [huv]; norm_num⟩
  have hlt : lorentzForm u v < -1 := by rw [huv]; norm_num
  have h0_mem :
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) ∈ hyperboloid (EuclideanSpace ℝ (Fin 2)) := by
    rw [mem_hyperboloid, minkowskiNormSq_def]; simp
  let p0 : hyperboloid (EuclideanSpace ℝ (Fin 2)) := ⟨(1, 0), h0_mem⟩
  have hp0_u : p0 ∈ hyperboloidHalfSpace u := by
    rw [mem_hyperboloidHalfSpace, lorentzForm_fin2]; simp [p0, u]
  have hp0_v : p0 ∈ hyperboloidHalfSpace v := by
    rw [mem_hyperboloidHalfSpace, lorentzForm_fin2]; simp [p0, v]; norm_num
  have huniv : hyperboloidHalfSpace u ∪ hyperboloidHalfSpace v = Set.univ :=
    ((lorentzForm_lt_neg_one_iff_disjoint_or_union_univ hult).mp hlt).resolve_left
      (fun hd ↦ disjoint_left.mp hd hp0_u hp0_v)
  exact ⟨u, v, hult, hlt, huniv, ⟨p0, hp0_u, hp0_v⟩⟩

/-- Sharpness witness for the Beltrami–Klein point-to-hyperplane distance factor
`(√(1 - ‖x‖²))⁻¹`: at `x = (-1/2, 0)` and `v = (0, (1, 0))`,
`sinh d(x, Π_v) = 1 / √3 ≠ 1/2 = -lorentzForm (1, x) v`. -/
theorem exists_kleinBall_geodesicProj_factor_ne_one :
    ∃ (v : ℝ × EuclideanSpace ℝ (Fin 2)) (hv : IsSpacelikeUnit v)
      (x : KleinBall (EuclideanSpace ℝ (Fin 2))),
      lorentzForm ((1 : ℝ), x.toBall.val) v < 0 ∧
        Real.sinh (hyperboloidDist (hyperboloidToKlein.symm x).toHyperboloid
          (geodesicProj hv (hyperboloidToKlein.symm x).toHyperboloid)) ≠
          -lorentzForm ((1 : ℝ), x.toBall.val) v := by
  let v : ℝ × EuclideanSpace ℝ (Fin 2) := (0, WithLp.toLp 2 ![1, 0])
  have hv : IsSpacelikeUnit v := by rw [isSpacelikeUnit_iff, lorentzForm_fin2]; simp [v]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 0]
  have hw_norm : ‖w‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [w]
  let x : KleinBall (EuclideanSpace ℝ (Fin 2)) :=
    KleinBall.ofBall ⟨w, by rw [mem_ball_zero_iff, hw_norm]; norm_num⟩
  have hpair : lorentzForm ((1 : ℝ), x.toBall.val) v = -1 / 2 := by
    rw [lorentzForm_fin2]; simp [x, w, v]
  refine ⟨v, hv, x, by linarith, ?_⟩
  rw [sinh_hyperboloidDist_geodesicProj_kleinBall_of_nonpos hv (by linarith), hpair]
  have hxn : ‖x.toBall.val‖ = 1 / 2 := hw_norm
  rw [hxn]
  intro heq
  have hsq := congrArg (· ^ 2) heq
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ 2)] at hsq
  norm_num at hsq

/-- Positive witness for generalized four-face Gram duality exhibiting ultra-ideal (`c₀₀ < 0,
c₁₁ < 0`) and proper (`c₂₂ > 0, c₃₃ > 0`) dual vertices simultaneously in dimension `3`. -/
theorem exists_dualFaceVec_vertexTypes :
    ∃ n : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3),
      LinearIndependent ℝ n ∧ (∀ i, IsSpacelikeUnit (n i)) ∧
        (normalGramMatrix n).det < 0 ∧
        0 < lorentzForm (dualFaceVec n 0) (dualFaceVec n 0) ∧
        0 < lorentzForm (dualFaceVec n 1) (dualFaceVec n 1) ∧
        lorentzForm (dualFaceVec n 2) (dualFaceVec n 2) < 0 ∧
        lorentzForm (dualFaceVec n 3) (dualFaceVec n 3) < 0 := by
  let n : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3) :=
    ![(0, WithLp.toLp 2 ![1, 0, 0]),
      (0, WithLp.toLp 2 ![0, 1, 0]),
      (0, WithLp.toLp 2 ![0, 0, -1]),
      (Real.sinh 1, WithLp.toLp 2 ![0, 0, Real.cosh 1])]
  have hlf : ∀ x y : ℝ × EuclideanSpace ℝ (Fin 3),
      lorentzForm x y = x.2 0 * y.2 0 + x.2 1 * y.2 1 + x.2 2 * y.2 2 - x.1 * y.1 := fun x y ↦ by
    rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hunit : ∀ i : Fin 4, IsSpacelikeUnit (n i) := fun i ↦ by
    fin_cases i <;> rw [isSpacelikeUnit_iff, hlf] <;> simp [n]
    linarith [Real.cosh_sq_sub_sinh_sq 1]
  have hG : normalGramMatrix n = Matrix.unitDiagSymm4 0 0 0 0 0 (-Real.cosh 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rw [normalGramMatrix_apply, hlf] <;> simp [n]
    linarith [Real.cosh_sq_sub_sinh_sq 1]
  have hdet_G : (normalGramMatrix n).det = -(Real.sinh 1 ^ 2) := by
    rw [hG, Matrix.det_unitDiagSymm4]; linarith [Real.cosh_sq_sub_sinh_sq 1]
  have hli : LinearIndependent ℝ n := by
    rw [linearIndependent_iff_det_normalCoordMatrix_ne_zero]
    intro h0
    have := det_normalGramMatrix n
    rw [h0, hdet_G] at this
    have hsp : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
    nlinarith
  refine ⟨n, hli, hunit, det_normalGramMatrix_neg hli, ?_, ?_, ?_, ?_⟩
  · rw [lorentzForm_dualFaceVec_self_pos_iff hli, hG, Matrix.cofactor_unitDiagSymm4_zero_zero]
    have hsp : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
    nlinarith [Real.cosh_sq_sub_sinh_sq 1]
  · rw [lorentzForm_dualFaceVec_self_pos_iff hli, hG, Matrix.cofactor_unitDiagSymm4_one_one]
    have hsp : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
    nlinarith [Real.cosh_sq_sub_sinh_sq 1]
  · rw [lorentzForm_dualFaceVec_self_neg_iff hli, hG, Matrix.cofactor_unitDiagSymm4_two_two]
    norm_num
  · rw [lorentzForm_dualFaceVec_self_neg_iff hli, hG, Matrix.cofactor_unitDiagSymm4_three_three]
    norm_num

end Witnesses

end TauCeti.Hyperboloid
