module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

/-!
# Hyperboloid Metric, Ultraparallel Geodesics, and Right-Angled Hyperbolic Hexagons

This module extends `TauCeti.Geometry.Hyperbolic.Hyperboloid.Basic` and
`TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent` with the global metric geometry of the upper
unit hyperboloid over any real inner product space `E`, coordinate-free ultraparallel geodesic
distance bounds, and right-angled hyperbolic hexagon trigonometry via the Lorentzian cross product
in `ℝ × EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `TauCeti.Hyperboloid.lorentzForm_le_neg_one`, `TauCeti.Hyperboloid.lorentzForm_eq_neg_one_iff`,
  `TauCeti.Hyperboloid.hyperboloidDist`, `TauCeti.Hyperboloid.hyperboloidDist_triangle`,
  `TauCeti.Hyperboloid.hyperboloidDist_hyperboloidMap`: reversed Lorentzian Cauchy–Schwarz,
  hyperboloid metric, triangle inequality, and `TauCeti.hyperboloidMap` isometry invariance.
- `TauCeti.Hyperboloid.IsSpacelikeUnit`, `TauCeti.Hyperboloid.isSpacelikeUnit_map_iff`,
  `TauCeti.Hyperboloid.hyperboloidGeodesic`, `TauCeti.Hyperboloid.hyperboloidHalfSpace`,
  `TauCeti.Hyperboloid.abs_lorentzForm_le_cosh_hyperboloidDist_of_mem_geodesic`: unit spacelike
  normals, Lorentz-isometry transfer, totally geodesic hypersurfaces, closed half-spaces, and the
  universal ultraparallel lower bound.
- `TauCeti.Hyperboloid.lorentzCross`, `TauCeti.Hyperboloid.lorentzForm_lorentzCross_lorentzCross`,
  `TauCeti.Hyperboloid.exists_mem_geodesic_eq_abs_lorentzForm`,
  `TauCeti.Hyperboloid.exists_mem_geodesic_hyperboloidDist_eq_arcosh`: Lorentzian cross product in
  `ℝ × EuclideanSpace ℝ (Fin 2)`, Lagrange's Lorentzian identity, and exact common-perpendicular
  realization for ultraparallel geodesics.
- `TauCeti.Hyperboloid.hexagonGram`, `TauCeti.Hyperboloid.det_hexagonGram_neg`,
  `TauCeti.Hyperboloid.hexagonCuffNormal`, `TauCeti.Hyperboloid.hexagonSeamNormal`,
  `TauCeti.Hyperboloid.hexagonSeamLength`, `TauCeti.Hyperboloid.pantsSeamLength`,
  `TauCeti.Hyperboloid.neg_lorentzForm_hexagonSeamNormal_zero_one`: right-angled hexagon Gram
  matrix and principal minors, explicit cuff and seam normals, cyclic hexagon cosine laws, and
  pair-of-pants orthogeodesic seam lengths.

## References

* Fabio Nunes da Silva, Keti Tenenblat, *Soliton Solutions to the Curve Shortening Flow on the
  2-dimensional hyperbolic plane*, arXiv:2101.07916 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace TauCeti.Hyperboloid

/-! ### Reversed Lorentzian Cauchy–Schwarz, hyperboloid metric, and isometry invariance -/

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Algebraic Lagrange-type identity for two points on the upper unit hyperboloid:
`(p.1 * q.1)^2 - (1 + ⟪p.2, q.2⟫)^2 = ‖p.2 - q.2‖^2 + (‖p.2‖^2 * ‖q.2‖^2 - ⟪p.2, q.2⟫^2)`. -/
theorem time_mul_sq_sub_one_add_inner_sq (p q : hyperboloid E) :
    ((p : ℝ × E).1 * (q : ℝ × E).1) ^ 2 - (1 + ⟪(p : ℝ × E).2, (q : ℝ × E).2⟫_ℝ) ^ 2 =
      ‖(p : ℝ × E).2 - (q : ℝ × E).2‖ ^ 2 +
        (‖(p : ℝ × E).2‖ ^ 2 * ‖(q : ℝ × E).2‖ ^ 2 - ⟪(p : ℝ × E).2, (q : ℝ × E).2⟫_ℝ ^ 2) := by
  linear_combination (q : ℝ × E).1 ^ 2 * time_sq p + (1 + ‖(p : ℝ × E).2‖ ^ 2) * time_sq q -
    norm_sub_sq_real (p : ℝ × E).2 (q : ℝ × E).2

/-- **Reversed Lorentzian Cauchy–Schwarz inequality**: for any `p, q` on `hyperboloid E`,
`lorentzForm (p : ℝ × E) q ≤ -1`. -/
theorem lorentzForm_le_neg_one (p q : hyperboloid E) : lorentzForm (p : ℝ × E) q ≤ -1 := by
  have hid := time_mul_sq_sub_one_add_inner_sq p q
  have hcs := real_inner_mul_inner_self_le (p : ℝ × E).2 (q : ℝ × E).2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  have hsq :
      (1 + ⟪(p : ℝ × E).2, (q : ℝ × E).2⟫_ℝ) ^ 2 ≤ ((p : ℝ × E).1 * (q : ℝ × E).1) ^ 2 := by
    nlinarith [sq_nonneg ‖(p : ℝ × E).2 - (q : ℝ × E).2‖]
  have habs :=
    (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (mul_nonneg (time_pos p).le (time_pos q).le))
  rw [lorentzForm_apply]; linarith [le_abs_self (1 + ⟪(p : ℝ × E).2, (q : ℝ × E).2⟫_ℝ)]

/-- Negated form of `lorentzForm_le_neg_one`: `1 ≤ -lorentzForm (p : ℝ × E) q`. -/
theorem one_le_neg_lorentzForm (p q : hyperboloid E) : 1 ≤ -lorentzForm (p : ℝ × E) q := by
  linarith [lorentzForm_le_neg_one p q]

/-- Equality case of reversed Lorentzian Cauchy–Schwarz on `hyperboloid E`:
`lorentzForm (p : ℝ × E) q = -1 ↔ p = q`. -/
@[grind =]
theorem lorentzForm_eq_neg_one_iff (p q : hyperboloid E) :
    lorentzForm (p : ℝ × E) q = -1 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ lorentzForm_self_eq_neg_one p⟩
  have hid := time_mul_sq_sub_one_add_inner_sq p q
  have hcs := real_inner_mul_inner_self_le (p : ℝ × E).2 (q : ℝ × E).2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  rw [lorentzForm_apply] at h
  rw [show (p : ℝ × E).1 * (q : ℝ × E).1 = 1 + ⟪(p : ℝ × E).2, (q : ℝ × E).2⟫_ℝ by linarith] at hid
  have hsub : (p : ℝ × E).2 = (q : ℝ × E).2 := sub_eq_zero.mp <| norm_eq_zero.mp <|
    sq_eq_zero_iff.mp <| le_antisymm (by nlinarith) (sq_nonneg _)
  refine Subtype.ext (Prod.ext ?_ hsub)
  have hp := time_sq p; rw [hsub] at hp
  exact (sq_eq_sq₀ (time_pos p).le (time_pos q).le).mp (hp.trans (time_sq q).symm)

/-- The Lorentz form is nonnegative on every tangent hyperplane `tangent r`. -/
theorem lorentzForm_tangent_nonneg (r : hyperboloid E) (v : tangent r) :
    0 ≤ lorentzForm (v : ℝ × E) v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (lorentzForm_self_pos r v hv).le

/-- **Tangential Cauchy–Schwarz inequality**: on the positive-definite tangent hyperplane
`tangent r`, `lorentzForm u v ^ 2 ≤ lorentzForm u u * lorentzForm v v`. -/
theorem lorentzForm_tangent_sq_le (r : hyperboloid E) (u v : tangent r) :
    lorentzForm (u : ℝ × E) v ^ 2 ≤ lorentzForm (u : ℝ × E) u * lorentzForm (v : ℝ × E) v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hv_pos : 0 < lorentzForm (v : ℝ × E) v := lorentzForm_self_pos r v hv
    let t : ℝ := -lorentzForm (u : ℝ × E) v / lorentzForm (v : ℝ × E) v
    have hw := lorentzForm_tangent_nonneg r (u + t • v)
    have hexp : lorentzForm ((u + t • v : tangent r) : ℝ × E) (u + t • v : tangent r) =
        lorentzForm (u : ℝ × E) u + 2 * t * lorentzForm (u : ℝ × E) v +
          t ^ 2 * lorentzForm (v : ℝ × E) v := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul,
        add_apply, smul_apply, smul_eq_mul]
      rw [← lorentzForm_comm (u : ℝ × E) (v : ℝ × E)]; ring
    rw [hexp] at hw
    have h1 := mul_nonneg hw hv_pos.le
    have h2 : (lorentzForm (u : ℝ × E) u + 2 * t * lorentzForm (u : ℝ × E) v +
        t ^ 2 * lorentzForm (v : ℝ × E) v) * lorentzForm (v : ℝ × E) v =
        lorentzForm (u : ℝ × E) u * lorentzForm (v : ℝ × E) v -
          lorentzForm (u : ℝ × E) v ^ 2 := by
      dsimp only [t]; field_simp [hv_pos.ne']; ring
    linarith

/-- Ambient Lorentz pairing of two tangent projections onto `tangent r`. -/
theorem lorentzForm_tangentProjection_apply (r : hyperboloid E) (u v : ℝ × E) :
    lorentzForm (tangentProjection r u : ℝ × E) (tangentProjection r v) =
      lorentzForm u v + lorentzForm (r : ℝ × E) u * lorentzForm (r : ℝ × E) v := by
  rw [lorentzForm_tangentProjection, coe_tangentProjection]
  simp only [map_add, map_smul, smul_eq_mul]; rw [lorentzForm_comm u (r : ℝ × E)]; ring

/-- Lorentz square of a tangent projection onto `tangent r`. -/
theorem lorentzForm_tangentProjection_self (r : hyperboloid E) (v : ℝ × E) :
    lorentzForm (tangentProjection r v : ℝ × E) (tangentProjection r v) =
      lorentzForm v v + lorentzForm (r : ℝ × E) v ^ 2 := by
  rw [lorentzForm_tangentProjection_apply]; ring

/-- The intrinsic **hyperboloid distance** `arcosh (-lorentzForm p q)` on `hyperboloid E`. -/
noncomputable def hyperboloidDist (p q : hyperboloid E) : ℝ :=
  Real.arcosh (-lorentzForm (p : ℝ × E) q)

/-- Definitional unfolding of `TauCeti.Hyperboloid.hyperboloidDist`. -/
lemma hyperboloidDist_def (p q : hyperboloid E) :
    hyperboloidDist p q = Real.arcosh (-lorentzForm (p : ℝ × E) q) := rfl

/-- Hyperbolic cosine of the hyperboloid distance recovers `-lorentzForm p q`. -/
@[simp, grind =]
theorem cosh_hyperboloidDist (p q : hyperboloid E) :
    Real.cosh (hyperboloidDist p q) = -lorentzForm (p : ℝ × E) q :=
  Real.cosh_arcosh (one_le_neg_lorentzForm p q)

/-- Squared hyperbolic sine of the hyperboloid distance equals `lorentzForm p q ^ 2 - 1`. -/
theorem sinh_sq_hyperboloidDist (p q : hyperboloid E) :
    Real.sinh (hyperboloidDist p q) ^ 2 = lorentzForm (p : ℝ × E) q ^ 2 - 1 := by
  have h := Real.cosh_sq_sub_sinh_sq (hyperboloidDist p q)
  rw [cosh_hyperboloidDist] at h; linarith

/-- The hyperboloid distance from any point to itself vanishes. -/
@[simp, grind =]
theorem hyperboloidDist_self (p : hyperboloid E) : hyperboloidDist p p = 0 := by
  rw [hyperboloidDist_def, lorentzForm_self_eq_neg_one, neg_neg, Real.arcosh_zero]

/-- Symmetry of the hyperboloid distance. -/
theorem hyperboloidDist_comm (p q : hyperboloid E) : hyperboloidDist p q = hyperboloidDist q p := by
  rw [hyperboloidDist_def, hyperboloidDist_def, lorentzForm_comm]

/-- Nonnegativity of the hyperboloid distance. -/
theorem hyperboloidDist_nonneg (p q : hyperboloid E) : 0 ≤ hyperboloidDist p q :=
  Real.arcosh_nonneg (one_le_neg_lorentzForm p q)

/-- The hyperboloid distance between two points vanishes if and only if they are equal. -/
@[simp, grind =]
theorem hyperboloidDist_eq_zero_iff (p q : hyperboloid E) : hyperboloidDist p q = 0 ↔ p = q := by
  rw [hyperboloidDist_def, Real.arcosh_eq_zero_iff (one_le_neg_lorentzForm p q),
    neg_eq_iff_eq_neg, lorentzForm_eq_neg_one_iff]

/-- Strict positivity of the hyperboloid distance characterizes distinct points. -/
theorem hyperboloidDist_pos_iff (p q : hyperboloid E) : 0 < hyperboloidDist p q ↔ p ≠ q := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h hpq ↦ h.2 ((hyperboloidDist_eq_zero_iff p q).mpr hpq).symm,
    fun h ↦ ⟨hyperboloidDist_nonneg p q,
      fun h0 ↦ h ((hyperboloidDist_eq_zero_iff p q).mp h0.symm)⟩⟩

/-- **Triangle inequality** for the Lorentzian hyperboloid distance over any real inner product
space `E`. -/
theorem hyperboloidDist_triangle (p r q : hyperboloid E) :
    hyperboloidDist p q ≤ hyperboloidDist p r + hyperboloidDist r q := by
  have hcs := lorentzForm_tangent_sq_le r (tangentProjection r p) (tangentProjection r q)
  rw [lorentzForm_tangentProjection_apply, lorentzForm_tangentProjection_self,
    lorentzForm_tangentProjection_self, lorentzForm_self_eq_neg_one,
    lorentzForm_self_eq_neg_one, lorentzForm_comm (r : ℝ × E) p] at hcs
  have hpr : lorentzForm (p : ℝ × E) r = -Real.cosh (hyperboloidDist p r) := by
    linarith [cosh_hyperboloidDist p r]
  have hrq : lorentzForm (r : ℝ × E) q = -Real.cosh (hyperboloidDist r q) := by
    linarith [cosh_hyperboloidDist r q]
  have hp_s :
      -1 + (-Real.cosh (hyperboloidDist p r)) ^ 2 = Real.sinh (hyperboloidDist p r) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (hyperboloidDist p r),
      neg_sq (Real.cosh (hyperboloidDist p r))]
  have hq_s :
      -1 + (-Real.cosh (hyperboloidDist r q)) ^ 2 = Real.sinh (hyperboloidDist r q) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (hyperboloidDist r q),
      neg_sq (Real.cosh (hyperboloidDist r q))]
  rw [hpr, hrq, hp_s, hq_s, ← mul_pow] at hcs
  have hsq : (-lorentzForm (p : ℝ × E) q -
      Real.cosh (hyperboloidDist p r) * Real.cosh (hyperboloidDist r q)) ^ 2 ≤
      (Real.sinh (hyperboloidDist p r) * Real.sinh (hyperboloidDist r q)) ^ 2 := by
    linarith [show (-lorentzForm (p : ℝ × E) q -
        Real.cosh (hyperboloidDist p r) * Real.cosh (hyperboloidDist r q)) ^ 2 =
      (lorentzForm (p : ℝ × E) q +
        (-Real.cosh (hyperboloidDist p r)) * (-Real.cosh (hyperboloidDist r q))) ^ 2 by ring]
  have hsinh_nonneg := mul_nonneg (Real.sinh_nonneg_iff.mpr (hyperboloidDist_nonneg p r))
    (Real.sinh_nonneg_iff.mpr (hyperboloidDist_nonneg r q))
  have habs := (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hsinh_nonneg)
  have hcosh_le : -lorentzForm (p : ℝ × E) q ≤
      Real.cosh (hyperboloidDist p r + hyperboloidDist r q) := by
    rw [Real.cosh_add]
    linarith [le_abs_self (-lorentzForm (p : ℝ × E) q -
      Real.cosh (hyperboloidDist p r) * Real.cosh (hyperboloidDist r q))]
  rw [hyperboloidDist_def,
    ← Real.arcosh_cosh (add_nonneg (hyperboloidDist_nonneg p r) (hyperboloidDist_nonneg r q))]
  exact (Real.arcosh_le_arcosh (by linarith [one_le_neg_lorentzForm p q])
    (Real.cosh_pos _)).mpr hcosh_le

/-- Polarization: any continuous linear map `L` preserving `minkowskiNormSq` preserves the bilinear
`lorentzForm`. -/
theorem lorentzForm_map_eq {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v) (u v : ℝ × E) :
    lorentzForm (L u) (L v) = lorentzForm u v := by
  have hpol (x y : ℝ × E) :
      minkowskiNormSq (x + y) = minkowskiNormSq x + minkowskiNormSq y - 2 * lorentzForm x y := by
    have hxy := lorentzForm_self (x + y); simp only [map_add, add_apply] at hxy
    linarith [lorentzForm_self x, lorentzForm_self y, lorentzForm_comm x y]
  have h1 := hq (u + v)
  rw [map_add, hpol (L u) (L v), hpol u v, hq u, hq v] at h1; linarith

/-- **Lorentz-isometry invariance**: `TauCeti.hyperboloidMap` preserves `hyperboloidDist`. -/
@[simp, grind =]
theorem hyperboloidDist_hyperboloidMap {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) (p q : hyperboloid E) :
    hyperboloidDist (hyperboloidMap hq hL p) (hyperboloidMap hq hL q) = hyperboloidDist p q := by
  rw [hyperboloidDist_def, hyperboloidDist_def, coe_hyperboloidMap_apply,
    coe_hyperboloidMap_apply, lorentzForm_map_eq hq]

end Metric

/-! ### Unit spacelike normals, geodesics, and universal ultraparallel lower bound -/

section Geodesics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Predicate that `n : ℝ × E` is a **unit spacelike normal** (`lorentzForm n n = 1`). -/
def IsSpacelikeUnit (n : ℝ × E) : Prop := lorentzForm n n = 1

/-- Definitional unfolding of `TauCeti.Hyperboloid.IsSpacelikeUnit`. -/
lemma isSpacelikeUnit_def (n : ℝ × E) : IsSpacelikeUnit n ↔ lorentzForm n n = 1 := Iff.rfl

/-- Characterization of a unit spacelike normal via `lorentzForm n n = 1`. -/
@[simp, grind =]
theorem isSpacelikeUnit_iff {n : ℝ × E} : IsSpacelikeUnit n ↔ lorentzForm n n = 1 := Iff.rfl

/-- Any continuous linear map preserving `minkowskiNormSq` preserves unit spacelike normals. -/
theorem isSpacelikeUnit_map_iff {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v) {n : ℝ × E} :
    IsSpacelikeUnit (L n) ↔ IsSpacelikeUnit n := by
  rw [isSpacelikeUnit_iff, isSpacelikeUnit_iff, lorentzForm_map_eq hq]

/-- Negating an ambient vector preserves `IsSpacelikeUnit`. -/
theorem isSpacelikeUnit_neg_iff {n : ℝ × E} : IsSpacelikeUnit (-n) ↔ IsSpacelikeUnit n := by
  rw [isSpacelikeUnit_iff, isSpacelikeUnit_iff]
  simp only [map_neg, neg_apply, neg_neg]

/-- Positive non-vacuity witness for `IsSpacelikeUnit` on any nontrivial inner product space `E`. -/
theorem exists_isSpacelikeUnit [Nontrivial E] : ∃ n : ℝ × E, IsSpacelikeUnit n := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨(0, ‖v‖⁻¹ • v), ?_⟩
  rw [isSpacelikeUnit_iff, lorentzForm_apply, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]
  ring

/-- Negative non-tautology witness for `IsSpacelikeUnit` on any inner product space `E`. -/
theorem exists_not_isSpacelikeUnit : ∃ n : ℝ × E, ¬ IsSpacelikeUnit n := ⟨0, by simp⟩

/-- The totally geodesic hypersurface `{p ∈ hyperboloid E | lorentzForm p n = 0}` orthogonal to
an ambient normal `n`. -/
def hyperboloidGeodesic (n : ℝ × E) : Set (hyperboloid E) := {p | lorentzForm (p : ℝ × E) n = 0}

/-- Definitional unfolding of `TauCeti.Hyperboloid.hyperboloidGeodesic`. -/
lemma hyperboloidGeodesic_def (n : ℝ × E) :
    hyperboloidGeodesic n = {p : hyperboloid E | lorentzForm (p : ℝ × E) n = 0} := rfl

/-- Membership in `hyperboloidGeodesic n` holds iff `lorentzForm p n = 0`. -/
@[simp, grind =]
theorem mem_hyperboloidGeodesic {n : ℝ × E} {p : hyperboloid E} :
    p ∈ hyperboloidGeodesic n ↔ lorentzForm (p : ℝ × E) n = 0 := Iff.rfl

/-- `TauCeti.hyperboloidMap` carries `hyperboloidGeodesic n` to `hyperboloidGeodesic (L n)`. -/
theorem mem_hyperboloidGeodesic_hyperboloidMap_iff {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) {n : ℝ × E} {p : hyperboloid E} :
    hyperboloidMap hq hL p ∈ hyperboloidGeodesic (L n) ↔ p ∈ hyperboloidGeodesic n := by
  rw [mem_hyperboloidGeodesic, mem_hyperboloidGeodesic, coe_hyperboloidMap_apply,
    lorentzForm_map_eq hq]

/-- The closed hyperbolic half-space `{p ∈ hyperboloid E | lorentzForm p n ≤ 0}` bounded by
`hyperboloidGeodesic n`. -/
def hyperboloidHalfSpace (n : ℝ × E) : Set (hyperboloid E) := {p | lorentzForm (p : ℝ × E) n ≤ 0}

/-- Definitional unfolding of `TauCeti.Hyperboloid.hyperboloidHalfSpace`. -/
lemma hyperboloidHalfSpace_def (n : ℝ × E) :
    hyperboloidHalfSpace n = {p : hyperboloid E | lorentzForm (p : ℝ × E) n ≤ 0} := rfl

/-- Membership in `hyperboloidHalfSpace n` holds iff `lorentzForm p n ≤ 0`. -/
@[simp, grind =]
theorem mem_hyperboloidHalfSpace {n : ℝ × E} {p : hyperboloid E} :
    p ∈ hyperboloidHalfSpace n ↔ lorentzForm (p : ℝ × E) n ≤ 0 := Iff.rfl

/-- `TauCeti.hyperboloidMap` carries `hyperboloidHalfSpace n` to `hyperboloidHalfSpace (L n)`. -/
theorem mem_hyperboloidHalfSpace_hyperboloidMap_iff {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) {n : ℝ × E} {p : hyperboloid E} :
    hyperboloidMap hq hL p ∈ hyperboloidHalfSpace (L n) ↔ p ∈ hyperboloidHalfSpace n := by
  rw [mem_hyperboloidHalfSpace, mem_hyperboloidHalfSpace, coe_hyperboloidMap_apply,
    lorentzForm_map_eq hq]

/-- Every geodesic hypersurface lies in its corresponding closed half-space. -/
theorem hyperboloidGeodesic_subset_halfSpace (n : ℝ × E) :
    hyperboloidGeodesic n ⊆ hyperboloidHalfSpace n :=
  fun _ hp ↦ (mem_hyperboloidGeodesic.mp hp).le

/-- **Universal ultraparallel lower bound** (bilinear form): for unit spacelike normals
`n, m : ℝ × E` and `p ∈ hyperboloidGeodesic n`, `q ∈ hyperboloidGeodesic m`,
`|lorentzForm n m| ≤ -lorentzForm p q`. -/
theorem abs_lorentzForm_le_neg_lorentzForm_of_mem_geodesic {n m : ℝ × E}
    (hn : IsSpacelikeUnit n) (hm : IsSpacelikeUnit m)
    {p q : hyperboloid E} (hp : p ∈ hyperboloidGeodesic n) (hq : q ∈ hyperboloidGeodesic m) :
    |lorentzForm n m| ≤ -lorentzForm (p : ℝ × E) q := by
  have hm_t : m ∈ tangent q := by
    rw [mem_tangent]; have h := mem_hyperboloidGeodesic.mp hq; rw [lorentzForm_apply] at h; linarith
  have hn_t : n ∈ tangent p := by
    rw [mem_tangent]; have h := mem_hyperboloidGeodesic.mp hp; rw [lorentzForm_apply] at h; linarith
  have hcs1 := lorentzForm_tangent_sq_le q (tangentProjection q n) ⟨m, hm_t⟩
  rw [lorentzForm_tangentProjection, lorentzForm_tangentProjection_self,
    isSpacelikeUnit_iff.mp hn, isSpacelikeUnit_iff.mp hm, mul_one] at hcs1
  have hcs2 := lorentzForm_tangent_sq_le p (tangentProjection p q) ⟨n, hn_t⟩
  rw [lorentzForm_tangentProjection, lorentzForm_tangentProjection_self,
    lorentzForm_self_eq_neg_one, isSpacelikeUnit_iff.mp hn, mul_one] at hcs2
  have hqn : lorentzForm (q : ℝ × E) n = lorentzForm n q := lorentzForm_comm _ _
  have hsq : lorentzForm n m ^ 2 ≤ (-lorentzForm (p : ℝ × E) q) ^ 2 := by
    change lorentzForm n m ^ 2 ≤ 1 + lorentzForm (q : ℝ × E) n ^ 2 at hcs1
    change lorentzForm (q : ℝ × E) n ^ 2 ≤ -1 + lorentzForm (p : ℝ × E) q ^ 2 at hcs2
    linarith
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by linarith [one_le_neg_lorentzForm p q]))

/-- **Universal ultraparallel lower bound** (hyperbolic cosine form): for unit spacelike normals
`n, m : ℝ × E` and `p ∈ hyperboloidGeodesic n`, `q ∈ hyperboloidGeodesic m`,
`|lorentzForm n m| ≤ cosh (hyperboloidDist p q)`. -/
theorem abs_lorentzForm_le_cosh_hyperboloidDist_of_mem_geodesic {n m : ℝ × E}
    (hn : IsSpacelikeUnit n) (hm : IsSpacelikeUnit m)
    {p q : hyperboloid E} (hp : p ∈ hyperboloidGeodesic n) (hq : q ∈ hyperboloidGeodesic m) :
    |lorentzForm n m| ≤ Real.cosh (hyperboloidDist p q) := by
  rw [cosh_hyperboloidDist]; exact abs_lorentzForm_le_neg_lorentzForm_of_mem_geodesic hn hm hp hq

/-- Distance form of the ultraparallel lower bound: if `|lorentzForm n m| = cosh L` with `0 ≤ L`,
then `L ≤ hyperboloidDist p q` for all `p ∈ hyperboloidGeodesic n`, `q ∈ hyperboloidGeodesic m`. -/
theorem le_hyperboloidDist_of_abs_lorentzForm_eq_cosh {n m : ℝ × E} {L : ℝ}
    (hn : IsSpacelikeUnit n) (hm : IsSpacelikeUnit m)
    (hL : 0 ≤ L) (hcosh : |lorentzForm n m| = Real.cosh L)
    {p q : hyperboloid E} (hp : p ∈ hyperboloidGeodesic n) (hq : q ∈ hyperboloidGeodesic m) :
    L ≤ hyperboloidDist p q := by
  have hle := abs_lorentzForm_le_neg_lorentzForm_of_mem_geodesic hn hm hp hq
  rw [hcosh] at hle; rw [hyperboloidDist_def, ← Real.arcosh_cosh hL]
  exact (Real.arcosh_le_arcosh (Real.cosh_pos L) (by linarith [one_le_neg_lorentzForm p q])).mpr hle

end Geodesics

/-! ### Lorentzian cross product in `ℝ × ℝ²` and right-angled hyperbolic hexagons -/

section PlanarHexagon

private theorem lorentzForm_plane_apply (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm x y = x.2 0 * y.2 0 + x.2 1 * y.2 1 - x.1 * y.1 := by
  rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma ext_plane {x y : ℝ × EuclideanSpace ℝ (Fin 2)}
    (h1 : x.1 = y.1) (h20 : x.2 0 = y.2 0) (h21 : x.2 1 = y.2 1) : x = y := by
  refine Prod.ext h1 ?_; ext i; fin_cases i
  · exact h20
  · exact h21

/-- The **Lorentzian cross product** on `ℝ × EuclideanSpace ℝ (Fin 2)`, obtained by applying the
Minkowski signature `diag(-1, 1, 1)` to the 3D Euclidean cross product. -/
def lorentzCross (x y : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  (-(x.2 0 * y.2 1 - x.2 1 * y.2 0),
    WithLp.toLp 2 ![x.2 1 * y.1 - x.1 * y.2 1, x.1 * y.2 0 - x.2 0 * y.1])

/-- Definitional unfolding of `TauCeti.Hyperboloid.lorentzCross`. -/
lemma lorentzCross_def (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzCross x y = (-(x.2 0 * y.2 1 - x.2 1 * y.2 0),
      WithLp.toLp 2 ![x.2 1 * y.1 - x.1 * y.2 1, x.1 * y.2 0 - x.2 0 * y.1]) := rfl

/-- Time coordinate of `lorentzCross x y`. -/
@[simp, grind =] theorem lorentzCross_fst (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (lorentzCross x y).1 = -(x.2 0 * y.2 1 - x.2 1 * y.2 0) := rfl

/-- First spatial coordinate of `lorentzCross x y`. -/
@[simp, grind =] theorem lorentzCross_snd_zero (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (lorentzCross x y).2 0 = x.2 1 * y.1 - x.1 * y.2 1 := rfl

/-- Second spatial coordinate of `lorentzCross x y`. -/
@[simp, grind =] theorem lorentzCross_snd_one (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (lorentzCross x y).2 1 = x.1 * y.2 0 - x.2 0 * y.1 := rfl

/-- The Lorentzian cross product of a vector with itself vanishes. -/
@[simp, grind =] theorem lorentzCross_self (x : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzCross x x = 0 :=
  ext_plane (by simp only [lorentzCross_fst, Prod.fst_zero]; ring)
    (by simp only [lorentzCross_snd_zero, Prod.snd_zero, PiLp.zero_apply]; ring)
    (by simp only [lorentzCross_snd_one, Prod.snd_zero, PiLp.zero_apply]; ring)

/-- Left annihilation of `lorentzCross` by `0`. -/
@[simp, grind =] theorem lorentzCross_zero_left (y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzCross 0 y = 0 :=
  ext_plane (by simp) (by simp) (by simp)

/-- Right annihilation of `lorentzCross` by `0`. -/
@[simp, grind =] theorem lorentzCross_zero_right (x : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzCross x 0 = 0 :=
  ext_plane (by simp) (by simp) (by simp)

/-- Skew-symmetry of the Lorentzian cross product. -/
theorem lorentzCross_anticomm (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzCross x y = -lorentzCross y x :=
  ext_plane (by simp only [lorentzCross_fst, Prod.fst_neg]; ring)
    (by simp only [lorentzCross_snd_zero, Prod.snd_neg, PiLp.neg_apply]; ring)
    (by simp only [lorentzCross_snd_one, Prod.snd_neg, PiLp.neg_apply]; ring)

/-- Left additivity of `lorentzCross`. -/
theorem lorentzCross_add_left (x₁ x₂ y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzCross (x₁ + x₂) y = lorentzCross x₁ y + lorentzCross x₂ y :=
  ext_plane
    (by simp only [lorentzCross_fst, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring)
    (by simp only [lorentzCross_snd_zero, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring)
    (by simp only [lorentzCross_snd_one, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring)

/-- Right additivity of `lorentzCross`. -/
theorem lorentzCross_add_right (x y₁ y₂ : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzCross x (y₁ + y₂) = lorentzCross x y₁ + lorentzCross x y₂ :=
  ext_plane
    (by simp only [lorentzCross_fst, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring)
    (by simp only [lorentzCross_snd_zero, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring)
    (by simp only [lorentzCross_snd_one, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring)

/-- Left scalar homogeneity of `lorentzCross`. -/
@[simp, grind =] theorem lorentzCross_smul_left (c : ℝ) (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzCross (c • x) y = c • lorentzCross x y :=
  ext_plane
    (by simp only [lorentzCross_fst, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul];
        ring)
    (by simp only [lorentzCross_snd_zero, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
          smul_eq_mul]; ring)
    (by simp only [lorentzCross_snd_one, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
          smul_eq_mul]; ring)

/-- Right scalar homogeneity of `lorentzCross`. -/
@[simp, grind =] theorem lorentzCross_smul_right (c : ℝ) (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzCross x (c • y) = c • lorentzCross x y :=
  ext_plane
    (by simp only [lorentzCross_fst, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul];
        ring)
    (by simp only [lorentzCross_snd_zero, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
          smul_eq_mul]; ring)
    (by simp only [lorentzCross_snd_one, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
          smul_eq_mul]; ring)

/-- **Lagrange's Lorentzian identity** in `ℝ × EuclideanSpace ℝ (Fin 2)`:
`lorentzForm (lorentzCross x₁ x₂) (lorentzCross y₁ y₂) =
  -(lorentzForm x₁ y₁ * lorentzForm x₂ y₂ - lorentzForm x₁ y₂ * lorentzForm x₂ y₁)`. -/
theorem lorentzForm_lorentzCross_lorentzCross (x₁ x₂ y₁ y₂ : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm (lorentzCross x₁ x₂) (lorentzCross y₁ y₂) =
      -(lorentzForm x₁ y₁ * lorentzForm x₂ y₂ - lorentzForm x₁ y₂ * lorentzForm x₂ y₁) := by
  simp only [lorentzForm_plane_apply, lorentzCross_fst, lorentzCross_snd_zero, lorentzCross_snd_one]
  ring

/-- Lorentz square of a Lorentzian cross product:
`lorentzForm (lorentzCross x y) (lorentzCross x y) =
  lorentzForm x y ^ 2 - lorentzForm x x * lorentzForm y y`. -/
theorem lorentzForm_lorentzCross_self (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm (lorentzCross x y) (lorentzCross x y) =
      lorentzForm x y ^ 2 - lorentzForm x x * lorentzForm y y := by
  rw [lorentzForm_lorentzCross_lorentzCross, lorentzForm_comm y x]; ring

/-- `lorentzCross x y` is Lorentz-orthogonal to its left argument `x`. -/
@[grind =] theorem lorentzForm_lorentzCross_left (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm (lorentzCross x y) x = 0 := by
  simp only [lorentzForm_plane_apply, lorentzCross_fst, lorentzCross_snd_zero, lorentzCross_snd_one]
  ring

/-- `lorentzCross x y` is Lorentz-orthogonal to its right argument `y`. -/
@[grind =] theorem lorentzForm_lorentzCross_right (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm (lorentzCross x y) y = 0 := by
  simp only [lorentzForm_plane_apply, lorentzCross_fst, lorentzCross_snd_zero, lorentzCross_snd_one]
  ring

/-- `x` is Lorentz-orthogonal to `lorentzCross x y`. -/
@[grind =] theorem lorentzForm_left_lorentzCross (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm x (lorentzCross x y) = 0 := by rw [lorentzForm_comm, lorentzForm_lorentzCross_left]

/-- `y` is Lorentz-orthogonal to `lorentzCross x y`. -/
@[grind =] theorem lorentzForm_right_lorentzCross (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm y (lorentzCross x y) = 0 := by rw [lorentzForm_comm, lorentzForm_lorentzCross_right]

private theorem future_normalize_of_minkowskiNormSq_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℝ × E} (hv : 0 < minkowskiNormSq v) :
    ∃ p : hyperboloid E, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (p : ℝ × E) = (ε / Real.sqrt (minkowskiNormSq v)) • v := by
  have ht_ne : v.1 ≠ 0 := fun h0 ↦ by
    rw [minkowskiNormSq_def, h0] at hv; nlinarith [sq_nonneg ‖v.2‖]
  let ε : ℝ := if 0 < v.1 then 1 else -1
  have hε_cases : ε = 1 ∨ ε = -1 := by dsimp only [ε]; split_ifs <;> simp
  have hε_sq : ε ^ 2 = 1 := by rcases hε_cases with h | h <;> simp [h]
  have hε_time : 0 < ε * v.1 := by
    dsimp only [ε]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) ht_ne]
  refine ⟨⟨(ε / Real.sqrt (minkowskiNormSq v)) • v, mem_hyperboloid.mpr ⟨?_, ?_⟩⟩, ε,
    hε_cases, rfl⟩
  · simp only [Prod.smul_fst, smul_eq_mul, div_mul_eq_mul_div]
    exact div_pos hε_time (Real.sqrt_pos.mpr hv)
  · rw [minkowskiNormSq_smul, div_pow, hε_sq, Real.sq_sqrt hv.le, one_div_mul_cancel hv.ne']

/-- **Exact ultraparallel common-perpendicular realization**: in `ℝ × EuclideanSpace ℝ (Fin 2)`,
any two unit spacelike normals `n, m` with `1 < |lorentzForm n m|` admit points
`p ∈ hyperboloidGeodesic n` and `q ∈ hyperboloidGeodesic m` attaining
`-lorentzForm p q = |lorentzForm n m|`. -/
theorem exists_mem_geodesic_eq_abs_lorentzForm
    {n m : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hn : IsSpacelikeUnit n) (hm : IsSpacelikeUnit m) (h_ultra : 1 < |lorentzForm n m|) :
    ∃ p ∈ hyperboloidGeodesic n, ∃ q ∈ hyperboloidGeodesic m,
      -lorentzForm (p : ℝ × EuclideanSpace ℝ (Fin 2)) q = |lorentzForm n m| := by
  have hsq_gt : 1 < lorentzForm n m ^ 2 := by
    simpa [sq_abs] using pow_lt_pow_left₀ h_ultra (by positivity) two_ne_zero
  let s := lorentzCross n m
  have hs_pos : 0 < lorentzForm s s := by
    rw [lorentzForm_lorentzCross_self, isSpacelikeUnit_iff.mp hn, isSpacelikeUnit_iff.mp hm]
    linarith
  let v₁ := lorentzCross n s
  let v₂ := lorentzCross m s
  have hv₁_mink : minkowskiNormSq v₁ = lorentzForm s s := by
    have h2 : lorentzForm v₁ v₁ = -lorentzForm s s := by
      rw [lorentzForm_lorentzCross_self, lorentzForm_left_lorentzCross, isSpacelikeUnit_iff.mp hn]
      ring
    linarith [lorentzForm_self v₁]
  have hv₂_mink : minkowskiNormSq v₂ = lorentzForm s s := by
    have h2 : lorentzForm v₂ v₂ = -lorentzForm s s := by
      rw [lorentzForm_lorentzCross_self, lorentzForm_right_lorentzCross, isSpacelikeUnit_iff.mp hm]
      ring
    linarith [lorentzForm_self v₂]
  obtain ⟨p, ε₁, hε₁, hp_eq⟩ := future_normalize_of_minkowskiNormSq_pos (hv₁_mink ▸ hs_pos)
  obtain ⟨q, ε₂, hε₂, hq_eq⟩ := future_normalize_of_minkowskiNormSq_pos (hv₂_mink ▸ hs_pos)
  have hp_geo : p ∈ hyperboloidGeodesic n := by
    rw [mem_hyperboloidGeodesic, hp_eq]; simp only [map_smul, smul_apply, smul_eq_mul]
    rw [lorentzForm_lorentzCross_left, mul_zero]
  have hq_geo : q ∈ hyperboloidGeodesic m := by
    rw [mem_hyperboloidGeodesic, hq_eq]; simp only [map_smul, smul_apply, smul_eq_mul]
    rw [lorentzForm_lorentzCross_left, mul_zero]
  have hpq_pair : lorentzForm v₁ v₂ = -(lorentzForm n m * lorentzForm s s) := by
    rw [lorentzForm_lorentzCross_lorentzCross, lorentzForm_left_lorentzCross,
      lorentzForm_lorentzCross_right]; ring
  have hpq_abs : |lorentzForm (p : ℝ × EuclideanSpace ℝ (Fin 2)) q| = |lorentzForm n m| := by
    rw [hp_eq, hq_eq, hv₁_mink, hv₂_mink]; simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hpq_pair]
    have hε₁_abs : |ε₁| = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
    have hε₂_abs : |ε₂| = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
    rw [show ε₂ / Real.sqrt (lorentzForm s s) *
          (ε₁ / Real.sqrt (lorentzForm s s) * -(lorentzForm n m * lorentzForm s s)) =
        -(ε₁ * ε₂ * lorentzForm n m *
          (lorentzForm s s / (Real.sqrt (lorentzForm s s) * Real.sqrt (lorentzForm s s)))) by ring,
      abs_neg, abs_mul, abs_mul, abs_mul, hε₁_abs, hε₂_abs, Real.mul_self_sqrt hs_pos.le,
      div_self hs_pos.ne', abs_one]
    ring
  refine ⟨p, hp_geo, q, hq_geo, ?_⟩
  rwa [abs_of_nonpos (by linarith [lorentzForm_le_neg_one p q])] at hpq_abs

/-- Distance form of `exists_mem_geodesic_eq_abs_lorentzForm`: in `ℝ × EuclideanSpace ℝ (Fin 2)`,
ultraparallel geodesics attain exact minimum distance `arcosh |lorentzForm n m|`. -/
theorem exists_mem_geodesic_hyperboloidDist_eq_arcosh
    {n m : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hn : IsSpacelikeUnit n) (hm : IsSpacelikeUnit m) (h_ultra : 1 < |lorentzForm n m|) :
    ∃ p ∈ hyperboloidGeodesic n, ∃ q ∈ hyperboloidGeodesic m,
      hyperboloidDist p q = Real.arcosh |lorentzForm n m| := by
  obtain ⟨p, hp, q, hq, heq⟩ := exists_mem_geodesic_eq_abs_lorentzForm hn hm h_ultra
  exact ⟨p, hp, q, hq, by rw [hyperboloidDist_def, heq]⟩

/-- The `3 × 3` **Gram matrix** of three alternating unit spacelike normals of a right-angled
hyperbolic hexagon with alternating side lengths `a₁, a₂, a₃`. -/
noncomputable def hexagonGram (a₁ a₂ a₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => -Real.cosh a₃ | 0, 2 => -Real.cosh a₂
    | 1, 0 => -Real.cosh a₃ | 1, 1 => 1 | 1, 2 => -Real.cosh a₁
    | 2, 0 => -Real.cosh a₂ | 2, 1 => -Real.cosh a₁ | 2, 2 => 1

/-- Definitional unfolding of `TauCeti.Hyperboloid.hexagonGram`. -/
lemma hexagonGram_def (a₁ a₂ a₃ : ℝ) :
    hexagonGram a₁ a₂ a₃ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => -Real.cosh a₃ | 0, 2 => -Real.cosh a₂
      | 1, 0 => -Real.cosh a₃ | 1, 1 => 1 | 1, 2 => -Real.cosh a₁
      | 2, 0 => -Real.cosh a₂ | 2, 1 => -Real.cosh a₁ | 2, 2 => 1 := rfl

@[simp, grind =] theorem hexagonGram_zero_zero (a₁ a₂ a₃ : ℝ) : hexagonGram a₁ a₂ a₃ 0 0 = 1 := rfl

@[simp, grind =] theorem hexagonGram_zero_one (a₁ a₂ a₃ : ℝ) :
    hexagonGram a₁ a₂ a₃ 0 1 = -Real.cosh a₃ := rfl

@[simp, grind =] theorem hexagonGram_zero_two (a₁ a₂ a₃ : ℝ) :
    hexagonGram a₁ a₂ a₃ 0 2 = -Real.cosh a₂ := rfl

@[simp, grind =] theorem hexagonGram_one_zero (a₁ a₂ a₃ : ℝ) :
    hexagonGram a₁ a₂ a₃ 1 0 = -Real.cosh a₃ := rfl

@[simp, grind =] theorem hexagonGram_one_one (a₁ a₂ a₃ : ℝ) : hexagonGram a₁ a₂ a₃ 1 1 = 1 := rfl

@[simp, grind =] theorem hexagonGram_one_two (a₁ a₂ a₃ : ℝ) :
    hexagonGram a₁ a₂ a₃ 1 2 = -Real.cosh a₁ := rfl

@[simp, grind =] theorem hexagonGram_two_zero (a₁ a₂ a₃ : ℝ) :
    hexagonGram a₁ a₂ a₃ 2 0 = -Real.cosh a₂ := rfl

@[simp, grind =] theorem hexagonGram_two_one (a₁ a₂ a₃ : ℝ) :
    hexagonGram a₁ a₂ a₃ 2 1 = -Real.cosh a₁ := rfl

@[simp, grind =] theorem hexagonGram_two_two (a₁ a₂ a₃ : ℝ) : hexagonGram a₁ a₂ a₃ 2 2 = 1 := rfl

/-- First leading principal minor `M₁ = 1 > 0` of `hexagonGram`. -/
theorem hexagonGram_zero_zero_pos (a₁ a₂ a₃ : ℝ) : 0 < hexagonGram a₁ a₂ a₃ 0 0 := zero_lt_one

/-- Second leading principal minor `M₂ = G₀₀ G₁₁ - G₀₁ G₁₀ = -sinh(a₃)^2` of `hexagonGram`. -/
theorem hexagonGram_minor_two_eq (a₁ a₂ a₃ : ℝ) :
    hexagonGram a₁ a₂ a₃ 0 0 * hexagonGram a₁ a₂ a₃ 1 1 -
      hexagonGram a₁ a₂ a₃ 0 1 * hexagonGram a₁ a₂ a₃ 1 0 = -Real.sinh a₃ ^ 2 := by
  have h := Real.cosh_sq_sub_sinh_sq a₃
  simp only [hexagonGram_zero_zero, hexagonGram_one_one, hexagonGram_zero_one, hexagonGram_one_zero]
  linarith

/-- Negativity of the second leading principal minor `M₂ < 0` for `a₃ ≠ 0`. -/
theorem hexagonGram_minor_two_neg (a₁ a₂ : ℝ) {a₃ : ℝ} (ha₃ : a₃ ≠ 0) :
    hexagonGram a₁ a₂ a₃ 0 0 * hexagonGram a₁ a₂ a₃ 1 1 -
      hexagonGram a₁ a₂ a₃ 0 1 * hexagonGram a₁ a₂ a₃ 1 0 < 0 := by
  rw [hexagonGram_minor_two_eq]
  linarith [sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr ha₃)]

/-- Determinant (third principal minor `M₃`) of `hexagonGram a₁ a₂ a₃`. -/
theorem det_hexagonGram (a₁ a₂ a₃ : ℝ) :
    Matrix.det (hexagonGram a₁ a₂ a₃) =
      1 - Real.cosh a₁ ^ 2 - Real.cosh a₂ ^ 2 - Real.cosh a₃ ^ 2 -
        2 * Real.cosh a₁ * Real.cosh a₂ * Real.cosh a₃ := by
  rw [Matrix.det_fin_three]; simp only [hexagonGram, Matrix.of_apply]; ring

/-- Uniform upper bound `det (hexagonGram a₁ a₂ a₃) ≤ -4` for all real `a₁, a₂, a₃`. -/
theorem det_hexagonGram_le_neg_four (a₁ a₂ a₃ : ℝ) :
    Matrix.det (hexagonGram a₁ a₂ a₃) ≤ -4 := by
  rw [det_hexagonGram]
  have h₁ := Real.one_le_cosh a₁
  have h₂ := Real.one_le_cosh a₂
  have h₃ := Real.one_le_cosh a₃
  have h₁₂ : 1 ≤ Real.cosh a₁ * Real.cosh a₂ := by nlinarith
  nlinarith

/-- Strict negativity of `det (hexagonGram a₁ a₂ a₃)` for all real `a₁, a₂, a₃`. -/
theorem det_hexagonGram_neg (a₁ a₂ a₃ : ℝ) : Matrix.det (hexagonGram a₁ a₂ a₃) < 0 := by
  linarith [det_hexagonGram_le_neg_four a₁ a₂ a₃]

/-- Explicit triple of unit spacelike cuff normals `v₀, v₁, v₂ : ℝ × EuclideanSpace ℝ (Fin 2)`
realizing `hexagonGram a₁ a₂ a₃` in `ℝ^{1,2}` whenever `a₃ ≠ 0`. -/
noncomputable def hexagonCuffNormal (a₁ a₂ a₃ : ℝ) : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2)
  | 0 => (0, WithLp.toLp 2 ![1, 0])
  | 1 => (Real.sinh a₃, WithLp.toLp 2 ![-Real.cosh a₃, 0])
  | 2 =>
    (Real.cosh a₂ * (Real.cosh a₃ / Real.sinh a₃) + Real.cosh a₁ / Real.sinh a₃,
      WithLp.toLp 2 ![-Real.cosh a₂,
        Real.sqrt ((Real.cosh a₂ * (Real.cosh a₃ / Real.sinh a₃) +
          Real.cosh a₁ / Real.sinh a₃) ^ 2 - Real.cosh a₂ ^ 2 + 1)])

/-- Definitional unfolding of `TauCeti.Hyperboloid.hexagonCuffNormal`. -/
lemma hexagonCuffNormal_def (a₁ a₂ a₃ : ℝ) (i : Fin 3) :
    hexagonCuffNormal a₁ a₂ a₃ i =
      match i with
      | 0 => (0, WithLp.toLp 2 ![1, 0])
      | 1 => (Real.sinh a₃, WithLp.toLp 2 ![-Real.cosh a₃, 0])
      | 2 =>
        (Real.cosh a₂ * (Real.cosh a₃ / Real.sinh a₃) + Real.cosh a₁ / Real.sinh a₃,
          WithLp.toLp 2 ![-Real.cosh a₂,
            Real.sqrt ((Real.cosh a₂ * (Real.cosh a₃ / Real.sinh a₃) +
              Real.cosh a₁ / Real.sinh a₃) ^ 2 - Real.cosh a₂ ^ 2 + 1)]) := rfl

@[simp, grind =] theorem hexagonCuffNormal_zero (a₁ a₂ a₃ : ℝ) :
    hexagonCuffNormal a₁ a₂ a₃ 0 = (0, WithLp.toLp 2 ![1, 0]) := rfl

@[simp, grind =] theorem hexagonCuffNormal_one (a₁ a₂ a₃ : ℝ) :
    hexagonCuffNormal a₁ a₂ a₃ 1 = (Real.sinh a₃, WithLp.toLp 2 ![-Real.cosh a₃, 0]) := rfl

@[simp, grind =] theorem hexagonCuffNormal_two (a₁ a₂ a₃ : ℝ) :
    hexagonCuffNormal a₁ a₂ a₃ 2 =
      (Real.cosh a₂ * (Real.cosh a₃ / Real.sinh a₃) + Real.cosh a₁ / Real.sinh a₃,
        WithLp.toLp 2 ![-Real.cosh a₂,
          Real.sqrt ((Real.cosh a₂ * (Real.cosh a₃ / Real.sinh a₃) +
            Real.cosh a₁ / Real.sinh a₃) ^ 2 - Real.cosh a₂ ^ 2 + 1)]) := rfl

/-- Exact Gram-matrix realization: for arbitrary `a₁, a₂ : ℝ` and `a₃ ≠ 0`, the explicit vectors
`hexagonCuffNormal a₁ a₂ a₃` satisfy `lorentzForm (v i) (v j) = hexagonGram a₁ a₂ a₃ i j`. -/
theorem lorentzForm_hexagonCuffNormal (a₁ a₂ : ℝ) {a₃ : ℝ} (ha₃ : a₃ ≠ 0) (i j : Fin 3) :
    lorentzForm (hexagonCuffNormal a₁ a₂ a₃ i) (hexagonCuffNormal a₁ a₂ a₃ j) =
      hexagonGram a₁ a₂ a₃ i j := by
  have hs₃ : Real.sinh a₃ ≠ 0 := Real.sinh_ne_zero.mpr ha₃
  have hs₃_sq : 0 < Real.sinh a₃ ^ 2 := sq_pos_of_ne_zero hs₃
  have hdet := det_hexagonGram_neg a₁ a₂ a₃; rw [det_hexagonGram] at hdet
  have hcs₃ := Real.cosh_sq_sub_sinh_sq a₃
  have hrad_pos : 0 < (Real.cosh a₂ * (Real.cosh a₃ / Real.sinh a₃) +
      Real.cosh a₁ / Real.sinh a₃) ^ 2 - Real.cosh a₂ ^ 2 + 1 := by
    have hmul : ((Real.cosh a₂ * (Real.cosh a₃ / Real.sinh a₃) + Real.cosh a₁ / Real.sinh a₃) ^ 2 -
        Real.cosh a₂ ^ 2 + 1) * Real.sinh a₃ ^ 2 =
        -(1 - Real.cosh a₁ ^ 2 - Real.cosh a₂ ^ 2 - Real.cosh a₃ ^ 2 -
          2 * Real.cosh a₁ * Real.cosh a₂ * Real.cosh a₃) := by
      calc ((Real.cosh a₂ * (Real.cosh a₃ / Real.sinh a₃) + Real.cosh a₁ / Real.sinh a₃) ^ 2 -
          Real.cosh a₂ ^ 2 + 1) * Real.sinh a₃ ^ 2
        _ = (Real.cosh a₂ * Real.cosh a₃ + Real.cosh a₁) ^ 2 +
              (1 - Real.cosh a₂ ^ 2) * Real.sinh a₃ ^ 2 := by field_simp [hs₃]; ring
        _ = _ := by linear_combination (Real.cosh a₂ ^ 2 - 1) * hcs₃
    have hprod_pos : 0 < ((Real.cosh a₂ * (Real.cosh a₃ / Real.sinh a₃) +
        Real.cosh a₁ / Real.sinh a₃) ^ 2 - Real.cosh a₂ ^ 2 + 1) * Real.sinh a₃ ^ 2 := by linarith
    exact pos_of_mul_pos_left hprod_pos hs₃_sq.le
  fin_cases i <;> fin_cases j <;>
    simp only [hexagonCuffNormal, hexagonGram, Matrix.of_apply, lorentzForm_plane_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · ring
  · ring
  · ring
  · ring
  · linear_combination hcs₃
  · rw [zero_mul, add_zero]; field_simp [hs₃]; ring
  · ring
  · rw [mul_zero, add_zero]; field_simp [hs₃]; ring
  · rw [← pow_two (Real.sqrt _), Real.sq_sqrt hrad_pos.le]; ring

/-- Every `hexagonCuffNormal a₁ a₂ a₃ i` is a unit spacelike normal when `a₃ ≠ 0`. -/
theorem isSpacelikeUnit_hexagonCuffNormal (a₁ a₂ : ℝ) {a₃ : ℝ} (ha₃ : a₃ ≠ 0) (i : Fin 3) :
    IsSpacelikeUnit (hexagonCuffNormal a₁ a₂ a₃ i) := by
  rw [isSpacelikeUnit_iff, lorentzForm_hexagonCuffNormal a₁ a₂ ha₃ i i]; fin_cases i <;> rfl

/-- Dual orthogonal unit spacelike **seam normals** `u₀, u₁, u₂` constructed via normalized
`lorentzCross` of cyclic pairs of `hexagonCuffNormal`. -/
noncomputable def hexagonSeamNormal (a₁ a₂ a₃ : ℝ) : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2)
  | 0 => (Real.sinh a₁)⁻¹ • lorentzCross (hexagonCuffNormal a₁ a₂ a₃ 1)
      (hexagonCuffNormal a₁ a₂ a₃ 2)
  | 1 => (Real.sinh a₂)⁻¹ • lorentzCross (hexagonCuffNormal a₁ a₂ a₃ 2)
      (hexagonCuffNormal a₁ a₂ a₃ 0)
  | 2 => (Real.sinh a₃)⁻¹ • lorentzCross (hexagonCuffNormal a₁ a₂ a₃ 0)
      (hexagonCuffNormal a₁ a₂ a₃ 1)

/-- Definitional unfolding of `TauCeti.Hyperboloid.hexagonSeamNormal`. -/
lemma hexagonSeamNormal_def (a₁ a₂ a₃ : ℝ) (i : Fin 3) :
    hexagonSeamNormal a₁ a₂ a₃ i =
      match i with
      | 0 => (Real.sinh a₁)⁻¹ • lorentzCross (hexagonCuffNormal a₁ a₂ a₃ 1)
          (hexagonCuffNormal a₁ a₂ a₃ 2)
      | 1 => (Real.sinh a₂)⁻¹ • lorentzCross (hexagonCuffNormal a₁ a₂ a₃ 2)
          (hexagonCuffNormal a₁ a₂ a₃ 0)
      | 2 => (Real.sinh a₃)⁻¹ • lorentzCross (hexagonCuffNormal a₁ a₂ a₃ 0)
          (hexagonCuffNormal a₁ a₂ a₃ 1) := rfl

@[simp, grind =] theorem hexagonSeamNormal_zero (a₁ a₂ a₃ : ℝ) :
    hexagonSeamNormal a₁ a₂ a₃ 0 =
      (Real.sinh a₁)⁻¹ • lorentzCross (hexagonCuffNormal a₁ a₂ a₃ 1)
        (hexagonCuffNormal a₁ a₂ a₃ 2) := rfl

@[simp, grind =] theorem hexagonSeamNormal_one (a₁ a₂ a₃ : ℝ) :
    hexagonSeamNormal a₁ a₂ a₃ 1 =
      (Real.sinh a₂)⁻¹ • lorentzCross (hexagonCuffNormal a₁ a₂ a₃ 2)
        (hexagonCuffNormal a₁ a₂ a₃ 0) := rfl

@[simp, grind =] theorem hexagonSeamNormal_two (a₁ a₂ a₃ : ℝ) :
    hexagonSeamNormal a₁ a₂ a₃ 2 =
      (Real.sinh a₃)⁻¹ • lorentzCross (hexagonCuffNormal a₁ a₂ a₃ 0)
        (hexagonCuffNormal a₁ a₂ a₃ 1) := rfl

/-- Every `hexagonSeamNormal a₁ a₂ a₃ i` is a unit spacelike normal for nonzero `a₁, a₂, a₃`. -/
theorem isSpacelikeUnit_hexagonSeamNormal {a₁ a₂ a₃ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (i : Fin 3) :
    IsSpacelikeUnit (hexagonSeamNormal a₁ a₂ a₃ i) := by
  rw [isSpacelikeUnit_iff]
  have hs₁ : Real.sinh a₁ ≠ 0 := Real.sinh_ne_zero.mpr ha₁
  have hs₂ : Real.sinh a₂ ≠ 0 := Real.sinh_ne_zero.mpr ha₂
  have hs₃ : Real.sinh a₃ ≠ 0 := Real.sinh_ne_zero.mpr ha₃
  fin_cases i <;>
    simp only [hexagonSeamNormal, map_smul, smul_apply, smul_eq_mul,
      lorentzForm_lorentzCross_lorentzCross, lorentzForm_hexagonCuffNormal a₁ a₂ ha₃,
      hexagonGram, Matrix.of_apply]
  · field_simp [hs₁]; linear_combination Real.cosh_sq_sub_sinh_sq a₁
  · field_simp [hs₂]; linear_combination Real.cosh_sq_sub_sinh_sq a₂
  · field_simp [hs₃]; linear_combination Real.cosh_sq_sub_sinh_sq a₃

/-- Right-angle orthogonality between each seam normal `u_i` and its preceding cuff normal
`v_{i+1}`. -/
@[grind =]
theorem lorentzForm_hexagonSeamNormal_cuffNormal_left (a₁ a₂ a₃ : ℝ) (i : Fin 3) :
    lorentzForm (hexagonSeamNormal a₁ a₂ a₃ i) (hexagonCuffNormal a₁ a₂ a₃ (i + 1)) = 0 := by
  have h (c : ℝ) (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
      lorentzForm (c • lorentzCross x y) x = 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul]; rw [lorentzForm_lorentzCross_left, mul_zero]
  fin_cases i
  · exact h _ (hexagonCuffNormal a₁ a₂ a₃ 1) (hexagonCuffNormal a₁ a₂ a₃ 2)
  · exact h _ (hexagonCuffNormal a₁ a₂ a₃ 2) (hexagonCuffNormal a₁ a₂ a₃ 0)
  · exact h _ (hexagonCuffNormal a₁ a₂ a₃ 0) (hexagonCuffNormal a₁ a₂ a₃ 1)

/-- Right-angle orthogonality between each seam normal `u_i` and its succeeding cuff normal
`v_{i+2}`. -/
@[grind =]
theorem lorentzForm_hexagonSeamNormal_cuffNormal_right (a₁ a₂ a₃ : ℝ) (i : Fin 3) :
    lorentzForm (hexagonSeamNormal a₁ a₂ a₃ i) (hexagonCuffNormal a₁ a₂ a₃ (i + 2)) = 0 := by
  have h (c : ℝ) (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
      lorentzForm (c • lorentzCross x y) y = 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul]; rw [lorentzForm_lorentzCross_right, mul_zero]
  fin_cases i
  · exact h _ (hexagonCuffNormal a₁ a₂ a₃ 1) (hexagonCuffNormal a₁ a₂ a₃ 2)
  · exact h _ (hexagonCuffNormal a₁ a₂ a₃ 2) (hexagonCuffNormal a₁ a₂ a₃ 0)
  · exact h _ (hexagonCuffNormal a₁ a₂ a₃ 0) (hexagonCuffNormal a₁ a₂ a₃ 1)

/-- The **right-angled hyperbolic hexagon seam length** opposite side `a₃` given alternating side
lengths `a₁, a₂, a₃`. -/
noncomputable def hexagonSeamLength (a₁ a₂ a₃ : ℝ) : ℝ :=
  Real.arcosh ((Real.cosh a₁ * Real.cosh a₂ + Real.cosh a₃) / (Real.sinh a₁ * Real.sinh a₂))

/-- Definitional unfolding of `TauCeti.Hyperboloid.hexagonSeamLength`. -/
lemma hexagonSeamLength_def (a₁ a₂ a₃ : ℝ) :
    hexagonSeamLength a₁ a₂ a₃ =
      Real.arcosh ((Real.cosh a₁ * Real.cosh a₂ + Real.cosh a₃) /
        (Real.sinh a₁ * Real.sinh a₂)) := rfl

/-- Symmetry of `hexagonSeamLength` in the first two alternating side lengths. -/
theorem hexagonSeamLength_comm (a₁ a₂ a₃ : ℝ) :
    hexagonSeamLength a₁ a₂ a₃ = hexagonSeamLength a₂ a₁ a₃ := by
  rw [hexagonSeamLength_def, hexagonSeamLength_def, mul_comm (Real.cosh a₁),
    mul_comm (Real.sinh a₁)]

/-- For `0 < a₁`, `0 < a₂`, and any `a₃ : ℝ`, the hyperbolic hexagon cosine ratio strictly
exceeds `1`. -/
theorem one_lt_cosh_mul_cosh_add_cosh_div_sinh_mul_sinh {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (a₃ : ℝ) :
    1 < (Real.cosh a₁ * Real.cosh a₂ + Real.cosh a₃) / (Real.sinh a₁ * Real.sinh a₂) := by
  rw [one_lt_div (mul_pos (Real.sinh_pos_iff.mpr ha₁) (Real.sinh_pos_iff.mpr ha₂))]
  linarith [Real.cosh_sub a₁ a₂, Real.one_le_cosh (a₁ - a₂), Real.one_le_cosh a₃]

/-- Strict positivity of `hexagonSeamLength a₁ a₂ a₃` for `0 < a₁`, `0 < a₂`, and any `a₃ : ℝ`. -/
theorem hexagonSeamLength_pos {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (a₃ : ℝ) :
    0 < hexagonSeamLength a₁ a₂ a₃ :=
  Real.arcosh_pos (one_lt_cosh_mul_cosh_add_cosh_div_sinh_mul_sinh ha₁ ha₂ a₃)

/-- Hyperbolic cosine of `hexagonSeamLength a₁ a₂ a₃` for `0 < a₁`, `0 < a₂`, and any `a₃ : ℝ`. -/
theorem cosh_hexagonSeamLength {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (a₃ : ℝ) :
    Real.cosh (hexagonSeamLength a₁ a₂ a₃) =
      (Real.cosh a₁ * Real.cosh a₂ + Real.cosh a₃) / (Real.sinh a₁ * Real.sinh a₂) :=
  Real.cosh_arcosh (one_lt_cosh_mul_cosh_add_cosh_div_sinh_mul_sinh ha₁ ha₂ a₃).le

private lemma neg_lorentzForm_smul_cross_pair
    {v_a v_b v_c : ℝ × EuclideanSpace ℝ (Fin 2)} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℝ)
    (hab : lorentzForm v_a v_b = -Real.cosh x) (hbc : lorentzForm v_b v_c = -Real.cosh y)
    (hac : lorentzForm v_a v_c = -Real.cosh z) (hbb : lorentzForm v_b v_b = 1) :
    -lorentzForm ((Real.sinh x)⁻¹ • lorentzCross v_a v_b)
        ((Real.sinh y)⁻¹ • lorentzCross v_b v_c) =
      Real.cosh (hexagonSeamLength x y z) := by
  rw [cosh_hexagonSeamLength hx hy z]
  simp only [map_smul, smul_apply, smul_eq_mul, lorentzForm_lorentzCross_lorentzCross,
    hab, hbc, hac, hbb]
  have hsx := (Real.sinh_pos_iff.mpr hx).ne'; have hsy := (Real.sinh_pos_iff.mpr hy).ne'
  field_simp [hsx, hsy]; ring

/-- **Right-angled hyperbolic hexagon cosine law** for `(u₀, u₁)`:
`-lorentzForm u₀ u₁ = cosh (hexagonSeamLength a₁ a₂ a₃)`. -/
theorem neg_lorentzForm_hexagonSeamNormal_zero_one {a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : a₃ ≠ 0) :
    -lorentzForm (hexagonSeamNormal a₁ a₂ a₃ 0) (hexagonSeamNormal a₁ a₂ a₃ 1) =
      Real.cosh (hexagonSeamLength a₁ a₂ a₃) :=
  neg_lorentzForm_smul_cross_pair ha₁ ha₂ a₃
    (lorentzForm_hexagonCuffNormal a₁ a₂ ha₃ 1 2) (lorentzForm_hexagonCuffNormal a₁ a₂ ha₃ 2 0)
    (lorentzForm_hexagonCuffNormal a₁ a₂ ha₃ 1 0) (lorentzForm_hexagonCuffNormal a₁ a₂ ha₃ 2 2)

/-- Cyclic right-angled hyperbolic hexagon cosine law for `(u₁, u₂)`. -/
theorem neg_lorentzForm_hexagonSeamNormal_one_two (a₁ : ℝ) {a₂ a₃ : ℝ}
    (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) :
    -lorentzForm (hexagonSeamNormal a₁ a₂ a₃ 1) (hexagonSeamNormal a₁ a₂ a₃ 2) =
      Real.cosh (hexagonSeamLength a₂ a₃ a₁) :=
  neg_lorentzForm_smul_cross_pair ha₂ ha₃ a₁
    (lorentzForm_hexagonCuffNormal a₁ a₂ ha₃.ne' 2 0)
    (lorentzForm_hexagonCuffNormal a₁ a₂ ha₃.ne' 0 1)
    (lorentzForm_hexagonCuffNormal a₁ a₂ ha₃.ne' 2 1)
    (lorentzForm_hexagonCuffNormal a₁ a₂ ha₃.ne' 0 0)

/-- Cyclic right-angled hyperbolic hexagon cosine law for `(u₂, u₀)`. -/
theorem neg_lorentzForm_hexagonSeamNormal_two_zero {a₁ : ℝ} (a₂ : ℝ) {a₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₃ : 0 < a₃) :
    -lorentzForm (hexagonSeamNormal a₁ a₂ a₃ 2) (hexagonSeamNormal a₁ a₂ a₃ 0) =
      Real.cosh (hexagonSeamLength a₃ a₁ a₂) :=
  neg_lorentzForm_smul_cross_pair ha₃ ha₁ a₂
    (lorentzForm_hexagonCuffNormal a₁ a₂ ha₃.ne' 0 1)
    (lorentzForm_hexagonCuffNormal a₁ a₂ ha₃.ne' 1 2)
    (lorentzForm_hexagonCuffNormal a₁ a₂ ha₃.ne' 0 2)
    (lorentzForm_hexagonCuffNormal a₁ a₂ ha₃.ne' 1 1)

/-- Orthogeodesic **pair-of-pants seam length** joining the first two cuffs of lengths `ℓ₁, ℓ₂`
opposite the third cuff of length `ℓ₃` (`(ℓ₁, ℓ₂, ℓ₃) = (2 a₁, 2 a₂, 2 a₃)`). -/
noncomputable def pantsSeamLength (ℓ₁ ℓ₂ ℓ₃ : ℝ) : ℝ :=
  hexagonSeamLength (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2)

/-- Definitional unfolding of `TauCeti.Hyperboloid.pantsSeamLength`. -/
lemma pantsSeamLength_def (ℓ₁ ℓ₂ ℓ₃ : ℝ) :
    pantsSeamLength ℓ₁ ℓ₂ ℓ₃ = hexagonSeamLength (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) := rfl

/-- Symmetry of `pantsSeamLength` in the two joined cuffs `ℓ₁, ℓ₂`. -/
theorem pantsSeamLength_comm (ℓ₁ ℓ₂ ℓ₃ : ℝ) :
    pantsSeamLength ℓ₁ ℓ₂ ℓ₃ = pantsSeamLength ℓ₂ ℓ₁ ℓ₃ :=
  hexagonSeamLength_comm (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2)

/-- Strict positivity of `pantsSeamLength ℓ₁ ℓ₂ ℓ₃` for `0 < ℓ₁`, `0 < ℓ₂`, and any `ℓ₃ : ℝ`. -/
theorem pantsSeamLength_pos {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ℓ₃ : ℝ) :
    0 < pantsSeamLength ℓ₁ ℓ₂ ℓ₃ :=
  hexagonSeamLength_pos (half_pos hℓ₁) (half_pos hℓ₂) (ℓ₃ / 2)

/-- Hyperbolic cosine formula for the pair-of-pants cuff-to-cuff seam length. -/
theorem cosh_pantsSeamLength {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ℓ₃ : ℝ) :
    Real.cosh (pantsSeamLength ℓ₁ ℓ₂ ℓ₃) =
      (Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) + Real.cosh (ℓ₃ / 2)) /
        (Real.sinh (ℓ₁ / 2) * Real.sinh (ℓ₂ / 2)) :=
  cosh_hexagonSeamLength (half_pos hℓ₁) (half_pos hℓ₂) (ℓ₃ / 2)

end PlanarHexagon

end TauCeti.Hyperboloid
