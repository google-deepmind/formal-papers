module

public import PaperLib.Analysis.CalculusOfVariations.ShapeDerivative
public import PaperLib.NumericalAnalysis.FiniteElement.CrouzeixRaviart
public import PaperLib.NumericalAnalysis.SimplexSpline.MacroElement

import Mathlib.Analysis.Convex.Segment

/-!
# Planar Triangle Edge Geometry, Conformal Edge Incidence, and Vertex-Star Normals

Reusable finite-element mesh geometry on planar conformal triangulations
`F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`:

1. **Intrinsic planar triangle edge vectors and barycentric simplex characterizations**:
   area `triangleArea`, opposite edge lengths `oppositeEdgeLength`, orientation-independent
   edge-length-scaled outward normal vectors `oppositeOutwardNormalVec` and unit outward normals
   `oppositeUnitOutwardNormal` (satisfying `HasAffineDivergenceIdentity`), counter-clockwise
   boundary tangent vectors `oppositeTangentVec`, coordinate-free edge-indexed and vertex-opposite
   vectors (`edgeOutwardNormalVec`, `edgeTangentVec`, `vertexOppositeOutwardNormalVec`,
   `vertexOppositeTangentVec`), and barycentric positivity characterizations of `closedSimplex` and
   `openSimplex`.
2. **Mesh incidence, conformal edge bound, and vertex-star normal closure & spanning**:
   `incidentTriangles`, `edgeIncidentTriangles`, opposite outward normals across shared conformal
   edges, the fundamental conformal edge bound `(edgeIncidentTriangles F e).card ≤ 2`,
   `IsInteriorEdge`, `IsBoundaryEdge`, `IsInteriorVertex`, exact vertex-star closure of opposite
   outward normals and tangents around every interior vertex, and full `ℝ²` spanning (positive
   definiteness of the vertex-star normal/tangent Gram quadratic forms) at every interior vertex.

## Main declarations

* `FiniteElement.triangleArea`, `FiniteElement.oppositeEdgeLength`,
  `FiniteElement.oppositeOutwardNormalVec`, `FiniteElement.oppositeUnitOutwardNormal`,
  `FiniteElement.oppositeTangentVec`, `FiniteElement.hasAffineDivergenceIdentity_planarTriangle`,
  `FiniteElement.edgeOutwardNormalVec`, `FiniteElement.edgeTangentVec`,
  `FiniteElement.vertexOppositeOutwardNormalVec`, `FiniteElement.vertexOppositeTangentVec`,
  `FiniteElement.mem_closedSimplex_planarTriangle_iff_barycentricCoord_nonneg`,
  `FiniteElement.mem_openSimplex_planarTriangle_iff_barycentricCoord_pos`.
* `FiniteElement.incidentTriangles`, `FiniteElement.edgeIncidentTriangles`,
  `FiniteElement.edgeOutwardNormalVec_add_eq_zero_of_ne`,
  `FiniteElement.card_edgeIncidentTriangles_le_two`, `FiniteElement.IsInteriorEdge`,
  `FiniteElement.IsBoundaryEdge`, `FiniteElement.IsInteriorVertex`,
  `FiniteElement.sum_vertexOppositeOutwardNormalVec_eq_zero`,
  `FiniteElement.sum_vertexOppositeTangentVec_eq_zero`,
  `FiniteElement.eq_zero_of_forall_inner_vertexOppositeOutwardNormalVec_eq_zero`,
  `FiniteElement.eq_zero_of_forall_inner_vertexOppositeTangentVec_eq_zero`,
  `FiniteElement.pos_sum_sq_inner_vertexOppositeOutwardNormalVec`,
  `FiniteElement.pos_sum_sq_inner_vertexOppositeTangentVec`.

## References

* Remi Abgrall, Yongle Liu, Mario Ricchiuto, *On the involution preserving properties of
  semi-discrete Active Flux methods on simplex*, arXiv:2610.04349 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace FiniteElement

open Filter Set
open scoped InnerProductSpace Topology

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Intrinsic Planar Triangle Normals, Tangents, and Barycentric Characterizations -/

section LocalTriangleGeometry

/-- Euclidean area `|det(L_T)| / 2` of a planar affine triangle `T`. -/
noncomputable def triangleArea (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  |T.orientationDet| / 2

theorem triangleArea_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleArea T = |T.orientationDet| / 2 := rfl

/-- Every planar affine triangle has strictly positive area. -/
theorem triangleArea_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < triangleArea T :=
  half_pos (abs_pos.mpr T.orientationDet_ne_zero)

theorem two_mul_triangleArea (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    2 * triangleArea T = |T.orientationDet| := by
  rw [triangleArea_def]; ring

/-- Length `dist (T.points (i + 1)) (T.points (i + 2))` of the edge of `T` opposite vertex `i`. -/
noncomputable def oppositeEdgeLength (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : ℝ :=
  dist (T.points (i + 1)) (T.points (i + 2))

theorem oppositeEdgeLength_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    oppositeEdgeLength T i = dist (T.points (i + 1)) (T.points (i + 2)) := rfl

/-- Every edge of a planar affine triangle has strictly positive length. -/
theorem oppositeEdgeLength_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    0 < oppositeEdgeLength T i :=
  dist_pos.mpr (T.independent.injective.ne (by fin_cases i <;> decide))

/-- Explicit coordinate formula for `Affine.Simplex.orientationDet` of a planar triangle. -/
theorem orientationDet_planarTriangle_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.orientationDet =
      (T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
        (T.points 1 1 - T.points 0 1) * (T.points 2 0 - T.points 0 0) := by
  rw [Affine.Simplex.orientationDet_def]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : (LinearMap.toMatrix b b T.coordLinear) 0 0 = T.points 1 0 - T.points 0 0 := by
    simp [b, LinearMap.toMatrix_apply, Affine.Simplex.coordLinear_apply,
      show (0 : Fin 2).succ = 1 from rfl]
  have h01 : (LinearMap.toMatrix b b T.coordLinear) 0 1 = T.points 2 0 - T.points 0 0 := by
    simp [b, LinearMap.toMatrix_apply, Affine.Simplex.coordLinear_apply,
      show (1 : Fin 2).succ = 2 from rfl]
  have h10 : (LinearMap.toMatrix b b T.coordLinear) 1 0 = T.points 1 1 - T.points 0 1 := by
    simp [b, LinearMap.toMatrix_apply, Affine.Simplex.coordLinear_apply,
      show (0 : Fin 2).succ = 1 from rfl]
  have h11 : (LinearMap.toMatrix b b T.coordLinear) 1 1 = T.points 2 1 - T.points 0 1 := by
    simp [b, LinearMap.toMatrix_apply, Affine.Simplex.coordLinear_apply,
      show (1 : Fin 2).succ = 2 from rfl]
  rw [h00, h01, h10, h11]; ring

private lemma eq_of_inner_sub_points_eq (T : Affine.Triangle ℝ Vec2) (i : Fin 3) {w₁ w₂ : Vec2}
    (hu : ⟪w₁, T.points (i + 2) - T.points (i + 1)⟫_ℝ =
      ⟪w₂, T.points (i + 2) - T.points (i + 1)⟫_ℝ)
    (hv : ⟪w₁, T.points i - T.points (i + 1)⟫_ℝ =
      ⟪w₂, T.points i - T.points (i + 1)⟫_ℝ) : w₁ = w₂ := by
  have hdet := T.orientationDet_ne_zero
  rw [orientationDet_planarTriangle_eq] at hdet
  set d := w₁ - w₂
  have hdu : ⟪d, T.points (i + 2) - T.points (i + 1)⟫_ℝ = 0 := by
    rw [inner_sub_left, hu, sub_self]
  have hdv : ⟪d, T.points i - T.points (i + 1)⟫_ℝ = 0 := by
    rw [inner_sub_left, hv, sub_self]
  rw [PiLp.inner_apply, Fin.sum_univ_two] at hdu hdv
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply] at hdu hdv
  have hd0 : d 0 = 0 ∧ d 1 = 0 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
    · rw [show (0 + 1 : Fin 3) = 1 from rfl, show (0 + 2 : Fin 3) = 2 from rfl] at hdu
      rw [show (0 + 1 : Fin 3) = 1 from rfl] at hdv
      refine ⟨(mul_eq_zero.mp (show _ * d 0 = 0 by
        linear_combination (T.points 0 1 - T.points 1 1) * hdu -
          (T.points 2 1 - T.points 1 1) * hdv)).resolve_left hdet,
        (mul_eq_zero.mp (show _ * d 1 = 0 by
        linear_combination -(T.points 0 0 - T.points 1 0) * hdu +
          (T.points 2 0 - T.points 1 0) * hdv)).resolve_left hdet⟩
    · rw [show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl] at hdu
      rw [show (1 + 1 : Fin 3) = 2 from rfl] at hdv
      refine ⟨(mul_eq_zero.mp (show _ * d 0 = 0 by
        linear_combination (T.points 1 1 - T.points 2 1) * hdu -
          (T.points 0 1 - T.points 2 1) * hdv)).resolve_left hdet,
        (mul_eq_zero.mp (show _ * d 1 = 0 by
        linear_combination -(T.points 1 0 - T.points 2 0) * hdu +
          (T.points 0 0 - T.points 2 0) * hdv)).resolve_left hdet⟩
    · rw [show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl] at hdu
      rw [show (2 + 1 : Fin 3) = 0 from rfl] at hdv
      refine ⟨(mul_eq_zero.mp (show _ * d 0 = 0 by
        linear_combination (T.points 2 1 - T.points 0 1) * hdu -
          (T.points 1 1 - T.points 0 1) * hdv)).resolve_left hdet,
        (mul_eq_zero.mp (show _ * d 1 = 0 by
        linear_combination -(T.points 2 0 - T.points 0 0) * hdu +
          (T.points 1 0 - T.points 0 0) * hdv)).resolve_left hdet⟩
  refine sub_eq_zero.mp ?_
  ext m; rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl; exacts [hd0.1, hd0.2]

/-- Exact identity relating `affineGrad (barycentricCoord T i)` to the planar curl of the opposite
edge vector `T.points (i + 2) - T.points (i + 1)`. -/
theorem neg_orientationDet_smul_affineGrad_barycentricCoord
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    (-T.orientationDet) • affineGrad (barycentricCoord T i) =
      EuclideanSpace.curl2Dₗᵢ (T.points (i + 2) - T.points (i + 1)) := by
  have hij1 : i ≠ i + 1 := by fin_cases i <;> decide
  have hij2 : i ≠ i + 2 := by fin_cases i <;> decide
  refine eq_of_inner_sub_points_eq T i ?_ ?_
  · rw [inner_smul_left, conj_trivial, inner_affineGrad_sub, barycentricCoord_apply_vertex,
      barycentricCoord_apply_vertex, ite_eq_right hij2, ite_eq_right hij1, sub_self, mul_zero,
      EuclideanSpace.inner_curl2Dₗᵢ_self]
  · rw [inner_smul_left, conj_trivial, inner_affineGrad_sub, barycentricCoord_apply_vertex,
      barycentricCoord_apply_vertex, ite_eq_left rfl, ite_eq_right hij1, sub_zero, mul_one,
      orientationDet_planarTriangle_eq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, EuclideanSpace.curl2Dₗᵢ_apply_zero,
      EuclideanSpace.curl2Dₗᵢ_apply_one, PiLp.sub_apply]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
    · rw [show (0 + 1 : Fin 3) = 1 from rfl, show (0 + 2 : Fin 3) = 2 from rfl]; ring
    · rw [show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl]; ring
    · rw [show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl]; ring

/-- Orientation-independent outward normal vector of `T` opposite vertex `i`, scaled by the exact
length of the opposite edge: `n_i = -|det(L_T)| • ∇λ_i`. -/
noncomputable def oppositeOutwardNormalVec (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  (-|T.orientationDet|) • affineGrad (barycentricCoord T i)

theorem oppositeOutwardNormalVec_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    oppositeOutwardNormalVec T i = (-|T.orientationDet|) • affineGrad (barycentricCoord T i) := rfl

/-- Sign-adjusted `curl2Dₗᵢ` representation of `oppositeOutwardNormalVec T i`. -/
theorem oppositeOutwardNormalVec_eq_sign_smul_curl2D
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    oppositeOutwardNormalVec T i =
      (|T.orientationDet| / T.orientationDet) •
        EuclideanSpace.curl2Dₗᵢ (T.points (i + 2) - T.points (i + 1)) := by
  rw [← neg_orientationDet_smul_affineGrad_barycentricCoord, smul_smul,
    oppositeOutwardNormalVec_def]
  congr 1
  field_simp [T.orientationDet_ne_zero]

/-- On a positively oriented planar triangle, `oppositeOutwardNormalVec T i` equals
`curl2Dₗᵢ (T.points (i + 2) - T.points (i + 1))`. -/
theorem oppositeOutwardNormalVec_eq_curl2D_of_isPositivelyOriented
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hpos : T.IsPositivelyOriented)
    (i : Fin 3) :
    oppositeOutwardNormalVec T i =
      EuclideanSpace.curl2Dₗᵢ (T.points (i + 2) - T.points (i + 1)) := by
  have hd : 0 < T.orientationDet := T.isPositivelyOriented_iff.mp hpos
  rw [oppositeOutwardNormalVec_eq_sign_smul_curl2D, abs_of_pos hd, div_self hd.ne', one_smul]

@[simp, grind =]
theorem norm_oppositeOutwardNormalVec (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : ‖oppositeOutwardNormalVec T i‖ = oppositeEdgeLength T i := by
  rw [oppositeOutwardNormalVec_eq_sign_smul_curl2D, norm_smul, Real.norm_eq_abs, abs_div,
    abs_abs, div_self (abs_pos.mpr T.orientationDet_ne_zero).ne', one_mul,
    LinearIsometryEquiv.norm_map, ← dist_eq_norm, dist_comm, oppositeEdgeLength_def]

theorem oppositeOutwardNormalVec_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : oppositeOutwardNormalVec T i ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_oppositeOutwardNormalVec]
  exact (oppositeEdgeLength_pos T i).ne'

@[simp, grind =]
theorem inner_oppositeOutwardNormalVec_sub (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    ⟪oppositeOutwardNormalVec T i, T.points (i + 2) - T.points (i + 1)⟫_ℝ = 0 := by
  have hij1 : i ≠ i + 1 := by fin_cases i <;> decide
  have hij2 : i ≠ i + 2 := by fin_cases i <;> decide
  rw [oppositeOutwardNormalVec_def, inner_smul_left, conj_trivial, inner_affineGrad_sub,
    barycentricCoord_apply_vertex, barycentricCoord_apply_vertex, ite_eq_right hij2,
    ite_eq_right hij1, sub_self, mul_zero]

/-- `oppositeOutwardNormalVec T i` has strictly negative inner product `-|det(L_T)|` with the
inward vector `T.points i - T.points (i + 1)`. -/
theorem inner_oppositeOutwardNormalVec_vertex_sub
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    ⟪oppositeOutwardNormalVec T i, T.points i - T.points (i + 1)⟫_ℝ = -|T.orientationDet| := by
  have hij1 : i ≠ i + 1 := by fin_cases i <;> decide
  rw [oppositeOutwardNormalVec_def, inner_smul_left, conj_trivial, inner_affineGrad_sub,
    barycentricCoord_apply_vertex, barycentricCoord_apply_vertex, ite_eq_left rfl,
    ite_eq_right hij1, sub_zero, mul_one]

/-- Single-triangle Minkowski closure: the three scaled outward edge normals of `T` sum to zero. -/
@[simp]
theorem sum_oppositeOutwardNormalVec_eq_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ i : Fin 3, oppositeOutwardNormalVec T i = 0 := by
  have hconst : ∑ i : Fin 3, barycentricCoord T i =
      AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (1 : ℝ) := by
    ext x
    change (∑ i : Fin 3, barycentricCoord T i) x = 1
    have hsum : (∑ i : Fin 3, barycentricCoord T i) x = ∑ i : Fin 3, barycentricCoord T i x := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]; rfl
    rw [hsum, sum_barycentricCoord]
  simp_rw [oppositeOutwardNormalVec_def, ← Finset.smul_sum, ← affineGrad_sum, hconst,
    affineGrad_const, smul_zero]

/-- Unit outward normal vector of `T` across the edge opposite vertex `i`. -/
noncomputable def oppositeUnitOutwardNormal (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  (oppositeEdgeLength T i)⁻¹ • oppositeOutwardNormalVec T i

theorem oppositeUnitOutwardNormal_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    oppositeUnitOutwardNormal T i = (oppositeEdgeLength T i)⁻¹ • oppositeOutwardNormalVec T i :=
  rfl

@[simp, grind =]
theorem oppositeEdgeLength_smul_oppositeUnitOutwardNormal
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    oppositeEdgeLength T i • oppositeUnitOutwardNormal T i = oppositeOutwardNormalVec T i :=
  smul_inv_smul₀ (oppositeEdgeLength_pos T i).ne' _

@[simp, grind =]
theorem norm_oppositeUnitOutwardNormal (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : ‖oppositeUnitOutwardNormal T i‖ = 1 := by
  rw [oppositeUnitOutwardNormal_def, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr (oppositeEdgeLength_pos T i).le), norm_oppositeOutwardNormalVec,
    inv_mul_cancel₀ (oppositeEdgeLength_pos T i).ne']

/-- Every planar affine triangle satisfies `FiniteElement.HasAffineDivergenceIdentity` with
`triangleArea T`, `oppositeEdgeLength T`, and `oppositeUnitOutwardNormal T`. -/
theorem hasAffineDivergenceIdentity_planarTriangle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    HasAffineDivergenceIdentity T (triangleArea T) (oppositeEdgeLength T)
      (oppositeUnitOutwardNormal T) := by
  rw [hasAffineDivergenceIdentity_iff]
  intro i
  rw [oppositeEdgeLength_smul_oppositeUnitOutwardNormal, crBasis_def,
    show AffineMap.const ℝ Vec2 (1 : ℝ) - ((2 : ℕ) : ℝ) • barycentricCoord T i =
      AffineMap.const ℝ Vec2 (1 : ℝ) + (-(2 : ℝ)) • barycentricCoord T i by
      rw [Nat.cast_ofNat, sub_eq_add_neg, neg_smul],
    affineGrad_add, affineGrad_const, zero_add, affineGrad_smul, smul_smul,
    triangleArea_def, oppositeOutwardNormalVec_def]
  congr 1; ring

/-- Counter-clockwise boundary tangent vector of `T` along the edge opposite vertex `i`, scaled by
the opposite edge length (`rotQuarterFinTwoₗᵢ (oppositeOutwardNormalVec T i)`). -/
noncomputable def oppositeTangentVec (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.rotQuarterFinTwoₗᵢ (oppositeOutwardNormalVec T i)

theorem oppositeTangentVec_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    oppositeTangentVec T i = EuclideanSpace.rotQuarterFinTwoₗᵢ (oppositeOutwardNormalVec T i) :=
  rfl

/-- Sign-adjusted edge-difference representation of `oppositeTangentVec T i`. -/
theorem oppositeTangentVec_eq_sign_smul_sub (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    oppositeTangentVec T i =
      (|T.orientationDet| / T.orientationDet) • (T.points (i + 2) - T.points (i + 1)) := by
  rw [oppositeTangentVec_def, oppositeOutwardNormalVec_eq_sign_smul_curl2D, map_smul,
    EuclideanSpace.curl2Dₗᵢ_eq_rotQuarterFinTwoₗᵢ_symm, LinearIsometryEquiv.apply_symm_apply]

/-- On a positively oriented planar triangle, `oppositeTangentVec T i` equals
`T.points (i + 2) - T.points (i + 1)`. -/
theorem oppositeTangentVec_eq_sub_of_isPositivelyOriented
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hpos : T.IsPositivelyOriented)
    (i : Fin 3) : oppositeTangentVec T i = T.points (i + 2) - T.points (i + 1) := by
  have hd : 0 < T.orientationDet := T.isPositivelyOriented_iff.mp hpos
  rw [oppositeTangentVec_eq_sign_smul_sub, abs_of_pos hd, div_self hd.ne', one_smul]

@[simp, grind =]
theorem norm_oppositeTangentVec (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    ‖oppositeTangentVec T i‖ = oppositeEdgeLength T i := by
  rw [oppositeTangentVec_def, LinearIsometryEquiv.norm_map, norm_oppositeOutwardNormalVec]

@[simp]
theorem sum_oppositeTangentVec_eq_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ i : Fin 3, oppositeTangentVec T i = 0 := by
  simp_rw [oppositeTangentVec_def, ← map_sum, sum_oppositeOutwardNormalVec_eq_zero, map_zero]

/-- Characterization of equality between two unordered opposite edges of a triangle `T`. -/
theorem opposite_edge_eq_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j : Fin 3) :
    s(T.points (i + 1), T.points (i + 2)) = s(T.points (j + 1), T.points (j + 2)) ↔ i = j := by
  rw [Sym2.eq_iff, T.independent.injective.eq_iff, T.independent.injective.eq_iff,
    T.independent.injective.eq_iff, T.independent.injective.eq_iff]
  fin_cases i <;> fin_cases j <;> decide

/-- Coordinate-free edge-length-scaled outward normal vector of `T` across an unordered edge `e`
(`0` when `e ∉ SimplexSpline.triEdgeSet T`). -/
noncomputable def edgeOutwardNormalVec (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin 3, if s(T.points (i + 1), T.points (i + 2)) = e then oppositeOutwardNormalVec T i
    else 0

theorem edgeOutwardNormalVec_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    edgeOutwardNormalVec T e =
      ∑ i : Fin 3, if s(T.points (i + 1), T.points (i + 2)) = e then oppositeOutwardNormalVec T i
        else 0 := rfl

@[simp, grind =]
theorem edgeOutwardNormalVec_opposite (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (j : Fin 3) :
    edgeOutwardNormalVec T s(T.points (j + 1), T.points (j + 2)) =
      oppositeOutwardNormalVec T j := by
  rw [edgeOutwardNormalVec_def]
  simp only [opposite_edge_eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem mem_triEdgeSet_iff_exists_opposite (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ SimplexSpline.triEdgeSet T ↔ ∃ i : Fin 3, s(T.points (i + 1), T.points (i + 2)) = e := by
  rw [SimplexSpline.mem_triEdgeSet_iff_exists]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 2, by
      have h1 : k + 2 + 1 = k := by fin_cases k <;> decide
      have h2 : k + 2 + 2 = k + 1 := by fin_cases k <;> decide
      rwa [h1, h2]⟩,
    fun ⟨i, hi⟩ ↦ ⟨i + 1, by
      have h2 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      rwa [h2]⟩⟩

theorem edgeOutwardNormalVec_of_notMem (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∉ SimplexSpline.triEdgeSet T) :
    edgeOutwardNormalVec T e = 0 := by
  rw [edgeOutwardNormalVec_def]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦
    absurd ((mem_triEdgeSet_iff_exists_opposite T).mpr ⟨i, h⟩) he

theorem norm_edgeOutwardNormalVec_of_mem (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u v : EuclideanSpace ℝ (Fin 2)} (he : s(u, v) ∈ SimplexSpline.triEdgeSet T) :
    ‖edgeOutwardNormalVec T s(u, v)‖ = dist u v := by
  obtain ⟨i, hi⟩ := (mem_triEdgeSet_iff_exists_opposite T).mp he
  rw [← hi, edgeOutwardNormalVec_opposite, norm_oppositeOutwardNormalVec, oppositeEdgeLength_def]
  rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact dist_comm _ _

theorem edgeOutwardNormalVec_ne_zero_of_mem (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ SimplexSpline.triEdgeSet T) :
    edgeOutwardNormalVec T e ≠ 0 := by
  obtain ⟨i, rfl⟩ := (mem_triEdgeSet_iff_exists_opposite T).mp he
  rw [edgeOutwardNormalVec_opposite]
  exact oppositeOutwardNormalVec_ne_zero T i

/-- Coordinate-free counter-clockwise boundary tangent vector of `T` along an unordered edge `e`
(`0` when `e ∉ SimplexSpline.triEdgeSet T`). -/
noncomputable def edgeTangentVec (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.rotQuarterFinTwoₗᵢ (edgeOutwardNormalVec T e)

theorem edgeTangentVec_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    edgeTangentVec T e = EuclideanSpace.rotQuarterFinTwoₗᵢ (edgeOutwardNormalVec T e) := rfl

@[simp, grind =]
theorem edgeTangentVec_opposite (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (j : Fin 3) :
    edgeTangentVec T s(T.points (j + 1), T.points (j + 2)) = oppositeTangentVec T j := by
  rw [edgeTangentVec_def, edgeOutwardNormalVec_opposite, oppositeTangentVec_def]

theorem edgeTangentVec_of_notMem (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∉ SimplexSpline.triEdgeSet T) :
    edgeTangentVec T e = 0 := by
  rw [edgeTangentVec_def, edgeOutwardNormalVec_of_notMem T he, map_zero]

/-- Coordinate-free scaled outward normal vector of `T` opposite a vertex `v` (`0` when
`v ∉ SimplexSpline.triVertexSet T`). -/
noncomputable def vertexOppositeOutwardNormalVec
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin 3, if T.points i = v then oppositeOutwardNormalVec T i else 0

theorem vertexOppositeOutwardNormalVec_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    vertexOppositeOutwardNormalVec T v =
      ∑ i : Fin 3, if T.points i = v then oppositeOutwardNormalVec T i else 0 := rfl

@[simp, grind =]
theorem vertexOppositeOutwardNormalVec_points (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (j : Fin 3) :
    vertexOppositeOutwardNormalVec T (T.points j) = oppositeOutwardNormalVec T j := by
  rw [vertexOppositeOutwardNormalVec_def]
  simp only [T.independent.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem vertexOppositeOutwardNormalVec_of_notMem
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∉ SimplexSpline.triVertexSet T) : vertexOppositeOutwardNormalVec T v = 0 := by
  rw [vertexOppositeOutwardNormalVec_def]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦
    absurd (h ▸ SimplexSpline.point_mem_triVertexSet T i) hv

theorem vertexOppositeOutwardNormalVec_ne_zero_of_mem
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ SimplexSpline.triVertexSet T) : vertexOppositeOutwardNormalVec T v ≠ 0 := by
  obtain ⟨i, rfl⟩ := (SimplexSpline.mem_triVertexSet_iff_exists T).mp hv
  rw [vertexOppositeOutwardNormalVec_points]
  exact oppositeOutwardNormalVec_ne_zero T i

/-- Coordinate-free opposite-edge tangent vector of `T` associated to vertex `v`. -/
noncomputable def vertexOppositeTangentVec (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.rotQuarterFinTwoₗᵢ (vertexOppositeOutwardNormalVec T v)

theorem vertexOppositeTangentVec_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    vertexOppositeTangentVec T v =
      EuclideanSpace.rotQuarterFinTwoₗᵢ (vertexOppositeOutwardNormalVec T v) := rfl

@[simp, grind =]
theorem vertexOppositeTangentVec_points (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (j : Fin 3) : vertexOppositeTangentVec T (T.points j) = oppositeTangentVec T j := by
  rw [vertexOppositeTangentVec_def, vertexOppositeOutwardNormalVec_points, oppositeTangentVec_def]

/-- On any triangle `T` and point `v`, the opposite outward normal at `v` plus the outward normals
along the edges of `T` incident to `v` equals zero. -/
theorem vertexOppositeOutwardNormalVec_add_sum_incidentEdges_eq_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)) :
    vertexOppositeOutwardNormalVec T v +
      ∑ e ∈ (SimplexSpline.triEdgeSet T).filter (fun e ↦ v ∈ e), edgeOutwardNormalVec T e = 0 := by
  by_cases hv : v ∈ SimplexSpline.triVertexSet T
  · obtain ⟨i, rfl⟩ := (SimplexSpline.mem_triVertexSet_iff_exists T).mp hv
    rw [vertexOppositeOutwardNormalVec_points]
    set e₁ : Sym2 Vec2 := s(T.points (i + 1 + 1), T.points (i + 1 + 2))
    set e₂ : Sym2 Vec2 := s(T.points (i + 2 + 1), T.points (i + 2 + 2))
    have hfilt : (SimplexSpline.triEdgeSet T).filter (fun e ↦ T.points i ∈ e) = {e₁, e₂} := by
      ext e
      simp only [Finset.mem_filter, mem_triEdgeSet_iff_exists_opposite, Finset.mem_insert,
        Finset.mem_singleton, e₁, e₂]
      constructor
      · rintro ⟨⟨k, rfl⟩, hmem⟩
        rw [Sym2.mem_iff, T.independent.injective.eq_iff, T.independent.injective.eq_iff] at hmem
        have hk : k = i + 1 ∨ k = i + 2 := by
          revert hmem; fin_cases i <;> fin_cases k <;> decide
        rcases hk with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]
      · rintro (rfl | rfl)
        · refine ⟨⟨i + 1, rfl⟩, Sym2.mem_iff.mpr (Or.inr (congrArg T.points ?_))⟩
          fin_cases i <;> decide
        · refine ⟨⟨i + 2, rfl⟩, Sym2.mem_iff.mpr (Or.inl (congrArg T.points ?_))⟩
          fin_cases i <;> decide
    have hne : e₁ ≠ e₂ := fun hEq ↦ by
      have h12 := (opposite_edge_eq_iff T (i + 1) (i + 2)).mp hEq
      revert h12; fin_cases i <;> decide
    rw [hfilt, Finset.sum_pair hne, edgeOutwardNormalVec_opposite, edgeOutwardNormalVec_opposite]
    have hperm : oppositeOutwardNormalVec T i +
        (oppositeOutwardNormalVec T (i + 1) + oppositeOutwardNormalVec T (i + 2)) =
        ∑ j : Fin 3, oppositeOutwardNormalVec T j := by
      rw [Fin.sum_univ_three]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
      · rw [show (0 + 1 : Fin 3) = 1 from rfl, show (0 + 2 : Fin 3) = 2 from rfl]; abel
      · rw [show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl]; abel
      · rw [show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl]; abel
    rw [hperm, sum_oppositeOutwardNormalVec_eq_zero]
  · rw [vertexOppositeOutwardNormalVec_of_notMem T hv, zero_add]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    obtain ⟨heT, hve⟩ := Finset.mem_filter.mp he
    obtain ⟨i, rfl⟩ := (mem_triEdgeSet_iff_exists_opposite T).mp heT
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact absurd (SimplexSpline.point_mem_triVertexSet T _) hv
    · exact absurd (SimplexSpline.point_mem_triVertexSet T _) hv

/-- A point lies in `T.closedSimplex` iff all three barycentric coordinates of `T` are
nonnegative. -/
theorem mem_closedSimplex_planarTriangle_iff_barycentricCoord_nonneg
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ T.closedSimplex ↔ ∀ i : Fin 3, 0 ≤ barycentricCoord T i x := by
  rw [Affine.Simplex.mem_closedSimplex_iff]
  constructor
  · rintro ⟨w, hw0, hw1, rfl⟩ i
    have hcomb : ∑ j : Fin 3, w j • T.points j = Finset.univ.affineCombination ℝ T.points w :=
      (Finset.affineCombination_eq_linear_combination _ _ _ hw1).symm
    rw [hcomb, barycentricCoord_def, ← simplexAffineBasis_def,
      (simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ i) hw1]
    exact hw0 i
  · intro h0
    refine ⟨fun i ↦ barycentricCoord T i x, h0, sum_barycentricCoord T x, ?_⟩
    rw [← Finset.affineCombination_eq_linear_combination _ _ _ (sum_barycentricCoord T x)]
    simpa only [barycentricCoord_def, simplexAffineBasis_def] using
      (simplexAffineBasis T).affineCombination_coord_eq_self x

/-- A point lies in `T.openSimplex` iff all three barycentric coordinates of `T` are strictly
positive. -/
theorem mem_openSimplex_planarTriangle_iff_barycentricCoord_pos
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ T.openSimplex ↔ ∀ i : Fin 3, 0 < barycentricCoord T i x := by
  rw [T.mem_openSimplex_iff]
  constructor
  · rintro ⟨α, hαpos, hαsum, rfl⟩ i
    rw [T.coordMap_eq_sum_coordBarycentric,
      ← Finset.affineCombination_eq_linear_combination _ _ _
        (Affine.Simplex.sum_coordBarycentric α),
      barycentricCoord_def, ← simplexAffineBasis_def,
      (simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ i)
        (Affine.Simplex.sum_coordBarycentric α)]
    cases i using Fin.cases with
    | zero => rw [Affine.Simplex.coordBarycentric_zero]; linarith
    | succ m => simpa using hαpos m
  · intro hpos
    let α : Vec2 := WithLp.toLp 2 ![barycentricCoord T 1 x, barycentricCoord T 2 x]
    have hsum := sum_barycentricCoord T x
    rw [Fin.sum_univ_three] at hsum
    refine ⟨α, fun m ↦ by
      rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl
      exacts [hpos 1, hpos 2], ?_, ?_⟩
    · rw [Fin.sum_univ_two]
      change barycentricCoord T 1 x + barycentricCoord T 2 x < 1
      linarith [hpos 0]
    · rw [T.coordMap_eq_sum_coordBarycentric]
      have hcb : Affine.Simplex.coordBarycentric α = fun i ↦ barycentricCoord T i x := by
        ext i
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
        · rw [Affine.Simplex.coordBarycentric_zero, Fin.sum_univ_two]
          change 1 - (barycentricCoord T 1 x + barycentricCoord T 2 x) = barycentricCoord T 0 x
          linarith
        · rfl
        · rfl
      rw [hcb, ← Finset.affineCombination_eq_linear_combination _ _ _ (sum_barycentricCoord T x)]
      simpa only [barycentricCoord_def, simplexAffineBasis_def] using
        (simplexAffineBasis T).affineCombination_coord_eq_self x

/-- Two affine real-valued maps on `ℝ²` that agree at both endpoints of a segment agree on the
entire segment. -/
theorem affineMap_eq_on_segment {f g : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : f u = g u) (hv : f v = g v)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segment ℝ u v) : f x = g x := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s, -, rfl⟩ := hx
  rw [AffineMap.lineMap_apply]
  have hf := f.map_vadd u (s • (v -ᵥ u))
  have hg := g.map_vadd u (s • (v -ᵥ u))
  have hfl : f.linear (v - u) = f v - f u := by
    have h1 := f.map_vadd u (v - u); simp only [vadd_eq_add, sub_add_cancel] at h1; linarith
  have hgl : g.linear (v - u) = g v - g u := by
    have h1 := g.map_vadd u (v - u); simp only [vadd_eq_add, sub_add_cancel] at h1; linarith
  simp only [vadd_eq_add, vsub_eq_sub, map_smul, smul_eq_mul] at hf hg ⊢
  rw [hf, hg, hfl, hgl, hu, hv]

end LocalTriangleGeometry

/-! ### 2. Mesh Incidence, Conformal Edge Bound, and Vertex-Star Normal Closure & Spanning -/

section MeshIncidenceAndVertexStars

variable {ι : Type*}

private lemma eq_or_add_eq_zero_of_inner_eq_zero_of_norm_eq {w n₁ n₂ : Vec2} (hw : w ≠ 0)
    (h1 : ⟪n₁, w⟫_ℝ = 0) (h2 : ⟪n₂, w⟫_ℝ = 0) (hn : ‖n₁‖ = ‖n₂‖) :
    n₁ = n₂ ∨ n₁ + n₂ = 0 := by
  have hw2 : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
    have hne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hne
  rw [PiLp.inner_apply, Fin.sum_univ_two] at h1 h2
  simp only [RCLike.inner_apply, conj_trivial] at h1 h2
  have hn_sq : n₁ 0 ^ 2 + n₁ 1 ^ 2 = n₂ 0 ^ 2 + n₂ 1 ^ 2 := by
    have hsq : ‖n₁‖ ^ 2 = ‖n₂‖ ^ 2 := congrArg (· ^ 2) hn
    simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hsq
  have hdet : n₁ 0 * n₂ 1 - n₁ 1 * n₂ 0 = 0 :=
    (mul_eq_zero.mp (show (w 0 ^ 2 + w 1 ^ 2) * (n₁ 0 * n₂ 1 - n₁ 1 * n₂ 0) = 0 by
      linear_combination (w 0 * n₂ 1 - w 1 * n₂ 0) * h1 -
        (w 0 * n₁ 1 - w 1 * n₁ 0) * h2)).resolve_left hw2
  have hprod : ‖n₁ - n₂‖ ^ 2 * ‖n₁ + n₂‖ ^ 2 = 0 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.add_apply]
    linear_combination (n₁ 0 ^ 2 + n₁ 1 ^ 2 - (n₂ 0 ^ 2 + n₂ 1 ^ 2)) * hn_sq +
      4 * (n₁ 0 * n₂ 1 - n₁ 1 * n₂ 0) * hdet
  rcases mul_eq_zero.mp hprod with hsub | hadd
  · exact Or.inl (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub)))
  · exact Or.inr (norm_eq_zero.mp (sq_eq_zero_iff.mp hadd))

private lemma crFaceBarycenter_planar_eq_midpoint (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    crFaceBarycenter T i = (2 : ℝ)⁻¹ • (T.points (i + 1) + T.points (i + 2)) := by
  rw [crFaceBarycenter_eq_sum]
  have herase : (Finset.univ : Finset (Fin 3)).erase i = {i + 1, i + 2} := by
    ext j; fin_cases i <;> fin_cases j <;> decide
  have hne : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  rw [herase, Finset.sum_pair hne, Nat.cast_ofNat]

private lemma midpoint_sub_smul_mem_openSimplex (T : Affine.Triangle ℝ Vec2) (i : Fin 3) {ε : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε < (4 * (1 + ∑ j : Fin 3,
      |⟪affineGrad (barycentricCoord T j), oppositeOutwardNormalVec T i⟫_ℝ|))⁻¹) :
    crFaceBarycenter T i - ε • oppositeOutwardNormalVec T i ∈ T.openSimplex := by
  set m := crFaceBarycenter T i
  set n := oppositeOutwardNormalVec T i
  set B : ℝ := 1 + ∑ j : Fin 3, |⟪affineGrad (barycentricCoord T j), n⟫_ℝ|
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [mem_openSimplex_planarTriangle_iff_barycentricCoord_pos]
  intro j
  have hval : barycentricCoord T j (m - ε • n) =
      barycentricCoord T j m - ε * ⟪affineGrad (barycentricCoord T j), n⟫_ℝ := by
    have hsub := inner_affineGrad_sub (barycentricCoord T j) m (m - ε • n)
    rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right] at hsub
    linarith
  rw [hval, barycentricCoord_apply_crFaceBarycenter]
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl, zero_sub]
    have hgn : ⟪affineGrad (barycentricCoord T j), n⟫_ℝ =
        -|T.orientationDet|⁻¹ * ‖n‖ ^ 2 := by
      have hn : affineGrad (barycentricCoord T j) = (-|T.orientationDet|)⁻¹ • n := by
        dsimp only [n]
        rw [oppositeOutwardNormalVec_def, inv_smul_smul₀
          (neg_ne_zero.mpr (abs_pos.mpr T.orientationDet_ne_zero).ne')]
      rw [hn, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, inv_neg, neg_mul]
    rw [hgn]
    have hpos_d : 0 < |T.orientationDet|⁻¹ := inv_pos.mpr (abs_pos.mpr T.orientationDet_ne_zero)
    have hpos_n : 0 < ‖n‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (oppositeOutwardNormalVec_ne_zero T j))
    have hneg : -|T.orientationDet|⁻¹ * ‖n‖ ^ 2 < 0 := by nlinarith
    nlinarith
  · rw [ite_eq_right hji, Nat.cast_ofNat]
    have hle_B : |⟪affineGrad (barycentricCoord T j), n⟫_ℝ| ≤ B := by
      have hmem : |⟪affineGrad (barycentricCoord T j), n⟫_ℝ| ≤
          ∑ k : Fin 3, |⟪affineGrad (barycentricCoord T k), n⟫_ℝ| :=
        Finset.single_le_sum (f := fun k : Fin 3 ↦ |⟪affineGrad (barycentricCoord T k), n⟫_ℝ|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      linarith
    have hmul : ε * |⟪affineGrad (barycentricCoord T j), n⟫_ℝ| < 1 / 4 := by
      have h1 : ε * B < 1 / 4 := by
        have := mul_lt_mul_of_pos_right hε1 (by positivity : 0 < 4 * B)
        rw [inv_mul_cancel₀ (by positivity)] at this
        linarith
      nlinarith [abs_nonneg ⟪affineGrad (barycentricCoord T j), n⟫_ℝ]
    have hle_self : ⟪affineGrad (barycentricCoord T j), n⟫_ℝ ≤
        |⟪affineGrad (barycentricCoord T j), n⟫_ℝ| :=
      le_abs_self _
    have hmul' : ε * ⟪affineGrad (barycentricCoord T j), n⟫_ℝ < 1 / 4 :=
      (mul_le_mul_of_nonneg_left hle_self hε0.le).trans_lt hmul
    rw [inner_affineGrad] at hmul'
    norm_num; linarith

/-- **Conformal shared-edge opposite-normal theorem**: if distinct triangles `t₁ ≠ t₂` in a
conformal triangulation `F` share an edge `e`, their scaled outward normal vectors across `e` sum
to zero. -/
theorem edgeOutwardNormalVec_add_eq_zero_of_ne
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) {t₁ t₂ : ι} (hne : t₁ ≠ t₂)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he₁ : e ∈ SimplexSpline.triEdgeSet (F t₁))
    (he₂ : e ∈ SimplexSpline.triEdgeSet (F t₂)) :
    edgeOutwardNormalVec (F t₁) e + edgeOutwardNormalVec (F t₂) e = 0 := by
  obtain ⟨i₁, rfl⟩ := (mem_triEdgeSet_iff_exists_opposite (F t₁)).mp he₁
  obtain ⟨i₂, hi₂⟩ := (mem_triEdgeSet_iff_exists_opposite (F t₂)).mp he₂
  set u := (F t₁).points (i₁ + 1)
  set v := (F t₁).points (i₁ + 2)
  have huv : u ≠ v := (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he₁).2.2.1
  set n₁ := edgeOutwardNormalVec (F t₁) s(u, v)
  set n₂ := edgeOutwardNormalVec (F t₂) s(u, v)
  have hn₁_eq : n₁ = oppositeOutwardNormalVec (F t₁) i₁ := edgeOutwardNormalVec_opposite (F t₁) i₁
  have hn₂_eq : n₂ = oppositeOutwardNormalVec (F t₂) i₂ := by
    dsimp only [n₂]; rw [← hi₂, edgeOutwardNormalVec_opposite]
  have hn_norm : ‖n₁‖ = ‖n₂‖ := by
    rw [norm_edgeOutwardNormalVec_of_mem (F t₁) he₁, norm_edgeOutwardNormalVec_of_mem (F t₂) he₂]
  have hn₁_orth : ⟪n₁, v - u⟫_ℝ = 0 := by
    rw [hn₁_eq]; exact inner_oppositeOutwardNormalVec_sub (F t₁) i₁
  have hn₂_orth : ⟪n₂, v - u⟫_ℝ = 0 := by
    rw [hn₂_eq]
    rcases Sym2.eq_iff.mp hi₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact inner_oppositeOutwardNormalVec_sub (F t₂) i₂
    · rw [← h1, ← h2, ← neg_sub, inner_neg_right, inner_oppositeOutwardNormalVec_sub, neg_zero]
  rcases eq_or_add_eq_zero_of_inner_eq_zero_of_norm_eq (sub_ne_zero.mpr huv.symm)
    hn₁_orth hn₂_orth hn_norm with heq | hadd
  · exfalso
    have hm_eq : crFaceBarycenter (F t₁) i₁ = crFaceBarycenter (F t₂) i₂ := by
      rw [crFaceBarycenter_planar_eq_midpoint, crFaceBarycenter_planar_eq_midpoint]
      rcases Sym2.eq_iff.mp hi₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, add_comm]
    set B₁ : ℝ := 1 + ∑ j : Fin 3,
      |⟪affineGrad (barycentricCoord (F t₁) j), oppositeOutwardNormalVec (F t₁) i₁⟫_ℝ|
    set B₂ : ℝ := 1 + ∑ j : Fin 3,
      |⟪affineGrad (barycentricCoord (F t₂) j), oppositeOutwardNormalVec (F t₂) i₂⟫_ℝ|
    have hB₁ : 0 < B₁ := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hB₂ : 0 < B₂ := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    set ε : ℝ := min ((8 * B₁)⁻¹) ((8 * B₂)⁻¹)
    have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_lt₁ : ε < (4 * B₁)⁻¹ := (min_le_left _ _).trans_lt
      (inv_strictAnti₀ (by positivity) (by linarith))
    have hε_lt₂ : ε < (4 * B₂)⁻¹ := (min_le_right _ _).trans_lt
      (inv_strictAnti₀ (by positivity) (by linarith))
    have hx₁ := midpoint_sub_smul_mem_openSimplex (F t₁) i₁ hε0 hε_lt₁
    have hx₂ := midpoint_sub_smul_mem_openSimplex (F t₂) i₂ hε0 hε_lt₂
    rw [← hm_eq, ← hn₂_eq, ← heq, hn₁_eq] at hx₂
    exact Set.disjoint_left.mp (SimplexSpline.openSimplex_disjoint_of_ne hF hne) hx₁ hx₂
  · exact hadd

/-- Across any shared conformal edge, the scaled boundary tangent vectors of distinct triangles sum
to zero. -/
theorem edgeTangentVec_add_eq_zero_of_ne
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) {t₁ t₂ : ι} (hne : t₁ ≠ t₂)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he₁ : e ∈ SimplexSpline.triEdgeSet (F t₁))
    (he₂ : e ∈ SimplexSpline.triEdgeSet (F t₂)) :
    edgeTangentVec (F t₁) e + edgeTangentVec (F t₂) e = 0 := by
  rw [edgeTangentVec_def, edgeTangentVec_def, ← map_add,
    edgeOutwardNormalVec_add_eq_zero_of_ne hF hne he₁ he₂, map_zero]

section FiniteMesh

variable [Fintype ι]

/-- The finite set of triangles `t : ι` containing a vertex `v` (`v ∈ triVertexSet (F t)`). -/
noncomputable def incidentTriangles (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : Finset ι :=
  @Finset.filter ι (fun t ↦ v ∈ SimplexSpline.triVertexSet (F t)) (Classical.decPred _)
    Finset.univ

theorem incidentTriangles_def (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    incidentTriangles F v =
      @Finset.filter ι (fun t ↦ v ∈ SimplexSpline.triVertexSet (F t)) (Classical.decPred _)
        Finset.univ := rfl

@[simp, grind =]
theorem mem_incidentTriangles_iff (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {v : EuclideanSpace ℝ (Fin 2)} {t : ι} :
    t ∈ incidentTriangles F v ↔ v ∈ SimplexSpline.triVertexSet (F t) := by
  simp [incidentTriangles_def]

theorem nonempty_incidentTriangles_iff (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {v : EuclideanSpace ℝ (Fin 2)} :
    (incidentTriangles F v).Nonempty ↔ v ∈ SimplexSpline.triVertices F := by
  simp [Finset.Nonempty, SimplexSpline.mem_triVertices_iff]

/-- The finite set of triangles `t : ι` having `e` among their edges (`e ∈ triEdgeSet (F t)`). -/
noncomputable def edgeIncidentTriangles (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : Finset ι :=
  @Finset.filter ι (fun t ↦ e ∈ SimplexSpline.triEdgeSet (F t)) (Classical.decPred _)
    Finset.univ

theorem edgeIncidentTriangles_def (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    edgeIncidentTriangles F e =
      @Finset.filter ι (fun t ↦ e ∈ SimplexSpline.triEdgeSet (F t)) (Classical.decPred _)
        Finset.univ := rfl

@[simp, grind =]
theorem mem_edgeIncidentTriangles_iff (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} {t : ι} :
    t ∈ edgeIncidentTriangles F e ↔ e ∈ SimplexSpline.triEdgeSet (F t) := by
  simp [edgeIncidentTriangles_def]

theorem nonempty_edgeIncidentTriangles_iff (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    (edgeIncidentTriangles F e).Nonempty ↔ e ∈ SimplexSpline.triEdges F := by
  simp [Finset.Nonempty, SimplexSpline.mem_triEdges_iff]

theorem edgeIncidentTriangles_subset_incidentTriangles
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} {v : EuclideanSpace ℝ (Fin 2)} (hve : v ∈ e) :
    edgeIncidentTriangles F e ⊆ incidentTriangles F v := fun t ht ↦ by
  rw [mem_edgeIncidentTriangles_iff] at ht
  rw [mem_incidentTriangles_iff]
  obtain ⟨i, rfl⟩ := (mem_triEdgeSet_iff_exists_opposite (F t)).mp ht
  rcases Sym2.mem_iff.mp hve with rfl | rfl
  · exact SimplexSpline.point_mem_triVertexSet (F t) _
  · exact SimplexSpline.point_mem_triVertexSet (F t) _

/-- **Fundamental conformal edge incidence theorem**: in any conformal triangulation `F`, at most
two triangles can be incident to a common edge `e`. -/
theorem card_edgeIncidentTriangles_le_two
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    (edgeIncidentTriangles F e).card ≤ 2 := by
  classical
  by_contra hgt
  have h2lt : 2 < (edgeIncidentTriangles F e).card := by omega
  obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp (by omega : 0 < (edgeIncidentTriangles F e).card)
  have h1lt : 1 < ((edgeIncidentTriangles F e).erase t₁).card := by
    rw [Finset.card_erase_of_mem ht₁]; omega
  obtain ⟨t₂, ht₂, t₃, ht₃, h23⟩ := Finset.one_lt_card.mp h1lt
  have h12 : t₁ ≠ t₂ := (Finset.mem_erase.mp ht₂).1.symm
  have h13 : t₁ ≠ t₃ := (Finset.mem_erase.mp ht₃).1.symm
  have he₁ := (mem_edgeIncidentTriangles_iff F).mp ht₁
  have he₂ := (mem_edgeIncidentTriangles_iff F).mp (Finset.mem_of_mem_erase ht₂)
  have he₃ := (mem_edgeIncidentTriangles_iff F).mp (Finset.mem_of_mem_erase ht₃)
  have hn12 := edgeOutwardNormalVec_add_eq_zero_of_ne hF h12 he₁ he₂
  have hn13 := edgeOutwardNormalVec_add_eq_zero_of_ne hF h13 he₁ he₃
  have hn23 := edgeOutwardNormalVec_add_eq_zero_of_ne hF h23 he₂ he₃
  have htwo : (2 : ℝ) • edgeOutwardNormalVec (F t₁) e = 0 := by
    rw [two_smul]
    calc edgeOutwardNormalVec (F t₁) e + edgeOutwardNormalVec (F t₁) e
        = (edgeOutwardNormalVec (F t₁) e + edgeOutwardNormalVec (F t₂) e) +
            (edgeOutwardNormalVec (F t₁) e + edgeOutwardNormalVec (F t₃) e) -
            (edgeOutwardNormalVec (F t₂) e + edgeOutwardNormalVec (F t₃) e) := by abel
      _ = 0 := by rw [hn12, hn13, hn23, add_zero, sub_zero]
  exact edgeOutwardNormalVec_ne_zero_of_mem (F t₁) he₁
    ((smul_eq_zero.mp htwo).resolve_left two_ne_zero)

/-- An edge `e` is an **interior edge** of `F` if it belongs to exactly two triangles of `F`. -/
def IsInteriorEdge (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (edgeIncidentTriangles F e).card = 2

theorem isInteriorEdge_def (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    IsInteriorEdge F e = ((edgeIncidentTriangles F e).card = 2) := rfl

@[simp, grind =]
theorem isInteriorEdge_iff (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    IsInteriorEdge F e ↔ (edgeIncidentTriangles F e).card = 2 := Iff.rfl

/-- An edge `e` is a **boundary edge** of `F` if it belongs to a unique triangle of `F`. -/
def IsBoundaryEdge (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (edgeIncidentTriangles F e).card = 1

theorem isBoundaryEdge_def (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    IsBoundaryEdge F e = ((edgeIncidentTriangles F e).card = 1) := rfl

@[simp, grind =]
theorem isBoundaryEdge_iff (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    IsBoundaryEdge F e ↔ (edgeIncidentTriangles F e).card = 1 := Iff.rfl

theorem IsInteriorEdge.mem_triEdges {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (h : IsInteriorEdge F e) :
    e ∈ SimplexSpline.triEdges F :=
  (nonempty_edgeIncidentTriangles_iff F).mp
    (Finset.card_pos.mp (by rw [(isInteriorEdge_iff F).mp h]; decide))

theorem IsBoundaryEdge.mem_triEdges {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (h : IsBoundaryEdge F e) :
    e ∈ SimplexSpline.triEdges F :=
  (nonempty_edgeIncidentTriangles_iff F).mp
    (Finset.card_pos.mp (by rw [(isBoundaryEdge_iff F).mp h]; decide))

theorem not_isBoundaryEdge_and_isInteriorEdge
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    ¬ (IsBoundaryEdge F e ∧ IsInteriorEdge F e) := by
  rintro ⟨hb, hi⟩; rw [isBoundaryEdge_iff] at hb; rw [isInteriorEdge_iff] at hi; omega

/-- Every edge of a conformal triangulation is either a boundary edge or an interior edge. -/
theorem isBoundaryEdge_or_isInteriorEdge_of_mem_triEdges
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ SimplexSpline.triEdges F) :
    IsBoundaryEdge F e ∨ IsInteriorEdge F e := by
  have hpos : 0 < (edgeIncidentTriangles F e).card :=
    Finset.card_pos.mpr ((nonempty_edgeIncidentTriangles_iff F).mpr he)
  have hle := card_edgeIncidentTriangles_le_two hF e
  rw [isBoundaryEdge_iff, isInteriorEdge_iff]; omega

theorem isInteriorEdge_iff_not_isBoundaryEdge_of_mem_triEdges
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ SimplexSpline.triEdges F) :
    IsInteriorEdge F e ↔ ¬ IsBoundaryEdge F e :=
  ⟨fun hi hb ↦ not_isBoundaryEdge_and_isInteriorEdge F e ⟨hb, hi⟩,
    fun hnb ↦ (isBoundaryEdge_or_isInteriorEdge_of_mem_triEdges hF he).resolve_left hnb⟩

/-- Across any interior edge `e` of a conformal triangulation, the outward normal vectors of its
incident triangles sum to zero. -/
theorem sum_edgeOutwardNormalVec_eq_zero_of_isInteriorEdge
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : IsInteriorEdge F e) :
    ∑ t ∈ edgeIncidentTriangles F e, edgeOutwardNormalVec (F t) e = 0 := by
  classical
  obtain ⟨t₁, t₂, hne, hpair⟩ := Finset.card_eq_two.mp he
  have ht₁ : e ∈ SimplexSpline.triEdgeSet (F t₁) :=
    (mem_edgeIncidentTriangles_iff F).mp (hpair ▸ Finset.mem_insert_self t₁ {t₂})
  have ht₂ : e ∈ SimplexSpline.triEdgeSet (F t₂) :=
    (mem_edgeIncidentTriangles_iff F).mp
      (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂))
  rw [hpair, Finset.sum_pair hne]
  exact edgeOutwardNormalVec_add_eq_zero_of_ne hF hne ht₁ ht₂

/-- Across any interior edge `e` of a conformal triangulation, the scaled boundary tangent vectors
of its incident triangles sum to zero. -/
theorem sum_edgeTangentVec_eq_zero_of_isInteriorEdge
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : IsInteriorEdge F e) :
    ∑ t ∈ edgeIncidentTriangles F e, edgeTangentVec (F t) e = 0 := by
  simp_rw [edgeTangentVec_def, ← map_sum,
    sum_edgeOutwardNormalVec_eq_zero_of_isInteriorEdge hF he, map_zero]

/-- On any edge `e ∈ triEdges F`, there exists a nonzero tangent vector orthogonal to
`edgeOutwardNormalVec (F t) e` for every incident triangle `t` (demonstrating rank-`1` normal span
at interior edge nodes). -/
theorem exists_ne_zero_forall_inner_edgeOutwardNormalVec_eq_zero
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ SimplexSpline.triEdges F) :
    ∃ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 ∧
      ∀ t ∈ edgeIncidentTriangles F e, ⟪x, edgeOutwardNormalVec (F t) e⟫_ℝ = 0 := by
  obtain ⟨t₀, ht₀⟩ := (SimplexSpline.mem_triEdges_iff F).mp he
  obtain ⟨i₀, rfl⟩ := (mem_triEdgeSet_iff_exists_opposite (F t₀)).mp ht₀
  set u := (F t₀).points (i₀ + 1)
  set v := (F t₀).points (i₀ + 2)
  have huv : u ≠ v := (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ ht₀).2.2.1
  refine ⟨v - u, sub_ne_zero.mpr huv.symm, fun t ht ↦ ?_⟩
  rw [real_inner_comm]
  obtain ⟨i, hi⟩ := (mem_triEdgeSet_iff_exists_opposite (F t)).mp
    ((mem_edgeIncidentTriangles_iff F).mp ht)
  rw [← hi, edgeOutwardNormalVec_opposite]
  rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact inner_oppositeOutwardNormalVec_sub (F t) i
  · rw [← h1, ← h2, ← neg_sub, inner_neg_right, inner_oppositeOutwardNormalVec_sub, neg_zero]

/-- A vertex `v` of `F` is an **interior vertex** if `v ∈ triVertices F` and every mesh edge `e`
incident to `v` is an interior edge. -/
def IsInteriorVertex (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  v ∈ SimplexSpline.triVertices F ∧
    ∀ e ∈ SimplexSpline.triEdges F, v ∈ e → IsInteriorEdge F e

theorem isInteriorVertex_def (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    IsInteriorVertex F v =
      (v ∈ SimplexSpline.triVertices F ∧
        ∀ e ∈ SimplexSpline.triEdges F, v ∈ e → IsInteriorEdge F e) := rfl

@[simp, grind =]
theorem isInteriorVertex_iff (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {v : EuclideanSpace ℝ (Fin 2)} :
    IsInteriorVertex F v ↔
      v ∈ SimplexSpline.triVertices F ∧
        ∀ e ∈ SimplexSpline.triEdges F, v ∈ e → IsInteriorEdge F e := Iff.rfl

theorem IsInteriorVertex.nonempty_incidentTriangles
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : IsInteriorVertex F v) :
    (incidentTriangles F v).Nonempty :=
  (nonempty_incidentTriangles_iff F).mpr hv.1

/-- **Vertex-star opposite-edge normal closure**: at every interior vertex `v` of a conformal
triangulation `F`, the scaled opposite-edge outward normal vectors over `t ∈ incidentTriangles F v`
sum to zero. -/
theorem sum_vertexOppositeOutwardNormalVec_eq_zero
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : IsInteriorVertex F v) :
    ∑ t ∈ incidentTriangles F v, vertexOppositeOutwardNormalVec (F t) v = 0 := by
  classical
  have hloc : ∀ t : ι, vertexOppositeOutwardNormalVec (F t) v =
      -∑ e ∈ (SimplexSpline.triEdgeSet (F t)).filter (fun e ↦ v ∈ e),
        edgeOutwardNormalVec (F t) e := fun t ↦
    eq_neg_of_add_eq_zero_left
      (vertexOppositeOutwardNormalVec_add_sum_incidentEdges_eq_zero (F t) v)
  simp_rw [hloc, Finset.sum_neg_distrib, neg_eq_zero]
  set E_v := (SimplexSpline.triEdges F).filter (fun e ↦ v ∈ e)
  have hinner : ∀ t ∈ incidentTriangles F v,
      ∑ e ∈ (SimplexSpline.triEdgeSet (F t)).filter (fun e ↦ v ∈ e),
        edgeOutwardNormalVec (F t) e =
      ∑ e ∈ E_v, if e ∈ SimplexSpline.triEdgeSet (F t) then edgeOutwardNormalVec (F t) e
        else 0 := fun t _ ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e
    simp only [Finset.mem_filter, E_v, SimplexSpline.mem_triEdges_iff]
    exact ⟨fun ⟨heT, hve⟩ ↦ ⟨⟨⟨t, heT⟩, hve⟩, heT⟩, fun ⟨⟨_, hve⟩, heT⟩ ↦ ⟨heT, hve⟩⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  obtain ⟨heF, hve⟩ := Finset.mem_filter.mp he
  rw [← Finset.sum_filter]
  have hset : (incidentTriangles F v).filter (fun t ↦ e ∈ SimplexSpline.triEdgeSet (F t)) =
      edgeIncidentTriangles F e := by
    ext t
    simp only [Finset.mem_filter, mem_incidentTriangles_iff, mem_edgeIncidentTriangles_iff]
    exact ⟨fun h ↦ h.2, fun het ↦
      ⟨(mem_incidentTriangles_iff F).mp
        (edgeIncidentTriangles_subset_incidentTriangles F hve
          ((mem_edgeIncidentTriangles_iff F).mpr het)), het⟩⟩
  rw [hset]
  exact sum_edgeOutwardNormalVec_eq_zero_of_isInteriorEdge hF (hv.2 e heF hve)

/-- **Vertex-star opposite-edge tangent closure**: at every interior vertex `v` of a conformal
triangulation `F`, the scaled opposite-edge tangent vectors over `t ∈ incidentTriangles F v` sum to
zero. -/
theorem sum_vertexOppositeTangentVec_eq_zero
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : IsInteriorVertex F v) :
    ∑ t ∈ incidentTriangles F v, vertexOppositeTangentVec (F t) v = 0 := by
  simp_rw [vertexOppositeTangentVec_def, ← map_sum,
    sum_vertexOppositeOutwardNormalVec_eq_zero hF hv, map_zero]

private lemma skew_inner_curl2D_identity (z u a : Vec2) :
    ‖z‖ ^ 2 * ⟪EuclideanSpace.curl2Dₗᵢ u, a⟫_ℝ =
      ⟪u, EuclideanSpace.rotQuarterFinTwoₗᵢ z⟫_ℝ * ⟪a, z⟫_ℝ -
        ⟪u, z⟫_ℝ * ⟪a, EuclideanSpace.rotQuarterFinTwoₗᵢ z⟫_ℝ := by
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, EuclideanSpace.curl2Dₗᵢ_apply_zero,
    EuclideanSpace.curl2Dₗᵢ_apply_one, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero,
    EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]
  ring

private lemma third_vertex_of_mem_triEdgeSet (T : Affine.Triangle ℝ Vec2) {v w : Vec2}
    (he : s(v, w) ∈ SimplexSpline.triEdgeSet T) :
    ∃ i : Fin 3, T.points i ≠ v ∧ T.points i ≠ w ∧
      s(T.points (i + 1), T.points (i + 2)) = s(v, w) ∧
      ⟪edgeOutwardNormalVec T s(v, w), T.points i - v⟫_ℝ = -|T.orientationDet| ∧
      ∃ c : ℝ, edgeOutwardNormalVec T s(v, w) = c • EuclideanSpace.curl2Dₗᵢ (w - v) := by
  obtain ⟨i, hi⟩ := (mem_triEdgeSet_iff_exists_opposite T).mp he
  have hne1 : i ≠ i + 1 := by fin_cases i <;> decide
  have hne2 : i ≠ i + 2 := by fin_cases i <;> decide
  refine ⟨i, ?_, ?_, hi, ?_, ?_⟩
  · rcases Sym2.eq_iff.mp hi with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact T.independent.injective.ne hne1
    · exact T.independent.injective.ne hne2
  · rcases Sym2.eq_iff.mp hi with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact T.independent.injective.ne hne2
    · exact T.independent.injective.ne hne1
  · rw [← hi, edgeOutwardNormalVec_opposite]
    rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact inner_oppositeOutwardNormalVec_vertex_sub T i
    · have hsub : T.points i - T.points (i + 2) =
          (T.points i - T.points (i + 1)) - (T.points (i + 2) - T.points (i + 1)) := by abel
      rw [hsub, inner_sub_right, inner_oppositeOutwardNormalVec_vertex_sub,
        inner_oppositeOutwardNormalVec_sub, sub_zero]
  · rw [← hi, edgeOutwardNormalVec_opposite, oppositeOutwardNormalVec_eq_sign_smul_curl2D]
    rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨|T.orientationDet| / T.orientationDet, rfl⟩
    · refine ⟨-(|T.orientationDet| / T.orientationDet), ?_⟩
      rw [neg_smul, ← smul_neg, ← map_neg, neg_sub]

/-- **Vertex-star opposite-edge normal spanning**: at every interior vertex `v` of a conformal
triangulation `F`, the opposite-edge outward normal vectors span `ℝ²`, i.e., any vector orthogonal
to all of them is zero. -/
theorem eq_zero_of_forall_inner_vertexOppositeOutwardNormalVec_eq_zero
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : IsInteriorVertex F v)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ t ∈ incidentTriangles F v, ⟪x, vertexOppositeOutwardNormalVec (F t) v⟫_ℝ = 0) :
    x = 0 := by
  by_contra hx0
  classical
  set y : Vec2 := EuclideanSpace.rotQuarterFinTwoₗᵢ x
  have hy0 : y ≠ 0 := fun h ↦
    hx0 (EuclideanSpace.rotQuarterFinTwoₗᵢ.injective (h.trans (map_zero _).symm))
  have hopp_eq : ∀ t ∈ incidentTriangles F v, ∀ a ∈ SimplexSpline.triVertexSet (F t),
      ∀ b ∈ SimplexSpline.triVertexSet (F t), a ≠ v → b ≠ v → ⟪a - v, y⟫_ℝ = ⟪b - v, y⟫_ℝ := by
    intro t ht a ha b hb hav hbv
    by_cases hab : a = b
    · rw [hab]
    · obtain ⟨iv, hiv⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t)).mp
        ((mem_incidentTriangles_iff F).mp ht)
      obtain ⟨ia, rfl⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t)).mp ha
      obtain ⟨ib, rfl⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t)).mp hb
      subst hiv
      have hiav : ia ≠ iv := fun h ↦ hav (congrArg (F t).points h)
      have hibv : ib ≠ iv := fun h ↦ hbv (congrArg (F t).points h)
      have hiab : ia ≠ ib := fun h ↦ hab (congrArg (F t).points h)
      have hpair : s((F t).points (iv + 1), (F t).points (iv + 2)) =
          s((F t).points ia, (F t).points ib) := by
        rw [Sym2.eq_iff, (F t).independent.injective.eq_iff, (F t).independent.injective.eq_iff,
          (F t).independent.injective.eq_iff, (F t).independent.injective.eq_iff]
        revert hiav hibv hiab; fin_cases iv <;> fin_cases ia <;> fin_cases ib <;> decide
      have hxt := hx t ht
      rw [vertexOppositeOutwardNormalVec_points, oppositeOutwardNormalVec_eq_sign_smul_curl2D,
        inner_smul_right, mul_eq_zero] at hxt
      have hcurl0 : ⟪EuclideanSpace.curl2Dₗᵢ ((F t).points (iv + 2) - (F t).points (iv + 1)),
          x⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hxt.resolve_left (div_ne_zero (abs_pos.mpr (F t).orientationDet_ne_zero).ne'
          (F t).orientationDet_ne_zero)
      rw [EuclideanSpace.inner_curl2Dₗᵢ_eq_inner_rotQuarterFinTwoₗᵢ] at hcurl0
      have hsub0 : ⟪(F t).points ib - (F t).points ia, y⟫_ℝ = 0 := by
        rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [← h1, ← h2]
        · rw [← h1, ← h2, ← neg_sub, inner_neg_left, hcurl0, neg_zero]
      have hsplit : (F t).points ib - (F t).points ia =
          ((F t).points ib - (F t).points iv) - ((F t).points ia - (F t).points iv) := by abel
      rw [hsplit, inner_sub_left, sub_eq_zero] at hsub0
      exact hsub0.symm
  obtain ⟨t₀, ht₀⟩ := hv.nonempty_incidentTriangles
  obtain ⟨iv₀, hiv₀⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t₀)).mp
    ((mem_incidentTriangles_iff F).mp ht₀)
  set w₀ := (F t₀).points (iv₀ + 1)
  have hw₀_ne : w₀ ≠ v := by
    rw [← hiv₀]; exact (F t₀).independent.injective.ne (by fin_cases iv₀ <;> decide)
  set c₀ : ℝ := ⟪w₀ - v, y⟫_ℝ
  have hc₀ : c₀ ≠ 0 := fun hc0 ↦ by
    set w₁ := (F t₀).points (iv₀ + 2)
    have hw₁_ne : w₁ ≠ v := by
      rw [← hiv₀]; exact (F t₀).independent.injective.ne (by fin_cases iv₀ <;> decide)
    have hw₁_eq : ⟪w₁ - v, y⟫_ℝ = 0 := by
      rw [hopp_eq t₀ ht₀ w₁ (SimplexSpline.point_mem_triVertexSet _ _) w₀
        (SimplexSpline.point_mem_triVertexSet _ _) hw₁_ne hw₀_ne]; exact hc0
    have hy_eq : y = 0 := eq_of_inner_sub_points_eq (F t₀) iv₀
      (by
        have hsub : w₁ - w₀ = (w₁ - v) - (w₀ - v) := by abel
        rw [real_inner_comm, hsub, inner_sub_left, hw₁_eq]
        change _ = ⟪0, _⟫_ℝ
        rw [show ⟪w₀ - v, y⟫_ℝ = c₀ from rfl, hc0, sub_self, inner_zero_left])
      (by
        rw [hiv₀, real_inner_comm, ← neg_sub, inner_neg_left,
          show ⟪(F t₀).points (iv₀ + 1) - v, y⟫_ℝ = c₀ from rfl, hc0, neg_zero, inner_zero_left])
    exact hy0 hy_eq
  set z : Vec2 := c₀⁻¹ • y
  have hz0 : z ≠ 0 := smul_ne_zero (inv_ne_zero hc₀) hy0
  have hopp_z : ∀ t ∈ incidentTriangles F v, ∀ a ∈ SimplexSpline.triVertexSet (F t),
      ∀ b ∈ SimplexSpline.triVertexSet (F t), a ≠ v → b ≠ v → ⟪a - v, z⟫_ℝ = ⟪b - v, z⟫_ℝ := by
    intro t ht a ha b hb hav hbv
    simp only [z, inner_smul_right]
    rw [hopp_eq t ht a ha b hb hav hbv]
  set S : Finset ι := (incidentTriangles F v).filter fun t ↦
    ∀ w ∈ SimplexSpline.triVertexSet (F t), w ≠ v → ⟪w - v, z⟫_ℝ = 1
  have ht₀S : t₀ ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨ht₀, fun w hw hwne ↦ ?_⟩
    rw [hopp_z t₀ ht₀ w hw w₀ (SimplexSpline.point_mem_triVertexSet _ _) hwne hw₀_ne]
    simp only [z, inner_smul_right]
    exact inv_mul_cancel₀ hc₀
  set W : Finset Vec2 := S.biUnion fun t ↦ (SimplexSpline.triVertexSet (F t)).erase v
  have hW_ne : W.Nonempty := ⟨w₀, Finset.mem_biUnion.mpr
    ⟨t₀, ht₀S, Finset.mem_erase.mpr ⟨hw₀_ne, SimplexSpline.point_mem_triVertexSet _ _⟩⟩⟩
  have hW_z : ∀ w ∈ W, ⟪w - v, z⟫_ℝ = 1 := fun w hw ↦ by
    obtain ⟨t, htS, hwT⟩ := Finset.mem_biUnion.mp hw
    exact (Finset.mem_filter.mp htS).2 w (Finset.mem_of_mem_erase hwT) (Finset.mem_erase.mp hwT).1
  let f : Vec2 → ℝ := fun w ↦ ⟪w - v, EuclideanSpace.rotQuarterFinTwoₗᵢ z⟫_ℝ
  obtain ⟨w_max, hw_max_mem, hw_max⟩ := W.exists_max_image f hW_ne
  obtain ⟨t₁, ht₁S, hw_max_t₁⟩ := Finset.mem_biUnion.mp hw_max_mem
  have hw_max_ne : w_max ≠ v := (Finset.mem_erase.mp hw_max_t₁).1
  have he_t₁ : s(v, w_max) ∈ SimplexSpline.triEdgeSet (F t₁) := by
    obtain ⟨iv₁, hiv₁⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t₁)).mp
      ((mem_incidentTriangles_iff F).mp (Finset.mem_filter.mp ht₁S).1)
    obtain ⟨iw₁, hiw₁⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t₁)).mp
      (Finset.mem_of_mem_erase hw_max_t₁)
    rw [← hiv₁, ← hiw₁]
    exact SimplexSpline.edge_mem_triEdgeSet_of_ne (F t₁)
      (fun h ↦ hw_max_ne (hiw₁.symm.trans ((congrArg (F t₁).points h.symm).trans hiv₁)))
  have he_int : IsInteriorEdge F s(v, w_max) := hv.2 _
    ((SimplexSpline.mem_triEdges_iff F).mpr ⟨t₁, he_t₁⟩) (Sym2.mem_iff.mpr (Or.inl rfl))
  obtain ⟨ta, tb, htab, hpair⟩ := Finset.card_eq_two.mp he_int
  have ht₁_mem : t₁ ∈ edgeIncidentTriangles F s(v, w_max) :=
    (mem_edgeIncidentTriangles_iff F).mpr he_t₁
  obtain ⟨t₂, ht₂_ne, he_t₂⟩ : ∃ t₂, t₁ ≠ t₂ ∧ s(v, w_max) ∈ SimplexSpline.triEdgeSet (F t₂) := by
    rw [hpair] at ht₁_mem
    rcases Finset.mem_insert.mp ht₁_mem with rfl | ht₁b
    · exact ⟨tb, htab, (mem_edgeIncidentTriangles_iff F).mp
        (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self tb))⟩
    · obtain rfl : t₁ = tb := Finset.mem_singleton.mp ht₁b
      exact ⟨ta, htab.symm, (mem_edgeIncidentTriangles_iff F).mp
        (hpair ▸ Finset.mem_insert_self ta {t₁})⟩
  have ht₂_inc : t₂ ∈ incidentTriangles F v :=
    edgeIncidentTriangles_subset_incidentTriangles F (Sym2.mem_iff.mpr (Or.inl rfl))
      ((mem_edgeIncidentTriangles_iff F).mpr he_t₂)
  have hw_max_in_t₂ : w_max ∈ SimplexSpline.triVertexSet (F t₂) :=
    (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he_t₂).2.1
  have ht₂S : t₂ ∈ S := Finset.mem_filter.mpr ⟨ht₂_inc, fun w hw hwne ↦
    (hopp_z t₂ ht₂_inc w hw w_max hw_max_in_t₂ hwne hw_max_ne).trans (hW_z w_max hw_max_mem)⟩
  obtain ⟨i₁, hw₁_v, -, -, hin₁, c₁, hc₁⟩ := third_vertex_of_mem_triEdgeSet (F t₁) he_t₁
  obtain ⟨i₂, hw₂_v, -, -, hin₂, -⟩ := third_vertex_of_mem_triEdgeSet (F t₂) he_t₂
  set w₁ := (F t₁).points i₁
  set w₂ := (F t₂).points i₂
  have hw₁W : w₁ ∈ W := Finset.mem_biUnion.mpr
    ⟨t₁, ht₁S, Finset.mem_erase.mpr ⟨hw₁_v, SimplexSpline.point_mem_triVertexSet _ _⟩⟩
  have hw₂W : w₂ ∈ W := Finset.mem_biUnion.mpr
    ⟨t₂, ht₂S, Finset.mem_erase.mpr ⟨hw₂_v, SimplexSpline.point_mem_triVertexSet _ _⟩⟩
  set n_star := edgeOutwardNormalVec (F t₁) s(v, w_max)
  have hn₂_neg : edgeOutwardNormalVec (F t₂) s(v, w_max) = -n_star :=
    eq_neg_of_add_eq_zero_right (edgeOutwardNormalVec_add_eq_zero_of_ne hF ht₂_ne he_t₁ he_t₂)
  rw [hn₂_neg, inner_neg_left, neg_eq_iff_eq_neg, neg_neg] at hin₂
  have hid : ∀ w ∈ W, ‖z‖ ^ 2 * ⟪n_star, w - v⟫_ℝ = c₁ * (f w_max - f w) := fun w hw ↦ by
    rw [hc₁, inner_smul_left, conj_trivial, ← mul_assoc, mul_comm (‖z‖ ^ 2), mul_assoc,
      skew_inner_curl2D_identity, hW_z w hw, hW_z w_max hw_max_mem]
    dsimp only [f]; ring
  have hp1 := hid w₁ hw₁W
  have hp2 := hid w₂ hw₂W
  have hprod_eq : (‖z‖ ^ 2 * ⟪n_star, w₁ - v⟫_ℝ) * (‖z‖ ^ 2 * ⟪n_star, w₂ - v⟫_ℝ) =
      c₁ ^ 2 * ((f w_max - f w₁) * (f w_max - f w₂)) := by
    rw [hp1, hp2]; ring
  have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz0)
  have hd₁_pos : 0 < |(F t₁).orientationDet| := abs_pos.mpr (F t₁).orientationDet_ne_zero
  have hd₂_pos : 0 < |(F t₂).orientationDet| := abs_pos.mpr (F t₂).orientationDet_ne_zero
  have hlhs_neg : (‖z‖ ^ 2 * ⟪n_star, w₁ - v⟫_ℝ) * (‖z‖ ^ 2 * ⟪n_star, w₂ - v⟫_ℝ) < 0 := by
    rw [hin₁, hin₂]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hz_pos (neg_neg_of_pos hd₁_pos))
      (mul_pos hz_pos hd₂_pos)
  have hrhs_nonneg : 0 ≤ c₁ ^ 2 * ((f w_max - f w₁) * (f w_max - f w₂)) :=
    mul_nonneg (sq_nonneg c₁)
      (mul_nonneg (sub_nonneg.mpr (hw_max w₁ hw₁W)) (sub_nonneg.mpr (hw_max w₂ hw₂W)))
  linarith

/-- **Vertex-star opposite-edge tangent spanning**: at every interior vertex `v` of a conformal
triangulation `F`, any vector orthogonal to all opposite-edge tangent vectors around `v` is
zero. -/
theorem eq_zero_of_forall_inner_vertexOppositeTangentVec_eq_zero
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : IsInteriorVertex F v)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ t ∈ incidentTriangles F v, ⟪x, vertexOppositeTangentVec (F t) v⟫_ℝ = 0) :
    x = 0 := by
  have hcurl : EuclideanSpace.curl2Dₗᵢ x = 0 :=
    eq_zero_of_forall_inner_vertexOppositeOutwardNormalVec_eq_zero hF hv fun t ht ↦ by
      rw [EuclideanSpace.inner_curl2Dₗᵢ_eq_inner_rotQuarterFinTwoₗᵢ, ← vertexOppositeTangentVec_def]
      exact hx t ht
  exact EuclideanSpace.curl2Dₗᵢ.injective (hcurl.trans (map_zero _).symm)

/-- **Positive definiteness of the vertex-star normal Gram quadratic form**: for every interior
vertex `v`, strictly positive weights `w`, and nonzero `x ∈ ℝ²`,
`0 < ∑ t ∈ incidentTriangles F v, w t * ⟪x, vertexOppositeOutwardNormalVec (F t) v⟫_ℝ ^ 2`. -/
theorem pos_sum_sq_inner_vertexOppositeOutwardNormalVec
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : IsInteriorVertex F v)
    {w : ι → ℝ} (hw : ∀ t ∈ incidentTriangles F v, 0 < w t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < ∑ t ∈ incidentTriangles F v, w t * ⟪x, vertexOppositeOutwardNormalVec (F t) v⟫_ℝ ^ 2 := by
  by_contra hle
  have hzero : ∑ t ∈ incidentTriangles F v,
      w t * ⟪x, vertexOppositeOutwardNormalVec (F t) v⟫_ℝ ^ 2 = 0 :=
    le_antisymm (not_lt.mp hle)
      (Finset.sum_nonneg fun t ht ↦ mul_nonneg (hw t ht).le (sq_nonneg _))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun t ht ↦ mul_nonneg (hw t ht).le (sq_nonneg _))).mp hzero
  exact hx (eq_zero_of_forall_inner_vertexOppositeOutwardNormalVec_eq_zero hF hv fun t ht ↦
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall t ht)).resolve_left (hw t ht).ne'))

/-- **Positive definiteness of the vertex-star tangent Gram quadratic form**: for every interior
vertex `v`, strictly positive weights `w`, and nonzero `x ∈ ℝ²`,
`0 < ∑ t ∈ incidentTriangles F v, w t * ⟪x, vertexOppositeTangentVec (F t) v⟫_ℝ ^ 2`. -/
theorem pos_sum_sq_inner_vertexOppositeTangentVec
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : IsInteriorVertex F v)
    {w : ι → ℝ} (hw : ∀ t ∈ incidentTriangles F v, 0 < w t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < ∑ t ∈ incidentTriangles F v, w t * ⟪x, vertexOppositeTangentVec (F t) v⟫_ℝ ^ 2 := by
  by_contra hle
  have hzero : ∑ t ∈ incidentTriangles F v,
      w t * ⟪x, vertexOppositeTangentVec (F t) v⟫_ℝ ^ 2 = 0 :=
    le_antisymm (not_lt.mp hle)
      (Finset.sum_nonneg fun t ht ↦ mul_nonneg (hw t ht).le (sq_nonneg _))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun t ht ↦ mul_nonneg (hw t ht).le (sq_nonneg _))).mp hzero
  exact hx (eq_zero_of_forall_inner_vertexOppositeTangentVec_eq_zero hF hv fun t ht ↦
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall t ht)).resolve_left (hw t ht).ne'))

end FiniteMesh

end MeshIncidenceAndVertexStars

end FiniteElement
