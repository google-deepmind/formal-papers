module

public import PaperLib.Analysis.CalculusOfVariations.ShapeDerivative
public import PaperLib.Geometry.Euclidean.SimplexMetric
public import PaperLib.NumericalAnalysis.FiniteElement.CrouzeixRaviart
public import PaperLib.NumericalAnalysis.SimplexSpline.Volumetric

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Planar Triangle Geometry, Normals, and Simplicial Beta Integrals

This module develops geometric and quadrature foundations on Euclidean simplices and planar
triangles `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`:

1. **Planar triangle edge geometry and exact divergence identity**: signed area `triSignedArea`,
   unsigned area `triArea`, orientation sign `triOrientation`, opposite edge endpoints `edgeStart`
   and `edgeEnd`, affine edge parametrizations `edgeParam`, positive edge lengths `edgeLength`,
   outward unit normals `edgeOutwardNormal`, counterclockwise unit tangents `edgeUnitTangent`,
   direct orthonormal frames, exact barycentric gradient formulas, and
   `HasAffineDivergenceIdentity` on every nondegenerate planar triangle.
2. **Exact simplicial Dirichlet / Beta monomial integrals**: multivariate power integrals over
   `TauCeti.fullSimplex m`, barycentric monomial integrals over `σ.closedSimplex` and planar
   triangles `T.closedSimplex`, the cubic bubble `triBubble`, normalized bubble integral, and exact
   degree-`3` bubble-weighted barycentric Gram entries `1 / 420` and `1 / 630`.

## Main declarations

* `FiniteElement.triSignedArea`, `FiniteElement.triArea`, `FiniteElement.triOrientation`,
  `FiniteElement.edgeStart`, `FiniteElement.edgeEnd`, `FiniteElement.edgeParam`,
  `FiniteElement.edgeLength`, `FiniteElement.edgeOutwardNormal`, `FiniteElement.edgeUnitTangent`,
  `FiniteElement.two_mul_triArea_smul_affineGrad_barycentricCoord`,
  `FiniteElement.hasAffineDivergenceIdentity_triangle`.
* `FiniteElement.integral_sub_sum_pow_mul_prod_pow_fullSimplex`,
  `FiniteElement.integral_monomial_fullSimplex_two`,
  `FiniteElement.integral_prod_barycentricCoord_pow`,
  `FiniteElement.integral_barycentricCoord_pow_mul`, `FiniteElement.triBubble`,
  `FiniteElement.integral_sixty_mul_barycentricCoord`,
  `FiniteElement.inv_triArea_mul_integral_triBubble_mul_barycentricCoord`.

## References

* Remi Abgrall, Yongle Liu, Mario Ricchiuto, *On the involution preserving properties of
  semi-discrete Active Flux methods on simplex*, arXiv:2610.04349 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace FiniteElement

open Finset Filter MeasureTheory Set WithLp
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Planar Triangle Edge Geometry, Signed/Unsigned Area, and Normals -/

section TriangleGeometry

private lemma linearMap_det_fin2 (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det L =
      L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
      L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

private lemma eq_of_inner_points_succ_sub_zero_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u w : EuclideanSpace ℝ (Fin 2)}
    (h1 : ⟪u, T.points 1 - T.points 0⟫_ℝ = ⟪w, T.points 1 - T.points 0⟫_ℝ)
    (h2 : ⟪u, T.points 2 - T.points 0⟫_ℝ = ⟪w, T.points 2 - T.points 0⟫_ℝ) : u = w := by
  obtain ⟨α, hα⟩ := T.coordLinear_bijective.2 (u - w)
  have horth : ∀ j : Fin 2, ⟪u - w, T.points j.succ - T.points 0⟫_ℝ = 0 := fun j ↦ by
    fin_cases j
    · rw [inner_sub_left, sub_eq_zero]; exact h1
    · rw [inner_sub_left, sub_eq_zero]; exact h2
  have hzero : ⟪u - w, u - w⟫_ℝ = 0 := by
    calc ⟪u - w, u - w⟫_ℝ
        = ⟪u - w, Affine.Simplex.coordLinear T α⟫_ℝ := by rw [hα]
      _ = ∑ j : Fin 2, α j * ⟪u - w, T.points j.succ - T.points 0⟫_ℝ := by
          rw [Affine.Simplex.coordLinear_apply, inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_smul_right]
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [horth j, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Signed area `det(T.coordLinear) / 2` of a planar triangle `T`. -/
noncomputable def triSignedArea (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  T.orientationDet / 2

theorem triSignedArea_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triSignedArea T = T.orientationDet / 2 := rfl

/-- Twice `triSignedArea T` equals `LinearMap.det T.coordLinear`. -/
theorem two_mul_triSignedArea (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    2 * triSignedArea T = LinearMap.det T.coordLinear := by
  rw [triSignedArea_def, Affine.Simplex.orientationDet_def]; ring

/-- Explicit coordinate formula for `triSignedArea T` in terms of `T.points`. -/
theorem triSignedArea_eq_coords (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triSignedArea T =
      ((T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
        (T.points 1 1 - T.points 0 1) * (T.points 2 0 - T.points 0 0)) / 2 := by
  rw [triSignedArea_def, Affine.Simplex.orientationDet_def, linearMap_det_fin2]
  simp only [Affine.Simplex.coordLinear_single, one_smul, PiLp.sub_apply,
    show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  ring

/-- Every nondegenerate planar affine triangle has nonzero signed area. -/
theorem triSignedArea_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triSignedArea T ≠ 0 :=
  div_ne_zero T.orientationDet_ne_zero two_ne_zero

@[simp, grind =]
theorem triSignedArea_pos_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < triSignedArea T ↔ T.IsPositivelyOriented := by
  rw [triSignedArea_def, Affine.Simplex.isPositivelyOriented_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Positive Lebesgue area `volume.real T.closedSimplex` of a planar triangle `T`. -/
noncomputable def triArea (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  volume.real T.closedSimplex

theorem triArea_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triArea T = volume.real T.closedSimplex := rfl

/-- Every planar affine triangle has strictly positive area `0 < triArea T`. -/
theorem triArea_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : 0 < triArea T :=
  SimplexSpline.volume_real_closedSimplex_pos T

theorem triArea_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : triArea T ≠ 0 :=
  (triArea_pos T).ne'

/-- Exact bridge between Lebesgue area and signed area: `triArea T = |triSignedArea T|`. -/
theorem triArea_eq_abs_triSignedArea (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triArea T = |triSignedArea T| := by
  rw [triArea_def, SimplexSpline.volume_real_closedSimplex, ← two_mul_triSignedArea]
  norm_num [abs_mul]

/-- For a positively oriented triangle `T`, `triArea T = triSignedArea T`. -/
theorem triArea_eq_triSignedArea_of_isPositivelyOriented
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (h : T.IsPositivelyOriented) :
    triArea T = triSignedArea T := by
  rw [triArea_eq_abs_triSignedArea, abs_of_pos ((triSignedArea_pos_iff T).mpr h)]

/-- For a negatively oriented triangle `T`, `triArea T = -triSignedArea T`. -/
theorem triArea_eq_neg_triSignedArea_of_not_isPositivelyOriented
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (h : ¬ T.IsPositivelyOriented) :
    triArea T = -triSignedArea T := by
  have hneg : triSignedArea T < 0 := by
    rw [Affine.Simplex.not_isPositivelyOriented_iff] at h
    rw [triSignedArea_def]; linarith
  rw [triArea_eq_abs_triSignedArea, abs_of_neg hneg]

/-- Orientation sign `triSignedArea T / triArea T ∈ {1, -1}` of a planar triangle `T`. -/
noncomputable def triOrientation (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  triSignedArea T / triArea T

theorem triOrientation_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triOrientation T = triSignedArea T / triArea T := rfl

@[simp]
theorem triOrientation_sq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triOrientation T ^ 2 = 1 := by
  have hne : triSignedArea T ^ 2 ≠ 0 := pow_ne_zero 2 (triSignedArea_ne_zero T)
  rw [triOrientation_def, triArea_eq_abs_triSignedArea, div_pow, sq_abs, div_self hne]

/-- The orientation sign of any planar triangle is either `1` or `-1`. -/
theorem triOrientation_eq_one_or_neg_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triOrientation T = 1 ∨ triOrientation T = -1 :=
  sq_eq_one_iff.mp (triOrientation_sq T)

@[simp]
theorem abs_triOrientation (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    |triOrientation T| = 1 := by
  rcases triOrientation_eq_one_or_neg_one T with h | h <;> simp [h]

theorem triOrientation_of_isPositivelyOriented
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (h : T.IsPositivelyOriented) :
    triOrientation T = 1 := by
  rw [triOrientation_def, triArea_eq_triSignedArea_of_isPositivelyOriented h,
    div_self (triSignedArea_ne_zero T)]

theorem triOrientation_of_not_isPositivelyOriented
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (h : ¬ T.IsPositivelyOriented) :
    triOrientation T = -1 := by
  rw [triOrientation_def, triArea_eq_neg_triSignedArea_of_not_isPositivelyOriented h,
    div_neg, div_self (triSignedArea_ne_zero T)]

@[simp]
theorem triOrientation_mul_triArea (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triOrientation T * triArea T = triSignedArea T :=
  div_mul_cancel₀ _ (triArea_ne_zero T)

@[simp]
theorem triOrientation_mul_triSignedArea (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triOrientation T * triSignedArea T = triArea T := by
  have h := congrArg (triOrientation T * ·) (triOrientation_mul_triArea T)
  rw [← mul_assoc, ← sq, triOrientation_sq, one_mul] at h
  exact h.symm

/-- Starting vertex `T.points (finRotate 3 i)` of the edge opposite vertex `i` in cyclic order. -/
def edgeStart (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  T.points (finRotate 3 i)

/-- Ending vertex `T.points (finRotate 3 (finRotate 3 i))` of the edge opposite vertex `i` in
cyclic order. -/
def edgeEnd (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  T.points (finRotate 3 (finRotate 3 i))

theorem edgeStart_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeStart T i = T.points (finRotate 3 i) := rfl

theorem edgeEnd_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeEnd T i = T.points (finRotate 3 (finRotate 3 i)) := rfl

@[simp, grind =]
theorem edgeStart_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    edgeStart T 0 = T.points 1 := rfl

@[simp, grind =]
theorem edgeStart_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    edgeStart T 1 = T.points 2 := rfl

@[simp, grind =]
theorem edgeStart_two (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    edgeStart T 2 = T.points 0 := rfl

@[simp, grind =]
theorem edgeEnd_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    edgeEnd T 0 = T.points 2 := rfl

@[simp, grind =]
theorem edgeEnd_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    edgeEnd T 1 = T.points 0 := rfl

@[simp, grind =]
theorem edgeEnd_two (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    edgeEnd T 2 = T.points 1 := rfl

/-- The three cyclic edge vectors `edgeEnd T i - edgeStart T i` sum to zero. -/
theorem sum_edgeEnd_sub_edgeStart (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ i : Fin 3, (edgeEnd T i - edgeStart T i) = 0 := by
  rw [Fin.sum_univ_three]; simp

/-- Affine parametrization `(1 - t) • edgeStart T i + t • edgeEnd T i` of the edge opposite
vertex `i`. -/
noncomputable def edgeParam (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - t) • edgeStart T i + t • edgeEnd T i

theorem edgeParam_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) (t : ℝ) :
    edgeParam T i t = (1 - t) • edgeStart T i + t • edgeEnd T i := rfl

theorem edgeParam_eq_add_smul (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (t : ℝ) : edgeParam T i t = edgeStart T i + t • (edgeEnd T i - edgeStart T i) := by
  rw [edgeParam_def, sub_smul, one_smul, smul_sub]; abel

@[simp, grind =]
theorem edgeParam_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeParam T i 0 = edgeStart T i := by simp [edgeParam_def]

@[simp, grind =]
theorem edgeParam_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeParam T i 1 = edgeEnd T i := by simp [edgeParam_def]

/-- At `t = 1 / 2`, `edgeParam T i` evaluates to the edge midpoint `crFaceBarycenter T i`. -/
theorem edgeParam_one_half (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeParam T i (1 / 2) = crFaceBarycenter T i := by
  rw [edgeParam_def, crFaceBarycenter_eq_sum]
  fin_cases i
  · change (1 - 1 / 2 : ℝ) • edgeStart T 0 + (1 / 2 : ℝ) • edgeEnd T 0 =
      (2 : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase (0 : Fin 3), T.points j
    rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), edgeStart_zero, edgeEnd_zero]
    ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · change (1 - 1 / 2 : ℝ) • edgeStart T 1 + (1 / 2 : ℝ) • edgeEnd T 1 =
      (2 : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase (1 : Fin 3), T.points j
    rw [show (Finset.univ.erase (1 : Fin 3)) = {2, 0} by decide,
      Finset.sum_pair (by decide : (2 : Fin 3) ≠ 0), edgeStart_one, edgeEnd_one]
    ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · change (1 - 1 / 2 : ℝ) • edgeStart T 2 + (1 / 2 : ℝ) • edgeEnd T 2 =
      (2 : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase (2 : Fin 3), T.points j
    rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), edgeStart_two, edgeEnd_two]
    ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Derivative of `t ↦ edgeParam T i t` along `ℝ`. -/
theorem hasDerivAt_edgeParam (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (t : ℝ) : HasDerivAt (edgeParam T i) (edgeEnd T i - edgeStart T i) t := by
  rw [show edgeParam T i = fun s ↦ edgeStart T i + s • (edgeEnd T i - edgeStart T i) from
    funext (edgeParam_eq_add_smul T i)]
  simpa using ((hasDerivAt_id t).smul_const (edgeEnd T i - edgeStart T i)).const_add
    (edgeStart T i)

@[fun_prop]
theorem continuous_edgeParam (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    Continuous (edgeParam T i) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_edgeParam T i t).continuousAt

/-- Every point `edgeParam T i t` with `t ∈ Set.Icc 0 1` belongs to `T.closedSimplex`. -/
theorem edgeParam_mem_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : edgeParam T i t ∈ T.closedSimplex :=
  T.convex_closedSimplex (T.point_mem_closedSimplex _) (T.point_mem_closedSimplex _)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma affineMap_apply_edgeParam {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] E) (i : Fin 3) (t : ℝ) :
    f (edgeParam T i t) = (1 - t) • f (edgeStart T i) + t • f (edgeEnd T i) := by
  rw [edgeParam_eq_add_smul]
  have hv := f.map_vadd (edgeStart T i) (t • (edgeEnd T i - edgeStart T i))
  have hd := f.map_vadd (edgeStart T i) (edgeEnd T i - edgeStart T i)
  simp only [vadd_eq_add] at hv hd
  have hlin : f.linear (edgeEnd T i - edgeStart T i) = f (edgeEnd T i) - f (edgeStart T i) := by
    have := congrArg (· - f (edgeStart T i)) hd
    simpa [add_sub_cancel_right, add_comm] using this.symm
  have hv' : f (edgeStart T i + t • (edgeEnd T i - edgeStart T i)) =
      f (edgeStart T i) + f.linear (t • (edgeEnd T i - edgeStart T i)) := by
    simpa [add_comm] using hv
  rw [hv', map_smul, hlin, sub_smul, one_smul, smul_sub]; abel

@[simp, grind =]
theorem barycentricCoord_edgeParam_self (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) (t : ℝ) : barycentricCoord T i (edgeParam T i t) = 0 := by
  rw [affineMap_apply_edgeParam]
  fin_cases i <;> simp

@[simp, grind =]
theorem barycentricCoord_edgeParam_rot (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) (t : ℝ) : barycentricCoord T (i + 1) (edgeParam T i t) = 1 - t := by
  rw [affineMap_apply_edgeParam]
  fin_cases i <;> simp

@[simp, grind =]
theorem barycentricCoord_edgeParam_rot_rot (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) (t : ℝ) :
    barycentricCoord T (i + 1 + 1) (edgeParam T i t) = t := by
  rw [affineMap_apply_edgeParam]
  fin_cases i <;> simp

/-- Euclidean length `‖edgeEnd T i - edgeStart T i‖` of the edge opposite vertex `i`. -/
noncomputable def edgeLength (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) : ℝ :=
  ‖edgeEnd T i - edgeStart T i‖

theorem edgeLength_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeLength T i = ‖edgeEnd T i - edgeStart T i‖ := rfl

/-- Every edge of a nondegenerate planar triangle has strictly positive length. -/
theorem edgeLength_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    0 < edgeLength T i := by
  rw [edgeLength_def, norm_pos_iff, sub_ne_zero]
  refine T.independent.injective.ne ?_
  fin_cases i <;> decide

theorem edgeLength_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeLength T i ≠ 0 := (edgeLength_pos T i).ne'

/-- Outward unit normal vector to the edge of `T` opposite vertex `i`. -/
noncomputable def edgeOutwardNormal (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  (triOrientation T / edgeLength T i) • EuclideanSpace.curl2Dₗᵢ (edgeEnd T i - edgeStart T i)

/-- Counterclockwise boundary unit tangent `rotQuarterFinTwoₗᵢ (edgeOutwardNormal T i)` along the
edge of `T` opposite vertex `i`. -/
noncomputable def edgeUnitTangent (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.rotQuarterFinTwoₗᵢ (edgeOutwardNormal T i)

theorem edgeOutwardNormal_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeOutwardNormal T i =
      (triOrientation T / edgeLength T i) •
        EuclideanSpace.curl2Dₗᵢ (edgeEnd T i - edgeStart T i) := rfl

theorem edgeUnitTangent_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeUnitTangent T i = EuclideanSpace.rotQuarterFinTwoₗᵢ (edgeOutwardNormal T i) := rfl

@[simp]
theorem norm_edgeOutwardNormal (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    ‖edgeOutwardNormal T i‖ = 1 := by
  rw [edgeOutwardNormal_def, norm_smul, Real.norm_eq_abs, abs_div, abs_triOrientation,
    abs_of_pos (edgeLength_pos T i), LinearIsometryEquiv.norm_map, ← edgeLength_def,
    one_div_mul_cancel (edgeLength_ne_zero T i)]

@[simp]
theorem norm_edgeUnitTangent (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    ‖edgeUnitTangent T i‖ = 1 := by
  rw [edgeUnitTangent_def, LinearIsometryEquiv.norm_map, norm_edgeOutwardNormal]

@[simp]
theorem inner_edgeOutwardNormal_edgeUnitTangent
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    ⟪edgeOutwardNormal T i, edgeUnitTangent T i⟫_ℝ = 0 :=
  EuclideanSpace.inner_self_rotQuarterFinTwoₗᵢ _

@[simp]
theorem inner_edgeUnitTangent_edgeOutwardNormal
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    ⟪edgeUnitTangent T i, edgeOutwardNormal T i⟫_ℝ = 0 :=
  EuclideanSpace.inner_rotQuarterFinTwoₗᵢ_self _

@[simp]
theorem rotQuarterFinTwoₗᵢ_edgeOutwardNormal
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace.rotQuarterFinTwoₗᵢ (edgeOutwardNormal T i) = edgeUnitTangent T i := rfl

@[simp]
theorem curl2Dₗᵢ_edgeOutwardNormal
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace.curl2Dₗᵢ (edgeOutwardNormal T i) = -edgeUnitTangent T i := by
  rw [EuclideanSpace.curl2Dₗᵢ_apply_eq_neg_rotQuarterFinTwoₗᵢ, edgeUnitTangent_def]

@[simp]
theorem rotQuarterFinTwoₗᵢ_edgeUnitTangent
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace.rotQuarterFinTwoₗᵢ (edgeUnitTangent T i) = -edgeOutwardNormal T i := by
  rw [edgeUnitTangent_def, EuclideanSpace.rotQuarterFinTwoₗᵢ_rotQuarterFinTwoₗᵢ]

@[simp]
theorem curl2Dₗᵢ_edgeUnitTangent
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace.curl2Dₗᵢ (edgeUnitTangent T i) = edgeOutwardNormal T i := by
  rw [EuclideanSpace.curl2Dₗᵢ_apply_eq_neg_rotQuarterFinTwoₗᵢ, rotQuarterFinTwoₗᵢ_edgeUnitTangent,
    neg_neg]

/-- The pair `(edgeOutwardNormal T i, edgeUnitTangent T i)` forms a direct orthonormal frame
(`det = 1`). -/
theorem det_edgeOutwardNormal_edgeUnitTangent
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeOutwardNormal T i 0 * edgeUnitTangent T i 1 -
      edgeOutwardNormal T i 1 * edgeUnitTangent T i 0 = 1 := by
  have hsq : edgeOutwardNormal T i 0 ^ 2 + edgeOutwardNormal T i 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (norm_edgeOutwardNormal T i)
    rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    exact h
  rw [edgeUnitTangent_def, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero,
    EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]
  linarith

/-- The pair `(curl2Dₗᵢ (edgeOutwardNormal T i), edgeOutwardNormal T i)` forms a direct orthonormal
frame (`det = 1`). -/
theorem det_curl2Dₗᵢ_edgeOutwardNormal
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    (EuclideanSpace.curl2Dₗᵢ (edgeOutwardNormal T i)) 0 * edgeOutwardNormal T i 1 -
      (EuclideanSpace.curl2Dₗᵢ (edgeOutwardNormal T i)) 1 * edgeOutwardNormal T i 0 = 1 := by
  rw [curl2Dₗᵢ_edgeOutwardNormal]
  simp only [PiLp.neg_apply]
  linarith [det_edgeOutwardNormal_edgeUnitTangent T i]

/-- Scaling `edgeOutwardNormal T i` by `edgeLength T i` yields
`triOrientation T • curl2Dₗᵢ (edgeEnd T i - edgeStart T i)`. -/
theorem edgeLength_smul_edgeOutwardNormal
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeLength T i • edgeOutwardNormal T i =
      triOrientation T • EuclideanSpace.curl2Dₗᵢ (edgeEnd T i - edgeStart T i) := by
  rw [edgeOutwardNormal_def, smul_smul, mul_div_cancel₀ _ (edgeLength_ne_zero T i)]

/-- Scaling `edgeUnitTangent T i` by `edgeLength T i` yields
`triOrientation T • (edgeEnd T i - edgeStart T i)`. -/
theorem edgeLength_smul_edgeUnitTangent
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeLength T i • edgeUnitTangent T i =
      triOrientation T • (edgeEnd T i - edgeStart T i) := by
  rw [edgeUnitTangent_def, ← map_smul, edgeLength_smul_edgeOutwardNormal, map_smul,
    EuclideanSpace.curl2Dₗᵢ_apply_eq_neg_rotQuarterFinTwoₗᵢ, map_neg,
    EuclideanSpace.rotQuarterFinTwoₗᵢ_rotQuarterFinTwoₗᵢ, neg_neg]

/-- When `T` is positively oriented, `edgeUnitTangent T i` is the unit vector along
`edgeEnd T i - edgeStart T i`. -/
theorem edgeUnitTangent_eq_of_isPositivelyOriented
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (h : T.IsPositivelyOriented) (i : Fin 3) :
    edgeUnitTangent T i = (edgeLength T i)⁻¹ • (edgeEnd T i - edgeStart T i) := by
  have h1 := edgeLength_smul_edgeUnitTangent T i
  rw [triOrientation_of_isPositivelyOriented h, one_smul] at h1
  rw [← h1, smul_smul, inv_mul_cancel₀ (edgeLength_ne_zero T i), one_smul]

/-- When `T` is positively oriented, `edgeOutwardNormal T i` equals
`(edgeLength T i)⁻¹ • curl2Dₗᵢ (edgeEnd T i - edgeStart T i)`. -/
theorem edgeOutwardNormal_eq_of_isPositivelyOriented
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (h : T.IsPositivelyOriented) (i : Fin 3) :
    edgeOutwardNormal T i =
      (edgeLength T i)⁻¹ • EuclideanSpace.curl2Dₗᵢ (edgeEnd T i - edgeStart T i) := by
  rw [edgeOutwardNormal_def, triOrientation_of_isPositivelyOriented h, one_div]

/-- Exact signed-area formula for the gradient of `barycentricCoord T i`:
`(2 * triSignedArea T) • ∇λ_i = rotQuarterFinTwoₗᵢ (edgeEnd T i - edgeStart T i)`. -/
theorem two_mul_triSignedArea_smul_affineGrad_barycentricCoord
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    (2 * triSignedArea T) • affineGrad (barycentricCoord T i) =
      EuclideanSpace.rotQuarterFinTwoₗᵢ (edgeEnd T i - edgeStart T i) := by
  refine eq_of_inner_points_succ_sub_zero_eq T ?_ ?_
  · rw [inner_smul_left, conj_trivial, inner_affineGrad_sub, barycentricCoord_apply_vertex,
      barycentricCoord_apply_vertex]
    fin_cases i <;>
      simp [triSignedArea_eq_coords, PiLp.inner_apply, Fin.sum_univ_two] <;> ring
  · rw [inner_smul_left, conj_trivial, inner_affineGrad_sub, barycentricCoord_apply_vertex,
      barycentricCoord_apply_vertex]
    fin_cases i <;>
      simp [triSignedArea_eq_coords, PiLp.inner_apply, Fin.sum_univ_two] <;> ring

/-- **Exact geometric gradient-normal identity**: on every planar triangle `T`,
`(2 * triArea T) • affineGrad (barycentricCoord T i) = -(edgeLength T i) • edgeOutwardNormal T i`.
-/
theorem two_mul_triArea_smul_affineGrad_barycentricCoord
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    (2 * triArea T) • affineGrad (barycentricCoord T i) =
      -(edgeLength T i) • edgeOutwardNormal T i := by
  have h := congrArg (triOrientation T • ·)
    (two_mul_triSignedArea_smul_affineGrad_barycentricCoord T i)
  rw [smul_smul, show triOrientation T * (2 * triSignedArea T) = 2 * triArea T by
      linarith [triOrientation_mul_triSignedArea T]] at h
  rw [h, neg_smul, edgeLength_smul_edgeOutwardNormal,
    EuclideanSpace.curl2Dₗᵢ_apply_eq_neg_rotQuarterFinTwoₗᵢ, smul_neg, neg_neg]

/-- Explicit formula for `affineGrad (barycentricCoord T i)` in terms of `edgeLength`, `triArea`,
and `edgeOutwardNormal`. -/
theorem affineGrad_barycentricCoord_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    affineGrad (barycentricCoord T i) =
      -(edgeLength T i / (2 * triArea T)) • edgeOutwardNormal T i := by
  have h2 : 2 * triArea T ≠ 0 := mul_ne_zero two_ne_zero (triArea_ne_zero T)
  have h := congrArg ((2 * triArea T)⁻¹ • ·)
    (two_mul_triArea_smul_affineGrad_barycentricCoord T i)
  rw [smul_smul, inv_mul_cancel₀ h2, one_smul, neg_smul, smul_neg, smul_smul,
    mul_comm (2 * triArea T)⁻¹, ← div_eq_mul_inv, ← neg_smul] at h
  exact h

/-- Explicit formula for `rotQuarterFinTwoₗᵢ (affineGrad (barycentricCoord T i))` in terms of
`edgeUnitTangent`. -/
theorem rotQuarterFinTwoₗᵢ_affineGrad_barycentricCoord
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace.rotQuarterFinTwoₗᵢ (affineGrad (barycentricCoord T i)) =
      -(edgeLength T i / (2 * triArea T)) • edgeUnitTangent T i := by
  rw [affineGrad_barycentricCoord_eq, map_smul, rotQuarterFinTwoₗᵢ_edgeOutwardNormal]

/-- On every planar triangle `T`,
`triArea T • ∇(crBasis T i) = edgeLength T i • edgeOutwardNormal T i`. -/
theorem triArea_smul_affineGrad_crBasis
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    triArea T • affineGrad (crBasis T i) = edgeLength T i • edgeOutwardNormal T i := by
  have hcr : affineGrad (crBasis T i) = (-2 : ℝ) • affineGrad (barycentricCoord T i) := by
    have hsub : crBasis T i =
        AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (1 : ℝ) +
          (-2 : ℝ) • barycentricCoord T i := by
      ext x; simp [crBasis_apply]; ring
    rw [hsub, affineGrad_add, affineGrad_const, zero_add, affineGrad_smul]
  rw [hcr, smul_smul, show triArea T * (-2 : ℝ) = -(2 * triArea T) by ring, neg_smul,
    two_mul_triArea_smul_affineGrad_barycentricCoord, neg_smul, neg_neg]

/-- **Universal `HasAffineDivergenceIdentity` on planar triangles**: every
`T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` satisfies `HasAffineDivergenceIdentity` with
volume `triArea T`, facet lengths `edgeLength T`, and outward unit normals `edgeOutwardNormal T`. -/
theorem hasAffineDivergenceIdentity_triangle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    HasAffineDivergenceIdentity T (triArea T) (edgeLength T) (edgeOutwardNormal T) :=
  hasAffineDivergenceIdentity_iff.mpr (triArea_smul_affineGrad_crBasis T)

/-- Minkowski edge-normal closure identity on any planar triangle `T`:
`∑ i : Fin 3, edgeLength T i • edgeOutwardNormal T i = 0`. -/
@[simp]
theorem sum_edgeLength_smul_edgeOutwardNormal
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ i : Fin 3, edgeLength T i • edgeOutwardNormal T i = 0 :=
  sum_faceArea_smul_outwardNormal_eq_zero (hasAffineDivergenceIdentity_triangle T)

/-- Edge-tangent closure identity on any planar triangle `T`:
`∑ i : Fin 3, edgeLength T i • edgeUnitTangent T i = 0`. -/
@[simp]
theorem sum_edgeLength_smul_edgeUnitTangent
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ i : Fin 3, edgeLength T i • edgeUnitTangent T i = 0 := by
  have h := congrArg (EuclideanSpace.rotQuarterFinTwoₗᵢ :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (sum_edgeLength_smul_edgeOutwardNormal T)
  simpa only [map_sum, map_smul, rotQuarterFinTwoₗᵢ_edgeOutwardNormal, map_zero] using h

end TriangleGeometry

/-! ### 2. Simplicial Dirichlet / Beta Monomial Integrals and Cubic Bubble Gram Entries -/

section BetaIntegrals

private lemma setIntegral_closedSimplex_eq {n : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ z in σ.closedSimplex, g z =
      |LinearMap.det σ.coordLinear| * ∫ u in TauCeti.fullSimplex n, g (σ.coordMap u) := by
  rw [← σ.image_coordMap_fullSimplex,
    integral_image_eq_integral_abs_det_fderiv_smul volume (TauCeti.measurableSet_fullSimplex n)
      (fun u _ ↦ (σ.hasFDerivAt_coordMap u).hasFDerivWithinAt) σ.coordMap_injective.injOn g]
  exact integral_const_mul _ _

/-- Evaluating `barycentricCoord σ i` at `σ.coordMap u` recovers
`Affine.Simplex.coordBarycentric u i`. -/
@[simp, grind =]
theorem barycentricCoord_coordMap {d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    barycentricCoord σ i (σ.coordMap u) = Affine.Simplex.coordBarycentric u i := by
  have hcomb : σ.coordMap u =
      Finset.univ.affineCombination ℝ (simplexAffineBasis σ)
        (Affine.Simplex.coordBarycentric u) := by
    rw [σ.coordMap_eq_sum_coordBarycentric u,
      Finset.affineCombination_eq_linear_combination _ _ _ (Affine.Simplex.sum_coordBarycentric u)]
    rfl
  rw [hcomb, barycentricCoord_def]
  exact (simplexAffineBasis σ).coord_apply_combination_of_mem (Finset.mem_univ i)
    (Affine.Simplex.sum_coordBarycentric u)

/-- Reconstructing `x ∈ ℝ^d` from its last `d` barycentric coordinates via `σ.coordMap`. -/
theorem coordMap_barycentricCoord_succ {d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    σ.coordMap (toLp 2 (fun j : Fin d ↦ barycentricCoord σ j.succ x)) = x := by
  have hx := (simplexAffineBasis σ).affineCombination_coord_eq_self x
  change Finset.univ.affineCombination ℝ (simplexAffineBasis σ)
    (fun i ↦ barycentricCoord σ i x) = x at hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_barycentricCoord σ x)] at hx
  rw [σ.coordMap_eq_sum_coordBarycentric]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hx
  cases i using Fin.cases with
  | zero =>
    have hsum := sum_barycentricCoord σ x
    rw [Fin.sum_univ_succ] at hsum
    simp only [Affine.Simplex.coordBarycentric_zero, simplexAffineBasis_apply]
    exact congrArg (· • σ.points 0) (by
      linarith [show ∑ j : Fin d,
        (toLp 2 (fun k : Fin d ↦ barycentricCoord σ k.succ x) : EuclideanSpace ℝ (Fin d)) j =
        ∑ j : Fin d, barycentricCoord σ j.succ x from rfl])
  | succ j => rfl

/-- Characterization of `σ.closedSimplex` by nonnegativity of all barycentric coordinates. -/
@[grind =]
theorem mem_closedSimplex_iff_barycentricCoord_nonneg {d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ σ.closedSimplex ↔ ∀ i : Fin (d + 1), 0 ≤ barycentricCoord σ i x := by
  conv_lhs => rw [← coordMap_barycentricCoord_succ σ x, σ.coordMap_mem_closedSimplex_iff,
    ← Affine.Simplex.coordBarycentric_nonneg_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i
    rw [← barycentricCoord_coordMap σ _ i, coordMap_barycentricCoord_succ σ x] at hi
    exact hi
  · have hi := h i
    rwa [← coordMap_barycentricCoord_succ σ x, barycentricCoord_coordMap] at hi

/-- Characterization of `σ.openSimplex` by strict positivity of all barycentric coordinates. -/
@[grind =]
theorem mem_openSimplex_iff_barycentricCoord_pos {d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ σ.openSimplex ↔ ∀ i : Fin (d + 1), 0 < barycentricCoord σ i x := by
  rw [σ.mem_openSimplex_iff]
  constructor
  · rintro ⟨α, hα0, hα1, rfl⟩ i
    rw [barycentricCoord_coordMap]
    cases i using Fin.cases with
    | zero => simp [sub_pos, hα1]
    | succ j => exact hα0 j
  · intro h
    refine ⟨toLp 2 (fun j : Fin d ↦ barycentricCoord σ j.succ x), fun j ↦ h j.succ, ?_,
      coordMap_barycentricCoord_succ σ x⟩
    have hsum := sum_barycentricCoord σ x
    rw [Fin.sum_univ_succ] at hsum
    linarith [h 0, show ∑ j : Fin d,
      (toLp 2 (fun k : Fin d ↦ barycentricCoord σ k.succ x) : EuclideanSpace ℝ (Fin d)) j =
      ∑ j : Fin d, barycentricCoord σ j.succ x from rfl]

private lemma intervalIntegral_sub_pow_mul_pow (S : ℝ) (a b : ℕ) :
    ∫ t in (0 : ℝ)..S, (S - t) ^ a * t ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) * S ^ (a + b + 1) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ a) S, sub_self, sub_zero,
      integral_pow]
    have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
    have hfac : ((a + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.factorial_succ]
    push_cast; field_simp [ha1, hfac]; ring
  | succ b ih =>
    have hsplit : (fun t : ℝ ↦ (S - t) ^ a * t ^ (b + 1)) =
        fun t : ℝ ↦ S * ((S - t) ^ a * t ^ b) - (S - t) ^ (a + 1) * t ^ b := by
      ext t; ring
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ S * ((S - t) ^ a * t ^ b)) volume 0 S :=
      (continuous_const.mul (((continuous_const.sub continuous_id).pow a).mul
        (continuous_id.pow b))).intervalIntegrable 0 S
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (S - t) ^ (a + 1) * t ^ b) volume 0 S :=
      (((continuous_const.sub continuous_id).pow (a + 1)).mul
        (continuous_id.pow b)).intervalIntegrable 0 S
    rw [hsplit, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      ih a, ih (a + 1)]
    have hf1 : ((a + b + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((a + b + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show a + 1 + b + 1 = a + b + 2 by omega, show a + (b + 1) + 1 = a + b + 2 by omega,
      show (a + b + 2).factorial = (a + b + 2) * (a + b + 1).factorial from
        Nat.factorial_succ (a + b + 1),
      Nat.factorial_succ a, Nat.factorial_succ b, pow_succ' S (a + b + 1)]
    have hab2 : (a + b + 2 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hf1, hab2]; ring

/-- **Multivariate Dirichlet / Beta monomial integral over `TauCeti.fullSimplex m`**:
`∫ u in fullSimplex m, (1 - ∑ i, u i) ^ a * ∏ i, u i ^ α i =
  (a! * ∏ i, (α i)!) / (a + ∑ i, α i + m)!`. -/
theorem integral_sub_sum_pow_mul_prod_pow_fullSimplex (m : ℕ) :
    ∀ (a : ℕ) (α : Fin m → ℕ),
      ∫ u in TauCeti.fullSimplex m,
          (1 - ∑ i : Fin m, u i) ^ a * ∏ i : Fin m, u i ^ α i =
        ((a.factorial * ∏ i : Fin m, (α i).factorial : ℕ) : ℝ) /
          (((a + (∑ i : Fin m, α i) + m).factorial : ℕ) : ℝ) := by
  induction m with
  | zero =>
    intro a α
    have hne : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hvol : volume.real (TauCeti.fullSimplex 0) = 1 := by
      simpa using TauCeti.volume_real_fullSimplex 0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, one_pow, Finset.prod_empty,
      mul_one, setIntegral_const, smul_eq_mul, hvol, add_zero]
    exact (div_self hne).symm
  | succ m ih =>
    intro a α
    have hu : ∀ i : Fin (m + 1), Continuous fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦ u i :=
      fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).continuous
    have hcont : Continuous fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (1 - ∑ i : Fin (m + 1), u i) ^ a * ∏ i : Fin (m + 1), u i ^ α i := by
      fun_prop
    rw [TauCeti.setIntegral_fullSimplex_eq_iterated
      (hcont.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex _)) 0]
    have hinner (y : Fin m → ℝ) (hy : y ∈ TauCeti.coordinateSimplex (Fin m)) :
        ∫ t in Icc 0 (1 - ∑ k, y k),
          (1 - ∑ i : Fin (m + 1),
            (toLp 2 (Fin.insertNth 0 t y) : EuclideanSpace ℝ (Fin (m + 1))) i) ^ a *
            ∏ i : Fin (m + 1),
              (toLp 2 (Fin.insertNth 0 t y) : EuclideanSpace ℝ (Fin (m + 1))) i ^ α i =
          (((a.factorial * (α 0).factorial : ℕ) : ℝ) /
            (((a + α 0 + 1).factorial : ℕ) : ℝ)) *
            ((1 - ∑ k, y k) ^ (a + α 0 + 1) * ∏ k : Fin m, y k ^ α k.succ) := by
      set S : ℝ := 1 - ∑ k, y k
      have hS : 0 ≤ S := sub_nonneg.mpr ((TauCeti.mem_coordinateSimplex _ _).1 hy).2
      have hfun : ∀ t : ℝ,
          (1 - ∑ i : Fin (m + 1),
            (toLp 2 (Fin.insertNth 0 t y) : EuclideanSpace ℝ (Fin (m + 1))) i) ^ a *
            ∏ i : Fin (m + 1),
              (toLp 2 (Fin.insertNth 0 t y) : EuclideanSpace ℝ (Fin (m + 1))) i ^ α i =
          (∏ k : Fin m, y k ^ α k.succ) * ((S - t) ^ a * t ^ α 0) := fun t ↦ by
        rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.insertNth_zero]
        change (1 - (t + ∑ k : Fin m, y k)) ^ a * (t ^ α 0 * ∏ k : Fin m, y k ^ α k.succ) = _
        rw [show 1 - (t + ∑ k : Fin m, y k) = S - t by dsimp [S]; ring]; ring
      simp_rw [hfun]
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS,
        intervalIntegral_sub_pow_mul_pow S a (α 0)]
      push_cast; ring
    rw [setIntegral_congr_fun (TauCeti.isClosed_coordinateSimplex _).measurableSet hinner,
      TauCeti.setIntegral_coordinateSimplex_eq_fullSimplex, integral_const_mul,
      ih (a + α 0 + 1) (fun k ↦ α k.succ)]
    have hf1 : (((a + α 0 + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : (((a + (∑ i : Fin (m + 1), α i) + (m + 1)).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsum_eq : a + α 0 + 1 + (∑ k : Fin m, α k.succ) + m =
        a + (∑ i : Fin (m + 1), α i) + (m + 1) := by
      rw [Fin.sum_univ_succ]; omega
    rw [hsum_eq, Fin.prod_univ_succ]
    push_cast; field_simp [hf1, hf2]

/-- **Planar standard-simplex Beta integral**: for all `a b c : ℕ`,
`∫ u in TauCeti.fullSimplex 2, (1 - u 0 - u 1) ^ a * u 0 ^ b * u 1 ^ c =
  (a! * b! * c!) / (a + b + c + 2)!`. -/
theorem integral_monomial_fullSimplex_two (a b c : ℕ) :
    ∫ u in TauCeti.fullSimplex 2, (1 - u 0 - u 1) ^ a * u 0 ^ b * u 1 ^ c =
      (a.factorial * b.factorial * c.factorial : ℝ) / ((a + b + c + 2).factorial : ℝ) := by
  have h := integral_sub_sum_pow_mul_prod_pow_fullSimplex 2 a ![b, c]
  have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 - u 0 - u 1) ^ a * u 0 ^ b * u 1 ^ c) =
      fun u : EuclideanSpace ℝ (Fin 2) ↦
        (1 - ∑ i : Fin 2, u i) ^ a * ∏ i : Fin 2, u i ^ (![b, c] i) := by
    ext u; rw [Fin.sum_univ_two, Fin.prod_univ_two]; simp; ring
  rw [hfun, h, Fin.prod_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul]
  rw [show a + (b + c) + 2 = a + b + c + 2 by omega]
  ring

/-- **Exact barycentric monomial Beta formula on any `d`-simplex `σ` in `ℝ^d`**. -/
theorem integral_prod_barycentricCoord_pow_closedSimplex {d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (μ : Fin (d + 1) → ℕ) :
    ∫ x in σ.closedSimplex, ∏ i : Fin (d + 1), (barycentricCoord σ i x) ^ (μ i) =
      (d.factorial : ℝ) * volume.real σ.closedSimplex *
        (∏ i : Fin (d + 1), ((μ i).factorial : ℝ)) /
        (((∑ i : Fin (d + 1), μ i) + d).factorial : ℝ) := by
  rw [setIntegral_closedSimplex_eq]
  have hpull : (fun u : EuclideanSpace ℝ (Fin d) ↦
      ∏ i : Fin (d + 1), (barycentricCoord σ i (σ.coordMap u)) ^ (μ i)) =
      fun u : EuclideanSpace ℝ (Fin d) ↦
        (1 - ∑ j : Fin d, u j) ^ (μ 0) * ∏ j : Fin d, u j ^ (μ j.succ) := by
    ext u; rw [Fin.prod_univ_succ]; simp
  rw [hpull, integral_sub_sum_pow_mul_prod_pow_fullSimplex,
    SimplexSpline.volume_real_closedSimplex]
  have hdf : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
  push_cast; field_simp [hdf]

/-- **Planar triangle barycentric Beta formula (`Fin 3 → ℕ` form)**:
`∫ x in T.closedSimplex, ∏ i, (barycentricCoord T i x) ^ (μ i) =
  2 * triArea T * (∏ i, (μ i)!) / (∑ i, μ i + 2)!`. -/
theorem integral_prod_barycentricCoord_pow
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (μ : Fin 3 → ℕ) :
    ∫ x in T.closedSimplex, ∏ i : Fin 3, (barycentricCoord T i x) ^ (μ i) =
      2 * triArea T * (∏ i : Fin 3, ((μ i).factorial : ℝ)) /
        (((∑ i : Fin 3, μ i) + 2).factorial : ℝ) := by
  simpa [triArea_def] using integral_prod_barycentricCoord_pow_closedSimplex T μ

/-- **Planar triangle barycentric Beta formula (explicit `μ₀, μ₁, μ₂` form)**:
`∫ x in T.closedSimplex, λ_0^μ₀ * λ_1^μ₁ * λ_2^μ₂ =
  2 * triArea T * (μ₀! * μ₁! * μ₂!) / (μ₀ + μ₁ + μ₂ + 2)!`. -/
theorem integral_barycentricCoord_pow_mul
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (μ₀ μ₁ μ₂ : ℕ) :
    ∫ x in T.closedSimplex,
        (barycentricCoord T 0 x) ^ μ₀ * (barycentricCoord T 1 x) ^ μ₁ *
          (barycentricCoord T 2 x) ^ μ₂ =
      2 * triArea T * (μ₀.factorial * μ₁.factorial * μ₂.factorial : ℝ) /
        ((μ₀ + μ₁ + μ₂ + 2).factorial : ℝ) := by
  have h := integral_prod_barycentricCoord_pow T ![μ₀, μ₁, μ₂]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (barycentricCoord T 0 x) ^ μ₀ * (barycentricCoord T 1 x) ^ μ₁ *
        (barycentricCoord T 2 x) ^ μ₂) =
      fun x ↦ ∏ i : Fin 3, (barycentricCoord T i x) ^ (![μ₀, μ₁, μ₂] i) := by
    ext x; rw [Fin.prod_univ_three]; simp [mul_assoc]
  rw [hfun, h, Fin.prod_univ_three, Fin.sum_univ_three]
  simp [mul_assoc, add_assoc]

/-- Integrating the constant `1` over `T.closedSimplex` yields `triArea T`. -/
theorem integral_one_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∫ _x in T.closedSimplex, (1 : ℝ) = triArea T := by
  simp [triArea_def]

/-- Each barycentric coordinate `barycentricCoord T i` integrates to `triArea T / 3` over
`T.closedSimplex`. -/
theorem integral_barycentricCoord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    ∫ x in T.closedSimplex, barycentricCoord T i x = triArea T / 3 := by
  fin_cases i
  · have h := integral_barycentricCoord_pow_mul T 1 0 0
    norm_num at h
    simpa [div_eq_mul_inv] using by linarith
  · have h := integral_barycentricCoord_pow_mul T 0 1 0
    norm_num at h
    simpa [div_eq_mul_inv] using by linarith
  · have h := integral_barycentricCoord_pow_mul T 0 0 1
    norm_num at h
    simpa [div_eq_mul_inv] using by linarith

/-- The cubic element bubble `b_T(x) = λ_0(x) λ_1(x) λ_2(x)` on a planar triangle `T`. -/
noncomputable def triBubble (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  barycentricCoord T 0 x * barycentricCoord T 1 x * barycentricCoord T 2 x

theorem triBubble_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    triBubble T x =
      barycentricCoord T 0 x * barycentricCoord T 1 x * barycentricCoord T 2 x := rfl

/-- Nonnegativity of `triBubble T` on `T.closedSimplex`. -/
theorem triBubble_nonneg_of_mem_closedSimplex
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ T.closedSimplex) : 0 ≤ triBubble T x := by
  have h := (mem_closedSimplex_iff_barycentricCoord_nonneg T).mp hx
  exact mul_nonneg (mul_nonneg (h 0) (h 1)) (h 2)

/-- Strict positivity of `triBubble T` on `T.openSimplex`. -/
theorem triBubble_pos_of_mem_openSimplex
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ T.openSimplex) : 0 < triBubble T x := by
  have h := (mem_openSimplex_iff_barycentricCoord_pos T).mp hx
  exact mul_pos (mul_pos (h 0) (h 1)) (h 2)

@[simp]
theorem triBubble_edgeParam (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (t : ℝ) : triBubble T (edgeParam T i t) = 0 := by
  rw [triBubble_def]
  fin_cases i
  · change barycentricCoord T 0 (edgeParam T 0 t) * barycentricCoord T 1 (edgeParam T 0 t) *
      barycentricCoord T 2 (edgeParam T 0 t) = 0
    rw [barycentricCoord_edgeParam_self T 0 t]; ring
  · change barycentricCoord T 0 (edgeParam T 1 t) * barycentricCoord T 1 (edgeParam T 1 t) *
      barycentricCoord T 2 (edgeParam T 1 t) = 0
    rw [barycentricCoord_edgeParam_self T 1 t]; ring
  · change barycentricCoord T 0 (edgeParam T 2 t) * barycentricCoord T 1 (edgeParam T 2 t) *
      barycentricCoord T 2 (edgeParam T 2 t) = 0
    rw [barycentricCoord_edgeParam_self T 2 t]; ring

@[simp]
theorem triBubble_points (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    triBubble T (T.points i) = 0 := by
  rw [triBubble_def]; fin_cases i <;> simp

/-- Exact integral of `triBubble T` over `T.closedSimplex`: `triArea T / 60`. -/
theorem integral_triBubble (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∫ x in T.closedSimplex, triBubble T x = triArea T / 60 := by
  have h := integral_barycentricCoord_pow_mul T 1 1 1
  simp only [pow_one] at h
  rw [show (fun x ↦ triBubble T x) = fun x ↦
    barycentricCoord T 0 x * barycentricCoord T 1 x * barycentricCoord T 2 x from rfl, h]
  norm_num; ring

/-- The normalized cubic bubble `60 * λ_0 * λ_1 * λ_2` integrates to `triArea T` on `T`. -/
theorem integral_sixty_mul_barycentricCoord
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∫ x in T.closedSimplex,
      60 * barycentricCoord T 0 x * barycentricCoord T 1 x * barycentricCoord T 2 x =
      triArea T := by
  have hfun : (fun x ↦
      60 * barycentricCoord T 0 x * barycentricCoord T 1 x * barycentricCoord T 2 x) =
      fun x ↦ 60 * triBubble T x := by ext x; rw [triBubble_def]; ring
  rw [hfun, integral_const_mul, integral_triBubble]; ring

private lemma inv_triArea_mul_integral_barycentricCoord_pow_mul_five
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {μ₀ μ₁ μ₂ : ℕ} (hsum : μ₀ + μ₁ + μ₂ = 5) :
    (triArea T)⁻¹ *
        ∫ x in T.closedSimplex,
          (barycentricCoord T 0 x) ^ μ₀ * (barycentricCoord T 1 x) ^ μ₁ *
            (barycentricCoord T 2 x) ^ μ₂ =
      2 * ((μ₀.factorial * μ₁.factorial * μ₂.factorial : ℕ) : ℝ) / 5040 := by
  have hA : triArea T ≠ 0 := triArea_ne_zero T
  rw [integral_barycentricCoord_pow_mul T μ₀ μ₁ μ₂, hsum]
  norm_num [Nat.factorial]
  field_simp [hA]

/-- **Exact degree-`3` bubble-weighted barycentric Gram entries**:
`(triArea T)⁻¹ * ∫_T (λ_0 λ_1 λ_2) λ_i λ_j = if i = j then 1 / 420 else 1 / 630`. -/
theorem inv_triArea_mul_integral_triBubble_mul_barycentricCoord
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j : Fin 3) :
    (triArea T)⁻¹ *
        ∫ x in T.closedSimplex,
          (barycentricCoord T 0 x * barycentricCoord T 1 x * barycentricCoord T 2 x) *
            barycentricCoord T i x * barycentricCoord T j x =
      if i = j then (1 / 420 : ℝ) else (1 / 630 : ℝ) := by
  let μ : Fin 3 → ℕ := fun k ↦ 1 + (if i = k then 1 else 0) + (if j = k then 1 else 0)
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (barycentricCoord T 0 x * barycentricCoord T 1 x * barycentricCoord T 2 x) *
        barycentricCoord T i x * barycentricCoord T j x) =
      fun x ↦ (barycentricCoord T 0 x) ^ (μ 0) * (barycentricCoord T 1 x) ^ (μ 1) *
        (barycentricCoord T 2 x) ^ (μ 2) := by
    ext x
    fin_cases i <;> fin_cases j <;> simp [μ] <;> ring
  have hsum : μ 0 + μ 1 + μ 2 = 5 := by fin_cases i <;> fin_cases j <;> decide
  rw [hfun, inv_triArea_mul_integral_barycentricCoord_pow_mul_five T hsum]
  fin_cases i <;> fin_cases j <;> norm_num [μ, Nat.factorial]

end BetaIntegrals

end FiniteElement
