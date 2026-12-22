module

public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.InteriorSector
public import TauCeti.Analysis.Green.Examples.CurveArea.SignedArea

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Green.Examples.CurveArea.Jordan
import TauCeti.Analysis.Green.Examples.Shoelace

/-!
# Determinant Oriented Area over Commutative Rings and Jordan Enclosed Area

Algebraic determinant-based oriented area of planar polygons over arbitrary commutative rings and
fields of characteristic not two, together with the Euclidean--complex isometric bridge,
Lebesgue area of Euclidean triangles, and the Jordan enclosed region and Lebesgue area of arbitrary
(not necessarily convex) simple planar polygons:

* **Coordinate alternating form, $3 \times 3$ homogeneous determinant, and collinearity**:
  the standard planar alternating bilinear form `Polygon.coordAreaForm` over any commutative ring,
  the homogeneous $3 \times 3$ column determinant `Polygon.homogTriangleDet` with its explicit
  polynomial expansion, trilinear scaling, cyclic symmetry, ring-homomorphism functoriality, and
  affine $z = 1$ specialization, the field-valued oriented triangle and polygon areas
  `Polygon.orientedTriangleArea` and `Polygon.orientedArea` with arbitrary-basepoint fan
  decomposition, and planar collinearity `Polygon.IsPlanarCollinear` with its vanishing-determinant
  characterization and vanishing oriented-area corollary.
* **Euclidean--complex isometric bridge and triangle Lebesgue area**:
  the canonical measure-preserving linear isometry equivalence `EuclideanGeometry.planeToComplexL2`
  between `EuclideanSpace ℝ (Fin 2)` and `ℂ`, compatibility between `Polygon.orientedArea`,
  `Polygon.signedArea stdPlaneOrientation`, and complex shoelace / contour signed area, and
  Lebesgue area and frontier-nullity identities for `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`.
* **Jordan enclosed region and Lebesgue area of simple planar polygons**:
  the open and closed Jordan enclosed regions `Polygon.openEnclosedRegion` and
  `Polygon.enclosedRegion` of a planar polygon in `EuclideanSpace ℝ (Fin 2)`, topological
  closure/interior/frontier relations (and equality with `Polygon.hull ℝ` for strictly positively
  convex polygons), boundary Lebesgue nullity, equality `volume.real poly.enclosedRegion =
  |poly.signedArea stdPlaneOrientation| > 0` for arbitrary simple polygons via Green's theorem and
  the Jordan index theorem, and concrete convex and non-convex reflex witnesses.

## Main declarations

* `Polygon.coordAreaForm`, `Polygon.shoelace_coordAreaForm_eq_sum`,
  `Polygon.shoelace_coordAreaForm_map_ringHom`, `Polygon.homogTriangleDet`,
  `Polygon.homogTriangleDet_eq_poly`, `Polygon.homogTriangleDet_smul`,
  `Polygon.homogTriangleDet_cycle`, `Polygon.homogTriangleDet_eq_zero_of_linear_relation`,
  `Polygon.homogTriangleDet_affine_eq_shoelace`.
* `Polygon.orientedTriangleArea`, `Polygon.orientedArea`,
  `Polygon.shoelace_coordAreaForm_eq_sum_fan`, `Polygon.orientedArea_eq_sum_fan`,
  `Polygon.IsPlanarCollinear`, `Polygon.isPlanarCollinear_iff_homogTriangleDet_eq_zero`,
  `Polygon.shoelace_coordAreaForm_eq_zero_of_isPlanarCollinear`,
  `Polygon.orientedArea_eq_zero_of_isPlanarCollinear`.
* `EuclideanGeometry.planeToComplexL2`, `EuclideanGeometry.measurePreserving_planeToComplexL2`,
  `Polygon.orientedArea_map_ofLp_eq_signedArea`,
  `Affine.Triangle.volume_frontier_convexHull_eq_zero`,
  `Affine.Triangle.measureReal_convexHull_eq_abs_signedArea`,
  `Affine.Triangle.measureReal_interior_convexHull_eq_abs_signedArea`,
  `Affine.Triangle.nonempty_interior_convexHull`.
* `Polygon.openEnclosedRegion`, `Polygon.enclosedRegion`,
  `Polygon.IsSimple.closure_openEnclosedRegion`, `Polygon.IsSimple.interior_enclosedRegion`,
  `Polygon.IsStrictlyPosConvex.enclosedRegion_eq_hull`, `Polygon.volume_boundary_eq_zero`,
  `Polygon.measureReal_enclosedRegion_eq_open`,
  `Polygon.IsSimple.measureReal_enclosedRegion_eq_abs_signedArea`,
  `Polygon.IsSimple.measureReal_enclosedRegion_pos`,
  `Polygon.IsSimple.measureReal_enclosedRegion_eq_signedArea_of_isPositivelyOriented`.
* `Polygon.measureReal_enclosedRegion_unitSquarePolygon`,
  `Polygon.isPositivelyOriented_map_planeToComplexL2_dartPolygon`,
  `Polygon.measureReal_enclosedRegion_dartPolygon`.

## References

* Ivan Frolov, *On triangulations with fixed areas*, arXiv:2311.05775 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Module Set
open scoped EuclideanGeometry Matrix RealInnerProductSpace

/-! ### Section 1: Coordinate Area Form, Homogeneous $3 \times 3$ Determinant, and Collinearity -/

namespace Polygon

section CoordAreaForm

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

variable (R) in
/-- The standard planar alternating bilinear area form `(u, v) ↦ u 0 * v 1 - u 1 * v 0` on
`Fin 2 → R` over any commutative ring `R`. -/
def coordAreaForm : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun u v ↦ u 0 * v 1 - u 1 * v 0)
    (fun u₁ u₂ v ↦ by simp only [Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

variable (R) in
/-- Definitional evaluation of `Polygon.coordAreaForm`. -/
theorem coordAreaForm_def (u v : Fin 2 → R) :
    coordAreaForm R u v = u 0 * v 1 - u 1 * v 0 := rfl

variable (R) in
/-- Evaluation of `Polygon.coordAreaForm` at coordinates `(u, v)`. -/
@[simp, grind =]
theorem coordAreaForm_apply (u v : Fin 2 → R) :
    coordAreaForm R u v = u 0 * v 1 - u 1 * v 0 := rfl

variable (R) in
/-- `Polygon.coordAreaForm R` is alternating: `coordAreaForm R v v = 0`. -/
@[grind =]
theorem coordAreaForm_apply_self (v : Fin 2 → R) : coordAreaForm R v v = 0 := by
  rw [coordAreaForm_apply]; ring

variable (R) in
/-- `Polygon.coordAreaForm R` is skew-symmetric: `coordAreaForm R v u = -coordAreaForm R u v`. -/
theorem coordAreaForm_swap (u v : Fin 2 → R) :
    coordAreaForm R v u = -coordAreaForm R u v := by
  rw [coordAreaForm_apply, coordAreaForm_apply]; ring

/-- Explicit coordinate shoelace formula for `Polygon.coordAreaForm` over any commutative ring. -/
theorem shoelace_coordAreaForm_eq_sum (poly : Polygon (Fin 2 → R) n) :
    poly.shoelace (coordAreaForm R) =
      ∑ i : Fin n, (poly i 0 * poly (finRotate n i) 1 - poly i 1 * poly (finRotate n i) 0) := by
  rw [poly.shoelace_eq_shoelaceAt (coordAreaForm_apply_self R) 0, shoelaceAt_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Ring-homomorphism functoriality for `Polygon.shoelace (Polygon.coordAreaForm _)`. -/
theorem shoelace_coordAreaForm_map_ringHom (f : R →+* S) (poly : Polygon (Fin 2 → R) n) :
    (poly.map (fun v j ↦ f (v j))).shoelace (coordAreaForm S) =
      f (poly.shoelace (coordAreaForm R)) := by
  rw [shoelace_coordAreaForm_eq_sum, shoelace_coordAreaForm_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- The homogeneous $3 \times 3$ column determinant
$\det \begin{pmatrix} x_1 & x_2 & x_3 \\ y_1 & y_2 & y_3 \\ z_1 & z_2 & z_3 \end{pmatrix}$
of three homogeneous planar points `v₁ v₂ v₃ : Fin 3 → R`. -/
def homogTriangleDet (v₁ v₂ v₃ : Fin 3 → R) : R := Matrix.det (Matrix.of ![v₁, v₂, v₃])ᵀ

/-- Definitional unfolding of `Polygon.homogTriangleDet`. -/
theorem homogTriangleDet_def (v₁ v₂ v₃ : Fin 3 → R) :
    homogTriangleDet v₁ v₂ v₃ = Matrix.det (Matrix.of ![v₁, v₂, v₃])ᵀ := rfl

/-- Explicit polynomial expansion of `Polygon.homogTriangleDet` grouped by the $y$-coordinates:
$(x_3 z_2 - x_2 z_3) y_1 + (x_1 z_3 - x_3 z_1) y_2 + (x_2 z_1 - x_1 z_2) y_3$. -/
theorem homogTriangleDet_eq_poly (v₁ v₂ v₃ : Fin 3 → R) :
    homogTriangleDet v₁ v₂ v₃ =
      (v₃ 0 * v₂ 2 - v₂ 0 * v₃ 2) * v₁ 1 +
      (v₁ 0 * v₃ 2 - v₃ 0 * v₁ 2) * v₂ 1 +
      (v₂ 0 * v₁ 2 - v₁ 0 * v₂ 2) * v₃ 1 := by
  rw [homogTriangleDet_def, Matrix.det_transpose, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Trilinear scaling of `Polygon.homogTriangleDet` in its three homogeneous columns. -/
@[simp, grind =] theorem homogTriangleDet_smul (c₁ c₂ c₃ : R) (v₁ v₂ v₃ : Fin 3 → R) :
    homogTriangleDet (c₁ • v₁) (c₂ • v₂) (c₃ • v₃) =
      c₁ * c₂ * c₃ * homogTriangleDet v₁ v₂ v₃ := by
  simp only [homogTriangleDet_eq_poly, Pi.smul_apply, smul_eq_mul]; ring

/-- Cyclic shift invariance of `Polygon.homogTriangleDet`. -/
theorem homogTriangleDet_cycle (v₁ v₂ v₃ : Fin 3 → R) :
    homogTriangleDet v₂ v₃ v₁ = homogTriangleDet v₁ v₂ v₃ := by
  simp only [homogTriangleDet_eq_poly]; ring

/-- Swapping the first two arguments negates `Polygon.homogTriangleDet`. -/
theorem homogTriangleDet_swap_left (v₁ v₂ v₃ : Fin 3 → R) :
    homogTriangleDet v₂ v₁ v₃ = -homogTriangleDet v₁ v₂ v₃ := by
  simp only [homogTriangleDet_eq_poly]; ring

/-- Swapping the last two arguments negates `Polygon.homogTriangleDet`. -/
theorem homogTriangleDet_swap_right (v₁ v₂ v₃ : Fin 3 → R) :
    homogTriangleDet v₁ v₃ v₂ = -homogTriangleDet v₁ v₂ v₃ := by
  simp only [homogTriangleDet_eq_poly]; ring

/-- `Polygon.homogTriangleDet` vanishes when the first two columns coincide. -/
@[simp, grind =] theorem homogTriangleDet_self_left (v w : Fin 3 → R) :
    homogTriangleDet v v w = 0 := by simp only [homogTriangleDet_eq_poly]; ring

/-- `Polygon.homogTriangleDet` vanishes when the last two columns coincide. -/
@[simp, grind =] theorem homogTriangleDet_self_right (v w : Fin 3 → R) :
    homogTriangleDet v w w = 0 := by simp only [homogTriangleDet_eq_poly]; ring

/-- `Polygon.homogTriangleDet` vanishes when the first and third columns coincide. -/
@[simp, grind =] theorem homogTriangleDet_self_outer (v w : Fin 3 → R) :
    homogTriangleDet v w v = 0 := by simp only [homogTriangleDet_eq_poly]; ring

/-- Ring-homomorphism functoriality for `Polygon.homogTriangleDet`. -/
theorem homogTriangleDet_map_ringHom (f : R →+* S) (v₁ v₂ v₃ : Fin 3 → R) :
    homogTriangleDet (f ∘ v₁) (f ∘ v₂) (f ∘ v₃) = f (homogTriangleDet v₁ v₂ v₃) := by
  simp only [homogTriangleDet_eq_poly, Function.comp_apply, map_add, map_mul, map_sub]

/-- **Affine $z = 1$ specialization**: lifting `p₁ p₂ p₃ : Fin 2 → R` via `![p 0, p 1, 1]`
recovers the triangle shoelace determinant. -/
theorem homogTriangleDet_affine_eq_shoelace (p₁ p₂ p₃ : Fin 2 → R) :
    homogTriangleDet ![p₁ 0, p₁ 1, 1] ![p₂ 0, p₂ 1, 1] ![p₃ 0, p₃ 1, 1] =
      (Polygon.mk ![p₁, p₂, p₃]).shoelace (coordAreaForm R) := by
  rw [homogTriangleDet_eq_poly, shoelace_three (coordAreaForm_apply_self R)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    vsub_eq_sub, coordAreaForm_apply, Pi.sub_apply]; ring

/-- **Arbitrary-basepoint fan decomposition** (characteristic-free): for any `q : Fin 2 → R`,
`poly.shoelace (coordAreaForm R)` equals the sum of the $3$-gon shoelace determinants
`(poly i, poly (finRotate n i), q)`. -/
theorem shoelace_coordAreaForm_eq_sum_fan (poly : Polygon (Fin 2 → R) n) (q : Fin 2 → R) :
    poly.shoelace (coordAreaForm R) =
      ∑ i : Fin n, (Polygon.mk ![poly i, poly (finRotate n i), q]).shoelace (coordAreaForm R) := by
  rw [poly.shoelace_eq_shoelaceAt (coordAreaForm_apply_self R) q, shoelaceAt_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shoelace_three (coordAreaForm_apply_self R)]
  simp only [vsub_eq_sub, coordAreaForm_apply, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

end CoordAreaForm

section IntegralDomainDet

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain, three homogeneous points satisfying a common nonzero linear relation
`a * v 0 + b * v 1 + c * v 2 = 0` have vanishing `Polygon.homogTriangleDet`. -/
theorem homogTriangleDet_eq_zero_of_linear_relation {v₁ v₂ v₃ : Fin 3 → R} {a b c : R}
    (h_ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h₁ : a * v₁ 0 + b * v₁ 1 + c * v₁ 2 = 0)
    (h₂ : a * v₂ 0 + b * v₂ 1 + c * v₂ 2 = 0)
    (h₃ : a * v₃ 0 + b * v₃ 1 + c * v₃ 2 = 0) :
    homogTriangleDet v₁ v₂ v₃ = 0 := by
  have hpoly := homogTriangleDet_eq_poly v₁ v₂ v₃
  rcases h_ne with ha0 | hb0 | hc0
  · refine (mul_eq_zero.mp ?_).resolve_left ha0
    linear_combination a * hpoly + (v₂ 1 * v₃ 2 - v₃ 1 * v₂ 2) * h₁ +
      (v₃ 1 * v₁ 2 - v₁ 1 * v₃ 2) * h₂ + (v₁ 1 * v₂ 2 - v₂ 1 * v₁ 2) * h₃
  · refine (mul_eq_zero.mp ?_).resolve_left hb0
    linear_combination b * hpoly + (v₃ 0 * v₂ 2 - v₂ 0 * v₃ 2) * h₁ +
      (v₁ 0 * v₃ 2 - v₃ 0 * v₁ 2) * h₂ + (v₂ 0 * v₁ 2 - v₁ 0 * v₂ 2) * h₃
  · refine (mul_eq_zero.mp ?_).resolve_left hc0
    linear_combination c * hpoly + (v₂ 0 * v₃ 1 - v₃ 0 * v₂ 1) * h₁ +
      (v₃ 0 * v₁ 1 - v₁ 0 * v₃ 1) * h₂ + (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) * h₃

end IntegralDomainDet

section OrientedAreaField

variable {K : Type*} [Field K] {n : ℕ}

/-- Algebraic oriented area `(2 : K)⁻¹ * (Polygon.mk ![p₁, p₂, p₃]).shoelace (coordAreaForm K)` of
a planar triangle `(p₁, p₂, p₃)` over a field `K`. -/
noncomputable def orientedTriangleArea (p₁ p₂ p₃ : Fin 2 → K) : K :=
  (2 : K)⁻¹ * (Polygon.mk ![p₁, p₂, p₃]).shoelace (coordAreaForm K)

/-- Definitional unfolding of `Polygon.orientedTriangleArea`. -/
theorem orientedTriangleArea_def (p₁ p₂ p₃ : Fin 2 → K) :
    orientedTriangleArea p₁ p₂ p₃ =
      (2 : K)⁻¹ * (Polygon.mk ![p₁, p₂, p₃]).shoelace (coordAreaForm K) := rfl

/-- Explicit homogeneous determinant formula for `Polygon.orientedTriangleArea`. -/
theorem orientedTriangleArea_eq_half_homogTriangleDet (p₁ p₂ p₃ : Fin 2 → K) :
    orientedTriangleArea p₁ p₂ p₃ =
      (2 : K)⁻¹ * homogTriangleDet ![p₁ 0, p₁ 1, 1] ![p₂ 0, p₂ 1, 1] ![p₃ 0, p₃ 1, 1] := by
  rw [orientedTriangleArea_def, homogTriangleDet_affine_eq_shoelace]

/-- Algebraic oriented area `(2 : K)⁻¹ * poly.shoelace (coordAreaForm K)` of a planar polygon
`poly : Polygon (Fin 2 → K) n` over a field `K`. -/
noncomputable def orientedArea (poly : Polygon (Fin 2 → K) n) : K :=
  (2 : K)⁻¹ * poly.shoelace (coordAreaForm K)

/-- Definitional unfolding of `Polygon.orientedArea`. -/
theorem orientedArea_def (poly : Polygon (Fin 2 → K) n) :
    poly.orientedArea = (2 : K)⁻¹ * poly.shoelace (coordAreaForm K) := rfl

/-- Explicit coordinate shoelace formula for `Polygon.orientedArea`. -/
theorem orientedArea_eq_sum (poly : Polygon (Fin 2 → K) n) :
    poly.orientedArea =
      (2 : K)⁻¹ *
        ∑ i : Fin n, (poly i 0 * poly (finRotate n i) 1 - poly i 1 * poly (finRotate n i) 0) := by
  rw [orientedArea_def, shoelace_coordAreaForm_eq_sum]

/-- For a $3$-gon, `Polygon.orientedArea` agrees with `Polygon.orientedTriangleArea`. -/
@[simp, grind =] theorem orientedArea_three (p₁ p₂ p₃ : Fin 2 → K) :
    (Polygon.mk ![p₁, p₂, p₃]).orientedArea = orientedTriangleArea p₁ p₂ p₃ := rfl

/-- Cyclic vertex relabelling preserves `Polygon.orientedArea`. -/
@[simp, grind =] theorem orientedArea_rotate (poly : Polygon (Fin 2 → K) n) :
    poly.rotate.orientedArea = poly.orientedArea := by
  rw [orientedArea_def, orientedArea_def, shoelace_rotate]

/-- Reversing vertex cyclic order negates `Polygon.orientedArea`. -/
@[simp, grind =] theorem orientedArea_reverse (poly : Polygon (Fin 2 → K) n) :
    poly.reverse.orientedArea = -poly.orientedArea := by
  rw [orientedArea_def, orientedArea_def, shoelace_reverse (coordAreaForm_apply_self K), mul_neg]

/-- **Basepoint-independent fan decomposition of `Polygon.orientedArea`**: for any `q : Fin 2 → K`,
`poly.orientedArea = ∑ i, orientedTriangleArea (poly i) (poly (finRotate n i)) q`. -/
theorem orientedArea_eq_sum_fan (poly : Polygon (Fin 2 → K) n) (q : Fin 2 → K) :
    poly.orientedArea =
      ∑ i : Fin n, orientedTriangleArea (poly i) (poly (finRotate n i)) q := by
  rw [orientedArea_def, shoelace_coordAreaForm_eq_sum_fan poly q, Finset.mul_sum]; rfl

/-- A family of planar points `P : ι → Fin 2 → K` over a field `K` is **collinear** if all points
satisfy a common affine equation `a * P i 0 + b * P i 1 + c = 0` with `(a, b) ≠ (0, 0)`. -/
def IsPlanarCollinear {ι : Type*} (P : ι → Fin 2 → K) : Prop :=
  ∃ a b c : K, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i : ι, a * P i 0 + b * P i 1 + c = 0

/-- Definitional unfolding of `Polygon.IsPlanarCollinear`. -/
theorem isPlanarCollinear_def {ι : Type*} (P : ι → Fin 2 → K) :
    IsPlanarCollinear P ↔
      ∃ a b c : K, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i : ι, a * P i 0 + b * P i 1 + c = 0 := Iff.rfl

/-- Characterization of `Polygon.IsPlanarCollinear`. -/
@[grind =] theorem isPlanarCollinear_iff {ι : Type*} {P : ι → Fin 2 → K} :
    IsPlanarCollinear P ↔
      ∃ a b c : K, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i : ι, a * P i 0 + b * P i 1 + c = 0 := Iff.rfl

/-- **Determinantal characterization of planar collinearity**: a family `P : ι → Fin 2 → K` over a
field `K` is collinear iff `homogTriangleDet ![P i 0, P i 1, 1] ![P j 0, P j 1, 1]
![P k 0, P k 1, 1] = 0` for all `i j k : ι`. -/
theorem isPlanarCollinear_iff_homogTriangleDet_eq_zero {ι : Type*} (P : ι → Fin 2 → K) :
    IsPlanarCollinear P ↔
      ∀ i j k : ι,
        homogTriangleDet ![P i 0, P i 1, 1] ![P j 0, P j 1, 1] ![P k 0, P k 1, 1] = 0 := by
  constructor
  · rintro ⟨a, b, c, hab, hline⟩ i j k
    exact homogTriangleDet_eq_zero_of_linear_relation (a := a) (b := b) (c := c)
      (hab.imp id Or.inl) (by simpa using hline i) (by simpa using hline j) (by simpa using hline k)
  · intro hdet
    by_cases hall : ∀ i j : ι, P i = P j
    · by_cases hne : Nonempty ι
      · obtain ⟨i₀⟩ := hne
        exact ⟨1, 0, -P i₀ 0, Or.inl one_ne_zero, fun i ↦ by rw [hall i i₀]; ring⟩
      · exact ⟨1, 0, 0, Or.inl one_ne_zero, fun i ↦ (hne ⟨i⟩).elim⟩
    · push Not at hall; obtain ⟨i₀, j₀, hij⟩ := hall
      have hdiff : P j₀ 0 - P i₀ 0 ≠ 0 ∨ P j₀ 1 - P i₀ 1 ≠ 0 := by
        by_contra h; push Not at h
        exact hij (funext fun c ↦ by fin_cases c <;> exact (sub_eq_zero.mp (by tauto)).symm)
      refine ⟨P i₀ 1 - P j₀ 1, P j₀ 0 - P i₀ 0, P i₀ 0 * P j₀ 1 - P j₀ 0 * P i₀ 1,
        hdiff.elim Or.inr (fun h1 ↦ Or.inl fun h ↦ h1 (by linear_combination -h)), fun k ↦ ?_⟩
      have h0 := hdet i₀ j₀ k
      rw [homogTriangleDet_eq_poly] at h0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
      linear_combination h0

/-- If all vertices of `poly : Polygon (Fin 2 → K) n` are collinear, its coordinate shoelace
determinant vanishes. -/
theorem shoelace_coordAreaForm_eq_zero_of_isPlanarCollinear {poly : Polygon (Fin 2 → K) n}
    (hcol : IsPlanarCollinear poly) : poly.shoelace (coordAreaForm K) = 0 := by
  cases n with
  | zero => exact poly.shoelace_zero_vertices (coordAreaForm K)
  | succ m =>
    rw [shoelace_coordAreaForm_eq_sum_fan poly (poly 0)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← homogTriangleDet_affine_eq_shoelace]
    exact (isPlanarCollinear_iff_homogTriangleDet_eq_zero poly).mp hcol i (finRotate (m + 1) i) 0

/-- If all vertices of `poly : Polygon (Fin 2 → K) n` are collinear, its algebraic oriented area
vanishes. -/
theorem orientedArea_eq_zero_of_isPlanarCollinear {poly : Polygon (Fin 2 → K) n}
    (hcol : IsPlanarCollinear poly) : poly.orientedArea = 0 := by
  rw [orientedArea_def, shoelace_coordAreaForm_eq_zero_of_isPlanarCollinear hcol, mul_zero]

end OrientedAreaField

end Polygon

/-! ### Section 2: Euclidean--Complex Isometric Bridge and Triangle Lebesgue Area -/

namespace EuclideanGeometry

/-- Canonical real linear isometry equivalence `v ↦ ⟨v 0, v 1⟩` between `EuclideanSpace ℝ (Fin 2)`
and `ℂ`. -/
noncomputable def planeToComplexL2 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Definitional unfolding of `EuclideanGeometry.planeToComplexL2`. -/
theorem planeToComplexL2_def : planeToComplexL2 = Complex.orthonormalBasisOneI.repr.symm := rfl

/-- Real part of `EuclideanGeometry.planeToComplexL2 v` is `v 0`. -/
@[simp, grind =] theorem planeToComplexL2_re (v : EuclideanSpace ℝ (Fin 2)) :
    (planeToComplexL2 v).re = v 0 := by
  rw [planeToComplexL2_def, Complex.orthonormalBasisOneI_repr_symm_apply]; simp

/-- Imaginary part of `EuclideanGeometry.planeToComplexL2 v` is `v 1`. -/
@[simp, grind =] theorem planeToComplexL2_im (v : EuclideanSpace ℝ (Fin 2)) :
    (planeToComplexL2 v).im = v 1 := by
  rw [planeToComplexL2_def, Complex.orthonormalBasisOneI_repr_symm_apply]; simp

/-- Evaluation of `EuclideanGeometry.planeToComplexL2` as `⟨v 0, v 1⟩`. -/
theorem planeToComplexL2_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planeToComplexL2 v = ⟨v 0, v 1⟩ := Complex.ext (planeToComplexL2_re v) (planeToComplexL2_im v)

/-- Inverse evaluation of `EuclideanGeometry.planeToComplexL2` on coordinate `0`. -/
@[simp, grind =] theorem planeToComplexL2_symm_apply_zero (z : ℂ) :
    planeToComplexL2.symm z 0 = z.re := rfl

/-- Inverse evaluation of `EuclideanGeometry.planeToComplexL2` on coordinate `1`. -/
@[simp, grind =] theorem planeToComplexL2_symm_apply_one (z : ℂ) :
    planeToComplexL2.symm z 1 = z.im := rfl

/-- `EuclideanGeometry.planeToComplexL2` preserves planar Lebesgue volume. -/
theorem measurePreserving_planeToComplexL2 :
    MeasurePreserving planeToComplexL2 volume volume := planeToComplexL2.measurePreserving

/-- The inverse of `EuclideanGeometry.planeToComplexL2` preserves planar Lebesgue volume. -/
theorem measurePreserving_planeToComplexL2_symm :
    MeasurePreserving planeToComplexL2.symm volume volume := planeToComplexL2.symm.measurePreserving

end EuclideanGeometry

namespace Polygon

open EuclideanGeometry

variable {n : ℕ}

/-- Compatibility between `Polygon.orientedArea` on `Fin 2 → ℝ` and
`Polygon.signedArea stdPlaneOrientation` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] theorem orientedArea_map_ofLp_eq_signedArea
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (poly.map (WithLp.ofLp (p := 2))).orientedArea = poly.signedArea stdPlaneOrientation := by
  rw [orientedArea_eq_sum, signedArea_stdPlaneOrientation_eq_sum_det]; simp

/-- Compatibility between `Polygon.signedArea stdPlaneOrientation` and the complex shoelace sum of
`poly.map planeToComplexL2`. -/
theorem signedArea_stdPlaneOrientation_eq_complex_shoelace
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.signedArea stdPlaneOrientation =
      (∑ i : Fin n,
        ((planeToComplexL2 (poly i)).re * (planeToComplexL2 (poly (finRotate n i))).im -
          (planeToComplexL2 (poly (finRotate n i))).re * (planeToComplexL2 (poly i)).im)) / 2 := by
  rw [signedArea_stdPlaneOrientation_eq_sum_det, div_eq_inv_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    simp only [planeToComplexL2_re, planeToComplexL2_im]; ring)

/-- **Contour-area compatibility**: for any nonempty planar polygon `poly` (`[NeZero n]`), the
contour signed area `TauCeti.signedArea (poly.map planeToComplexL2).boundaryParam 0 n` equals
`poly.signedArea stdPlaneOrientation`. -/
theorem tauCeti_signedArea_boundaryParam_map_planeToComplexL2 [NeZero n]
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    TauCeti.signedArea (poly.map planeToComplexL2).boundaryParam 0 n =
      poly.signedArea stdPlaneOrientation := by
  let polyC : Polygon ℂ n := poly.map planeToComplexL2
  have hedge0 (i : Fin n) : polyC.edgePath ℝ i 0 = polyC i := by
    have h := polyC.boundaryParam_natCast_add i (s := 0) ⟨le_rfl, zero_le_one⟩
    rw [add_zero, polyC.boundaryParam_natCast] at h; exact h.symm
  have hbp1 (i : Fin n) : polyC.boundaryParam ((i : ℕ) + 1) = polyC (finRotate n i) := by
    have h := polyC.boundaryParam_natCast_add i (s := 1) ⟨zero_le_one, le_rfl⟩
    rw [show polyC.edgePath ℝ i 1 = polyC.edgePath ℝ i (0 + 1) by rw [zero_add],
      polyC.edgePath_add i 0 1, hedge0 i, one_smul, vsub_vadd] at h
    exact h
  have hseg : ∀ i : Fin n, ∀ t ∈ Icc (((i.castSucc : Fin (n + 1)) : ℕ) : ℝ)
      ((i.succ : Fin (n + 1)) : ℕ),
      polyC.boundaryParam t = polyC.boundaryParam ((i.castSucc : Fin (n + 1)) : ℕ) +
        ((t - ((i.castSucc : Fin (n + 1)) : ℕ)) /
          (((i.succ : Fin (n + 1)) : ℕ) - ((i.castSucc : Fin (n + 1)) : ℕ))) •
          (polyC.boundaryParam ((i.succ : Fin (n + 1)) : ℕ) -
            polyC.boundaryParam ((i.castSucc : Fin (n + 1)) : ℕ)) := fun i t ht ↦ by
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ] at ht ⊢
    rw [← add_sub_cancel ((i : ℕ) : ℝ) t,
      polyC.boundaryParam_natCast_add i ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      polyC.boundaryParam_natCast, hbp1,
      show polyC.edgePath ℝ i (t - (i : ℕ)) = polyC.edgePath ℝ i (0 + (t - (i : ℕ))) by
        rw [zero_add],
      polyC.edgePath_add i 0 (t - (i : ℕ)), hedge0 i]
    simp only [vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, div_one, add_comm]
  rw [TauCeti.signedArea_eq_integral_circulationFun,
    TauCeti.Green.Examples.integral_circulationFun_area_shoelace
      (s := fun j : Fin (n + 1) ↦ ((j : ℕ) : ℝ)) (fun _ _ hjk ↦ Nat.cast_lt.2 hjk)
      (by simp) (by simp) hseg,
    signedArea_stdPlaneOrientation_eq_complex_shoelace]
  refine congrArg (· / 2) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have h0 : polyC.boundaryParam ((i.castSucc : Fin (n + 1)) : ℕ) = planeToComplexL2 (poly i) := by
    simp [polyC]
  have h1 : polyC.boundaryParam ((i.succ : Fin (n + 1)) : ℕ) =
      planeToComplexL2 (poly (finRotate n i)) := by simpa [polyC, Fin.val_succ] using hbp1 i
  rw [h0, h1]

/-- The boundary `poly.boundary ℝ` of any planar polygon in `EuclideanSpace ℝ (Fin 2)` has zero
planar Lebesgue measure. -/
theorem volume_boundary_eq_zero (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    volume (poly.boundary ℝ) = 0 := by
  have hsub : poly.boundary ℝ ⊆
      ⋃ i : Fin n, (affineSpan ℝ ({poly i, poly (finRotate n i)} :
        Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    obtain ⟨i, t, _, rfl⟩ := Polygon.mem_boundary_iff.mp hx
    refine mem_iUnion.mpr ⟨i, ?_⟩
    have h0 : poly.edgePath ℝ i 0 = poly i := AffineMap.lineMap_apply_zero _ _
    rw [show poly.edgePath ℝ i t = poly.edgePath ℝ i (0 + t) by rw [zero_add],
      poly.edgePath_add i 0 t, h0]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ t (AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ _ _)
        (left_mem_affineSpan_pair ℝ _ _))) (left_mem_affineSpan_pair ℝ _ _)
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦
    Measure.addHaar_affineSubspace volume (affineSpan ℝ ({poly i, poly (finRotate n i)} :
      Set (EuclideanSpace ℝ (Fin 2)))) fun htop ↦ ?_)
  have hdir : finrank ℝ (affineSpan ℝ ({poly i, poly (finRotate n i)} :
        Set (EuclideanSpace ℝ (Fin 2)))).direction ≤ 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    by_cases hab : poly i -ᵥ poly (finRotate n i) = 0
    · rw [hab, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton hab).le
  rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdir; omega

end Polygon

namespace Affine.Triangle

open EuclideanGeometry

private lemma frontier_convexHull_eq_toPolygon_boundary
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    frontier (convexHull ℝ (range t.points)) = t.toPolygon.boundary ℝ := by
  rcases (t.signedArea_toPolygon_ne_zero stdPlaneOrientation).lt_or_gt with hneg | hpos
  · have hind : AffineIndependent ℝ ![t.points 0, t.points 2, t.points 1] := by
      rw [← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent,
        stdPlaneOrientation.areaForm_swap, neg_ne_zero]
      rw [Polygon.signedArea_three] at hneg
      exact right_ne_zero_of_mul hneg.ne
    let t' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ⟨![t.points 0, t.points 2, t.points 1], hind⟩
    have hEq : t'.toPolygon = t.toPolygon.reverse := by
      apply Polygon.ext; intro i; rw [Polygon.reverse_apply]; fin_cases i <;> rfl
    have hconv' : t'.toPolygon.IsStrictlyPosConvex stdPlaneOrientation :=
      (t'.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation).mpr
        (by rw [hEq, Polygon.signedArea_reverse]; linarith)
    have hfr := hconv'.frontier_hull_eq_boundary
    rwa [hEq, Polygon.hull_reverse, Polygon.boundary_reverse, Polygon.hull_def,
      Polygon.vertexSet_def] at hfr
  · have hfr := ((t.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation).mpr
      hpos).frontier_hull_eq_boundary
    rwa [Polygon.hull_def, Polygon.vertexSet_def] at hfr

/-- The topological frontier of a nondegenerate Euclidean triangle in `ℝ²` has zero planar Lebesgue
measure. -/
theorem volume_frontier_convexHull_eq_zero (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    volume (frontier (convexHull ℝ (range t.points))) = 0 := by
  rw [frontier_convexHull_eq_toPolygon_boundary]; exact t.toPolygon.volume_boundary_eq_zero

/-- The planar Lebesgue area of `convexHull ℝ (range t.points)` equals
`|t.toPolygon.signedArea stdPlaneOrientation|`. -/
theorem measureReal_convexHull_eq_abs_signedArea
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    volume.real (convexHull ℝ (range t.points)) =
      |t.toPolygon.signedArea stdPlaneOrientation| := by
  rw [t.convexHull_eq_closedInterior,
    ← t.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
    t.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation]

/-- The planar Lebesgue area of `convexHull ℝ (range t.points)` agrees with the algebraic
`|orientedArea|` of `t.toPolygon.map WithLp.ofLp`. -/
theorem measureReal_convexHull_eq_abs_orientedArea
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    volume.real (convexHull ℝ (range t.points)) =
      |(t.toPolygon.map (WithLp.ofLp (p := 2))).orientedArea| := by
  rw [t.measureReal_convexHull_eq_abs_signedArea, Polygon.orientedArea_map_ofLp_eq_signedArea]

/-- The open interior of a nondegenerate triangle in `ℝ²` has the same Lebesgue area as its closed
convex hull, equal to `|t.toPolygon.signedArea stdPlaneOrientation|`. -/
theorem measureReal_interior_convexHull_eq_abs_signedArea
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    volume.real (interior (convexHull ℝ (range t.points))) =
      |t.toPolygon.signedArea stdPlaneOrientation| := by
  have hclosed : IsClosed (convexHull ℝ (range t.points)) :=
    ((Set.finite_range t.points).isCompact_convexHull ℝ).isClosed
  have hsplit : convexHull ℝ (range t.points) ⊆
      interior (convexHull ℝ (range t.points)) ∪ frontier (convexHull ℝ (range t.points)) := by
    rw [← closure_eq_interior_union_frontier, hclosed.closure_eq]
  have hmeas : volume (interior (convexHull ℝ (range t.points))) =
      volume (convexHull ℝ (range t.points)) := by
    refine le_antisymm (measure_mono interior_subset) ?_
    calc
      volume (convexHull ℝ (range t.points))
          ≤ volume (interior (convexHull ℝ (range t.points)) ∪
              frontier (convexHull ℝ (range t.points))) := measure_mono hsplit
      _ ≤ volume (interior (convexHull ℝ (range t.points))) +
            volume (frontier (convexHull ℝ (range t.points))) := measure_union_le _ _
      _ = volume (interior (convexHull ℝ (range t.points))) := by
            rw [t.volume_frontier_convexHull_eq_zero, add_zero]
  rw [measureReal_def, hmeas, ← measureReal_def, t.measureReal_convexHull_eq_abs_signedArea]

/-- Every nondegenerate triangle in `ℝ²` has strictly positive interior Lebesgue area. -/
theorem measureReal_interior_convexHull_pos (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < volume.real (interior (convexHull ℝ (range t.points))) := by
  rw [t.measureReal_interior_convexHull_eq_abs_signedArea]
  exact abs_pos.mpr (t.signedArea_toPolygon_ne_zero stdPlaneOrientation)

/-- Every nondegenerate triangle in `ℝ²` has nonempty open interior. -/
theorem nonempty_interior_convexHull (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (interior (convexHull ℝ (range t.points))).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hpos := t.measureReal_interior_convexHull_pos
  rw [hemp, measureReal_empty] at hpos; exact lt_irrefl 0 hpos

end Affine.Triangle

/-! ### Section 3: Jordan Enclosed Region and Lebesgue Area of Simple Planar Polygons -/

namespace Polygon

open EuclideanGeometry

section JordanEnclosedArea

variable {n : ℕ}

/-- The open bounded Jordan enclosed region of a planar polygon `poly` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def openEnclosedRegion (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  planeToComplexL2 ⁻¹' (poly.map planeToComplexL2).interiorRegion

/-- Definitional unfolding of `Polygon.openEnclosedRegion`. -/
theorem openEnclosedRegion_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.openEnclosedRegion = planeToComplexL2 ⁻¹' (poly.map planeToComplexL2).interiorRegion := rfl

/-- Membership criterion for `Polygon.openEnclosedRegion`. -/
@[simp, grind =] theorem mem_openEnclosedRegion_iff {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ poly.openEnclosedRegion ↔
      planeToComplexL2 x ∈ (poly.map planeToComplexL2).interiorRegion := Iff.rfl

/-- The closed Jordan enclosed region `poly.openEnclosedRegion ∪ poly.boundary ℝ` of a planar
polygon `poly` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def enclosedRegion (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  poly.openEnclosedRegion ∪ poly.boundary ℝ

/-- Definitional unfolding of `Polygon.enclosedRegion`. -/
theorem enclosedRegion_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.enclosedRegion = poly.openEnclosedRegion ∪ poly.boundary ℝ := rfl

/-- Membership criterion for `Polygon.enclosedRegion`. -/
@[simp, grind =] theorem mem_enclosedRegion_iff {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ poly.enclosedRegion ↔ x ∈ poly.openEnclosedRegion ∨ x ∈ poly.boundary ℝ := Iff.rfl

/-- The image of `poly.boundary ℝ` under `planeToComplexL2` is
`(poly.map planeToComplexL2).boundary ℝ`. -/
theorem image_planeToComplexL2_boundary (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    planeToComplexL2 '' (poly.boundary ℝ) = (poly.map planeToComplexL2).boundary ℝ := by
  simpa using (poly.boundary_map (R := ℝ) planeToComplexL2.toLinearMap.toAffineMap).symm

/-- `Polygon.openEnclosedRegion` is disjoint from `poly.boundary ℝ`. -/
theorem disjoint_openEnclosedRegion_boundary (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    Disjoint poly.openEnclosedRegion (poly.boundary ℝ) := by
  refine Set.disjoint_left.mpr fun x hx hbd ↦ ?_
  rw [mem_openEnclosedRegion_iff, mem_interiorRegion_iff] at hx
  exact hx.2 (image_planeToComplexL2_boundary poly ▸ mem_image_of_mem _ hbd)

/-- `poly.enclosedRegion` is the preimage under `planeToComplexL2` of
`TauCeti.filledHull ((poly.map planeToComplexL2).boundary ℝ)`. -/
theorem enclosedRegion_eq_preimage_filledHull (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.enclosedRegion =
      planeToComplexL2 ⁻¹' TauCeti.filledHull ((poly.map planeToComplexL2).boundary ℝ) := by
  ext x
  have hbd : x ∈ poly.boundary ℝ ↔ planeToComplexL2 x ∈ (poly.map planeToComplexL2).boundary ℝ := by
    rw [← image_planeToComplexL2_boundary, planeToComplexL2.injective.mem_set_image]
  rw [mem_enclosedRegion_iff, mem_openEnclosedRegion_iff, mem_interiorRegion_iff,
    Set.mem_preimage, hbd]
  exact ⟨fun h ↦ h.elim (·.1) (fun hm ↦ TauCeti.subset_filledHull hm), fun hfh ↦ by
    by_cases hm : planeToComplexL2 x ∈ (poly.map planeToComplexL2).boundary ℝ
    · exact .inr hm
    · exact .inl ⟨hfh, hm⟩⟩

/-- Cyclic vertex relabelling preserves `Polygon.openEnclosedRegion`. -/
@[simp, grind =] theorem openEnclosedRegion_rotate (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.rotate.openEnclosedRegion = poly.openEnclosedRegion := by
  rw [openEnclosedRegion_def, openEnclosedRegion_def,
    show poly.rotate.map planeToComplexL2 = (poly.map planeToComplexL2).rotate by ext i; simp,
    interiorRegion_rotate]

/-- Orientation reversal preserves `Polygon.openEnclosedRegion`. -/
@[simp, grind =] theorem openEnclosedRegion_reverse (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.reverse.openEnclosedRegion = poly.openEnclosedRegion := by
  rw [openEnclosedRegion_def, openEnclosedRegion_def,
    show poly.reverse.map planeToComplexL2 = (poly.map planeToComplexL2).reverse by ext i; simp,
    interiorRegion_reverse]

/-- Cyclic vertex relabelling preserves `Polygon.enclosedRegion`. -/
@[simp, grind =] theorem enclosedRegion_rotate (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.rotate.enclosedRegion = poly.enclosedRegion := by
  rw [enclosedRegion_def, enclosedRegion_def, openEnclosedRegion_rotate, boundary_rotate]

/-- Orientation reversal preserves `Polygon.enclosedRegion`. -/
@[simp, grind =] theorem enclosedRegion_reverse (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.reverse.enclosedRegion = poly.enclosedRegion := by
  rw [enclosedRegion_def, enclosedRegion_def, openEnclosedRegion_reverse, boundary_reverse]

/-- The open enclosed region of any planar polygon is open. -/
theorem isOpen_openEnclosedRegion (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    IsOpen poly.openEnclosedRegion := by
  rw [openEnclosedRegion_def, interiorRegion_def]
  exact ((poly.map planeToComplexL2).isCompact_boundary.isClosed.isOpen_filledHull_sdiff).preimage
    planeToComplexL2.continuous

/-- The closed enclosed region of any planar polygon is closed. -/
theorem isClosed_enclosedRegion (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    IsClosed poly.enclosedRegion := by
  rw [enclosedRegion_eq_preimage_filledHull]
  exact ((poly.map planeToComplexL2).isCompact_boundary.isClosed.isClosed_filledHull).preimage
    planeToComplexL2.continuous

/-- Mapping a simple polygon in `EuclideanSpace ℝ (Fin 2)` by `planeToComplexL2` yields a simple
polygon in `ℂ`. -/
theorem IsSimple.map_planeToComplexL2 {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hS : poly.IsSimple ℝ) : (poly.map planeToComplexL2).IsSimple ℝ :=
  hS.map (f := planeToComplexL2.toLinearMap.toAffineMap) planeToComplexL2.injective

/-- For a nonempty simple polygon in `ℝ²`, `closure poly.openEnclosedRegion =
poly.enclosedRegion`. -/
theorem IsSimple.closure_openEnclosedRegion [NeZero n] {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hS : poly.IsSimple ℝ) : closure poly.openEnclosedRegion = poly.enclosedRegion := by
  let polyC : Polygon ℂ n := poly.map planeToComplexL2
  have hJ : TauCeti.IsJordanCurve (polyC.boundary ℝ) :=
    hS.map_planeToComplexL2.isJordanCurve_boundary
  rw [openEnclosedRegion_def, enclosedRegion_eq_preimage_filledHull]
  change closure (planeToComplexL2.toHomeomorph ⁻¹' polyC.interiorRegion) =
    planeToComplexL2.toHomeomorph ⁻¹' TauCeti.filledHull (polyC.boundary ℝ)
  rw [← planeToComplexL2.toHomeomorph.preimage_closure, interiorRegion_def,
    hJ.closure_filledHull_sdiff]

/-- For a nonempty simple polygon in `ℝ²`, `interior poly.enclosedRegion =
poly.openEnclosedRegion`. -/
theorem IsSimple.interior_enclosedRegion [NeZero n] {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hS : poly.IsSimple ℝ) : interior poly.enclosedRegion = poly.openEnclosedRegion := by
  let polyC : Polygon ℂ n := poly.map planeToComplexL2
  have hJ : TauCeti.IsJordanCurve (polyC.boundary ℝ) :=
    hS.map_planeToComplexL2.isJordanCurve_boundary
  rw [enclosedRegion_eq_preimage_filledHull, openEnclosedRegion_def]
  change interior (planeToComplexL2.toHomeomorph ⁻¹' TauCeti.filledHull (polyC.boundary ℝ)) =
    planeToComplexL2.toHomeomorph ⁻¹' polyC.interiorRegion
  rw [← planeToComplexL2.toHomeomorph.preimage_interior, hJ.interior_filledHull, interiorRegion_def]

/-- For a nonempty simple polygon in `ℝ²`, `frontier poly.enclosedRegion = poly.boundary ℝ`. -/
theorem IsSimple.frontier_enclosedRegion [NeZero n] {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hS : poly.IsSimple ℝ) : frontier poly.enclosedRegion = poly.boundary ℝ := by
  let polyC : Polygon ℂ n := poly.map planeToComplexL2
  have hJ : TauCeti.IsJordanCurve (polyC.boundary ℝ) :=
    hS.map_planeToComplexL2.isJordanCurve_boundary
  rw [enclosedRegion_eq_preimage_filledHull]
  change frontier (planeToComplexL2.toHomeomorph ⁻¹' TauCeti.filledHull (polyC.boundary ℝ)) =
    poly.boundary ℝ
  rw [← planeToComplexL2.toHomeomorph.preimage_frontier, hJ.frontier_filledHull]
  change planeToComplexL2 ⁻¹' polyC.boundary ℝ = poly.boundary ℝ
  rw [← image_planeToComplexL2_boundary, preimage_image_eq _ planeToComplexL2.injective]

/-- For a strictly positively convex polygon in `ℝ²`, the closed Jordan enclosed region coincides
with the convex hull `poly.hull ℝ`. -/
theorem IsStrictlyPosConvex.enclosedRegion_eq_hull {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    poly.enclosedRegion = poly.hull ℝ := by
  have : NeZero n := ⟨by have := hconv.three_le; omega⟩
  let polyC : Polygon ℂ n := poly.map planeToComplexL2
  have hJ : TauCeti.IsJordanCurve (polyC.boundary ℝ) :=
    hconv.isSimple.map_planeToComplexL2.isJordanCurve_boundary
  have hU_fr : frontier (planeToComplexL2 '' interior (poly.hull ℝ)) = polyC.boundary ℝ := by
    change frontier (planeToComplexL2.toHomeomorph '' interior (poly.hull ℝ)) = polyC.boundary ℝ
    rw [← planeToComplexL2.toHomeomorph.image_frontier]
    change planeToComplexL2 '' frontier (interior (poly.hull ℝ)) = polyC.boundary ℝ
    rw [← image_planeToComplexL2_boundary]; congr 1
    have hcl : closure (interior (poly.hull ℝ)) = poly.hull ℝ :=
      Subset.antisymm (closure_minimal interior_subset poly.isCompact_hull.isClosed)
        ((poly.convex_hull ℝ).closure_interior_eq_closure_of_nonempty_interior
          ⟨_, hconv.centroid_mem_interior_hull⟩ ▸ subset_closure)
    rw [frontier, hcl, interior_interior, ← poly.isCompact_hull.isClosed.frontier_eq,
      hconv.frontier_hull_eq_boundary]
  have hU_eq : planeToComplexL2 '' interior (poly.hull ℝ) = polyC.interiorRegion := by
    have hEq := (hU_fr.symm ▸ hJ).eq_filledHull_sdiff_of_isOpen_of_isBounded
      (planeToComplexL2.toHomeomorph.isOpenMap _ isOpen_interior)
      (planeToComplexL2.lipschitzWith.isBounded_image (poly.isBounded_hull.subset interior_subset))
    rwa [hU_fr, ← interiorRegion_def] at hEq
  have hopen : poly.openEnclosedRegion = interior (poly.hull ℝ) := by
    rw [openEnclosedRegion_def]
    change planeToComplexL2 ⁻¹' polyC.interiorRegion = interior (poly.hull ℝ)
    rw [← hU_eq, preimage_image_eq _ planeToComplexL2.injective]
  rw [enclosedRegion_def, hopen, ← hconv.frontier_hull_eq_boundary,
    ← closure_eq_interior_union_frontier, poly.isCompact_hull.isClosed.closure_eq]

/-- The Lebesgue measure of `poly.enclosedRegion` equals the Lebesgue measure of
`poly.openEnclosedRegion` (since the polygonal boundary has measure zero). -/
theorem measureReal_enclosedRegion_eq_open (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    volume.real poly.enclosedRegion = volume.real poly.openEnclosedRegion := by
  have hmeas : volume poly.enclosedRegion = volume poly.openEnclosedRegion := by
    refine le_antisymm ?_ (measure_mono subset_union_left)
    calc
      volume poly.enclosedRegion
          ≤ volume poly.openEnclosedRegion + volume (poly.boundary ℝ) := measure_union_le _ _
      _ = volume poly.openEnclosedRegion := by rw [poly.volume_boundary_eq_zero, add_zero]
  rw [measureReal_def, hmeas, ← measureReal_def]

/-- **Signed-area / Jordan-enclosed-area identity**: for any nonempty simple polygon in `ℝ²`,
`poly.signedArea stdPlaneOrientation = (jordanSign ...) * volume.real poly.enclosedRegion`. -/
theorem IsSimple.signedArea_eq_jordanSign_mul_measureReal_enclosedRegion [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    poly.signedArea stdPlaneOrientation =
      (TauCeti.Contour.jordanSign (poly.map planeToComplexL2).boundaryParam 0 n : ℝ) *
        volume.real poly.enclosedRegion := by
  let polyC : Polygon ℂ n := poly.map planeToComplexL2
  have hvol_open : volume.real poly.openEnclosedRegion = volume.real polyC.interiorRegion := by
    have hmeas : MeasurableSet polyC.interiorRegion := by
      rw [interiorRegion_def]
      exact (polyC.isCompact_boundary.isClosed.isOpen_filledHull_sdiff).measurableSet
    rw [measureReal_def, measureReal_def, openEnclosedRegion_def,
      measurePreserving_planeToComplexL2.measure_preimage hmeas.nullMeasurableSet]
  rw [poly.measureReal_enclosedRegion_eq_open, hvol_open,
    ← poly.tauCeti_signedArea_boundaryParam_map_planeToComplexL2]
  have hgreen :=
    polyC.isPolygonalOnInterval_boundaryParam.absolutelyContinuousOnInterval
      |>.signedArea_eq_jordanSign_mul_volume_real (Nat.cast_pos.mpr (NeZero.pos n))
        (by simpa using (polyC.periodic_boundaryParam 0).symm)
        hS.map_planeToComplexL2.injOn_boundaryParam
  simpa only [polyC.image_boundaryParam, interiorRegion_def] using hgreen

/-- **Lebesgue area of a simple planar polygon**: for any nonempty simple polygon in
`EuclideanSpace ℝ (Fin 2)`, `volume.real poly.enclosedRegion =
|poly.signedArea stdPlaneOrientation|`. -/
theorem IsSimple.measureReal_enclosedRegion_eq_abs_signedArea [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    volume.real poly.enclosedRegion = |poly.signedArea stdPlaneOrientation| := by
  let polyC : Polygon ℂ n := poly.map planeToComplexL2
  rw [hS.signedArea_eq_jordanSign_mul_measureReal_enclosedRegion, abs_mul,
    abs_of_nonneg measureReal_nonneg]
  have hsign :=
    polyC.isPolygonalOnInterval_boundaryParam.absolutelyContinuousOnInterval
      |>.jordanSign_eq_one_or_neg_one (Nat.cast_pos.mpr (NeZero.pos n))
        (by simpa using (polyC.periodic_boundaryParam 0).symm)
        hS.map_planeToComplexL2.injOn_boundaryParam
  rcases hsign with h | h <;> (rw [h]; norm_num)

/-- Every nonempty simple planar polygon encloses strictly positive planar Lebesgue area. -/
theorem IsSimple.measureReal_enclosedRegion_pos [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    0 < volume.real poly.enclosedRegion := by
  let polyC : Polygon ℂ n := poly.map planeToComplexL2
  have hne : poly.openEnclosedRegion.Nonempty := by
    obtain ⟨z, hz⟩ := hS.map_planeToComplexL2.isJordanCurve_boundary.nonempty_filledHull_sdiff
    exact ⟨planeToComplexL2.symm z, by simpa [openEnclosedRegion_def, interiorRegion_def] using hz⟩
  have hfin : volume poly.openEnclosedRegion ≠ ⊤ := by
    have hbdd : Bornology.IsBounded poly.enclosedRegion := by
      rw [enclosedRegion_eq_preimage_filledHull, show planeToComplexL2 ⁻¹'
          TauCeti.filledHull (polyC.boundary ℝ) =
          planeToComplexL2.symm '' TauCeti.filledHull (polyC.boundary ℝ) by
        ext x; simp only [mem_preimage, mem_image]
        exact ⟨fun hx ↦ ⟨planeToComplexL2 x, hx, planeToComplexL2.symm_apply_apply x⟩,
          fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa using hz⟩]
      exact planeToComplexL2.symm.lipschitzWith.isBounded_image
        (TauCeti.isBounded_filledHull.mpr polyC.isBounded_boundary)
    exact ((hbdd.subset subset_union_left).measure_lt_top).ne
  rw [poly.measureReal_enclosedRegion_eq_open, measureReal_def]
  exact ENNReal.toReal_pos (poly.isOpen_openEnclosedRegion.measure_pos volume hne).ne' hfin

/-- For a positively oriented simple polygon in `ℝ²`, `volume.real poly.enclosedRegion =
poly.signedArea stdPlaneOrientation`. -/
theorem IsSimple.measureReal_enclosedRegion_eq_signedArea_of_isPositivelyOriented [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ)
    (hpos : (poly.map planeToComplexL2).IsPositivelyOriented) :
    volume.real poly.enclosedRegion = poly.signedArea stdPlaneOrientation := by
  have hjs : TauCeti.Contour.jordanSign (poly.map planeToComplexL2).boundaryParam 0 n = 1 :=
    (hS.map_planeToComplexL2.isPositivelyOriented_iff_jordanSign_eq_one).mp hpos
  rw [hS.signedArea_eq_jordanSign_mul_measureReal_enclosedRegion, hjs]; simp

/-- For a positively oriented simple polygon in `ℝ²`, `poly.signedArea stdPlaneOrientation > 0`. -/
theorem IsSimple.signedArea_pos_of_isPositivelyOriented [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ)
    (hpos : (poly.map planeToComplexL2).IsPositivelyOriented) :
    0 < poly.signedArea stdPlaneOrientation := by
  rw [← hS.measureReal_enclosedRegion_eq_signedArea_of_isPositivelyOriented hpos]
  exact hS.measureReal_enclosedRegion_pos

end JordanEnclosedArea

/-! ### Section 4: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

open EuclideanGeometry

/-- Positive collinearity witness: three points on $x + y = 1$ in `Fin 2 → ℚ` are collinear. -/
theorem isPlanarCollinear_witness_rat :
    IsPlanarCollinear (![![(0 : ℚ), 1], ![1, 0], ![2, -1]] : Fin 3 → Fin 2 → ℚ) :=
  ⟨1, 1, -1, Or.inl one_ne_zero, fun i ↦ by fin_cases i <;> norm_num⟩

/-- Negative collinearity witness: `(0, 0), (1, 0), (0, 1)` in `Fin 2 → ℚ` are not collinear. -/
theorem not_isPlanarCollinear_witness_rat :
    ¬ IsPlanarCollinear (![![(0 : ℚ), 0], ![1, 0], ![0, 1]] : Fin 3 → Fin 2 → ℚ) := by
  rw [isPlanarCollinear_iff_homogTriangleDet_eq_zero]
  intro h; have h012 := h 0 1 2; rw [homogTriangleDet_eq_poly] at h012; norm_num at h012

/-- The counterclockwise unit square `unitSquarePolygon` has Jordan enclosed Lebesgue area `1`. -/
theorem measureReal_enclosedRegion_unitSquarePolygon :
    volume.real unitSquarePolygon.enclosedRegion = 1 := by
  rw [isStrictlyPosConvex_unitSquarePolygon.isSimple.measureReal_enclosedRegion_eq_abs_signedArea,
    signedArea_unitSquarePolygon, abs_one]

/-- The non-convex reflex dart `Polygon.dartPolygon` maps under `planeToComplexL2` to a positively
oriented simple polygon in `ℂ`. -/
theorem isPositivelyOriented_map_planeToComplexL2_dartPolygon :
    (dartPolygon.map planeToComplexL2).IsPositivelyOriented := by
  refine (isSimple_dartPolygon.map_planeToComplexL2.isPositivelyOriented_iff_im_div_pos_at_lexMin
    (i := 0) (fun k ↦ by fin_cases k <;> simp)).mpr ?_
  have hrot : finRotate 4 0 = 1 ∧ (finRotate 4).symm 0 = 3 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  simp [inVec_def, outVec_def, hrot, Complex.div_im, Complex.normSq_apply]

/-- The non-convex reflex dart `Polygon.dartPolygon` has Jordan enclosed Lebesgue area `1`,
matching its signed area `1` and strictly smaller than its convex-hull area `2`. -/
theorem measureReal_enclosedRegion_dartPolygon :
    volume.real dartPolygon.enclosedRegion = 1 := by
  rw [isSimple_dartPolygon.measureReal_enclosedRegion_eq_signedArea_of_isPositivelyOriented
      isPositivelyOriented_map_planeToComplexL2_dartPolygon,
    signedArea_dartPolygon]

end Witnesses

end Polygon
