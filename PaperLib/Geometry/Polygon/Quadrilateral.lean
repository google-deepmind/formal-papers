module

public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic

import Mathlib.Geometry.Euclidean.Angle.Sphere

/-!
# Midpoint Polygons, Varignon--Euler Identities, and Bretschneider--Brahmagupta Formulas

Midpoint polygons in affine torsors where `2` is invertible, metric perimeter contraction,
Varignon's parallelogram theorem, Euler's quadrilateral law, and the planar Bretschneider,
Brahmagupta, and Heron area formulas:

* **Midpoint polygons and perimeter contraction**: `Polygon.midpointPolygon` over `[Ring R]
  [Invertible (2 : R)]`, edge-displacement averaging `Polygon.edgeVec_midpointPolygon_eq_add`,
  hull inclusion `Polygon.hull_midpointPolygon_subset_hull`, and seminormed contraction
  `Polygon.perimeter_midpointPolygon_le` (plus iterated contraction).
* **Varignon's parallelogram theorem and Euler's quadrilateral law**: opposite-edge equality,
  bimedian concurrency, diagonal-sum perimeter (`IsEquilateral` iff equidiagonal), shoelace/area
  halving, and `∑ i, ℓ_i ^ 2 = d₀₂ ^ 2 + d₁₃ ^ 2 + 4 * dist (mid p₀ p₂) (mid p₁ p₃) ^ 2`.
* **Bretschneider, Brahmagupta, and Heron formulas**: `Polygon.semiperimeter`, unconditional
  vector and oriented-angle Bretschneider identities, Brahmagupta--Fibonacci defect identity and
  universal upper bound `A ^ 2 ≤ ∏ i, (s - ℓ_i)`, Brahmagupta's cyclic case (with planar
  witnesses `planarRectangleOneTwo` vs `planarRhombus`), and Heron's `3`-gon formula.

## Main declarations

* `Polygon.midpointPolygon`, `Polygon.edgeVec_midpointPolygon`,
  `Polygon.edgeVec_midpointPolygon_eq_add`, `Polygon.hull_midpointPolygon_subset_hull`,
  `Polygon.edgeLength_midpointPolygon`, `Polygon.perimeter_midpointPolygon_le`,
  `Polygon.perimeter_iterate_midpointPolygon_le`.
* `Polygon.midpointPolygon_four_opposite_edges_eq`, `Polygon.midpoint_midpointPolygon_four_eq`,
  `Polygon.perimeter_midpointPolygon_four`, `Polygon.isEquilateral_midpointPolygon_four_iff`,
  `Polygon.two_smul_shoelace_midpointPolygon_four`, `Polygon.shoelace_midpointPolygon_four`,
  `Polygon.two_mul_signedArea_midpointPolygon_four`, `Polygon.signedArea_midpointPolygon_four`.
* `Polygon.sum_edgeLength_sq_four_eq_diag_sq_add_four_mul_dist_midpoint_sq`,
  `Polygon.diag_sq_le_sum_edgeLength_sq_four`, `Polygon.sum_edgeLength_sq_four_eq_diag_sq_iff`.
* `Polygon.semiperimeter`, `Polygon.edgeLength_le_semiperimeter`,
  `Orientation.areaForm_eq_norm_mul_norm_mul_sin_oangle`,
  `Polygon.sixteen_mul_signedArea_four_sq`, `Polygon.signedArea_four_sq_le_prod_semiperimeter_sub`,
  `Polygon.signedArea_four_sq_eq_prod_semiperimeter_sub_iff`,
  `Polygon.signedArea_four_sq_eq_bretschneider_oangle`,
  `Polygon.signedArea_four_sq_eq_bretschneider`, `Polygon.signedArea_four_sq_eq_brahmagupta`,
  `Polygon.signedArea_three_sq_eq_heron`, `Affine.Triangle.volume_sq_eq_heron`.

## References

* Christian Aebi, Grant Cairns, *Following in Yiu's Footsteps but on the Eisenstein Lattice*,
  arXiv:2309.13551 (2023) (source licensed under CC BY 4.0).
-/

public section

open Module
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Polygon

/-! ### Section 1: Midpoint Polygon and Perimeter Contraction -/

section MidpointAffine

variable {R V V' P P' : Type*} {n : ℕ}
variable [Ring R] [Invertible (2 : R)] [AddCommGroup V] [Module R V] [AddTorsor V P]

variable (R) in
/-- The midpoint polygon of `poly : Polygon P n` over a ring `R` in which `2` is invertible, whose
`i`-th vertex is `midpoint R (poly i) (poly (finRotate n i))`. -/
def midpointPolygon (poly : Polygon P n) : Polygon P n :=
  ⟨fun i ↦ midpoint R (poly i) (poly (finRotate n i))⟩

/-- Definitional expansion of `Polygon.midpointPolygon`. -/
theorem midpointPolygon_def (poly : Polygon P n) :
    poly.midpointPolygon R = ⟨fun i ↦ midpoint R (poly i) (poly (finRotate n i))⟩ := by rfl

/-- Evaluation of `Polygon.midpointPolygon` at vertex index `i : Fin n`. -/
@[simp, grind =] theorem midpointPolygon_apply (poly : Polygon P n) (i : Fin n) :
    poly.midpointPolygon R i = midpoint R (poly i) (poly (finRotate n i)) := by rfl

/-- The midpoint polygon of a `0`-gon is the unique `0`-gon. -/
@[simp] theorem midpointPolygon_zero (poly : Polygon P 0) : poly.midpointPolygon R = poly := by
  ext i; exact i.elim0

/-- Cyclic vertex relabelling commutes with forming the midpoint polygon. -/
@[simp, grind =] theorem midpointPolygon_rotate (poly : Polygon P n) :
    poly.rotate.midpointPolygon R = (poly.midpointPolygon R).rotate := by ext i; simp

/-- Vertex evaluation of the midpoint polygon of `poly.reverse`. -/
@[grind =] theorem midpointPolygon_reverse_apply (poly : Polygon P n) (i : Fin n) :
    poly.reverse.midpointPolygon R i = poly.midpointPolygon R (-finRotate n i) := by
  rw [midpointPolygon_apply, midpointPolygon_apply, reverse_apply, reverse_apply,
    Fin.finRotate_neg_finRotate, midpoint_comm]

/-- Forming the midpoint polygon of `poly.reverse` reverses and rotates `poly.midpointPolygon R`. -/
theorem midpointPolygon_reverse (poly : Polygon P n) :
    poly.reverse.midpointPolygon R = (poly.midpointPolygon R).reverse.rotate := by
  ext i; rw [midpointPolygon_reverse_apply, rotate_apply, reverse_apply]

/-- Every `R`-affine map commutes with `Polygon.midpointPolygon R`. -/
@[simp, grind =] theorem midpointPolygon_map [AddCommGroup V'] [Module R V'] [AddTorsor V' P']
    (f : P →ᵃ[R] P') (poly : Polygon P n) :
    (poly.map f).midpointPolygon R = (poly.midpointPolygon R).map f := by
  ext i; simp [f.map_midpoint]

/-- Edge `i` of `poly.midpointPolygon R` is half the two-step chord displacement from `poly i`. -/
theorem edgeVec_midpointPolygon (poly : Polygon P n) (i : Fin n) :
    (poly.midpointPolygon R).edgeVec i =
      (⅟(2 : R)) • (poly (finRotate n (finRotate n i)) -ᵥ poly i) := by
  rw [edgeVec_def, midpointPolygon_apply, midpointPolygon_apply,
    ← vsub_add_vsub_cancel
      (midpoint R (poly (finRotate n i)) (poly (finRotate n (finRotate n i))))
      (poly (finRotate n i))
      (midpoint R (poly i) (poly (finRotate n i))),
    midpoint_vsub_left, right_vsub_midpoint, ← smul_add, vsub_add_vsub_cancel]

/-- The `i`-th directed edge displacement of `poly.midpointPolygon R` is the average of the two
adjacent edge displacements `poly.edgeVec i` and `poly.edgeVec (finRotate n i)`. -/
theorem edgeVec_midpointPolygon_eq_add (poly : Polygon P n) (i : Fin n) :
    (poly.midpointPolygon R).edgeVec i =
      (⅟(2 : R)) • (poly.edgeVec i + poly.edgeVec (finRotate n i)) := by
  rw [edgeVec_midpointPolygon, edgeVec_def, edgeVec_def, add_comm, vsub_add_vsub_cancel]

/-- Twice edge `i` of `poly.midpointPolygon R` is the sum of the two adjacent edge vectors. -/
theorem two_smul_edgeVec_midpointPolygon (poly : Polygon P n) (i : Fin n) :
    (2 : R) • (poly.midpointPolygon R).edgeVec i =
      poly.edgeVec i + poly.edgeVec (finRotate n i) := by
  rw [edgeVec_midpointPolygon_eq_add, ← mul_smul, mul_invOf_self, one_smul]

end MidpointAffine

section MidpointHull

variable {R E : Type*} {n : ℕ}
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup E] [Module R E]

/-- Over a linearly ordered field `R`, every midpoint vertex lies in `poly.hull R`. -/
theorem midpointPolygon_apply_mem_hull (poly : Polygon E n) (i : Fin n) :
    poly.midpointPolygon R i ∈ poly.hull R := by
  rw [midpointPolygon_apply]
  exact (poly.convex_hull R).midpoint_mem (poly.apply_mem_hull R i)
    (poly.apply_mem_hull R (finRotate n i))

/-- Over a linearly ordered field `R`, `(poly.midpointPolygon R).hull R ⊆ poly.hull R`. -/
theorem hull_midpointPolygon_subset_hull (poly : Polygon E n) :
    (poly.midpointPolygon R).hull R ⊆ poly.hull R := by
  rw [hull_def]
  refine convexHull_min ?_ (poly.convex_hull R)
  rintro _ ⟨i, rfl⟩
  exact poly.midpointPolygon_apply_mem_hull i

end MidpointHull

section MidpointMetric

variable {V P : Type*} {n : ℕ}
variable [SeminormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace P] [NormedAddTorsor V P]

/-- In a real seminormed torsor, the `i`-th edge length of `poly.midpointPolygon ℝ` equals half the
distance between `poly i` and `poly (finRotate n (finRotate n i))`. -/
theorem edgeLength_midpointPolygon (poly : Polygon P n) (i : Fin n) :
    (poly.midpointPolygon ℝ).edgeLength i =
      2⁻¹ * dist (poly i) (poly (finRotate n (finRotate n i))) := by
  rw [edgeLength_eq_norm_edgeVec, edgeVec_midpointPolygon, invOf_eq_inv, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), dist_comm, dist_eq_norm_vsub V]

/-- In a real seminormed torsor, each edge length of `poly.midpointPolygon ℝ` is at most the
average of the two adjacent edge lengths of `poly`. -/
theorem edgeLength_midpointPolygon_le (poly : Polygon P n) (i : Fin n) :
    (poly.midpointPolygon ℝ).edgeLength i ≤
      2⁻¹ * (poly.edgeLength i + poly.edgeLength (finRotate n i)) := by
  rw [edgeLength_midpointPolygon, edgeLength_def, edgeLength_def]
  linarith [dist_triangle (poly i) (poly (finRotate n i)) (poly (finRotate n (finRotate n i)))]

/-- **Perimeter contraction of the midpoint polygon**: in any real seminormed torsor, forming the
midpoint polygon does not increase the perimeter. -/
theorem perimeter_midpointPolygon_le (poly : Polygon P n) :
    (poly.midpointPolygon ℝ).perimeter ≤ poly.perimeter := by
  rw [perimeter_def]
  calc
    ∑ i : Fin n, (poly.midpointPolygon ℝ).edgeLength i
      ≤ ∑ i : Fin n, 2⁻¹ * (poly.edgeLength i + poly.edgeLength (finRotate n i)) :=
        Finset.sum_le_sum fun i _ ↦ poly.edgeLength_midpointPolygon_le i
    _ = 2⁻¹ * ((∑ i : Fin n, poly.edgeLength i) +
          ∑ i : Fin n, poly.edgeLength (finRotate n i)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 2⁻¹ * (poly.perimeter + poly.perimeter) := by
        rw [Equiv.sum_comp (finRotate n) poly.edgeLength, perimeter_def]
    _ = poly.perimeter := by ring

/-- Iterating `Polygon.midpointPolygon ℝ` `k` times never increases the perimeter. -/
theorem perimeter_iterate_midpointPolygon_le (k : ℕ) (poly : Polygon P n) :
    ((midpointPolygon ℝ)^[k] poly).perimeter ≤ poly.perimeter := by
  induction k generalizing poly with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (poly.midpointPolygon ℝ)).trans poly.perimeter_midpointPolygon_le

end MidpointMetric

/-! ### Section 2: Varignon's Parallelogram Theorem and Euler's Quadrilateral Law -/

section VarignonAffine

variable {R V P : Type*}
variable [Ring R] [Invertible (2 : R)] [AddCommGroup V] [Module R V] [AddTorsor V P]

/-- First edge of the midpoint quadrilateral: `m₁ -ᵥ m₀ = (⅟2) • (p₂ -ᵥ p₀)`. -/
theorem midpointPolygon_four_vsub_zero_one (poly : Polygon P 4) :
    poly.midpointPolygon R 1 -ᵥ poly.midpointPolygon R 0 =
      (⅟(2 : R)) • (poly 2 -ᵥ poly 0) := by
  simpa only [edgeVec_def, finRotate_apply, Fin.reduceAdd] using
    poly.edgeVec_midpointPolygon (R := R) 0

/-- Opposite edge to `m₁ -ᵥ m₀` in `poly.midpointPolygon R`: `m₂ -ᵥ m₃ = (⅟2) • (p₂ -ᵥ p₀)`. -/
theorem midpointPolygon_four_vsub_three_two (poly : Polygon P 4) :
    poly.midpointPolygon R 2 -ᵥ poly.midpointPolygon R 3 =
      (⅟(2 : R)) • (poly 2 -ᵥ poly 0) := by
  have h := poly.edgeVec_midpointPolygon (R := R) 2
  simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd] at h
  rw [← neg_vsub_eq_vsub_rev, h, ← smul_neg, neg_vsub_eq_vsub_rev]

/-- Reversed fourth edge of `poly.midpointPolygon R`: `m₃ -ᵥ m₀ = (⅟2) • (p₃ -ᵥ p₁)`. -/
theorem midpointPolygon_four_vsub_zero_three (poly : Polygon P 4) :
    poly.midpointPolygon R 3 -ᵥ poly.midpointPolygon R 0 =
      (⅟(2 : R)) • (poly 3 -ᵥ poly 1) := by
  have h := poly.edgeVec_midpointPolygon (R := R) 3
  simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd] at h
  rw [← neg_vsub_eq_vsub_rev, h, ← smul_neg, neg_vsub_eq_vsub_rev]

/-- Second edge of the midpoint quadrilateral: `m₂ -ᵥ m₁ = (⅟2) • (p₃ -ᵥ p₁)`. -/
theorem midpointPolygon_four_vsub_one_two (poly : Polygon P 4) :
    poly.midpointPolygon R 2 -ᵥ poly.midpointPolygon R 1 =
      (⅟(2 : R)) • (poly 3 -ᵥ poly 1) := by
  simpa only [edgeVec_def, finRotate_apply, Fin.reduceAdd] using
    poly.edgeVec_midpointPolygon (R := R) 1

/-- **Varignon's parallelogram theorem (vector form)**: for any quadrilateral `poly : Polygon P 4`,
opposite edge displacements of `poly.midpointPolygon R` are equal. -/
theorem midpointPolygon_four_opposite_edges_eq (poly : Polygon P 4) :
    poly.midpointPolygon R 1 -ᵥ poly.midpointPolygon R 0 =
        poly.midpointPolygon R 2 -ᵥ poly.midpointPolygon R 3 ∧
      poly.midpointPolygon R 3 -ᵥ poly.midpointPolygon R 0 =
        poly.midpointPolygon R 2 -ᵥ poly.midpointPolygon R 1 :=
  ⟨(poly.midpointPolygon_four_vsub_zero_one (R := R)).trans
      (poly.midpointPolygon_four_vsub_three_two (R := R)).symm,
    (poly.midpointPolygon_four_vsub_zero_three (R := R)).trans
      (poly.midpointPolygon_four_vsub_one_two (R := R)).symm⟩

/-- First bimedian midpoint `midpoint R m₀ m₂` equals the midpoint of the diagonal midpoints. -/
theorem midpoint_midpointPolygon_four_zero_two (poly : Polygon P 4) :
    midpoint R (poly.midpointPolygon R 0) (poly.midpointPolygon R 2) =
      midpoint R (midpoint R (poly 0) (poly 2)) (midpoint R (poly 1) (poly 3)) := by
  simp only [midpointPolygon_apply, finRotate_apply, Fin.reduceAdd]
  apply vsub_left_cancel (p := poly 0)
  simp only [midpoint_vsub, smul_add]
  abel

/-- Second bimedian midpoint `midpoint R m₁ m₃` equals the midpoint of the diagonal midpoints. -/
theorem midpoint_midpointPolygon_four_one_three (poly : Polygon P 4) :
    midpoint R (poly.midpointPolygon R 1) (poly.midpointPolygon R 3) =
      midpoint R (midpoint R (poly 0) (poly 2)) (midpoint R (poly 1) (poly 3)) := by
  simp only [midpointPolygon_apply, finRotate_apply, Fin.reduceAdd]
  apply vsub_left_cancel (p := poly 0)
  simp only [midpoint_vsub, smul_add]
  abel

/-- **Varignon bimedian concurrency**: diagonals of `poly.midpointPolygon R` bisect cleanly. -/
theorem midpoint_midpointPolygon_four_eq (poly : Polygon P 4) :
    midpoint R (poly.midpointPolygon R 0) (poly.midpointPolygon R 2) =
      midpoint R (poly.midpointPolygon R 1) (poly.midpointPolygon R 3) :=
  (poly.midpoint_midpointPolygon_four_zero_two (R := R)).trans
    (poly.midpoint_midpointPolygon_four_one_three (R := R)).symm

end VarignonAffine

section VarignonMetric

variable {V P : Type*}
variable [SeminormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace P] [NormedAddTorsor V P]

/-- **Varignon perimeter formula**: the perimeter of the midpoint quadrilateral of any `4`-gon in a
real seminormed torsor equals the sum of its two diagonal lengths. -/
theorem perimeter_midpointPolygon_four (poly : Polygon P 4) :
    (poly.midpointPolygon ℝ).perimeter = dist (poly 0) (poly 2) + dist (poly 1) (poly 3) := by
  rw [perimeter_def, Fin.sum_univ_four]
  simp only [edgeLength_midpointPolygon, finRotate_apply, Fin.reduceAdd,
    dist_comm (poly 2) (poly 0), dist_comm (poly 3) (poly 1)]
  ring

/-- The Varignon midpoint quadrilateral of a `4`-gon in a real seminormed torsor is equilateral (a
rhombus) if and only if the two diagonals of `poly` have equal length. -/
theorem isEquilateral_midpointPolygon_four_iff (poly : Polygon P 4) :
    (poly.midpointPolygon ℝ).IsEquilateral ↔ dist (poly 0) (poly 2) = dist (poly 1) (poly 3) := by
  have he0 : (poly.midpointPolygon ℝ).edgeLength 0 = 2⁻¹ * dist (poly 0) (poly 2) :=
    poly.edgeLength_midpointPolygon 0
  have he1 : (poly.midpointPolygon ℝ).edgeLength 1 = 2⁻¹ * dist (poly 1) (poly 3) :=
    poly.edgeLength_midpointPolygon 1
  have he2 : (poly.midpointPolygon ℝ).edgeLength 2 = 2⁻¹ * dist (poly 0) (poly 2) := by
    simpa only [finRotate_apply, Fin.reduceAdd, dist_comm] using
      poly.edgeLength_midpointPolygon 2
  have he3 : (poly.midpointPolygon ℝ).edgeLength 3 = 2⁻¹ * dist (poly 1) (poly 3) := by
    simpa only [finRotate_apply, Fin.reduceAdd, dist_comm] using
      poly.edgeLength_midpointPolygon 3
  rw [isEquilateral_iff]
  refine ⟨fun h ↦ by linarith [h 0 1], fun h i j ↦ ?_⟩
  have hi : (poly.midpointPolygon ℝ).edgeLength i = 2⁻¹ * dist (poly 0) (poly 2) := by
    fin_cases i <;> simp [he0, he1, he2, he3, h.symm]
  have hj : (poly.midpointPolygon ℝ).edgeLength j = 2⁻¹ * dist (poly 0) (poly 2) := by
    fin_cases j <;> simp [he0, he1, he2, he3, h.symm]
  exact hi.trans hj.symm

end VarignonMetric

section VarignonShoelace

variable {R V M P : Type*}
variable [CommRing R] [Invertible (2 : R)] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M] [AddTorsor V P]

/-- **Varignon shoelace theorem**: for any `4`-gon `poly` over a commutative ring `R` with `2`
invertible and any alternating bilinear map `ω`, twice the shoelace sum of `poly.midpointPolygon R`
equals the shoelace sum of `poly`. -/
theorem two_smul_shoelace_midpointPolygon_four {ω : V →ₗ[R] V →ₗ[R] M}
    (hω : ∀ v, ω v v = 0) (poly : Polygon P 4) :
    (2 : R) • (poly.midpointPolygon R).shoelace ω = poly.shoelace ω := by
  rw [(poly.midpointPolygon R).shoelace_four_eq_diag hω, poly.shoelace_four_eq_diag hω]
  set u : V := poly 2 -ᵥ poly 0; set v : V := poly 3 -ᵥ poly 1
  have hv : v = (poly 3 -ᵥ poly 0) - (poly 1 -ᵥ poly 0) :=
    (vsub_sub_vsub_cancel_right _ _ _).symm
  have hm02 : poly.midpointPolygon R 2 -ᵥ poly.midpointPolygon R 0 = (⅟(2 : R)) • (u + v) := by
    simp only [midpointPolygon_apply, finRotate_apply, Fin.reduceAdd]
    rw [← vsub_sub_vsub_cancel_right _ _ (poly 0), midpoint_vsub, midpoint_vsub]
    simp only [vsub_self, smul_zero, zero_add]
    rw [← smul_add, ← smul_sub, hv]
    exact congrArg ((⅟(2 : R)) • ·) (by abel)
  have hm13 : poly.midpointPolygon R 3 -ᵥ poly.midpointPolygon R 1 = (⅟(2 : R)) • (v - u) := by
    simp only [midpointPolygon_apply, finRotate_apply, Fin.reduceAdd]
    rw [← vsub_sub_vsub_cancel_right _ _ (poly 0), midpoint_vsub, midpoint_vsub]
    simp only [vsub_self, smul_zero, add_zero]
    rw [← smul_add, ← smul_sub, hv]
    exact congrArg ((⅟(2 : R)) • ·) (by abel)
  rw [hm02, hm13, map_smul, map_smul, LinearMap.smul_apply, ← mul_smul, mul_invOf_self, one_smul,
    map_add, LinearMap.add_apply, map_sub, map_sub, hω u, hω v, sub_zero, zero_sub,
    ← LinearMap.IsAlt.neg hω u v, neg_neg, ← two_smul R (ω u v), ← mul_smul, invOf_mul_self,
    one_smul]

/-- Explicit diagonal formula for the shoelace sum of `poly.midpointPolygon R`. -/
theorem shoelace_midpointPolygon_four {ω : V →ₗ[R] V →ₗ[R] M}
    (hω : ∀ v, ω v v = 0) (poly : Polygon P 4) :
    (poly.midpointPolygon R).shoelace ω =
      (⅟(2 : R)) • ω (poly 2 -ᵥ poly 0) (poly 3 -ᵥ poly 1) := by
  rw [← poly.shoelace_four_eq_diag hω, ← poly.two_smul_shoelace_midpointPolygon_four hω,
    ← mul_smul, invOf_mul_self, one_smul]

end VarignonShoelace

section VarignonSignedArea

variable {E P : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [AddTorsor E P]

/-- **Varignon signed-area theorem**: in an oriented Euclidean plane, twice the signed area of the
midpoint quadrilateral equals the signed area of the original quadrilateral. -/
theorem two_mul_signedArea_midpointPolygon_four (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P 4) :
    2 * (poly.midpointPolygon ℝ).signedArea o = poly.signedArea o := by
  rw [signedArea_def, signedArea_def, ← mul_assoc, mul_comm (2 : ℝ) 2⁻¹, mul_assoc,
    ← smul_eq_mul (2 : ℝ), poly.two_smul_shoelace_midpointPolygon_four o.areaForm_apply_self]

/-- The signed area of the Varignon midpoint quadrilateral equals half the signed area of `poly`. -/
@[simp, grind =] theorem signedArea_midpointPolygon_four (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P 4) :
    (poly.midpointPolygon ℝ).signedArea o = 2⁻¹ * poly.signedArea o := by
  linarith [poly.two_mul_signedArea_midpointPolygon_four o]

end VarignonSignedArea

section EulerQuadrilateralLaw

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- **Euler's quadrilateral law**: in any Euclidean affine space over a real inner product space,
the sum of the squares of the four side lengths of a `4`-gon equals the sum of the squares of its
two diagonal lengths plus four times the squared distance between the diagonal midpoints. -/
theorem sum_edgeLength_sq_four_eq_diag_sq_add_four_mul_dist_midpoint_sq (poly : Polygon P 4) :
    (∑ i : Fin 4, poly.edgeLength i ^ 2) =
      dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 +
        4 * dist (midpoint ℝ (poly 0) (poly 2)) (midpoint ℝ (poly 1) (poly 3)) ^ 2 := by
  rw [Fin.sum_univ_four]
  simp only [edgeLength_def, finRotate_apply, Fin.reduceAdd]
  set u : V := poly 1 -ᵥ poly 0; set v : V := poly 2 -ᵥ poly 0; set w : V := poly 3 -ᵥ poly 0
  have hd01 : dist (poly 0) (poly 1) = ‖u‖ := by rw [dist_comm, dist_eq_norm_vsub V]
  have hd12 : dist (poly 1) (poly 2) = ‖v - u‖ := by
    rw [dist_comm, dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right (poly 2) (poly 1) (poly 0)]
  have hd23 : dist (poly 2) (poly 3) = ‖w - v‖ := by
    rw [dist_comm, dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right (poly 3) (poly 2) (poly 0)]
  have hd30 : dist (poly 3) (poly 0) = ‖w‖ := dist_eq_norm_vsub V _ _
  have hd02 : dist (poly 0) (poly 2) = ‖v‖ := by rw [dist_comm, dist_eq_norm_vsub V]
  have hd13 : dist (poly 1) (poly 3) = ‖w - u‖ := by
    rw [dist_comm, dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right (poly 3) (poly 1) (poly 0)]
  have hdmid : 4 * dist (midpoint ℝ (poly 0) (poly 2)) (midpoint ℝ (poly 1) (poly 3)) ^ 2 =
      ‖u + w - v‖ ^ 2 := by
    have hm : midpoint ℝ (poly 1) (poly 3) -ᵥ midpoint ℝ (poly 0) (poly 2) =
        (2⁻¹ : ℝ) • (u + w - v) := by
      rw [← vsub_sub_vsub_cancel_right _ _ (poly 0), midpoint_vsub, midpoint_vsub]
      simp only [vsub_self, smul_zero, zero_add, invOf_eq_inv]
      rw [← smul_add, ← smul_sub]
    rw [dist_comm, dist_eq_norm_vsub V, hm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]; ring
  rw [hd01, hd12, hd23, hd30, hd02, hd13, hdmid]
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_comm v u, real_inner_comm w u, real_inner_comm w v]
  ring

include V in
/-- In a Euclidean affine space, squared diagonal lengths sum to at most squared side lengths. -/
theorem diag_sq_le_sum_edgeLength_sq_four (poly : Polygon P 4) :
    dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 ≤
      ∑ i : Fin 4, poly.edgeLength i ^ 2 := by
  rw [sum_edgeLength_sq_four_eq_diag_sq_add_four_mul_dist_midpoint_sq (V := V) poly]
  linarith [sq_nonneg (dist (midpoint ℝ (poly 0) (poly 2)) (midpoint ℝ (poly 1) (poly 3)))]

/-- **Parallelogram law characterization**: in a Euclidean affine space, the sum of squared side
lengths of a `4`-gon equals the sum of squared diagonal lengths if and only if its diagonals have
the same midpoint. -/
theorem sum_edgeLength_sq_four_eq_diag_sq_iff (poly : Polygon P 4) :
    (∑ i : Fin 4, poly.edgeLength i ^ 2) =
        dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 ↔
      midpoint ℝ (poly 0) (poly 2) = midpoint ℝ (poly 1) (poly 3) := by
  rw [sum_edgeLength_sq_four_eq_diag_sq_add_four_mul_dist_midpoint_sq (V := V) poly,
    add_eq_left, mul_eq_zero, or_iff_right (by norm_num), sq_eq_zero_iff, dist_eq_zero]

end EulerQuadrilateralLaw

/-! ### Section 3: Semiperimeter, Bretschneider's Formula, Brahmagupta's Formula, and Heron's Law -/

section Semiperimeter

variable {P P' : Type*} {n : ℕ} [PseudoMetricSpace P]

/-- Half the metric perimeter `2⁻¹ * poly.perimeter` of a polygon `poly : Polygon P n`. -/
noncomputable def semiperimeter (poly : Polygon P n) : ℝ := 2⁻¹ * poly.perimeter

/-- Definitional unfolding of `Polygon.semiperimeter`. -/
theorem semiperimeter_def (poly : Polygon P n) :
    poly.semiperimeter = 2⁻¹ * poly.perimeter := by rfl

/-- Twice the semiperimeter of `poly` equals `poly.perimeter`. -/
@[simp, grind =] theorem two_mul_semiperimeter (poly : Polygon P n) :
    2 * poly.semiperimeter = poly.perimeter := by rw [semiperimeter_def]; ring

/-- The semiperimeter of any polygon is nonnegative. -/
theorem semiperimeter_nonneg (poly : Polygon P n) : 0 ≤ poly.semiperimeter :=
  mul_nonneg (by positivity) poly.perimeter_nonneg

/-- A `0`-gon has semiperimeter `0`. -/
@[simp] theorem semiperimeter_zero (poly : Polygon P 0) : poly.semiperimeter = 0 := by
  simp [semiperimeter_def]

/-- Cyclic vertex relabelling preserves `Polygon.semiperimeter`. -/
@[simp, grind =] theorem semiperimeter_rotate (poly : Polygon P n) :
    poly.rotate.semiperimeter = poly.semiperimeter := by simp [semiperimeter_def]

/-- Reversing vertex cyclic order preserves `Polygon.semiperimeter`. -/
@[simp, grind =] theorem semiperimeter_reverse (poly : Polygon P n) :
    poly.reverse.semiperimeter = poly.semiperimeter := by simp [semiperimeter_def]

/-- Isometric images preserve `Polygon.semiperimeter`. -/
@[simp] theorem semiperimeter_map_isometry [PseudoMetricSpace P'] {f : P → P'} (hf : Isometry f)
    (poly : Polygon P n) :
    (poly.map f).semiperimeter = poly.semiperimeter := by simp [semiperimeter_def, hf]

/-- Every single edge length of a polygon is at most its semiperimeter. -/
theorem edgeLength_le_semiperimeter (poly : Polygon P n) (i : Fin n) :
    poly.edgeLength i ≤ poly.semiperimeter := by
  linarith [poly.two_mul_edgeLength_le_perimeter i, poly.two_mul_semiperimeter]

/-- The semiperimeter excess `poly.semiperimeter - poly.edgeLength i` is nonnegative. -/
theorem sub_edgeLength_nonneg (poly : Polygon P n) (i : Fin n) :
    0 ≤ poly.semiperimeter - poly.edgeLength i :=
  sub_nonneg.mpr (poly.edgeLength_le_semiperimeter i)

end Semiperimeter

end Polygon

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- Exact signed sine formula `o.areaForm x y = ‖x‖ * ‖y‖ * (o.oangle x y).sin` holding
unconditionally for all vectors `x y : E` (including `0`). -/
theorem areaForm_eq_norm_mul_norm_mul_sin_oangle (o : Orientation ℝ E (Fin 2)) (x y : E) :
    o.areaForm x y = ‖x‖ * ‖y‖ * (o.oangle x y).sin := by
  by_cases hx : x = 0; · simp [hx]
  by_cases hy : y = 0; · simp [hy]
  rw [Orientation.oangle, Real.Angle.sin_coe, Complex.sin_arg, o.norm_kahler]
  simp only [Orientation.kahler_apply_apply, Complex.real_smul, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.ofReal_re, Complex.I_im]
  simp [field]

end Orientation

namespace Polygon

section Bretschneider

variable {E P : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- **Vector Bretschneider identity**: unconditionally for every `4`-gon `poly : Polygon P 4` in an
oriented Euclidean plane `(P, E, o)`,
`16 * A ^ 2 = 16 * ∏ i, (s - ℓ_i) - 8 * (∏ i, ℓ_i + ⟪e₀, e₁⟫⟪e₂, e₃⟫ - ω(e₀, e₁)ω(e₂, e₃))`. -/
theorem sixteen_mul_signedArea_four_sq (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    16 * poly.signedArea o ^ 2 =
      16 * (∏ i : Fin 4, (poly.semiperimeter - poly.edgeLength i)) -
        8 * ((∏ i : Fin 4, poly.edgeLength i) +
          ⟪poly.edgeVec 0, poly.edgeVec 1⟫ * ⟪poly.edgeVec 2, poly.edgeVec 3⟫ -
          o.areaForm (poly.edgeVec 0) (poly.edgeVec 1) *
            o.areaForm (poly.edgeVec 2) (poly.edgeVec 3)) := by
  set a := poly.edgeVec 0; set b := poly.edgeVec 1
  set c := poly.edgeVec 2; set d := poly.edgeVec 3
  set α := poly.edgeLength 0; set β := poly.edgeLength 1
  set γ := poly.edgeLength 2; set δ := poly.edgeLength 3
  have ha : α = ‖a‖ := poly.edgeLength_eq_norm_edgeVec 0
  have hb : β = ‖b‖ := poly.edgeLength_eq_norm_edgeVec 1
  have hc : γ = ‖c‖ := poly.edgeLength_eq_norm_edgeVec 2
  have hd : δ = ‖d‖ := poly.edgeLength_eq_norm_edgeVec 3
  have hsum : a + b = -(c + d) := by
    have h0 := poly.sum_edgeVec
    rw [Fin.sum_univ_four] at h0
    exact eq_neg_of_add_eq_zero_left (by simpa only [a, b, c, d, add_assoc] using h0)
  have hcos : α ^ 2 + β ^ 2 - γ ^ 2 - δ ^ 2 = 2 * (⟪c, d⟫ - ⟪a, b⟫) := by
    have hnsq : ‖a + b‖ ^ 2 = ‖c + d‖ ^ 2 := by rw [hsum, norm_neg]
    rw [norm_add_sq_real, norm_add_sq_real, ← ha, ← hb, ← hc, ← hd] at hnsq
    linarith
  have harea : 2 * poly.signedArea o = o.areaForm a b + o.areaForm c d := by
    rw [poly.signedArea_four_eq_adj o]
    change 2 * (2⁻¹ * (o.areaForm a b + o.areaForm c d)) = _; ring
  have hlag1 : ⟪a, b⟫ ^ 2 + o.areaForm a b ^ 2 = α ^ 2 * β ^ 2 := by
    rw [ha, hb]; exact o.inner_sq_add_areaForm_sq a b
  have hlag2 : ⟪c, d⟫ ^ 2 + o.areaForm c d ^ 2 = γ ^ 2 * δ ^ 2 := by
    rw [hc, hd]; exact o.inner_sq_add_areaForm_sq c d
  have hs : poly.semiperimeter = 2⁻¹ * (α + β + γ + δ) := by
    rw [semiperimeter_def, perimeter_def, Fin.sum_univ_four]
  rw [Fin.prod_univ_four, Fin.prod_univ_four, hs]
  linear_combination 4 * (2 * poly.signedArea o + o.areaForm a b + o.areaForm c d) * harea +
    4 * hlag1 + 4 * hlag2 +
    (α ^ 2 + β ^ 2 - γ ^ 2 - δ ^ 2 + 2 * (⟪c, d⟫ - ⟪a, b⟫)) * hcos

/-- **Brahmagupta--Fibonacci sum-of-squares identity** for the bilinear edge pairings of a `4`-gon
in an oriented Euclidean plane. -/
theorem bretschneider_defect_sq_add_sq (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    (⟪poly.edgeVec 0, poly.edgeVec 1⟫ * ⟪poly.edgeVec 2, poly.edgeVec 3⟫ -
        o.areaForm (poly.edgeVec 0) (poly.edgeVec 1) *
          o.areaForm (poly.edgeVec 2) (poly.edgeVec 3)) ^ 2 +
      (⟪poly.edgeVec 0, poly.edgeVec 1⟫ * o.areaForm (poly.edgeVec 2) (poly.edgeVec 3) +
        o.areaForm (poly.edgeVec 0) (poly.edgeVec 1) *
          ⟪poly.edgeVec 2, poly.edgeVec 3⟫) ^ 2 =
      (∏ i : Fin 4, poly.edgeLength i) ^ 2 := by
  have hlag1 : ⟪poly.edgeVec 0, poly.edgeVec 1⟫ ^ 2 +
      o.areaForm (poly.edgeVec 0) (poly.edgeVec 1) ^ 2 =
      poly.edgeLength 0 ^ 2 * poly.edgeLength 1 ^ 2 := by
    rw [poly.edgeLength_eq_norm_edgeVec 0, poly.edgeLength_eq_norm_edgeVec 1]
    exact o.inner_sq_add_areaForm_sq _ _
  have hlag2 : ⟪poly.edgeVec 2, poly.edgeVec 3⟫ ^ 2 +
      o.areaForm (poly.edgeVec 2) (poly.edgeVec 3) ^ 2 =
      poly.edgeLength 2 ^ 2 * poly.edgeLength 3 ^ 2 := by
    rw [poly.edgeLength_eq_norm_edgeVec 2, poly.edgeLength_eq_norm_edgeVec 3]
    exact o.inner_sq_add_areaForm_sq _ _
  rw [Fin.prod_univ_four]
  linear_combination
    (⟪poly.edgeVec 2, poly.edgeVec 3⟫ ^ 2 +
        o.areaForm (poly.edgeVec 2) (poly.edgeVec 3) ^ 2) * hlag1 +
      poly.edgeLength 0 ^ 2 * poly.edgeLength 1 ^ 2 * hlag2

/-- Nonnegativity of the Bretschneider defect term for every planar quadrilateral. -/
theorem bretschneider_defect_nonneg (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    0 ≤ (∏ i : Fin 4, poly.edgeLength i) +
      ⟪poly.edgeVec 0, poly.edgeVec 1⟫ * ⟪poly.edgeVec 2, poly.edgeVec 3⟫ -
      o.areaForm (poly.edgeVec 0) (poly.edgeVec 1) *
        o.areaForm (poly.edgeVec 2) (poly.edgeVec 3) := by
  set X := ⟪poly.edgeVec 0, poly.edgeVec 1⟫ * ⟪poly.edgeVec 2, poly.edgeVec 3⟫ -
    o.areaForm (poly.edgeVec 0) (poly.edgeVec 1) * o.areaForm (poly.edgeVec 2) (poly.edgeVec 3)
  set P4 := ∏ i : Fin 4, poly.edgeLength i
  have hP4 : 0 ≤ P4 := Finset.prod_nonneg fun i _ ↦ poly.edgeLength_nonneg i
  have hsq : X ^ 2 ≤ P4 ^ 2 := by
    linarith [poly.bretschneider_defect_sq_add_sq o,
      sq_nonneg (⟪poly.edgeVec 0, poly.edgeVec 1⟫ * o.areaForm (poly.edgeVec 2) (poly.edgeVec 3) +
        o.areaForm (poly.edgeVec 0) (poly.edgeVec 1) * ⟪poly.edgeVec 2, poly.edgeVec 3⟫)]
  have habs : |X| ≤ P4 := by
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hP4] at hsqrt
  linarith [(abs_le.mp habs).1]

/-- **Universal Brahmagupta upper bound**: `poly.signedArea o ^ 2 ≤ ∏ i, (s - ℓ_i)` on `4`-gons. -/
theorem signedArea_four_sq_le_prod_semiperimeter_sub (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P 4) :
    poly.signedArea o ^ 2 ≤ ∏ i : Fin 4, (poly.semiperimeter - poly.edgeLength i) := by
  linarith [poly.sixteen_mul_signedArea_four_sq o, poly.bretschneider_defect_nonneg o]

/-- Equality holds in Brahmagupta's upper bound iff the Bretschneider defect vanishes. -/
theorem signedArea_four_sq_eq_prod_semiperimeter_sub_iff (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P 4) :
    poly.signedArea o ^ 2 = (∏ i : Fin 4, (poly.semiperimeter - poly.edgeLength i)) ↔
      (∏ i : Fin 4, poly.edgeLength i) +
        ⟪poly.edgeVec 0, poly.edgeVec 1⟫ * ⟪poly.edgeVec 2, poly.edgeVec 3⟫ -
        o.areaForm (poly.edgeVec 0) (poly.edgeVec 1) *
          o.areaForm (poly.edgeVec 2) (poly.edgeVec 3) = 0 := by
  have h16 := poly.sixteen_mul_signedArea_four_sq o
  constructor <;> intro h <;> linarith

/-- **Parameterized angular Bretschneider's formula**: if `θ₁, θ₃ : ℝ` are real representatives of
the oriented interior angles at `poly 1` and `poly 3` satisfying the cosine and sine pairing laws,
then `poly.signedArea o ^ 2 = ∏ i, (s - ℓ_i) - (∏ i, ℓ_i) * cos ((θ₁ + θ₃) / 2) ^ 2`. -/
theorem signedArea_four_sq_eq_bretschneider (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4)
    {θ₁ θ₃ : ℝ}
    (hi01 : ⟪poly.edgeVec 0, poly.edgeVec 1⟫ =
      -poly.edgeLength 0 * poly.edgeLength 1 * Real.cos θ₁)
    (ha01 : o.areaForm (poly.edgeVec 0) (poly.edgeVec 1) =
      poly.edgeLength 0 * poly.edgeLength 1 * Real.sin θ₁)
    (hi23 : ⟪poly.edgeVec 2, poly.edgeVec 3⟫ =
      -poly.edgeLength 2 * poly.edgeLength 3 * Real.cos θ₃)
    (ha23 : o.areaForm (poly.edgeVec 2) (poly.edgeVec 3) =
      poly.edgeLength 2 * poly.edgeLength 3 * Real.sin θ₃) :
    poly.signedArea o ^ 2 =
      (∏ i : Fin 4, (poly.semiperimeter - poly.edgeLength i)) -
        (∏ i : Fin 4, poly.edgeLength i) * Real.cos ((θ₁ + θ₃) / 2) ^ 2 := by
  have htrig : 1 + Real.cos θ₁ * Real.cos θ₃ - Real.sin θ₁ * Real.sin θ₃ =
      2 * Real.cos ((θ₁ + θ₃) / 2) ^ 2 := by
    rw [add_sub_assoc, ← Real.cos_add, Real.cos_sq]; ring_nf
  have hdef : (∏ i : Fin 4, poly.edgeLength i) +
      ⟪poly.edgeVec 0, poly.edgeVec 1⟫ * ⟪poly.edgeVec 2, poly.edgeVec 3⟫ -
      o.areaForm (poly.edgeVec 0) (poly.edgeVec 1) *
        o.areaForm (poly.edgeVec 2) (poly.edgeVec 3) =
      2 * (∏ i : Fin 4, poly.edgeLength i) * Real.cos ((θ₁ + θ₃) / 2) ^ 2 := by
    rw [Fin.prod_univ_four, hi01, hi23, ha01, ha23]
    calc
      poly.edgeLength 0 * poly.edgeLength 1 * poly.edgeLength 2 * poly.edgeLength 3 +
          (-poly.edgeLength 0 * poly.edgeLength 1 * Real.cos θ₁) *
            (-poly.edgeLength 2 * poly.edgeLength 3 * Real.cos θ₃) -
          poly.edgeLength 0 * poly.edgeLength 1 * Real.sin θ₁ *
            (poly.edgeLength 2 * poly.edgeLength 3 * Real.sin θ₃)
        = (poly.edgeLength 0 * poly.edgeLength 1 * poly.edgeLength 2 * poly.edgeLength 3) *
            (1 + Real.cos θ₁ * Real.cos θ₃ - Real.sin θ₁ * Real.sin θ₃) := by ring
      _ = 2 * (poly.edgeLength 0 * poly.edgeLength 1 * poly.edgeLength 2 * poly.edgeLength 3) *
            Real.cos ((θ₁ + θ₃) / 2) ^ 2 := by rw [htrig]; ring
  linarith [poly.sixteen_mul_signedArea_four_sq o]

private lemma inner_and_areaForm_neg_oangle (o : Orientation ℝ E (Fin 2)) (x y : E) :
    ⟪-x, y⟫ = -‖x‖ * ‖y‖ * Real.cos (o.oangle y x).toReal ∧
      o.areaForm (-x) y = ‖x‖ * ‖y‖ * Real.sin (o.oangle y x).toReal := by
  have hc : (o.oangle y x).cos = Real.cos (o.oangle y x).toReal := by
    conv_lhs => rw [← (o.oangle y x).coe_toReal, Real.Angle.cos_coe]
  have hs : (o.oangle y x).sin = Real.sin (o.oangle y x).toReal := by
    conv_lhs => rw [← (o.oangle y x).coe_toReal, Real.Angle.sin_coe]
  refine ⟨?_, ?_⟩
  · rw [inner_neg_left, real_inner_comm, o.inner_eq_norm_mul_norm_mul_cos_oangle, hc]; ring
  · rw [map_neg, LinearMap.neg_apply, o.areaForm_swap, neg_neg,
      o.areaForm_eq_norm_mul_norm_mul_sin_oangle, hs]; ring

/-- **Unconditional oriented-angle Bretschneider's formula**: for every `4`-gon `poly : Polygon P 4`
in an oriented Euclidean plane `(P, E, o)` (without nondegeneracy hypotheses),
`poly.signedArea o ^ 2 = ∏ i, (s - ℓ_i) - (∏ i, ℓ_i) * cos (((θ₁ + θ₃) / 2)) ^ 2` where `θ₁` and
`θ₃` are the oriented interior angles `o.oangle (poly 2 -ᵥ poly 1) (poly 0 -ᵥ poly 1)` and
`o.oangle (poly 0 -ᵥ poly 3) (poly 2 -ᵥ poly 3)`. -/
theorem signedArea_four_sq_eq_bretschneider_oangle (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P 4) :
    poly.signedArea o ^ 2 =
      (∏ i : Fin 4, (poly.semiperimeter - poly.edgeLength i)) -
        (∏ i : Fin 4, poly.edgeLength i) *
          Real.cos (((o.oangle (poly 2 -ᵥ poly 1) (poly 0 -ᵥ poly 1)).toReal +
            (o.oangle (poly 0 -ᵥ poly 3) (poly 2 -ᵥ poly 3)).toReal) / 2) ^ 2 := by
  have he0 : poly.edgeVec 0 = -(poly 0 -ᵥ poly 1) :=
    (poly.edgeVec_def 0).trans (neg_vsub_eq_vsub_rev _ _).symm
  have he1 : poly.edgeVec 1 = poly 2 -ᵥ poly 1 := poly.edgeVec_def 1
  have he2 : poly.edgeVec 2 = -(poly 2 -ᵥ poly 3) :=
    (poly.edgeVec_def 2).trans (neg_vsub_eq_vsub_rev _ _).symm
  have he3 : poly.edgeVec 3 = poly 0 -ᵥ poly 3 := poly.edgeVec_def 3
  have hl0 : poly.edgeLength 0 = ‖poly 0 -ᵥ poly 1‖ := by
    rw [poly.edgeLength_eq_norm_edgeVec 0, he0, norm_neg]
  have hl1 : poly.edgeLength 1 = ‖poly 2 -ᵥ poly 1‖ := poly.edgeLength_eq_norm_edgeVec 1
  have hl2 : poly.edgeLength 2 = ‖poly 2 -ᵥ poly 3‖ := by
    rw [poly.edgeLength_eq_norm_edgeVec 2, he2, norm_neg]
  have hl3 : poly.edgeLength 3 = ‖poly 0 -ᵥ poly 3‖ := poly.edgeLength_eq_norm_edgeVec 3
  obtain ⟨hi1, ha1⟩ := inner_and_areaForm_neg_oangle o (poly 0 -ᵥ poly 1) (poly 2 -ᵥ poly 1)
  obtain ⟨hi3, ha3⟩ := inner_and_areaForm_neg_oangle o (poly 2 -ᵥ poly 3) (poly 0 -ᵥ poly 3)
  exact poly.signedArea_four_sq_eq_bretschneider o
    (by rw [he0, he1, hl0, hl1, hi1]) (by rw [he0, he1, hl0, hl1, ha1])
    (by rw [he2, he3, hl2, hl3, hi3]) (by rw [he2, he3, hl2, hl3, ha3])

/-- **Brahmagupta's formula**: when oriented interior angles `θ₁, θ₃ : ℝ` at opposite vertices of a
planar quadrilateral satisfy `θ₁ + θ₃ = π`, its squared signed area equals
`∏ i : Fin 4, (poly.semiperimeter - poly.edgeLength i)`. -/
theorem signedArea_four_sq_eq_brahmagupta (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4)
    {θ₁ θ₃ : ℝ}
    (hi01 : ⟪poly.edgeVec 0, poly.edgeVec 1⟫ =
      -poly.edgeLength 0 * poly.edgeLength 1 * Real.cos θ₁)
    (ha01 : o.areaForm (poly.edgeVec 0) (poly.edgeVec 1) =
      poly.edgeLength 0 * poly.edgeLength 1 * Real.sin θ₁)
    (hi23 : ⟪poly.edgeVec 2, poly.edgeVec 3⟫ =
      -poly.edgeLength 2 * poly.edgeLength 3 * Real.cos θ₃)
    (ha23 : o.areaForm (poly.edgeVec 2) (poly.edgeVec 3) =
      poly.edgeLength 2 * poly.edgeLength 3 * Real.sin θ₃)
    (hsum : θ₁ + θ₃ = π) :
    poly.signedArea o ^ 2 = ∏ i : Fin 4, (poly.semiperimeter - poly.edgeLength i) := by
  rw [poly.signedArea_four_sq_eq_bretschneider o hi01 ha01 hi23 ha23, hsum, Real.cos_pi_div_two]
  ring

/-- In any cospherical planar `4`-gon with nondegenerate edges, twice the sum of the oriented
interior angles at opposite vertices `1` and `3` vanishes in `Real.Angle` (hence the angle sum is
`π` in the convex cyclic case or `0` in the self-crossing inscribed case). -/
theorem IsCospherical.two_zsmul_oangle_add_oangle_eq_zero (o : Orientation ℝ E (Fin 2))
    {poly : Polygon P 4} (hc : poly.IsCospherical) (he : poly.HasNondegenerateEdges) :
    (2 : ℤ) • (o.oangle (poly 2 -ᵥ poly 1) (poly 0 -ᵥ poly 1) +
      o.oangle (poly 0 -ᵥ poly 3) (poly 2 -ᵥ poly 3)) = 0 := by
  rw [isCospherical_iff, EuclideanGeometry.cospherical_iff_exists_sphere] at hc
  obtain ⟨s, hs⟩ := hc
  have hmem : ∀ i : Fin 4, ‖poly i -ᵥ s.center‖ = s.radius := fun i ↦ by
    rw [← dist_eq_norm_vsub E]
    exact EuclideanGeometry.mem_sphere.mp (hs (poly.apply_mem_vertexSet i))
  have h10 : poly 1 ≠ poly 0 := by simpa only [finRotate_apply, Fin.reduceAdd] using (he 0).symm
  have h12 : poly 1 ≠ poly 2 := by simpa only [finRotate_apply, Fin.reduceAdd] using he 1
  have h32 : poly 3 ≠ poly 2 := by simpa only [finRotate_apply, Fin.reduceAdd] using (he 2).symm
  have h30 : poly 3 ≠ poly 0 := by simpa only [finRotate_apply, Fin.reduceAdd] using he 3
  have hne : ∀ {x y : P}, x ≠ y → x -ᵥ s.center ≠ y -ᵥ s.center := by simp
  have h10' := hne h10; have h12' := hne h12; have h32' := hne h32; have h30' := hne h30
  have hsub : ∀ i j : Fin 4, poly i -ᵥ poly j = (poly i -ᵥ s.center) - (poly j -ᵥ s.center) :=
    fun i j ↦ (vsub_sub_vsub_cancel_right _ _ _).symm
  rw [smul_add, hsub 2 1, hsub 0 1, hsub 0 3, hsub 2 3,
    o.oangle_rev ((poly 2 -ᵥ s.center) - (poly 3 -ᵥ s.center)), smul_neg, add_neg_eq_zero]
  exact o.two_zsmul_oangle_sub_eq_two_zsmul_oangle_sub_of_norm_eq h12' h10' h32' h30'
    (hmem 1) (hmem 3) (hmem 2) (hmem 0)

/-- **Heron's formula for planar `3`-gons**: for every `3`-gon `poly : Polygon P 3` in an oriented
Euclidean plane `(P, E, o)`, `poly.signedArea o ^ 2` equals
`poly.semiperimeter * ∏ i : Fin 3, (poly.semiperimeter - poly.edgeLength i)`. -/
theorem signedArea_three_sq_eq_heron (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 3) :
    poly.signedArea o ^ 2 =
      poly.semiperimeter * ∏ i : Fin 3, (poly.semiperimeter - poly.edgeLength i) := by
  let q : Polygon P 4 := poly.insertVertex 2 (poly 2)
  have harea : q.signedArea o = poly.signedArea o := by
    have hp : poly 2 = poly.edgePath ℝ 2 0 := by simp [edgePath]
    conv_lhs => rw [show q = poly.insertVertex 2 (poly.edgePath ℝ 2 0) by rw [← hp]]
    exact poly.signedArea_insertVertex_edgePath o 2 0
  have he_above : ∀ k : Fin 3, k ≠ 2 →
      q.edgeLength ((2 : Fin 3).succ.succAbove k) = poly.edgeLength k := fun k hk ↦ by
    rw [edgeLength_def, Fin.finRotate_succ_succAbove_of_ne hk,
      poly.insertVertex_apply_succAbove, poly.insertVertex_apply_succAbove, edgeLength_def]
  have he0 : q.edgeLength 0 = poly.edgeLength 0 := he_above 0 (by decide)
  have he1 : q.edgeLength 1 = poly.edgeLength 1 := he_above 1 (by decide)
  have he2 : q.edgeLength 2 = 0 := by
    rw [q.edgeLength_eq_norm_edgeVec 2]
    change ‖(poly.insertVertex 2 (poly 2)).edgeVec (2 : Fin 3).castSucc‖ = 0
    rw [poly.edgeVec_insertVertex_castSucc_self, vsub_self, norm_zero]
  have he3 : q.edgeLength 3 = poly.edgeLength 2 := by
    rw [q.edgeLength_eq_norm_edgeVec 3, poly.edgeLength_eq_norm_edgeVec 2]
    change ‖(poly.insertVertex 2 (poly 2)).edgeVec (2 : Fin 3).succ‖ = _
    rw [poly.edgeVec_insertVertex_succ_self, ← poly.edgeVec_def 2]
  have hv2 : q.edgeVec 2 = 0 := by
    change (poly.insertVertex 2 (poly 2)).edgeVec (2 : Fin 3).castSucc = 0
    rw [poly.edgeVec_insertVertex_castSucc_self, vsub_self]
  have hperim : q.semiperimeter = poly.semiperimeter := by
    rw [semiperimeter_def, semiperimeter_def, perimeter_def, perimeter_def,
      Fin.sum_univ_four, Fin.sum_univ_three, he0, he1, he2, he3]; ring
  have h16 := q.sixteen_mul_signedArea_four_sq o
  rw [harea, Fin.prod_univ_four, Fin.prod_univ_four, hperim, he0, he1, he2, he3, hv2] at h16
  simp only [sub_zero, mul_zero, zero_mul, inner_zero_left, map_zero, LinearMap.zero_apply,
    add_zero] at h16
  rw [Fin.prod_univ_three]; linarith

end Bretschneider

/-! ### Concrete Planar Equality and Strict-Inequality Witnesses -/

section PlanarBrahmaguptaWitnesses

open EuclideanGeometry

/-- `Polygon.planarRectangleOneTwo` has oriented signed area `8`. -/
@[simp, grind =] theorem signedArea_planarRectangleOneTwo :
    planarRectangleOneTwo.signedArea stdPlaneOrientation = 8 := by
  rw [signedArea_four_eq_diag]; simp; norm_num

/-- The cyclic non-square rectangle `Polygon.planarRectangleOneTwo` attains exact equality in
Brahmagupta's upper bound (`64 = 4 * 2 * 4 * 2`). -/
theorem signedArea_planarRectangleOneTwo_sq_eq_brahmagupta :
    planarRectangleOneTwo.signedArea stdPlaneOrientation ^ 2 =
      ∏ i : Fin 4, (planarRectangleOneTwo.semiperimeter - planarRectangleOneTwo.edgeLength i) := by
  have hs : planarRectangleOneTwo.semiperimeter = 6 := by
    rw [semiperimeter_def, perimeter_def, Fin.sum_univ_four]
    simp only [edgeLength_planarRectangleOneTwo]; norm_num
  rw [signedArea_planarRectangleOneTwo, Fin.prod_univ_four, hs]
  simp only [edgeLength_planarRectangleOneTwo]; norm_num

/-- `Polygon.planarRhombus` has oriented signed area `4`. -/
@[simp, grind =] theorem signedArea_planarRhombus :
    planarRhombus.signedArea stdPlaneOrientation = 4 := by
  rw [signedArea_four_eq_diag]; simp; norm_num

/-- The non-cyclic equilateral rhombus `Polygon.planarRhombus` satisfies strict inequality in
Brahmagupta's upper bound (`16 < 25`). -/
theorem signedArea_planarRhombus_sq_lt_brahmagupta :
    planarRhombus.signedArea stdPlaneOrientation ^ 2 <
      ∏ i : Fin 4, (planarRhombus.semiperimeter - planarRhombus.edgeLength i) := by
  have hs : planarRhombus.semiperimeter = 2 * Real.sqrt 5 := by
    rw [semiperimeter_def, perimeter_def, Fin.sum_univ_four]
    simp only [edgeLength_planarRhombus]; ring
  have hprod : (∏ i : Fin 4, (planarRhombus.semiperimeter - planarRhombus.edgeLength i)) = 25 := by
    rw [Fin.prod_univ_four]
    simp only [hs, edgeLength_planarRhombus]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by positivity)
    linear_combination (Real.sqrt 5 ^ 2 + 5) * h5
  rw [signedArea_planarRhombus, hprod]; norm_num

end PlanarBrahmaguptaWitnesses

end Polygon

namespace Affine.Triangle

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- **Heron's formula for `Affine.Triangle.volume`**: for every Euclidean triangle
`t : Affine.Triangle ℝ P` in a two-dimensional Euclidean affine plane, `t.volume ^ 2` equals
`s * ∏ i : Fin 3, (s - t.toPolygon.edgeLength i)` where `s = t.toPolygon.semiperimeter`. -/
theorem volume_sq_eq_heron (t : Affine.Triangle ℝ P) :
    t.volume ^ 2 =
      t.toPolygon.semiperimeter *
        ∏ i : Fin 3, (t.toPolygon.semiperimeter - t.toPolygon.edgeLength i) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  let o : Orientation ℝ E (Fin 2) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr Fact.out)).toBasis.orientation
  rw [← t.abs_signedArea_toPolygon_eq_volume o, sq_abs]
  exact t.toPolygon.signedArea_three_sq_eq_heron o

end Affine.Triangle
