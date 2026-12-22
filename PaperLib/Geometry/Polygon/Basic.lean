module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import TauCeti.Geometry.Polygon.Basic

import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Geometry.Euclidean.Circumcenter

/-!
# Affine Edge Calculus, Convex Hulls, and Metric Perimeters of Polygons

This module develops the foundational vertex-set, vertex-deletion, affine edge-displacement,
convex-hull, and metric perimeter theory of `Polygon P n` over arbitrary types, affine torsors,
ordered modules, pseudometric spaces, real normed affine torsors, and Euclidean spaces:

* **Extensionality, vertex set, and vertex deletion**: pointwise vertex extensionality
  (`Polygon.ext`), `Polygon.vertexSet` with `rotate`/`reverse`/`insertVertex`/`map` laws,
  finiteness, and inclusion in `Polygon.boundary`, plus vertex deletion `Polygon.eraseVertex` via
  `Fin.succAbove` and its left-inverse law on `Polygon.insertVertex`.
* **Directed edge displacements and closed-loop telescoping**: `Polygon.edgeVec` in an
  `AddTorsor V P`, the closed-loop identity `∑ i, poly.edgeVec i = 0` (`Polygon.sum_edgeVec`),
  transformation under `rotate`, `reverse`, and affine maps, and splitting/contraction laws across
  `insertVertex` and `eraseVertex`.
* **Polygonal convex hulls**: `Polygon.hull R poly = convexHull R poly.vertexSet`, invariance under
  `rotate`, `reverse`, and affine maps, containment of edges and `Polygon.boundary R` with
  `convexHull R (poly.boundary R) = poly.hull R`, invariance under hull-point insertion and edge
  subdivision, compactness and boundedness over `ℝ`, and agreement with
  `Affine.Simplex.closedInterior` on `Affine.Triangle.toPolygon`.
* **Metric edge lengths, perimeters, chordal/diameter bounds, and equilateral/cospherical
  predicates**: `Polygon.edgeLength`, `Polygon.perimeter`, `insertVertex` monotonicity and
  `edgePath` subdivision invariance, the sharp double-chord and boundary-diameter inequalities
  `2 * dist x y ≤ poly.perimeter` and `2 * Metric.diam (poly.boundary ℝ) ≤ poly.perimeter`,
  `Polygon.IsEquilateral` and `Polygon.IsCospherical` with `Affine.Triangle` bridges, and planar
  `4`-gon witnesses in `EuclideanSpace ℝ (Fin 2)` separating equilaterality from cosphericality.

## Main declarations

* `Polygon.ext`, `Polygon.vertexSet`, `Polygon.eraseVertex`: extensionality, vertex set, and vertex
  deletion.
* `Polygon.edgeVec`, `Polygon.sum_edgeVec`, `Polygon.edgeVec_eraseVertex_succ_self`: directed edge
  displacements, closed-loop zero-sum identity, and adjacent-edge contraction under `eraseVertex`.
* `Polygon.hull`, `Polygon.convexHull_boundary_eq_hull`, `Polygon.hull_insertVertex_of_mem`,
  `Polygon.isCompact_hull`, `Affine.Triangle.toPolygon_hull_eq_closedInterior`: polygonal convex
  hull, boundary-hull equality, hull-point insertion, compactness, and triangle bridge.
* `Polygon.edgeLength`, `Polygon.perimeter`, `Polygon.perimeter_le_insertVertex`,
  `Polygon.perimeter_insertVertex_edgePath`: metric edge lengths, perimeter, vertex-insertion
  monotonicity, and subdivision invariance.
* `Polygon.two_mul_dist_le_perimeter`, `Polygon.two_mul_dist_le_perimeter_of_mem_boundary`,
  `Polygon.two_mul_diam_boundary_le_perimeter`: sharp chordal and boundary-diameter bounds.
* `Polygon.IsEquilateral`, `Polygon.IsCospherical`, `Polygon.planarRhombus`,
  `Polygon.planarRectangleOneTwo`: equilateral and cospherical polygon predicates, triangle
  characterizations, and nontrivial planar separation witnesses.

## References

* Alexander Skutin, *Cosmology of Plane Geometry*, arXiv:1908.05084 (2019) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Polygon

/-! ### Extensionality, vertex set, and vertex deletion -/

section VertexSetAndErase

variable {P P' : Type*} {n : ℕ}

/-- Two `n`-gons in `P` are equal if they agree at every vertex index `i : Fin n`. -/
@[ext (iff := false)]
theorem ext {p q : Polygon P n} (h : ∀ i : Fin n, p i = q i) : p = q := by
  cases p
  cases q
  exact congrArg Polygon.mk (funext h)

/-- Two `n`-gons in `P` are equal if and only if they agree at every vertex index `i : Fin n`. -/
theorem ext_iff {p q : Polygon P n} : p = q ↔ ∀ i : Fin n, p i = q i :=
  ⟨fun h _ ↦ h ▸ rfl, ext⟩

/-- The set of vertices `{poly i | i : Fin n}` of a polygon `poly : Polygon P n`. -/
def vertexSet (poly : Polygon P n) : Set P := Set.range poly

/-- Definitional unfolding of `Polygon.vertexSet`. -/
theorem vertexSet_def (poly : Polygon P n) : poly.vertexSet = Set.range poly := rfl

/-- Membership criterion for `Polygon.vertexSet`: `x` lies in `poly.vertexSet` iff `x = poly i`
for some vertex index `i : Fin n`. -/
@[simp, grind =]
theorem mem_vertexSet_iff {poly : Polygon P n} {x : P} :
    x ∈ poly.vertexSet ↔ ∃ i : Fin n, poly i = x :=
  Set.mem_range

/-- Every indexed vertex `poly i` belongs to `poly.vertexSet`. -/
theorem apply_mem_vertexSet (poly : Polygon P n) (i : Fin n) : poly i ∈ poly.vertexSet :=
  Set.mem_range_self i

/-- A `0`-gon has empty vertex set. -/
@[simp]
theorem vertexSet_zero (poly : Polygon P 0) : poly.vertexSet = ∅ :=
  Set.range_eq_empty poly

/-- Cyclic relabelling preserves the vertex set of a polygon. -/
@[simp]
theorem vertexSet_rotate (poly : Polygon P n) : poly.rotate.vertexSet = poly.vertexSet := by
  ext x
  simp only [mem_vertexSet_iff, rotate_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨finRotate n i, hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨(finRotate n).symm i, by rwa [Equiv.apply_symm_apply]⟩⟩

/-- Reversing orientation preserves the vertex set of a polygon. -/
@[simp]
theorem vertexSet_reverse (poly : Polygon P n) : poly.reverse.vertexSet = poly.vertexSet := by
  ext x
  simp only [mem_vertexSet_iff, reverse_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨-i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨-i, by rwa [neg_neg]⟩⟩

/-- Inserting a vertex `c` adds `c` to the vertex set of the polygon. -/
@[simp]
theorem vertexSet_insertVertex (poly : Polygon P n) (i : Fin n) (c : P) :
    (poly.insertVertex i c).vertexSet = insert c poly.vertexSet := by
  ext x
  simp only [mem_vertexSet_iff, Set.mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl⟩
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i.succ j
    · exact Or.inl (poly.insertVertex_apply_succ_self i c)
    · exact Or.inr ⟨k, (poly.insertVertex_apply_succAbove i c k).symm⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨i.succ, poly.insertVertex_apply_succ_self i x⟩
    · exact ⟨i.succ.succAbove k, poly.insertVertex_apply_succAbove i c k⟩

/-- Mapping a polygon by `f` maps its vertex set by `f`. -/
@[simp]
theorem vertexSet_map (f : P → P') (poly : Polygon P n) :
    (poly.map f).vertexSet = f '' poly.vertexSet := by
  ext x
  simp [mem_vertexSet_iff]

/-- The vertex set of any polygon is finite. -/
theorem finite_vertexSet (poly : Polygon P n) : poly.vertexSet.Finite :=
  Set.finite_range poly

/-- Every vertex of a polygon in an affine space over an ordered ring with `0 ≤ 1` lies on its
boundary. -/
theorem vertexSet_subset_boundary (R : Type*) {V : Type*} [Ring R] [PartialOrder R]
    [ZeroLEOneClass R] [AddCommGroup V] [Module R V] [AddTorsor V P] (poly : Polygon P n) :
    poly.vertexSet ⊆ poly.boundary R := by
  rintro _ ⟨i, rfl⟩
  exact poly.apply_mem_boundary R i

/-- The `n`-gon obtained from an `(n + 1)`-gon `poly` by omitting vertex `i` via `i.succAbove`. -/
def eraseVertex (poly : Polygon P (n + 1)) (i : Fin (n + 1)) : Polygon P n :=
  ⟨poly.vertices ∘ i.succAbove⟩

/-- Definitional unfolding of `Polygon.eraseVertex`. -/
theorem eraseVertex_def (poly : Polygon P (n + 1)) (i : Fin (n + 1)) :
    poly.eraseVertex i = ⟨poly.vertices ∘ i.succAbove⟩ := rfl

/-- Evaluation of `Polygon.eraseVertex` at vertex index `k : Fin n`. -/
@[simp, grind =]
theorem eraseVertex_apply (poly : Polygon P (n + 1)) (i : Fin (n + 1)) (k : Fin n) :
    poly.eraseVertex i k = poly (i.succAbove k) := rfl

/-- Deleting vertex `i.succ` immediately after inserting `c` after vertex `i` recovers `poly`. -/
@[simp]
theorem eraseVertex_insertVertex_succ (poly : Polygon P n) (i : Fin n) (c : P) :
    (poly.insertVertex i c).eraseVertex i.succ = poly := by
  ext k
  simp

/-- Re-inserting `poly i.succ` after vertex `i` of `poly.eraseVertex i.succ` recovers `poly`. -/
@[simp]
theorem insertVertex_eraseVertex_succ (poly : Polygon P (n + 1)) (i : Fin n) :
    (poly.eraseVertex i.succ).insertVertex i (poly i.succ) = poly := by
  ext j
  obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i.succ j <;> simp

/-- Vertex deletion commutes with `Polygon.map`. -/
@[simp]
theorem eraseVertex_map (f : P → P') (poly : Polygon P (n + 1)) (i : Fin (n + 1)) :
    (poly.map f).eraseVertex i = (poly.eraseVertex i).map f := by
  ext k
  simp

/-- Deleting a vertex produces a subset of the original vertex set. -/
theorem vertexSet_eraseVertex_subset (poly : Polygon P (n + 1)) (i : Fin (n + 1)) :
    (poly.eraseVertex i).vertexSet ⊆ poly.vertexSet := by
  rintro _ ⟨k, rfl⟩
  exact poly.apply_mem_vertexSet (i.succAbove k)

end VertexSetAndErase

/-! ### Edge displacement vectors and closed-loop telescoping -/

section EdgeVec

variable {R V V' P P' : Type*} {n : ℕ} [AddCommGroup V] [AddTorsor V P]

/-- The `i`-th directed edge displacement `poly (finRotate n i) -ᵥ poly i` of a polygon in an
affine torsor `P` over `V`. -/
def edgeVec (poly : Polygon P n) (i : Fin n) : V := poly (finRotate n i) -ᵥ poly i

/-- Definitional unfolding of `Polygon.edgeVec`. -/
theorem edgeVec_def (poly : Polygon P n) (i : Fin n) :
    poly.edgeVec i = poly (finRotate n i) -ᵥ poly i := rfl

/-- Closed-loop telescoping identity: the sum of the directed edge displacements around any polygon
vanishes. -/
@[simp, grind =]
theorem sum_edgeVec (poly : Polygon P n) : ∑ i : Fin n, poly.edgeVec i = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hsub : ∀ i : Fin (m + 1),
        poly.edgeVec i = (poly (finRotate (m + 1) i) -ᵥ poly 0) - (poly i -ᵥ poly 0) :=
      fun i ↦ (vsub_sub_vsub_cancel_right _ _ (poly 0)).symm
    simp_rw [hsub, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (finRotate (m + 1)) (fun i ↦ poly i -ᵥ poly 0), sub_self]

/-- Cyclic relabelling shifts directed edge displacements along `finRotate n`. -/
@[simp, grind =]
theorem edgeVec_rotate (poly : Polygon P n) (i : Fin n) :
    poly.rotate.edgeVec i = poly.edgeVec (finRotate n i) := by
  rw [edgeVec_def, rotate_apply, rotate_apply, edgeVec_def]

/-- Reversing orientation negates and reindexes the directed edge displacements by
`i ↦ -finRotate n i`. -/
@[simp]
theorem edgeVec_reverse (poly : Polygon P n) (i : Fin n) :
    poly.reverse.edgeVec i = -poly.edgeVec (-finRotate n i) := by
  rw [edgeVec_def, edgeVec_def, reverse_apply, reverse_apply, Fin.finRotate_neg_finRotate,
    neg_vsub_eq_vsub_rev]

/-- Mapping a polygon by an affine map applies the underlying linear map to each directed edge
displacement. -/
@[simp, grind =]
theorem edgeVec_map_affineMap [Ring R] [Module R V] [AddCommGroup V'] [Module R V']
    [AddTorsor V' P'] (f : P →ᵃ[R] P') (poly : Polygon P n) (i : Fin n) :
    (poly.map f).edgeVec i = f.linear (poly.edgeVec i) := by
  rw [edgeVec_def, edgeVec_def, map_apply, map_apply, AffineMap.linear_apply_vsub]

/-- First split edge displacement when inserting `c` after vertex `i`. -/
@[simp]
theorem edgeVec_insertVertex_castSucc_self (poly : Polygon P n) (i : Fin n) (c : P) :
    (poly.insertVertex i c).edgeVec i.castSucc = c -ᵥ poly i := by
  rw [edgeVec_def, Fin.finRotate_castSucc, insertVertex_apply_succ_self,
    insertVertex_apply_castSucc_self]

/-- Second split edge displacement when inserting `c` after vertex `i`. -/
@[simp]
theorem edgeVec_insertVertex_succ_self (poly : Polygon P n) (i : Fin n) (c : P) :
    (poly.insertVertex i c).edgeVec i.succ = poly (finRotate n i) -ᵥ c := by
  rw [edgeVec_def, insertVertex_apply_finRotate_succ_self, insertVertex_apply_succ_self]

/-- Edges away from index `i` retain their displacement vectors when inserting `c` after `i`. -/
theorem edgeVec_insertVertex_succAbove (poly : Polygon P n) (i : Fin n) (c : P) {k : Fin n}
    (hk : k ≠ i) :
    (poly.insertVertex i c).edgeVec (i.succ.succAbove k) = poly.edgeVec k := by
  rw [edgeVec_def, Fin.finRotate_succ_succAbove_of_ne hk, insertVertex_apply_succAbove,
    insertVertex_apply_succAbove, edgeVec_def]

/-- The two new edge displacements created by inserting `c` after vertex `i` sum to the original
`i`-th edge displacement. -/
theorem edgeVec_castSucc_add_edgeVec_succ_insertVertex (poly : Polygon P n) (i : Fin n) (c : P) :
    (poly.insertVertex i c).edgeVec i.castSucc + (poly.insertVertex i c).edgeVec i.succ =
      poly.edgeVec i := by
  rw [edgeVec_insertVertex_castSucc_self, edgeVec_insertVertex_succ_self, edgeVec_def,
    add_comm, vsub_add_vsub_cancel]

/-- Deleting vertex `i.succ` from an `(n + 2)`-gon contracts the two adjacent edge displacements
`i.castSucc` and `i.succ` into their vector sum at index `i`. -/
theorem edgeVec_eraseVertex_succ_self (poly : Polygon P (n + 2)) (i : Fin (n + 1)) :
    (poly.eraseVertex i.succ).edgeVec i = poly.edgeVec i.castSucc + poly.edgeVec i.succ := by
  have hrot : poly (i.succ.succAbove (finRotate (n + 1) i)) = poly (finRotate (n + 2) i.succ) :=
    congrArg poly (Fin.finRotate_succ_eq_succ_succAbove i).symm
  have hcast : poly (finRotate (n + 2) i.castSucc) = poly i.succ :=
    congrArg poly (Fin.finRotate_castSucc i)
  have hL : (poly.eraseVertex i.succ).edgeVec i =
      poly (finRotate (n + 2) i.succ) -ᵥ poly i.castSucc := by
    rw [edgeVec_def, eraseVertex_apply, eraseVertex_apply, Fin.succAbove_succ_self, hrot]
  have hR : poly.edgeVec i.castSucc + poly.edgeVec i.succ =
      (poly i.succ -ᵥ poly i.castSucc) + (poly (finRotate (n + 2) i.succ) -ᵥ poly i.succ) := by
    rw [edgeVec_def, edgeVec_def, hcast]
  exact hL.trans ((vsub_add_vsub_cancel (poly (finRotate (n + 2) i.succ)) (poly i.succ)
    (poly i.castSucc)).symm.trans ((add_comm _ _).trans hR.symm))

/-- Deleting vertex `i.succ` from an `(n + 2)`-gon leaves every non-incident edge displacement
`k ≠ i` equal to edge `i.succ.succAbove k` of the original polygon. -/
theorem edgeVec_eraseVertex_succ_of_ne (poly : Polygon P (n + 2)) (i : Fin (n + 1))
    {k : Fin (n + 1)} (hk : k ≠ i) :
    (poly.eraseVertex i.succ).edgeVec k = poly.edgeVec (i.succ.succAbove k) := by
  have hrot : poly (i.succ.succAbove (finRotate (n + 1) k)) =
      poly (finRotate (n + 2) (i.succ.succAbove k)) :=
    congrArg poly (Fin.finRotate_succ_succAbove_of_ne hk).symm
  rw [edgeVec_def, eraseVertex_apply, eraseVertex_apply, hrot, edgeVec_def]

end EdgeVec

/-! ### Polygonal convex hulls -/

section Hull

variable {R E E' : Type*} {n : ℕ}

section OrderedSemiring

variable [Semiring R] [PartialOrder R] [AddCommMonoid E] [Module R E]

variable (R) in
/-- The convex hull `convexHull R poly.vertexSet` of the vertices of a polygon `poly` in an
`R`-module `E`. -/
def hull (poly : Polygon E n) : Set E := convexHull R poly.vertexSet

variable (R) in
/-- Definitional unfolding of `Polygon.hull`. -/
theorem hull_def (poly : Polygon E n) : poly.hull R = convexHull R poly.vertexSet := rfl

variable (R) in
/-- The polygonal hull `poly.hull R` is a convex set over `R`. -/
theorem convex_hull (poly : Polygon E n) : Convex R (poly.hull R) :=
  convex_convexHull R poly.vertexSet

variable (R) in
/-- The vertex set of `poly` is contained in `poly.hull R`. -/
theorem vertexSet_subset_hull (poly : Polygon E n) : poly.vertexSet ⊆ poly.hull R :=
  subset_convexHull R poly.vertexSet

variable (R) in
/-- Every vertex `poly i` belongs to `poly.hull R`. -/
theorem apply_mem_hull (poly : Polygon E n) (i : Fin n) : poly i ∈ poly.hull R :=
  poly.vertexSet_subset_hull R (poly.apply_mem_vertexSet i)

/-- The convex hull of a `0`-gon is empty. -/
@[simp]
theorem hull_zero (poly : Polygon E 0) : poly.hull R = ∅ := by
  rw [hull_def, vertexSet_zero, convexHull_empty]

/-- Cyclic relabelling preserves the polygonal convex hull. -/
@[simp]
theorem hull_rotate (poly : Polygon E n) : poly.rotate.hull R = poly.hull R := by
  rw [hull_def, vertexSet_rotate, hull_def]

/-- Orientation reversal preserves the polygonal convex hull. -/
@[simp]
theorem hull_reverse (poly : Polygon E n) : poly.reverse.hull R = poly.hull R := by
  rw [hull_def, vertexSet_reverse, hull_def]

/-- Inserting a new vertex `c` that already lies in `poly.hull R` leaves the polygonal convex hull
unchanged. -/
theorem hull_insertVertex_of_mem {poly : Polygon E n} (i : Fin n) {c : E}
    (hc : c ∈ poly.hull R) :
    (poly.insertVertex i c).hull R = poly.hull R := by
  rw [hull_def, vertexSet_insertVertex, hull_def]
  exact Set.Subset.antisymm
    (convexHull_min (Set.insert_subset hc (subset_convexHull R poly.vertexSet))
      (convex_convexHull R poly.vertexSet))
    (convexHull_mono (Set.subset_insert c poly.vertexSet))

end OrderedSemiring

section OrderedRing

variable [Ring R] [PartialOrder R] [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']

/-- The convex hull of the image of a polygon under an affine map equals the image of its convex
hull. -/
@[simp]
theorem hull_map (f : E →ᵃ[R] E') (poly : Polygon E n) :
    (poly.map f).hull R = f '' poly.hull R := by
  rw [hull_def, vertexSet_map, ← f.image_convexHull, hull_def]

section IsOrderedRing

variable [IsOrderedRing R]

variable (R) in
/-- Every edge segment `poly.edgeSet R i` is contained in `poly.hull R`. -/
theorem edgeSet_subset_hull (poly : Polygon E n) (i : Fin n) :
    poly.edgeSet R i ⊆ poly.hull R := by
  rw [edgeSet, affineSegment_eq_segment, hull_def]
  exact segment_subset_convexHull (poly.apply_mem_vertexSet i)
    (poly.apply_mem_vertexSet (finRotate n i))

variable (R) in
/-- The boundary `poly.boundary R` of a polygon is contained in `poly.hull R`. -/
theorem boundary_subset_hull (poly : Polygon E n) : poly.boundary R ⊆ poly.hull R :=
  Set.iUnion_subset (poly.edgeSet_subset_hull R)

/-- The convex hull of the boundary of a polygon coincides with the convex hull of its vertices. -/
@[simp]
theorem convexHull_boundary_eq_hull (poly : Polygon E n) :
    convexHull R (poly.boundary R) = poly.hull R :=
  Set.Subset.antisymm
    (convexHull_min (poly.boundary_subset_hull R) (poly.convex_hull R))
    (convexHull_mono (poly.vertexSet_subset_boundary R))

/-- Subdividing edge `i` at `poly.edgePath R i s` for `s ∈ [0, 1]` preserves `poly.hull R`. -/
theorem hull_insertVertex_edgePath (poly : Polygon E n) (i : Fin n) {s : R}
    (hs : s ∈ Set.Icc (0 : R) 1) :
    (poly.insertVertex i (poly.edgePath R i s)).hull R = poly.hull R :=
  poly.hull_insertVertex_of_mem i
    (poly.edgeSet_subset_hull R i (poly.edgePath_mem_edgeSet i hs))

end IsOrderedRing

end OrderedRing

/-- Over `ℝ` in a topological additive group with continuous scalar multiplication, the convex hull
of any polygon is compact. -/
theorem isCompact_hull [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (poly : Polygon E n) :
    IsCompact (poly.hull ℝ) :=
  poly.finite_vertexSet.isCompact_convexHull ℝ

/-- Over `ℝ` in a seminormed space, the convex hull of any polygon is metrically bounded. -/
theorem isBounded_hull [SeminormedAddCommGroup E] [NormedSpace ℝ E] (poly : Polygon E n) :
    Bornology.IsBounded (poly.hull ℝ) :=
  isBounded_convexHull.mpr poly.finite_vertexSet.isBounded

end Hull

end Polygon

namespace Affine.Triangle

/-- For an affine triangle `t` in a module over a linearly ordered field, the polygonal hull of
`t.toPolygon` equals `t.closedInterior`. -/
theorem toPolygon_hull_eq_closedInterior {R E : Type*} [Field R] [LinearOrder R]
    [IsOrderedRing R] [AddCommGroup E] [Module R E] (t : Affine.Triangle R E) :
    t.toPolygon.hull R = t.closedInterior := by
  rw [Polygon.hull_def, Polygon.vertexSet_def]
  exact t.convexHull_eq_closedInterior

end Affine.Triangle

namespace Polygon

/-! ### Metric edge lengths, perimeters, and chordal/diameter bounds -/

section Metric

variable {V P P' : Type*} {n : ℕ}

section PseudoMetric

variable [PseudoMetricSpace P]

/-- The metric length `dist (poly i) (poly (finRotate n i))` of the `i`-th edge of `poly`. -/
def edgeLength (poly : Polygon P n) (i : Fin n) : ℝ := dist (poly i) (poly (finRotate n i))

/-- Definitional unfolding of `Polygon.edgeLength`. -/
theorem edgeLength_def (poly : Polygon P n) (i : Fin n) :
    poly.edgeLength i = dist (poly i) (poly (finRotate n i)) := rfl

/-- Every edge length of a polygon is nonnegative. -/
theorem edgeLength_nonneg (poly : Polygon P n) (i : Fin n) : 0 ≤ poly.edgeLength i := dist_nonneg

/-- Cyclic relabelling shifts edge lengths along `finRotate n`. -/
@[simp, grind =]
theorem edgeLength_rotate (poly : Polygon P n) (i : Fin n) :
    poly.rotate.edgeLength i = poly.edgeLength (finRotate n i) := by
  rw [edgeLength_def, rotate_apply, rotate_apply, edgeLength_def]

/-- Orientation reversal reindexes edge lengths by `i ↦ -finRotate n i`. -/
@[simp, grind =]
theorem edgeLength_reverse (poly : Polygon P n) (i : Fin n) :
    poly.reverse.edgeLength i = poly.edgeLength (-finRotate n i) := by
  rw [edgeLength_def, edgeLength_def, reverse_apply, reverse_apply,
    Fin.finRotate_neg_finRotate, dist_comm]

/-- The metric perimeter `∑ i : Fin n, poly.edgeLength i` of an `n`-gon `poly`. -/
def perimeter (poly : Polygon P n) : ℝ := ∑ i : Fin n, poly.edgeLength i

/-- Definitional unfolding of `Polygon.perimeter`. -/
theorem perimeter_def (poly : Polygon P n) : poly.perimeter = ∑ i : Fin n, poly.edgeLength i := rfl

/-- The perimeter of any polygon is nonnegative. -/
theorem perimeter_nonneg (poly : Polygon P n) : 0 ≤ poly.perimeter :=
  Finset.sum_nonneg fun i _ ↦ poly.edgeLength_nonneg i

/-- A `0`-gon has perimeter `0`. -/
@[simp]
theorem perimeter_zero (poly : Polygon P 0) : poly.perimeter = 0 := by simp [perimeter_def]

/-- Cyclic relabelling preserves the perimeter. -/
@[simp, grind =]
theorem perimeter_rotate (poly : Polygon P n) : poly.rotate.perimeter = poly.perimeter := by
  rw [perimeter_def, perimeter_def]
  simp_rw [edgeLength_rotate]
  exact Equiv.sum_comp (finRotate n) poly.edgeLength

/-- Orientation reversal preserves the perimeter. -/
@[simp, grind =]
theorem perimeter_reverse (poly : Polygon P n) : poly.reverse.perimeter = poly.perimeter := by
  rw [perimeter_def, perimeter_def]
  simp_rw [edgeLength_reverse]
  exact Equiv.sum_comp ((finRotate n).trans (Equiv.neg (Fin n))) poly.edgeLength

/-- Mapping a polygon by an isometry preserves its perimeter. -/
@[simp]
theorem perimeter_map_isometry [PseudoMetricSpace P'] {f : P → P'} (hf : Isometry f)
    (poly : Polygon P n) :
    (poly.map f).perimeter = poly.perimeter := by
  simp_rw [perimeter_def, edgeLength_def, map_apply, hf.dist_eq]

/-- Inserting a vertex `c` after vertex `i` replaces `poly.edgeLength i` in the perimeter by
`dist (poly i) c + dist c (poly (finRotate n i))`. -/
theorem perimeter_insertVertex (poly : Polygon P n) (i : Fin n) (c : P) :
    (poly.insertVertex i c).perimeter =
      poly.perimeter - poly.edgeLength i + dist (poly i) c + dist c (poly (finRotate n i)) := by
  classical
  rw [perimeter_def, Fin.sum_univ_succAbove _ i.succ,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    perimeter_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsucc : (poly.insertVertex i c).edgeLength i.succ = dist c (poly (finRotate n i)) := by
    rw [edgeLength_def, insertVertex_apply_succ_self, insertVertex_apply_finRotate_succ_self]
  have hcast : (poly.insertVertex i c).edgeLength (i.succ.succAbove i) = dist (poly i) c := by
    rw [Fin.succAbove_succ_self, edgeLength_def, Fin.finRotate_castSucc,
      insertVertex_apply_castSucc_self, insertVertex_apply_succ_self]
  have hrest : ∑ k ∈ Finset.univ.erase i, (poly.insertVertex i c).edgeLength (i.succ.succAbove k) =
      ∑ k ∈ Finset.univ.erase i, poly.edgeLength k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k ≠ i := Finset.ne_of_mem_erase hk
    rw [edgeLength_def, Fin.finRotate_succ_succAbove_of_ne hne, insertVertex_apply_succAbove,
      insertVertex_apply_succAbove, edgeLength_def]
  rw [hsucc, hcast, hrest]
  ring

/-- Inserting an arbitrary point `c` as a new vertex never decreases the perimeter. -/
theorem perimeter_le_insertVertex (poly : Polygon P n) (i : Fin n) (c : P) :
    poly.perimeter ≤ (poly.insertVertex i c).perimeter := by
  rw [perimeter_insertVertex]
  linarith [dist_triangle (poly i) c (poly (finRotate n i)), poly.edgeLength_def i]

private lemma dist_le_sum_Ico {m : ℕ} (poly : Polygon P (m + 1)) {i : Fin (m + 1)} :
    ∀ k : ℕ, (hk : k ≤ m) → i.val ≤ k →
      dist (poly i) (poly ⟨k, Nat.lt_succ_of_le hk⟩) ≤
        ∑ l ∈ Finset.Ico i ⟨k, Nat.lt_succ_of_le hk⟩, poly.edgeLength l := by
  intro k
  induction k with
  | zero =>
    intro hk hik
    have hi0 : i = ⟨0, Nat.lt_succ_of_le hk⟩ := Fin.ext (by simpa using hik)
    subst hi0
    simp
  | succ k ih =>
    intro hk hik
    rcases eq_or_lt_of_le hik with hik_eq | hik_lt
    · have hi_eq : i = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext hik_eq
      subst hi_eq
      simp
    · have hk_le : k ≤ m := Nat.le_of_succ_le hk
      let u : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
      let v : Fin (m + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
      have hsplit : Finset.Ico i v = insert u (Finset.Ico i u) := by
        ext l
        simp only [Finset.mem_Ico, Finset.mem_insert, Fin.le_def, Fin.lt_def, Fin.ext_iff, u, v]
        omega
      have hrot : finRotate (m + 1) u = v :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt (Nat.lt_succ_of_le hk))
      rw [hsplit, Finset.sum_insert (by simp)]
      calc
        dist (poly i) (poly v)
          ≤ dist (poly i) (poly u) + dist (poly u) (poly v) := dist_triangle _ _ _
        _ ≤ (∑ l ∈ Finset.Ico i u, poly.edgeLength l) + poly.edgeLength u := by
            gcongr
            · exact ih hk_le (Nat.le_of_lt_succ hik_lt)
            · rw [edgeLength_def, hrot]
        _ = poly.edgeLength u + ∑ l ∈ Finset.Ico i u, poly.edgeLength l := add_comm _ _

/-- **Double-chord inequality**: twice the distance between any two vertices of a polygon is at most
its perimeter. -/
theorem two_mul_dist_le_perimeter (poly : Polygon P n) (i j : Fin n) :
    2 * dist (poly i) (poly j) ≤ poly.perimeter := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    wlog hij : i ≤ j generalizing i j
    · rw [dist_comm]
      exact this j i (le_of_not_ge hij)
    have hd1 : dist (poly i) (poly j) ≤ ∑ l ∈ Finset.Ico i j, poly.edgeLength l :=
      dist_le_sum_Ico poly j.val (Nat.le_of_lt_succ j.isLt) hij
    have hd_j_last : dist (poly j) (poly (Fin.last m)) ≤
        ∑ l ∈ Finset.Ico j (Fin.last m), poly.edgeLength l :=
      dist_le_sum_Ico poly m le_rfl (Nat.le_of_lt_succ j.isLt)
    have hd_zero_i : dist (poly 0) (poly i) ≤ ∑ l ∈ Finset.Ico 0 i, poly.edgeLength l :=
      dist_le_sum_Ico poly i.val (Nat.le_of_lt_succ i.isLt) (Nat.zero_le _)
    have hlast_edge : dist (poly (Fin.last m)) (poly 0) = poly.edgeLength (Fin.last m) := by
      rw [edgeLength_def, finRotate_last]
    have hd2 : dist (poly i) (poly j) ≤ ∑ l ∈ (Finset.Ico i j)ᶜ, poly.edgeLength l := by
      have hpart : (Finset.Ico i j)ᶜ =
          insert (Fin.last m) (Finset.Ico 0 i ∪ Finset.Ico j (Fin.last m)) := by
        ext l
        simp only [Finset.mem_compl, Finset.mem_Ico, Finset.mem_insert, Finset.mem_union,
          Fin.le_def, Fin.lt_def, Fin.ext_iff, Fin.val_zero, Fin.val_last]
        have := l.isLt
        omega
      have hnot1 : Fin.last m ∉ Finset.Ico 0 i ∪ Finset.Ico j (Fin.last m) := by
        simp only [Finset.mem_union, Finset.mem_Ico, Fin.le_def, Fin.lt_def, Fin.val_last]
        have := i.isLt
        omega
      have hdisj : Disjoint (Finset.Ico 0 i) (Finset.Ico j (Fin.last m)) := by
        rw [Finset.disjoint_left]
        intro l hl1 hl2
        simp only [Finset.mem_Ico, Fin.le_def, Fin.lt_def] at hl1 hl2
        rw [Fin.le_def] at hij
        omega
      rw [hpart, Finset.sum_insert hnot1, Finset.sum_union hdisj]
      linarith [dist_triangle (poly j) (poly (Fin.last m)) (poly i),
        dist_triangle (poly (Fin.last m)) (poly 0) (poly i), dist_comm (poly i) (poly j)]
    have hsum_compl : (∑ l ∈ Finset.Ico i j, poly.edgeLength l) +
        (∑ l ∈ (Finset.Ico i j)ᶜ, poly.edgeLength l) = poly.perimeter := by
      rw [perimeter_def, Finset.sum_add_sum_compl]
    linarith

/-- Twice the length of any single edge of a polygon is at most its perimeter. -/
theorem two_mul_edgeLength_le_perimeter (poly : Polygon P n) (i : Fin n) :
    2 * poly.edgeLength i ≤ poly.perimeter :=
  poly.two_mul_dist_le_perimeter i (finRotate n i)

end PseudoMetric

section MetricSpace

variable [MetricSpace P]

/-- In a metric space, the `i`-th edge length is strictly positive if and only if its endpoints are
distinct. -/
theorem edgeLength_pos_iff (poly : Polygon P n) (i : Fin n) :
    0 < poly.edgeLength i ↔ poly i ≠ poly (finRotate n i) := dist_pos

/-- In a metric space, a polygon has nondegenerate edges if and only if every edge has strictly
positive length. -/
theorem hasNondegenerateEdges_iff_edgeLength_pos (poly : Polygon P n) :
    poly.HasNondegenerateEdges ↔ ∀ i : Fin n, 0 < poly.edgeLength i :=
  forall_congr' fun i ↦ (poly.edgeLength_pos_iff i).symm

end MetricSpace

/-- In a seminormed affine torsor, the `i`-th edge length equals the norm of `poly.edgeVec i`. -/
theorem edgeLength_eq_norm_edgeVec [SeminormedAddCommGroup V] [PseudoMetricSpace P]
    [NormedAddTorsor V P] (poly : Polygon P n) (i : Fin n) :
    poly.edgeLength i = ‖poly.edgeVec i‖ := by
  rw [edgeLength_def, edgeVec_def, dist_comm, dist_eq_norm_vsub V]

section RealNormedTorsor

variable [SeminormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace P] [NormedAddTorsor V P]

/-- Subdividing edge `i` at `poly.edgePath ℝ i s` for `s ∈ [0, 1]` preserves the perimeter. -/
theorem perimeter_insertVertex_edgePath (poly : Polygon P n) (i : Fin n) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (poly.insertVertex i (poly.edgePath ℝ i s)).perimeter = poly.perimeter := by
  have hwbtw : Wbtw ℝ (poly i) (poly.edgePath ℝ i s) (poly (finRotate n i)) := ⟨s, hs, rfl⟩
  rw [perimeter_insertVertex, add_assoc, hwbtw.dist_add_dist, ← edgeLength_def, sub_add_cancel]

/-- In a real normed affine torsor, the boundary `poly.boundary ℝ` of any polygon is compact. -/
theorem isCompact_boundary (poly : Polygon P n) : IsCompact (poly.boundary ℝ) := by
  refine isCompact_iUnion fun i ↦ ?_
  rw [edgeSet_eq_image_edgePath]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- In a real normed affine torsor, the boundary `poly.boundary ℝ` of any polygon is bounded. -/
theorem isBounded_boundary (poly : Polygon P n) : Bornology.IsBounded (poly.boundary ℝ) :=
  poly.isCompact_boundary.isBounded

/-- **Boundary chord inequality**: for any two points `x, y` on the boundary `poly.boundary ℝ` of a
polygon in a real normed affine torsor, `2 * dist x y ≤ poly.perimeter`. -/
theorem two_mul_dist_le_perimeter_of_mem_boundary (poly : Polygon P n) {x y : P}
    (hx : x ∈ poly.boundary ℝ) (hy : y ∈ poly.boundary ℝ) :
    2 * dist x y ≤ poly.perimeter := by
  obtain ⟨i, s, hs, rfl⟩ := mem_boundary_iff.mp hx
  let p₁ := poly.insertVertex i (poly.edgePath ℝ i s)
  have hy₁ : y ∈ p₁.boundary ℝ := by rwa [poly.boundary_insertVertex_edgePath i hs]
  obtain ⟨j, t, ht, rfl⟩ := mem_boundary_iff.mp hy₁
  let p₂ := p₁.insertVertex j (p₁.edgePath ℝ j t)
  have hp₂_perim : p₂.perimeter = poly.perimeter :=
    (p₁.perimeter_insertVertex_edgePath j ht).trans (poly.perimeter_insertVertex_edgePath i hs)
  have hx_eq : p₂ (j.succ.succAbove i.succ) = poly.edgePath ℝ i s := by
    rw [p₁.insertVertex_apply_succAbove j _ i.succ, poly.insertVertex_apply_succ_self i]
  have hy_eq : p₂ j.succ = p₁.edgePath ℝ j t := p₁.insertVertex_apply_succ_self j _
  rw [← hp₂_perim, ← hx_eq, ← hy_eq]
  exact p₂.two_mul_dist_le_perimeter _ _

/-- **Boundary diameter bound**: twice the metric diameter of `poly.boundary ℝ` is at most the
perimeter of `poly`. -/
theorem two_mul_diam_boundary_le_perimeter (poly : Polygon P n) :
    2 * Metric.diam (poly.boundary ℝ) ≤ poly.perimeter := by
  have hd : Metric.diam (poly.boundary ℝ) ≤ poly.perimeter / 2 := by
    refine Metric.diam_le_of_forall_dist_le (div_nonneg poly.perimeter_nonneg zero_le_two) ?_
    intro x hx y hy
    linarith [poly.two_mul_dist_le_perimeter_of_mem_boundary hx hy]
  linarith

end RealNormedTorsor

end Metric

/-! ### Equilateral and cospherical polygons -/

section Equilateral

variable {P P' : Type*} {n : ℕ} [PseudoMetricSpace P]

/-- A polygon is equilateral if all of its edges have equal metric length. -/
def IsEquilateral (poly : Polygon P n) : Prop :=
  ∀ i j : Fin n, poly.edgeLength i = poly.edgeLength j

/-- Characterization of `Polygon.IsEquilateral` as pairwise equality of all edge lengths. -/
@[grind =]
theorem isEquilateral_iff {poly : Polygon P n} :
    poly.IsEquilateral ↔ ∀ i j : Fin n, poly.edgeLength i = poly.edgeLength j := Iff.rfl

/-- In an equilateral `n`-gon, `n` times any edge length equals the perimeter. -/
theorem IsEquilateral.mul_edgeLength_eq_perimeter {poly : Polygon P n} (h : poly.IsEquilateral)
    (i : Fin n) :
    (n : ℝ) * poly.edgeLength i = poly.perimeter := by
  rw [perimeter_def, Finset.sum_congr rfl fun j _ ↦ h j i, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

/-- In a nonempty equilateral `n`-gon (`[NeZero n]`), every edge has length `poly.perimeter / n`. -/
theorem IsEquilateral.edgeLength_eq_perimeter_div [NeZero n] {poly : Polygon P n}
    (h : poly.IsEquilateral) (i : Fin n) :
    poly.edgeLength i = poly.perimeter / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [eq_div_iff hn, mul_comm]
  exact h.mul_edgeLength_eq_perimeter i

/-- Cyclic vertex relabelling preserves and reflects equilaterality. -/
@[simp]
theorem isEquilateral_rotate_iff (poly : Polygon P n) :
    poly.rotate.IsEquilateral ↔ poly.IsEquilateral := by
  simp only [isEquilateral_iff, edgeLength_rotate]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ h _ _⟩
  have hij := h ((finRotate n).symm i) ((finRotate n).symm j)
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hij

/-- Reversing vertex cyclic order preserves and reflects equilaterality. -/
@[simp]
theorem isEquilateral_reverse_iff (poly : Polygon P n) :
    poly.reverse.IsEquilateral ↔ poly.IsEquilateral := by
  let e : Fin n ≃ Fin n := (finRotate n).trans (Equiv.neg (Fin n))
  have he : ∀ k : Fin n, -finRotate n k = e k := fun _ ↦ rfl
  simp only [isEquilateral_iff, edgeLength_reverse, he]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ h _ _⟩
  have hij := h (e.symm i) (e.symm j)
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hij

/-- Isometric images preserve equilaterality of polygons. -/
theorem IsEquilateral.map_isometry [PseudoMetricSpace P'] {poly : Polygon P n}
    (h : poly.IsEquilateral) {f : P → P'} (hf : Isometry f) :
    (poly.map f).IsEquilateral := by
  intro i j
  simp only [edgeLength_def, map_apply, hf.dist_eq]
  exact h i j

end Equilateral

section Cospherical

variable {P P' : Type*} {n : ℕ} [MetricSpace P]

/-- A polygon is cospherical if its vertex set `poly.vertexSet` is cospherical (equidistant from a
common center). -/
def IsCospherical (poly : Polygon P n) : Prop := EuclideanGeometry.Cospherical poly.vertexSet

/-- Characterization of `Polygon.IsCospherical` via `EuclideanGeometry.Cospherical` on
`poly.vertexSet`. -/
@[grind =]
theorem isCospherical_iff {poly : Polygon P n} :
    poly.IsCospherical ↔ EuclideanGeometry.Cospherical poly.vertexSet := Iff.rfl

/-- Cyclic vertex relabelling preserves and reflects cosphericality. -/
@[simp]
theorem isCospherical_rotate_iff (poly : Polygon P n) :
    poly.rotate.IsCospherical ↔ poly.IsCospherical := by
  rw [isCospherical_iff, vertexSet_rotate, ← isCospherical_iff]

/-- Reversing vertex cyclic order preserves and reflects cosphericality. -/
@[simp]
theorem isCospherical_reverse_iff (poly : Polygon P n) :
    poly.reverse.IsCospherical ↔ poly.IsCospherical := by
  rw [isCospherical_iff, vertexSet_reverse, ← isCospherical_iff]

/-- Isometric images preserve cosphericality of polygons. -/
theorem IsCospherical.map_isometry [MetricSpace P'] {poly : Polygon P n}
    (h : poly.IsCospherical) {f : P → P'} (hf : Isometry f) :
    (poly.map f).IsCospherical := by
  rw [isCospherical_iff, vertexSet_map]
  exact hf.cospherical h

end Cospherical

end Polygon

namespace Affine.Triangle

/-- The `3`-gon associated to an affine triangle in a normed affine torsor is equilateral as a
polygon if and only if the triangle is equilateral as a simplex. -/
theorem toPolygon_isEquilateral_iff {R V P : Type*} [Ring R] [SeminormedAddCommGroup V]
    [PseudoMetricSpace P] [Module R V] [NormedAddTorsor V P] (t : Affine.Triangle R P) :
    t.toPolygon.IsEquilateral ↔ t.Equilateral := by
  rw [Polygon.isEquilateral_iff, t.equilateral_iff_dist_01_eq_02_and_dist_01_eq_12]
  have he0 : t.toPolygon.edgeLength 0 = dist (t.points 0) (t.points 1) := rfl
  have he1 : t.toPolygon.edgeLength 1 = dist (t.points 1) (t.points 2) := rfl
  have he2 : t.toPolygon.edgeLength 2 = dist (t.points 0) (t.points 2) :=
    dist_comm (t.points 2) (t.points 0)
  refine ⟨fun h ↦ ⟨by rw [← he0, ← he2]; exact h 0 2, by rw [← he0, ← he1]; exact h 0 1⟩, ?_⟩
  rintro ⟨h02, h01⟩ i j
  have hi : t.toPolygon.edgeLength i = dist (t.points 0) (t.points 1) := by
    fin_cases i <;> simp [he0, he1, he2, h01.symm, h02.symm]
  have hj : t.toPolygon.edgeLength j = dist (t.points 0) (t.points 1) := by
    fin_cases j <;> simp [he0, he1, he2, h01.symm, h02.symm]
  exact hi.trans hj.symm

/-- Every affine triangle in a Euclidean affine space converts to a cospherical `3`-gon. -/
theorem toPolygon_isCospherical {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) :
    t.toPolygon.IsCospherical := by
  rw [Polygon.isCospherical_iff, Polygon.vertexSet_def,
    EuclideanGeometry.cospherical_iff_exists_sphere]
  exact ⟨t.circumsphere, t.circumsphere_unique_dist_eq.1.2⟩

end Affine.Triangle

namespace Polygon

/-! ### Non-vacuity separation witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- Non-square planar rhombus in `ℝ²` with vertices `(2, 0), (0, 1), (-2, 0), (0, -1)`, all four
edges of length `√5`, witnessing an equilateral `4`-gon that is not cospherical. -/
noncomputable def planarRhombus : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[2, 0], !₂[0, 1], !₂[-2, 0], !₂[0, -1]]⟩

/-- Definitional unfolding of `Polygon.planarRhombus`. -/
theorem planarRhombus_def :
    planarRhombus = ⟨![!₂[2, 0], !₂[0, 1], !₂[-2, 0], !₂[0, -1]]⟩ := rfl

/-- Vertex `0` of `Polygon.planarRhombus` is `(2, 0)`. -/
@[simp, grind =]
theorem planarRhombus_zero : planarRhombus 0 = !₂[2, 0] := rfl

/-- Vertex `1` of `Polygon.planarRhombus` is `(0, 1)`. -/
@[simp, grind =]
theorem planarRhombus_one : planarRhombus 1 = !₂[0, 1] := rfl

/-- Vertex `2` of `Polygon.planarRhombus` is `(-2, 0)`. -/
@[simp, grind =]
theorem planarRhombus_two : planarRhombus 2 = !₂[-2, 0] := rfl

/-- Vertex `3` of `Polygon.planarRhombus` is `(0, -1)`. -/
@[simp, grind =]
theorem planarRhombus_three : planarRhombus 3 = !₂[0, -1] := rfl

/-- Every edge of `Polygon.planarRhombus` has Euclidean length `√5`. -/
theorem edgeLength_planarRhombus (i : Fin 4) :
    planarRhombus.edgeLength i = Real.sqrt 5 := by
  have hsq : planarRhombus.edgeLength i ^ 2 = Real.sqrt 5 ^ 2 := by
    rw [Real.sq_sqrt (by positivity), edgeLength_def, dist_eq_norm,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          finRotate_apply, Fin.reduceAdd, planarRhombus_zero, planarRhombus_one,
          planarRhombus_two, planarRhombus_three, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num
  exact (sq_eq_sq₀ (planarRhombus.edgeLength_nonneg i) (by positivity)).mp hsq

/-- `Polygon.planarRhombus` is equilateral. -/
theorem isEquilateral_planarRhombus : planarRhombus.IsEquilateral := fun i j ↦ by
  rw [edgeLength_planarRhombus, edgeLength_planarRhombus]

/-- `Polygon.planarRhombus` is not cospherical. -/
theorem not_isCospherical_planarRhombus : ¬ planarRhombus.IsCospherical := by
  rintro ⟨c, r, hr⟩
  have h0 : ‖planarRhombus 0 - c‖ ^ 2 = r ^ 2 := by
    rw [← dist_eq_norm, hr _ (planarRhombus.apply_mem_vertexSet 0)]
  have h1 : ‖planarRhombus 1 - c‖ ^ 2 = r ^ 2 := by
    rw [← dist_eq_norm, hr _ (planarRhombus.apply_mem_vertexSet 1)]
  have h2 : ‖planarRhombus 2 - c‖ ^ 2 = r ^ 2 := by
    rw [← dist_eq_norm, hr _ (planarRhombus.apply_mem_vertexSet 2)]
  have h3 : ‖planarRhombus 3 - c‖ ^ 2 = r ^ 2 := by
    rw [← dist_eq_norm, hr _ (planarRhombus.apply_mem_vertexSet 3)]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h0 h1 h2 h3
  simp only [planarRhombus_zero, planarRhombus_one, planarRhombus_two, planarRhombus_three,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 h3
  linarith

/-- Non-square planar rectangle in `ℝ²` with vertices `(1, 2), (-1, 2), (-1, -2), (1, -2)`
inscribed in the circle of radius `√5` around the origin, witnessing a cospherical `4`-gon that is
not equilateral. -/
noncomputable def planarRectangleOneTwo : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[1, 2], !₂[-1, 2], !₂[-1, -2], !₂[1, -2]]⟩

/-- Definitional unfolding of `Polygon.planarRectangleOneTwo`. -/
theorem planarRectangleOneTwo_def :
    planarRectangleOneTwo = ⟨![!₂[1, 2], !₂[-1, 2], !₂[-1, -2], !₂[1, -2]]⟩ := rfl

/-- Vertex `0` of `Polygon.planarRectangleOneTwo` is `(1, 2)`. -/
@[simp, grind =]
theorem planarRectangleOneTwo_zero : planarRectangleOneTwo 0 = !₂[1, 2] := rfl

/-- Vertex `1` of `Polygon.planarRectangleOneTwo` is `(-1, 2)`. -/
@[simp, grind =]
theorem planarRectangleOneTwo_one : planarRectangleOneTwo 1 = !₂[-1, 2] := rfl

/-- Vertex `2` of `Polygon.planarRectangleOneTwo` is `(-1, -2)`. -/
@[simp, grind =]
theorem planarRectangleOneTwo_two : planarRectangleOneTwo 2 = !₂[-1, -2] := rfl

/-- Vertex `3` of `Polygon.planarRectangleOneTwo` is `(1, -2)`. -/
@[simp, grind =]
theorem planarRectangleOneTwo_three : planarRectangleOneTwo 3 = !₂[1, -2] := rfl

/-- The edges of `Polygon.planarRectangleOneTwo` have Euclidean lengths `2, 4, 2, 4`. -/
theorem edgeLength_planarRectangleOneTwo (i : Fin 4) :
    planarRectangleOneTwo.edgeLength i = ![2, 4, 2, 4] i := by
  refine (sq_eq_sq₀ (planarRectangleOneTwo.edgeLength_nonneg i)
    (by fin_cases i <;> norm_num)).mp ?_
  rw [edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        finRotate_apply, Fin.reduceAdd, planarRectangleOneTwo_zero, planarRectangleOneTwo_one,
        planarRectangleOneTwo_two, planarRectangleOneTwo_three, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num

/-- `Polygon.planarRectangleOneTwo` is cospherical (inscribed in the origin-centered circle of
radius `√5`). -/
theorem isCospherical_planarRectangleOneTwo : planarRectangleOneTwo.IsCospherical := by
  refine ⟨0, Real.sqrt 5, ?_⟩
  rintro p ⟨i, rfl⟩
  have hsq : dist (planarRectangleOneTwo i) 0 ^ 2 = Real.sqrt 5 ^ 2 := by
    rw [Real.sq_sqrt (by positivity), dist_zero_right, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          planarRectangleOneTwo_zero, planarRectangleOneTwo_one, planarRectangleOneTwo_two,
          planarRectangleOneTwo_three, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

/-- `Polygon.planarRectangleOneTwo` is not equilateral (adjacent side lengths `2` and `4`). -/
theorem not_isEquilateral_planarRectangleOneTwo : ¬ planarRectangleOneTwo.IsEquilateral := by
  intro h
  have h01 := h 0 1
  simp only [edgeLength_planarRectangleOneTwo, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  norm_num at h01

end PlanarWitnesses

end Polygon
