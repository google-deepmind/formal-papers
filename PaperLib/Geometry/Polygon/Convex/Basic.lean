module

public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.SignedArea
public import TauCeti.Geometry.Polygon.Simple

/-!
# Oriented Edge Half-Planes, Positive Convexity, and Simplicity

Oriented closed and open left edge half-planes, weak and strict positive convexity, simplicity,
Jordan-curve boundaries, and strict signed-area positivity for polygons in oriented Euclidean
planes:

* **Oriented edge half-planes and positive convexity**: `Polygon.closedEdgeHalfPlane`,
  `Polygon.openEdgeHalfPlane`, `Polygon.interior_closedEdgeHalfPlane_eq_openEdgeHalfPlane`,
  `Polygon.IsWeaklyPosConvex`, and `Polygon.IsStrictlyPosConvex` with cyclic, reversal, and
  positive-determinant affine transport symmetries, convexity, and closedness/openness.
* **Local turn positivity, simplicity, and signed area positivity**: every strictly positively
  convex polygon is weakly positively convex, vertex-injective, vertex-nondegenerate, and simple
  (`Polygon.IsSimple`) with Jordan-curve boundary and `0 < poly.signedArea o`, characterizing
  `Affine.Triangle.toPolygon`.

## Main declarations

* `Polygon.closedEdgeHalfPlane`, `Polygon.openEdgeHalfPlane`,
  `Polygon.convex_closedEdgeHalfPlane`, `Polygon.convex_openEdgeHalfPlane`,
  `Polygon.isClosed_closedEdgeHalfPlane`, `Polygon.isOpen_openEdgeHalfPlane`,
  `Polygon.interior_closedEdgeHalfPlane_eq_openEdgeHalfPlane`, `Polygon.IsWeaklyPosConvex`,
  `Polygon.IsStrictlyPosConvex`, `Polygon.IsStrictlyPosConvex.isStrictlyPosConvex_map_affineMap`,
  `Polygon.hull_subset_iInter_closedEdgeHalfPlane`.
* `Polygon.IsStrictlyPosConvex.areaForm_edgeVec_pos`,
  `Polygon.IsStrictlyPosConvex.hasNondegenerateVertices`,
  `Polygon.IsStrictlyPosConvex.isWeaklyPosConvex`, `Polygon.IsStrictlyPosConvex.injective`,
  `Polygon.IsStrictlyPosConvex.isSimple`, `Polygon.IsStrictlyPosConvex.isJordanCurve_boundary`,
  `Polygon.IsStrictlyPosConvex.signedArea_pos`, `Affine.Triangle.toPolygon_isStrictlyPosConvex_iff`.

## References

* Marko Slapar, *Polynomial convexity with degree bounds*, arXiv:2403.14529 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Module Set
open scoped RealInnerProductSpace

namespace Polygon

/-! ### Section 1: Oriented Edge Half-Planes and Positively Convex Polygons -/

section HalfPlanes

variable {E P : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

section Affine

variable [AddTorsor E P]

/-- Closed left half-plane `{x : P | 0 ≤ o.areaForm (poly.edgeVec i) (x -ᵥ poly i)}` of edge `i`. -/
def closedEdgeHalfPlane (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) (i : Fin n) : Set P :=
  {x : P | 0 ≤ o.areaForm (poly.edgeVec i) (x -ᵥ poly i)}

/-- Definitional unfolding of `Polygon.closedEdgeHalfPlane`. -/
theorem closedEdgeHalfPlane_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) (i : Fin n) :
    poly.closedEdgeHalfPlane o i = {x : P | 0 ≤ o.areaForm (poly.edgeVec i) (x -ᵥ poly i)} := by rfl

/-- Membership criterion for `Polygon.closedEdgeHalfPlane`. -/
@[simp, grind =] theorem mem_closedEdgeHalfPlane_iff {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P n} {i : Fin n} {x : P} :
    x ∈ poly.closedEdgeHalfPlane o i ↔ 0 ≤ o.areaForm (poly.edgeVec i) (x -ᵥ poly i) := Iff.rfl

/-- Starting vertex `poly i` lies in `poly.closedEdgeHalfPlane o i`. -/
theorem apply_mem_closedEdgeHalfPlane_self (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n)
    (i : Fin n) : poly i ∈ poly.closedEdgeHalfPlane o i := by simp

/-- Ending vertex `poly (finRotate n i)` lies in `poly.closedEdgeHalfPlane o i`. -/
theorem apply_finRotate_mem_closedEdgeHalfPlane (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n)
    (i : Fin n) : poly (finRotate n i) ∈ poly.closedEdgeHalfPlane o i := by
  rw [mem_closedEdgeHalfPlane_iff, ← edgeVec_def, o.areaForm_apply_self]

/-- Every edge segment `poly.edgeSet ℝ i` lies in `poly.closedEdgeHalfPlane o i`. -/
theorem edgeSet_subset_closedEdgeHalfPlane (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n)
    (i : Fin n) : poly.edgeSet ℝ i ⊆ poly.closedEdgeHalfPlane o i := by
  rintro _ ⟨t, -, rfl⟩
  rw [mem_closedEdgeHalfPlane_iff, AffineMap.lineMap_apply, vadd_vsub, ← edgeVec_def, map_smul,
    o.areaForm_apply_self, smul_zero]

/-- Cyclic relabelling shifts the edge index of `Polygon.closedEdgeHalfPlane` by `finRotate n`. -/
@[simp]
theorem closedEdgeHalfPlane_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) (i : Fin n) :
    poly.rotate.closedEdgeHalfPlane o i = poly.closedEdgeHalfPlane o (finRotate n i) := by
  ext x; rw [mem_closedEdgeHalfPlane_iff, mem_closedEdgeHalfPlane_iff, edgeVec_rotate, rotate_apply]

/-- Open left half-plane `{x : P | 0 < o.areaForm (poly.edgeVec i) (x -ᵥ poly i)}` of edge `i`. -/
def openEdgeHalfPlane (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) (i : Fin n) : Set P :=
  {x : P | 0 < o.areaForm (poly.edgeVec i) (x -ᵥ poly i)}

/-- Definitional unfolding of `Polygon.openEdgeHalfPlane`. -/
theorem openEdgeHalfPlane_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) (i : Fin n) :
    poly.openEdgeHalfPlane o i = {x : P | 0 < o.areaForm (poly.edgeVec i) (x -ᵥ poly i)} := by rfl

/-- Membership criterion for `Polygon.openEdgeHalfPlane`. -/
@[simp, grind =] theorem mem_openEdgeHalfPlane_iff {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P n} {i : Fin n} {x : P} :
    x ∈ poly.openEdgeHalfPlane o i ↔ 0 < o.areaForm (poly.edgeVec i) (x -ᵥ poly i) := Iff.rfl

/-- Every open edge half-plane is contained in the corresponding closed edge half-plane. -/
theorem openEdgeHalfPlane_subset_closedEdgeHalfPlane (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P n) (i : Fin n) :
    poly.openEdgeHalfPlane o i ⊆ poly.closedEdgeHalfPlane o i :=
  fun _ hx ↦ mem_closedEdgeHalfPlane_iff.mpr (le_of_lt hx)

/-- Cyclic relabelling shifts the edge index of `Polygon.openEdgeHalfPlane` by `finRotate n`. -/
@[simp]
theorem openEdgeHalfPlane_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) (i : Fin n) :
    poly.rotate.openEdgeHalfPlane o i = poly.openEdgeHalfPlane o (finRotate n i) := by
  ext x; rw [mem_openEdgeHalfPlane_iff, mem_openEdgeHalfPlane_iff, edgeVec_rotate, rotate_apply]

private lemma reverse_areaForm_edgeVec_eq (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n)
    (i : Fin n) (x : P) :
    (-o).areaForm (poly.reverse.edgeVec i) (x -ᵥ poly.reverse i) =
      o.areaForm (poly.edgeVec (-finRotate n i)) (x -ᵥ poly (-finRotate n i)) := by
  simp only [edgeVec_reverse, o.areaForm_neg_orientation, LinearMap.neg_apply, map_neg, neg_neg,
    reverse_apply]
  have hv : x -ᵥ poly (-i) = (x -ᵥ poly (-finRotate n i)) - poly.edgeVec (-finRotate n i) := by
    rw [edgeVec_def, Fin.finRotate_neg_finRotate, vsub_sub_vsub_cancel_right]
  rw [hv, map_sub, o.areaForm_apply_self, sub_zero]

/-- A polygon `poly : Polygon P n` is **weakly positively convex** if all its edges are
nondegenerate and every vertex lies in the closed left half-plane of every edge. -/
structure IsWeaklyPosConvex (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) : Prop where
  /-- Every edge of `poly` has distinct endpoints. -/
  hasNondegenerateEdges : poly.HasNondegenerateEdges
  /-- Every vertex `poly k` belongs to the closed left half-plane of every edge `i`. -/
  vertex_mem_closedEdgeHalfPlane : ∀ i k : Fin n, poly k ∈ poly.closedEdgeHalfPlane o i

/-- Characterization of `Polygon.IsWeaklyPosConvex` via nondegenerate edges and closed half-plane
support at all vertices. -/
@[grind =] theorem isWeaklyPosConvex_iff {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n} :
    poly.IsWeaklyPosConvex o ↔
      poly.HasNondegenerateEdges ∧ ∀ i k : Fin n, poly k ∈ poly.closedEdgeHalfPlane o i :=
  ⟨fun h ↦ ⟨h.hasNondegenerateEdges, h.vertex_mem_closedEdgeHalfPlane⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Cyclic vertex relabelling preserves and reflects weak positive convexity. -/
@[simp] theorem isWeaklyPosConvex_rotate_iff (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    poly.rotate.IsWeaklyPosConvex o ↔ poly.IsWeaklyPosConvex o := by
  simp only [isWeaklyPosConvex_iff, HasNondegenerateEdges, rotate_apply, closedEdgeHalfPlane_rotate]
  refine ⟨fun ⟨hnd, hv⟩ ↦ ⟨fun i ↦ ?_, fun i k ↦ ?_⟩,
    fun ⟨hnd, hv⟩ ↦ ⟨fun i ↦ hnd _, fun i k ↦ hv _ _⟩⟩
  · have h1 := hnd ((finRotate n).symm i); rwa [Equiv.apply_symm_apply] at h1
  · have h1 := hv ((finRotate n).symm i) ((finRotate n).symm k)
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1

/-- Reversing vertex cyclic order and negating the plane orientation preserves and reflects weak
positive convexity. -/
@[simp] theorem isWeaklyPosConvex_reverse_neg_orientation_iff (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P n) :
    poly.reverse.IsWeaklyPosConvex (-o) ↔ poly.IsWeaklyPosConvex o := by
  refine ⟨fun ⟨hnd, hv⟩ ↦ ⟨fun i ↦ ?_, fun i k ↦ ?_⟩,
    fun ⟨hnd, hv⟩ ↦ ⟨fun i ↦ ?_, fun i k ↦ ?_⟩⟩
  · have hi := hnd ((finRotate n).symm (-i))
    rw [reverse_apply, reverse_apply, Equiv.apply_symm_apply, neg_neg] at hi
    have hrot : -((finRotate n).symm (-i)) = finRotate n i :=
      neg_injective ((neg_neg _).trans
        ((finRotate n).symm_apply_eq.mpr (Fin.finRotate_neg_finRotate i).symm))
    exact (hrot ▸ hi).symm
  · have hi := hv ((finRotate n).symm (-i)) (-k)
    rwa [mem_closedEdgeHalfPlane_iff, reverse_areaForm_edgeVec_eq, reverse_apply,
      Equiv.apply_symm_apply, neg_neg, neg_neg] at hi
  · have hi := hnd (-finRotate n i)
    rw [Fin.finRotate_neg_finRotate] at hi; rw [reverse_apply, reverse_apply]; exact hi.symm
  · rw [mem_closedEdgeHalfPlane_iff, reverse_areaForm_edgeVec_eq, reverse_apply]
    exact hv _ _

/-- A polygon `poly : Polygon P n` is **strictly positively convex** if `3 ≤ n` and every
non-incident vertex `poly k` (`k ≠ i`, `k ≠ finRotate n i`) lies in `poly.openEdgeHalfPlane o i`. -/
structure IsStrictlyPosConvex (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) : Prop where
  /-- A strictly positively convex polygon has at least `3` vertices. -/
  three_le : 3 ≤ n
  /-- Every non-incident vertex lies strictly to the left of every directed edge. -/
  vertex_mem_openEdgeHalfPlane :
    ∀ i k : Fin n, k ≠ i → k ≠ finRotate n i → poly k ∈ poly.openEdgeHalfPlane o i

/-- Characterization of `Polygon.IsStrictlyPosConvex` via `3 ≤ n` and strict left-half-plane
support at all non-incident vertices. -/
@[grind =] theorem isStrictlyPosConvex_iff {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n} :
    poly.IsStrictlyPosConvex o ↔
      3 ≤ n ∧ ∀ i k : Fin n, k ≠ i → k ≠ finRotate n i → poly k ∈ poly.openEdgeHalfPlane o i :=
  ⟨fun h ↦ ⟨h.three_le, h.vertex_mem_openEdgeHalfPlane⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Cyclic vertex relabelling preserves and reflects strict positive convexity. -/
@[simp] theorem isStrictlyPosConvex_rotate_iff (o : Orientation ℝ E (Fin 2)) (p : Polygon P n) :
    p.rotate.IsStrictlyPosConvex o ↔ p.IsStrictlyPosConvex o := by
  simp only [isStrictlyPosConvex_iff, openEdgeHalfPlane_rotate, rotate_apply]
  refine ⟨fun ⟨hn, hv⟩ ↦ ⟨hn, fun i k hki hkr ↦ ?_⟩,
    fun ⟨hn, hv⟩ ↦ ⟨hn, fun i k hki hkr ↦ hv (finRotate n i) (finRotate n k)
      ((finRotate n).injective.ne hki) ((finRotate n).injective.ne hkr)⟩⟩
  have hmem := hv ((finRotate n).symm i) ((finRotate n).symm k)
    ((finRotate n).symm.injective.ne hki) (fun heq ↦ hkr (by
      have := congrArg (finRotate n) heq
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this))
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hmem

/-- Reversing vertex cyclic order and negating the plane orientation preserves and reflects strict
positive convexity. -/
@[simp] theorem isStrictlyPosConvex_reverse_neg_orientation_iff (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P n) :
    poly.reverse.IsStrictlyPosConvex (-o) ↔ poly.IsStrictlyPosConvex o := by
  refine ⟨fun ⟨hn, hv⟩ ↦ ⟨hn, fun i k hki hkr ↦ ?_⟩,
    fun ⟨hn, hv⟩ ↦ ⟨hn, fun i k hki hkr ↦ ?_⟩⟩
  · have hm := hv ((finRotate n).symm (-i)) (-k)
      (fun heq ↦ hkr (neg_injective ((finRotate n).injective
        (by rw [heq, Equiv.apply_symm_apply, Fin.finRotate_neg_finRotate]))))
      (fun heq ↦ hki (by rw [Equiv.apply_symm_apply, neg_inj] at heq; exact heq))
    rwa [mem_openEdgeHalfPlane_iff, reverse_areaForm_edgeVec_eq, reverse_apply,
      Equiv.apply_symm_apply, neg_neg, neg_neg] at hm
  · rw [mem_openEdgeHalfPlane_iff, reverse_areaForm_edgeVec_eq, reverse_apply]
    exact hv (-finRotate n i) (-k) (fun heq ↦ hkr (neg_injective heq))
      (by rw [Fin.finRotate_neg_finRotate]; exact neg_injective.ne hki)

/-- Any orientation-preserving affine self-map `f : P →ᵃ[ℝ] P` (`0 < LinearMap.det f.linear`)
preserves strict positive convexity. -/
theorem IsStrictlyPosConvex.isStrictlyPosConvex_map_affineMap {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P n} (h : poly.IsStrictlyPosConvex o) {f : P →ᵃ[ℝ] P}
    (hf : 0 < LinearMap.det f.linear) : (poly.map f).IsStrictlyPosConvex o :=
  ⟨h.three_le, fun i k hki hkr ↦ by
    rw [mem_openEdgeHalfPlane_iff, edgeVec_map_affineMap, map_apply, map_apply,
      ← AffineMap.linear_apply_vsub, o.areaForm_comp_linearMap]
    exact mul_pos hf (h.vertex_mem_openEdgeHalfPlane i k hki hkr)⟩

end Affine

section VectorSpace

private noncomputable def edgeHalfPlaneAffineMap (o : Orientation ℝ E (Fin 2)) [AddTorsor E P]
    (poly : Polygon P n) (i : Fin n) : P →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (fun x ↦ o.areaForm (poly.edgeVec i) (x -ᵥ poly i))
    (o.areaForm (poly.edgeVec i)) (poly i) fun x ↦ by simp

private lemma edgeHalfPlaneAffineMap_lineMap (o : Orientation ℝ E (Fin 2)) [AddTorsor E P]
    (poly : Polygon P n) (i : Fin n) (s : ℝ) :
    edgeHalfPlaneAffineMap o poly i (AffineMap.lineMap (poly i) (poly (finRotate n i)) s) = 0 := by
  change o.areaForm (poly.edgeVec i)
    (AffineMap.lineMap (poly i) (poly (finRotate n i)) s -ᵥ poly i) = 0
  rw [AffineMap.lineMap_apply, vadd_vsub, ← edgeVec_def, map_smul, o.areaForm_apply_self,
    smul_zero]

/-- Every closed edge half-plane in `E` is convex over `ℝ`. -/
theorem convex_closedEdgeHalfPlane (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (i : Fin n) :
    Convex ℝ (poly.closedEdgeHalfPlane o i) :=
  (convex_Ici 0).affine_preimage (edgeHalfPlaneAffineMap o poly i)

/-- Every open edge half-plane in `E` is convex over `ℝ`. -/
theorem convex_openEdgeHalfPlane (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (i : Fin n) :
    Convex ℝ (poly.openEdgeHalfPlane o i) :=
  (convex_Ioi 0).affine_preimage (edgeHalfPlaneAffineMap o poly i)

/-- For any weakly positively convex polygon `poly : Polygon E n`, `poly.hull ℝ` lies in the
intersection of all closed edge half-planes. -/
theorem hull_subset_iInter_closedEdgeHalfPlane {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsWeaklyPosConvex o) :
    poly.hull ℝ ⊆ ⋂ i : Fin n, poly.closedEdgeHalfPlane o i := by
  rw [hull_def]
  refine convexHull_min ?_ (convex_iInter (poly.convex_closedEdgeHalfPlane o))
  rintro _ ⟨k, rfl⟩
  exact mem_iInter.mpr fun i ↦ h.vertex_mem_closedEdgeHalfPlane i k

end VectorSpace

section Metric

variable [MetricSpace P] [NormedAddTorsor E P]

private lemma continuous_areaForm_vsub (o : Orientation ℝ E (Fin 2)) (u : E) (p : P) :
    Continuous (fun x : P ↦ o.areaForm u (x -ᵥ p)) := by
  have heq : (fun x : P ↦ o.areaForm u (x -ᵥ p)) =
      fun x : P ↦ ⟪o.rightAngleRotation u, x -ᵥ p⟫ :=
    funext fun _ ↦ (o.inner_rightAngleRotation_left u _).symm
  exact heq ▸ continuous_const.inner (continuous_id.vsub continuous_const)

/-- Every closed edge half-plane in a Euclidean affine plane is closed. -/
theorem isClosed_closedEdgeHalfPlane (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n)
    (i : Fin n) : IsClosed (poly.closedEdgeHalfPlane o i) :=
  isClosed_le continuous_const (continuous_areaForm_vsub o _ _)

/-- Every open edge half-plane in a Euclidean affine plane is open. -/
theorem isOpen_openEdgeHalfPlane (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) (i : Fin n) :
    IsOpen (poly.openEdgeHalfPlane o i) :=
  isOpen_lt continuous_const (continuous_areaForm_vsub o _ _)

/-- When edge `i` is nondegenerate, `interior (poly.closedEdgeHalfPlane o i)` equals
`poly.openEdgeHalfPlane o i`. -/
theorem interior_closedEdgeHalfPlane_eq_openEdgeHalfPlane (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P n) {i : Fin n} (hi : poly i ≠ poly (finRotate n i)) :
    interior (poly.closedEdgeHalfPlane o i) = poly.openEdgeHalfPlane o i := by
  refine Subset.antisymm ?_ ((poly.isOpen_openEdgeHalfPlane o i).subset_interior_iff.mpr
    (poly.openEdgeHalfPlane_subset_closedEdgeHalfPlane o i))
  have he : poly.edgeVec i ≠ 0 := by rw [edgeVec_def, vsub_ne_zero]; exact hi.symm
  set v : E := o.rightAngleRotation (poly.edgeVec i)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (by simp [v, he])
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  rw [mem_openEdgeHalfPlane_iff]
  refine (mem_closedEdgeHalfPlane_iff.mp (hball (Metric.mem_ball_self hε))).lt_of_ne' fun hzero ↦ ?_
  set δ : ℝ := ε / (2 * ‖v‖)
  have hδ : 0 < δ := by positivity
  have hy_mem : (-δ • v) +ᵥ x ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_vadd_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
    have hmul : δ * ‖v‖ = ε / 2 := by dsimp [δ]; field_simp
    linarith
  have hy_nonneg := hball hy_mem
  rw [mem_closedEdgeHalfPlane_iff, vadd_vsub_assoc, map_add, hzero, add_zero,
    ← o.inner_rightAngleRotation_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hy_nonneg
  nlinarith [sq_pos_of_pos hv_pos]

end Metric

end HalfPlanes

/-! ### Section 2: Local Turn Positivity, Simplicity, and Strict Area Positivity -/

section SimplicityAndArea

variable {E P : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

private lemma finRotate_finRotate_ne_self_of_three_le (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  have : NeZero n := ⟨by omega⟩
  simpa only [finRotate_apply] using TauCeti.add_one_add_one_ne_self hn i

private lemma finRotate_ne_self_of_three_le (hn : 3 ≤ n) (i : Fin n) :
    finRotate n i ≠ i := by
  have : NeZero n := ⟨by omega⟩
  simpa only [finRotate_apply] using TauCeti.add_one_ne_self (by omega) i

section Affine

variable [AddTorsor E P]

/-- Consecutive directed edges of a strictly positively convex polygon turn strictly left. -/
theorem IsStrictlyPosConvex.areaForm_edgeVec_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (h : poly.IsStrictlyPosConvex o) (i : Fin n) :
    0 < o.areaForm (poly.edgeVec i) (poly.edgeVec (finRotate n i)) := by
  have hmem := h.vertex_mem_openEdgeHalfPlane i (finRotate n (finRotate n i))
    (finRotate_finRotate_ne_self_of_three_le h.three_le i)
    (finRotate_ne_self_of_three_le h.three_le (finRotate n i))
  have hvsub : poly (finRotate n (finRotate n i)) -ᵥ poly i =
      poly.edgeVec (finRotate n i) + poly.edgeVec i := by
    rw [edgeVec_def, edgeVec_def, vsub_add_vsub_cancel]
  rwa [mem_openEdgeHalfPlane_iff, hvsub, map_add, o.areaForm_apply_self, add_zero] at hmem

/-- Every strictly positively convex polygon is weakly positively convex. -/
theorem IsStrictlyPosConvex.isWeaklyPosConvex {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (h : poly.IsStrictlyPosConvex o) : poly.IsWeaklyPosConvex o := by
  refine ⟨fun i heq ↦ ?_, fun i k ↦ ?_⟩
  · have hpos := h.areaForm_edgeVec_pos i
    rw [edgeVec_def, heq, vsub_self, map_zero, LinearMap.zero_apply] at hpos
    exact lt_irrefl 0 hpos
  · by_cases hki : k = i; · exact hki ▸ poly.apply_mem_closedEdgeHalfPlane_self o i
    by_cases hkr : k = finRotate n i; · exact hkr ▸ poly.apply_finRotate_mem_closedEdgeHalfPlane o i
    exact poly.openEdgeHalfPlane_subset_closedEdgeHalfPlane o i
      (h.vertex_mem_openEdgeHalfPlane i k hki hkr)

/-- Consecutive vertex triples in a strictly positively convex polygon are affinely independent. -/
theorem IsStrictlyPosConvex.hasNondegenerateVertices [NeZero n] {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P n} (h : poly.IsStrictlyPosConvex o) :
    poly.HasNondegenerateVertices ℝ := by
  intro i
  have hn : 3 ≤ n := h.three_le
  have h1 : finRotate n i = i + 1 := finRotate_apply i
  have h2 : finRotate n (finRotate n i) = i + 2 := by
    rw [h1, finRotate_apply, add_assoc]
    exact congrArg (i + ·) (Fin.ext (by
      simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega),
        Nat.mod_eq_of_lt (show 2 < n by omega)]))
  refine (o.areaForm_ne_zero_iff_affineIndependent _ _ _).mp ?_
  have heq : poly (i + 2) -ᵥ poly i = poly.edgeVec (finRotate n i) + poly.edgeVec i := by
    rw [← h2, edgeVec_def, edgeVec_def, vsub_add_vsub_cancel]
  rw [← h1, ← edgeVec_def, heq, map_add, o.areaForm_apply_self, add_zero]
  exact (h.areaForm_edgeVec_pos i).ne'

/-- All `n` vertices of a strictly positively convex polygon are pairwise distinct. -/
theorem IsStrictlyPosConvex.injective {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (h : poly.IsStrictlyPosConvex o) : Function.Injective poly := by
  intro i j hij
  by_contra hne
  by_cases hjr : j = finRotate n i
  · exact h.isWeaklyPosConvex.hasNondegenerateEdges i (hjr ▸ hij)
  · have hpos := h.vertex_mem_openEdgeHalfPlane i j (Ne.symm hne) hjr
    rw [mem_openEdgeHalfPlane_iff, hij, vsub_self, map_zero] at hpos
    exact lt_irrefl 0 hpos

/-- **Simplicity of strictly positively convex polygons**: every strictly positively convex polygon
is simple over `ℝ`. -/
theorem IsStrictlyPosConvex.isSimple {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (h : poly.IsStrictlyPosConvex o) : poly.IsSimple ℝ := by
  have hw := h.isWeaklyPosConvex
  refine ⟨hw.hasNondegenerateEdges, fun i j x hij hxi hxj ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := hxi
  obtain ⟨t, ht, hxt⟩ := hxj
  let φ : P →ᵃ[ℝ] ℝ := edgeHalfPlaneAffineMap o poly i
  have hφ_i : φ (AffineMap.lineMap (poly i) (poly (finRotate n i)) s) = 0 :=
    edgeHalfPlaneAffineMap_lineMap o poly i s
  have h0 : 0 = (1 - t) * φ (poly j) + t * φ (poly (finRotate n j)) := by
    rw [← hφ_i, ← hxt, φ.apply_lineMap, AffineMap.lineMap_apply_ring']; ring
  have hnj : 0 ≤ φ (poly j) := hw.vertex_mem_closedEdgeHalfPlane i j
  have hnjr : 0 ≤ φ (poly (finRotate n j)) := hw.vertex_mem_closedEdgeHalfPlane i (finRotate n j)
  have ht0 := ht.1; have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  by_cases hj_rot : j = finRotate n i
  · subst hj_rot
    have hpos : 0 < φ (poly (finRotate n (finRotate n i))) :=
      h.vertex_mem_openEdgeHalfPlane i _ (finRotate_finRotate_ne_self_of_three_le h.three_le i)
        (finRotate_ne_self_of_three_le h.three_le _)
    exact Or.inl ⟨rfl, by rw [← hxt, show t = 0 by nlinarith, AffineMap.lineMap_apply_zero]⟩
  · by_cases hi_rot : i = finRotate n j
    · subst hi_rot
      have hpos : 0 < φ (poly j) := h.vertex_mem_openEdgeHalfPlane _ j
        (finRotate_ne_self_of_three_le h.three_le j).symm
        (fun heq ↦ finRotate_finRotate_ne_self_of_three_le h.three_le j heq.symm)
      exact Or.inr ⟨rfl, by rw [← hxt, show t = 1 by nlinarith, AffineMap.lineMap_apply_one]⟩
    · have hpos_j : 0 < φ (poly j) := h.vertex_mem_openEdgeHalfPlane i j hij.symm hj_rot
      have hpos_jr : 0 < φ (poly (finRotate n j)) := h.vertex_mem_openEdgeHalfPlane i _
        (Ne.symm hi_rot) ((finRotate n).injective.ne hij.symm)
      exfalso; rcases eq_or_lt_of_le ht0 with rfl | htp <;> nlinarith

/-- **Strict signed-area positivity**: `0 < poly.signedArea o` for every strictly positively convex
polygon `poly`. -/
theorem IsStrictlyPosConvex.signedArea_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (h : poly.IsStrictlyPosConvex o) : 0 < poly.signedArea o := by
  have hn3 : 3 ≤ n := h.three_le
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  rw [poly.signedArea_eq_sum_vertex o i₀]
  have hterm_eq : ∀ i : Fin n,
      o.areaForm (poly i -ᵥ poly i₀) (poly (finRotate n i) -ᵥ poly i₀) =
        o.areaForm (poly.edgeVec i) (poly i₀ -ᵥ poly i) := fun i ↦ by
    have hv : poly (finRotate n i) -ᵥ poly i₀ = poly.edgeVec i + (poly i -ᵥ poly i₀) := by
      rw [edgeVec_def, vsub_add_vsub_cancel]
    rw [hv, map_add, o.areaForm_apply_self, add_zero, ← neg_vsub_eq_vsub_rev (poly i) (poly i₀),
      map_neg, o.areaForm_swap]
  simp_rw [hterm_eq]
  refine mul_pos (by positivity) (Finset.sum_pos'
    (fun i _ ↦ h.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i i₀)
    ⟨i₁, Finset.mem_univ _, h.vertex_mem_openEdgeHalfPlane i₁ i₀ (by simp [i₀, i₁, Fin.ext_iff])
      (by rw [finRotate_apply]; intro heq
          simp [i₀, i₁, Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt (show 2 < n by omega)] at heq)⟩)

end Affine

/-- The boundary of a strictly positively convex polygon in a Euclidean plane is a Jordan curve. -/
theorem IsStrictlyPosConvex.isJordanCurve_boundary [MetricSpace P] [NormedAddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n} (h : poly.IsStrictlyPosConvex o) :
    TauCeti.IsJordanCurve (poly.boundary ℝ) := by
  have : NeZero n := ⟨by have := h.three_le; omega⟩
  exact h.isSimple.isJordanCurve_boundary

end SimplicityAndArea

end Polygon

namespace Affine.Triangle

open Module

/-- The `3`-gon of an affine triangle `t` is strictly positively convex iff
`0 < t.toPolygon.signedArea o`. -/
theorem toPolygon_isStrictlyPosConvex_iff {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [AddTorsor E P]
    (o : Orientation ℝ E (Fin 2)) (t : Affine.Triangle ℝ P) :
    t.toPolygon.IsStrictlyPosConvex o ↔ 0 < t.toPolygon.signedArea o := by
  refine ⟨fun h ↦ h.signedArea_pos, fun hpos ↦ ⟨le_rfl, fun i k hki hkr ↦ ?_⟩⟩
  rw [Polygon.signedArea_three] at hpos
  have h012 : 0 < o.areaForm (t.points 1 -ᵥ t.points 0) (t.points 2 -ᵥ t.points 0) :=
    pos_of_mul_pos_right hpos (by positivity)
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  all_goals try exact (hki rfl).elim
  all_goals try exact (hkr rfl).elim
  · exact h012
  · change 0 < o.areaForm (t.points 2 -ᵥ t.points 1) (t.points 0 -ᵥ t.points 1)
    rwa [← vsub_sub_vsub_cancel_right (t.points 2) (t.points 1) (t.points 0),
      ← neg_vsub_eq_vsub_rev (t.points 1) (t.points 0), map_sub, LinearMap.sub_apply, map_neg,
      map_neg, o.areaForm_apply_self, neg_zero, sub_zero,
      o.areaForm_swap (t.points 2 -ᵥ t.points 0), neg_neg]
  · change 0 < o.areaForm (t.points 0 -ᵥ t.points 2) (t.points 1 -ᵥ t.points 2)
    rwa [← neg_vsub_eq_vsub_rev (t.points 2) (t.points 0),
      ← vsub_sub_vsub_cancel_right (t.points 1) (t.points 2) (t.points 0), map_neg,
      LinearMap.neg_apply, map_sub, o.areaForm_apply_self, sub_zero,
      o.areaForm_swap (t.points 2 -ᵥ t.points 0), neg_neg]

end Affine.Triangle
