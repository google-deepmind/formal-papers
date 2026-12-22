module

public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Geometry.Polygon.Pick
public import PaperLib.Geometry.Polygon.Triangulation

import PaperLib.Geometry.Polygon.LatticeTriangle
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Pick's Theorem for General Simple Lattice Polygons

This module proves Pick's area theorem for arbitrary (not necessarily convex) simple lattice
polygons in `EuclideanSpace ℝ (Fin 2)` (and `ℂ`) under standard Lean axioms, bridging
`PaperLib.Geometry.Polygon.Pick`, `PaperLib.Geometry.Polygon.LatticeTriangle`,
`PaperLib.Geometry.Polygon.OrientedArea`, and `PaperLib.Geometry.Polygon.Triangulation`:

1. **Boundedness and lattice-point decomposition**: `Polygon.isBounded_enclosedRegion` and
   `Polygon.ncard_latticePoints_enclosedRegion` decompose the total lattice-point count in
   `poly.enclosedRegion` into interior (`poly.openEnclosedRegion`) plus boundary
   (`poly.boundary ℝ`) lattice points.
2. **Pick's theorem for general simple lattice polygons**: strong induction on `n ≥ 3` along
   internal diagonals (`Polygon.IsPositivelyOriented.exists_internalDiagonal`) from the triangle
   base case `Polygon.pick_latticeTriangle_interior`, combined with orientation reversal via
   `Polygon.IsSimple.isPositivelyOriented_or_reverse`, yields
   `Polygon.pick_theorem_enclosedRegion_int_of_isPositivelyOriented`,
   `Polygon.IsSimple.pick_theorem_enclosedRegion_int`,
   `Polygon.IsSimple.pick_theorem_enclosedRegion`,
   `Polygon.IsSimple.pick_theorem_enclosedRegion_total`, and
   `Polygon.IsSimple.pick_theorem_closedRegion`.
3. **Non-convex positive and non-lattice sharpness witnesses**: `Polygon.latticeDartPolygon`
   (`(0, 0), (4, 0), (1, 1), (0, 4)`) is simple, lattice, and non-convex with area `4`, `I = 0`,
   `B = 10`; `Polygon.dartPolygon_fails_pick` shows the non-lattice simple dart fails Pick's
   formula (`1 ≠ 0 + 5 / 2 - 1`).

## Main declarations

* `Polygon.isBounded_enclosedRegion`, `Polygon.ncard_latticePoints_enclosedRegion`.
* `Polygon.pick_theorem_enclosedRegion_int_of_isPositivelyOriented`,
  `Polygon.IsSimple.pick_theorem_enclosedRegion_int`,
  `Polygon.IsSimple.pick_theorem_enclosedRegion`,
  `Polygon.IsSimple.pick_theorem_enclosedRegion_total`,
  `Polygon.IsSimple.pick_theorem_closedRegion`.
* `Polygon.latticeDartPolygon`, `Polygon.latticeDartPolygon_def`, `Polygon.latticeDartPolygon_zero`,
  `Polygon.latticeDartPolygon_one`, `Polygon.latticeDartPolygon_two`,
  `Polygon.latticeDartPolygon_three`, `Polygon.isSimple_latticeDartPolygon`,
  `Polygon.isLatticePolygon_latticeDartPolygon`, `Polygon.not_isWeaklyPosConvex_latticeDartPolygon`,
  `Polygon.measureReal_enclosedRegion_latticeDartPolygon`,
  `Polygon.ncard_latticePoints_openEnclosedRegion_latticeDartPolygon`,
  `Polygon.ncard_latticePoints_boundary_latticeDartPolygon`.
* `Polygon.ncard_latticePoints_openEnclosedRegion_dartPolygon`,
  `Polygon.ncard_latticePoints_boundary_dartPolygon`, `Polygon.dartPolygon_fails_pick`.

## References

* Mizan R. Khan, Riaz R. Khan, *To count clean triangles we count on $imph(n)$*,
  arXiv:2012.11081 (2020) (source licensed under CC BY 4.0).
-/

public section

open Set MeasureTheory EuclideanGeometry AlgebraicGeometry TauCeti
open scoped EuclideanGeometry

namespace Polygon

/-! ### Section 1: Boundedness and Lattice-Point Decomposition of Enclosed Regions -/

section LatticeDecomposition

/-- The closed Jordan enclosed region `poly.enclosedRegion` of any planar polygon in
`EuclideanSpace ℝ (Fin 2)` is bounded. -/
theorem isBounded_enclosedRegion {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    Bornology.IsBounded poly.enclosedRegion := by
  let polyC : Polygon ℂ n := poly.map planeToComplexL2
  have him : poly.enclosedRegion = planeToComplexL2.symm '' polyC.closedRegion := by
    rw [poly.enclosedRegion_eq_preimage_filledHull, ← closedRegion_def]
    ext x; simp only [mem_preimage, mem_image]
    exact ⟨fun hx ↦ ⟨planeToComplexL2 x, hx, planeToComplexL2.symm_apply_apply x⟩,
      fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa using hz⟩
  exact him ▸ planeToComplexL2.symm.lipschitzWith.isBounded_image
    polyC.isCompact_closedRegion.isBounded

/-- The total lattice-point count in `poly.enclosedRegion` splits as the sum of the interior
lattice-point count in `poly.openEnclosedRegion` and the boundary lattice-point count in
`poly.boundary ℝ`. -/
theorem ncard_latticePoints_enclosedRegion {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (latticePoints poly.enclosedRegion).ncard =
      (latticePoints poly.openEnclosedRegion).ncard + (latticePoints (poly.boundary ℝ)).ncard := by
  have hfin := finite_latticePoints_of_isBounded (isBounded_enclosedRegion poly)
  have hdisj : Disjoint (latticePoints poly.openEnclosedRegion) (latticePoints (poly.boundary ℝ)) :=
    Set.disjoint_iff.mpr fun _ ⟨hi, hb⟩ ↦ (Set.disjoint_left.mp
      (disjoint_openEnclosedRegion_boundary poly)) (mem_latticePoints.mp hi)
      (mem_latticePoints.mp hb)
  conv_lhs => rw [enclosedRegion_def, latticePoints_union]
  exact Set.ncard_union_eq hdisj
    (hfin.subset (latticePoints_subset_latticePoints (poly.enclosedRegion_def ▸ subset_union_left)))
    (hfin.subset (latticePoints_subset_latticePoints
      (poly.enclosedRegion_def ▸ subset_union_right)))

end LatticeDecomposition

/-! ### Section 2: Pick's Theorem for General Simple Lattice Polygons -/

section SimplePickTheorem

private lemma shoelace_intDet2_eq_two_mul_signedArea {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {z : Fin n → Fin 2 → ℤ}
    (hz : ∀ i : Fin n, poly i = intToEuclidean 2 (z i)) :
    2 * poly.signedArea stdPlaneOrientation =
      ((∑ i : Fin n, intDet2 (z i) (z (finRotate n i)) : ℤ) : ℝ) := by
  rw [signedArea_stdPlaneOrientation_eq_sum_det, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  push_cast; exact Finset.sum_congr rfl fun i _ ↦ by simp [hz, intDet2_def]

private lemma isBounded_segment_int' (a b : Fin 2 → ℤ) :
    Bornology.IsBounded (segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b)) := by
  rw [← convexHull_pair]
  exact ((Set.toFinite {intToEuclidean 2 a, intToEuclidean 2 b}).isCompact_convexHull ℝ).isBounded

private lemma ncard_lat_union' {S T : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : Bornology.IsBounded S) (hT : Bornology.IsBounded T) :
    ((latticePoints (S ∪ T)).ncard : ℤ) + ((latticePoints (S ∩ T)).ncard : ℤ) =
      ((latticePoints S).ncard : ℤ) + ((latticePoints T).ncard : ℤ) := by
  rw [latticePoints_union, latticePoints_inter]
  exact_mod_cast Set.ncard_union_add_ncard_inter (latticePoints S) (latticePoints T)
    (finite_latticePoints_of_isBounded hS) (finite_latticePoints_of_isBounded hT)

private def splitLeftE {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (j : Fin n) :
    Polygon (EuclideanSpace ℝ (Fin 2)) (j.val + 1) := ⟨fun k ↦ poly ⟨k.val, by omega⟩⟩

private def splitRightE {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (j : Fin n) :
    Polygon (EuclideanSpace ℝ (Fin 2)) (n - j.val + 1) :=
  ⟨fun k ↦ if h : k.val < n - j.val then poly ⟨j.val + k.val, by omega⟩
    else poly ⟨0, Nat.pos_of_ne_zero (by have := j.isLt; omega)⟩⟩

private def zSplitLeft {n : ℕ} (z : Fin n → Fin 2 → ℤ) (j : Fin n) :
    Fin (j.val + 1) → Fin 2 → ℤ := fun k ↦ z ⟨k.val, by omega⟩

private def zSplitRight {n : ℕ} (z : Fin n → Fin 2 → ℤ) (j : Fin n) :
    Fin (n - j.val + 1) → Fin 2 → ℤ :=
  fun k ↦ if h : k.val < n - j.val then z ⟨j.val + k.val, by omega⟩
    else z ⟨0, Nat.pos_of_ne_zero (by have := j.isLt; omega)⟩

private lemma map_splitLeftE {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (j : Fin n) :
    (splitLeftE poly j).map planeToComplexL2 = (poly.map planeToComplexL2).splitLeft j := by
  ext k; simp [splitLeftE, splitLeft_apply]

private lemma map_splitRightE {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (j : Fin n) :
    (splitRightE poly j).map planeToComplexL2 = (poly.map planeToComplexL2).splitRight j := by
  ext k; simp only [map_apply, splitRightE, splitRight_apply]; split_ifs <;> rfl

private lemma preimage_planeToComplexL2_segment (p q : EuclideanSpace ℝ (Fin 2)) :
    planeToComplexL2 ⁻¹' segment ℝ (planeToComplexL2 p) (planeToComplexL2 q) = segment ℝ p q := by
  ext x; simp only [mem_preimage]
  exact ⟨fun ⟨s, t, hs, ht, hst, hx⟩ ↦ ⟨s, t, hs, ht, hst, planeToComplexL2.injective
      (by rwa [map_add, map_smul, map_smul])⟩,
    fun ⟨s, t, hs, ht, hst, hx⟩ ↦ ⟨s, t, hs, ht, hst, by rw [← hx, map_add, map_smul, map_smul]⟩⟩

private lemma finRotate_eq_add_one_aux {m : ℕ} (k : Fin m) (hk : k.val + 1 < m) :
    finRotate m k = ⟨k.val + 1, hk⟩ := Fin.ext (Fin.coe_finRotate_of_add_one_lt hk)

private lemma finRotate_eq_zero_of_last_aux {m : ℕ} [NeZero m] (k : Fin m)
    (hk : ¬ k.val + 1 < m) : finRotate m k = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  exact (Fin.ext (by have := k.isLt; simp; omega) : k = Fin.last r) ▸ finRotate_last

private lemma sum_intDet2_split {n : ℕ} (z : Fin n → Fin 2 → ℤ) (j : Fin n) (hj0 : 0 < j.val) :
    (∑ k : Fin (j.val + 1), intDet2 (zSplitLeft z j k)
        (zSplitLeft z j (finRotate (j.val + 1) k))) +
      (∑ k : Fin (n - j.val + 1), intDet2 (zSplitRight z j k)
        (zSplitRight z j (finRotate (n - j.val + 1) k))) =
      ∑ i : Fin n, intDet2 (z i) (z (finRotate n i)) := by
  have hj_lt := j.isLt; have : NeZero n := ⟨by omega⟩
  have hL : ∑ k : Fin (j.val + 1),
      intDet2 (zSplitLeft z j k) (zSplitLeft z j (finRotate (j.val + 1) k)) =
      (∑ k : Fin j.val, intDet2 (z ⟨k.val, by omega⟩) (z (finRotate n ⟨k.val, by omega⟩))) +
        intDet2 (z j) (z ⟨0, by omega⟩) := by
    rw [Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [finRotate_eq_add_one_aux k.castSucc (by simp),
        finRotate_eq_add_one_aux ⟨k.val, by omega⟩ (by dsimp; omega)]; simp [zSplitLeft]
    · rw [finRotate_last]; simp [zSplitLeft, Fin.last]
  have hR : ∑ k : Fin (n - j.val + 1),
      intDet2 (zSplitRight z j k) (zSplitRight z j (finRotate (n - j.val + 1) k)) =
      (∑ k : Fin (n - j.val),
        intDet2 (z ⟨j.val + k.val, by omega⟩) (z (finRotate n ⟨j.val + k.val, by omega⟩))) +
        intDet2 (z ⟨0, by omega⟩) (z j) := by
    rw [Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [finRotate_eq_add_one_aux k.castSucc (by simp)]
      simp only [zSplitRight, Fin.val_castSucc, k.isLt, ↓reduceDIte]
      by_cases hk1 : k.val + 1 < n - j.val
      · rw [finRotate_eq_add_one_aux ⟨j.val + k.val, by omega⟩ (by dsimp; omega)]
        simp [hk1, add_assoc]
      · rw [finRotate_eq_zero_of_last_aux ⟨j.val + k.val, by omega⟩ (by dsimp; omega)]; simp [hk1]
    · rw [finRotate_last]; simp [zSplitRight, show 0 < n - j.val by omega]
  have hswap : intDet2 (z j) (z ⟨0, by omega⟩) + intDet2 (z ⟨0, by omega⟩) (z j) = 0 := by
    rw [intDet2_swap]; ring
  let f : Fin n → ℤ := fun i ↦ intDet2 (z i) (z (finRotate n i))
  have hsplit_sum := (Fintype.sum_equiv (finCongr (by omega : n = j.val + (n - j.val))) f
    (fun x ↦ f ⟨x.val, by omega⟩) (fun x ↦ by simp [finCongr])).trans (Fin.sum_univ_add _)
  dsimp [f] at hsplit_sum; rw [hL, hR]; linarith

private lemma splitLeftE_edgeSet_of_lt {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    {j : Fin n} {k : Fin (j.val + 1)} (hk : k.val < j.val) :
    (splitLeftE poly j).edgeSet ℝ k = poly.edgeSet ℝ ⟨k.val, by have := j.isLt; omega⟩ := by
  have := j.isLt; simp [edgeSet, finRotate_eq_add_one_aux k (by omega),
    finRotate_eq_add_one_aux (⟨k.val, by omega⟩ : Fin n) (by dsimp; omega), splitLeftE]

private lemma splitLeftE_edgeSet_last {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (j : Fin n) : (splitLeftE poly j).edgeSet ℝ (Fin.last j.val) =
      segment ℝ (poly j) (poly ⟨0, by have := j.isLt; omega⟩) := by
  rw [edgeSet, finRotate_last, affineSegment_eq_segment]; rfl

private lemma splitRightE_edgeSet_of_lt {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    {j : Fin n} {k : Fin (n - j.val + 1)} (hk : k.val < n - j.val) :
    (splitRightE poly j).edgeSet ℝ k = poly.edgeSet ℝ ⟨j.val + k.val, by omega⟩ := by
  have : NeZero n := ⟨by have := j.isLt; omega⟩
  rw [edgeSet, edgeSet, finRotate_eq_add_one_aux k (by omega)]
  by_cases hk1 : k.val + 1 < n - j.val
  · rw [finRotate_eq_add_one_aux (⟨j.val + k.val, by omega⟩ : Fin n) (by dsimp; omega)]
    simp [splitRightE, hk, hk1, add_assoc]
  · rw [finRotate_eq_zero_of_last_aux ⟨j.val + k.val, by omega⟩ (by dsimp; omega)]
    simp [splitRightE, hk, hk1]

private lemma splitRightE_edgeSet_last {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (j : Fin n) : (splitRightE poly j).edgeSet ℝ (Fin.last (n - j.val)) =
      segment ℝ (poly ⟨0, by have := j.isLt; omega⟩) (poly j) := by
  have := j.isLt; rw [edgeSet, finRotate_last, affineSegment_eq_segment]
  simp [splitRightE, show 0 < n - j.val by omega]

private lemma splitE_boundary_union {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    {j : Fin n} (hj0 : 0 < j.val) :
    (splitLeftE poly j).boundary ℝ ∪ (splitRightE poly j).boundary ℝ =
      poly.boundary ℝ ∪ segment ℝ (poly ⟨0, by omega⟩) (poly j) := by
  have := j.isLt; ext x; simp only [mem_union, Polygon.boundary, mem_iUnion]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · by_cases hlt : k.val < j.val
      · exact Or.inl ⟨⟨k.val, by omega⟩, splitLeftE_edgeSet_of_lt poly hlt ▸ hk⟩
      · rw [show k = Fin.last j.val from Fin.ext (by have := k.isLt; simp; omega),
          splitLeftE_edgeSet_last, segment_symm] at hk; exact Or.inr hk
    · by_cases hlt : k.val < n - j.val
      · exact Or.inl ⟨⟨j.val + k.val, by omega⟩, splitRightE_edgeSet_of_lt poly hlt ▸ hk⟩
      · rw [show k = Fin.last (n - j.val) from Fin.ext (by have := k.isLt; simp; omega),
          splitRightE_edgeSet_last] at hk; exact Or.inr hk
  · rcases h with ⟨i, hi⟩ | hseg
    · by_cases hlt : i.val < j.val
      · exact Or.inl ⟨⟨i.val, by omega⟩,
          (splitLeftE_edgeSet_of_lt poly (k := ⟨i.val, by omega⟩) hlt).symm ▸ hi⟩
      · refine Or.inr ⟨⟨i.val - j.val, by omega⟩, ?_⟩
        rw [splitRightE_edgeSet_of_lt poly (by dsimp; omega)]
        simpa [show j.val + (i.val - j.val) = i.val by omega] using hi
    · exact Or.inr ⟨Fin.last (n - j.val), (splitRightE_edgeSet_last poly j).symm ▸ hseg⟩

private lemma pick_glue_simple {n : ℕ} {Q : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {j : Fin n} {zp zq : Fin 2 → ℤ} (hpq : zp ≠ zq)
    (hclosed_union : Q.enclosedRegion =
      (splitLeftE Q j).enclosedRegion ∪ (splitRightE Q j).enclosedRegion)
    (hclosed_inter : (splitLeftE Q j).enclosedRegion ∩ (splitRightE Q j).enclosedRegion =
      segment ℝ (intToEuclidean 2 zp) (intToEuclidean 2 zq))
    (hbd_union : (splitLeftE Q j).boundary ℝ ∪ (splitRightE Q j).boundary ℝ =
      Q.boundary ℝ ∪ segment ℝ (intToEuclidean 2 zp) (intToEuclidean 2 zq))
    (hbd_inter : (splitLeftE Q j).boundary ℝ ∩ (splitRightE Q j).boundary ℝ =
      segment ℝ (intToEuclidean 2 zp) (intToEuclidean 2 zq))
    (hbd_diag : Q.boundary ℝ ∩ segment ℝ (intToEuclidean 2 zp) (intToEuclidean 2 zq) =
      {intToEuclidean 2 zp, intToEuclidean 2 zq}) :
    2 * ((latticePoints Q.enclosedRegion).ncard : ℤ) -
        ((latticePoints (Q.boundary ℝ)).ncard : ℤ) - 2 =
      (2 * ((latticePoints (splitLeftE Q j).enclosedRegion).ncard : ℤ) -
        ((latticePoints ((splitLeftE Q j).boundary ℝ)).ncard : ℤ) - 2) +
      (2 * ((latticePoints (splitRightE Q j).enclosedRegion).ncard : ℤ) -
        ((latticePoints ((splitRightE Q j).boundary ℝ)).ncard : ℤ) - 2) := by
  have hN := ncard_lat_union' (isBounded_enclosedRegion (splitLeftE Q j))
    (isBounded_enclosedRegion (splitRightE Q j))
  have hB1 := ncard_lat_union' (splitLeftE Q j).isBounded_boundary
    (splitRightE Q j).isBounded_boundary
  have hB2 := ncard_lat_union' Q.isBounded_boundary (isBounded_segment_int' zp zq)
  rw [← hclosed_union, hclosed_inter] at hN; rw [hbd_union, hbd_inter] at hB1
  rw [hbd_diag, show latticePoints {intToEuclidean 2 zp, intToEuclidean 2 zq} = {zp, zq} by
    ext z; simp, Set.ncard_pair hpq] at hB2; omega

private lemma pick_posOriented_three_aux {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hS : poly.IsSimple ℝ) (hpos : (poly.map planeToComplexL2).IsPositivelyOriented)
    {z : Fin 3 → Fin 2 → ℤ} (hz : ∀ i : Fin 3, poly i = intToEuclidean 2 (z i)) :
    ∑ i : Fin 3, intDet2 (z i) (z (finRotate 3 i)) =
      2 * ((latticePoints poly.openEnclosedRegion).ncard : ℤ) +
        ((latticePoints (poly.boundary ℝ)).ncard : ℤ) - 2 := by
  let polyC : Polygon ℂ 3 := poly.map planeToComplexL2
  have hcl_eq : poly.enclosedRegion = latticeTriangle (z 0) (z 1) (z 2) := by
    rw [poly.enclosedRegion_eq_preimage_filledHull, ← closedRegion_def,
      hpos.closedRegion_eq_convexHull_three, show ({polyC 0, polyC 1, polyC 2} : Set ℂ) =
        planeToComplexL2.toLinearMap '' ({poly 0, poly 1, poly 2} : Set _) by
          simp [polyC, image_insert_eq], ← LinearMap.image_convexHull]
    change planeToComplexL2 ⁻¹' (planeToComplexL2 '' _) = _
    rw [preimage_image_eq _ planeToComplexL2.injective, latticeTriangle_def, hz 0, hz 1, hz 2]
  have hdet_pos : 0 < intDet2 (z 1 - z 0) (z 2 - z 0) := by
    have harea_pos := hS.signedArea_pos_of_isPositivelyOriented hpos
    rw [signedArea_three] at harea_pos
    have hreal : (0 : ℝ) < (intDet2 (z 1 - z 0) (z 2 - z 0) : ℝ) := by
      rw [intDet2_cast_eq_stdPlaneOrientation_areaForm, map_sub (intToEuclidean 2),
        map_sub (intToEuclidean 2), ← hz 0, ← hz 1, ← hz 2]
      simpa [vsub_eq_sub] using (by linarith :
        0 < stdPlaneOrientation.areaForm (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0))
    exact_mod_cast hreal
  have hsum_eq : ∑ i : Fin 3, intDet2 (z i) (z (finRotate 3 i)) =
      intDet2 (z 1 - z 0) (z 2 - z 0) := by
    rw [Fin.sum_univ_three]
    have hrot : finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 := by decide
    rw [hrot.1, hrot.2.1, hrot.2.2]; simp only [intDet2_def, Pi.sub_apply]; ring
  have htri := pick_latticeTriangle_interior (z 0) (z 1) (z 2) hdet_pos.ne'
  rw [Int.natAbs_of_nonneg hdet_pos.le, ← hcl_eq, hS.interior_enclosedRegion,
    hS.frontier_enclosedRegion] at htri; rw [hsum_eq, htri]

private lemma rotate_iterate_map {P P' : Type*} (f : P → P') {n : ℕ} (poly : Polygon P n)
    (t : ℕ) : (Polygon.rotate^[t] poly).map f = Polygon.rotate^[t] (poly.map f) := by
  induction t generalizing poly with
  | zero => rfl
  | succ t iht =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, iht]
    congr 1; ext i; simp [map_apply, rotate_apply]

private lemma rotate_iterate_invariants {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (t : ℕ) : (Polygon.rotate^[t] poly).openEnclosedRegion = poly.openEnclosedRegion ∧
      (Polygon.rotate^[t] poly).boundary ℝ = poly.boundary ℝ := by
  induction t generalizing poly with
  | zero => exact ⟨rfl, rfl⟩
  | succ t iht =>
    rw [Function.iterate_succ_apply, (iht _).1, (iht _).2, openEnclosedRegion_rotate,
      boundary_rotate]; exact ⟨rfl, rfl⟩

private lemma pick_posOriented_aux :
    ∀ n : ℕ, ∀ (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n),
      (poly.map planeToComplexL2).IsPositivelyOriented →
      ∀ (z : Fin n → Fin 2 → ℤ), (∀ i : Fin n, poly i = intToEuclidean 2 (z i)) →
        ∑ i : Fin n, intDet2 (z i) (z (finRotate n i)) =
          2 * ((latticePoints poly.openEnclosedRegion).ncard : ℤ) +
            ((latticePoints (poly.boundary ℝ)).ncard : ℤ) - 2 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro poly hpos z hz
    have h3 := hpos.three_le; have : NeZero n := ⟨by omega⟩
    have hS : poly.IsSimple ℝ := (isSimple_map_iff
      (f := planeToComplexL2.toLinearMap.toAffineMap) planeToComplexL2.injective).mp hpos.isSimple
    rcases eq_or_lt_of_le h3 with rfl | h4
    · exact pick_posOriented_three_aux hS hpos hz
    · obtain ⟨i₀, j₀, hdiag0⟩ := hpos.exists_internalDiagonal h4
      let Q : Polygon (EuclideanSpace ℝ (Fin 2)) n := Polygon.rotate^[i₀.val] poly
      let QC : Polygon ℂ n := Q.map planeToComplexL2
      have hQC_eq : QC = Polygon.rotate^[i₀.val] (poly.map planeToComplexL2) :=
        rotate_iterate_map planeToComplexL2 poly i₀.val
      have hQpos : QC.IsPositivelyOriented := hQC_eq ▸ hpos.iterate_rotate i₀.val
      let zQ : Fin n → Fin 2 → ℤ := fun k ↦ z ((finRotate n)^[i₀.val] k)
      have hzQ : ∀ k : Fin n, Q k = intToEuclidean 2 (zQ k) := fun k ↦ by
        have hiter : ∀ (t : ℕ) (P : Polygon (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n),
            (Polygon.rotate^[t] P) i = P ((finRotate n)^[t] i) := fun t ↦ by
          induction t with
          | zero => intro _ _; rfl
          | succ t iht => intro P i; rw [Function.iterate_succ_apply, iht, rotate_apply,
              Function.iterate_succ_apply']
        rw [show Q k = (Polygon.rotate^[i₀.val] poly) k from rfl, hiter, hz]
      let j : Fin n := ((finRotate n).symm)^[i₀.val] j₀
      have hfv : ∀ (t : ℕ) (x : Fin n), ((finRotate n)^[t] x).val = (x.val + t) % n := fun t ↦ by
        induction t with
        | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
        | succ t iht =>
          intro x; rw [Function.iterate_succ_apply']
          have hstep : ∀ y : Fin n, (finRotate n y).val = (y.val + 1) % n := fun y ↦ by
            by_cases hy : y.val + 1 < n
            · rw [Fin.coe_finRotate_of_add_one_lt hy, Nat.mod_eq_of_lt hy]
            · rw [finRotate_eq_zero_of_last_aux y hy, Fin.val_zero,
                show y.val + 1 = n by have := y.isLt; omega, Nat.mod_self]
          rw [hstep, iht, Nat.mod_add_mod, add_assoc]
      have hj_diag : QC.IsInternalDiagonal ⟨0, by omega⟩ j := by
        have hinv : ∀ (t : ℕ) (P : Polygon ℂ n) (a b : Fin n),
            P.IsInternalDiagonal ((finRotate n)^[t] a) ((finRotate n)^[t] b) →
            (Polygon.rotate^[t] P).IsInternalDiagonal a b := fun t ↦ by
          induction t with
          | zero => exact fun _ _ _ h ↦ h
          | succ t iht =>
            intro P a b h; rw [Function.iterate_succ_apply]
            exact iht P.rotate a b ((isInternalDiagonal_rotate_iff P _ _).mpr
              (by simpa [Function.iterate_succ_apply'] using h))
        rw [hQC_eq]; refine hinv i₀.val (poly.map planeToComplexL2) ⟨0, by omega⟩ j ?_
        rwa [show (finRotate n)^[i₀.val] ⟨0, by omega⟩ = i₀ from Fin.ext
            (by rw [hfv]; dsimp; rw [zero_add, Nat.mod_eq_of_lt i₀.isLt]),
          show (finRotate n)^[i₀.val] j = j₀ from ((finRotate n).right_inv.iterate i₀.val) j₀]
      obtain ⟨hne0, hne1, hnel, hdiagQ⟩ := isInternalDiagonal_iff.mp hj_diag
      have hj2 : 2 ≤ j.val := by
        rw [finRotate_eq_add_one_aux ⟨0, by omega⟩ (by dsimp; omega)] at hne1
        have h0 : j.val ≠ 0 := fun h ↦ hne0.symm (Fin.ext h)
        have h1 : j.val ≠ 1 := fun h ↦ hne1 (Fin.ext h); omega
      have hjn : j.val + 2 ≤ n := by
        have hl : j.val ≠ n - 1 := fun h ↦ hnel (Fin.ext (by
          have := hfv 1 j; simp only [Function.iterate_one] at this
          rw [this, h, show n - 1 + 1 = n by omega, Nat.mod_self])).symm
        have := j.isLt; omega
      obtain ⟨hLpos, hRpos⟩ := hQpos.split_isPositivelyOriented hj2 hjn hdiagQ
      let L := splitLeftE Q j; let R := splitRightE Q j
      let zL := zSplitLeft zQ j; let zR := zSplitRight zQ j
      have hzL : ∀ k : Fin (j.val + 1), L k = intToEuclidean 2 (zL k) := fun _ ↦ hzQ _
      have hzR : ∀ k : Fin (n - j.val + 1), R k = intToEuclidean 2 (zR k) := fun k ↦ by
        simp only [R, splitRightE, zR, zSplitRight]; split_ifs <;> exact hzQ _
      have ihL := ih (j.val + 1) (by omega) L (map_splitLeftE Q j ▸ hLpos) zL hzL
      have ihR := ih (n - j.val + 1) (by omega) R (map_splitRightE Q j ▸ hRpos) zR hzR
      have htot : ∀ {m : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 2)) m),
          2 * ((latticePoints P.openEnclosedRegion).ncard : ℤ) +
              ((latticePoints (P.boundary ℝ)).ncard : ℤ) - 2 =
            2 * ((latticePoints P.enclosedRegion).ncard : ℤ) -
              ((latticePoints (P.boundary ℝ)).ncard : ℤ) - 2 := fun P ↦ by
        have := P.ncard_latticePoints_enclosedRegion; omega
      have hclosed_union : Q.enclosedRegion = L.enclosedRegion ∪ R.enclosedRegion := by
        rw [Q.enclosedRegion_eq_preimage_filledHull, L.enclosedRegion_eq_preimage_filledHull,
          R.enclosedRegion_eq_preimage_filledHull, ← closedRegion_def, ← closedRegion_def,
          ← closedRegion_def, map_splitLeftE, map_splitRightE, ← preimage_union,
          ← hQpos.closedRegion_split hj2 hjn hdiagQ]
      have hclosed_inter : L.enclosedRegion ∩ R.enclosedRegion =
          segment ℝ (intToEuclidean 2 (zQ ⟨0, by omega⟩)) (intToEuclidean 2 (zQ j)) := by
        rw [L.enclosedRegion_eq_preimage_filledHull, R.enclosedRegion_eq_preimage_filledHull,
          ← closedRegion_def, ← closedRegion_def, map_splitLeftE, map_splitRightE,
          ← preimage_inter, hQpos.closedRegion_split_inter hj2 hjn hdiagQ]
        simp only [QC, map_apply, ← hzQ ⟨0, by omega⟩, ← hzQ j]
        exact preimage_planeToComplexL2_segment _ _
      have hbd_union : L.boundary ℝ ∪ R.boundary ℝ = Q.boundary ℝ ∪
          segment ℝ (intToEuclidean 2 (zQ ⟨0, by omega⟩)) (intToEuclidean 2 (zQ j)) := by
        rw [← hzQ ⟨0, by omega⟩, ← hzQ j]; exact splitE_boundary_union Q (by omega)
      have hbd_inter : L.boundary ℝ ∩ R.boundary ℝ =
          segment ℝ (intToEuclidean 2 (zQ ⟨0, by omega⟩)) (intToEuclidean 2 (zQ j)) := by
        refine Subset.antisymm (hclosed_inter ▸ inter_subset_inter
          (L.enclosedRegion_def ▸ subset_union_right)
          (R.enclosedRegion_def ▸ subset_union_right)) ?_
        rw [← hzQ ⟨0, by omega⟩, ← hzQ j]
        exact Set.subset_inter (by rw [segment_symm, ← splitLeftE_edgeSet_last Q j]
                                   exact subset_iUnion (fun k ↦ L.edgeSet ℝ k) (Fin.last j.val))
          (by rw [← splitRightE_edgeSet_last Q j]
              exact subset_iUnion (fun k ↦ R.edgeSet ℝ k) (Fin.last (n - j.val)))
      have hbd_diag : Q.boundary ℝ ∩
          segment ℝ (intToEuclidean 2 (zQ ⟨0, by omega⟩)) (intToEuclidean 2 (zQ j)) =
          {intToEuclidean 2 (zQ ⟨0, by omega⟩), intToEuclidean 2 (zQ j)} := by
        rw [← hzQ ⟨0, by omega⟩, ← hzQ j]
        refine Subset.antisymm (fun x ⟨hxbd, hxseg⟩ ↦ ?_) ?_
        · by_cases hx0 : x = Q ⟨0, by omega⟩; · exact Or.inl hx0
          by_cases hxj : x = Q j; · exact Or.inr hxj
          exfalso; obtain ⟨s, t, hs, ht, hst, rfl⟩ := hxseg
          have hs0 : s ≠ 0 := by rintro rfl; simp [show t = 1 by linarith] at hxj
          have ht0 : t ≠ 0 := by rintro rfl; simp [show s = 1 by linarith] at hx0
          exact (Set.disjoint_left.mp (disjoint_openEnclosedRegion_boundary Q))
            (mem_openEnclosedRegion_iff.mpr (hdiagQ ⟨s, t, hs.lt_of_ne' hs0, ht.lt_of_ne' ht0, hst,
              by simp [QC]⟩)) hxbd
        · rintro x (rfl | rfl)
          exacts [⟨Q.apply_mem_boundary ℝ ⟨0, by omega⟩, left_mem_segment _ _ _⟩,
            ⟨Q.apply_mem_boundary ℝ j, right_mem_segment _ _ _⟩]
      have hpq : zQ ⟨0, by omega⟩ ≠ zQ j := fun heq ↦ by
        have hQCeq : QC ⟨0, by omega⟩ = QC j := by
          simp only [QC, map_apply]; rw [hzQ ⟨0, by omega⟩, hzQ j, heq]
        have := congrArg Fin.val (hQpos.isSimple.injective hQCeq); dsimp at this; omega
      have hglue := pick_glue_simple hpq hclosed_union hclosed_inter hbd_union hbd_inter hbd_diag
      have hsum_Q_poly : ∑ k : Fin n, intDet2 (zQ k) (zQ (finRotate n k)) =
          ∑ i : Fin n, intDet2 (z i) (z (finRotate n i)) := by
        apply Int.cast_injective (α := ℝ)
        rw [← shoelace_intDet2_eq_two_mul_signedArea hzQ,
          ← shoelace_intDet2_eq_two_mul_signedArea hz]; simp [Q]
      have hinv := rotate_iterate_invariants poly i₀.val
      have hQ_tot : 2 * ((latticePoints poly.openEnclosedRegion).ncard : ℤ) +
            ((latticePoints (poly.boundary ℝ)).ncard : ℤ) - 2 =
          2 * ((latticePoints Q.enclosedRegion).ncard : ℤ) -
            ((latticePoints (Q.boundary ℝ)).ncard : ℤ) - 2 := by
        rw [← hinv.1, ← hinv.2]; exact htot Q
      rw [hQ_tot, hglue, ← hsum_Q_poly, ← sum_intDet2_split zQ j (by omega), ihL, ihR, htot L,
        htot R]

/-- **Pick's Theorem (positively oriented integer shoelace form)**: for any planar lattice
polygon `poly : Polygon (EuclideanSpace ℝ (Fin 2)) n` whose complex image
`poly.map planeToComplexL2` is positively oriented, with integer vertex coordinates `z`,
`∑ i, intDet2 (z i) (z (finRotate n i)) = 2 * I + B - 2`, where `I` is the number of interior
lattice points in `poly.openEnclosedRegion` and `B` is the number of boundary lattice points in
`poly.boundary ℝ`. -/
theorem pick_theorem_enclosedRegion_int_of_isPositivelyOriented {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpos : (poly.map EuclideanGeometry.planeToComplexL2).IsPositivelyOriented)
    {z : Fin n → Fin 2 → ℤ}
    (hz : ∀ i : Fin n, poly i = AlgebraicGeometry.intToEuclidean 2 (z i)) :
    ∑ i : Fin n, intDet2 (z i) (z (finRotate n i)) =
      2 * ((latticePoints poly.openEnclosedRegion).ncard : ℤ) +
        ((latticePoints (poly.boundary ℝ)).ncard : ℤ) - 2 :=
  pick_posOriented_aux n poly hpos z hz

/-- **Pick's Theorem (general simple integer shoelace form)**: for any nonempty simple lattice
polygon `poly : Polygon (EuclideanSpace ℝ (Fin 2)) n` (not necessarily convex and of either
orientation) with integer vertex coordinates `z`,
`|∑ i, intDet2 (z i) (z (finRotate n i))| = 2 * I + B - 2`, where `I` is the number of interior
lattice points in `poly.openEnclosedRegion` and `B` is the number of boundary lattice points in
`poly.boundary ℝ`. -/
theorem IsSimple.pick_theorem_enclosedRegion_int {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ)
    {z : Fin n → Fin 2 → ℤ}
    (hz : ∀ i : Fin n, poly i = AlgebraicGeometry.intToEuclidean 2 (z i)) :
    |∑ i : Fin n, intDet2 (z i) (z (finRotate n i))| =
      2 * ((latticePoints poly.openEnclosedRegion).ncard : ℤ) +
        ((latticePoints (poly.boundary ℝ)).ncard : ℤ) - 2 := by
  rcases hS.map_planeToComplexL2.isPositivelyOriented_or_reverse with hpos | hpos_rev
  · have hs := hS.signedArea_pos_of_isPositivelyOriented hpos
    have hcast := shoelace_intDet2_eq_two_mul_signedArea hz
    have hpos_det : 0 < ∑ i : Fin n, intDet2 (z i) (z (finRotate n i)) := by
      exact_mod_cast (by linarith : (0 : ℝ) < ((∑ i, intDet2 (z i) (z (finRotate n i)) : ℤ) : ℝ))
    rw [abs_of_pos hpos_det]; exact pick_theorem_enclosedRegion_int_of_isPositivelyOriented hpos hz
  · have hmap_rev : poly.reverse.map planeToComplexL2 = (poly.map planeToComplexL2).reverse := by
      ext i; simp
    let zRev : Fin n → Fin 2 → ℤ := fun i ↦ z (-i)
    have hzRev : ∀ i : Fin n, poly.reverse i = intToEuclidean 2 (zRev i) := fun i ↦ by
      rw [reverse_apply, hz (-i)]
    have hpick := pick_theorem_enclosedRegion_int_of_isPositivelyOriented
      (hmap_rev ▸ hpos_rev) hzRev
    have hsum_rev : ∑ i : Fin n, intDet2 (zRev i) (zRev (finRotate n i)) =
        -(∑ i : Fin n, intDet2 (z i) (z (finRotate n i))) := by
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_neg, ← shoelace_intDet2_eq_two_mul_signedArea hzRev,
        ← shoelace_intDet2_eq_two_mul_signedArea hz, signedArea_reverse]; ring
    have hs := hS.reverse.signedArea_pos_of_isPositivelyOriented (hmap_rev ▸ hpos_rev)
    have hcast := shoelace_intDet2_eq_two_mul_signedArea hzRev
    have hpos_rev_det : 0 < ∑ i : Fin n, intDet2 (zRev i) (zRev (finRotate n i)) := by
      exact_mod_cast (by linarith : (0 : ℝ) <
        ((∑ i : Fin n, intDet2 (zRev i) (zRev (finRotate n i)) : ℤ) : ℝ))
    rw [abs_of_neg (by linarith), ← hsum_rev, hpick, openEnclosedRegion_reverse, boundary_reverse]

/-- **Pick's Theorem for General Simple Lattice Polygons**: for any nonempty simple lattice
polygon `poly : Polygon (EuclideanSpace ℝ (Fin 2)) n`,
`volume.real poly.enclosedRegion = I + B / 2 - 1`, where `I` is the number of interior lattice
points in `poly.openEnclosedRegion` and `B` is the number of boundary lattice points in
`poly.boundary ℝ`. -/
theorem IsSimple.pick_theorem_enclosedRegion {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ)
    (hlat : poly.IsLatticePolygon) :
    volume.real poly.enclosedRegion =
      ((latticePoints poly.openEnclosedRegion).ncard : ℝ) +
        ((latticePoints (poly.boundary ℝ)).ncard : ℝ) / 2 - 1 := by
  rw [isLatticePolygon_iff] at hlat; choose z hz using hlat
  have hcast : ((|∑ i : Fin n, intDet2 (z i) (z (finRotate n i))| : ℤ) : ℝ) =
      2 * ((latticePoints poly.openEnclosedRegion).ncard : ℝ) +
        ((latticePoints (poly.boundary ℝ)).ncard : ℝ) - 2 := by
    simpa using congrArg (Int.cast (R := ℝ)) (hS.pick_theorem_enclosedRegion_int hz)
  have habs : 2 * |poly.signedArea stdPlaneOrientation| =
      ((|∑ i : Fin n, intDet2 (z i) (z (finRotate n i))| : ℤ) : ℝ) := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul,
      shoelace_intDet2_eq_two_mul_signedArea hz, ← Int.cast_abs]
  rw [hS.measureReal_enclosedRegion_eq_abs_signedArea]; linarith

/-- **Pick's Theorem (total-plus-boundary form)** for any nonempty simple lattice polygon
`poly : Polygon (EuclideanSpace ℝ (Fin 2)) n`: `volume.real poly.enclosedRegion = N - B / 2 - 1`,
where `N` is the total number of lattice points in `poly.enclosedRegion` and `B` is the number
of boundary lattice points in `poly.boundary ℝ`. -/
theorem IsSimple.pick_theorem_enclosedRegion_total {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ)
    (hlat : poly.IsLatticePolygon) :
    volume.real poly.enclosedRegion = ((latticePoints poly.enclosedRegion).ncard : ℝ) -
      ((latticePoints (poly.boundary ℝ)).ncard : ℝ) / 2 - 1 := by
  rw [hS.pick_theorem_enclosedRegion hlat, poly.ncard_latticePoints_enclosedRegion, Nat.cast_add]
  ring

/-- **Pick's Theorem for Simple Complex Lattice Polygons**: for any nonempty simple polygon
`poly : Polygon ℂ n` whose vertices have integer real and imaginary parts,
`volume.real poly.closedRegion = I + B / 2 - 1`. -/
theorem IsSimple.pick_theorem_closedRegion {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hS : poly.IsSimple ℝ) (hlat : ∀ i : Fin n, ∃ a b : ℤ, poly i = ⟨(a : ℝ), (b : ℝ)⟩) :
    volume.real poly.closedRegion =
      ((latticePoints (EuclideanGeometry.planeToComplexL2 ⁻¹' poly.interiorRegion)).ncard : ℝ) +
        ((latticePoints (EuclideanGeometry.planeToComplexL2 ⁻¹' (poly.boundary ℝ))).ncard : ℝ) /
          2 - 1 := by
  let polyE : Polygon (EuclideanSpace ℝ (Fin 2)) n := poly.map planeToComplexL2.symm
  have hES : polyE.IsSimple ℝ :=
    hS.map (f := planeToComplexL2.symm.toLinearMap.toAffineMap) planeToComplexL2.symm.injective
  have hElat : polyE.IsLatticePolygon := isLatticePolygon_iff.mpr fun i ↦
    let ⟨a, b, hi⟩ := hlat i; ⟨![a, b], by ext k; fin_cases k <;> simp [polyE, hi]⟩
  have hmap : polyE.map planeToComplexL2 = poly := by ext i; simp [polyE]
  have hvol : volume.real polyE.enclosedRegion = volume.real poly.closedRegion := by
    rw [polyE.enclosedRegion_eq_preimage_filledHull, hmap, ← closedRegion_def, measureReal_def,
      measureReal_def, measurePreserving_planeToComplexL2.measure_preimage
        poly.isClosed_closedRegion.measurableSet.nullMeasurableSet]
  have hopen : polyE.openEnclosedRegion = planeToComplexL2 ⁻¹' poly.interiorRegion := by
    rw [openEnclosedRegion_def, hmap]
  have hbd : polyE.boundary ℝ = planeToComplexL2 ⁻¹' (poly.boundary ℝ) := by
    rw [← preimage_image_eq (polyE.boundary ℝ) planeToComplexL2.injective,
      polyE.image_planeToComplexL2_boundary, hmap]
  rw [← hvol, ← hopen, ← hbd]; exact hES.pick_theorem_enclosedRegion hElat

end SimplePickTheorem

/-! ### Section 3: Non-Convex Positive Witness and Non-Lattice Sharpness Witness -/

section Witnesses

/-- Non-convex simple planar lattice dart `4`-gon `((0, 0), (4, 0), (1, 1), (0, 4))` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def latticeDartPolygon : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[4, 0], !₂[1, 1], !₂[0, 4]]⟩

/-- Definitional unfolding of `Polygon.latticeDartPolygon`. -/
theorem latticeDartPolygon_def :
    latticeDartPolygon = ⟨![!₂[0, 0], !₂[4, 0], !₂[1, 1], !₂[0, 4]]⟩ := by rfl

/-- Vertex `0` of `Polygon.latticeDartPolygon` is `(0, 0)`. -/
@[simp, grind =] theorem latticeDartPolygon_zero : latticeDartPolygon 0 = !₂[0, 0] := by rfl

/-- Vertex `1` of `Polygon.latticeDartPolygon` is `(4, 0)`. -/
@[simp, grind =] theorem latticeDartPolygon_one : latticeDartPolygon 1 = !₂[4, 0] := by rfl

/-- Vertex `2` of `Polygon.latticeDartPolygon` is `(1, 1)`. -/
@[simp, grind =] theorem latticeDartPolygon_two : latticeDartPolygon 2 = !₂[1, 1] := by rfl

/-- Vertex `3` of `Polygon.latticeDartPolygon` is `(0, 4)`. -/
@[simp, grind =] theorem latticeDartPolygon_three : latticeDartPolygon 3 = !₂[0, 4] := by rfl

/-- `Polygon.latticeDartPolygon` is a lattice polygon. -/
theorem isLatticePolygon_latticeDartPolygon : latticeDartPolygon.IsLatticePolygon := by
  rw [isLatticePolygon_iff]; intro i; fin_cases i
  exacts [⟨![0, 0], by ext j; fin_cases j <;> simp⟩, ⟨![4, 0], by ext j; fin_cases j <;> simp⟩,
    ⟨![1, 1], by ext j; fin_cases j <;> simp⟩, ⟨![0, 4], by ext j; fin_cases j <;> simp⟩]

/-- `Polygon.latticeDartPolygon` is a simple polygon over `ℝ`. -/
theorem isSimple_latticeDartPolygon : latticeDartPolygon.IsSimple ℝ := by
  have heq : latticeDartPolygon =
      dartPolygon.map (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin 2)) (2 : ℝ)) := by
    ext i c; fin_cases i <;> fin_cases c <;>
      simp [map_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, dartPolygon_zero,
        dartPolygon_one, dartPolygon_two, dartPolygon_three] <;> norm_num
  rw [heq]; refine isSimple_dartPolygon.map fun x y h ↦ ?_
  exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (2 : ℝ) ≠ 0)
    (by simpa [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add] using h)

/-- `Polygon.latticeDartPolygon` is not weakly positively convex under `stdPlaneOrientation`. -/
theorem not_isWeaklyPosConvex_latticeDartPolygon :
    ¬ latticeDartPolygon.IsWeaklyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  intro h; have h13 := h.vertex_mem_closedEdgeHalfPlane 1 3
  simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
    latticeDartPolygon_one, latticeDartPolygon_two, latticeDartPolygon_three, vsub_eq_sub,
    PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h13; norm_num at h13

/-- `Polygon.latticeDartPolygon` has Jordan enclosed Lebesgue area `4`. -/
theorem measureReal_enclosedRegion_latticeDartPolygon :
    volume.real latticeDartPolygon.enclosedRegion = 4 := by
  rw [isSimple_latticeDartPolygon.measureReal_enclosedRegion_eq_abs_signedArea,
    signedArea_four_eq_diag]
  simp only [latticeDartPolygon_zero, latticeDartPolygon_one, latticeDartPolygon_two,
    latticeDartPolygon_three, vsub_eq_sub, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

private noncomputable def scaledDartPoly (c : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[c, 0], !₂[c / 4, c / 4], !₂[0, c]]⟩

private def dartOpenRegion (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ (x 0 + 3 * x 1 < c ∨ 3 * x 0 + x 1 < c)}

private lemma isOpen_dartOpenRegion (c : ℝ) : IsOpen (dartOpenRegion c) := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  exact (isOpen_lt continuous_const h0).inter ((isOpen_lt continuous_const h1).inter
    ((isOpen_lt (h0.add (continuous_const.mul h1)) continuous_const).union
      (isOpen_lt ((continuous_const.mul h0).add h1) continuous_const)))

private lemma isBounded_dartOpenRegion {c : ℝ} (hc : 0 < c) :
    Bornology.IsBounded (dartOpenRegion c) := by
  refine Metric.isBounded_iff_subset_ball 0 |>.mpr ⟨2 * c, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hx0 := hx.1; have hx1 := hx.2.1
  have hle : x 0 < c ∧ x 1 < c := by rcases hx.2.2 with h | h <;> exact ⟨by linarith, by linarith⟩
  have hsq : ‖x‖ ^ 2 < (2 * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hle.1, hle.2]
  nlinarith [norm_nonneg x]

private lemma mem_boundary_scaledDartPoly_iff {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (scaledDartPoly c).boundary ℝ ↔
      (x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ c) ∨ (x 0 + 3 * x 1 = c ∧ 0 ≤ x 1 ∧ x 1 ≤ c / 4) ∨
      (3 * x 0 + x 1 = c ∧ 0 ≤ x 0 ∧ x 0 ≤ c / 4) ∨ (x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ c) := by
  simp only [Polygon.boundary, mem_iUnion, edgeSet, affineSegment_eq_segment]
  have h0 : x ∈ segment ℝ !₂[(0 : ℝ), 0] !₂[c, 0] ↔ x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ c := by
    refine ⟨fun ⟨s, t, hs, ht, hst, hx⟩ ↦ ?_, fun ⟨hx1, hx0, hxc⟩ ↦ ⟨1 - x 0 / c, x 0 / c,
      sub_nonneg.mpr ((div_le_one hc).mpr hxc), div_nonneg hx0 hc.le, by ring,
      by ext k; fin_cases k <;> simp [hc.ne', hx1]⟩⟩
    have h0' := congrArg (· 0) hx; have h1' := congrArg (· 1) hx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero] at h0' h1'
    exact ⟨h1'.symm, by nlinarith, by nlinarith⟩
  have h1 : x ∈ segment ℝ !₂[c, 0] !₂[c / 4, c / 4] ↔
      x 0 + 3 * x 1 = c ∧ 0 ≤ x 1 ∧ x 1 ≤ c / 4 := by
    refine ⟨fun ⟨s, t, hs, ht, hst, hx⟩ ↦ ?_, fun ⟨heq, hx1, hxc⟩ ↦ ⟨1 - 4 * x 1 / c, 4 * x 1 / c,
      sub_nonneg.mpr ((div_le_one hc).mpr (by linarith)), by positivity, by ring, ?_⟩⟩
    · have h0' := congrArg (· 0) hx; have h1' := congrArg (· 1) hx
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero] at h0' h1'
      exact ⟨by linear_combination -h0' - 3 * h1' + c * hst, by nlinarith, by nlinarith⟩
    · ext k; fin_cases k; · simp; field_simp [hc.ne']; linarith
      · simp; field_simp [hc.ne']
  have h2 : x ∈ segment ℝ !₂[c / 4, c / 4] !₂[0, c] ↔
      3 * x 0 + x 1 = c ∧ 0 ≤ x 0 ∧ x 0 ≤ c / 4 := by
    refine ⟨fun ⟨s, t, hs, ht, hst, hx⟩ ↦ ?_, fun ⟨heq, hx0, hxc⟩ ↦ ⟨4 * x 0 / c, 1 - 4 * x 0 / c,
      by positivity, sub_nonneg.mpr ((div_le_one hc).mpr (by linarith)), by ring, ?_⟩⟩
    · have h0' := congrArg (· 0) hx; have h1' := congrArg (· 1) hx
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero] at h0' h1'
      exact ⟨by linear_combination -3 * h0' - h1' + c * hst, by nlinarith, by nlinarith⟩
    · ext k; fin_cases k; · simp; field_simp [hc.ne']
      · simp; field_simp [hc.ne']; linarith
  have h3 : x ∈ segment ℝ !₂[0, c] !₂[(0 : ℝ), 0] ↔ x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ c := by
    refine ⟨fun ⟨s, t, hs, ht, hst, hx⟩ ↦ ?_, fun ⟨hx0, hx1, hxc⟩ ↦ ⟨x 1 / c, 1 - x 1 / c,
      div_nonneg hx1 hc.le, sub_nonneg.mpr ((div_le_one hc).mpr hxc), by ring,
      by ext k; fin_cases k <;> simp [hc.ne', hx0]⟩⟩
    have h0' := congrArg (· 0) hx; have h1' := congrArg (· 1) hx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero] at h0' h1'
    exact ⟨h0'.symm, by nlinarith, by nlinarith⟩
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> simp only [scaledDartPoly, finRotate_apply] at hi
    exacts [Or.inl (h0.mp hi), Or.inr (Or.inl (h1.mp hi)), Or.inr (Or.inr (Or.inl (h2.mp hi))),
      Or.inr (Or.inr (Or.inr (h3.mp hi)))]
  · rcases h with hc0 | hc1 | hc2 | hc3
    exacts [⟨0, by simpa [scaledDartPoly, finRotate_apply] using h0.mpr hc0⟩,
      ⟨1, by simpa [scaledDartPoly, finRotate_apply] using h1.mpr hc1⟩,
      ⟨2, by simpa [scaledDartPoly, finRotate_apply] using h2.mpr hc2⟩,
      ⟨3, by simpa [scaledDartPoly, finRotate_apply] using h3.mpr hc3⟩]

private lemma frontier_dartOpenRegion {c : ℝ} (hc : 0 < c) :
    frontier (dartOpenRegion c) = (scaledDartPoly c).boundary ℝ := by
  let U := dartOpenRegion c
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ (x 0 + 3 * x 1 ≤ c ∨ 3 * x 0 + x 1 ≤ c)}
  have hK_closed : IsClosed K := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
    exact (isClosed_le continuous_const h0).inter ((isClosed_le continuous_const h1).inter
      ((isClosed_le (h0.add (continuous_const.mul h1)) continuous_const).union
        (isClosed_le ((continuous_const.mul h0).add h1) continuous_const)))
  have hclK : closure U ⊆ K :=
    closure_minimal (fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.imp le_of_lt le_of_lt⟩) hK_closed
  ext x; rw [frontier, (isOpen_dartOpenRegion c).interior_eq, mem_sdiff,
    mem_boundary_scaledDartPoly_iff hc]
  refine ⟨fun ⟨hxcl, hxnU⟩ ↦ ?_, fun hxbd ↦ ⟨?_, fun hxU ↦ ?_⟩⟩
  · obtain ⟨hx0, hx1, hle⟩ := hclK hxcl
    rcases hx0.eq_or_lt with hx0_eq | hx0_pos
    · exact Or.inr (Or.inr (Or.inr ⟨hx0_eq.symm, hx1, by rcases hle with h | h <;> linarith⟩))
    · rcases hx1.eq_or_lt with hx1_eq | hx1_pos
      · exact Or.inl ⟨hx1_eq.symm, hx0_pos.le, by rcases hle with h | h <;> linarith⟩
      · have hge : c ≤ x 0 + 3 * x 1 ∧ c ≤ 3 * x 0 + x 1 := by
          by_contra hnot; apply hxnU; refine ⟨hx0_pos, hx1_pos, ?_⟩
          rw [not_and_or] at hnot; rcases hnot with h | h <;> [left; right] <;> linarith
        rcases hle with h | h
        · exact Or.inr (Or.inl ⟨by linarith, hx1_pos.le, by linarith⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hx0_pos.le, by linarith⟩))
  · rw [Metric.mem_closure_iff]; intro ε hε
    let q : EuclideanSpace ℝ (Fin 2) := !₂[c / 8, c / 8]
    let d : ℝ := ‖q - x‖ + 1; have hd : 0 < d := by positivity
    let t : ℝ := min (1 / 2) (ε / (2 * d))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y : EuclideanSpace ℝ (Fin 2) := (1 - t) • x + t • q
    have hx_in_K : x ∈ K := by
      rcases hxbd with ⟨h1, h0, hle⟩ | ⟨heq, h1, hle⟩ | ⟨heq, h0, hle⟩ | ⟨h0, h1, hle⟩
      exacts [⟨h0, h1.ge, Or.inl (by linarith)⟩, ⟨by linarith, h1, Or.inl (by linarith)⟩,
        ⟨h0, by linarith, Or.inr (by linarith)⟩, ⟨h0.ge, h1, Or.inr (by linarith)⟩]
    refine ⟨y, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q, Matrix.cons_val_zero]
      nlinarith [hx_in_K.1]
    · simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q, Matrix.cons_val_zero,
        Matrix.cons_val_one]; nlinarith [hx_in_K.2.1]
    · rcases hx_in_K.2.2 with h | h <;> [left; right] <;>
        (simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q, Matrix.cons_val_zero,
          Matrix.cons_val_one]; nlinarith)
    · rw [dist_eq_norm, show x - y = (-t) • (q - x) by
        ext k; simp only [y, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
      calc t * ‖q - x‖ ≤ (ε / (2 * d)) * ‖q - x‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ < (ε / (2 * d)) * (2 * d) := by gcongr; dsimp [d]; linarith [norm_nonneg (q - x)]
        _ = ε := div_mul_cancel₀ ε (by positivity)
  · rcases hxbd with ⟨h1, _, _⟩ | ⟨heq, _, _⟩ | ⟨heq, _, _⟩ | ⟨h0, _, _⟩
    · linarith [hxU.2.1]
    · rcases hxU.2.2 with h | h <;> linarith
    · rcases hxU.2.2 with h | h <;> linarith
    · linarith [hxU.1]

private lemma openEnclosedRegion_scaledDartPoly {c : ℝ} (hc : 0 < c)
    (hS : (scaledDartPoly c).IsSimple ℝ) :
    (scaledDartPoly c).openEnclosedRegion = dartOpenRegion c := by
  let P := scaledDartPoly c; let UC : Set ℂ := planeToComplexL2 '' dartOpenRegion c
  have hUC_fr : frontier UC = (P.map planeToComplexL2).boundary ℝ := by
    change frontier (planeToComplexL2.toHomeomorph '' dartOpenRegion c) = _
    rw [← planeToComplexL2.toHomeomorph.image_frontier]
    change planeToComplexL2 '' frontier (dartOpenRegion c) = _
    rw [frontier_dartOpenRegion hc, P.image_planeToComplexL2_boundary]
  have hJ : IsJordanCurve (frontier UC) := hUC_fr ▸ hS.map_planeToComplexL2.isJordanCurve_boundary
  have hEq := hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded
    (planeToComplexL2.toHomeomorph.isOpenMap _ (isOpen_dartOpenRegion c))
    (planeToComplexL2.lipschitzWith.isBounded_image (isBounded_dartOpenRegion hc))
  rw [hUC_fr, ← interiorRegion_def] at hEq
  rw [openEnclosedRegion_def, ← hEq, preimage_image_eq _ planeToComplexL2.injective]

private lemma ncard_latticePoints_openEnclosedRegion_scaledDartPoly {m : ℤ} (hm0 : 0 < m)
    (hm4 : m ≤ 4) (hS : (scaledDartPoly (m : ℝ)).IsSimple ℝ) :
    (latticePoints (scaledDartPoly (m : ℝ)).openEnclosedRegion).ncard = 0 := by
  have hset : latticePoints (scaledDartPoly (m : ℝ)).openEnclosedRegion = ∅ := by
    rw [openEnclosedRegion_scaledDartPoly (by exact_mod_cast hm0) hS,
      Set.eq_empty_iff_forall_notMem]
    intro z hz; rw [mem_latticePoints] at hz
    simp only [dartOpenRegion, mem_ofPred_eq, intToEuclidean_apply] at hz
    have := Int.cast_pos.mp hz.1; have := Int.cast_pos.mp hz.2.1
    rcases hz.2.2 with h | h
    · have : z 0 + 3 * z 1 < m := by exact_mod_cast h
      omega
    · have : 3 * z 0 + z 1 < m := by exact_mod_cast h
      omega
  rw [hset, ncard_empty]

/-- `Polygon.latticeDartPolygon` contains `0` lattice points in
`latticeDartPolygon.openEnclosedRegion`. -/
theorem ncard_latticePoints_openEnclosedRegion_latticeDartPolygon :
    (latticePoints latticeDartPolygon.openEnclosedRegion).ncard = 0 := by
  have heq : latticeDartPolygon = scaledDartPoly (4 : ℤ) := by
    ext i c; fin_cases i <;> fin_cases c <;> simp [scaledDartPoly]
  exact heq ▸ ncard_latticePoints_openEnclosedRegion_scaledDartPoly (by omega) (by omega)
    (heq ▸ isSimple_latticeDartPolygon)

/-- `Polygon.latticeDartPolygon` contains `10` lattice points on
`latticeDartPolygon.boundary ℝ`. -/
theorem ncard_latticePoints_boundary_latticeDartPolygon :
    (latticePoints (latticeDartPolygon.boundary ℝ)).ncard = 10 := by
  have hpick := isSimple_latticeDartPolygon.pick_theorem_enclosedRegion
    isLatticePolygon_latticeDartPolygon
  rw [measureReal_enclosedRegion_latticeDartPolygon,
    ncard_latticePoints_openEnclosedRegion_latticeDartPolygon] at hpick
  exact_mod_cast (by linarith : ((latticePoints (latticeDartPolygon.boundary ℝ)).ncard : ℝ) = 10)

/-- `Polygon.dartPolygon` contains `0` lattice points in `dartPolygon.openEnclosedRegion`. -/
theorem ncard_latticePoints_openEnclosedRegion_dartPolygon :
    (latticePoints dartPolygon.openEnclosedRegion).ncard = 0 := by
  have heq : dartPolygon = scaledDartPoly (2 : ℤ) := by
    ext i c; fin_cases i <;> fin_cases c <;> simp [scaledDartPoly] <;> norm_num
  exact heq ▸ ncard_latticePoints_openEnclosedRegion_scaledDartPoly (by omega) (by omega)
    (heq ▸ isSimple_dartPolygon)

/-- `Polygon.dartPolygon` contains `5` lattice points on `dartPolygon.boundary ℝ`. -/
theorem ncard_latticePoints_boundary_dartPolygon :
    (latticePoints (dartPolygon.boundary ℝ)).ncard = 5 := by
  have heq : dartPolygon = scaledDartPoly 2 := by
    ext i c; fin_cases i <;> fin_cases c <;> simp [scaledDartPoly] <;> norm_num
  have hS : latticePoints (dartPolygon.boundary ℝ) =
      (({![0, 0], ![1, 0], ![2, 0], ![0, 1], ![0, 2]} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := by
    ext z; rw [heq, mem_latticePoints, mem_boundary_scaledDartPoly_iff (by norm_num)]
    simp only [intToEuclidean_apply, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩
    have hbdR : (0 : ℝ) ≤ z 0 ∧ (z 0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ z 1 ∧ (z 1 : ℝ) ≤ 2 := by
      rcases hz with ⟨h1, h0, hle⟩ | ⟨he, h1, hle⟩ | ⟨he, h0, hle⟩ | ⟨h0, h1, hle⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hbd : 0 ≤ z 0 ∧ z 0 ≤ 2 ∧ 0 ≤ z 1 ∧ z 1 ≤ 2 := ⟨by exact_mod_cast hbdR.1,
      by exact_mod_cast hbdR.2.1, by exact_mod_cast hbdR.2.2.1, by exact_mod_cast hbdR.2.2.2⟩
    have hvec : ∀ a b : ℤ, z 0 = a → z 1 = b → z = ![a, b] := fun a b h0 h1 ↦
      funext fun i ↦ by fin_cases i <;> simp [h0, h1]
    rcases (by omega : z 0 = 0 ∨ z 0 = 1 ∨ z 0 = 2) with hx | hx | hx <;>
    rcases (by omega : z 1 = 0 ∨ z 1 = 1 ∨ z 1 = 2) with hy | hy | hy <;>
    first | (rw [hvec _ _ hx hy]; decide) | (exfalso; simp only [hx, hy] at hz; norm_num at hz)
  rw [hS, Set.ncard_coe_finset]; decide

/-- **Sharpness witness**: `Polygon.dartPolygon` is simple yet fails Pick's area formula because
its reflex vertex `(1/2, 1/2)` is not a lattice point (`1 ≠ 0 + 5 / 2 - 1`). -/
theorem dartPolygon_fails_pick :
    volume.real dartPolygon.enclosedRegion ≠
      ((latticePoints dartPolygon.openEnclosedRegion).ncard : ℝ) +
        ((latticePoints (dartPolygon.boundary ℝ)).ncard : ℝ) / 2 - 1 := by
  rw [measureReal_enclosedRegion_dartPolygon, ncard_latticePoints_openEnclosedRegion_dartPolygon,
    ncard_latticePoints_boundary_dartPolygon]; norm_num

end Witnesses

end Polygon
