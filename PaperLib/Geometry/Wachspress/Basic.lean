module

public import PaperLib.Geometry.Polygon.Regular.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Wachspress Generalized Barycentric Coordinates on Convex Polygons

Wachspress's rational generalized barycentric coordinates on strictly positively convex planar
polygons (`Polygon.IsStrictlyPosConvex`) in Floater's edge-height formulation:

* **Oriented edge heights, corner area factors, and Wachspress weights**:
  `Polygon.edgeHeight`, `Polygon.wachspressAreaFactor`, `Polygon.wachspressWeight`, and
  `Polygon.wachspressWeightSum`, with cyclic relabelling symmetries, affine interpolation along
  segments, continuity, and explicit Fréchet derivatives.
* **Two-dimensional Plücker identity and affine reproduction**:
  `Polygon.areaForm_plucker` yields the vertex-weight telescoping identity
  `Polygon.wachspressWeight_smul_sub_eq` and the fundamental telescoping identity
  `Polygon.sum_wachspressWeight_smul_sub_eq_zero` unconditionally for `3 ≤ n`.
* **Positivity, boundary interpolation, and Fréchet smoothness**:
  on every strictly positively convex polygon, `Polygon.wachspressWeight` is nonnegative on
  `poly.hull ℝ`, strictly positive on `interior (poly.hull ℝ)`, satisfies vertex Kronecker delta
  and interior-edge positivity properties, and has strictly positive denominator
  `0 < poly.wachspressWeightSum o x` on all of `poly.hull ℝ`. Normalized
  `Polygon.wachspressCoord` forms a nonnegative partition of unity reproducing `x ∈ poly.hull ℝ`
  with linear edge interpolation and Fréchet derivative `Polygon.wachspressCoordFDeriv` summing to
  zero.
* **Concrete planar witnesses**:
  centered regular `n`-gons `Polygon.regular n 0 r θ₀` (`3 ≤ n`, `0 < r`, including `n = 12` and
  `n = 16`) have `wachspressCoord ... j 0 = (n : ℝ)⁻¹` and strictly positive denominator on the
  hull; `Polygon.unitSquarePolygon` has unit denominator `1`; while the non-convex
  `Polygon.bowtiePolygon`, the collinear `3`-gon `Polygon.collinearThreePolygon`, and an exterior
  point off `Polygon.rightTrapezoidPolygon` witness vanishing or negative denominators when
  convexity or hull membership fails.

## Main declarations

* `Polygon.edgeHeight`, `Polygon.edgeHeight_def`, `Polygon.edgeHeight_apply`,
  `Polygon.edgeHeight_nonneg_iff`, `Polygon.edgeHeight_pos_iff`, `Polygon.edgeHeight_self`,
  `Polygon.edgeHeight_finRotate_self`, `Polygon.edgeHeight_edgePath`,
  `Polygon.hasFDerivAt_edgeHeight`.
* `Polygon.wachspressAreaFactor`, `Polygon.wachspressAreaFactor_pos`,
  `Polygon.wachspressWeight`, `Polygon.wachspressWeight_def`, `Polygon.wachspressWeight_apply`,
  `Polygon.wachspressWeightFDeriv`, `Polygon.hasFDerivAt_wachspressWeight`,
  `Polygon.continuous_wachspressWeight`.
* `Polygon.wachspressWeightSum`, `Polygon.wachspressWeightSum_def`,
  `Polygon.wachspressWeightSumFDeriv`, `Polygon.hasFDerivAt_wachspressWeightSum`,
  `Polygon.continuous_wachspressWeightSum`.
* `Polygon.areaForm_plucker`, `Polygon.wachspressWeight_smul_sub_eq`,
  `Polygon.sum_wachspressWeight_smul_sub_eq_zero`, `Polygon.sum_wachspressWeight_smul_eq`.
* `Polygon.wachspressWeight_nonneg_of_mem_hull`, `Polygon.wachspressWeight_pos_of_mem_interior`,
  `Polygon.wachspressWeight_vertex`, `Polygon.wachspressWeight_edgePath`,
  `Polygon.wachspressWeightSum_pos_of_mem_hull`.
* `Polygon.wachspressCoord`, `Polygon.wachspressCoord_def`, `Polygon.wachspressCoord_apply`,
  `Polygon.wachspressCoord_nonneg_of_mem_hull`, `Polygon.wachspressCoord_le_one_of_mem_hull`,
  `Polygon.sum_wachspressCoord_of_sum_ne_zero`, `Polygon.sum_wachspressCoord_of_mem_hull`,
  `Polygon.sum_wachspressCoord_smul_of_mem_hull`, `Polygon.wachspressCoord_vertex`,
  `Polygon.wachspressCoord_edgePath`, `Polygon.wachspressCoord_rotate`,
  `Polygon.continuousOn_wachspressCoord_hull`, `Polygon.wachspressCoordFDeriv`,
  `Polygon.hasFDerivAt_wachspressCoord`, `Polygon.hasFDerivAt_wachspressCoord_of_mem_hull`,
  `Polygon.differentiableOn_wachspressCoord_hull`, `Polygon.sum_wachspressCoordFDeriv_eq_zero`.
* `Polygon.wachspressCoord_regular_zero`, `Polygon.wachspressCoord_regular_twelve`,
  `Polygon.wachspressCoord_regular_sixteen`, `Polygon.wachspressWeightSum_pos_regular`,
  `Polygon.wachspressWeightSum_unitSquarePolygon`, `Polygon.wachspressWeightSum_bowtiePolygon`,
  `Polygon.wachspressWeightSum_bowtiePolygon_zero`, `Polygon.collinearThreePolygon`,
  `Polygon.wachspressWeightSum_collinearThreePolygon`, `Polygon.rightTrapezoidPolygon`,
  `Polygon.wachspressWeightSum_rightTrapezoidPolygon_exterior_zero`.

## References

* Théodore Cherrière, *Towards topology optimization of a hybrid-excited machine using recursive
  material interpolation*, arXiv:2404.18625 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module Set
open scoped RealInnerProductSpace

namespace Polygon

private lemma finRotate_ne_self_of_three_le {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n i ≠ i := by
  have : NeZero n := ⟨by omega⟩
  simpa only [finRotate_apply] using TauCeti.add_one_ne_self (by omega) i

private lemma finRotate_finRotate_ne_self_of_three_le {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  have : NeZero n := ⟨by omega⟩
  simpa only [finRotate_apply] using TauCeti.add_one_add_one_ne_self hn i

private lemma finRotate_symm_ne_self_of_three_le {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    (finRotate n).symm j ≠ j := by
  intro heq
  have hrot := congrArg (finRotate n) heq
  rw [Equiv.apply_symm_apply] at hrot
  exact finRotate_ne_self_of_three_le hn j hrot.symm

/-! ### Section 1: Oriented Edge Heights, Area Factors, and Wachspress Weights -/

section Weights

variable {E : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- Oriented perpendicular edge height `o.areaForm (poly.edgeVec i) (x - poly i)` of `x` above
directed edge `i` of `poly`. -/
noncomputable def edgeHeight (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (i : Fin n)
    (x : E) : ℝ :=
  o.areaForm (poly.edgeVec i) (x - poly i)

/-- Definitional unfolding of `Polygon.edgeHeight`. -/
theorem edgeHeight_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (i : Fin n) :
    poly.edgeHeight o i = fun x ↦ o.areaForm (poly.edgeVec i) (x - poly i) := rfl

/-- Evaluation of `Polygon.edgeHeight` at `x : E`. -/
@[simp, grind =]
theorem edgeHeight_apply (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (i : Fin n)
    (x : E) :
    poly.edgeHeight o i x = o.areaForm (poly.edgeVec i) (x - poly i) := rfl

/-- Nonnegativity of `poly.edgeHeight o i x` characterizes membership in
`poly.closedEdgeHalfPlane o i`. -/
theorem edgeHeight_nonneg_iff (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (i : Fin n)
    (x : E) :
    0 ≤ poly.edgeHeight o i x ↔ x ∈ poly.closedEdgeHalfPlane o i := by
  rw [edgeHeight_apply, mem_closedEdgeHalfPlane_iff, vsub_eq_sub]

/-- Strict positivity of `poly.edgeHeight o i x` characterizes membership in
`poly.openEdgeHalfPlane o i`. -/
theorem edgeHeight_pos_iff (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (i : Fin n)
    (x : E) :
    0 < poly.edgeHeight o i x ↔ x ∈ poly.openEdgeHalfPlane o i := by
  rw [edgeHeight_apply, mem_openEdgeHalfPlane_iff, vsub_eq_sub]

/-- The edge height of edge `i` vanishes at its initial vertex `poly i`. -/
theorem edgeHeight_self (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (i : Fin n) :
    poly.edgeHeight o i (poly i) = 0 := by
  simp

/-- The edge height of edge `i` vanishes at its terminal vertex `poly (finRotate n i)`. -/
theorem edgeHeight_finRotate_self (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (i : Fin n) :
    poly.edgeHeight o i (poly (finRotate n i)) = 0 := by
  rw [edgeHeight_apply, ← vsub_eq_sub, ← edgeVec_def, o.areaForm_apply_self]

/-- Cyclic vertex relabelling shifts `Polygon.edgeHeight` along `finRotate n`. -/
theorem edgeHeight_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (i : Fin n)
    (x : E) :
    poly.rotate.edgeHeight o i x = poly.edgeHeight o (finRotate n i) x := by
  rw [edgeHeight_apply, edgeVec_rotate, rotate_apply, edgeHeight_apply]

/-- `Polygon.edgeHeight o k` is affine along line segments `AffineMap.lineMap x y s`. -/
theorem edgeHeight_lineMap (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (k : Fin n)
    (x y : E) (s : ℝ) :
    poly.edgeHeight o k (AffineMap.lineMap x y s) =
      (1 - s) * poly.edgeHeight o k x + s * poly.edgeHeight o k y := by
  rw [edgeHeight_apply, edgeHeight_apply, edgeHeight_apply, AffineMap.lineMap_apply_module]
  have hsub : (1 - s) • x + s • y - poly k =
      (1 - s) • (x - poly k) + s • (y - poly k) := by module
  rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The edge height of edge `i` vanishes identically along `poly.edgePath ℝ i s`. -/
theorem edgeHeight_edgePath (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (i : Fin n)
    (s : ℝ) :
    poly.edgeHeight o i (poly.edgePath ℝ i s) = 0 := by
  rw [edgeHeight_apply,
    show poly.edgePath ℝ i s = AffineMap.lineMap (poly i) (poly (finRotate n i)) s from rfl,
    AffineMap.lineMap_apply, vadd_eq_add, add_sub_cancel_right, ← edgeVec_def,
    map_smul, o.areaForm_apply_self, smul_zero]

/-- Evaluating `edgeHeight o k` along `poly.edgePath ℝ i s` interpolates linearly between the
endpoint edge heights. -/
theorem edgeHeight_edgePath_eq (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (k i : Fin n)
    (s : ℝ) :
    poly.edgeHeight o k (poly.edgePath ℝ i s) =
      (1 - s) * poly.edgeHeight o k (poly i) + s * poly.edgeHeight o k (poly (finRotate n i)) :=
  poly.edgeHeight_lineMap o k (poly i) (poly (finRotate n i)) s

/-- Fréchet derivative of `poly.edgeHeight o i` at any `x : E`. -/
theorem hasFDerivAt_edgeHeight (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (i : Fin n)
    (x : E) :
    HasFDerivAt (poly.edgeHeight o i) (o.areaForm' (poly.edgeVec i)) x := by
  have hcomp := (o.areaForm' (poly.edgeVec i)).hasFDerivAt.comp x (hasFDerivAt_sub_const (poly i))
  rw [ContinuousLinearMap.comp_id] at hcomp
  exact hcomp

/-- Continuity of `poly.edgeHeight o i`. -/
theorem continuous_edgeHeight (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (i : Fin n) :
    Continuous (poly.edgeHeight o i) :=
  continuous_iff_continuousAt.mpr fun x ↦ (poly.hasFDerivAt_edgeHeight o i x).continuousAt

/-- Oriented corner area factor `o.areaForm (poly.edgeVec ((finRotate n).symm j))
(poly.edgeVec j)` at vertex `j` of `poly`. -/
noncomputable def wachspressAreaFactor (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) : ℝ :=
  o.areaForm (poly.edgeVec ((finRotate n).symm j)) (poly.edgeVec j)

/-- Definitional unfolding of `Polygon.wachspressAreaFactor`. -/
theorem wachspressAreaFactor_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) :
    poly.wachspressAreaFactor o j =
      o.areaForm (poly.edgeVec ((finRotate n).symm j)) (poly.edgeVec j) := rfl

/-- Cyclic vertex relabelling shifts `Polygon.wachspressAreaFactor` along `finRotate n`. -/
@[simp, grind =]
theorem wachspressAreaFactor_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) :
    poly.rotate.wachspressAreaFactor o j = poly.wachspressAreaFactor o (finRotate n j) := by
  rw [wachspressAreaFactor_def, edgeVec_rotate, edgeVec_rotate, Equiv.apply_symm_apply,
    wachspressAreaFactor_def, Equiv.symm_apply_apply]

/-- Every corner area factor of a strictly positively convex polygon is strictly positive. -/
theorem wachspressAreaFactor_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (j : Fin n) :
    0 < poly.wachspressAreaFactor o j := by
  rw [wachspressAreaFactor_def]
  simpa only [Equiv.apply_symm_apply] using h.areaForm_edgeVec_pos ((finRotate n).symm j)

/-- Unnormalized Wachspress weight `W_j(x)` at vertex `j` of `poly`, given by the product of
`poly.wachspressAreaFactor o j` and all edge heights `poly.edgeHeight o k x` for edges `k` not
incident to `poly j`. -/
noncomputable def wachspressWeight (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) (x : E) : ℝ :=
  poly.wachspressAreaFactor o j *
    ∏ k ∈ Finset.univ.filter (fun k ↦ k ≠ (finRotate n).symm j ∧ k ≠ j),
      poly.edgeHeight o k x

/-- Definitional unfolding of `Polygon.wachspressWeight`. -/
theorem wachspressWeight_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (j : Fin n) :
    poly.wachspressWeight o j = fun x ↦
      poly.wachspressAreaFactor o j *
        ∏ k ∈ Finset.univ.filter (fun k ↦ k ≠ (finRotate n).symm j ∧ k ≠ j),
          poly.edgeHeight o k x := rfl

/-- Evaluation of `Polygon.wachspressWeight` at `x : E`. -/
@[simp, grind =]
theorem wachspressWeight_apply (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (j : Fin n)
    (x : E) :
    poly.wachspressWeight o j x =
      poly.wachspressAreaFactor o j *
        ∏ k ∈ Finset.univ.filter (fun k ↦ k ≠ (finRotate n).symm j ∧ k ≠ j),
          poly.edgeHeight o k x := rfl

/-- Cyclic vertex relabelling shifts `Polygon.wachspressWeight` along `finRotate n`. -/
theorem wachspressWeight_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (j : Fin n)
    (x : E) :
    poly.rotate.wachspressWeight o j x = poly.wachspressWeight o (finRotate n j) x := by
  rw [wachspressWeight_apply, wachspressWeight_apply, wachspressAreaFactor_rotate,
    Equiv.symm_apply_apply]
  congr 1
  refine Finset.prod_bij (fun k _ ↦ finRotate n k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨fun heq ↦ hk.1 ((finRotate n).symm_apply_eq.mpr heq.symm).symm,
      (finRotate n).injective.ne hk.2⟩
  · intro _ _ _ _ h
    exact (finRotate n).injective h
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    refine ⟨(finRotate n).symm m, ?_, Equiv.apply_symm_apply _ m⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(finRotate n).symm.injective.ne hm.1,
      fun heq ↦ hm.2 ((finRotate n).symm_apply_eq.mp heq)⟩
  · intro k _
    exact poly.edgeHeight_rotate o k x

/-- Explicit Fréchet derivative linear functional of `poly.wachspressWeight o j` at `x : E`. -/
noncomputable def wachspressWeightFDeriv (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) (x : E) : E →L[ℝ] ℝ :=
  let s : Finset (Fin n) := Finset.univ.filter (fun k ↦ k ≠ (finRotate n).symm j ∧ k ≠ j)
  poly.wachspressAreaFactor o j •
    ∑ k ∈ s, (∏ m ∈ s.erase k, poly.edgeHeight o m x) • o.areaForm' (poly.edgeVec k)

/-- Definitional unfolding of `Polygon.wachspressWeightFDeriv`. -/
theorem wachspressWeightFDeriv_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) (x : E) :
    poly.wachspressWeightFDeriv o j x =
      let s : Finset (Fin n) := Finset.univ.filter (fun k ↦ k ≠ (finRotate n).symm j ∧ k ≠ j)
      poly.wachspressAreaFactor o j •
        ∑ k ∈ s, (∏ m ∈ s.erase k, poly.edgeHeight o m x) • o.areaForm' (poly.edgeVec k) := rfl

/-- Fréchet differentiability of `poly.wachspressWeight o j` at every `x : E`. -/
theorem hasFDerivAt_wachspressWeight (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) (x : E) :
    HasFDerivAt (poly.wachspressWeight o j) (poly.wachspressWeightFDeriv o j x) x := by
  have hprod : HasFDerivAt
      (fun y ↦ ∏ k ∈ Finset.univ.filter (fun k ↦ k ≠ (finRotate n).symm j ∧ k ≠ j),
        poly.edgeHeight o k y)
      (∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ (finRotate n).symm j ∧ k ≠ j),
        (∏ m ∈ (Finset.univ.filter (fun k ↦ k ≠ (finRotate n).symm j ∧ k ≠ j)).erase k,
          poly.edgeHeight o m x) • o.areaForm' (poly.edgeVec k)) x :=
    HasFDerivAt.finsetProd fun k _ ↦ poly.hasFDerivAt_edgeHeight o k x
  simpa only [wachspressWeight_def, wachspressWeightFDeriv_def] using
    hprod.const_mul (poly.wachspressAreaFactor o j)

/-- Continuity of `poly.wachspressWeight o j`. -/
theorem continuous_wachspressWeight (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) :
    Continuous (poly.wachspressWeight o j) :=
  continuous_iff_continuousAt.mpr fun x ↦ (poly.hasFDerivAt_wachspressWeight o j x).continuousAt

/-- Total Wachspress weight denominator `∑ j : Fin n, poly.wachspressWeight o j x`. -/
noncomputable def wachspressWeightSum (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (x : E) : ℝ :=
  ∑ j : Fin n, poly.wachspressWeight o j x

/-- Definitional unfolding of `Polygon.wachspressWeightSum`. -/
theorem wachspressWeightSum_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) :
    poly.wachspressWeightSum o = fun x ↦ ∑ j : Fin n, poly.wachspressWeight o j x := rfl

/-- Cyclic vertex relabelling preserves `Polygon.wachspressWeightSum`. -/
@[simp, grind =]
theorem wachspressWeightSum_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (x : E) :
    poly.rotate.wachspressWeightSum o x = poly.wachspressWeightSum o x := by
  rw [wachspressWeightSum, wachspressWeightSum]
  simp_rw [wachspressWeight_rotate]
  exact Equiv.sum_comp (finRotate n) (fun j ↦ poly.wachspressWeight o j x)

/-- Explicit Fréchet derivative linear functional of `poly.wachspressWeightSum o` at `x : E`. -/
noncomputable def wachspressWeightSumFDeriv (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (x : E) : E →L[ℝ] ℝ :=
  ∑ j : Fin n, poly.wachspressWeightFDeriv o j x

/-- Definitional unfolding of `Polygon.wachspressWeightSumFDeriv`. -/
theorem wachspressWeightSumFDeriv_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (x : E) :
    poly.wachspressWeightSumFDeriv o x = ∑ j : Fin n, poly.wachspressWeightFDeriv o j x := rfl

/-- Fréchet differentiability of `poly.wachspressWeightSum o` at every `x : E`. -/
theorem hasFDerivAt_wachspressWeightSum (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (x : E) :
    HasFDerivAt (poly.wachspressWeightSum o) (poly.wachspressWeightSumFDeriv o x) x := by
  simpa only [wachspressWeightSum_def, wachspressWeightSumFDeriv_def] using
    HasFDerivAt.fun_sum fun j _ ↦ poly.hasFDerivAt_wachspressWeight o j x

/-- Continuity of `poly.wachspressWeightSum o`. -/
theorem continuous_wachspressWeightSum (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) :
    Continuous (poly.wachspressWeightSum o) :=
  continuous_iff_continuousAt.mpr fun x ↦ (poly.hasFDerivAt_wachspressWeightSum o x).continuousAt

end Weights

/-! ### Section 2: 2D Plücker Identity and Wachspress Linear Precision -/

section Reproduction

variable {E : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- **Two-dimensional Plücker identity**: for any vectors `u v w : E` in an oriented Euclidean
plane `(E, o)`, `o.areaForm u v • w = o.areaForm w v • u + o.areaForm u w • v`. -/
theorem areaForm_plucker (o : Orientation ℝ E (Fin 2)) (u v w : E) :
    o.areaForm u v • w = o.areaForm w v • u + o.areaForm u w • v := by
  let b := o.finOrthonormalBasis Nat.two_pos Fact.out
  have hb : o.volumeForm = b.toBasis.det :=
    o.volumeForm_robust b (o.finOrthonormalBasis_orientation Nat.two_pos Fact.out)
  have hdet : ∀ x y : E,
      o.areaForm x y =
        b.toBasis.repr x 0 * b.toBasis.repr y 1 - b.toBasis.repr x 1 * b.toBasis.repr y 0 :=
    fun x y ↦ by
      rw [o.areaForm_to_volumeForm, hb, Basis.det_apply, Matrix.det_fin_two]
      simp [Basis.toMatrix_apply]
      ring
  apply b.toBasis.ext_elem
  intro i
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hdet]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> ring

/-- **Key vertex-weight telescoping identity**: whenever `3 ≤ n`, `poly.wachspressWeight o j x •
(poly j - x)` splits as a cyclic difference between incoming and outgoing edge terms at `j`. -/
theorem wachspressWeight_smul_sub_eq (hn : 3 ≤ n) (o : Orientation ℝ E (Fin 2))
    (poly : Polygon E n) (j : Fin n) (x : E) :
    poly.wachspressWeight o j x • (poly j - x) =
      (∏ m ∈ Finset.univ.erase ((finRotate n).symm j), poly.edgeHeight o m x) •
          poly.edgeVec ((finRotate n).symm j) -
        (∏ m ∈ Finset.univ.erase j, poly.edgeHeight o m x) • poly.edgeVec j := by
  set j' : Fin n := (finRotate n).symm j
  set S : Finset (Fin n) := Finset.univ.filter (fun k ↦ k ≠ j' ∧ k ≠ j)
  have hne : j' ≠ j := finRotate_symm_ne_self_of_three_le hn j
  have her1 : Finset.univ.erase j' = insert j S := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_filter,
      S]
    by_cases hkj : k = j <;> simp [hkj, hne.symm]
  have her2 : Finset.univ.erase j = insert j' S := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_filter,
      S]
    by_cases hkj : k = j' <;> simp [hkj, hne]
  have hj_not : j ∉ S := by simp [S]
  have hj'_not : j' ∉ S := by simp [S]
  have hp1 : ∏ m ∈ Finset.univ.erase j', poly.edgeHeight o m x =
      poly.edgeHeight o j x * ∏ m ∈ S, poly.edgeHeight o m x := by
    rw [her1, Finset.prod_insert hj_not]
  have hp2 : ∏ m ∈ Finset.univ.erase j, poly.edgeHeight o m x =
      poly.edgeHeight o j' x * ∏ m ∈ S, poly.edgeHeight o m x := by
    rw [her2, Finset.prod_insert hj'_not]
  have hwv : o.areaForm (poly j - x) (poly.edgeVec j) = poly.edgeHeight o j x := by
    rw [o.areaForm_swap, ← map_neg, neg_sub, edgeHeight_apply]
  have huw : o.areaForm (poly.edgeVec j') (poly j - x) = -poly.edgeHeight o j' x := by
    have hej : poly.edgeVec j' = poly j - poly j' := by
      rw [edgeVec_def, Equiv.apply_symm_apply, vsub_eq_sub]
    have hsub : poly j - x = poly.edgeVec j' - (x - poly j') := by
      rw [hej]
      abel
    rw [hsub, map_sub, o.areaForm_apply_self, zero_sub, edgeHeight_apply]
  have hpl := areaForm_plucker o (poly.edgeVec j') (poly.edgeVec j) (poly j - x)
  rw [hwv, huw, ← wachspressAreaFactor_def] at hpl
  rw [wachspressWeight_apply, mul_comm, ← smul_smul, hp1, hp2]
  change (∏ m ∈ S, poly.edgeHeight o m x) • (poly.wachspressAreaFactor o j • (poly j - x)) = _
  rw [hpl]
  simp only [smul_add, smul_neg, smul_smul, neg_smul, sub_eq_add_neg, mul_comm]

/-- **Fundamental Wachspress telescoping identity**: for `3 ≤ n` and every `x : E`,
`∑ j : Fin n, poly.wachspressWeight o j x • (poly j - x) = 0`. -/
theorem sum_wachspressWeight_smul_sub_eq_zero (hn : 3 ≤ n) (o : Orientation ℝ E (Fin 2))
    (poly : Polygon E n) (x : E) :
    ∑ j : Fin n, poly.wachspressWeight o j x • (poly j - x) = 0 := by
  simp_rw [poly.wachspressWeight_smul_sub_eq hn o, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate n).symm
    (fun k ↦ (∏ m ∈ Finset.univ.erase k, poly.edgeHeight o m x) • poly.edgeVec k), sub_self]

/-- Unnormalized affine reproduction identity: whenever `3 ≤ n`,
`∑ j : Fin n, poly.wachspressWeight o j x • poly j = poly.wachspressWeightSum o x • x`. -/
theorem sum_wachspressWeight_smul_eq (hn : 3 ≤ n) (o : Orientation ℝ E (Fin 2))
    (poly : Polygon E n) (x : E) :
    ∑ j : Fin n, poly.wachspressWeight o j x • poly j = poly.wachspressWeightSum o x • x := by
  have hzero := poly.sum_wachspressWeight_smul_sub_eq_zero hn o x
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at hzero
  change ∑ j : Fin n, poly.wachspressWeight o j x • poly j -
      poly.wachspressWeightSum o x • x = 0 at hzero
  exact sub_eq_zero.mp hzero

end Reproduction

/-! ### Section 3: Positivity on the Hull, Interior, Vertices, and Boundary Edges -/

section Positivity

variable {E : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- On a strictly positively convex polygon, every unnormalized Wachspress weight is nonnegative on
`poly.hull ℝ`. -/
theorem wachspressWeight_nonneg_of_mem_hull {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (j : Fin n) {x : E} (hx : x ∈ poly.hull ℝ) :
    0 ≤ poly.wachspressWeight o j x := by
  have hx_closed := mem_iInter.mp (hull_subset_iInter_closedEdgeHalfPlane h.isWeaklyPosConvex hx)
  rw [wachspressWeight_apply]
  exact mul_nonneg (wachspressAreaFactor_pos h j).le
    (Finset.prod_nonneg fun k _ ↦ (poly.edgeHeight_nonneg_iff o k x).mpr (hx_closed k))

/-- On a strictly positively convex polygon, every unnormalized Wachspress weight is strictly
positive on `interior (poly.hull ℝ)`. -/
theorem wachspressWeight_pos_of_mem_interior {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (j : Fin n) {x : E} (hx : x ∈ interior (poly.hull ℝ)) :
    0 < poly.wachspressWeight o j x := by
  rw [h.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter] at hx
  rw [wachspressWeight_apply]
  exact mul_pos (wachspressAreaFactor_pos h j)
    (Finset.prod_pos fun k _ ↦ (poly.edgeHeight_pos_iff o k x).mpr (hx k))

/-- At vertex `poly j` of a strictly positively convex polygon, `poly.wachspressWeight o j (poly j)`
is strictly positive. -/
theorem wachspressWeight_apply_self_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (j : Fin n) :
    0 < poly.wachspressWeight o j (poly j) := by
  rw [wachspressWeight_apply]
  refine mul_pos (wachspressAreaFactor_pos h j) (Finset.prod_pos fun k hk ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  rw [edgeHeight_pos_iff]
  exact h.vertex_mem_openEdgeHalfPlane k j hk.2.symm fun heq ↦
    hk.1 ((finRotate n).symm_apply_eq.mpr heq).symm

/-- For any polygon with `3 ≤ n` and `m ≠ j`, `poly.wachspressWeight o j (poly m) = 0`. -/
theorem wachspressWeight_apply_ne (hn : 3 ≤ n) (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    {j m : Fin n} (hmj : m ≠ j) :
    poly.wachspressWeight o j (poly m) = 0 := by
  rw [wachspressWeight_apply]
  suffices hprod :
      ∏ k ∈ Finset.univ.filter (fun k ↦ k ≠ (finRotate n).symm j ∧ k ≠ j),
        poly.edgeHeight o k (poly m) = 0 by
    rw [hprod, mul_zero]
  by_cases hm_symm : m = (finRotate n).symm j
  · let k : Fin n := (finRotate n).symm m
    have hk_mem : k ∈ Finset.univ.filter (fun k ↦ k ≠ (finRotate n).symm j ∧ k ≠ j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, k]
      refine ⟨?_, ?_⟩
      · rw [← hm_symm]
        exact finRotate_symm_ne_self_of_three_le hn m
      · intro heq
        have hrot := congrArg (fun t ↦ finRotate n (finRotate n t)) heq
        rw [Equiv.apply_symm_apply, hm_symm, Equiv.apply_symm_apply] at hrot
        exact finRotate_finRotate_ne_self_of_three_le hn j hrot.symm
    refine Finset.prod_eq_zero hk_mem ?_
    have hk_rot : finRotate n k = m := Equiv.apply_symm_apply _ m
    rw [← hk_rot]
    exact poly.edgeHeight_finRotate_self o k
  · have hm_mem : m ∈ Finset.univ.filter (fun k ↦ k ≠ (finRotate n).symm j ∧ k ≠ j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hm_symm, hmj⟩
    exact Finset.prod_eq_zero hm_mem (poly.edgeHeight_self o m)

/-- Vertex characterization of `Polygon.wachspressWeight`: strictly positive at `m = j` and `0`
at `m ≠ j`. -/
theorem wachspressWeight_vertex {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (j m : Fin n) :
    (m = j → 0 < poly.wachspressWeight o j (poly m)) ∧
      (m ≠ j → poly.wachspressWeight o j (poly m) = 0) :=
  ⟨fun hmj ↦ hmj ▸ wachspressWeight_apply_self_pos h j,
    fun hmj ↦ poly.wachspressWeight_apply_ne h.three_le o hmj⟩

/-- Along any open boundary edge `poly.edgePath ℝ i s` (`s ∈ (0, 1)`) of a strictly positively
convex polygon, every non-incident edge `k ≠ i` has strictly positive edge height. -/
theorem edgeHeight_edgePath_pos_of_ne {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) {i k : Fin n} (hki : k ≠ i) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < poly.edgeHeight o k (poly.edgePath ℝ i s) := by
  rw [poly.edgeHeight_edgePath_eq]
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hi_nn : 0 ≤ poly.edgeHeight o k (poly i) :=
    (poly.edgeHeight_nonneg_iff o k _).mpr (h.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane k i)
  have hrot_nn : 0 ≤ poly.edgeHeight o k (poly (finRotate n i)) :=
    (poly.edgeHeight_nonneg_iff o k _).mpr
      (h.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane k (finRotate n i))
  by_cases hrot : finRotate n k = i
  · have hrot_pos : 0 < poly.edgeHeight o k (poly (finRotate n i)) := by
      rw [edgeHeight_pos_iff]
      refine h.vertex_mem_openEdgeHalfPlane k (finRotate n i) ?_ ?_
      · rw [← hrot]
        exact finRotate_finRotate_ne_self_of_three_le h.three_le k
      · rw [← hrot]
        exact (finRotate n).injective.ne (finRotate_ne_self_of_three_le h.three_le k)
    nlinarith
  · have hi_pos : 0 < poly.edgeHeight o k (poly i) := by
      rw [edgeHeight_pos_iff]
      exact h.vertex_mem_openEdgeHalfPlane k i hki.symm fun heq ↦ hrot heq.symm
    nlinarith

/-- Along an open boundary edge `poly.edgePath ℝ i s` (`s ∈ (0, 1)`) of a strictly positively
convex polygon, `edgeHeight o i` vanishes, non-incident edge heights are strictly positive, and
the endpoint weights `W_i` and `W_{finRotate n i}` are strictly positive while others vanish. -/
theorem wachspressWeight_edgePath {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (i : Fin n) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    poly.edgeHeight o i (poly.edgePath ℝ i s) = 0 ∧
      (∀ k : Fin n, k ≠ i → 0 < poly.edgeHeight o k (poly.edgePath ℝ i s)) ∧
      0 < poly.wachspressWeight o i (poly.edgePath ℝ i s) ∧
      0 < poly.wachspressWeight o (finRotate n i) (poly.edgePath ℝ i s) ∧
      (∀ j : Fin n, j ≠ i → j ≠ finRotate n i →
        poly.wachspressWeight o j (poly.edgePath ℝ i s) = 0) := by
  refine ⟨poly.edgeHeight_edgePath o i s,
    fun k hki ↦ edgeHeight_edgePath_pos_of_ne h hki hs, ?_, ?_, ?_⟩
  · rw [wachspressWeight_apply]
    refine mul_pos (wachspressAreaFactor_pos h i) (Finset.prod_pos fun k hk ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact edgeHeight_edgePath_pos_of_ne h hk.2 hs
  · rw [wachspressWeight_apply]
    refine mul_pos (wachspressAreaFactor_pos h (finRotate n i)) (Finset.prod_pos fun k hk ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hk
    exact edgeHeight_edgePath_pos_of_ne h hk.1 hs
  · intro j hji hjr
    rw [wachspressWeight_apply]
    have hi_mem : i ∈ Finset.univ.filter (fun k ↦ k ≠ (finRotate n).symm j ∧ k ≠ j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun heq ↦ hjr ((finRotate n).symm_apply_eq.mp heq.symm), hji.symm⟩
    rw [Finset.prod_eq_zero hi_mem (poly.edgeHeight_edgePath o i s), mul_zero]

/-- **Strict positivity of the Wachspress denominator on all of `poly.hull ℝ`**: for every
strictly positively convex polygon `poly` and every `x ∈ poly.hull ℝ`,
`0 < poly.wachspressWeightSum o x`. -/
theorem wachspressWeightSum_pos_of_mem_hull {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) {x : E} (hx : x ∈ poly.hull ℝ) :
    0 < poly.wachspressWeightSum o x := by
  have hnn : ∀ j : Fin n, 0 ≤ poly.wachspressWeight o j x :=
    fun j ↦ wachspressWeight_nonneg_of_mem_hull h j hx
  rw [wachspressWeightSum]
  by_cases hint : x ∈ interior (poly.hull ℝ)
  · have hn : 0 < n := by have := h.three_le; omega
    exact Finset.sum_pos' (fun j _ ↦ hnn j)
      ⟨⟨0, hn⟩, Finset.mem_univ _, wachspressWeight_pos_of_mem_interior h ⟨0, hn⟩ hint⟩
  · have hx_front : x ∈ frontier (poly.hull ℝ) := ⟨subset_closure hx, hint⟩
    rw [h.frontier_hull_eq_boundary, mem_boundary_iff] at hx_front
    obtain ⟨i, s, hs, rfl⟩ := hx_front
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [show poly.edgePath ℝ i 0 = poly i from AffineMap.lineMap_apply_zero _ _] at hnn ⊢
      exact Finset.sum_pos' (fun j _ ↦ hnn j)
        ⟨i, Finset.mem_univ _, wachspressWeight_apply_self_pos h i⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · rw [show poly.edgePath ℝ i 1 = poly (finRotate n i) from
            AffineMap.lineMap_apply_one _ _] at hnn ⊢
        exact Finset.sum_pos' (fun j _ ↦ hnn j)
          ⟨finRotate n i, Finset.mem_univ _, wachspressWeight_apply_self_pos h (finRotate n i)⟩
      · exact Finset.sum_pos' (fun j _ ↦ hnn j)
          ⟨i, Finset.mem_univ _, (wachspressWeight_edgePath h i ⟨hs0, hs1⟩).2.2.1⟩

/-- Nonvanishing of `poly.wachspressWeightSum o x` on `poly.hull ℝ`. -/
theorem wachspressWeightSum_ne_zero_of_mem_hull {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) {x : E} (hx : x ∈ poly.hull ℝ) :
    poly.wachspressWeightSum o x ≠ 0 :=
  (wachspressWeightSum_pos_of_mem_hull h hx).ne'

end Positivity

private lemma hasFDerivAt_fun_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • (f' - (f x / g x) • g')) x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (g x)⁻¹ (g x)⁻¹).comp g') x :=
    (hasFDerivAt_inv' hg0).comp x hg
  refine ((hf.fun_mul hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ div_eq_mul_inv (f y) (g y))).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_neg,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  field_simp [hg0]
  ring

/-! ### Section 4: Normalized Wachspress Generalized Barycentric Coordinates & Smoothness -/

section Coordinates

variable {E : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- Normalized Wachspress generalized barycentric coordinate `W_j(x) / ∑ k, W_k(x)` at vertex `j`
of `poly`. -/
noncomputable def wachspressCoord (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) (x : E) : ℝ :=
  poly.wachspressWeight o j x / poly.wachspressWeightSum o x

/-- Definitional unfolding of `Polygon.wachspressCoord`. -/
theorem wachspressCoord_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (j : Fin n) :
    poly.wachspressCoord o j = fun x ↦
      poly.wachspressWeight o j x / poly.wachspressWeightSum o x := rfl

/-- Evaluation of `Polygon.wachspressCoord` at `x : E`. -/
@[simp, grind =]
theorem wachspressCoord_apply (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (j : Fin n)
    (x : E) :
    poly.wachspressCoord o j x =
      poly.wachspressWeight o j x / poly.wachspressWeightSum o x := rfl

/-- Cyclic vertex relabelling shifts `Polygon.wachspressCoord` along `finRotate n`. -/
theorem wachspressCoord_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n) (j : Fin n)
    (x : E) :
    poly.rotate.wachspressCoord o j x = poly.wachspressCoord o (finRotate n j) x := by
  rw [wachspressCoord_apply, wachspressCoord_apply, wachspressWeight_rotate,
    wachspressWeightSum_rotate]

/-- On a strictly positively convex polygon, `poly.wachspressCoord o j x` is nonnegative on
`poly.hull ℝ`. -/
theorem wachspressCoord_nonneg_of_mem_hull {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (j : Fin n) {x : E} (hx : x ∈ poly.hull ℝ) :
    0 ≤ poly.wachspressCoord o j x :=
  div_nonneg (wachspressWeight_nonneg_of_mem_hull h j hx)
    (wachspressWeightSum_pos_of_mem_hull h hx).le

/-- On a strictly positively convex polygon, `poly.wachspressCoord o j x` is strictly positive on
`interior (poly.hull ℝ)`. -/
theorem wachspressCoord_pos_of_mem_interior {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (j : Fin n) {x : E} (hx : x ∈ interior (poly.hull ℝ)) :
    0 < poly.wachspressCoord o j x :=
  div_pos (wachspressWeight_pos_of_mem_interior h j hx)
    (wachspressWeightSum_pos_of_mem_hull h (interior_subset hx))

/-- On a strictly positively convex polygon, `poly.wachspressCoord o j x ≤ 1` on `poly.hull ℝ`. -/
theorem wachspressCoord_le_one_of_mem_hull {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (j : Fin n) {x : E} (hx : x ∈ poly.hull ℝ) :
    poly.wachspressCoord o j x ≤ 1 := by
  rw [wachspressCoord_apply]
  refine div_le_one_of_le₀ ?_ (wachspressWeightSum_pos_of_mem_hull h hx).le
  rw [wachspressWeightSum]
  exact Finset.single_le_sum (fun k _ ↦ wachspressWeight_nonneg_of_mem_hull h k hx)
    (Finset.mem_univ j)

/-- Partition of unity wherever `poly.wachspressWeightSum o x ≠ 0`. -/
theorem sum_wachspressCoord_of_sum_ne_zero (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    {x : E} (hx : poly.wachspressWeightSum o x ≠ 0) :
    ∑ j : Fin n, poly.wachspressCoord o j x = 1 := by
  simp_rw [wachspressCoord_apply, ← Finset.sum_div]
  change poly.wachspressWeightSum o x / poly.wachspressWeightSum o x = 1
  exact div_self hx

/-- Partition of unity on `poly.hull ℝ` for every strictly positively convex polygon. -/
theorem sum_wachspressCoord_of_mem_hull {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) {x : E} (hx : x ∈ poly.hull ℝ) :
    ∑ j : Fin n, poly.wachspressCoord o j x = 1 :=
  poly.sum_wachspressCoord_of_sum_ne_zero o (wachspressWeightSum_ne_zero_of_mem_hull h hx)

/-- Linear precision wherever `poly.wachspressWeightSum o x ≠ 0` when `3 ≤ n`. -/
theorem sum_wachspressCoord_smul_of_sum_ne_zero (hn : 3 ≤ n) (o : Orientation ℝ E (Fin 2))
    (poly : Polygon E n) {x : E} (hx : poly.wachspressWeightSum o x ≠ 0) :
    ∑ j : Fin n, poly.wachspressCoord o j x • poly j = x := by
  simp_rw [wachspressCoord_apply, div_eq_inv_mul, ← smul_smul, ← Finset.smul_sum,
    poly.sum_wachspressWeight_smul_eq hn o x, smul_smul, inv_mul_cancel₀ hx, one_smul]

/-- **Barycentric reproduction on `poly.hull ℝ`**: for every strictly positively convex polygon and
every `x ∈ poly.hull ℝ`, `∑ j : Fin n, poly.wachspressCoord o j x • poly j = x`. -/
theorem sum_wachspressCoord_smul_of_mem_hull {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) {x : E} (hx : x ∈ poly.hull ℝ) :
    ∑ j : Fin n, poly.wachspressCoord o j x • poly j = x :=
  poly.sum_wachspressCoord_smul_of_sum_ne_zero h.three_le o
    (wachspressWeightSum_ne_zero_of_mem_hull h hx)

/-- Kronecker delta property at vertices: `poly.wachspressCoord o j (poly m) = if j = m then 1 else
0`. -/
theorem wachspressCoord_vertex {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (j m : Fin n) :
    poly.wachspressCoord o j (poly m) = if j = m then 1 else 0 := by
  by_cases hjm : j = m
  · subst hjm
    have hsum_eq : poly.wachspressWeightSum o (poly j) = poly.wachspressWeight o j (poly j) := by
      rw [wachspressWeightSum]
      exact Finset.sum_eq_single j
        (fun k _ hkj ↦ poly.wachspressWeight_apply_ne h.three_le o hkj.symm)
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)
    rw [wachspressCoord_apply, hsum_eq, div_self (wachspressWeight_apply_self_pos h j).ne']
    simp
  · rw [wachspressCoord_apply, poly.wachspressWeight_apply_ne h.three_le o (Ne.symm hjm), zero_div]
    simp [hjm]

/-- Piecewise-linear boundary edge interpolation: along `poly.edgePath ℝ i s` (`s ∈ [0, 1]`),
`poly.wachspressCoord o j` equals `1 - s` at `i`, `s` at `finRotate n i`, and `0` elsewhere. -/
theorem wachspressCoord_edgePath {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (i : Fin n) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin n) :
    poly.wachspressCoord o j (poly.edgePath ℝ i s) =
      if j = i then 1 - s else if j = finRotate n i then s else 0 := by
  have hne : i ≠ finRotate n i := (finRotate_ne_self_of_three_le h.three_le i).symm
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [show poly.edgePath ℝ i 0 = poly i from AffineMap.lineMap_apply_zero _ _,
      wachspressCoord_vertex h j i]
    split_ifs with hji hjr
    · norm_num
    · rfl
    · rfl
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · rw [show poly.edgePath ℝ i 1 = poly (finRotate n i) from AffineMap.lineMap_apply_one _ _,
        wachspressCoord_vertex h j (finRotate n i)]
      split_ifs with hjr hji
      · exact absurd (hji.symm.trans hjr) hne
      · rfl
      · norm_num
      · rfl
    · set x : E := poly.edgePath ℝ i s
      have hx_hull : x ∈ poly.hull ℝ :=
        poly.edgeSet_subset_hull ℝ i (poly.edgePath_mem_edgeSet i hs)
      have hw_other : ∀ k : Fin n, k ≠ i → k ≠ finRotate n i →
          poly.wachspressCoord o k x = 0 := fun k hki hkr ↦ by
        rw [wachspressCoord_apply,
          (wachspressWeight_edgePath h i ⟨hs0, hs1⟩).2.2.2.2 k hki hkr, zero_div]
      have hsum1 : ∑ k : Fin n, poly.wachspressCoord o k x =
          poly.wachspressCoord o i x + poly.wachspressCoord o (finRotate n i) x := by
        rw [← Finset.sum_subset (Finset.subset_univ {i, finRotate n i}) (fun k _ hk ↦ ?_),
          Finset.sum_pair hne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hw_other k hk.1 hk.2
      have hsum_vec : ∑ k : Fin n, poly.wachspressCoord o k x • poly k =
          poly.wachspressCoord o i x • poly i +
            poly.wachspressCoord o (finRotate n i) x • poly (finRotate n i) := by
        rw [← Finset.sum_subset (Finset.subset_univ {i, finRotate n i}) (fun k _ hk ↦ ?_),
          Finset.sum_pair hne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [hw_other k hk.1 hk.2, zero_smul]
      have hc1 : poly.wachspressCoord o i x + poly.wachspressCoord o (finRotate n i) x = 1 :=
        hsum1.symm.trans (sum_wachspressCoord_of_mem_hull h hx_hull)
      have hvec : poly.wachspressCoord o i x • poly i +
          poly.wachspressCoord o (finRotate n i) x • poly (finRotate n i) =
            (1 - s) • poly i + s • poly (finRotate n i) := by
        rw [← hsum_vec, sum_wachspressCoord_smul_of_mem_hull h hx_hull]
        change AffineMap.lineMap (poly i) (poly (finRotate n i)) s = _
        exact AffineMap.lineMap_apply_module _ _ _
      have hed : (poly.wachspressCoord o (finRotate n i) x - s) • poly.edgeVec i = 0 := by
        have hci : poly.wachspressCoord o i x = 1 - poly.wachspressCoord o (finRotate n i) x :=
          eq_sub_of_add_eq hc1
        rw [hci] at hvec
        rw [edgeVec_def, vsub_eq_sub, ← sub_eq_zero.mpr hvec]
        module
      have he_ne : poly.edgeVec i ≠ 0 := by
        rw [edgeVec_def, vsub_ne_zero]
        exact (h.isWeaklyPosConvex.hasNondegenerateEdges i).symm
      have hcr : poly.wachspressCoord o (finRotate n i) x = s :=
        sub_eq_zero.mp ((smul_eq_zero.mp hed).resolve_right he_ne)
      have hci : poly.wachspressCoord o i x = 1 - s := by linarith
      split_ifs with hji hjr
      · exact hji ▸ hci
      · exact hjr ▸ hcr
      · exact hw_other j hji hjr

/-- Continuity of `poly.wachspressCoord o j` on the open nonvanishing locus
`{x : E | poly.wachspressWeightSum o x ≠ 0}`. -/
theorem continuousOn_wachspressCoord (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) :
    ContinuousOn (poly.wachspressCoord o j) {x : E | poly.wachspressWeightSum o x ≠ 0} :=
  (poly.continuous_wachspressWeight o j).continuousOn.div
    (poly.continuous_wachspressWeightSum o).continuousOn (fun _ hx ↦ hx)

/-- Continuity of `poly.wachspressCoord o j` on `poly.hull ℝ` for every strictly positively
convex polygon. -/
theorem continuousOn_wachspressCoord_hull {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (j : Fin n) :
    ContinuousOn (poly.wachspressCoord o j) (poly.hull ℝ) :=
  (poly.continuousOn_wachspressCoord o j).mono fun _ hx ↦
    wachspressWeightSum_ne_zero_of_mem_hull h hx

/-- Explicit Fréchet derivative linear functional of `poly.wachspressCoord o j` at `x : E`. -/
noncomputable def wachspressCoordFDeriv (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) (x : E) : E →L[ℝ] ℝ :=
  (poly.wachspressWeightSum o x)⁻¹ •
    (poly.wachspressWeightFDeriv o j x -
      poly.wachspressCoord o j x • poly.wachspressWeightSumFDeriv o x)

/-- Definitional unfolding of `Polygon.wachspressCoordFDeriv`. -/
theorem wachspressCoordFDeriv_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) (x : E) :
    poly.wachspressCoordFDeriv o j x =
      (poly.wachspressWeightSum o x)⁻¹ •
        (poly.wachspressWeightFDeriv o j x -
          poly.wachspressCoord o j x • poly.wachspressWeightSumFDeriv o x) := rfl

/-- Quotient-rule presentation of `Polygon.wachspressCoordFDeriv`. -/
theorem wachspressCoordFDeriv_eq_quot (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) (x : E) :
    poly.wachspressCoordFDeriv o j x =
      (poly.wachspressWeightSum o x ^ 2)⁻¹ •
        (poly.wachspressWeightSum o x • poly.wachspressWeightFDeriv o j x -
          poly.wachspressWeight o j x • poly.wachspressWeightSumFDeriv o x) := by
  ext v
  simp only [wachspressCoordFDeriv_def, wachspressCoord_apply, FunLike.coe_smul, FunLike.coe_sub,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases h0 : poly.wachspressWeightSum o x = 0
  · simp [h0]
  · field_simp [h0]

/-- Fréchet differentiability of `poly.wachspressCoord o j` at any `x` with
`poly.wachspressWeightSum o x ≠ 0`. -/
theorem hasFDerivAt_wachspressCoord (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) {x : E} (hx : poly.wachspressWeightSum o x ≠ 0) :
    HasFDerivAt (poly.wachspressCoord o j) (poly.wachspressCoordFDeriv o j x) x :=
  hasFDerivAt_fun_div_real (poly.hasFDerivAt_wachspressWeight o j x)
    (poly.hasFDerivAt_wachspressWeightSum o x) hx

/-- Fréchet differentiability of `poly.wachspressCoord o j` at every point `x ∈ poly.hull ℝ` of a
strictly positively convex polygon. -/
theorem hasFDerivAt_wachspressCoord_of_mem_hull {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (j : Fin n) {x : E} (hx : x ∈ poly.hull ℝ) :
    HasFDerivAt (poly.wachspressCoord o j) (poly.wachspressCoordFDeriv o j x) x :=
  poly.hasFDerivAt_wachspressCoord o j (wachspressWeightSum_ne_zero_of_mem_hull h hx)

/-- Differentiability of `poly.wachspressCoord o j` at every point `x ∈ poly.hull ℝ` of a strictly
positively convex polygon. -/
theorem differentiableAt_wachspressCoord_of_mem_hull {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon E n} (h : poly.IsStrictlyPosConvex o) (j : Fin n) {x : E}
    (hx : x ∈ poly.hull ℝ) :
    DifferentiableAt ℝ (poly.wachspressCoord o j) x :=
  (hasFDerivAt_wachspressCoord_of_mem_hull h j hx).differentiableAt

/-- Differentiability of `poly.wachspressCoord o j` on `{x : E | poly.wachspressWeightSum o x ≠
0}`. -/
theorem differentiableOn_wachspressCoord (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (j : Fin n) :
    DifferentiableOn ℝ (poly.wachspressCoord o j) {x : E | poly.wachspressWeightSum o x ≠ 0} :=
  fun _ hx ↦
    (HasFDerivAt.differentiableAt (poly.hasFDerivAt_wachspressCoord o j hx)).differentiableWithinAt

/-- Differentiability of `poly.wachspressCoord o j` on `poly.hull ℝ` for every strictly positively
convex polygon. -/
theorem differentiableOn_wachspressCoord_hull {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (j : Fin n) :
    DifferentiableOn ℝ (poly.wachspressCoord o j) (poly.hull ℝ) :=
  fun _ hx ↦ (HasFDerivAt.differentiableAt
    (hasFDerivAt_wachspressCoord_of_mem_hull h j hx)).differentiableWithinAt

/-- Exact value of `fderiv ℝ (poly.wachspressCoord o j) x` on `poly.hull ℝ` for every strictly
positively convex polygon. -/
theorem fderiv_wachspressCoord_of_mem_hull {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (j : Fin n) {x : E} (hx : x ∈ poly.hull ℝ) :
    fderiv ℝ (poly.wachspressCoord o j) x = poly.wachspressCoordFDeriv o j x :=
  (hasFDerivAt_wachspressCoord_of_mem_hull h j hx).fderiv

/-- The Fréchet derivatives `poly.wachspressCoordFDeriv o j x` sum to zero across all vertices
`j : Fin n`. -/
theorem sum_wachspressCoordFDeriv_eq_zero (o : Orientation ℝ E (Fin 2)) (poly : Polygon E n)
    (x : E) :
    ∑ j : Fin n, poly.wachspressCoordFDeriv o j x = 0 := by
  by_cases h0 : poly.wachspressWeightSum o x = 0
  · simp [wachspressCoordFDeriv_def, h0]
  · simp_rw [wachspressCoordFDeriv_def, ← Finset.smul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_smul, ← wachspressWeightSumFDeriv_def,
      poly.sum_wachspressCoord_of_sum_ne_zero o h0, one_smul, sub_self, smul_zero]

end Coordinates

/-! ### Section 5: Concrete Witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

open EuclideanGeometry

private lemma finRotate_val_or_last {n : ℕ} (k : Fin n) :
    ((finRotate n k : ℕ) = (k : ℕ) + 1) ∨ ((finRotate n k : ℕ) = 0 ∧ (k : ℕ) + 1 = n) := by
  rw [Fin.coe_finRotate_eq_ite]
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

private lemma regular_zero_coords {n : ℕ} (r θ₀ : ℝ) (k : Fin n) :
    regular n 0 r θ₀ k 0 = r * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n) ∧
      regular n 0 r θ₀ k 1 = r * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n) := by
  refine ⟨by simp [regular_apply], ?_⟩
  simp [regular_apply]

private lemma regular_next_coord {n : ℕ} (hn : 1 ≤ n) (r θ₀ : ℝ) (k : Fin n) :
    regular n 0 r θ₀ (finRotate n k) 0 =
        r * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n + 2 * Real.pi / n) ∧
      regular n 0 r θ₀ (finRotate n k) 1 =
        r * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n + 2 * Real.pi / n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hc, hs⟩ := regular_zero_coords r θ₀ (finRotate n k)
  rcases finRotate_val_or_last k with h | ⟨h0, hkn⟩
  · rw [h, Nat.cast_add, Nat.cast_one] at hc hs
    have harg : θ₀ + 2 * Real.pi * ((k : ℝ) + 1) / n =
        θ₀ + 2 * Real.pi * (k : ℝ) / n + 2 * Real.pi / n := by ring
    exact ⟨by rwa [harg] at hc, by rwa [harg] at hs⟩
  · have hkn' : (n : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hkn.symm
    have harg : θ₀ + 2 * Real.pi * (k : ℝ) / n + 2 * Real.pi / n = θ₀ + 2 * Real.pi := by
      rw [hkn']
      field_simp [hn0]
      ring
    rw [h0, Nat.cast_zero, mul_zero, zero_div, add_zero] at hc hs
    rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
    exact ⟨hc, hs⟩

private lemma areaForm_regular_next {n : ℕ} (hn : 1 ≤ n) (r θ₀ : ℝ) (k : Fin n) :
    stdPlaneOrientation.areaForm (regular n 0 r θ₀ k) (regular n 0 r θ₀ (finRotate n k)) =
      r ^ 2 * Real.sin (2 * Real.pi / n) := by
  obtain ⟨hc, hs⟩ := regular_next_coord hn r θ₀ k
  obtain ⟨hc0, hs0⟩ := regular_zero_coords r θ₀ k
  rw [stdPlaneOrientation_areaForm_apply, hc, hs, hc0, hs0]
  set α : ℝ := θ₀ + 2 * Real.pi * (k : ℕ) / n
  set δ : ℝ := 2 * Real.pi / n
  have hsub : Real.sin (α + δ) * Real.cos α - Real.cos (α + δ) * Real.sin α = Real.sin δ := by
    simpa [add_sub_cancel_left] using (Real.sin_sub (α + δ) α).symm
  calc
    r * Real.cos α * (r * Real.sin (α + δ)) - r * Real.sin α * (r * Real.cos (α + δ))
      = r ^ 2 * (Real.sin (α + δ) * Real.cos α - Real.cos (α + δ) * Real.sin α) := by ring
    _ = r ^ 2 * Real.sin δ := by rw [hsub]

private lemma areaForm_regular_two_step {n : ℕ} (hn : 1 ≤ n) (r θ₀ : ℝ) (k : Fin n) :
    stdPlaneOrientation.areaForm (regular n 0 r θ₀ k)
        (regular n 0 r θ₀ (finRotate n (finRotate n k))) =
      r ^ 2 * Real.sin (4 * Real.pi / n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let R := regular n 0 r θ₀
  set k1 := finRotate n k
  have hk1 : R (finRotate n k1) 0 =
      r * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n + 4 * Real.pi / n) ∧
      R (finRotate n k1) 1 =
      r * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n + 4 * Real.pi / n) := by
    obtain ⟨hc1, hs1⟩ := regular_next_coord hn r θ₀ k1
    rcases finRotate_val_or_last k with h | ⟨h0, hkn⟩
    · have hk1_r : ((k1 : ℕ) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast h
      have harg : θ₀ + 2 * Real.pi * (k1 : ℕ) / n + 2 * Real.pi / n =
          θ₀ + 2 * Real.pi * (k : ℕ) / n + 4 * Real.pi / n := by
        rw [hk1_r]
        ring
      exact ⟨by rwa [harg] at hc1, by rwa [harg] at hs1⟩
    · have hkn' : (n : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hkn.symm
      have hk1_0 : (k1 : ℕ) = 0 := h0
      have harg : θ₀ + 2 * Real.pi * (k : ℕ) / n + 4 * Real.pi / n =
          θ₀ + 2 * Real.pi / n + 2 * Real.pi := by
        rw [show (4 : ℝ) * Real.pi / n = 2 * Real.pi / n + 2 * Real.pi / n by ring,
          ← add_assoc,
          show θ₀ + 2 * Real.pi * (k : ℝ) / n + 2 * Real.pi / n = θ₀ + 2 * Real.pi by
            rw [hkn']; field_simp [hn0]; ring]
        ring
      rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [hk1_0, Nat.cast_zero, mul_zero, zero_div, add_zero] at hc1 hs1
      exact ⟨hc1, hs1⟩
  obtain ⟨hc0, hs0⟩ := regular_zero_coords r θ₀ k
  rw [stdPlaneOrientation_areaForm_apply, hk1.1, hk1.2, hc0, hs0]
  set α : ℝ := θ₀ + 2 * Real.pi * (k : ℕ) / n
  set δ : ℝ := 4 * Real.pi / n
  have hsub : Real.sin (α + δ) * Real.cos α - Real.cos (α + δ) * Real.sin α = Real.sin δ := by
    simpa [add_sub_cancel_left] using (Real.sin_sub (α + δ) α).symm
  calc
    r * Real.cos α * (r * Real.sin (α + δ)) - r * Real.sin α * (r * Real.cos (α + δ))
      = r ^ 2 * (Real.sin (α + δ) * Real.cos α - Real.cos (α + δ) * Real.sin α) := by ring
    _ = r ^ 2 * Real.sin δ := by rw [hsub]

/-- At the center `0`, every edge height of `Polygon.regular n 0 r θ₀` (`3 ≤ n`) equals
`r ^ 2 * Real.sin (2 * Real.pi / n)`. -/
theorem edgeHeight_regular_zero {n : ℕ} (hn : 3 ≤ n) (r θ₀ : ℝ) (k : Fin n) :
    (regular n 0 r θ₀).edgeHeight stdPlaneOrientation k 0 = r ^ 2 * Real.sin (2 * Real.pi / n) := by
  let R := regular n 0 r θ₀
  rw [edgeHeight_apply, edgeVec_def, vsub_eq_sub, zero_sub, map_sub, LinearMap.sub_apply,
    map_neg, map_neg, stdPlaneOrientation.areaForm_apply_self, neg_zero, sub_zero,
    stdPlaneOrientation.areaForm_swap, neg_neg]
  exact areaForm_regular_next (by omega) r θ₀ k

/-- Every corner area factor of `Polygon.regular n 0 r θ₀` (`3 ≤ n`) equals
`r ^ 2 * (2 * Real.sin (2 * Real.pi / n) - Real.sin (4 * Real.pi / n))`. -/
theorem wachspressAreaFactor_regular {n : ℕ} (hn : 3 ≤ n) (r θ₀ : ℝ) (j : Fin n) :
    (regular n 0 r θ₀).wachspressAreaFactor stdPlaneOrientation j =
      r ^ 2 * (2 * Real.sin (2 * Real.pi / n) - Real.sin (4 * Real.pi / n)) := by
  let R := regular n 0 r θ₀
  let j' := (finRotate n).symm j
  have hrot : finRotate n j' = j := Equiv.apply_symm_apply _ j
  rw [wachspressAreaFactor_def, edgeVec_def, edgeVec_def, vsub_eq_sub, vsub_eq_sub, hrot]
  have hbilin : stdPlaneOrientation.areaForm (R j - R j') (R (finRotate n j) - R j) =
      stdPlaneOrientation.areaForm (R j) (R (finRotate n j)) -
        stdPlaneOrientation.areaForm (R j') (R (finRotate n j)) +
        stdPlaneOrientation.areaForm (R j') (R j) := by
    simp only [map_sub, LinearMap.sub_apply, stdPlaneOrientation.areaForm_apply_self, zero_sub]
    ring
  rw [hbilin, areaForm_regular_next (by omega) r θ₀ j, ← hrot,
    areaForm_regular_two_step (by omega) r θ₀ j', areaForm_regular_next (by omega) r θ₀ j']
  ring

/-- The origin `0` lies in `interior ((regular n 0 r θ₀).hull ℝ)` whenever `3 ≤ n` and `0 < r`. -/
theorem zero_mem_interior_hull_regular {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior ((regular n 0 r θ₀).hull ℝ) := by
  have hconv := isStrictlyPosConvex_regular hn 0 hr θ₀
  rw [hconv.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]
  intro k
  rw [← edgeHeight_pos_iff, edgeHeight_regular_zero hn r θ₀ k]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsin : 0 < Real.sin (2 * Real.pi / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (by positivity) hn_pos)
      ((div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos]))
  positivity

/-- For `3 ≤ n` and `0 < r`, the Wachspress denominator `wachspressWeightSum` is strictly positive
on all of `(regular n 0 r θ₀).hull ℝ`. -/
theorem wachspressWeightSum_pos_regular {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (regular n 0 r θ₀).hull ℝ) :
    0 < (regular n 0 r θ₀).wachspressWeightSum stdPlaneOrientation x :=
  wachspressWeightSum_pos_of_mem_hull (isStrictlyPosConvex_regular hn 0 hr θ₀) hx

/-- At the center `0` of `Polygon.regular n 0 r θ₀` (`3 ≤ n`, `0 < r`), every normalized Wachspress
coordinate equals `(n : ℝ)⁻¹`. -/
theorem wachspressCoord_regular_zero {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    (j : Fin n) :
    (regular n 0 r θ₀).wachspressCoord stdPlaneOrientation j 0 = (n : ℝ)⁻¹ := by
  set R := regular n 0 r θ₀
  have hconv := isStrictlyPosConvex_regular hn 0 hr θ₀
  let c : ℝ :=
    r ^ 2 * (2 * Real.sin (2 * Real.pi / n) - Real.sin (4 * Real.pi / n)) *
      (r ^ 2 * Real.sin (2 * Real.pi / n)) ^ (n - 2)
  have hw_const : ∀ k : Fin n, R.wachspressWeight stdPlaneOrientation k 0 = c := fun k ↦ by
    rw [wachspressWeight_apply, wachspressAreaFactor_regular hn r θ₀ k]
    have hprod : ∏ m ∈ Finset.univ.filter (fun m ↦ m ≠ (finRotate n).symm k ∧ m ≠ k),
        R.edgeHeight stdPlaneOrientation m 0 =
        (r ^ 2 * Real.sin (2 * Real.pi / n)) ^ (n - 2) := by
      have hed : ∀ m : Fin n,
          R.edgeHeight stdPlaneOrientation m 0 = r ^ 2 * Real.sin (2 * Real.pi / n) :=
        fun m ↦ edgeHeight_regular_zero hn r θ₀ m
      simp_rw [hed]
      rw [Finset.prod_const]
      congr 1
      have hfilt : Finset.univ.filter (fun m : Fin n ↦ m ≠ (finRotate n).symm k ∧ m ≠ k) =
          (Finset.univ.erase ((finRotate n).symm k)).erase k := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
      have hne : k ∈ Finset.univ.erase ((finRotate n).symm k) :=
        Finset.mem_erase.mpr ⟨(finRotate_symm_ne_self_of_three_le hn k).symm, Finset.mem_univ k⟩
      rw [hfilt, Finset.card_erase_of_mem hne, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin, Nat.sub_sub]
    rw [hprod]
  have hc_pos : 0 < c := by
    rw [← hw_const j]
    exact wachspressWeight_pos_of_mem_interior hconv j (zero_mem_interior_hull_regular hn hr θ₀)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [wachspressCoord_apply]
  change R.wachspressWeight stdPlaneOrientation j 0 / R.wachspressWeightSum stdPlaneOrientation 0 =
    (n : ℝ)⁻¹
  rw [wachspressWeightSum]
  simp_rw [hw_const]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_mul_cancel_right₀ hc_pos.ne']

/-- Concrete regular `12`-gon evaluation: `wachspressCoord stdPlaneOrientation (regular 12 0 r θ₀) j
0 = 12⁻¹`. -/
theorem wachspressCoord_regular_twelve {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) (j : Fin 12) :
    (regular 12 0 r θ₀).wachspressCoord stdPlaneOrientation j 0 = (12 : ℝ)⁻¹ :=
  wachspressCoord_regular_zero (by decide) hr θ₀ j

/-- Concrete regular `16`-gon evaluation: `wachspressCoord stdPlaneOrientation (regular 16 0 r θ₀) j
0 = 16⁻¹`. -/
theorem wachspressCoord_regular_sixteen {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) (j : Fin 16) :
    (regular 16 0 r θ₀).wachspressCoord stdPlaneOrientation j 0 = (16 : ℝ)⁻¹ :=
  wachspressCoord_regular_zero (by decide) hr θ₀ j

private lemma wachspressWeightSum_four (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (x : EuclideanSpace ℝ (Fin 2)) :
    poly.wachspressWeightSum o x =
      poly.wachspressAreaFactor o 0 * (poly.edgeHeight o 1 x * poly.edgeHeight o 2 x) +
      poly.wachspressAreaFactor o 1 * (poly.edgeHeight o 2 x * poly.edgeHeight o 3 x) +
      poly.wachspressAreaFactor o 2 * (poly.edgeHeight o 3 x * poly.edgeHeight o 0 x) +
      poly.wachspressAreaFactor o 3 * (poly.edgeHeight o 0 x * poly.edgeHeight o 1 x) := by
  rw [wachspressWeightSum, Fin.sum_univ_four]
  simp only [wachspressWeight_apply]
  have hf0 : Finset.univ.filter (fun k : Fin 4 ↦ k ≠ (finRotate 4).symm 0 ∧ k ≠ 0) = {1, 2} := by
    ext k; fin_cases k <;> decide
  have hf1 : Finset.univ.filter (fun k : Fin 4 ↦ k ≠ (finRotate 4).symm 1 ∧ k ≠ 1) = {2, 3} := by
    ext k; fin_cases k <;> decide
  have hf2 : Finset.univ.filter (fun k : Fin 4 ↦ k ≠ (finRotate 4).symm 2 ∧ k ≠ 2) = {3, 0} := by
    ext k; fin_cases k <;> decide
  have hf3 : Finset.univ.filter (fun k : Fin 4 ↦ k ≠ (finRotate 4).symm 3 ∧ k ≠ 3) = {0, 1} := by
    ext k; fin_cases k <;> decide
  rw [hf0, hf1, hf2, hf3, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide), Finset.prod_pair (by decide)]

private lemma areaFactor_four_eval (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    poly.wachspressAreaFactor stdPlaneOrientation 0 =
        stdPlaneOrientation.areaForm (poly.edgeVec 3) (poly.edgeVec 0) ∧
      poly.wachspressAreaFactor stdPlaneOrientation 1 =
        stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1) ∧
      poly.wachspressAreaFactor stdPlaneOrientation 2 =
        stdPlaneOrientation.areaForm (poly.edgeVec 1) (poly.edgeVec 2) ∧
      poly.wachspressAreaFactor stdPlaneOrientation 3 =
        stdPlaneOrientation.areaForm (poly.edgeVec 2) (poly.edgeVec 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    { rw [wachspressAreaFactor_def]
      congr 2 }

/-- On `Polygon.unitSquarePolygon`, the Wachspress denominator is identically `1` on `ℝ²`. -/
theorem wachspressWeightSum_unitSquarePolygon (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquarePolygon.wachspressWeightSum stdPlaneOrientation x = 1 := by
  rw [wachspressWeightSum_four]
  have ha := areaFactor_four_eval unitSquarePolygon
  simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, unitSquarePolygon_zero,
    unitSquarePolygon_one, unitSquarePolygon_two, unitSquarePolygon_three, vsub_eq_sub,
    PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at ha
  simp only [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, edgeHeight_apply, edgeVec_def, finRotate_apply,
    Fin.reduceAdd, unitSquarePolygon_zero, unitSquarePolygon_one, unitSquarePolygon_two,
    unitSquarePolygon_three, vsub_eq_sub, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- At the center `(1/2, 1/2)` of `Polygon.unitSquarePolygon`, every Wachspress coordinate equals
`1/4`. -/
theorem wachspressCoord_unitSquarePolygon (j : Fin 4) :
    unitSquarePolygon.wachspressCoord stdPlaneOrientation j !₂[2⁻¹, 2⁻¹] = 4⁻¹ := by
  rw [wachspressCoord_apply, wachspressWeightSum_unitSquarePolygon, div_one, wachspressWeight_apply]
  have ha := areaFactor_four_eval unitSquarePolygon
  simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, unitSquarePolygon_zero,
    unitSquarePolygon_one, unitSquarePolygon_two, unitSquarePolygon_three, vsub_eq_sub,
    PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at ha
  fin_cases j <;> dsimp
  · have hf : Finset.univ.filter (fun k : Fin 4 ↦ k ≠ (finRotate 4).symm 0 ∧ k ≠ 0) = {1, 2} := by
      ext k; fin_cases k <;> decide
    rw [ha.1, hf, Finset.prod_pair (by decide)]
    simp [edgeVec_def, finRotate_apply, vsub_eq_sub]; norm_num
  · have hf : Finset.univ.filter (fun k : Fin 4 ↦ k ≠ (finRotate 4).symm 1 ∧ k ≠ 1) = {2, 3} := by
      ext k; fin_cases k <;> decide
    rw [ha.2.1, hf, Finset.prod_pair (by decide)]
    simp [edgeVec_def, finRotate_apply, vsub_eq_sub]; norm_num
  · have hf : Finset.univ.filter (fun k : Fin 4 ↦ k ≠ (finRotate 4).symm 2 ∧ k ≠ 2) = {3, 0} := by
      ext k; fin_cases k <;> decide
    rw [ha.2.2.1, hf, Finset.prod_pair (by decide)]
    simp [edgeVec_def, finRotate_apply, vsub_eq_sub]; norm_num
  · have hf : Finset.univ.filter (fun k : Fin 4 ↦ k ≠ (finRotate 4).symm 3 ∧ k ≠ 3) = {0, 1} := by
      ext k; fin_cases k <;> decide
    rw [ha.2.2.2, hf, Finset.prod_pair (by decide)]
    simp [edgeVec_def, finRotate_apply, vsub_eq_sub]; norm_num

/-- On the self-crossing `Polygon.bowtiePolygon`, the Wachspress denominator satisfies
`bowtiePolygon.wachspressWeightSum stdPlaneOrientation x = 2 * x 0 - 1` for all `x : ℝ²`. -/
theorem wachspressWeightSum_bowtiePolygon (x : EuclideanSpace ℝ (Fin 2)) :
    bowtiePolygon.wachspressWeightSum stdPlaneOrientation x = 2 * x 0 - 1 := by
  rw [wachspressWeightSum_four]
  have ha := areaFactor_four_eval bowtiePolygon
  simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, bowtiePolygon_zero, bowtiePolygon_one,
    bowtiePolygon_two, bowtiePolygon_three, vsub_eq_sub, PiLp.sub_apply,
    stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at ha
  simp only [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, edgeHeight_apply, edgeVec_def, finRotate_apply,
    Fin.reduceAdd, bowtiePolygon_zero, bowtiePolygon_one, bowtiePolygon_two, bowtiePolygon_three,
    vsub_eq_sub, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- The crossing point `(1/2, 1/2)` lies inside `bowtiePolygon.hull ℝ`. -/
theorem midpoint_zero_one_mem_hull_bowtiePolygon :
    !₂[(2⁻¹ : ℝ), 2⁻¹] ∈ bowtiePolygon.hull ℝ := by
  have hmem := (bowtiePolygon.convex_hull ℝ) (bowtiePolygon.apply_mem_hull ℝ 0)
    (bowtiePolygon.apply_mem_hull ℝ 1) (by norm_num) (by norm_num)
    (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
  convert hmem using 1
  ext i
  fin_cases i <;> simp

/-- Negative witness on a non-convex polygon: `bowtiePolygon.wachspressWeightSum` vanishes at the
hull point `(1/2, 1/2)`. -/
theorem wachspressWeightSum_bowtiePolygon_zero :
    bowtiePolygon.wachspressWeightSum stdPlaneOrientation !₂[2⁻¹, 2⁻¹] = 0 := by
  rw [wachspressWeightSum_bowtiePolygon]
  simp

/-- Negative witness on a non-convex polygon: at the hull point `(0, 1/2)`,
`bowtiePolygon.wachspressWeightSum` is strictly negative (`-1`). -/
theorem wachspressWeightSum_bowtiePolygon_neg :
    !₂[(0 : ℝ), 2⁻¹] ∈ bowtiePolygon.hull ℝ ∧
      bowtiePolygon.wachspressWeightSum stdPlaneOrientation !₂[0, 2⁻¹] = -1 := by
  refine ⟨?_, ?_⟩
  · have hmem := (bowtiePolygon.convex_hull ℝ) (bowtiePolygon.apply_mem_hull ℝ 0)
      (bowtiePolygon.apply_mem_hull ℝ 3) (by norm_num) (by norm_num)
      (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
    convert hmem using 1
    ext i
    fin_cases i <;> simp
  · rw [wachspressWeightSum_bowtiePolygon]
    simp

/-- Degenerate collinear `3`-gon `((0, 0), (1, 0), (2, 0))` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def collinearThreePolygon : Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[2, 0]]⟩

/-- Definitional unfolding of `Polygon.collinearThreePolygon`. -/
theorem collinearThreePolygon_def :
    collinearThreePolygon = ⟨![!₂[0, 0], !₂[1, 0], !₂[2, 0]]⟩ := rfl

/-- Vertex evaluations of `Polygon.collinearThreePolygon`. -/
@[simp, grind =] theorem collinearThreePolygon_zero : collinearThreePolygon 0 = !₂[0, 0] := rfl

@[simp, grind =] theorem collinearThreePolygon_one : collinearThreePolygon 1 = !₂[1, 0] := rfl

@[simp, grind =] theorem collinearThreePolygon_two : collinearThreePolygon 2 = !₂[2, 0] := rfl

/-- On `Polygon.collinearThreePolygon`, the Wachspress denominator vanishes identically on `ℝ²`. -/
theorem wachspressWeightSum_collinearThreePolygon (x : EuclideanSpace ℝ (Fin 2)) :
    collinearThreePolygon.wachspressWeightSum stdPlaneOrientation x = 0 := by
  rw [wachspressWeightSum, Fin.sum_univ_three]
  have hfac : ∀ j : Fin 3,
      collinearThreePolygon.wachspressAreaFactor stdPlaneOrientation j = 0 := fun j ↦ by
    fin_cases j <;> dsimp
    · rw [wachspressAreaFactor_def, show (finRotate 3).symm 0 = 2 from by decide]
      simp [edgeVec_def, finRotate_apply, vsub_eq_sub]
    · rw [wachspressAreaFactor_def, show (finRotate 3).symm 1 = 0 from by decide]
      simp [edgeVec_def, finRotate_apply, vsub_eq_sub]
    · rw [wachspressAreaFactor_def, show (finRotate 3).symm 2 = 1 from by decide]
      simp [edgeVec_def, finRotate_apply, vsub_eq_sub]
  simp [wachspressWeight_apply, hfac]

/-- Strictly positively convex right trapezoid `((0, 0), (2, 0), (1, 1), (0, 1))` in `ℝ²`. -/
noncomputable def rightTrapezoidPolygon : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[2, 0], !₂[1, 1], !₂[0, 1]]⟩

/-- Definitional unfolding of `Polygon.rightTrapezoidPolygon`. -/
theorem rightTrapezoidPolygon_def :
    rightTrapezoidPolygon = ⟨![!₂[0, 0], !₂[2, 0], !₂[1, 1], !₂[0, 1]]⟩ := rfl

/-- Vertex evaluations of `Polygon.rightTrapezoidPolygon`. -/
@[simp, grind =] theorem rightTrapezoidPolygon_zero : rightTrapezoidPolygon 0 = !₂[0, 0] := rfl

@[simp, grind =] theorem rightTrapezoidPolygon_one : rightTrapezoidPolygon 1 = !₂[2, 0] := rfl

@[simp, grind =] theorem rightTrapezoidPolygon_two : rightTrapezoidPolygon 2 = !₂[1, 1] := rfl

@[simp, grind =] theorem rightTrapezoidPolygon_three : rightTrapezoidPolygon 3 = !₂[0, 1] := rfl

/-- `Polygon.rightTrapezoidPolygon` is strictly positively convex under `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_rightTrapezoidPolygon :
    rightTrapezoidPolygon.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  all_goals first
    | exact (hki rfl).elim
    | exact (hkr (by decide)).elim
    | · simp only [finRotate_apply, Fin.reduceAdd, rightTrapezoidPolygon_zero,
          rightTrapezoidPolygon_one, rightTrapezoidPolygon_two, rightTrapezoidPolygon_three,
          PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num

/-- On `Polygon.rightTrapezoidPolygon`, `wachspressWeightSum stdPlaneOrientation x = 2 * (2 - x 1)`
for all `x : ℝ²`. -/
theorem wachspressWeightSum_rightTrapezoidPolygon (x : EuclideanSpace ℝ (Fin 2)) :
    rightTrapezoidPolygon.wachspressWeightSum stdPlaneOrientation x = 2 * (2 - x 1) := by
  rw [wachspressWeightSum_four]
  have ha := areaFactor_four_eval rightTrapezoidPolygon
  simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, rightTrapezoidPolygon_zero,
    rightTrapezoidPolygon_one, rightTrapezoidPolygon_two, rightTrapezoidPolygon_three,
    vsub_eq_sub, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at ha
  simp only [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, edgeHeight_apply, edgeVec_def, finRotate_apply,
    Fin.reduceAdd, rightTrapezoidPolygon_zero, rightTrapezoidPolygon_one,
    rightTrapezoidPolygon_two, rightTrapezoidPolygon_three, vsub_eq_sub, PiLp.sub_apply,
    stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Sharpness witness for hull membership: on the strictly positively convex
`Polygon.rightTrapezoidPolygon`, the exterior point `(0, 2) ∉ rightTrapezoidPolygon.hull ℝ` makes
`wachspressWeightSum` vanish. -/
theorem wachspressWeightSum_rightTrapezoidPolygon_exterior_zero :
    !₂[(0 : ℝ), 2] ∉ rightTrapezoidPolygon.hull ℝ ∧
      rightTrapezoidPolygon.wachspressWeightSum stdPlaneOrientation !₂[0, 2] = 0 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have h2 := mem_iInter.mp
      (hull_subset_iInter_closedEdgeHalfPlane
        isStrictlyPosConvex_rightTrapezoidPolygon.isWeaklyPosConvex hx) 2
    rw [← edgeHeight_nonneg_iff, edgeHeight_apply, edgeVec_def] at h2
    simp only [finRotate_apply, Fin.reduceAdd, rightTrapezoidPolygon_two,
      rightTrapezoidPolygon_three, vsub_eq_sub, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    norm_num at h2
  · rw [wachspressWeightSum_rightTrapezoidPolygon]
    simp

end Witnesses

end Polygon
