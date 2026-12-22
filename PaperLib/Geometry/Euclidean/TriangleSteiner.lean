module

public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolynomial
public import PaperLib.Geometry.Euclidean.EquilateralTriangle
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Geometry.Polygon.Quadrilateral

import PaperLib.Geometry.Euclidean.BarycentricLine
import PaperLib.Geometry.Euclidean.PlanarCurve
import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Triangle Steiner Formula, Metric Invariants, and Triangle Classification

This module develops basic metric, angular, area, and Minkowski-thickening geometry for
nondegenerate affine triangles (`Affine.Triangle ℝ P`) in two-dimensional Euclidean planes and
`EuclideanSpace ℝ (Fin 2)`:

* **Side, median, area, and perimeter API**: `Affine.Triangle.area`,
  `Affine.Triangle.perimeter`, `Affine.Triangle.medLength`, `Affine.Triangle.shortestSide`,
  `Affine.Triangle.longestSide`, positivity, Apollonius's formula for medians, and Heron's formula.
* **Angle classification and circumcenter membership**: `Affine.Triangle.isAcute`,
  `Affine.Triangle.isObtuse`, and `Affine.Triangle.circumcenter_mem_closedInterior_iff`.
* **Planar Steiner formula for triangles**: exact planar Lebesgue area of closed and open Euclidean
  `r`-thickenings of `t.closedInterior` (`t.area + t.perimeter * r + π * r ^ 2`), proved via
  orientation normalization, translation to centroid-origin, `Polygon.IsStrictlyPosConvex`
  Weyl-Minkowski H-representation, facet shadows, and Minkowski's polynomial/facet recursion
  theorem, together with nontrivial witnesses on `EuclideanGeometry.modelEquilateralTriangle` and
  `EuclideanGeometry.rightIsoscelesTriangle`.

## Main declarations

* `Affine.Triangle.area`, `Affine.Triangle.perimeter`, `Affine.Triangle.medLength`,
  `Affine.Triangle.shortestSide`, `Affine.Triangle.longestSide`, `Affine.Triangle.isAcute`,
  `Affine.Triangle.isObtuse`.
* `Affine.Triangle.area_pos`, `Affine.Triangle.perimeter_pos`, `Affine.Triangle.heron_sq_eq`,
  `Affine.Triangle.apollonius_medLength`, `Affine.Triangle.area_eq_volume`,
  `Affine.Triangle.circumcenter_mem_closedInterior_iff`.
* `Affine.Triangle.measureReal_closedInterior_eq_area`,
  `Affine.Triangle.measureReal_closedInterior_add_closedBall`,
  `Affine.Triangle.measureReal_closedInterior_add_ball`.
* `Affine.Triangle.measureReal_closedInterior_add_closedBall_modelEquilateralTriangle`,
  `Affine.Triangle.measureReal_closedInterior_add_closedBall_rightIsoscelesTriangle`.

## References

* Hengjun Xu, Takashi Goda, *Constructive quasi-uniform sequences over triangles*,
  arXiv:2511.07909 (2026) (source licensed under CC BY 4.0).
-/

public section

open Convex EuclideanGeometry Filter MeasureTheory Metric Module Real Set Topology
open scoped EuclideanGeometry InnerProductSpace Pointwise

namespace Affine.Triangle

section Invariants

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The Euclidean area `t.volume` of an affine triangle `t`. -/
@[expose] noncomputable def area (t : Affine.Triangle ℝ P) : ℝ := t.volume

/-- Definitional unfolding of `Affine.Triangle.area`. -/
theorem area_def (t : Affine.Triangle ℝ P) : t.area = t.volume := rfl

/-- `Affine.Triangle.area` agrees with `Affine.Simplex.volume`. -/
theorem area_eq_volume (t : Affine.Triangle ℝ P) : t.area = t.volume := rfl

/-- The area of any nondegenerate affine triangle is strictly positive. -/
theorem area_pos (t : Affine.Triangle ℝ P) : 0 < t.area := by
  simp [area_def]

/-- The Euclidean perimeter of an affine triangle `t`. -/
@[expose] noncomputable def perimeter (t : Affine.Triangle ℝ P) : ℝ := t.toPolygon.perimeter

/-- Definitional unfolding of `Affine.Triangle.perimeter`. -/
theorem perimeter_def (t : Affine.Triangle ℝ P) : t.perimeter = t.toPolygon.perimeter := rfl

/-- Explicit sum formula for `Affine.Triangle.perimeter` in terms of the three vertex pairs. -/
theorem perimeter_eq_sum (t : Affine.Triangle ℝ P) :
    t.perimeter =
      dist (t.points 0) (t.points 1) + dist (t.points 1) (t.points 2) +
        dist (t.points 2) (t.points 0) := by
  rw [perimeter_def, Polygon.perimeter_def, Fin.sum_univ_three]
  rfl

/-- The perimeter of any nondegenerate affine triangle is strictly positive. -/
theorem perimeter_pos (t : Affine.Triangle ℝ P) : 0 < t.perimeter := by
  have h01 : 0 < dist (t.points 0) (t.points 1) := t.dist_points_pos (by decide)
  have h12 : 0 ≤ dist (t.points 1) (t.points 2) := dist_nonneg
  have h20 : 0 ≤ dist (t.points 2) (t.points 0) := dist_nonneg
  rw [t.perimeter_eq_sum]
  linarith

/-- Length of the median from vertex `t.points i` to the centroid of the opposite edge. -/
@[expose] noncomputable def medLength (t : Affine.Triangle ℝ P) (i : Fin 3) : ℝ :=
  dist (t.points i) (t.faceOppositeCentroid i)

/-- Definitional unfolding of `Affine.Triangle.medLength`. -/
theorem medLength_def (t : Affine.Triangle ℝ P) (i : Fin 3) :
    t.medLength i = dist (t.points i) (t.faceOppositeCentroid i) := rfl

/-- Median length expressed using the opposite-edge midpoint for distinct `i, j, k : Fin 3`. -/
theorem medLength_eq_dist_midpoint (t : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    t.medLength i = dist (t.points i) (midpoint ℝ (t.points j) (t.points k)) := by
  rw [medLength_def, t.faceOppositeCentroid_eq_midpoint hij hjk hik]

/-- The median length of a nondegenerate triangle is strictly positive. -/
theorem medLength_pos (t : Affine.Triangle ℝ P) (i : Fin 3) : 0 < t.medLength i :=
  dist_pos.mpr (t.point_ne_faceOppositeCentroid i)

/-- Apollonius's formula for the median from vertex `t.points i` opposite side `[j, k]`. -/
theorem apollonius_medLength (t : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    4 * t.medLength i ^ 2 =
      2 * dist (t.points i) (t.points j) ^ 2 + 2 * dist (t.points i) (t.points k) ^ 2 -
        dist (t.points j) (t.points k) ^ 2 := by
  rw [t.medLength_eq_dist_midpoint hij hjk hik, dist_comm (t.points i),
    dist_eq_norm_vsub V (midpoint ℝ (t.points j) (t.points k)) (t.points i),
    dist_eq_norm_vsub V (t.points i) (t.points j),
    dist_eq_norm_vsub V (t.points i) (t.points k),
    dist_eq_norm_vsub V (t.points j) (t.points k)]
  set u : V := t.points i -ᵥ t.points j
  set v : V := t.points i -ᵥ t.points k
  have hm : midpoint ℝ (t.points j) (t.points k) -ᵥ t.points i = (-(1 / 2 : ℝ)) • (u + v) := by
    rw [← vsub_add_vsub_cancel (midpoint ℝ (t.points j) (t.points k)) (t.points j) (t.points i),
      midpoint_vsub_left]
    have hjk_eq : t.points k -ᵥ t.points j = u - v :=
      (vsub_sub_vsub_cancel_left (t.points k) (t.points j) (t.points i)).symm
    have hji_eq : t.points j -ᵥ t.points i = -u := (neg_vsub_eq_vsub_rev _ _).symm
    rw [hjk_eq, hji_eq, invOf_eq_inv]
    module
  have hjk_vsub : t.points j -ᵥ t.points k = v - u :=
    (vsub_sub_vsub_cancel_left (t.points j) (t.points k) (t.points i)).symm
  rw [hm, hjk_vsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num),
    mul_pow, norm_add_sq_real, norm_sub_sq_real, real_inner_comm v u]
  ring

/-- The shortest side length of an affine triangle `t`. -/
@[expose] noncomputable def shortestSide (t : Affine.Triangle ℝ P) : ℝ :=
  min (dist (t.points 0) (t.points 1))
    (min (dist (t.points 1) (t.points 2)) (dist (t.points 2) (t.points 0)))

/-- Definitional unfolding of `Affine.Triangle.shortestSide`. -/
theorem shortestSide_def (t : Affine.Triangle ℝ P) :
    t.shortestSide =
      min (dist (t.points 0) (t.points 1))
        (min (dist (t.points 1) (t.points 2)) (dist (t.points 2) (t.points 0))) :=
  rfl

/-- Every pair of distinct vertices lies at distance at least `t.shortestSide`. -/
theorem shortestSide_le_dist (t : Affine.Triangle ℝ P) {i j : Fin 3} (hij : i ≠ j) :
    t.shortestSide ≤ dist (t.points i) (t.points j) := by
  fin_cases i <;> fin_cases j
  all_goals try exact (hij rfl).elim
  · exact min_le_left _ _
  · rw [dist_comm]; exact (min_le_right _ _).trans (min_le_right _ _)
  · rw [dist_comm]; exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
  · rw [dist_comm]; exact (min_le_right _ _).trans (min_le_left _ _)

/-- The shortest side length of a nondegenerate triangle is strictly positive. -/
theorem shortestSide_pos (t : Affine.Triangle ℝ P) : 0 < t.shortestSide := by
  refine lt_min (t.dist_points_pos (by decide))
    (lt_min (t.dist_points_pos (by decide)) (t.dist_points_pos (by decide)))

/-- The longest side length of an affine triangle `t`. -/
@[expose] noncomputable def longestSide (t : Affine.Triangle ℝ P) : ℝ :=
  max (dist (t.points 0) (t.points 1))
    (max (dist (t.points 1) (t.points 2)) (dist (t.points 2) (t.points 0)))

/-- Definitional unfolding of `Affine.Triangle.longestSide`. -/
theorem longestSide_def (t : Affine.Triangle ℝ P) :
    t.longestSide =
      max (dist (t.points 0) (t.points 1))
        (max (dist (t.points 1) (t.points 2)) (dist (t.points 2) (t.points 0))) :=
  rfl

/-- Every pair of vertices lies at distance at most `t.longestSide`. -/
theorem dist_le_longestSide (t : Affine.Triangle ℝ P) (i j : Fin 3) :
    dist (t.points i) (t.points j) ≤ t.longestSide := by
  fin_cases i <;> fin_cases j
  · simp [longestSide_def, le_max_iff, dist_nonneg]
  · exact le_max_left _ _
  · rw [dist_comm]; exact le_max_of_le_right (le_max_right _ _)
  · rw [dist_comm]; exact le_max_left _ _
  · simp [longestSide_def, le_max_iff, dist_nonneg]
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)
  · rw [dist_comm]; exact le_max_of_le_right (le_max_left _ _)
  · simp [longestSide_def, le_max_iff, dist_nonneg]

/-- Predicate expressing that all interior angles of `t` are strictly acute (`< π / 2`). -/
def isAcute (t : Affine.Triangle ℝ P) : Prop :=
  ∀ ⦃i j k : Fin 3⦄, i ≠ j → j ≠ k → i ≠ k → ∠ (t.points i) (t.points j) (t.points k) < π / 2

/-- Definitional characterization of `Affine.Triangle.isAcute`. -/
@[simp] theorem isAcute_iff (t : Affine.Triangle ℝ P) :
    t.isAcute ↔
      ∀ ⦃i j k : Fin 3⦄, i ≠ j → j ≠ k → i ≠ k →
        ∠ (t.points i) (t.points j) (t.points k) < π / 2 :=
  Iff.rfl

/-- Predicate expressing that some interior angle of `t` is strictly obtuse (`> π / 2`). -/
def isObtuse (t : Affine.Triangle ℝ P) : Prop :=
  ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ π / 2 < ∠ (t.points i) (t.points j) (t.points k)

/-- Definitional characterization of `Affine.Triangle.isObtuse`. -/
@[simp] theorem isObtuse_iff (t : Affine.Triangle ℝ P) :
    t.isObtuse ↔
      ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        π / 2 < ∠ (t.points i) (t.points j) (t.points k) :=
  Iff.rfl

/-- Heron's formula for `Affine.Triangle.area` in any inner product space. -/
theorem heron_sq_eq (t : Affine.Triangle ℝ P) :
    t.area ^ 2 =
      t.toPolygon.semiperimeter *
        ∏ i : Fin 3, (t.toPolygon.semiperimeter - t.toPolygon.edgeLength i) := by
  let S := affineSpan ℝ (Set.range t.points)
  have : Nonempty S := ⟨⟨t.points 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩⟩
  have : Fact (finrank ℝ S.direction = 2) :=
    ⟨by
      rw [direction_affineSpan]
      exact t.independent.finrank_vectorSpan (Fintype.card_fin 3)⟩
  let t' : Affine.Triangle ℝ S := t.restrict S le_rfl
  have hvol : t'.volume = t.volume := t.volume_restrict le_rfl
  have hedge (i : Fin 3) : t'.toPolygon.edgeLength i = t.toPolygon.edgeLength i := by
    rw [Polygon.edgeLength_def, Polygon.edgeLength_def]; rfl
  have hsemi : t'.toPolygon.semiperimeter = t.toPolygon.semiperimeter := by
    rw [Polygon.semiperimeter_def, Polygon.semiperimeter_def, Polygon.perimeter_def,
      Polygon.perimeter_def]
    simp_rw [hedge]
  simpa only [area_def, ← hvol, hsemi, hedge] using t'.volume_sq_eq_heron

private lemma inner_vsub_nonneg_iff_angle_le_pi_div_two {p₁ p₂ p₃ : P}
    (h₁₂ : p₁ ≠ p₂) (h₃₂ : p₃ ≠ p₂) :
    0 ≤ ⟪p₁ -ᵥ p₂, p₃ -ᵥ p₂⟫_ℝ ↔ ∠ p₁ p₂ p₃ ≤ π / 2 := by
  have hv₁ : p₁ -ᵥ p₂ ≠ 0 := vsub_ne_zero.mpr h₁₂
  have hv₃ : p₃ -ᵥ p₂ ≠ 0 := vsub_ne_zero.mpr h₃₂
  have hnorm : 0 < ‖p₁ -ᵥ p₂‖ * ‖p₃ -ᵥ p₂‖ := mul_pos (norm_pos_iff.mpr hv₁) (norm_pos_iff.mpr hv₃)
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  rw [mul_nonneg_iff_of_pos_right hnorm]
  have h0 : 0 ≤ InnerProductGeometry.angle (p₁ -ᵥ p₂) (p₃ -ᵥ p₂) :=
    InnerProductGeometry.angle_nonneg _ _
  have hπ : InnerProductGeometry.angle (p₁ -ᵥ p₂) (p₃ -ᵥ p₂) ≤ π :=
    InnerProductGeometry.angle_le_pi _ _
  constructor
  · intro hcos; by_contra! hgt
    have hlt := Real.strictAntiOn_cos ⟨by linarith [pi_pos], by linarith⟩ ⟨h0, hπ⟩ hgt
    rw [Real.cos_pi_div_two] at hlt; linarith
  · intro hle
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hle

/-- The circumcenter of an affine triangle lies in `t.closedInterior` if and only if
`¬ t.isObtuse` (i.e., `t` is acute or right). -/
theorem circumcenter_mem_closedInterior_iff (t : Affine.Triangle ℝ P) :
    t.circumcenter ∈ t.closedInterior ↔ ¬ t.isObtuse := by
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  have hp : ![A, B, C] = t.points := by ext i; fin_cases i <;> rfl
  have hABC : AffineIndependent ℝ ![A, B, C] := by simpa [hp] using t.independent
  let a := dist B C
  let b := dist C A
  let c := dist A B
  let sA := a ^ 2 * innerFactorA A B C
  let sB := b ^ 2 * innerFactorB A B C
  let sC := c ^ 2 * innerFactorC A B C
  have hsum_pos : 0 < sA + sB + sC := by
    have hpos := circumcenter_weight_sum_pos hABC
    simpa [sA, sB, sC, a, b, c, ← dist_eq_norm_vsub V] using hpos
  have hO_eq : t.circumcenter = baryPoint A B C sA sB sC := by
    rw [← baryCircumcenter_eq_circumcenter t, baryCircumcenter_def]
    simp only [sA, sB, sC, a, b, c, A, B, C, dist_eq_norm_vsub V]
  have hmem_iff : t.circumcenter ∈ t.closedInterior ↔ 0 ≤ sA ∧ 0 ≤ sB ∧ 0 ≤ sC := by
    have hcoord (i : Fin 3) :
        orthBaryCoord hABC i (baryPoint A B C sA sB sC) = baryWeights sA sB sC i :=
      orthBaryCoord_baryPoint hABC hsum_pos.ne' i
    have hci : t.circumcenter ∈ t.closedInterior ↔
        ∀ i : Fin 3, 0 ≤ orthBaryCoord hABC i t.circumcenter := by
      have hOspan : t.circumcenter ∈ affineSpan ℝ (Set.range ![A, B, C]) := by
        simpa [hp] using t.circumcenter_mem_affineSpan
      rw [Affine.Simplex.closedInterior, Affine.Simplex.setInterior, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, hw1, hwI, hw_eq⟩ i
        have hweq' : Finset.univ.affineCombination ℝ ![A, B, C] w = t.circumcenter := by
          simpa [hp] using hw_eq
        have hpts : ((affineSpan ℝ (Set.range ![A, B, C])).subtype ∘ ⇑(triangleSpanBasis hABC)) =
            ![A, B, C] := by
          ext i; exact coe_triangleSpanBasis_apply hABC i
        have hcomb : (⟨t.circumcenter, hOspan⟩ : affineSpan ℝ (Set.range ![A, B, C])) =
            Finset.univ.affineCombination ℝ (triangleSpanBasis hABC) w := by
          apply Subtype.ext
          have hmap := Finset.map_affineCombination Finset.univ
            (triangleSpanBasis hABC) w hw1 (affineSpan ℝ (Set.range ![A, B, C])).subtype
          rw [hpts] at hmap
          exact hweq'.symm.trans hmap.symm
        have hw_coord : orthBaryCoord hABC i t.circumcenter = w i := by
          rw [orthBaryCoord_of_mem_affineSpan hABC hOspan i, spanBaryCoord_def, hcomb]
          exact (triangleSpanBasis hABC).coord_apply_combination_of_mem (Finset.mem_univ i) hw1
        rw [hw_coord]
        exact (hwI i).1
      · intro hi
        have hsum1 : ∑ i : Fin 3, orthBaryCoord hABC i t.circumcenter = 1 :=
          sum_orthBaryCoord hABC t.circumcenter
        refine ⟨fun i ↦ orthBaryCoord hABC i t.circumcenter, hsum1, fun i ↦ ?_, ?_⟩
        · exact ⟨hi i, by
            have hle : orthBaryCoord hABC i t.circumcenter ≤
                ∑ j : Fin 3, orthBaryCoord hABC j t.circumcenter :=
              Finset.single_le_sum (fun j _ ↦ hi j) (Finset.mem_univ i)
            linarith⟩
        · have hb := baryPoint_orthBaryCoord hABC t.circumcenter
          rw [triangleOrthProj_of_mem_affineSpan A B C hOspan] at hb
          rw [baryPoint_def] at hb
          have hsum3 : orthBaryCoord hABC 0 t.circumcenter + orthBaryCoord hABC 1 t.circumcenter +
              orthBaryCoord hABC 2 t.circumcenter = 1 := by
            simpa [Fin.sum_univ_three, add_assoc] using hsum1
          have hwt : baryWeights (orthBaryCoord hABC 0 t.circumcenter)
              (orthBaryCoord hABC 1 t.circumcenter)
              (orthBaryCoord hABC 2 t.circumcenter) =
              fun i ↦ orthBaryCoord hABC i t.circumcenter := by
            ext j
            fin_cases j
            all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
            · exact (baryWeights_zero _ _ _).trans (by rw [hsum3, inv_one, one_mul])
            · exact (baryWeights_one _ _ _).trans (by rw [hsum3, inv_one, one_mul])
            · exact (baryWeights_two _ _ _).trans (by rw [hsum3, inv_one, one_mul])
          rw [hwt] at hb
          simpa [hp] using hb
    rw [hci, hO_eq]
    have hall : (∀ i : Fin 3, 0 ≤ orthBaryCoord hABC i (baryPoint A B C sA sB sC)) ↔
        (0 ≤ baryWeights sA sB sC 0 ∧ 0 ≤ baryWeights sA sB sC 1 ∧
          0 ≤ baryWeights sA sB sC 2) := by
      simp_rw [hcoord]
      exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
    have hinv_pos : 0 < (sA + sB + sC)⁻¹ := inv_pos.mpr hsum_pos
    rw [hall, baryWeights_zero, baryWeights_one, baryWeights_two,
      mul_nonneg_iff_of_pos_left hinv_pos, mul_nonneg_iff_of_pos_left hinv_pos,
      mul_nonneg_iff_of_pos_left hinv_pos]
  have ha_pos : 0 < a := dist_pos.mpr (t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hb_pos : 0 < b := dist_pos.mpr (t.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  have hc_pos : 0 < c := dist_pos.mpr (t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have h01 : A ≠ B := t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h12 : B ≠ C := t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have h20 : C ≠ A := t.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hsA : 0 ≤ sA ↔ ∠ B A C ≤ π / 2 := by
    dsimp only [sA]
    rw [mul_nonneg_iff_of_pos_left (sq_pos_of_pos ha_pos), innerFactorA_apply]
    exact inner_vsub_nonneg_iff_angle_le_pi_div_two h01.symm h20
  have hsB : 0 ≤ sB ↔ ∠ C B A ≤ π / 2 := by
    dsimp only [sB]
    rw [mul_nonneg_iff_of_pos_left (sq_pos_of_pos hb_pos), innerFactorB_apply]
    exact inner_vsub_nonneg_iff_angle_le_pi_div_two h12.symm h01
  have hsC : 0 ≤ sC ↔ ∠ A C B ≤ π / 2 := by
    dsimp only [sC]
    rw [mul_nonneg_iff_of_pos_left (sq_pos_of_pos hc_pos), innerFactorC_apply]
    exact inner_vsub_nonneg_iff_angle_le_pi_div_two h20.symm h12
  rw [hmem_iff, hsA, hsB, hsC, isObtuse_iff]
  push Not
  constructor
  · intro ⟨hA, hB, hC⟩ i j k hij hjk hik
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals try exact (hij rfl).elim
    all_goals try exact (hjk rfl).elim
    all_goals try exact (hik rfl).elim
    · rw [angle_comm]; exact hB
    · exact hC
    · exact hA
    · rw [angle_comm]; exact hC
    · rw [angle_comm]; exact hA
    · exact hB
  · intro h
    exact ⟨h 1 0 2 (by decide) (by decide) (by decide),
      h 2 1 0 (by decide) (by decide) (by decide),
      h 0 2 1 (by decide) (by decide) (by decide)⟩

end Invariants

section PlanarSteiner

/-- For any nondegenerate triangle `t` in `ℝ²`, the planar Lebesgue measure of `t.closedInterior`
equals `t.area`. -/
theorem measureReal_closedInterior_eq_area
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    volume.real t.closedInterior = t.area := by
  rw [area_def, t.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin]

private lemma nonempty_interior_closedInterior
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (interior t.closedInterior).Nonempty := by
  rw [← t.convexHull_eq_closedInterior]
  exact t.nonempty_interior_convexHull

private noncomputable def posOrientTriangle
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  if 0 < t.toPolygon.signedArea stdPlaneOrientation then t
  else ⟨![t.points 0, t.points 2, t.points 1], by
    rw [← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent,
      stdPlaneOrientation.areaForm_swap, neg_ne_zero]
    have hne := t.signedArea_toPolygon_ne_zero stdPlaneOrientation
    rw [Polygon.signedArea_three] at hne
    exact right_ne_zero_of_mul hne⟩

private lemma posOrientTriangle_signedArea_pos
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < (posOrientTriangle t).toPolygon.signedArea stdPlaneOrientation := by
  rw [posOrientTriangle]
  split_ifs with h
  · exact h
  · have hne := t.signedArea_toPolygon_ne_zero stdPlaneOrientation
    have hlt : t.toPolygon.signedArea stdPlaneOrientation < 0 := lt_of_le_of_ne (not_lt.mp h) hne
    let t' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ⟨![t.points 0, t.points 2, t.points 1], by
        rw [← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent,
          stdPlaneOrientation.areaForm_swap, neg_ne_zero]
        rw [Polygon.signedArea_three] at hlt
        exact right_ne_zero_of_mul hlt.ne⟩
    have hrev : t'.toPolygon = t.toPolygon.reverse := by
      apply Polygon.ext; intro i; rw [Polygon.reverse_apply]; fin_cases i <;> rfl
    change 0 < t'.toPolygon.signedArea stdPlaneOrientation
    rw [hrev, Polygon.signedArea_reverse]
    linarith

private lemma posOrientTriangle_closedInterior
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (posOrientTriangle t).closedInterior = t.closedInterior := by
  rw [posOrientTriangle]
  split_ifs with h
  · rfl
  · rw [← Affine.Simplex.convexHull_eq_closedInterior,
      ← Affine.Simplex.convexHull_eq_closedInterior]
    congr 1
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩

private lemma posOrientTriangle_area (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (posOrientTriangle t).area = t.area := by
  rw [← measureReal_closedInterior_eq_area, ← measureReal_closedInterior_eq_area,
    posOrientTriangle_closedInterior]

private lemma posOrientTriangle_perimeter (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (posOrientTriangle t).perimeter = t.perimeter := by
  rw [posOrientTriangle]
  split_ifs with h
  · rfl
  · have h01 : dist (t.points 0) (t.points 2) = dist (t.points 2) (t.points 0) := dist_comm _ _
    have h12 : dist (t.points 2) (t.points 1) = dist (t.points 1) (t.points 2) := dist_comm _ _
    have h20 : dist (t.points 1) (t.points 0) = dist (t.points 0) (t.points 1) := dist_comm _ _
    simp only [perimeter_eq_sum]
    change dist (t.points 0) (t.points 2) + dist (t.points 2) (t.points 1) +
        dist (t.points 1) (t.points 0) = _
    rw [h01, h12, h20]
    ring

private noncomputable def translateTriangle (v : EuclideanSpace ℝ (Fin 2))
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  t.map (AffineEquiv.vaddConst ℝ v).toAffineMap (AffineEquiv.vaddConst ℝ v).injective

private lemma translateTriangle_points (v : EuclideanSpace ℝ (Fin 2))
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    (translateTriangle v t).points i = v + t.points i :=
  (vadd_eq_add (t.points i) v).trans (add_comm (t.points i) v)

private lemma translateTriangle_closedInterior (v : EuclideanSpace ℝ (Fin 2))
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (translateTriangle v t).closedInterior = v +ᵥ t.closedInterior := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior,
    ← Affine.Simplex.convexHull_eq_closedInterior]
  have hrange : Set.range (translateTriangle v t).points =
      (AffineEquiv.vaddConst ℝ v).toAffineMap '' Set.range t.points := by
    ext x
    simp only [Set.mem_range, Set.mem_image, translateTriangle_points,
      AffineEquiv.coe_toAffineMap, AffineEquiv.vaddConst_apply, vadd_eq_add, add_comm v]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨t.points i, ⟨i, rfl⟩, hi⟩, fun ⟨y, ⟨i, hi⟩, hy⟩ ↦ ⟨i, hi ▸ hy⟩⟩
  rw [hrange, ← AffineMap.image_convexHull]
  ext x
  simp only [Set.mem_image, Set.mem_vadd_set, AffineEquiv.coe_toAffineMap,
    AffineEquiv.vaddConst_apply, vadd_eq_add]
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, (add_comm v y).trans h⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨y, hy, (add_comm y v).trans h⟩⟩

private lemma translateTriangle_toPolygon_signedArea (v : EuclideanSpace ℝ (Fin 2))
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (translateTriangle v t).toPolygon.signedArea stdPlaneOrientation =
      t.toPolygon.signedArea stdPlaneOrientation := by
  have hpoly : (translateTriangle v t).toPolygon = t.toPolygon.map (fun x ↦ v +ᵥ x) := by
    apply Polygon.ext; intro i
    rw [Polygon.map_apply]
    exact translateTriangle_points v t i
  rw [hpoly]
  exact t.toPolygon.signedArea_map_vadd stdPlaneOrientation v

private lemma translateTriangle_perimeter (v : EuclideanSpace ℝ (Fin 2))
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (translateTriangle v t).perimeter = t.perimeter := by
  simp only [perimeter_eq_sum, translateTriangle_points, dist_add_left]

private lemma translateTriangle_area (v : EuclideanSpace ℝ (Fin 2))
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (translateTriangle v t).area = t.area := by
  rw [← measureReal_closedInterior_eq_area, ← measureReal_closedInterior_eq_area,
    translateTriangle_closedInterior, measureReal_def, measureReal_def]
  congr 1
  simpa only [vadd_eq_add] using MeasureTheory.measure_vadd volume v t.closedInterior

private lemma areaForm_eq_neg_inner_neg_rightAngleRotation (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm u v = -⟪v, -stdPlaneOrientation.rightAngleRotation u⟫_ℝ := by
  rw [inner_neg_right, neg_neg, real_inner_comm, Orientation.inner_rightAngleRotation_left]

private lemma eq_zero_of_inner_eq_zero_of_areaForm_eq_zero
    {e v : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    (h1 : ⟪v, e⟫_ℝ = 0) (h2 : stdPlaneOrientation.areaForm e v = 0) : v = 0 := by
  have hdot1 : v 0 * e 0 + v 1 * e 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using h1
  have hdot2 : e 0 * v 1 - e 1 * v 0 = 0 := by
    simpa [stdPlaneOrientation_areaForm_apply] using h2
  have hnorm_sq : (e 0 ^ 2 + e 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
    linear_combination
      (v 0 * e 0 + v 1 * e 1) * hdot1 + (e 0 * v 1 - e 1 * v 0) * hdot2
  have he_sq : 0 < e 0 ^ 2 + e 1 ^ 2 := by
    have hn : ‖e‖ ^ 2 = e 0 ^ 2 + e 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [← hn]
    exact sq_pos_of_pos (norm_pos_iff.mpr he)
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 0 := (mul_eq_zero.mp hnorm_sq).resolve_left he_sq.ne'
  have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  ext k; fin_cases k
  · exact hv0
  · exact hv1

private lemma volumeReal_image_line_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 1) (p₀ e : E) (he : ‖e‖ = 1) {L : ℝ} (hL : 0 ≤ L) :
    volume.real ((fun s : ℝ ↦ p₀ + s • e) '' Set.Icc 0 L) = L := by
  have he_ne : e ≠ 0 := by
    intro h0; rw [h0, norm_zero] at he; norm_num at he
  let f : ℝ →ₗᵢ[ℝ] E := LinearIsometry.toSpanSingleton ℝ E he
  have hrange : LinearMap.range f.toLinearMap = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hsp : LinearMap.range f.toLinearMap = ℝ ∙ e := by
      ext x
      simp [f, Submodule.mem_span_singleton]
    rw [hsp, finrank_span_singleton he_ne, hdim]
  let eIso : ℝ ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ofSurjective f (LinearMap.range_eq_top.mp hrange)
  have heIso_apply : ∀ s : ℝ, eIso s = s • e := fun s ↦ rfl
  have himg : ((fun s : ℝ ↦ p₀ + s • e) '' Set.Icc 0 L) =
      (p₀ +ᵥ (eIso.symm ⁻¹' Set.Icc 0 L)) := by
    ext x
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, Set.mem_preimage]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s • e, ?_, rfl⟩
      have hsymm : eIso.symm (s • e) = s := by
        rw [← heIso_apply s, eIso.symm_apply_apply]
      rwa [hsymm]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨eIso.symm y, hy, ?_⟩
      change p₀ + eIso (eIso.symm y) = p₀ + y
      rw [eIso.apply_symm_apply]
  rw [himg, measureReal_def]
  have hvadd : volume (p₀ +ᵥ (eIso.symm ⁻¹' Set.Icc 0 L)) =
      volume (eIso.symm ⁻¹' Set.Icc 0 L) := by
    simpa only [vadd_eq_add] using
      MeasureTheory.measure_vadd volume p₀ (eIso.symm ⁻¹' Set.Icc 0 L)
  let mIso : E ≃ᵐ ℝ := eIso.symm.toHomeomorph.toMeasurableEquiv
  have hm : MeasurePreserving mIso volume volume := eIso.symm.measurePreserving
  rw [hvadd]
  change (volume (mIso ⁻¹' Set.Icc 0 L)).toReal = L
  rw [hm.measure_preimage_equiv, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hL]

private lemma volumeReal_facetShadow_edge_eq_edgeLength
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ht_pos : 0 < t.toPolygon.signedArea stdPlaneOrientation)
    (Q : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hQ : (Q : Set (EuclideanSpace ℝ (Fin 2))) = t.closedInterior)
    (i : Fin 3) :
    let w := -stdPlaneOrientation.rightAngleRotation (t.toPolygon.edgeVec i)
    let u := ‖w‖⁻¹ • w
    volume.real (facetShadow u (Q : Set (EuclideanSpace ℝ (Fin 2)))) =
      t.toPolygon.edgeLength i := by
  intro w u
  have hconv : t.toPolygon.IsStrictlyPosConvex stdPlaneOrientation :=
    (t.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation).mpr ht_pos
  have hed_ne : t.toPolygon.edgeVec i ≠ 0 := by
    rw [Polygon.edgeVec_def]
    exact vsub_ne_zero.mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges i).symm
  have hed_pos : 0 < t.toPolygon.edgeLength i :=
    (Polygon.edgeLength_pos_iff _ _).mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges i)
  have hw_norm : ‖w‖ = t.toPolygon.edgeLength i := by
    dsimp [w]
    rw [norm_neg, LinearIsometryEquiv.norm_map, ← Polygon.edgeLength_eq_norm_edgeVec]
  have hw_pos : 0 < ‖w‖ := hw_norm ▸ hed_pos
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hQ_hull : (Q : Set (EuclideanSpace ℝ (Fin 2))) = t.toPolygon.hull ℝ := by
    rw [hQ, t.toPolygon_hull_eq_closedInterior]
  have hsupp_val : Q.innerSupportFun u = ⟪t.toPolygon i, u⟫_ℝ := by
    have hiQ : t.toPolygon i ∈ (Q : Set (EuclideanSpace ℝ (Fin 2))) :=
      hQ_hull.symm ▸ t.toPolygon.apply_mem_hull ℝ i
    refine le_antisymm ?_ (Q.inner_le_innerSupportFun u hiQ)
    rw [Q.innerSupportFun_le_iff]
    intro z hzQ
    have hz_hp := Polygon.hull_subset_iInter_closedEdgeHalfPlane hconv.isWeaklyPosConvex
      (hQ_hull ▸ SetLike.mem_coe.mpr hzQ)
    have hzi := Set.mem_iInter.mp hz_hp i
    rw [Polygon.mem_closedEdgeHalfPlane_iff, areaForm_eq_neg_inner_neg_rightAngleRotation] at hzi
    change 0 ≤ -⟪z - t.toPolygon i, w⟫_ℝ at hzi
    have hw_le : ⟪z - t.toPolygon i, w⟫_ℝ ≤ 0 := by linarith
    have hu_le : ⟪z - t.toPolygon i, u⟫_ℝ ≤ 0 := by
      dsimp [u]; rw [real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hw_pos.le) hw_le
    rw [inner_sub_left] at hu_le
    linarith
  have h_ortho : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ (ℝ ∙ u)ᗮ ↔ ⟪x, u⟫_ℝ = 0 := fun x ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left
  let e_dir : EuclideanSpace ℝ (Fin 2) := ‖w‖⁻¹ • t.toPolygon.edgeVec i
  have he_dir_norm : ‖e_dir‖ = 1 := by
    dsimp [e_dir]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
      ← Polygon.edgeLength_eq_norm_edgeVec, ← hw_norm, inv_mul_cancel₀ hw_pos.ne']
  have he_dir_orth : ⟪e_dir, u⟫_ℝ = 0 := by
    dsimp [e_dir, u, w]
    rw [real_inner_smul_left, real_inner_smul_right, inner_neg_right, real_inner_comm,
      Orientation.inner_rightAngleRotation_left, stdPlaneOrientation.areaForm_apply_self,
      neg_zero, mul_zero, mul_zero]
  let e_sub : (ℝ ∙ u)ᗮ := ⟨e_dir, (h_ortho e_dir).mpr he_dir_orth⟩
  have he_sub_norm : ‖e_sub‖ = 1 := he_dir_norm
  let p0 : (ℝ ∙ u)ᗮ :=
    ⟨(ℝ ∙ u)ᗮ.starProjection (t.toPolygon i), Submodule.starProjection_apply_mem _ _⟩
  have hp0_decomp : (p0 : EuclideanSpace ℝ (Fin 2)) + Q.innerSupportFun u • u = t.toPolygon i := by
    have hsub := (ℝ ∙ u)ᗮ.sub_starProjection_mem_orthogonal (t.toPolygon i)
    rw [Submodule.orthogonal_orthogonal] at hsub
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hsub
    have h1 : (p0 : EuclideanSpace ℝ (Fin 2)) + s • u = t.toPolygon i := by
      dsimp [p0]; rw [hs]; exact add_sub_cancel _ _
    have hs_eq : s = Q.innerSupportFun u := by
      have hp0_u : ⟪(p0 : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ = 0 := (h_ortho _).mp p0.property
      have hin := congrArg (fun a ↦ ⟪a, u⟫_ℝ) h1
      rw [inner_add_left, hp0_u, zero_add, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, ← hsupp_val] at hin
      exact hin
    rwa [← hs_eq]
  have hQ_hull_iInter := hconv.hull_eq_iInter_closedEdgeHalfPlane
  let i1 : Fin 3 := finRotate 3 i
  let i2 : Fin 3 := finRotate 3 i1
  have hi2_rot : finRotate 3 i2 = i := by fin_cases i <;> decide
  have hshadow_eq : facetShadow u (Q : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun s : ℝ ↦ p0 + s • e_sub) '' Set.Icc 0 (t.toPolygon.edgeLength i) := by
    ext y
    rw [mem_facetShadow_convexBody_iff hu_norm]
    constructor
    · intro hy
      have hy_hull : (y : EuclideanSpace ℝ (Fin 2)) + Q.innerSupportFun u • u ∈
          t.toPolygon.hull ℝ := hQ_hull ▸ hy
      have hy_iInter : ∀ j : Fin 3, ((y : EuclideanSpace ℝ (Fin 2)) + Q.innerSupportFun u • u) ∈
          t.toPolygon.closedEdgeHalfPlane stdPlaneOrientation j := fun j ↦
        Set.mem_iInter.mp (hQ_hull_iInter ▸ hy_hull) j
      let x := (y : EuclideanSpace ℝ (Fin 2)) + Q.innerSupportFun u • u
      let s : ℝ := ⟪x - t.toPolygon i, e_dir⟫_ℝ
      have hperp : (x - t.toPolygon i) - s • e_dir = 0 := by
        have h1 : ⟪(x - t.toPolygon i) - s • e_dir, e_dir⟫_ℝ = 0 := by
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_dir_norm,
            one_pow, mul_one, sub_self]
        have h2 : ⟪(x - t.toPolygon i) - s • e_dir, u⟫_ℝ = 0 := by
          have hxu : ⟪x - t.toPolygon i, u⟫_ℝ = 0 := by
            have hdiff : x - t.toPolygon i =
                (y : EuclideanSpace ℝ (Fin 2)) - (p0 : EuclideanSpace ℝ (Fin 2)) := by
              calc (y : EuclideanSpace ℝ (Fin 2)) + Q.innerSupportFun u • u - t.toPolygon i
                  = (y : EuclideanSpace ℝ (Fin 2)) + Q.innerSupportFun u • u -
                      ((p0 : EuclideanSpace ℝ (Fin 2)) + Q.innerSupportFun u • u) := by
                    rw [hp0_decomp]
                _ = (y : EuclideanSpace ℝ (Fin 2)) - (p0 : EuclideanSpace ℝ (Fin 2)) :=
                    add_sub_add_right_eq_sub _ _ _
            rw [hdiff, inner_sub_left, (h_ortho _).mp y.property,
                (h_ortho _).mp p0.property, sub_zero]
          rw [inner_sub_left, hxu, real_inner_smul_left, he_dir_orth, mul_zero, sub_zero]
        have h2' : ⟪(x - t.toPolygon i) - s • e_dir, w⟫_ℝ = 0 := by
          have h := h2; dsimp [u] at h; rw [real_inner_smul_right] at h
          exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hw_pos.ne')
        have he0 : ⟪(x - t.toPolygon i) - s • e_dir, t.toPolygon.edgeVec i⟫_ℝ = 0 := by
          have := h1; dsimp [e_dir] at this; rw [real_inner_smul_right] at this
          exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hw_pos.ne')
        have he1 : stdPlaneOrientation.areaForm (t.toPolygon.edgeVec i)
            ((x - t.toPolygon i) - s • e_dir) = 0 := by
          rw [areaForm_eq_neg_inner_neg_rightAngleRotation]; exact neg_eq_zero.mpr h2'
        exact eq_zero_of_inner_eq_zero_of_areaForm_eq_zero hed_ne he0 he1
      have hx_eq : x - t.toPolygon i = (s / ‖w‖) • t.toPolygon.edgeVec i := by
        have hxs : x - t.toPolygon i = s • e_dir := sub_eq_zero.mp hperp
        rw [hxs]; dsimp [e_dir]; rw [smul_smul, div_eq_mul_inv]
      have hs_nonneg : 0 ≤ s := by
        have h2 := Polygon.mem_closedEdgeHalfPlane_iff.mp (hy_iInter i2)
        have hdiff2 : x -ᵥ t.toPolygon i2 =
            (x - t.toPolygon i) + t.toPolygon.edgeVec i2 := by
          rw [vsub_eq_sub, Polygon.edgeVec_def, hi2_rot, vsub_eq_sub]; abel
        change 0 ≤ stdPlaneOrientation.areaForm (t.toPolygon.edgeVec i2)
          (x -ᵥ t.toPolygon i2) at h2
        rw [hdiff2, map_add, stdPlaneOrientation.areaForm_apply_self, add_zero, hx_eq,
          map_smul, smul_eq_mul] at h2
        have hpos_area : 0 < stdPlaneOrientation.areaForm (t.toPolygon.edgeVec i2)
            (t.toPolygon.edgeVec i) := by
          simpa only [hi2_rot] using hconv.areaForm_edgeVec_pos i2
        have hdiv : 0 ≤ s / ‖w‖ := nonneg_of_mul_nonneg_left h2 hpos_area
        exact (div_nonneg_iff.mp hdiv).elim (fun ⟨h, _⟩ ↦ h) (fun ⟨_, h⟩ ↦ by linarith)
      have hs_le : s ≤ t.toPolygon.edgeLength i := by
        have h1 := Polygon.mem_closedEdgeHalfPlane_iff.mp (hy_iInter i1)
        have hdiff1 : x -ᵥ t.toPolygon i1 =
            (x - t.toPolygon i) - t.toPolygon.edgeVec i := by
          rw [vsub_eq_sub, Polygon.edgeVec_def]; change x - t.toPolygon i1 =
            (x - t.toPolygon i) - (t.toPolygon i1 - t.toPolygon i); abel
        change 0 ≤ stdPlaneOrientation.areaForm (t.toPolygon.edgeVec i1)
          (x -ᵥ t.toPolygon i1) at h1
        rw [hdiff1, map_sub, hx_eq, map_smul, smul_eq_mul,
          stdPlaneOrientation.areaForm_swap (t.toPolygon.edgeVec i1) (t.toPolygon.edgeVec i)] at h1
        have hpos_area : 0 < stdPlaneOrientation.areaForm (t.toPolygon.edgeVec i)
            (t.toPolygon.edgeVec i1) := hconv.areaForm_edgeVec_pos i
        have hfactor : 0 ≤ (1 - s / ‖w‖) *
            stdPlaneOrientation.areaForm (t.toPolygon.edgeVec i) (t.toPolygon.edgeVec i1) := by
          linarith
        have hle1 : s / ‖w‖ ≤ 1 := by
          linarith [nonneg_of_mul_nonneg_left hfactor hpos_area]
        rw [← hw_norm]
        exact (div_le_one hw_pos).mp hle1
      refine ⟨s, ⟨hs_nonneg, hs_le⟩, ?_⟩
      ext k
      have hy_val : (y : EuclideanSpace ℝ (Fin 2)) =
          (p0 : EuclideanSpace ℝ (Fin 2)) + s • e_dir := by
        have hxs : (y : EuclideanSpace ℝ (Fin 2)) + Q.innerSupportFun u • u -
            ((p0 : EuclideanSpace ℝ (Fin 2)) + Q.innerSupportFun u • u) = s • e_dir := by
          rw [hp0_decomp]; exact sub_eq_zero.mp hperp
        rw [add_sub_add_right_eq_sub] at hxs
        exact (eq_add_of_sub_eq hxs).trans (add_comm _ _)
      exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k) hy_val.symm
    · rintro ⟨s, hs, rfl⟩
      rw [Submodule.coe_add, Submodule.coe_smul, add_assoc, add_comm (s • e_dir),
        ← add_assoc, hp0_decomp]
      set α : ℝ := s / t.toPolygon.edgeLength i
      have hed_eq : s • e_dir = α • t.toPolygon.edgeVec i := by
        dsimp [e_dir, α]
        rw [smul_smul, hw_norm, div_eq_mul_inv]
      have hcomb : t.toPolygon i + α • t.toPolygon.edgeVec i =
          (1 - α) • t.toPolygon i + α • t.toPolygon (finRotate 3 i) := by
        rw [Polygon.edgeVec_def, vsub_eq_sub]
        module
      have h01 : α ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 hed_pos.le, (div_le_one hed_pos).mpr hs.2⟩
      rw [hed_eq, hcomb]
      exact hQ ▸ (t.toPolygon_hull_eq_closedInterior ▸
        (t.toPolygon.convex_hull ℝ) (t.toPolygon.apply_mem_hull ℝ i)
          (t.toPolygon.apply_mem_hull ℝ (finRotate 3 i)) (sub_nonneg.mpr h01.2) h01.1
          (sub_add_cancel 1 α))
  rw [hshadow_eq]
  have hdim_orth : finrank ℝ (ℝ ∙ u)ᗮ = 1 := by
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at hsum
    omega
  exact volumeReal_image_line_Icc hdim_orth p0 e_sub he_sub_norm hed_pos.le

private lemma triangle_edgeNormal_injective
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ht_pos : 0 < t.toPolygon.signedArea stdPlaneOrientation) :
    Function.Injective fun i : Fin 3 ↦
      ‖-stdPlaneOrientation.rightAngleRotation (t.toPolygon.edgeVec i)‖⁻¹ •
        (-stdPlaneOrientation.rightAngleRotation (t.toPolygon.edgeVec i)) := by
  have hconv : t.toPolygon.IsStrictlyPosConvex stdPlaneOrientation :=
    (t.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation).mpr ht_pos
  intro i j hij
  by_contra hne
  have hw_pos : ∀ k : Fin 3,
      0 < ‖-stdPlaneOrientation.rightAngleRotation (t.toPolygon.edgeVec k)‖ := fun k ↦ by
    rw [norm_neg, LinearIsometryEquiv.norm_map, ← Polygon.edgeLength_eq_norm_edgeVec,
      Polygon.edgeLength_pos_iff]
    exact hconv.isWeaklyPosConvex.hasNondegenerateEdges k
  have hrot_eq : stdPlaneOrientation.rightAngleRotation (t.toPolygon.edgeVec j) =
      (‖-stdPlaneOrientation.rightAngleRotation (t.toPolygon.edgeVec j)‖ /
        ‖-stdPlaneOrientation.rightAngleRotation (t.toPolygon.edgeVec i)‖) •
        stdPlaneOrientation.rightAngleRotation (t.toPolygon.edgeVec i) := by
    have h1 := congrArg (fun v ↦ ‖-stdPlaneOrientation.rightAngleRotation
      (t.toPolygon.edgeVec j)‖ • v) hij
    dsimp only at h1
    rw [smul_smul, smul_smul, mul_inv_cancel₀ (hw_pos j).ne', one_smul, smul_neg, neg_inj,
      ← div_eq_mul_inv] at h1
    exact h1.symm
  have hedge_eq : t.toPolygon.edgeVec j =
      (‖-stdPlaneOrientation.rightAngleRotation (t.toPolygon.edgeVec j)‖ /
        ‖-stdPlaneOrientation.rightAngleRotation (t.toPolygon.edgeVec i)‖) •
        t.toPolygon.edgeVec i := by
    apply stdPlaneOrientation.rightAngleRotation.injective
    rw [map_smul]
    exact hrot_eq
  have harea0 :
      stdPlaneOrientation.areaForm (t.toPolygon.edgeVec i) (t.toPolygon.edgeVec j) = 0 := by
    rw [hedge_eq, map_smul, stdPlaneOrientation.areaForm_apply_self, smul_zero]
  rcases (show j = finRotate 3 i ∨ i = finRotate 3 j by
    fin_cases i <;> fin_cases j <;> simp at hne ⊢) with rfl | rfl
  · exact (hconv.areaForm_edgeVec_pos i).ne' harea0
  · rw [stdPlaneOrientation.areaForm_swap] at harea0
    exact (hconv.areaForm_edgeVec_pos j).ne' (neg_eq_zero.mp harea0)

private lemma steiner_closedBall_of_posOrient_zero_mem
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ht_pos : 0 < t.toPolygon.signedArea stdPlaneOrientation)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior t.closedInterior)
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (t.closedInterior + Metric.closedBall 0 r) =
      t.area + t.perimeter * r + π * r ^ 2 := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hconv : t.toPolygon.IsStrictlyPosConvex stdPlaneOrientation :=
    (t.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation).mpr ht_pos
  have hci_eq : t.closedInterior = convexHull ℝ (Set.range t.points) :=
    t.convexHull_eq_closedInterior.symm
  let Q : ConvexBody E := ⟨t.closedInterior,
    hci_eq ▸ convex_convexHull ℝ _,
    hci_eq ▸ (Set.finite_range t.points).isCompact_convexHull ℝ,
    hci_eq ▸ (Set.range_nonempty t.points).convexHull⟩
  let K : ConvexBody E := ConvexBody.closedBall 0 _ hr
  have hQ_poly : IsPolytope (Q : Set E) := by
    have hrange : Set.range t.points = ↑(Finset.univ.image t.points) := by simp
    change IsPolytope t.closedInterior
    rw [hci_eq, hrange]
    exact isPolytope_convexHull_finset _
  let w : Fin 3 → E := fun i ↦
    -stdPlaneOrientation.rightAngleRotation (t.toPolygon.edgeVec i)
  let u : Fin 3 → E := fun i ↦ ‖w i‖⁻¹ • w i
  have hu_inj : Function.Injective u := triangle_edgeNormal_injective t ht_pos
  have hu_unit : ∀ i : Fin 3, ‖u i‖ = 1 := fun i ↦ by
    have hw_pos : 0 < ‖w i‖ := by
      dsimp [w]
      rw [norm_neg, LinearIsometryEquiv.norm_map, ← Polygon.edgeLength_eq_norm_edgeVec,
        Polygon.edgeLength_pos_iff]
      exact hconv.isWeaklyPosConvex.hasNondegenerateEdges i
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  let U : Finset E := Finset.univ.image u
  have hU_unit : ∀ v ∈ U, ‖v‖ = 1 := fun v hv ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact hu_unit i
  have hQ_hull : (Q : Set E) = t.toPolygon.hull ℝ := t.toPolygon_hull_eq_closedInterior.symm
  have hU_rep : (Q : Set E) = {x : E | ∀ v ∈ U, ⟪x, v⟫_ℝ ≤ Q.innerSupportFun v} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx v _
      exact Q.inner_le_innerSupportFun v hx
    · intro hx
      rw [hQ_hull, hconv.hull_eq_iInter_closedEdgeHalfPlane, Set.mem_iInter]
      intro i
      rw [Polygon.mem_closedEdgeHalfPlane_iff, areaForm_eq_neg_inner_neg_rightAngleRotation]
      have hw_pos : 0 < ‖w i‖ := by
        dsimp [w]
        rw [norm_neg, LinearIsometryEquiv.norm_map, ← Polygon.edgeLength_eq_norm_edgeVec,
          Polygon.edgeLength_pos_iff]
        exact hconv.isWeaklyPosConvex.hasNondegenerateEdges i
      have hsupp_i : Q.innerSupportFun (u i) = ⟪t.toPolygon i, u i⟫_ℝ := by
        have hiQ : t.toPolygon i ∈ (Q : Set E) := hQ_hull.symm ▸ t.toPolygon.apply_mem_hull ℝ i
        refine le_antisymm ?_ (Q.inner_le_innerSupportFun (u i) hiQ)
        rw [Q.innerSupportFun_le_iff]
        intro z hzQ
        have hzi := Set.mem_iInter.mp
          (Polygon.hull_subset_iInter_closedEdgeHalfPlane hconv.isWeaklyPosConvex
            (hQ_hull ▸ SetLike.mem_coe.mpr hzQ)) i
        rw [Polygon.mem_closedEdgeHalfPlane_iff,
          areaForm_eq_neg_inner_neg_rightAngleRotation] at hzi
        change 0 ≤ -⟪z - t.toPolygon i, w i⟫_ℝ at hzi
        have hw_le : ⟪z - t.toPolygon i, w i⟫_ℝ ≤ 0 := by linarith
        have hnn : ⟪z - t.toPolygon i, u i⟫_ℝ ≤ 0 := by
          dsimp [u]; rw [real_inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hw_pos.le) hw_le
        rw [inner_sub_left] at hnn; linarith
      have hxi := hx (u i) (Finset.mem_image_of_mem u (Finset.mem_univ i))
      rw [hsupp_i] at hxi
      have hsub_le : ⟪x - t.toPolygon i, u i⟫_ℝ ≤ 0 := by rw [inner_sub_left]; linarith
      have hw_eq : w i = ‖w i‖ • u i := by
        dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
      change 0 ≤ -⟪x - t.toPolygon i, w i⟫_ℝ
      rw [hw_eq, real_inner_smul_right]
      have hw_nonpos : ‖w i‖ * ⟪x - t.toPolygon i, u i⟫_ℝ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hw_pos.le hsub_le
      linarith
  have hmv := mixedVolumePair_one_polytope_eq_sum_innerSupportFun_mul_facetShadow
    K Q hQ_poly h0 U hU_unit hU_rep
  have hsum_U : ∑ v ∈ U, K.innerSupportFun v * volume.real (facetShadow v (Q : Set E)) =
      t.perimeter * r := by
    rw [Finset.sum_image (fun i _ j _ hij ↦ hu_inj hij)]
    have hterm : ∀ i : Fin 3,
        K.innerSupportFun (u i) * volume.real (facetShadow (u i) (Q : Set E)) =
          t.toPolygon.edgeLength i * r := fun i ↦ by
      have hK_supp : K.innerSupportFun (u i) = r := by
        rw [ConvexBody.innerSupportFun_eq_supportFun_toDual]
        dsimp [K]
        rw [ConvexBody.supportFun_closedBall 0 hr, map_zero, zero_add,
          LinearIsometryEquiv.norm_map, hu_unit i, mul_one]
      rw [hK_supp, volumeReal_facetShadow_edge_eq_edgeLength t ht_pos Q rfl i, mul_comm]
    simp_rw [hterm, ← Finset.sum_mul, ← Polygon.perimeter_def, ← perimeter_def]
  have hpow : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hmv_expand : mixedVolumePair 1 (K : Set E) (Q : Set E) =
      (2 : ℝ)⁻¹ * (-volume.real (K : Set E) - volume.real (Q : Set E) +
        volume.real ((K : Set E) + (Q : Set E))) := by
    rw [mixedVolumePair_def, mixedVolume_def, hpow]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Finset.card_empty, Finset.card_singleton, Finset.sum_empty, Fin.isValue, Fin.val_zero,
      Nat.lt_one_iff, ite_true, Fin.val_one, Nat.one_ne_zero, ite_false,
      show ({(0 : Fin 2), 1} : Finset (Fin 2)).card = 2 by decide, Nat.reduceSub, pow_zero, pow_one,
      one_mul, neg_one_sq, show (∅ : Finset (Fin 2)) ≠ {0} by decide,
      show (∅ : Finset (Fin 2)) ≠ {1} by decide, show (∅ : Finset (Fin 2)) ≠ {0, 1} by decide,
      show ({(0 : Fin 2)} : Finset (Fin 2)) ≠ {1} by decide,
      show ({(0 : Fin 2)} : Finset (Fin 2)) ≠ {0, 1} by decide,
      show ({(1 : Fin 2)} : Finset (Fin 2)) ≠ {0, 1} by decide,
      show (0 : Fin 2) ≠ 1 by decide, not_false_eq_true, or_self]
    change (Nat.factorial 2 : ℝ)⁻¹ * (volume.real ({0} : Set E) +
      (-1 * volume.real (K : Set E) + (-1 * volume.real (Q : Set E) +
        volume.real ((K : Set E) + (Q : Set E))))) = _
    simp only [Measure.real, measure_singleton, ENNReal.toReal_zero, Nat.factorial_two,
      Nat.cast_ofNat]
    ring
  have hK_vol : volume.real (K : Set E) = π * r ^ 2 := by
    dsimp only [K]
    rw [ConvexBody.coe_closedBall]
    exact volume_real_closedBall_fin_two 0 hr
  have hQ_vol : volume.real (Q : Set E) = t.area := measureReal_closedInterior_eq_area t
  have hadd_comm : (K : Set E) + (Q : Set E) = t.closedInterior + Metric.closedBall 0 r := by
    rw [add_comm]
    congr 1
    exact ConvexBody.coe_closedBall 0 _ hr
  rw [hmv_expand, hsum_U, hK_vol, hQ_vol, hadd_comm] at hmv
  norm_num at hmv
  linarith

/-- **Planar Steiner formula for triangles (closed thickening)**: for any nondegenerate triangle
`t` in `ℝ²` and any `r ≥ 0`, the Lebesgue area of `t.closedInterior + Metric.closedBall 0 r`
equals `t.area + t.perimeter * r + π * r ^ 2`. -/
theorem measureReal_closedInterior_add_closedBall
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (t.closedInterior + Metric.closedBall 0 r) =
      t.area + t.perimeter * r + π * r ^ 2 := by
  let t₁ := posOrientTriangle t
  let v : EuclideanSpace ℝ (Fin 2) := -t₁.centroid
  let t₂ := translateTriangle v t₁
  have ht₂_pos : 0 < t₂.toPolygon.signedArea stdPlaneOrientation := by
    rw [translateTriangle_toPolygon_signedArea]
    exact posOrientTriangle_signedArea_pos t
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior t₂.closedInterior := by
    have hconv := (t₂.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation).mpr ht₂_pos
    have hc_int := hconv.centroid_mem_interior_hull
    rw [t₂.toPolygon_hull_eq_closedInterior] at hc_int
    have hc_eq : (Finset.univ : Finset (Fin 3)).centroid ℝ t₂.toPolygon = 0 := by
      have hpoly_pts : (t₂.toPolygon : Fin 3 → EuclideanSpace ℝ (Fin 2)) =
          ![t₂.points 0, t₂.points 1, t₂.points 2] := by ext i; fin_cases i <;> rfl
      have ht1_pts : t₁.points = ![t₁.points 0, t₁.points 1, t₁.points 2] := by
        ext i; fin_cases i <;> rfl
      rw [hpoly_pts, centroid_three_eq_smul_add, translateTriangle_points, translateTriangle_points,
        translateTriangle_points]
      have ht1_cent : t₁.centroid =
          (1 / 3 : ℝ) • (t₁.points 0 + t₁.points 1 + t₁.points 2) := by
        rw [Affine.Simplex.centroid, ht1_pts, centroid_three_eq_smul_add]
        rfl
      have hsum_eq : (v + t₁.points 0) + (v + t₁.points 1) + (v + t₁.points 2) =
          (3 : ℝ) • v + (t₁.points 0 + t₁.points 1 + t₁.points 2) := by module
      rw [hsum_eq, smul_add, smul_smul, show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul,
        ← ht1_cent]
      dsimp [v]
      exact neg_add_cancel t₁.centroid
    rwa [hc_eq] at hc_int
  have hvol_eq : volume.real (t.closedInterior + Metric.closedBall 0 r) =
      volume.real (t₂.closedInterior + Metric.closedBall 0 r) := by
    rw [← posOrientTriangle_closedInterior t]
    change volume.real (t₁.closedInterior + Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) = _
    rw [translateTriangle_closedInterior]
    have hvadd : ((v +ᵥ t₁.closedInterior : Set (EuclideanSpace ℝ (Fin 2))) +
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) =
        v +ᵥ (t₁.closedInterior + Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := by
      ext x
      simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨v + a, ⟨a, ha, rfl⟩, b, hb, by abel⟩
    rw [hvadd, measureReal_def, measureReal_def]
    congr 1
    exact (MeasureTheory.measure_vadd volume v (t₁.closedInterior + Metric.closedBall 0 r)).symm
  rw [hvol_eq, steiner_closedBall_of_posOrient_zero_mem t₂ ht₂_pos h0_mem hr,
    translateTriangle_area, translateTriangle_perimeter,
    posOrientTriangle_area, posOrientTriangle_perimeter]

/-- **Planar Steiner formula for triangles (open thickening)**: for any nondegenerate triangle
`t` in `ℝ²` and any `r > 0`, the Lebesgue area of `t.closedInterior + Metric.ball 0 r`
equals `t.area + t.perimeter * r + π * r ^ 2`. -/
theorem measureReal_closedInterior_add_ball
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {r : ℝ} (hr : 0 < r) :
    volume.real (t.closedInterior + Metric.ball 0 r) =
      t.area + t.perimeter * r + π * r ^ 2 := by
  let f : ℝ → ℝ := fun s ↦ t.area + t.perimeter * s + π * s ^ 2
  have hle : volume.real (t.closedInterior + Metric.ball 0 r) ≤ f r := by
    dsimp only [f]
    rw [← measureReal_closedInterior_add_closedBall t hr.le]
    refine measureReal_mono (Set.add_subset_add_left Metric.ball_subset_closedBall) ?_
    have hbdd : Bornology.IsBounded
        (t.closedInterior + Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := by
      rw [← t.convexHull_eq_closedInterior]
      exact ((Set.finite_range t.points).isCompact_convexHull ℝ).isBounded.add
        Metric.isBounded_closedBall
    exact hbdd.measure_lt_top.ne
  have hge : f r ≤ volume.real (t.closedInterior + Metric.ball 0 r) := by
    have hcont : Continuous f := by fun_prop
    have htend : Filter.Tendsto (fun n : ℕ ↦ f (r - r / (n + 2 : ℝ))) Filter.atTop (𝓝 (f r)) := by
      refine hcont.continuousAt.tendsto.comp ?_
      have h0 : Filter.Tendsto (fun n : ℕ ↦ r / (n + 2 : ℝ)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < n + 2 := by positivity
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsub_pos : 0 < r - r / (n + 2 : ℝ) := by
      rw [sub_pos, div_lt_iff₀ hn_pos]; nlinarith
    dsimp only [f]
    rw [← measureReal_closedInterior_add_closedBall t hsub_pos.le]
    refine measureReal_mono (Set.add_subset_add_left ?_) ?_
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_ball, dist_zero_right]
      have hdiv_pos : 0 < r / (n + 2 : ℝ) := div_pos hr hn_pos
      linarith
    · have hbdd : Bornology.IsBounded
          (t.closedInterior + Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) := by
        rw [← t.convexHull_eq_closedInterior]
        exact ((Set.finite_range t.points).isCompact_convexHull ℝ).isBounded.add
          Metric.isBounded_ball
      exact hbdd.measure_lt_top.ne
  exact le_antisymm hle hge

/-- Steiner formula witness on the unit-side equilateral triangle `modelEquilateralTriangle 1`. -/
theorem measureReal_closedInterior_add_closedBall_modelEquilateralTriangle
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real ((modelEquilateralTriangle 1 zero_lt_one).closedInterior + Metric.closedBall 0 r) =
      √3 / 4 + 3 * r + π * r ^ 2 := by
  have hd01 : dist ((modelEquilateralTriangle 1 zero_lt_one).points 0)
      ((modelEquilateralTriangle 1 zero_lt_one).points 1) = 1 :=
    dist_modelEquilateralTriangle_points (a := 1) zero_lt_one (i := 0) (j := 1) (by decide)
  have hd12 : dist ((modelEquilateralTriangle 1 zero_lt_one).points 1)
      ((modelEquilateralTriangle 1 zero_lt_one).points 2) = 1 :=
    dist_modelEquilateralTriangle_points (a := 1) zero_lt_one (i := 1) (j := 2) (by decide)
  have hd20 : dist ((modelEquilateralTriangle 1 zero_lt_one).points 2)
      ((modelEquilateralTriangle 1 zero_lt_one).points 0) = 1 :=
    dist_modelEquilateralTriangle_points (a := 1) zero_lt_one (i := 2) (j := 0) (by decide)
  have hperim : (modelEquilateralTriangle 1 zero_lt_one).perimeter = 3 := by
    rw [(modelEquilateralTriangle 1 zero_lt_one).perimeter_eq_sum, hd01, hd12, hd20]
    norm_num
  have harea : (modelEquilateralTriangle 1 zero_lt_one).area = √3 / 4 := by
    have hsq := (modelEquilateralTriangle 1 zero_lt_one).heron_sq_eq
    have hsemi : (modelEquilateralTriangle 1 zero_lt_one).toPolygon.semiperimeter = 3 / 2 := by
      rw [Polygon.semiperimeter_def, ← perimeter_def, hperim]; norm_num
    have he0 : (modelEquilateralTriangle 1 zero_lt_one).toPolygon.edgeLength 0 = 1 := hd01
    have he1 : (modelEquilateralTriangle 1 zero_lt_one).toPolygon.edgeLength 1 = 1 := hd12
    have he2 : (modelEquilateralTriangle 1 zero_lt_one).toPolygon.edgeLength 2 = 1 := hd20
    rw [Fin.prod_univ_three, hsemi, he0, he1, he2] at hsq
    have hsq' : (modelEquilateralTriangle 1 zero_lt_one).area ^ 2 = (√3 / 4) ^ 2 := by
      calc (modelEquilateralTriangle 1 zero_lt_one).area ^ 2
          = 3 / 2 * ((3 / 2 - 1) * (3 / 2 - 1) * (3 / 2 - 1)) := hsq
        _ = 3 / 16 := by norm_num
        _ = (√3 / 4) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [(modelEquilateralTriangle 1 zero_lt_one).area_pos,
      Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  rw [measureReal_closedInterior_add_closedBall (modelEquilateralTriangle 1 zero_lt_one) hr,
    harea, hperim]

/-- Steiner formula witness on the unit-leg right isosceles triangle `rightIsoscelesTriangle`. -/
theorem measureReal_closedInterior_add_closedBall_rightIsoscelesTriangle
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (rightIsoscelesTriangle.closedInterior + Metric.closedBall 0 r) =
      1 / 2 + (2 + √2) * r + π * r ^ 2 := by
  have hd01 : dist (rightIsoscelesTriangle.points 0) (rightIsoscelesTriangle.points 1) = 1 := by
    rw [rightIsoscelesTriangle_points, rightIsoscelesVertices_zero, rightIsoscelesVertices_one,
      EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp
  have hd12 : dist (rightIsoscelesTriangle.points 1) (rightIsoscelesTriangle.points 2) = √2 := by
    have hsq : dist (rightIsoscelesTriangle.points 1) (rightIsoscelesTriangle.points 2) ^ 2 =
        (√2) ^ 2 := by
      rw [rightIsoscelesTriangle_points, rightIsoscelesVertices_one, rightIsoscelesVertices_two,
        EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
      norm_num [Real.dist_eq]
    exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).mp hsq
  have hd20 : dist (rightIsoscelesTriangle.points 2) (rightIsoscelesTriangle.points 0) = 1 := by
    rw [rightIsoscelesTriangle_points, rightIsoscelesVertices_two, rightIsoscelesVertices_zero,
      EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp
  have hperim : rightIsoscelesTriangle.perimeter = 2 + √2 := by
    rw [rightIsoscelesTriangle.perimeter_eq_sum, hd01, hd12, hd20]
    ring
  have harea : rightIsoscelesTriangle.area = 1 / 2 := by
    have hsq := rightIsoscelesTriangle.heron_sq_eq
    have hsemi : rightIsoscelesTriangle.toPolygon.semiperimeter = (2 + √2) / 2 := by
      rw [Polygon.semiperimeter_def, ← perimeter_def, hperim]; ring
    have he0 : rightIsoscelesTriangle.toPolygon.edgeLength 0 = 1 := hd01
    have he1 : rightIsoscelesTriangle.toPolygon.edgeLength 1 = √2 := hd12
    have he2 : rightIsoscelesTriangle.toPolygon.edgeLength 2 = 1 := hd20
    rw [Fin.prod_univ_three, hsemi, he0, he1, he2] at hsq
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h4 : √2 ^ 4 = 4 := by
      calc √2 ^ 4 = (√2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [h2]; norm_num
    have hsq' : rightIsoscelesTriangle.area ^ 2 = (1 / 2) ^ 2 := by
      calc rightIsoscelesTriangle.area ^ 2
          = (2 + √2) / 2 * (((2 + √2) / 2 - 1) * ((2 + √2) / 2 - √2) * ((2 + √2) / 2 - 1)) := hsq
        _ = √2 ^ 2 * (1 / 4) + √2 ^ 4 * (-1 / 16) := by ring
        _ = (1 / 2) ^ 2 := by rw [h2, h4]; norm_num
    nlinarith [rightIsoscelesTriangle.area_pos]
  rw [measureReal_closedInterior_add_closedBall rightIsoscelesTriangle hr, harea, hperim]

end PlanarSteiner

end Affine.Triangle
