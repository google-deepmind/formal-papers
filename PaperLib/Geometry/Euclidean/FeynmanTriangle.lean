module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.LinearAlgebra.Orientation
public import PaperLib.Geometry.Polygon.SignedArea

import PaperLib.Geometry.Euclidean.SimplexBarycentric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feynman's One-Seventh Area Triangle

This module defines Feynman's inner triangle for an arbitrary affine triangle
`t : Affine.Triangle ℝ P`—obtained by trisecting each side clockwise (`clockwiseThirdPoint`),
joining each vertex to the trisection point on the opposite side, and taking the pairwise
intersections of those three cevians (`feynmanVertex`, `feynmanTriangle`)—and proves Feynman's
one-seventh area theorem for both oriented planar signed area (`Polygon.signedArea`) and
Euclidean triangle volume (`Affine.Simplex.volume`).

## Main definitions

* `Affine.Triangle.clockwiseThirdPoint`: the point one-third of the way from `t.points (i + 2)` to
  `t.points (i + 1)` along the side opposite vertex `i`.
* `Affine.Triangle.feynmanVertex`: the `i`-th vertex of Feynman's triangle, lying `3 / 7` of the
  way from `t.points i` to `t.clockwiseThirdPoint i` (and `6 / 7` of the way from
  `t.points (i + 1)` to `t.clockwiseThirdPoint (i + 1)`).
* `Affine.Triangle.feynmanTriangle`: the `Affine.Triangle ℝ P` formed by `t.feynmanVertex`.

## Main statements

* `Affine.Triangle.feynmanVertex_eq_next_cevian`, `Affine.Triangle.feynmanVertex_unique`:
  cevian concurrency and uniqueness at parameters `3 / 7` and `6 / 7`.
* `Affine.Triangle.feynmanTriangle_points_affineIndependent`: affine independence of the three
  Feynman vertices.
* `Affine.Triangle.feynmanTriangle_signedArea`: oriented signed area identity
  `t.feynmanTriangle.toPolygon.signedArea o = (1 / 7 : ℝ) * t.toPolygon.signedArea o`.
* `Affine.Triangle.feynmanTriangle_volume`: Euclidean area identity
  `t.feynmanTriangle.volume = (1 / 7 : ℝ) * t.volume`.
* `Affine.Triangle.feynmanTriangle_witness`: explicit integer-coordinate witness in
  `EuclideanSpace ℝ (Fin 2)` with vertices `(0, 0)`, `(7, 0)`, `(0, 7)` and areas `49 / 2` and
  `7 / 2`.

## Formalization notes

None.

## References

* Mathew Miltonhardy, *The One-Seventh Area Triangle in the Complex Plane: Proving the
  Proportionality Using Features of the Complex Number System*, arXiv:2510.15918 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Affine.Triangle

section Affine

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- Point lying one-third of the way along the side opposite vertex `i` of `t`, measured from
`t.points (i + 2)` toward `t.points (i + 1)`. -/
@[expose] noncomputable def clockwiseThirdPoint (t : Triangle ℝ P) (i : Fin 3) : P :=
  AffineMap.lineMap (t.points (i + 2)) (t.points (i + 1)) (1 / 3 : ℝ)

/-- Definitional expansion of `Affine.Triangle.clockwiseThirdPoint`. -/
theorem clockwiseThirdPoint_def (t : Triangle ℝ P) (i : Fin 3) :
    t.clockwiseThirdPoint i =
      AffineMap.lineMap (t.points (i + 2)) (t.points (i + 1)) (1 / 3 : ℝ) :=
  rfl

/-- `t.clockwiseThirdPoint i` lies on the closed affine segment between `t.points (i + 2)` and
`t.points (i + 1)`. -/
theorem clockwiseThirdPoint_mem_segment (t : Triangle ℝ P) (i : Fin 3) :
    t.clockwiseThirdPoint i ∈ affineSegment ℝ (t.points (i + 2)) (t.points (i + 1)) :=
  Set.mem_image_of_mem _ (by norm_num)

/-- The `i`-th vertex of Feynman's triangle, lying three-sevenths of the way along the cevian
segment from `t.points i` to `t.clockwiseThirdPoint i`. -/
@[expose] noncomputable def feynmanVertex (t : Triangle ℝ P) (i : Fin 3) : P :=
  AffineMap.lineMap (t.points i) (t.clockwiseThirdPoint i) (3 / 7 : ℝ)

/-- Definitional expansion of `Affine.Triangle.feynmanVertex`. -/
theorem feynmanVertex_def (t : Triangle ℝ P) (i : Fin 3) :
    t.feynmanVertex i = AffineMap.lineMap (t.points i) (t.clockwiseThirdPoint i) (3 / 7 : ℝ) :=
  rfl

private lemma lineMap_vsub (p q r : P) (c : ℝ) :
    AffineMap.lineMap p q c -ᵥ r = (1 - c) • (p -ᵥ r) + c • (q -ᵥ r) := by
  rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right q p r, smul_sub,
    sub_smul, one_smul]
  abel

private lemma feynmanVertex_vsub_base (t : Triangle ℝ P) (i b : Fin 3) :
    t.feynmanVertex i -ᵥ t.points b =
      (4 / 7 : ℝ) • (t.points i -ᵥ t.points b) +
        (1 / 7 : ℝ) • (t.points (i + 1) -ᵥ t.points b) +
        (2 / 7 : ℝ) • (t.points (i + 2) -ᵥ t.points b) := by
  rw [feynmanVertex_def, clockwiseThirdPoint_def, lineMap_vsub, lineMap_vsub]
  module

private lemma next_cevian_vsub_base (t : Triangle ℝ P) (i b : Fin 3) :
    AffineMap.lineMap (t.points (i + 1)) (t.clockwiseThirdPoint (i + 1)) (6 / 7 : ℝ) -ᵥ
        t.points b =
      (4 / 7 : ℝ) • (t.points i -ᵥ t.points b) +
        (1 / 7 : ℝ) • (t.points (i + 1) -ᵥ t.points b) +
        (2 / 7 : ℝ) • (t.points (i + 2) -ᵥ t.points b) := by
  have h1 : (i + 1) + 2 = i := by fin_cases i <;> decide
  have h2 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
  rw [clockwiseThirdPoint_def, h1, h2, lineMap_vsub, lineMap_vsub]
  module

/-- `t.feynmanVertex i` also lies six-sevenths of the way along the next cevian segment from
`t.points (i + 1)` to `t.clockwiseThirdPoint (i + 1)`. -/
theorem feynmanVertex_eq_next_cevian (t : Triangle ℝ P) (i : Fin 3) :
    t.feynmanVertex i =
      AffineMap.lineMap (t.points (i + 1)) (t.clockwiseThirdPoint (i + 1)) (6 / 7 : ℝ) := by
  apply eq_of_vsub_eq_zero
  rw [← vsub_sub_vsub_cancel_right _ _ (t.points 0), feynmanVertex_vsub_base,
    next_cevian_vsub_base, sub_self]

/-- `t.feynmanVertex i` lies on the closed cevian segment from `t.points i` to
`t.clockwiseThirdPoint i`. -/
theorem feynmanVertex_mem_segment (t : Triangle ℝ P) (i : Fin 3) :
    t.feynmanVertex i ∈ affineSegment ℝ (t.points i) (t.clockwiseThirdPoint i) :=
  Set.mem_image_of_mem _ (by norm_num)

/-- `t.feynmanVertex i` lies on the closed cevian segment from `t.points (i + 1)` to
`t.clockwiseThirdPoint (i + 1)`. -/
theorem feynmanVertex_mem_next_segment (t : Triangle ℝ P) (i : Fin 3) :
    t.feynmanVertex i ∈ affineSegment ℝ (t.points (i + 1)) (t.clockwiseThirdPoint (i + 1)) := by
  rw [feynmanVertex_eq_next_cevian]
  exact Set.mem_image_of_mem _ (by norm_num)

private lemma eq_zero_of_smul_vsub_add_smul_vsub_eq_zero (t : Triangle ℝ P) (i : Fin 3)
    {a b : ℝ} (h : a • (t.points (i + 1) -ᵥ t.points i) +
      b • (t.points (i + 2) -ᵥ t.points i) = 0) :
    a = 0 ∧ b = 0 := by
  let e : Fin 3 ≃ Fin 3 := Equiv.addRight i
  have hind : AffineIndependent ℝ (t.points ∘ e) :=
    t.independent.comp_embedding e.toEmbedding
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (t.points ∘ e) 0,
    Fintype.linearIndependent_iff] at hind
  let g : {k : Fin 3 // k ≠ 0} → ℝ := fun k ↦ if k.val = 1 then a else b
  have hsum : (∑ k : {k : Fin 3 // k ≠ 0}, g k • ((t.points ∘ e) k -ᵥ (t.points ∘ e) 0)) = 0 := by
    have huniv : (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    have he0 : t.points (e 0) = t.points i := congrArg t.points (zero_add i)
    have he1 : t.points (e 1) = t.points (i + 1) := congrArg t.points (add_comm 1 i)
    have he2 : t.points (e 2) = t.points (i + 2) := congrArg t.points (add_comm 2 i)
    simp only [Function.comp_apply, g, ↓reduceIte, he0, he1, he2]
    exact h
  have hg := hind g hsum
  exact ⟨by simpa [g] using hg ⟨1, by decide⟩, by simpa [g] using hg ⟨2, by decide⟩⟩

/-- Uniqueness of the cevian intersection `t.feynmanVertex i`: if a point `x` lies simultaneously
on the affine line through `t.points i` and `t.clockwiseThirdPoint i` with parameter `u` and on
the affine line through `t.points (i + 1)` and `t.clockwiseThirdPoint (i + 1)` with parameter `v`,
then `u = 3 / 7`, `v = 6 / 7`, and `x = t.feynmanVertex i`. -/
theorem feynmanVertex_unique (t : Triangle ℝ P) (i : Fin 3) {x : P} {u v : ℝ}
    (h1 : x = AffineMap.lineMap (t.points i) (t.clockwiseThirdPoint i) u)
    (h2 : x = AffineMap.lineMap (t.points (i + 1)) (t.clockwiseThirdPoint (i + 1)) v) :
    u = 3 / 7 ∧ v = 6 / 7 ∧ x = t.feynmanVertex i := by
  have hi1 : (i + 1) + 2 = i := by fin_cases i <;> decide
  have hi2 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
  have hx1 : x -ᵥ t.points i =
      (u / 3) • (t.points (i + 1) -ᵥ t.points i) +
        (2 * u / 3) • (t.points (i + 2) -ᵥ t.points i) := by
    rw [h1, clockwiseThirdPoint_def, lineMap_vsub, lineMap_vsub, vsub_self]
    module
  have hx2 : x -ᵥ t.points i =
      (1 - v) • (t.points (i + 1) -ᵥ t.points i) +
        (v / 3) • (t.points (i + 2) -ᵥ t.points i) := by
    rw [h2, clockwiseThirdPoint_def, hi1, hi2, lineMap_vsub, lineMap_vsub, vsub_self]
    module
  have hdiff : (u / 3 - (1 - v)) • (t.points (i + 1) -ᵥ t.points i) +
      (2 * u / 3 - v / 3) • (t.points (i + 2) -ᵥ t.points i) = 0 := by
    have hsub : (x -ᵥ t.points i) - (x -ᵥ t.points i) = 0 := sub_self _
    conv_lhs at hsub => lhs; rw [hx1]
    conv_lhs at hsub => rhs; rw [hx2]
    rw [← hsub]
    module
  obtain ⟨ha, hb⟩ := eq_zero_of_smul_vsub_add_smul_vsub_eq_zero t i hdiff
  have hu : u = 3 / 7 := by linarith
  have hv : v = 6 / 7 := by linarith
  refine ⟨hu, hv, ?_⟩
  rw [h1, hu, feynmanVertex_def]

private lemma feynmanVertex_one_vsub_zero (t : Triangle ℝ P) :
    t.feynmanVertex 1 -ᵥ t.feynmanVertex 0 =
      (3 / 7 : ℝ) • (t.points 1 -ᵥ t.points 0) +
        (-1 / 7 : ℝ) • (t.points 2 -ᵥ t.points 0) := by
  rw [← vsub_sub_vsub_cancel_right (t.feynmanVertex 1) (t.feynmanVertex 0) (t.points 0),
    feynmanVertex_vsub_base t 1 0, feynmanVertex_vsub_base t 0 0]
  have h12 : (1 + 2 : Fin 3) = 0 := by decide
  have h11 : (1 + 1 : Fin 3) = 2 := by decide
  have h01 : (0 + 1 : Fin 3) = 1 := by decide
  have h02 : (0 + 2 : Fin 3) = 2 := by decide
  rw [h12, h11, h01, h02, vsub_self]
  module

private lemma feynmanVertex_two_vsub_zero (t : Triangle ℝ P) :
    t.feynmanVertex 2 -ᵥ t.feynmanVertex 0 =
      (1 / 7 : ℝ) • (t.points 1 -ᵥ t.points 0) +
        (2 / 7 : ℝ) • (t.points 2 -ᵥ t.points 0) := by
  rw [← vsub_sub_vsub_cancel_right (t.feynmanVertex 2) (t.feynmanVertex 0) (t.points 0),
    feynmanVertex_vsub_base t 2 0, feynmanVertex_vsub_base t 0 0]
  have h21 : (2 + 1 : Fin 3) = 0 := by decide
  have h22 : (2 + 2 : Fin 3) = 1 := by decide
  have h01 : (0 + 1 : Fin 3) = 1 := by decide
  have h02 : (0 + 2 : Fin 3) = 2 := by decide
  rw [h21, h22, h01, h02, vsub_self]
  module

/-- The three Feynman vertices `t.feynmanVertex` are affinely independent over `ℝ`. -/
theorem feynmanTriangle_points_affineIndependent (t : Triangle ℝ P) :
    AffineIndependent ℝ t.feynmanVertex := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ t.feynmanVertex 0,
    Fintype.linearIndependent_iff]
  intro g hg
  have huniv : (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [huniv, Finset.sum_pair (by decide)] at hg
  dsimp only at hg
  rw [feynmanVertex_one_vsub_zero, feynmanVertex_two_vsub_zero] at hg
  have hcomb :
      ((3 / 7 : ℝ) * g ⟨1, by decide⟩ + (1 / 7 : ℝ) * g ⟨2, by decide⟩) •
          (t.points 1 -ᵥ t.points 0) +
        ((-1 / 7 : ℝ) * g ⟨1, by decide⟩ + (2 / 7 : ℝ) * g ⟨2, by decide⟩) •
          (t.points 2 -ᵥ t.points 0) = 0 := by
    rw [← hg]
    module
  obtain ⟨hc1, hc2⟩ := eq_zero_of_smul_vsub_add_smul_vsub_eq_zero t 0 hcomb
  have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
  have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
  rintro ⟨k, hk⟩
  fin_cases k
  · exact False.elim (hk rfl)
  · exact hg1
  · exact hg2

/-- Feynman's triangle associated to `t : Affine.Triangle ℝ P`, formed by the pairwise
intersections of the three one-third clockwise cevians. -/
@[expose] noncomputable def feynmanTriangle (t : Triangle ℝ P) : Triangle ℝ P :=
  ⟨t.feynmanVertex, t.feynmanTriangle_points_affineIndependent⟩

/-- Definitional expansion of `Affine.Triangle.feynmanTriangle`. -/
theorem feynmanTriangle_def (t : Triangle ℝ P) :
    t.feynmanTriangle = ⟨t.feynmanVertex, t.feynmanTriangle_points_affineIndependent⟩ :=
  rfl

/-- The vertex family of `t.feynmanTriangle` is `t.feynmanVertex`. -/
theorem feynmanTriangle_points (t : Triangle ℝ P) :
    t.feynmanTriangle.points = t.feynmanVertex :=
  rfl

/-- Evaluation of the `i`-th vertex of `t.feynmanTriangle`. -/
@[simp]
theorem feynmanTriangle_apply (t : Triangle ℝ P) (i : Fin 3) :
    t.feynmanTriangle.points i = t.feynmanVertex i :=
  rfl

end Affine

section SignedArea

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V P]

/-- **Feynman's one-seventh area theorem (oriented signed area)**: in any oriented
two-dimensional real inner product plane, the oriented signed area of `t.feynmanTriangle` equals
`(1 / 7 : ℝ) * t.toPolygon.signedArea o`. -/
theorem feynmanTriangle_signedArea (o : Orientation ℝ V (Fin 2)) (t : Triangle ℝ P)
    [Fact (Module.finrank ℝ V = 2)] :
    t.feynmanTriangle.toPolygon.signedArea o = (1 / 7 : ℝ) * t.toPolygon.signedArea o := by
  rw [Polygon.signedArea_three, Polygon.signedArea_three]
  have hf0 : t.feynmanTriangle.toPolygon 0 = t.feynmanVertex 0 := rfl
  have hf1 : t.feynmanTriangle.toPolygon 1 = t.feynmanVertex 1 := rfl
  have hf2 : t.feynmanTriangle.toPolygon 2 = t.feynmanVertex 2 := rfl
  have ht0 : t.toPolygon 0 = t.points 0 := rfl
  have ht1 : t.toPolygon 1 = t.points 1 := rfl
  have ht2 : t.toPolygon 2 = t.points 2 := rfl
  rw [hf0, hf1, hf2, ht0, ht1, ht2, feynmanVertex_one_vsub_zero, feynmanVertex_two_vsub_zero]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    o.areaForm_apply_self, mul_zero, add_zero, zero_add]
  rw [o.areaForm_swap (t.points 2 -ᵥ t.points 0) (t.points 1 -ᵥ t.points 0)]
  ring

end SignedArea

section Volume

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MetricSpace P] [NormedAddTorsor V P]

private lemma feynmanVertex_mem_affineSpan (t : Triangle ℝ P) (i : Fin 3) :
    t.feynmanVertex i ∈ affineSpan ℝ (Set.range t.points) := by
  rw [feynmanVertex_def, clockwiseThirdPoint_def]
  refine AffineMap.lineMap_mem _ (subset_affineSpan ℝ _ ⟨i, rfl⟩) ?_
  exact AffineMap.lineMap_mem _ (subset_affineSpan ℝ _ ⟨i + 2, rfl⟩)
    (subset_affineSpan ℝ _ ⟨i + 1, rfl⟩)

/-- **Feynman's one-seventh area theorem (Euclidean area/volume)**: for any Euclidean triangle
`t : Affine.Triangle ℝ P`, the area `t.feynmanTriangle.volume` equals `(1 / 7 : ℝ) * t.volume`. -/
theorem feynmanTriangle_volume (t : Triangle ℝ P) :
    t.feynmanTriangle.volume = (1 / 7 : ℝ) * t.volume := by
  let S : AffineSubspace ℝ P := affineSpan ℝ (Set.range t.points)
  have hsub : affineSpan ℝ (Set.range t.feynmanTriangle.points) ≤ S := by
    rw [affineSpan_le]
    rintro p ⟨i, rfl⟩
    exact t.feynmanVertex_mem_affineSpan i
  let tS : Triangle ℝ S := t.restrict S le_rfl
  have : Nonempty S := ⟨tS.points 0⟩
  have hfin : Module.finrank ℝ S.direction = 2 := by
    rw [direction_affineSpan]
    exact t.independent.finrank_vectorSpan (Fintype.card_fin 3)
  have : Fact (Module.finrank ℝ S.direction = 2) := ⟨hfin⟩
  have : FiniteDimensional ℝ S.direction := .of_fact_finrank_eq_two
  let o : Orientation ℝ S.direction (Fin 2) :=
    (Module.finBasisOfFinrankEq ℝ S.direction hfin).orientation
  have htri : tS.feynmanTriangle = t.feynmanTriangle.restrict S hsub := by
    ext i
    change (S.subtype (tS.feynmanVertex i) : P) = t.feynmanVertex i
    rw [feynmanVertex_def, clockwiseThirdPoint_def, AffineMap.apply_lineMap,
      AffineMap.apply_lineMap]
    rfl
  have hvol_t : tS.volume = t.volume := t.volume_restrict le_rfl
  have hvol_f : tS.feynmanTriangle.volume = t.feynmanTriangle.volume := by
    rw [htri]
    exact t.feynmanTriangle.volume_restrict hsub
  rw [← hvol_f, ← hvol_t, ← abs_signedArea_toPolygon_eq_volume o tS.feynmanTriangle,
    feynmanTriangle_signedArea o tS, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 7), abs_signedArea_toPolygon_eq_volume o tS]

end Volume

section Witness

open scoped EuclideanGeometry

/-- Concrete witness in `EuclideanSpace ℝ (Fin 2)` with vertices `(0, 0)`, `(7, 0)`, and
`(0, 7)`, having area `49 / 2` and Feynman triangle area `7 / 2`. -/
theorem feynmanTriangle_witness :
    ∃ t : Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      t.points = ![!₂[0, 0], !₂[7, 0], !₂[0, 7]] ∧
        t.volume = 49 / 2 ∧ t.feynmanTriangle.volume = 7 / 2 := by
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[7, 0], !₂[0, 7]]
  have hind : AffineIndependent ℝ pts := by
    have h012 : pts = ![pts 0, pts 1, pts 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h012, ← EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
    simp [pts]
  let t : Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨pts, hind⟩
  have hvol : t.volume = 49 / 2 := by
    rw [← abs_signedArea_toPolygon_eq_volume EuclideanGeometry.stdPlaneOrientation t,
      Polygon.signedArea_three]
    have h0 : t.toPolygon 0 = !₂[0, 0] := rfl
    have h1 : t.toPolygon 1 = !₂[7, 0] := rfl
    have h2 : t.toPolygon 2 = !₂[0, 7] := rfl
    rw [h0, h1, h2]
    simp
    norm_num
  refine ⟨t, rfl, hvol, ?_⟩
  rw [feynmanTriangle_volume, hvol]
  norm_num

end Witness

end Affine.Triangle
