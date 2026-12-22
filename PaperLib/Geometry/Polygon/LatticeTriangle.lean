module

public import PaperLib.Geometry.Polygon.Pick
public import PaperLib.NumberTheory.GeometryOfNumbers.LatticeTrigonometry

/-!
# Lattice Triangles, Interior Pick Formula, and Unimodular Canonical Forms

Structural, interior-count, unimodular-transport, and canonical-form theory for planar lattice
triangles in `EuclideanSpace ℝ (Fin 2)` built on `PaperLib.Geometry.Polygon.Pick` and
`PaperLib.NumberTheory.GeometryOfNumbers.LatticeTrigonometry`:

1. **Affine triangle bridges, interior barycentric form, and open-segment counts**:
   `Polygon.affineIndependent_intToEuclidean_iff`, `Polygon.mkLatticeTriangle`,
   `Polygon.exists_vertices_of_isLatticePolygon`, `Polygon.mem_latticeTriangle_iff_barycentric`,
   `Polygon.mem_interior_latticeTriangle_iff`, `Polygon.frontier_latticeTriangle_eq_segments`,
   `Polygon.ncard_latticePoints_openSegment`,
   `Polygon.ncard_latticePoints_frontier_latticeTriangle_eq_gcd`, and interior Pick forms
   `Polygon.pick_latticeTriangle_interior` / `Polygon.pick_latticeTriangle_interior_nat`.
2. **Unimodular integer affine equivalence transport**: `Polygon.intAffineEquivToEuclidean` extends
   `f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)` to a homeomorphic real affine automorphism preserving
   `|intDet2|`, `latticeTriangle`, its interior/frontier, `B`, `I`, and interior collinearity.
3. **Primitive-edge criterion and canonical lattice triangle theorem**:
   `Polygon.exists_primitive_edge_of_frontier_ncard_le_five` and
   `Polygon.exists_canonical_latticeTriangle_of_isPrimitiveVec` reduce triangles with `B ≤ 5` (or a
   primitive edge) to `latticeTriangle ![0, 0] ![1, 0] ![u, v]` (`0 < v`), preserving `B`, `I`,
   and interior collinearity (`Polygon.exists_canonical_latticeTriangle_of_frontier_ncard_le_five`).
4. **Positive and sharpness witnesses**: `(0, 0), (1, 0), (2, 12)` (`B = 4`, `I = 5`, collinear
   interior lattice points) and `(0, 0), (2, 0), (0, 2)` (`B = 6`, zero primitive edges).

## Main declarations

* `Polygon.affineIndependent_intToEuclidean_iff`, `Polygon.mkLatticeTriangle`,
  `Polygon.mkLatticeTriangle_isLatticePolygon`, `Polygon.mkLatticeTriangle_closedInterior`,
  `Polygon.exists_vertices_of_isLatticePolygon`, `Polygon.mem_latticeTriangle_iff_barycentric`,
  `Polygon.mem_interior_latticeTriangle_iff`, `Polygon.frontier_latticeTriangle_eq_segments`,
  `Polygon.ncard_latticePoints_openSegment`,
  `Polygon.ncard_latticePoints_frontier_latticeTriangle_eq_gcd`,
  `Polygon.three_le_ncard_latticePoints_frontier_latticeTriangle`,
  `Polygon.pick_latticeTriangle_interior`, `Polygon.pick_latticeTriangle_interior_nat`.
* `Polygon.intAffineEquivToEuclidean`, `Polygon.intAffineEquivToEuclidean_intToEuclidean`,
  `Polygon.intAffineEquivToEuclidean_isHomeomorph`, `Polygon.natAbs_intDet2_affineEquiv`,
  `Polygon.image_latticeTriangle_intAffineEquivToEuclidean`,
  `Polygon.image_interior_latticeTriangle_intAffineEquivToEuclidean`,
  `Polygon.image_frontier_latticeTriangle_intAffineEquivToEuclidean`,
  `Polygon.ncard_latticePoints_frontier_affineEquiv`,
  `Polygon.ncard_latticePoints_interior_affineEquiv`,
  `Polygon.collinear_interior_latticePoints_affineEquiv`.
* `Polygon.exists_primitive_edge_of_frontier_ncard_le_five`,
  `Polygon.exists_canonical_latticeTriangle_of_isPrimitiveVec`,
  `Polygon.exists_canonical_latticeTriangle_of_frontier_ncard_le_five`.
* `Polygon.intDet2_witness_thinTriangle`,
  `Polygon.ncard_latticePoints_frontier_witness_thinTriangle`,
  `Polygon.ncard_latticePoints_interior_witness_thinTriangle`,
  `Polygon.collinear_interior_latticePoints_witness_thinTriangle`,
  `Polygon.intDet2_witness_doubleTriangle`,
  `Polygon.ncard_latticePoints_frontier_witness_doubleTriangle`,
  `Polygon.not_isPrimitiveVec_edges_witness_doubleTriangle`.

## References

* Jonathan Sakunkoo, Annabella Sakunkoo, Dana Paquin, *Collinear Interior Lattice Points in
  Triangles Satisfying $B(T)\in\{4,5\}$*, arXiv:2608.00889 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Set EuclideanGeometry AlgebraicGeometry
open scoped EuclideanGeometry Matrix

namespace Polygon

/-! ### Section 1: Lattice Triangle Constructors and `Affine.Triangle` Bridges -/

section Constructors

/-- Three lattice points `a b c : Fin 2 → ℤ` embed to affinely independent points in
`EuclideanSpace ℝ (Fin 2)` if and only if `intDet2 (b - a) (c - a) ≠ 0`. -/
theorem affineIndependent_intToEuclidean_iff (a b c : Fin 2 → ℤ) :
    AffineIndependent ℝ ![AlgebraicGeometry.intToEuclidean 2 a,
      AlgebraicGeometry.intToEuclidean 2 b, AlgebraicGeometry.intToEuclidean 2 c] ↔
      intDet2 (b - a) (c - a) ≠ 0 := by
  rw [← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent, vsub_eq_sub, vsub_eq_sub,
    ← map_sub (intToEuclidean 2), ← map_sub (intToEuclidean 2),
    ← intDet2_cast_eq_stdPlaneOrientation_areaForm, Int.cast_ne_zero]

/-- Constructs an `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` from three lattice vertices
`a b c : Fin 2 → ℤ` satisfying `intDet2 (b - a) (c - a) ≠ 0`. -/
noncomputable def mkLatticeTriangle (a b c : Fin 2 → ℤ) (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![AlgebraicGeometry.intToEuclidean 2 a, AlgebraicGeometry.intToEuclidean 2 b,
    AlgebraicGeometry.intToEuclidean 2 c], (affineIndependent_intToEuclidean_iff a b c).mpr hdet⟩

/-- Definitional unfolding of `Polygon.mkLatticeTriangle`. -/
theorem mkLatticeTriangle_def (a b c : Fin 2 → ℤ) (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    mkLatticeTriangle a b c hdet = ⟨![AlgebraicGeometry.intToEuclidean 2 a,
      AlgebraicGeometry.intToEuclidean 2 b, AlgebraicGeometry.intToEuclidean 2 c],
      (affineIndependent_intToEuclidean_iff a b c).mpr hdet⟩ := by rfl

/-- Vertex `0` of `Polygon.mkLatticeTriangle a b c hdet` is `intToEuclidean 2 a`. -/
@[simp, grind =] theorem mkLatticeTriangle_points_zero (a b c : Fin 2 → ℤ)
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    (mkLatticeTriangle a b c hdet).points 0 = AlgebraicGeometry.intToEuclidean 2 a := by rfl

/-- Vertex `1` of `Polygon.mkLatticeTriangle a b c hdet` is `intToEuclidean 2 b`. -/
@[simp, grind =] theorem mkLatticeTriangle_points_one (a b c : Fin 2 → ℤ)
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    (mkLatticeTriangle a b c hdet).points 1 = AlgebraicGeometry.intToEuclidean 2 b := by rfl

/-- Vertex `2` of `Polygon.mkLatticeTriangle a b c hdet` is `intToEuclidean 2 c`. -/
@[simp, grind =] theorem mkLatticeTriangle_points_two (a b c : Fin 2 → ℤ)
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    (mkLatticeTriangle a b c hdet).points 2 = AlgebraicGeometry.intToEuclidean 2 c := by rfl

/-- The polygon of `Polygon.mkLatticeTriangle a b c hdet` is a lattice polygon. -/
theorem mkLatticeTriangle_isLatticePolygon (a b c : Fin 2 → ℤ)
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    (mkLatticeTriangle a b c hdet).toPolygon.IsLatticePolygon := by
  rw [isLatticePolygon_iff]; intro i; fin_cases i; exacts [⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩]

/-- The closed interior of `Polygon.mkLatticeTriangle a b c hdet` equals `latticeTriangle a b c`. -/
@[simp, grind =] theorem mkLatticeTriangle_closedInterior (a b c : Fin 2 → ℤ)
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    (mkLatticeTriangle a b c hdet).closedInterior = latticeTriangle a b c := by
  rw [← Affine.Triangle.toPolygon_hull_eq_closedInterior, hull_def, vertexSet_def,
    latticeTriangle_def]
  congr 1; ext x; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi], ?_⟩
  rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- Every `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` whose polygon is a lattice polygon equals
`mkLatticeTriangle a b c hdet` for suitable lattice vertices `a, b, c`. -/
theorem exists_vertices_of_isLatticePolygon
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (hT : T.toPolygon.IsLatticePolygon) :
    ∃ a b c : Fin 2 → ℤ, ∃ hdet : intDet2 (b - a) (c - a) ≠ 0,
      T = mkLatticeTriangle a b c hdet := by
  rw [isLatticePolygon_iff] at hT
  obtain ⟨a, ha⟩ := hT 0; obtain ⟨b, hb⟩ := hT 1; obtain ⟨c, hc⟩ := hT 2
  have hpts : T.points = ![intToEuclidean 2 a, intToEuclidean 2 b, intToEuclidean 2 c] := by
    ext i j; fin_cases i
    exacts [congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p j) ha,
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p j) hb,
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p j) hc]
  have hdet : intDet2 (b - a) (c - a) ≠ 0 :=
    (affineIndependent_intToEuclidean_iff a b c).mp (hpts ▸ T.independent)
  refine ⟨a, b, c, hdet, Affine.Simplex.ext fun i ↦ ?_⟩; rw [hpts]; fin_cases i <;> rfl

end Constructors

/-! ### Section 2: Barycentric Interior, Open Segments, and Interior Pick Formula -/

section InteriorAndPick

private lemma latticeTriangle_swap_bc (a b c : Fin 2 → ℤ) :
    latticeTriangle a c b = latticeTriangle a b c := by
  simp only [latticeTriangle_def, Set.pair_comm]

private lemma latticeTriangle_cyclic (a b c : Fin 2 → ℤ) :
    latticeTriangle b c a = latticeTriangle a b c := by
  simp only [latticeTriangle_def]
  congr 1; ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma isCompact_latticeTriangle (a b c : Fin 2 → ℤ) :
    IsCompact (latticeTriangle a b c) := by
  rw [latticeTriangle_def]
  exact ({intToEuclidean 2 a, intToEuclidean 2 b,
    intToEuclidean 2 c} : Set _).toFinite.isCompact_convexHull ℝ

private lemma isStrictlyPosConvex_mkLatticeTriangle {a b c : Fin 2 → ℤ}
    (hpos : 0 < intDet2 (b - a) (c - a)) :
    (mkLatticeTriangle a b c hpos.ne').toPolygon.IsStrictlyPosConvex stdPlaneOrientation := by
  rw [Affine.Triangle.toPolygon_isStrictlyPosConvex_iff, signedArea_three]
  refine mul_pos (by positivity) ?_
  change 0 < stdPlaneOrientation.areaForm (intToEuclidean 2 b - intToEuclidean 2 a)
    (intToEuclidean 2 c - intToEuclidean 2 a)
  rw [← map_sub (intToEuclidean 2), ← map_sub (intToEuclidean 2),
    ← intDet2_cast_eq_stdPlaneOrientation_areaForm]
  exact_mod_cast hpos

/-- Barycentric characterization of membership in the closed lattice triangle
`latticeTriangle a b c`. -/
theorem mem_latticeTriangle_iff_barycentric {a b c : Fin 2 → ℤ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ latticeTriangle a b c ↔
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
        x = AlgebraicGeometry.intToEuclidean 2 a +
          α • (AlgebraicGeometry.intToEuclidean 2 b - AlgebraicGeometry.intToEuclidean 2 a) +
          β • (AlgebraicGeometry.intToEuclidean 2 c - AlgebraicGeometry.intToEuclidean 2 a) := by
  rw [latticeTriangle_def]
  refine ⟨fun hx ↦ ?_, fun ⟨α, β, hα, hβ, hαβ, hx⟩ ↦ ?_⟩
  · let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
        y = intToEuclidean 2 a + α • (intToEuclidean 2 b - intToEuclidean 2 a) +
          β • (intToEuclidean 2 c - intToEuclidean 2 a)}
    have hconv : Convex ℝ S := by
      rintro y₁ ⟨α₁, β₁, hα₁, hβ₁, h1, rfl⟩ y₂ ⟨α₂, β₂, hα₂, hβ₂, h2, rfl⟩ s t hs ht hst
      refine ⟨s * α₁ + t * α₂, s * β₁ + t * β₂, by positivity, by positivity, by nlinarith, ?_⟩
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination (intToEuclidean 2 a i) * hst
    refine convexHull_min ?_ hconv hx
    rintro _ (rfl | rfl | rfl)
    exacts [⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩,
      ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩,
      ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩]
  · let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![intToEuclidean 2 a, intToEuclidean 2 b, intToEuclidean 2 c]
    let w : Fin 3 → ℝ := ![1 - α - β, α, β]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hcomb : Finset.univ.affineCombination ℝ pts w = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three, hx]
      ext i; simp only [pts, w, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      change (1 - α - β) * intToEuclidean 2 a i + α * intToEuclidean 2 b i +
          β * intToEuclidean 2 c i = _; ring
    have hmem : Finset.univ.affineCombination ℝ pts w ∈ convexHull ℝ (Set.range pts) :=
      affineCombination_mem_convexHull (fun i _ ↦ by fin_cases i <;> dsimp [w] <;> linarith)
        hw_sum
    have hrange : Set.range pts =
        {intToEuclidean 2 a, intToEuclidean 2 b, intToEuclidean 2 c} := by
      dsimp only [pts]; simp_rw [Matrix.range_cons, Matrix.range_empty, Set.singleton_union,
        insert_empty_eq]
    rwa [hcomb, hrange] at hmem

private lemma mem_interior_latticeTriangle_iff_pos {a b c : Fin 2 → ℤ}
    (hpos : 0 < intDet2 (b - a) (c - a)) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior (latticeTriangle a b c) ↔
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β < 1 ∧
        x = intToEuclidean 2 a + α • (intToEuclidean 2 b - intToEuclidean 2 a) +
          β • (intToEuclidean 2 c - intToEuclidean 2 a) := by
  let T := mkLatticeTriangle a b c hpos.ne'
  have hconv := isStrictlyPosConvex_mkLatticeTriangle hpos
  rw [← mkLatticeTriangle_closedInterior a b c hpos.ne',
    ← Affine.Triangle.toPolygon_hull_eq_closedInterior,
    hconv.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]
  simp only [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub]
  let A := intToEuclidean 2 a; let B := intToEuclidean 2 b; let C := intToEuclidean 2 c
  let D : ℝ := (intDet2 (b - a) (c - a) : ℝ)
  have hD_pos : 0 < D := Int.cast_pos.mpr hpos
  have hD_eq : stdPlaneOrientation.areaForm (B - A) (C - A) = D := by
    change stdPlaneOrientation.areaForm (intToEuclidean 2 b - intToEuclidean 2 a)
      (intToEuclidean 2 c - intToEuclidean 2 a) = _
    rw [← map_sub (intToEuclidean 2), ← map_sub (intToEuclidean 2),
      ← intDet2_cast_eq_stdPlaneOrientation_areaForm]
  have hD_coord : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) = D := by
    rw [← hD_eq]; simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  have hiff : (∀ i : Fin 3, 0 < stdPlaneOrientation.areaForm
        (T.toPolygon (finRotate 3 i) - T.toPolygon i) (x - T.toPolygon i)) ↔
      0 < stdPlaneOrientation.areaForm (B - A) (x - A) ∧
      0 < stdPlaneOrientation.areaForm (C - B) (x - B) ∧
      0 < stdPlaneOrientation.areaForm (A - C) (x - C) := by
    refine ⟨fun h ↦ ⟨by simpa [T, A, B, finRotate_apply] using h 0,
      by simpa [T, B, C, finRotate_apply] using h 1,
      by simpa [T, C, A, finRotate_apply] using h 2⟩,
      fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> simp_all [T, A, B, C, finRotate_apply]⟩
  rw [hiff]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_, fun ⟨α, β, hα, hβ, hαβ, hx⟩ ↦ ?_⟩
  · let α : ℝ := stdPlaneOrientation.areaForm (A - C) (x - C) / D
    let β : ℝ := stdPlaneOrientation.areaForm (B - A) (x - A) / D
    have hsum : stdPlaneOrientation.areaForm (B - A) (x - A) +
        stdPlaneOrientation.areaForm (C - B) (x - B) +
        stdPlaneOrientation.areaForm (A - C) (x - C) = D := by
      rw [← hD_eq]; simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
    refine ⟨α, β, div_pos h2 hD_pos, div_pos h0 hD_pos,
      by rw [← add_div, div_lt_one hD_pos]; linarith, ?_⟩
    have hα_num : α * D = (x 0 - A 0) * (C 1 - A 1) - (x 1 - A 1) * (C 0 - A 0) := by
      rw [show α * D = stdPlaneOrientation.areaForm (A - C) (x - C) from
        div_mul_cancel₀ _ hD_pos.ne']; simp only [stdPlaneOrientation_areaForm_apply,
        PiLp.sub_apply]; ring
    have hβ_num : β * D = (B 0 - A 0) * (x 1 - A 1) - (B 1 - A 1) * (x 0 - A 0) := by
      rw [show β * D = stdPlaneOrientation.areaForm (B - A) (x - A) from
        div_mul_cancel₀ _ hD_pos.ne']; simp only [stdPlaneOrientation_areaForm_apply,
        PiLp.sub_apply]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    apply mul_right_cancel₀ hD_pos.ne'; fin_cases k
    · change x 0 * D = (A 0 + α * (B 0 - A 0) + β * (C 0 - A 0)) * D
      rw [show (A 0 + α * (B 0 - A 0) + β * (C 0 - A 0)) * D =
        A 0 * D + (α * D) * (B 0 - A 0) + (β * D) * (C 0 - A 0) by ring,
        hα_num, hβ_num, ← hD_coord]; ring
    · change x 1 * D = (A 1 + α * (B 1 - A 1) + β * (C 1 - A 1)) * D
      rw [show (A 1 + α * (B 1 - A 1) + β * (C 1 - A 1)) * D =
        A 1 * D + (α * D) * (B 1 - A 1) + (β * D) * (C 1 - A 1) by ring,
        hα_num, hβ_num, ← hD_coord]; ring
  · have hx_sub : ∀ k : Fin 2, x k - A k = α * (B k - A k) + β * (C k - A k) := fun k ↦ by
      have hk := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p k) hx
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hk
      change x k = A k + α * (B k - A k) + β * (C k - A k) at hk; linarith
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
    have h0_eq : (B 0 - A 0) * (x 1 - A 1) - (B 1 - A 1) * (x 0 - A 0) = β * D := by
      rw [hx_sub 0, hx_sub 1, ← hD_coord]; ring
    have h1_eq : (C 0 - B 0) * (x 1 - B 1) - (C 1 - B 1) * (x 0 - B 0) = (1 - α - β) * D := by
      rw [show x 0 - B 0 = (x 0 - A 0) - (B 0 - A 0) by ring,
        show x 1 - B 1 = (x 1 - A 1) - (B 1 - A 1) by ring,
        show C 0 - B 0 = (C 0 - A 0) - (B 0 - A 0) by ring,
        show C 1 - B 1 = (C 1 - A 1) - (B 1 - A 1) by ring, hx_sub 0, hx_sub 1, ← hD_coord]; ring
    have h2_eq : (A 0 - C 0) * (x 1 - C 1) - (A 1 - C 1) * (x 0 - C 0) = α * D := by
      rw [show x 0 - C 0 = (x 0 - A 0) - (C 0 - A 0) by ring,
        show x 1 - C 1 = (x 1 - A 1) - (C 1 - A 1) by ring, hx_sub 0, hx_sub 1, ← hD_coord]; ring
    rw [h0_eq, h1_eq, h2_eq]
    exact ⟨mul_pos hβ hD_pos, mul_pos (by linarith) hD_pos, mul_pos hα hD_pos⟩

/-- Strict barycentric characterization of membership in `interior (latticeTriangle a b c)` for
any nondegenerate lattice triangle. -/
theorem mem_interior_latticeTriangle_iff {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior (latticeTriangle a b c) ↔
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β < 1 ∧
        x = AlgebraicGeometry.intToEuclidean 2 a +
          α • (AlgebraicGeometry.intToEuclidean 2 b - AlgebraicGeometry.intToEuclidean 2 a) +
          β • (AlgebraicGeometry.intToEuclidean 2 c - AlgebraicGeometry.intToEuclidean 2 a) := by
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · have hpos' : 0 < intDet2 (c - a) (b - a) := by rw [intDet2_swap]; linarith
    rw [← latticeTriangle_swap_bc, mem_interior_latticeTriangle_iff_pos hpos']
    refine ⟨fun ⟨α, β, hα, hβ, hαβ, hx⟩ ↦ ⟨β, α, hβ, hα, by linarith, by rw [hx]; abel⟩,
      fun ⟨α, β, hα, hβ, hαβ, hx⟩ ↦ ⟨β, α, hβ, hα, by linarith, by rw [hx]; abel⟩⟩
  · exact mem_interior_latticeTriangle_iff_pos hpos

/-- Topological frontier of a nondegenerate lattice triangle as the union of its three closed edge
segments. -/
theorem frontier_latticeTriangle_eq_segments {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    frontier (latticeTriangle a b c) =
      segment ℝ (AlgebraicGeometry.intToEuclidean 2 a) (AlgebraicGeometry.intToEuclidean 2 b) ∪
      segment ℝ (AlgebraicGeometry.intToEuclidean 2 b) (AlgebraicGeometry.intToEuclidean 2 c) ∪
      segment ℝ (AlgebraicGeometry.intToEuclidean 2 c) (AlgebraicGeometry.intToEuclidean 2 a) := by
  have hpos_case : ∀ x y z : Fin 2 → ℤ, 0 < intDet2 (y - x) (z - x) →
      frontier (latticeTriangle x y z) =
        segment ℝ (intToEuclidean 2 x) (intToEuclidean 2 y) ∪
        segment ℝ (intToEuclidean 2 y) (intToEuclidean 2 z) ∪
        segment ℝ (intToEuclidean 2 z) (intToEuclidean 2 x) := fun x y z hpos ↦ by
    let T := mkLatticeTriangle x y z hpos.ne'
    have hconv := isStrictlyPosConvex_mkLatticeTriangle hpos
    rw [← mkLatticeTriangle_closedInterior x y z hpos.ne',
      ← Affine.Triangle.toPolygon_hull_eq_closedInterior, hconv.frontier_hull_eq_boundary]
    ext p; simp only [Polygon.boundary, mem_iUnion, mem_union, edgeSet, affineSegment_eq_segment]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all [finRotate_apply], ?_⟩
    rintro ((h | h) | h)
    exacts [⟨0, by simpa [T, finRotate_apply] using h⟩,
      ⟨1, by simpa [T, finRotate_apply] using h⟩, ⟨2, by simpa [T, finRotate_apply] using h⟩]
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · have hpos' : 0 < intDet2 (c - a) (b - a) := by rw [intDet2_swap]; linarith
    rw [← latticeTriangle_swap_bc, hpos_case a c b hpos']
    conv_lhs => rw [segment_symm ℝ (intToEuclidean 2 a) (intToEuclidean 2 c),
      segment_symm ℝ (intToEuclidean 2 c) (intToEuclidean 2 b),
      segment_symm ℝ (intToEuclidean 2 b) (intToEuclidean 2 a)]
    ext p; simp only [mem_union]; tauto
  · exact hpos_case a b c hpos

private lemma one_le_gcd_of_ne (x y : Fin 2 → ℤ) (hxy : x ≠ y) :
    1 ≤ Int.gcd (y 0 - x 0) (y 1 - x 1) := by
  refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hg0 ↦ hxy (funext fun i ↦ ?_))
  have h0 := Int.gcd_eq_zero_iff.mp hg0
  fin_cases i; exacts [by change x 0 = y 0; omega, by change x 1 = y 1; omega]

private lemma isBounded_segment_int (a b : Fin 2 → ℤ) :
    Bornology.IsBounded (segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b)) := by
  rw [← convexHull_pair]
  exact isBounded_convexHull.mpr (Set.toFinite {intToEuclidean 2 a, intToEuclidean 2 b}).isBounded

/-- Lattice-point count on an open lattice segment: for distinct `a ≠ b : Fin 2 → ℤ`, the open
segment between `intToEuclidean 2 a` and `intToEuclidean 2 b` contains
`Int.gcd (b 0 - a 0) (b 1 - a 1) - 1` lattice points. -/
theorem ncard_latticePoints_openSegment (a b : Fin 2 → ℤ) (hab : a ≠ b) :
    (latticePoints (openSegment ℝ (AlgebraicGeometry.intToEuclidean 2 a)
      (AlgebraicGeometry.intToEuclidean 2 b))).ncard =
        Int.gcd (b 0 - a 0) (b 1 - a 1) - 1 := by
  let A := intToEuclidean 2 a; let B := intToEuclidean 2 b
  have hAB : A ≠ B := (intToEuclidean_injective 2).ne hab
  have hseg_fin : (latticePoints (segment ℝ A B)).Finite :=
    finite_latticePoints_of_isBounded (isBounded_segment_int a b)
  have hopen_fin : (latticePoints (openSegment ℝ A B)).Finite :=
    hseg_fin.subset (latticePoints_subset_latticePoints (openSegment_subset_segment ℝ A B))
  have hset : latticePoints (segment ℝ A B) =
      insert a (insert b (latticePoints (openSegment ℝ A B))) := by
    rw [← insert_endpoints_openSegment ℝ A B]; ext z; simp [mem_latticePoints, A, B]
  have ha_not : a ∉ insert b (latticePoints (openSegment ℝ A B)) := by
    simp only [mem_insert_iff, mem_latticePoints, not_or]
    exact ⟨hab, fun hmem ↦ hAB (left_mem_openSegment_iff.mp hmem)⟩
  have hb_not : b ∉ latticePoints (openSegment ℝ A B) := by
    rw [mem_latticePoints, right_mem_openSegment_iff]; exact hAB
  have hcard : (latticePoints (segment ℝ A B)).ncard =
      (latticePoints (openSegment ℝ A B)).ncard + 2 := by
    rw [hset, Set.ncard_insert_of_notMem ha_not (hopen_fin.insert b),
      Set.ncard_insert_of_notMem hb_not hopen_fin]
  dsimp only [A, B] at hcard
  have hclosed := ncard_latticePoints_segment a b; have hg := one_le_gcd_of_ne a b hab; omega

private lemma segment_inter_segment_of_intDet2_ne_zero {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b) ∩
      segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 c) = {intToEuclidean 2 a} := by
  have harea : stdPlaneOrientation.areaForm (intToEuclidean 2 b - intToEuclidean 2 a)
      (intToEuclidean 2 c - intToEuclidean 2 a) ≠ 0 := by
    rw [← map_sub (intToEuclidean 2), ← map_sub (intToEuclidean 2),
      ← intDet2_cast_eq_stdPlaneOrientation_areaForm]; exact_mod_cast hdet
  exact segment_inter_eq_endpoint_of_linearIndependent_sub ℝ
    (stdPlaneOrientation.areaForm_ne_zero_iff_linearIndependent.mp harea)

/-- Boundary lattice-point count of a nondegenerate lattice triangle as the sum of the three
edge greatest common divisors. -/
theorem ncard_latticePoints_frontier_latticeTriangle_eq_gcd {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    (latticePoints (frontier (latticeTriangle a b c))).ncard =
      Int.gcd (b 0 - a 0) (b 1 - a 1) + Int.gcd (c 0 - b 0) (c 1 - b 1) +
        Int.gcd (a 0 - c 0) (a 1 - c 1) := by
  have hdet_b : intDet2 (a - b) (c - b) ≠ 0 := by
    rw [show intDet2 (a - b) (c - b) = -intDet2 (b - a) (c - a) by
      simp only [intDet2_def, Pi.sub_apply]; ring]; exact neg_ne_zero.mpr hdet
  have hdet_c : intDet2 (b - c) (a - c) ≠ 0 := by
    rw [show intDet2 (b - c) (a - c) = -intDet2 (b - a) (c - a) by
      simp only [intDet2_def, Pi.sub_apply]; ring]; exact neg_ne_zero.mpr hdet
  let S₁ := segment ℝ (intToEuclidean 2 a) (intToEuclidean 2 b)
  let S₂ := segment ℝ (intToEuclidean 2 b) (intToEuclidean 2 c)
  let S₃ := segment ℝ (intToEuclidean 2 c) (intToEuclidean 2 a)
  have hab_bc : S₁ ∩ S₂ = {intToEuclidean 2 b} := by
    dsimp only [S₁, S₂]; rw [segment_symm ℝ (intToEuclidean 2 a)]
    exact segment_inter_segment_of_intDet2_ne_zero hdet_b
  have hbc_ca : S₂ ∩ S₃ = {intToEuclidean 2 c} := by
    dsimp only [S₂, S₃]; rw [segment_symm ℝ (intToEuclidean 2 b)]
    exact segment_inter_segment_of_intDet2_ne_zero hdet_c
  have hab_ca : S₁ ∩ S₃ = {intToEuclidean 2 a} := by
    dsimp only [S₁, S₃]; rw [segment_symm ℝ (intToEuclidean 2 c)]
    exact segment_inter_segment_of_intDet2_ne_zero hdet
  have hac_ne : a ≠ c := fun h ↦ hdet (by subst h; simp [intDet2_def])
  have h1 := Set.ncard_union_add_ncard_inter (latticePoints S₁) (latticePoints S₂)
    (finite_latticePoints_of_isBounded (isBounded_segment_int a b))
    (finite_latticePoints_of_isBounded (isBounded_segment_int b c))
  have h2 := Set.ncard_union_add_ncard_inter (latticePoints (S₁ ∪ S₂)) (latticePoints S₃)
    (finite_latticePoints_of_isBounded
      ((isBounded_segment_int a b).union (isBounded_segment_int b c)))
    (finite_latticePoints_of_isBounded (isBounded_segment_int c a))
  rw [← latticePoints_inter, hab_bc, show latticePoints {intToEuclidean 2 b} = {b} by ext z; simp,
    ncard_singleton, ← latticePoints_union] at h1
  rw [← latticePoints_inter, union_inter_distrib_right, hab_ca, hbc_ca,
    show latticePoints ({intToEuclidean 2 a} ∪ {intToEuclidean 2 c}) = {a, c} by
      ext z; simp [mem_insert_iff, mem_singleton_iff, or_comm],
    Set.ncard_pair hac_ne, ← latticePoints_union] at h2
  dsimp only [S₁, S₂, S₃] at h1 h2
  have hs1 := ncard_latticePoints_segment a b; have hs2 := ncard_latticePoints_segment b c
  have hs3 := ncard_latticePoints_segment c a; rw [frontier_latticeTriangle_eq_segments hdet]; omega

/-- Every nondegenerate lattice triangle has at least `3` boundary lattice points. -/
theorem three_le_ncard_latticePoints_frontier_latticeTriangle {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    3 ≤ (latticePoints (frontier (latticeTriangle a b c))).ncard := by
  have hab : a ≠ b := fun h ↦ hdet (by subst h; simp [intDet2_def])
  have hbc : b ≠ c := fun h ↦ hdet (by subst h; simp)
  have hca : c ≠ a := fun h ↦ hdet (by subst h; simp [intDet2_def])
  rw [ncard_latticePoints_frontier_latticeTriangle_eq_gcd hdet]
  linarith [one_le_gcd_of_ne a b hab, one_le_gcd_of_ne b c hbc, one_le_gcd_of_ne c a hca]

/-- **Pick's Theorem (interior-plus-boundary integer form)** for nondegenerate lattice triangles:
`|(intDet2 (b - a) (c - a))| = 2 * I + B - 2`, where `I` is the number of interior lattice points
and `B` is the number of frontier lattice points. -/
theorem pick_latticeTriangle_interior (a b c : Fin 2 → ℤ)
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    ((intDet2 (b - a) (c - a)).natAbs : ℤ) =
      2 * ((latticePoints (interior (latticeTriangle a b c))).ncard : ℤ) +
        ((latticePoints (frontier (latticeTriangle a b c))).ncard : ℤ) - 2 := by
  have hclosed : IsClosed (latticeTriangle a b c) := (isCompact_latticeTriangle a b c).isClosed
  have hdisj : Disjoint (latticePoints (interior (latticeTriangle a b c)))
      (latticePoints (frontier (latticeTriangle a b c))) :=
    Set.disjoint_iff.mpr fun _ ⟨hi, hf⟩ ↦ (mem_latticePoints.mp hf).2 (mem_latticePoints.mp hi)
  have hfin := finite_latticePoints_of_isBounded (isCompact_latticeTriangle a b c).isBounded
  have hcard : (latticePoints (latticeTriangle a b c)).ncard =
      (latticePoints (interior (latticeTriangle a b c))).ncard +
        (latticePoints (frontier (latticeTriangle a b c))).ncard := by
    conv_lhs =>
      rw [← union_sdiff_cancel (interior_subset (s := latticeTriangle a b c)),
        ← hclosed.frontier_eq]
    rw [latticePoints_union, Set.ncard_union_eq hdisj
      (hfin.subset (latticePoints_subset_latticePoints interior_subset))
      (hfin.subset (latticePoints_subset_latticePoints hclosed.frontier_subset))]
  have hpick := pick_latticeTriangle a b c hdet; rw [hcard] at hpick; omega

/-- **Pick's Theorem (interior-plus-boundary natural-number form)** for nondegenerate lattice
triangles: `(intDet2 (b - a) (c - a)).natAbs + 2 = 2 * I + B`. -/
theorem pick_latticeTriangle_interior_nat (a b c : Fin 2 → ℤ)
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    (intDet2 (b - a) (c - a)).natAbs + 2 =
      2 * (latticePoints (interior (latticeTriangle a b c))).ncard +
        (latticePoints (frontier (latticeTriangle a b c))).ncard := by
  have hpick := pick_latticeTriangle_interior a b c hdet; omega

end InteriorAndPick

/-! ### Section 3: Unimodular Integer Affine Equivalence Transport -/

section UnimodularTransport

private lemma fin2_int_decomp (z : Fin 2 → ℤ) :
    z = z 0 • Pi.single 0 1 + z 1 • Pi.single 1 1 := by
  ext i; fin_cases i <;> simp

private lemma intLinearEquiv_dot_inv (e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ∑ j : Fin 2, (e.symm (Pi.single j 1) i : ℝ) *
      ∑ k : Fin 2, (e (Pi.single k 1) j : ℝ) * x k = x i := by
  have hM : ∀ k m : Fin 2, e.symm (e (Pi.single k 1)) m =
      e (Pi.single k 1) 0 * e.symm (Pi.single 0 1) m +
        e (Pi.single k 1) 1 * e.symm (Pi.single 1 1) m := fun k m ↦ by
    conv_lhs => rw [fin2_int_decomp (e (Pi.single k 1))]
    rw [map_add, map_smul, map_smul]; simp [mul_comm]
  have hcast : ∀ (k m : Fin 2) (r : ℝ), ((e.symm (e (Pi.single k 1)) m : ℤ) : ℝ) = r →
      r = (e (Pi.single k 1) 0 : ℝ) * (e.symm (Pi.single 0 1) m : ℝ) +
        (e (Pi.single k 1) 1 : ℝ) * (e.symm (Pi.single 1 1) m : ℝ) := fun k m r hr ↦ by
    have hm := congrArg (Int.cast (R := ℝ)) (hM k m); push_cast at hm; linarith
  have h00' := hcast 0 0 1 (by simp); have h01' := hcast 0 1 0 (by simp)
  have h10' := hcast 1 0 0 (by simp); have h11' := hcast 1 1 1 (by simp)
  simp only [Fin.sum_univ_two]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · linear_combination -x 0 * h00' - x 1 * h10'
  · linear_combination -x 0 * h01' - x 1 * h11'

/-- Extends an integer affine automorphism `f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)` to a real affine
automorphism of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def intAffineEquivToEuclidean (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := fun x ↦ WithLp.toLp 2
        (fun i : Fin 2 ↦ ∑ j : Fin 2, (f.linear (Pi.single j 1) i : ℝ) * x j)
     map_add' := fun x y ↦ by ext i; simp [Finset.sum_add_distrib, mul_add]
     map_smul' := fun c x ↦ by
       ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
       exact Finset.sum_congr rfl fun j _ ↦ by ring
     invFun := fun x ↦ WithLp.toLp 2
        (fun i : Fin 2 ↦ ∑ j : Fin 2, (f.linear.symm (Pi.single j 1) i : ℝ) * x j)
     left_inv := fun x ↦ by ext i; exact intLinearEquiv_dot_inv f.linear x i
     right_inv := fun x ↦ by
       ext i; simpa [LinearEquiv.symm_symm] using intLinearEquiv_dot_inv f.linear.symm x i } :
      EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ (AlgebraicGeometry.intToEuclidean 2 (f 0)))

/-- Definitional coordinate evaluation of `Polygon.intAffineEquivToEuclidean`. -/
theorem intAffineEquivToEuclidean_def (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    intAffineEquivToEuclidean f x i =
      (∑ j : Fin 2, (f.linear (Pi.single j 1) i : ℝ) * x j) + (f 0 i : ℝ) := by rfl

/-- `Polygon.intAffineEquivToEuclidean f` extends `f` along `AlgebraicGeometry.intToEuclidean 2`. -/
@[simp, grind =] theorem intAffineEquivToEuclidean_intToEuclidean
    (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) (z : Fin 2 → ℤ) :
    intAffineEquivToEuclidean f (AlgebraicGeometry.intToEuclidean 2 z) =
      AlgebraicGeometry.intToEuclidean 2 (f z) := by
  have hfz : f z = z 0 • f.linear (Pi.single 0 1) + z 1 • f.linear (Pi.single 1 1) + f 0 := by
    have hmap : f.linear z + f 0 = f z := by
      simpa [vadd_eq_add] using (f.toAffineMap.map_vadd 0 z).symm
    rw [← hmap]; conv_lhs => rw [fin2_int_decomp z]; rw [map_add, map_smul, map_smul]
  ext i; rw [intAffineEquivToEuclidean_def]
  simp only [intToEuclidean_apply, Fin.sum_univ_two, hfz, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Int.cast_add, Int.cast_mul]; ring

/-- The inverse of `Polygon.intAffineEquivToEuclidean f` is
`Polygon.intAffineEquivToEuclidean f.symm`. -/
@[simp] theorem intAffineEquivToEuclidean_symm (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) :
    (intAffineEquivToEuclidean f).symm = intAffineEquivToEuclidean f.symm := by
  ext x i; apply congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i)
  apply (intAffineEquivToEuclidean f).injective; rw [(intAffineEquivToEuclidean f).apply_symm_apply]
  ext k
  have h0 : f.linear (f.symm 0) + f 0 = 0 := by
    have hmap : f.linear (f.symm 0) + f 0 = f (f.symm 0) := by
      simpa [vadd_eq_add] using (f.toAffineMap.map_vadd 0 (f.symm 0)).symm
    rwa [f.apply_symm_apply] at hmap
  have h0d : f.linear (f.symm 0) =
      f.symm 0 0 • f.linear (Pi.single 0 1) + f.symm 0 1 • f.linear (Pi.single 1 1) := by
    conv_lhs => rw [fin2_int_decomp (f.symm 0)]; rw [map_add, map_smul, map_smul]
  have h0k := congrArg (Int.cast (R := ℝ)) (congr_fun h0 k)
  rw [Pi.add_apply, h0d, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Pi.zero_apply, Int.cast_zero] at h0k; push_cast at h0k
  have hlin_cancel := intLinearEquiv_dot_inv f.linear.symm x k
  simp only [LinearEquiv.symm_symm] at hlin_cancel
  have hsym_lin : f.symm.linear = f.linear.symm := rfl
  simp only [intAffineEquivToEuclidean_def, Fin.sum_univ_two, hsym_lin] at hlin_cancel ⊢
  linear_combination -hlin_cancel - h0k

/-- Every `Polygon.intAffineEquivToEuclidean f` is a homeomorphism of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem intAffineEquivToEuclidean_isHomeomorph (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) :
    IsHomeomorph (intAffineEquivToEuclidean f) :=
  (intAffineEquivToEuclidean f).toEquiv.isHomeomorph_iff.mpr
    ⟨(intAffineEquivToEuclidean f).continuous_of_finiteDimensional,
      (intAffineEquivToEuclidean f).symm.continuous_of_finiteDimensional⟩

/-- Every integer affine equivalence preserves `|(intDet2 (b - a) (c - a))|`. -/
theorem natAbs_intDet2_affineEquiv (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) (a b c : Fin 2 → ℤ) :
    (intDet2 (f b - f a) (f c - f a)).natAbs = (intDet2 (b - a) (c - a)).natAbs := by
  have hba : f b - f a = f.linear (b - a) := by
    simpa [vsub_eq_sub] using (f.toAffineMap.linear_apply_vsub b a).symm
  have hca : f c - f a = f.linear (c - a) := by
    simpa [vsub_eq_sub] using (f.toAffineMap.linear_apply_vsub c a).symm
  let g := LinearMap.GeneralLinearGroup.ofLinearEquiv f.linear
  let C : GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.toLin.symm g
  have hfC : ∀ x : Fin 2 → ℤ, f.linear x = (C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ x := fun x ↦
    (LinearMap.congr_fun
      (congrArg Units.val (Matrix.GeneralLinearGroup.toLin.apply_symm_apply g)) x).symm
  have habs : |intDet2 (f b - f a) (f c - f a)| = |intDet2 (b - a) (c - a)| := by
    rw [hba, hca, hfC (b - a), hfC (c - a), intDet2_def, intDet2_def, ← ZLattice.vecDet_def,
      ← ZLattice.vecDet_def]; exact ZLattice.abs_vecDet_mulVec_gl C (b - a) (c - a)
  exact Int.ofNat.inj (by simpa [Int.natCast_natAbs] using habs)

/-- Image of `latticeTriangle a b c` under `Polygon.intAffineEquivToEuclidean f`. -/
theorem image_latticeTriangle_intAffineEquivToEuclidean (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ))
    (a b c : Fin 2 → ℤ) :
    intAffineEquivToEuclidean f '' latticeTriangle a b c = latticeTriangle (f a) (f b) (f c) := by
  rw [latticeTriangle_def, latticeTriangle_def, ← AffineEquiv.coe_toAffineMap,
    AffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    AffineEquiv.coe_toAffineMap, intAffineEquivToEuclidean_intToEuclidean,
    intAffineEquivToEuclidean_intToEuclidean, intAffineEquivToEuclidean_intToEuclidean]

/-- Image of `interior (latticeTriangle a b c)` under `Polygon.intAffineEquivToEuclidean f`. -/
theorem image_interior_latticeTriangle_intAffineEquivToEuclidean
    (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) (a b c : Fin 2 → ℤ) :
    intAffineEquivToEuclidean f '' interior (latticeTriangle a b c) =
      interior (latticeTriangle (f a) (f b) (f c)) := by
  rw [(intAffineEquivToEuclidean_isHomeomorph f).image_interior,
    image_latticeTriangle_intAffineEquivToEuclidean]

/-- Image of `frontier (latticeTriangle a b c)` under `Polygon.intAffineEquivToEuclidean f`. -/
theorem image_frontier_latticeTriangle_intAffineEquivToEuclidean
    (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) (a b c : Fin 2 → ℤ) :
    intAffineEquivToEuclidean f '' frontier (latticeTriangle a b c) =
      frontier (latticeTriangle (f a) (f b) (f c)) := by
  rw [(intAffineEquivToEuclidean_isHomeomorph f).image_frontier,
    image_latticeTriangle_intAffineEquivToEuclidean]

/-- Lattice points in the image of a set `S` under `Polygon.intAffineEquivToEuclidean f` equal
the `f`-image of `latticePoints S`. -/
theorem latticePoints_image_intAffineEquivToEuclidean (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    latticePoints (intAffineEquivToEuclidean f '' S) = f '' latticePoints S := by
  ext z; simp only [mem_latticePoints, mem_image]
  refine ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨f.symm z, ?_, f.apply_symm_apply z⟩,
    fun ⟨w, hw, hwz⟩ ↦ ⟨intToEuclidean 2 w, hw, ?_⟩⟩
  · have hEq : intAffineEquivToEuclidean f y =
        intAffineEquivToEuclidean f (intToEuclidean 2 (f.symm z)) := by
      rw [hyz, intAffineEquivToEuclidean_intToEuclidean, f.apply_symm_apply]
    rwa [(intAffineEquivToEuclidean f).injective hEq] at hy
  · rw [← hwz, intAffineEquivToEuclidean_intToEuclidean]

/-- Boundary lattice-point preservation under integer affine equivalences. -/
theorem ncard_latticePoints_frontier_affineEquiv (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ))
    (a b c : Fin 2 → ℤ) :
    (latticePoints (frontier (latticeTriangle (f a) (f b) (f c)))).ncard =
      (latticePoints (frontier (latticeTriangle a b c))).ncard := by
  rw [← image_frontier_latticeTriangle_intAffineEquivToEuclidean,
    latticePoints_image_intAffineEquivToEuclidean, Set.ncard_image_of_injective _ f.injective]

/-- Interior lattice-point count preservation under integer affine equivalences. -/
theorem ncard_latticePoints_interior_affineEquiv (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ))
    (a b c : Fin 2 → ℤ) :
    (latticePoints (interior (latticeTriangle (f a) (f b) (f c)))).ncard =
      (latticePoints (interior (latticeTriangle a b c))).ncard := by
  rw [← image_interior_latticeTriangle_intAffineEquivToEuclidean,
    latticePoints_image_intAffineEquivToEuclidean, Set.ncard_image_of_injective _ f.injective]

private lemma collinear_image_affineEquiv_mp
    (F : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Collinear ℝ S) : Collinear ℝ (F '' S) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hS ⊢
  obtain ⟨p₀, v, hv⟩ := hS; refine ⟨F p₀, F.linear v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩; obtain ⟨r, rfl⟩ := hv p hp
  exact ⟨r, by simpa [AffineEquiv.coe_toAffineMap] using F.toAffineMap.map_vadd p₀ (r • v)⟩

/-- Integer affine equivalences preserve and reflect collinearity of interior lattice points. -/
theorem collinear_interior_latticePoints_affineEquiv (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ))
    (a b c : Fin 2 → ℤ) :
    Collinear ℝ (AlgebraicGeometry.intToEuclidean 2 ''
        latticePoints (interior (latticeTriangle (f a) (f b) (f c)))) ↔
      Collinear ℝ (AlgebraicGeometry.intToEuclidean 2 ''
        latticePoints (interior (latticeTriangle a b c))) := by
  have himg : intToEuclidean 2 '' latticePoints (interior (latticeTriangle (f a) (f b) (f c))) =
      intAffineEquivToEuclidean f ''
        (intToEuclidean 2 '' latticePoints (interior (latticeTriangle a b c))) := by
    rw [← image_interior_latticeTriangle_intAffineEquivToEuclidean,
      latticePoints_image_intAffineEquivToEuclidean, Set.image_image, Set.image_image]
    exact Set.image_congr fun z _ ↦ (intAffineEquivToEuclidean_intToEuclidean f z).symm
  rw [himg]
  refine ⟨fun h ↦ ?_, collinear_image_affineEquiv_mp (intAffineEquivToEuclidean f)⟩
  have hsymm := collinear_image_affineEquiv_mp (intAffineEquivToEuclidean f).symm h
  rwa [Set.image_image, Set.image_congr fun x _ ↦
    (intAffineEquivToEuclidean f).symm_apply_apply x, Set.image_id'] at hsymm

end UnimodularTransport

/-! ### Section 4: Primitive Edge Criterion and Canonical Lattice Triangle Theorem -/

section CanonicalForm

/-- If a nondegenerate lattice triangle `latticeTriangle a b c` has at most `5` boundary lattice
points, then at least one of its three edge vectors `b - a`, `c - b`, `a - c` is primitive. -/
theorem exists_primitive_edge_of_frontier_ncard_le_five {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0)
    (hle : (latticePoints (frontier (latticeTriangle a b c))).ncard ≤ 5) :
    ZLattice.IsPrimitiveVec (b - a) ∨
      ZLattice.IsPrimitiveVec (c - b) ∨ ZLattice.IsPrimitiveVec (a - c) := by
  have hab : a ≠ b := fun h ↦ hdet (by subst h; simp [intDet2_def])
  have hbc : b ≠ c := fun h ↦ hdet (by subst h; simp)
  have hca : c ≠ a := fun h ↦ hdet (by subst h; simp [intDet2_def])
  rw [ncard_latticePoints_frontier_latticeTriangle_eq_gcd hdet] at hle
  simp only [ZLattice.isPrimitiveVec_iff, Pi.sub_apply]
  have g1 := one_le_gcd_of_ne a b hab; have g2 := one_le_gcd_of_ne b c hbc
  have g3 := one_le_gcd_of_ne c a hca; omega

private noncomputable def reflectYIntEquiv : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z 0, -z 1]; invFun z := ![z 0, -z 1]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp

private lemma intDet2_cyclic (a b c : Fin 2 → ℤ) :
    intDet2 (c - b) (a - b) = intDet2 (b - a) (c - a) := by
  simp only [intDet2_def, Pi.sub_apply]; ring

private lemma exists_canonical_of_first_edge_primitive {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0) (hprim : ZLattice.IsPrimitiveVec (b - a)) :
    ∃ (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) (u v : ℤ), 0 < v ∧
      latticeTriangle (f a) (f b) (f c) = latticeTriangle ![0, 0] ![1, 0] ![u, v] ∧
      (intDet2 (b - a) (c - a)).natAbs = v.natAbs := by
  obtain ⟨C, hC⟩ := ZLattice.isPrimitiveVec_iff_exists_gl.mp hprim
  let eC : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := (Matrix.GeneralLinearGroup.toLin C).toLinearEquiv
  have heC_inv : eC.symm (b - a) = ![1, 0] :=
    eC.injective (by rw [eC.apply_symm_apply]; exact hC.symm)
  let f₀ : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ) :=
    (AffineEquiv.vaddConst ℤ (-a)).trans eC.symm.toAffineEquiv
  have hf₀a : f₀ a = ![0, 0] := by
    rw [AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply, vadd_eq_add, add_neg_cancel,
      LinearEquiv.coe_toAffineEquiv, map_zero]; ext i; fin_cases i <;> rfl
  have hf₀b : f₀ b = ![1, 0] := by
    rw [AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply, vadd_eq_add, ← sub_eq_add_neg,
      LinearEquiv.coe_toAffineEquiv, heC_inv]
  let u : ℤ := f₀ c 0; let v₀ : ℤ := f₀ c 1
  have hf₀c : f₀ c = ![u, v₀] := by ext i; fin_cases i <;> rfl
  have hdet_f₀ : intDet2 (f₀ b - f₀ a) (f₀ c - f₀ a) = v₀ := by
    rw [hf₀a, hf₀b, hf₀c, intDet2_def]; simp
  have hnat_v₀ : (intDet2 (b - a) (c - a)).natAbs = v₀.natAbs := by
    rw [← natAbs_intDet2_affineEquiv f₀ a b c, hdet_f₀]
  have hv₀_ne : v₀ ≠ 0 := fun hv0 ↦ by
    rw [hv0, Int.natAbs_zero, Int.natAbs_eq_zero] at hnat_v₀; exact hdet hnat_v₀
  rcases lt_or_gt_of_ne hv₀_ne with hv₀_neg | hv₀_pos
  · refine ⟨f₀.trans reflectYIntEquiv.toAffineEquiv, u, -v₀, by omega, ?_, by rw [hnat_v₀,
      Int.natAbs_neg]⟩
    rw [show (f₀.trans reflectYIntEquiv.toAffineEquiv) a = ![0, 0] by simp [hf₀a, reflectYIntEquiv],
      show (f₀.trans reflectYIntEquiv.toAffineEquiv) b = ![1, 0] by simp [hf₀b, reflectYIntEquiv],
      show (f₀.trans reflectYIntEquiv.toAffineEquiv) c = ![u, -v₀] by simp [hf₀c, reflectYIntEquiv]]
  · exact ⟨f₀, u, v₀, hv₀_pos, by rw [hf₀a, hf₀b, hf₀c], hnat_v₀⟩

/-- **Canonical Lattice Triangle Theorem**: if `intDet2 (b - a) (c - a) ≠ 0` and at least one edge
of `(a, b, c)` is primitive, there exist an integer affine equivalence `f : (Fin 2 → ℤ) ≃ᵃ[ℤ]
(Fin 2 → ℤ)` and integers `u, v : ℤ` with `0 < v` such that `f` maps `latticeTriangle a b c` to
`latticeTriangle ![0, 0] ![1, 0] ![u, v]` and `(intDet2 (b - a) (c - a)).natAbs = v.natAbs`. -/
theorem exists_canonical_latticeTriangle_of_isPrimitiveVec {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0)
    (hprim : ZLattice.IsPrimitiveVec (b - a) ∨
      ZLattice.IsPrimitiveVec (c - b) ∨ ZLattice.IsPrimitiveVec (a - c)) :
    ∃ (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) (u v : ℤ), 0 < v ∧
      latticeTriangle (f a) (f b) (f c) = latticeTriangle ![0, 0] ![1, 0] ![u, v] ∧
      (intDet2 (b - a) (c - a)).natAbs = v.natAbs := by
  rcases hprim with h1 | h2 | h3
  · exact exists_canonical_of_first_edge_primitive hdet h1
  · obtain ⟨f, u, v, hv, htri, hnat⟩ :=
      exists_canonical_of_first_edge_primitive ((intDet2_cyclic a b c).symm ▸ hdet) h2
    exact ⟨f, u, v, hv, (latticeTriangle_cyclic (f a) (f b) (f c)).symm.trans htri,
      (intDet2_cyclic a b c) ▸ hnat⟩
  · have hdet' : intDet2 (a - c) (b - c) ≠ 0 := by
      rw [intDet2_cyclic b c a, intDet2_cyclic a b c]; exact hdet
    obtain ⟨f, u, v, hv, htri, hnat⟩ := exists_canonical_of_first_edge_primitive hdet' h3
    refine ⟨f, u, v, hv, ?_, ?_⟩
    · rw [← latticeTriangle_cyclic (f a) (f b) (f c), ← latticeTriangle_cyclic (f b) (f c) (f a)]
      exact htri
    · rwa [intDet2_cyclic b c a, intDet2_cyclic a b c] at hnat

/-- Every nondegenerate lattice triangle with at most `5` boundary lattice points is equivalent
via an integer affine equivalence `f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)` to a canonical triangle
`latticeTriangle ![0, 0] ![1, 0] ![u, v]` (`0 < v`), preserving `|intDet2|`, boundary and interior
lattice-point counts, and collinearity of interior lattice points. -/
theorem exists_canonical_latticeTriangle_of_frontier_ncard_le_five {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0)
    (hle : (latticePoints (frontier (latticeTriangle a b c))).ncard ≤ 5) :
    ∃ (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) (u v : ℤ), 0 < v ∧
      latticeTriangle (f a) (f b) (f c) = latticeTriangle ![0, 0] ![1, 0] ![u, v] ∧
      (intDet2 (b - a) (c - a)).natAbs = v.natAbs ∧
      (latticePoints (frontier (latticeTriangle ![0, 0] ![1, 0] ![u, v]))).ncard =
        (latticePoints (frontier (latticeTriangle a b c))).ncard ∧
      (latticePoints (interior (latticeTriangle ![0, 0] ![1, 0] ![u, v]))).ncard =
        (latticePoints (interior (latticeTriangle a b c))).ncard ∧
      (Collinear ℝ (AlgebraicGeometry.intToEuclidean 2 ''
          latticePoints (interior (latticeTriangle ![0, 0] ![1, 0] ![u, v]))) ↔
        Collinear ℝ (AlgebraicGeometry.intToEuclidean 2 ''
          latticePoints (interior (latticeTriangle a b c)))) := by
  have hprim := exists_primitive_edge_of_frontier_ncard_le_five hdet hle
  obtain ⟨f, u, v, hv, htri, hnat⟩ := exists_canonical_latticeTriangle_of_isPrimitiveVec hdet hprim
  refine ⟨f, u, v, hv, htri, hnat, ?_, ?_, ?_⟩
  · rw [← htri, ncard_latticePoints_frontier_affineEquiv]
  · rw [← htri, ncard_latticePoints_interior_affineEquiv]
  · rw [← htri, collinear_interior_latticePoints_affineEquiv]

end CanonicalForm

/-! ### Section 5: Positive and Sharpness Witnesses -/

section Witnesses

/-- The canonical lattice triangle `(0, 0), (1, 0), (2, 12)` has determinant `12 ≠ 0`. -/
theorem intDet2_witness_thinTriangle :
    intDet2 ((![1, 0] : Fin 2 → ℤ) - ![0, 0]) (![2, 12] - ![0, 0]) ≠ 0 := by
  rw [intDet2_def]; decide

/-- Positive witness: `latticeTriangle ![0, 0] ![1, 0] ![2, 12]` has `4` boundary lattice points. -/
theorem ncard_latticePoints_frontier_witness_thinTriangle :
    (latticePoints (frontier (latticeTriangle ![0, 0] ![1, 0] ![2, 12]))).ncard = 4 := by
  rw [ncard_latticePoints_frontier_latticeTriangle_eq_gcd intDet2_witness_thinTriangle]; decide

/-- Positive witness: `latticeTriangle ![0, 0] ![1, 0] ![2, 12]` has `5` interior lattice points. -/
theorem ncard_latticePoints_interior_witness_thinTriangle :
    (latticePoints (interior (latticeTriangle ![0, 0] ![1, 0] ![2, 12]))).ncard = 5 := by
  have hpick := pick_latticeTriangle_interior_nat ![0, 0] ![1, 0] ![2, 12]
    intDet2_witness_thinTriangle
  have hdet : (intDet2 ((![1, 0] : Fin 2 → ℤ) - ![0, 0]) (![2, 12] - ![0, 0])).natAbs = 12 := by
    rw [intDet2_def]; decide
  rw [ncard_latticePoints_frontier_witness_thinTriangle, hdet] at hpick; omega

/-- The `5` interior lattice points of `latticeTriangle ![0, 0] ![1, 0] ![2, 12]` are collinear
(lying on the vertical line `x = 1`). -/
theorem collinear_interior_latticePoints_witness_thinTriangle :
    Collinear ℝ (AlgebraicGeometry.intToEuclidean 2 ''
      latticePoints (interior (latticeTriangle ![0, 0] ![1, 0] ![2, 12]))) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨intToEuclidean 2 ![1, 0], intToEuclidean 2 ![0, 1], ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_latticePoints, mem_interior_latticeTriangle_iff intDet2_witness_thinTriangle] at hz
  obtain ⟨α, β, hα, hβ, hαβ, hz_eq⟩ := hz
  have hz0_r : (z 0 : ℝ) = α + 2 * β := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hz_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, intToEuclidean_apply,
      Matrix.cons_val_zero, Int.cast_zero, Int.cast_one, Int.cast_ofNat] at h0; linarith
  have hz0_gt : 0 < z 0 := by exact_mod_cast (show (0 : ℝ) < (z 0 : ℝ) by rw [hz0_r]; linarith)
  have hz0_lt : z 0 < 2 := by exact_mod_cast (show (z 0 : ℝ) < 2 by rw [hz0_r]; linarith)
  have hz0_eq : z 0 = 1 := by omega
  refine ⟨(z 1 : ℝ), ?_⟩; ext i; fin_cases i <;> simp [hz0_eq]

/-- The doubled right triangle `(0, 0), (2, 0), (0, 2)` is nondegenerate (`det = 4 ≠ 0`). -/
theorem intDet2_witness_doubleTriangle :
    intDet2 ((![2, 0] : Fin 2 → ℤ) - ![0, 0]) (![0, 2] - ![0, 0]) ≠ 0 := by
  rw [intDet2_def]; decide

/-- Sharpness witness: `latticeTriangle ![0, 0] ![2, 0] ![0, 2]` has `6` boundary lattice points. -/
theorem ncard_latticePoints_frontier_witness_doubleTriangle :
    (latticePoints (frontier (latticeTriangle ![0, 0] ![2, 0] ![0, 2]))).ncard = 6 := by
  rw [ncard_latticePoints_frontier_latticeTriangle_eq_gcd intDet2_witness_doubleTriangle]; decide

/-- Sharpness witness: none of the three edges of `(0, 0), (2, 0), (0, 2)` is primitive, showing
that `B ≤ 5` in `Polygon.exists_primitive_edge_of_frontier_ncard_le_five` is sharp. -/
theorem not_isPrimitiveVec_edges_witness_doubleTriangle :
    ¬ ZLattice.IsPrimitiveVec ((![2, 0] : Fin 2 → ℤ) - ![0, 0]) ∧
      ¬ ZLattice.IsPrimitiveVec ((![0, 2] : Fin 2 → ℤ) - ![2, 0]) ∧
      ¬ ZLattice.IsPrimitiveVec ((![0, 0] : Fin 2 → ℤ) - ![0, 2]) := by
  simp only [ZLattice.isPrimitiveVec_iff]; decide

end Witnesses

end Polygon
