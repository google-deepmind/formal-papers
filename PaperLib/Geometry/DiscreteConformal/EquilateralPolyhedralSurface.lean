module

public import PaperLib.Geometry.DiscreteConformal.PolyhedralSurface

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Canonical Equilateral Polyhedral Metrics and Multi-Vertex Surface Witnesses

This module constructs canonical marked equilateral polyhedral metrics and Delaunay geodesic
triangulations from finite connected ribbon-graph triangulations, exhibits concrete multi-vertex
triangulations across all three Euler-characteristic regimes ($\chi = 2$, $\chi = 0$, $\chi = -2$),
establishes the face-orientation API and open-face flat realization for equilateral triangulations,
and provides non-vacuity and non-tautology witnesses on `[Nontrivial]` carriers:

1. **Multi-vertex triangulations across $\chi \in \{2, 0, -2\}$**:
   - `DiscreteConformal.tetraRibbonGraph` (`4` vertices, `6` edges, `4` faces, $\chi = 2$)
   - `DiscreteConformal.torusTriRibbonGraph` (`2` vertices, `6` edges, `4` faces, $\chi = 0$)
   - `DiscreteConformal.genusTwoTriRibbonGraph` (`2` vertices, `12` edges, `8` faces, $\chi = -2$)

2. **Equilateral polyhedral metrics, Delaunay triangulations, and face orientation**:
   - `DiscreteConformal.equilateralVertexEmbed`
   - `DiscreteConformal.equilateralPolyhedralMetric`
   - `DiscreteConformal.equilateralGeodesicTriangulation`
   - `DiscreteConformal.isDelaunay_equilateralGeodesicTriangulation`
   - `PaperLib.DiscreteConformal.not_isFaceOrientationPreserving_and_reversing`
   - `PaperLib.DiscreteConformal.faceBarycenter`
   - `PaperLib.DiscreteConformal.triFacePoint_faceBarycenter`
   - `PaperLib.DiscreteConformal.triFacePoint_facePerm`
   - `PaperLib.DiscreteConformal.triEuclidPoint_ones_shift`
   - `PaperLib.DiscreteConformal.openFaceFlatRealization_equilateral`
   - `PaperLib.DiscreteConformal.isFaceOrientationPreserving_equilateralGeodesicTriangulation`

3. **Non-vacuity and non-tautology witnesses**:
   - `DiscreteConformal.flatPlaneMetric`
   - `DiscreteConformal.not_isMarkedIsometric_flatPlaneMetric_scale_two`
   - `DiscreteConformal.exists_not_isAdmissible_tetraGeodesicTriangulation`

## Main declarations

- `DiscreteConformal.tetraRibbonGraph`
- `DiscreteConformal.torusTriRibbonGraph`
- `DiscreteConformal.genusTwoTriRibbonGraph`
- `DiscreteConformal.equilateralPolyhedralMetric`
- `DiscreteConformal.equilateralGeodesicTriangulation`
- `DiscreteConformal.isDelaunay_equilateralGeodesicTriangulation`
- `PaperLib.DiscreteConformal.not_isFaceOrientationPreserving_and_reversing`
- `PaperLib.DiscreteConformal.faceBarycenter`
- `PaperLib.DiscreteConformal.triFacePoint_faceBarycenter`
- `PaperLib.DiscreteConformal.triFacePoint_facePerm`
- `PaperLib.DiscreteConformal.triEuclidPoint_ones_shift`
- `PaperLib.DiscreteConformal.openFaceFlatRealization_equilateral`
- `PaperLib.DiscreteConformal.isFaceOrientationPreserving_equilateralGeodesicTriangulation`
- `DiscreteConformal.flatPlaneMetric`
- `DiscreteConformal.not_isMarkedIsometric_flatPlaneMetric_scale_two`
- `DiscreteConformal.exists_not_isAdmissible_tetraGeodesicTriangulation`

## References

* Xu Xu, Chao Zheng, *Prescribing discrete Gaussian curvature on polyhedral surfaces*,
  arXiv:2110.12326 (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Real Set TopologicalSpace Topology ChartedSpace StructureGroupoid
open scoped Manifold ContDiff

namespace DiscreteConformal

/-! ### Part 1: Concrete Computable Multi-Vertex Triangulations across $\chi \in \{2, 0, -2\}$ -/

private lemma isTriangulation_of_facePerm_period_three {G : PaperLib.RibbonGraph.{0}}
    (h3 : ∀ d : G.D, (G.facePerm^[3]) d = d)
    (h1 : ∀ d : G.D, G.facePerm d ≠ d)
    (h2 : ∀ d : G.D, (G.facePerm^[2]) d ≠ d) :
    G.IsTriangulation := by
  rw [PaperLib.RibbonGraph.isTriangulation_iff]
  intro f
  obtain ⟨d, rfl⟩ := G.faceOf_surjective f
  rw [PaperLib.RibbonGraph.faceDegree_faceOf_eq_minimalPeriod]
  have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd (h3 d)
  have hpos : 0 < Function.minimalPeriod G.facePerm d :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by omega, h3 d⟩
  have hle := Nat.le_of_dvd (by omega) hdvd
  have hiter := Function.iterate_minimalPeriod (f := G.facePerm) (x := d)
  generalize hmp : Function.minimalPeriod G.facePerm d = m at hdvd hpos hle hiter
  interval_cases m
  · exact absurd hiter (h1 d)
  · exact absurd hiter (h2 d)
  · rfl

private lemma isConnected_of_eqvGen {G : PaperLib.RibbonGraph.{0}} (d₀ : G.D)
    (h : ∀ z : G.D,
      Relation.EqvGen (fun a b : G.D ↦ b = G.rot a ∨ b = G.edgeRev a) d₀ z) :
    G.IsConnected := by
  have hsmul : ∀ {a b : G.D},
      Relation.EqvGen (fun x y : G.D ↦ y = G.rot x ∨ y = G.edgeRev x) a b →
      ∃ g : G.monodromyGroup, g • a = b := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact ⟨⟨G.rot, G.rot_mem_monodromyGroup⟩, rfl⟩
      · exact ⟨⟨G.edgeRev, G.edgeRev_mem_monodromyGroup⟩, rfl⟩
    | refl x => exact ⟨1, one_smul _ x⟩
    | symm x y _ ih =>
      obtain ⟨g, hg⟩ := ih
      exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨g₁, hg₁⟩ := ih1
      obtain ⟨g₂, hg₂⟩ := ih2
      exact ⟨g₂ * g₁, by rw [mul_smul, hg₁, hg₂]⟩
  rw [PaperLib.RibbonGraph.isConnected_iff]
  exact ⟨⟨d₀⟩, ⟨fun x y ↦
    hsmul (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h x)) (h y))⟩⟩

/-- Tetrahedral `PaperLib.RibbonGraph` triangulation on `Fin 12` (`4` vertices, `6` edges, `4`
faces, $\chi = 2$). -/
@[expose] def tetraRibbonGraph : PaperLib.RibbonGraph.{0} where
  D := Fin 12
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot :=
    { toFun := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9]
      invFun := ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10]
      left_inv := by decide
      right_inv := by decide }
  edgeRev :=
    { toFun := ![3, 6, 10, 0, 9, 7, 1, 5, 11, 4, 2, 8]
      invFun := ![3, 6, 10, 0, 9, 7, 1, 5, 11, 4, 2, 8]
      left_inv := by decide
      right_inv := by decide }
  isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr ⟨by decide, by decide⟩

/-- The canonical tetrahedral ribbon graph `tetraRibbonGraph` is connected. -/
theorem isConnected_tetraRibbonGraph : tetraRibbonGraph.IsConnected := by
  refine isConnected_of_eqvGen (0 : Fin 12) ?_
  let r : Fin 12 → Fin 12 → Prop := fun a b ↦
    b = tetraRibbonGraph.rot a ∨ b = tetraRibbonGraph.edgeRev a
  have hrot : ∀ a : Fin 12, Relation.EqvGen r a (tetraRibbonGraph.rot a) :=
    fun a ↦ .rel _ _ (Or.inl rfl)
  have hrev : ∀ a : Fin 12, Relation.EqvGen r a (tetraRibbonGraph.edgeRev a) :=
    fun a ↦ .rel _ _ (Or.inr rfl)
  have c01 := hrot 0
  have c12 := Relation.EqvGen.trans _ _ _ c01 (hrot 1)
  have c03 := hrev 0
  have c34 := Relation.EqvGen.trans _ _ _ c03 (hrot 3)
  have c45 := Relation.EqvGen.trans _ _ _ c34 (hrot 4)
  have c16 := Relation.EqvGen.trans _ _ _ c01 (hrev 1)
  have c67 := Relation.EqvGen.trans _ _ _ c16 (hrot 6)
  have c78 := Relation.EqvGen.trans _ _ _ c67 (hrot 7)
  have c49 := Relation.EqvGen.trans _ _ _ c34 (hrev 4)
  have c9_10 := Relation.EqvGen.trans _ _ _ c49 (hrot 9)
  have c10_11 := Relation.EqvGen.trans _ _ _ c9_10 (hrot 10)
  intro z
  fin_cases z
  · exact .refl (0 : Fin 12)
  · exact c01
  · exact c12
  · exact c03
  · exact c34
  · exact c45
  · exact c16
  · exact c67
  · exact c78
  · exact c49
  · exact c9_10
  · exact c10_11

/-- Every face of `tetraRibbonGraph` has combinatorial degree `3`. -/
theorem isTriangulation_tetraRibbonGraph : tetraRibbonGraph.IsTriangulation :=
  isTriangulation_of_facePerm_period_three (by decide) (by decide) (by decide)

/-- The vertex type of `tetraRibbonGraph` has at least two distinct vertices (`4` vertices). -/
instance instNontrivialTetraVertex : Nontrivial tetraRibbonGraph.Vertex :=
  ⟨⟨tetraRibbonGraph.vertexOf (0 : Fin 12), tetraRibbonGraph.vertexOf (3 : Fin 12), by decide⟩⟩

/-- The combinatorial Euler characteristic of `tetraRibbonGraph` equals `2`. -/
theorem eulerChar_tetraRibbonGraph : tetraRibbonGraph.eulerChar = 2 := by decide

/-- Toroidal `(4, 8)`-triangulation `PaperLib.RibbonGraph` on `Fin 12` (`2` vertices of degrees `4`
and `8`, `6` edges, `4` faces, $\chi = 0$). -/
@[expose] def torusTriRibbonGraph : PaperLib.RibbonGraph.{0} where
  D := Fin 12
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot :=
    { toFun := ![1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11, 4]
      invFun := ![3, 0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10]
      left_inv := by decide
      right_inv := by decide }
  edgeRev :=
    { toFun := ![7, 9, 11, 5, 8, 3, 10, 0, 4, 1, 6, 2]
      invFun := ![7, 9, 11, 5, 8, 3, 10, 0, 4, 1, 6, 2]
      left_inv := by decide
      right_inv := by decide }
  isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr ⟨by decide, by decide⟩

/-- The toroidal `(4, 8)`-triangulation ribbon graph `torusTriRibbonGraph` is connected. -/
theorem isConnected_torusTriRibbonGraph : torusTriRibbonGraph.IsConnected := by
  refine isConnected_of_eqvGen (0 : Fin 12) ?_
  let r : Fin 12 → Fin 12 → Prop := fun a b ↦
    b = torusTriRibbonGraph.rot a ∨ b = torusTriRibbonGraph.edgeRev a
  have hrot : ∀ a : Fin 12, Relation.EqvGen r a (torusTriRibbonGraph.rot a) :=
    fun a ↦ .rel _ _ (Or.inl rfl)
  have hrev : ∀ a : Fin 12, Relation.EqvGen r a (torusTriRibbonGraph.edgeRev a) :=
    fun a ↦ .rel _ _ (Or.inr rfl)
  have c1 := hrot 0
  have c2 := Relation.EqvGen.trans _ _ _ c1 (hrot 1)
  have c3 := Relation.EqvGen.trans _ _ _ c2 (hrot 2)
  have c7 := hrev 0
  have c8 := Relation.EqvGen.trans _ _ _ c7 (hrot 7)
  have c9 := Relation.EqvGen.trans _ _ _ c8 (hrot 8)
  have c10 := Relation.EqvGen.trans _ _ _ c9 (hrot 9)
  have c11 := Relation.EqvGen.trans _ _ _ c10 (hrot 10)
  have c4 := Relation.EqvGen.trans _ _ _ c11 (hrot 11)
  have c5 := Relation.EqvGen.trans _ _ _ c4 (hrot 4)
  have c6 := Relation.EqvGen.trans _ _ _ c5 (hrot 5)
  intro z
  fin_cases z
  · exact .refl (0 : Fin 12)
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11

/-- Every face of `torusTriRibbonGraph` has combinatorial degree `3`. -/
theorem isTriangulation_torusTriRibbonGraph : torusTriRibbonGraph.IsTriangulation :=
  isTriangulation_of_facePerm_period_three (by decide) (by decide) (by decide)

/-- The vertex type of `torusTriRibbonGraph` has two distinct vertices. -/
instance instNontrivialTorusTriVertex : Nontrivial torusTriRibbonGraph.Vertex :=
  ⟨⟨torusTriRibbonGraph.vertexOf (0 : Fin 12), torusTriRibbonGraph.vertexOf (4 : Fin 12),
    by decide⟩⟩

/-- The combinatorial Euler characteristic of `torusTriRibbonGraph` equals `0`. -/
theorem eulerChar_torusTriRibbonGraph : torusTriRibbonGraph.eulerChar = 0 := by decide

/-- Genus-$2$ `(12, 12)`-triangulation `PaperLib.RibbonGraph` on `Fin 24` (`2` vertices of degree
`12`, `12` edges, `8` faces, $\chi = -2$). -/
@[expose] def genusTwoTriRibbonGraph : PaperLib.RibbonGraph.{0} where
  D := Fin 24
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot :=
    { toFun := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0,
                  13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 12]
      invFun := ![11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10,
                  23, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      left_inv := by decide
      right_inv := by decide }
  edgeRev :=
    { toFun := ![19, 10, 21, 16, 7, 12, 13, 4, 15, 22, 1, 18,
                  5, 6, 23, 8, 3, 20, 11, 0, 17, 2, 9, 14]
      invFun := ![19, 10, 21, 16, 7, 12, 13, 4, 15, 22, 1, 18,
                  5, 6, 23, 8, 3, 20, 11, 0, 17, 2, 9, 14]
      left_inv := by decide
      right_inv := by decide }
  isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr ⟨by decide, by decide⟩

/-- The genus-$2$ `(12, 12)`-triangulation ribbon graph `genusTwoTriRibbonGraph` is connected. -/
theorem isConnected_genusTwoTriRibbonGraph : genusTwoTriRibbonGraph.IsConnected := by
  refine isConnected_of_eqvGen (0 : Fin 24) ?_
  let f : Fin 24 → Fin 24 := genusTwoTriRibbonGraph.rot
  let r : Fin 24 → Fin 24 → Prop := fun a b ↦
    b = genusTwoTriRibbonGraph.rot a ∨ b = genusTwoTriRibbonGraph.edgeRev a
  have hrot : ∀ a : Fin 24, Relation.EqvGen r a (f a) :=
    fun a ↦ .rel _ _ (Or.inl rfl)
  have hrev : ∀ a : Fin 24, Relation.EqvGen r a (genusTwoTriRibbonGraph.edgeRev a) :=
    fun a ↦ .rel _ _ (Or.inr rfl)
  have horb0 : ∀ k : ℕ, Relation.EqvGen r (0 : Fin 24) ((f^[k]) 0) := fun k ↦ by
    induction k with
    | zero => exact .refl (0 : Fin 24)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.EqvGen.trans _ _ _ ih (hrot _)
  have h0_12 : Relation.EqvGen r (0 : Fin 24) (12 : Fin 24) :=
    Relation.EqvGen.trans _ _ _ (horb0 5) (hrev 5)
  have horb12 : ∀ k : ℕ, Relation.EqvGen r (0 : Fin 24) ((f^[k]) 12) := fun k ↦ by
    induction k with
    | zero => exact h0_12
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.EqvGen.trans _ _ _ ih (hrot _)
  intro z
  rcases z with ⟨zv, hzv⟩
  interval_cases zv
  · exact horb0 0
  · exact horb0 1
  · exact horb0 2
  · exact horb0 3
  · exact horb0 4
  · exact horb0 5
  · exact horb0 6
  · exact horb0 7
  · exact horb0 8
  · exact horb0 9
  · exact horb0 10
  · exact horb0 11
  · exact horb12 0
  · exact horb12 1
  · exact horb12 2
  · exact horb12 3
  · exact horb12 4
  · exact horb12 5
  · exact horb12 6
  · exact horb12 7
  · exact horb12 8
  · exact horb12 9
  · exact horb12 10
  · exact horb12 11

/-- Every face of `genusTwoTriRibbonGraph` has combinatorial degree `3`. -/
theorem isTriangulation_genusTwoTriRibbonGraph : genusTwoTriRibbonGraph.IsTriangulation :=
  isTriangulation_of_facePerm_period_three (by decide) (by decide) (by decide)

/-- The vertex type of `genusTwoTriRibbonGraph` has two distinct vertices. -/
instance instNontrivialGenusTwoTriVertex : Nontrivial genusTwoTriRibbonGraph.Vertex :=
  ⟨⟨genusTwoTriRibbonGraph.vertexOf (0 : Fin 24), genusTwoTriRibbonGraph.vertexOf (12 : Fin 24),
    by decide⟩⟩

/-- The combinatorial Euler characteristic of `genusTwoTriRibbonGraph` equals `-2`. -/
theorem eulerChar_genusTwoTriRibbonGraph : genusTwoTriRibbonGraph.eulerChar = -2 := by decide

noncomputable section

/-! ### Part 2: Canonical Equilateral Polyhedral Metrics and Delaunay Triangulations -/

/-- Embedding of combinatorial vertices `G.Vertex` into `TauCeti.EquilateralSurface G hconn`. -/
def equilateralVertexEmbed {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected) :
    G.Vertex ↪ TauCeti.EquilateralSurface G hconn :=
  ⟨TauCeti.vertexPoint (hconn := hconn), TauCeti.vertexPoint_injective⟩

/-- Definitional unfolding of `equilateralVertexEmbed`. -/
theorem equilateralVertexEmbed_def {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected) :
    equilateralVertexEmbed hconn =
      ⟨TauCeti.vertexPoint (hconn := hconn), TauCeti.vertexPoint_injective⟩ := by rfl

@[simp, grind =]
theorem equilateralVertexEmbed_apply {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (v : G.Vertex) :
    equilateralVertexEmbed hconn v = TauCeti.vertexPoint (hconn := hconn) v := by rfl

/-- Canonical marked equilateral `PolyhedralMetric` on `TauCeti.EquilateralSurface G hconn` for any
connected triangulation `G : PaperLib.RibbonGraph.{0}`. -/
def equilateralPolyhedralMetric {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) :
    PolyhedralMetric (TauCeti.EquilateralSurface G hconn) (equilateralVertexEmbed hconn) :=
  let hface := faceDegree_ge_three_of_isTriangulation htri
  { chartedSpace := TauCeti.equilateralChartedSpace hconn hface
    isManifold := TauCeti.equilateralIsManifold hconn hface
    coneSurface := TauCeti.equilateralConeSurface hconn hface
    coneSet_subset_range := fun p hp ↦ by
      obtain ⟨v, rfl, -⟩ := (TauCeti.equilateralConeSurface_coneSet_mem_iff hconn hface).mp hp
      exact ⟨v, rfl⟩ }

/-- Underlying complex coordinate atlas of `equilateralPolyhedralMetric hconn htri`. -/
@[simp, grind =]
theorem equilateralPolyhedralMetric_chartedSpace {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation) :
    (equilateralPolyhedralMetric hconn htri).chartedSpace =
      TauCeti.equilateralChartedSpace hconn (faceDegree_ge_three_of_isTriangulation htri) := by
  unfold equilateralPolyhedralMetric
  rfl

/-- Underlying complex manifold proof of `equilateralPolyhedralMetric hconn htri`. -/
theorem equilateralPolyhedralMetric_isManifold_heq {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation) :
    HEq (equilateralPolyhedralMetric hconn htri).isManifold
      (TauCeti.equilateralIsManifold hconn (faceDegree_ge_three_of_isTriangulation htri)) := by
  unfold equilateralPolyhedralMetric
  rfl

@[simp, grind =]
theorem equilateralPolyhedralMetric_vertexConeAngle {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation) (v : G.Vertex) :
    (equilateralPolyhedralMetric hconn htri).vertexConeAngle v =
      (G.vertexDegree v : ℝ) * (Real.pi / 3) := by
  have hreg : G.IsRegularFaceMap 3 :=
    (G.isRegularFaceMap_iff 3).mpr (G.isTriangulation_iff.mp htri)
  rw [PolyhedralMetric.vertexConeAngle_def, PolyhedralMetric.coneAngle_def,
    equilateralVertexEmbed_apply]
  unfold equilateralPolyhedralMetric
  change TauCeti.equilateralConeAngle hconn (TauCeti.vertexPoint (hconn := hconn) v) = _
  rw [TauCeti.equilateralConeAngle_vertexPoint,
    TauCeti.equilateralVertexAngle_of_isRegularFaceMap G hreg v,
    TauCeti.regularPolygonInteriorAngle_def]
  push_cast
  ring

@[simp, grind =]
theorem equilateralPolyhedralMetric_vertexCurvature {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation) (v : G.Vertex) :
    (equilateralPolyhedralMetric hconn htri).vertexCurvature v =
      (6 - (G.vertexDegree v : ℝ)) * Real.pi / 3 := by
  rw [PolyhedralMetric.vertexCurvature_def, equilateralPolyhedralMetric_vertexConeAngle]
  ring

/-- Unit edge lengths `(1, 1, 1)` are vertex-scaling admissible at `u = 0`. -/
theorem isVertexScalingAdmissible_ones :
    IsVertexScalingAdmissible (fun _ : Fin 3 ↦ (1 : ℝ)) 0 := by
  rw [isVertexScalingAdmissible_zero_iff, mem_metricTriangleCone_iff]
  exact ⟨fun _ ↦ one_pos, fun _ ↦ by norm_num⟩

private lemma vertexScalingAngle_ones (i : Fin 3) :
    vertexScalingAngle (fun _ : Fin 3 ↦ (1 : ℝ)) 0 i = Real.pi / 3 := by
  have hadm := isVertexScalingAdmissible_ones
  rw [vertexScalingAngle_def, euclidAngle_eq_arccos hadm.euclidAdmissible i]
  simp only [euclidEdgeLen_vertexScaling (fun _ ↦ zero_le_one), Pi.zero_apply, add_zero, zero_div,
    Real.exp_zero, mul_one]
  have hval : ((1 : ℝ) ^ 2 + 1 ^ 2 - 1 ^ 2) / 2 = Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]
    ring
  rw [hval, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

end

end DiscreteConformal

section

noncomputable section

open DiscreteConformal

namespace PaperLib.DiscreteConformal

/-- Barycenter `(1 / 3, 1 / 3, 1 / 3)` of the open standard `2`-simplex `openFaceSimplex`. -/
@[expose] def faceBarycenter : openFaceSimplex :=
  ⟨fun _ ↦ 1 / 3, ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩⟩

/-- Every barycentric coordinate of `faceBarycenter` equals `1 / 3`. -/
@[simp, grind =]
theorem faceBarycenter_apply (k : Fin 3) : faceBarycenter.val k = 1 / 3 := rfl

private lemma openFaceSimplex_sum_three (w : openFaceSimplex) :
    w.val 0 + w.val 1 + w.val 2 = 1 := by
  simpa [Fin.sum_univ_three] using w.property.2

private abbrev shiftSimplex (w : openFaceSimplex) : openFaceSimplex :=
  ⟨w.val ∘ Equiv.addRight (1 : Fin 3),
    ⟨fun k ↦ w.property.1 (k + 1),
      (Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) w.val).trans w.property.2⟩⟩

private lemma openFaceSimplex_sector2_of_not {w : openFaceSimplex}
    (h0 : ¬ (w.val 2 ≤ w.val 0 ∧ w.val 2 ≤ w.val 1))
    (h1 : ¬ (w.val 0 ≤ w.val 1 ∧ w.val 0 ≤ w.val 2)) :
    w.val 1 ≤ w.val 2 ∧ w.val 1 ≤ w.val 0 := by
  rcases not_and_or.mp h0 with h | h <;> rcases not_and_or.mp h1 with h' | h' <;>
    exact ⟨by linarith, by linarith⟩

private lemma triEuclidVert_zero (l : Fin 3 → ℝ) : triEuclidVert l 0 = 0 := rfl

private lemma triEuclidVert_one (l : Fin 3 → ℝ) : triEuclidVert l 1 = (l 2 : ℂ) := rfl

private lemma triEuclidVert_two (l : Fin 3 → ℝ) :
    triEuclidVert l 2 =
      (((l 1 ^ 2 + l 2 ^ 2 - l 0 ^ 2) / (2 * l 2) : ℝ) : ℂ) +
        (Real.sqrt (l 1 ^ 2 - ((l 1 ^ 2 + l 2 ^ 2 - l 0 ^ 2) / (2 * l 2)) ^ 2) : ℂ) *
          Complex.I :=
  rfl

private lemma triEuclidPoint_eq (l w : Fin 3 → ℝ) :
    triEuclidPoint l w =
      (w 0 : ℂ) * triEuclidVert l 0 + (w 1 : ℂ) * triEuclidVert l 1 +
        (w 2 : ℂ) * triEuclidVert l 2 :=
  rfl

/-- Mutual exclusion of face-orientation preservation and reversal on any geodesic triangulation
`T`: no geodesic triangulation can be both `IsFaceOrientationPreserving` and
`IsFaceOrientationReversing`. -/
theorem not_isFaceOrientationPreserving_and_reversing
    {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    {g : PolyhedralMetric S embed} (T : GeodesicTriangulation g) :
    ¬ (IsFaceOrientationPreserving T ∧ IsFaceOrientationReversing T) := by
  rintro ⟨hpres, hrev⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (TauCeti.EquilateralSurface T.G T.hconn))
  obtain ⟨d, -, -⟩ := TauCeti.equilateralQuotMk_surjective (hconn := T.hconn) x₀
  set l : Fin 3 → ℝ := T.edgeLen ∘ triOppEdge T.G d
  rcases mem_metricTriangleCone_iff.mp
      (isVertexScalingAdmissible_zero_iff.mp (T.edge_admissible d)) with ⟨hl_pos, hl_tri⟩
  have hl0 : 0 < l 0 := hl_pos 0
  have hl1 : 0 < l 1 := hl_pos 1
  have hl2 : 0 < l 2 := hl_pos 2
  have htri0 : l 0 < l 1 + l 2 := hl_tri 0
  have htri1 : l 1 < l 2 + l 0 := hl_tri 1
  have htri2 : l 2 < l 0 + l 1 := hl_tri 2
  set x : ℝ := (l 1 ^ 2 + l 2 ^ 2 - l 0 ^ 2) / (2 * l 2)
  have hx_sq : 0 < l 1 ^ 2 - x ^ 2 := by
    have hmul : 4 * l 2 ^ 2 * (l 1 ^ 2 - x ^ 2) =
        (l 0 + l 1 - l 2) * (l 0 - l 1 + l 2) * (l 1 + l 2 - l 0) * (l 1 + l 2 + l 0) := by
      dsimp only [x]; field_simp [hl2.ne']; ring
    exact pos_of_mul_pos_right (by
      rw [hmul]
      exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
        (by linarith)) (by positivity)
  have him_pos : 0 < (triEuclidVert l 2).im := by
    change 0 < ((x : ℂ) + (Real.sqrt (l 1 ^ 2 - x ^ 2) : ℂ) * Complex.I).im
    simpa using Real.sqrt_pos.mpr hx_sq
  obtain ⟨m₁, hm₁⟩ := hpres d faceBarycenter
  obtain ⟨m₂, hm₂⟩ := hrev d faceBarycenter
  have hev : ∀ᶠ w : openFaceSimplex in 𝓝 faceBarycenter,
      m₁ • triEuclidPoint l w.val = m₂ • starRingEnd ℂ (triEuclidPoint l w.val) := by
    filter_upwards [hm₁, hm₂] with w hw₁ hw₂
    simp only [Bool.false_eq_true, ↓reduceIte] at hw₁ hw₂
    exact hw₁.symm.trans hw₂
  have h0_eq := hev.self_of_nhds
  obtain ⟨S_sub, hS_ev, hS_open, hfbS⟩ := eventually_nhds_iff.mp hev
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hS_open
  have hfbW : faceBarycenter.val ∈ W := by
    have : faceBarycenter ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hfbS; exact this
  let f₁ : ℝ → Fin 3 → ℝ :=
    fun t k ↦ if k = 0 then 1 / 3 - t else if k = 1 then 1 / 3 + t else 1 / 3
  let f₂ : ℝ → Fin 3 → ℝ :=
    fun t k ↦ if k = 0 then 1 / 3 - t else if k = 1 then 1 / 3 else 1 / 3 + t
  have hf₁_0 : f₁ 0 = faceBarycenter.val := by ext k; fin_cases k <;> simp [f₁]
  have hf₂_0 : f₂ 0 = faceBarycenter.val := by ext k; fin_cases k <;> simp [f₂]
  have hf₁_cont : Continuous f₁ := continuous_pi fun k ↦ by
    fin_cases k <;> [change Continuous fun t : ℝ ↦ 1 / 3 - t;
      change Continuous fun t : ℝ ↦ 1 / 3 + t;
      change Continuous fun _ : ℝ ↦ (1 / 3 : ℝ)] <;> fun_prop
  have hf₂_cont : Continuous f₂ := continuous_pi fun k ↦ by
    fin_cases k <;> [change Continuous fun t : ℝ ↦ 1 / 3 - t;
      change Continuous fun _ : ℝ ↦ (1 / 3 : ℝ);
      change Continuous fun t : ℝ ↦ 1 / 3 + t] <;> fun_prop
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp
    (hf₁_cont.continuousAt.preimage_mem_nhds (hW_open.mem_nhds (hf₁_0 ▸ hfbW)))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp
    (hf₂_cont.continuousAt.preimage_mem_nhds (hW_open.mem_nhds (hf₂_0 ▸ hfbW)))
  let t : ℝ := min (min δ₁ δ₂ / 2) (1 / 6)
  have ht_pos : 0 < t := lt_min (half_pos (lt_min hδ₁_pos hδ₂_pos)) (by norm_num)
  have ht_lt_third : t < 1 / 3 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht_lt_min : t < min δ₁ δ₂ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self (lt_min hδ₁_pos hδ₂_pos))
  have ht_ball : ∀ {δ : ℝ}, min δ₁ δ₂ ≤ δ → t ∈ Metric.ball (0 : ℝ) δ := fun hδ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_lt_of_le ht_lt_min hδ
  let w₁ : openFaceSimplex := ⟨f₁ t,
    ⟨fun k ↦ by dsimp only [f₁]; split_ifs <;> linarith,
     by simp [Fin.sum_univ_three, f₁]; ring⟩⟩
  let w₂ : openFaceSimplex := ⟨f₂ t,
    ⟨fun k ↦ by dsimp only [f₂]; split_ifs <;> linarith,
     by simp [Fin.sum_univ_three, f₂]; ring⟩⟩
  have hw₁_eq := hS_ev w₁ (by rw [← hW_eq]; exact hδ₁ (ht_ball (min_le_left _ _)))
  have hw₂_eq := hS_ev w₂ (by rw [← hW_eq]; exact hδ₂ (ht_ball (min_le_right _ _)))
  have hdiff_eq : ∀ {w : openFaceSimplex},
      m₁ • triEuclidPoint l w.val = m₂ • starRingEnd ℂ (triEuclidPoint l w.val) →
      (m₁.rot : ℂ) * (triEuclidPoint l w.val - triEuclidPoint l faceBarycenter.val) =
        (m₂.rot : ℂ) *
          starRingEnd ℂ (triEuclidPoint l w.val - triEuclidPoint l faceBarycenter.val) := by
    intro w hw
    have hsub := congrArg₂ (· - ·) hw h0_eq
    rw [TauCeti.EuclideanMotion2D.smul_def, TauCeti.EuclideanMotion2D.smul_def,
      TauCeti.EuclideanMotion2D.smul_def, TauCeti.EuclideanMotion2D.smul_def] at hsub
    have hL : (m₁.rot : ℂ) * (triEuclidPoint l w.val - triEuclidPoint l faceBarycenter.val) =
        (m₁.rot : ℂ) * triEuclidPoint l w.val + m₁.trans -
          ((m₁.rot : ℂ) * triEuclidPoint l faceBarycenter.val + m₁.trans) := by ring
    have hR : (m₂.rot : ℂ) *
          starRingEnd ℂ (triEuclidPoint l w.val - triEuclidPoint l faceBarycenter.val) =
        (m₂.rot : ℂ) * starRingEnd ℂ (triEuclidPoint l w.val) + m₂.trans -
          ((m₂.rot : ℂ) * starRingEnd ℂ (triEuclidPoint l faceBarycenter.val) + m₂.trans) := by
      rw [map_sub]; ring
    exact hL.trans (hsub.trans hR.symm)
  have hdiff1 :
      triEuclidPoint l w₁.val - triEuclidPoint l faceBarycenter.val = (t : ℂ) * (l 2 : ℂ) := by
    rw [triEuclidPoint_eq, triEuclidPoint_eq, triEuclidVert_zero, triEuclidVert_one]
    simp only [w₁, f₁, faceBarycenter_apply]; norm_num; ring
  have hrot_eq : (m₁.rot : ℂ) = (m₂.rot : ℂ) := by
    have h1 := hdiff_eq hw₁_eq
    rw [hdiff1, map_mul, Complex.conj_ofReal, Complex.conj_ofReal] at h1
    exact mul_right_cancel₀
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne') (Complex.ofReal_ne_zero.mpr hl2.ne')) h1
  have hdiff2 :
      triEuclidPoint l w₂.val - triEuclidPoint l faceBarycenter.val =
          (t : ℂ) * triEuclidVert l 2 := by
    rw [triEuclidPoint_eq, triEuclidPoint_eq, triEuclidVert_zero, triEuclidVert_one]
    simp only [w₂, f₂, faceBarycenter_apply]; norm_num; ring
  have hconj_v2 : triEuclidVert l 2 = starRingEnd ℂ (triEuclidVert l 2) := by
    have h2 := hdiff_eq hw₂_eq
    rw [hdiff2, map_mul, Complex.conj_ofReal, ← hrot_eq] at h2
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne')
      (mul_left_cancel₀ (Circle.coe_ne_zero m₁.rot) h2)
  have him_zero : (triEuclidVert l 2).im = -(triEuclidVert l 2).im := by
    simpa using congrArg Complex.im hconj_v2
  linarith

/-- Evaluating `triFacePoint` at `faceBarycenter` yields `TauCeti.faceCenter (G.faceOf d)`. -/
theorem triFacePoint_faceBarycenter {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) (d : G.D) :
    triFacePoint hconn htri d faceBarycenter =
      TauCeti.faceCenter (hconn := hconn) (G.faceOf d) := by
  have h0 : faceBarycenter.val 2 ≤ faceBarycenter.val 0 ∧
      faceBarycenter.val 2 ≤ faceBarycenter.val 1 := by
    simp [faceBarycenter_apply]
  rw [triFacePoint_eq_sectorPt hconn htri d faceBarycenter 0 h0, TauCeti.faceCenter_faceOf]
  unfold sectorPt
  congr 1
  apply TauCeti.stdTriangle_ext_bary <;> dsimp only [sectorStdTri]
  · rw [(stdTriBary_comb0 (by simp [faceBarycenter_apply])).1, TauCeti.stdTriBary_v2.1]
    simp [faceBarycenter_apply]
  · rw [(stdTriBary_comb0 (by simp [faceBarycenter_apply])).2.1, TauCeti.stdTriBary_v2.2.1]
    simp [faceBarycenter_apply]
  · rw [(stdTriBary_comb0 (by simp [faceBarycenter_apply])).2.2, TauCeti.stdTriBary_v2.2.2]
    simp [faceBarycenter_apply]

/-- Cyclic equivariance of `triFacePoint` under advancing the base dart by `G.facePerm`. -/
theorem triFacePoint_facePerm {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) (d : G.D) (w : openFaceSimplex) :
    triFacePoint hconn htri (G.facePerm d)
        ⟨w.val ∘ Equiv.addRight (1 : Fin 3),
          ⟨fun k ↦ w.property.1 (k + 1),
            (Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) w.val).trans w.property.2⟩⟩ =
      triFacePoint hconn htri d w := by
  change triFacePoint hconn htri (G.facePerm d) (shiftSimplex w) = triFacePoint hconn htri d w
  by_cases h0 : w.val 2 ≤ w.val 0 ∧ w.val 2 ≤ w.val 1
  · have h0' : (shiftSimplex w).val (2 + 2) ≤ (shiftSimplex w).val 2 ∧
        (shiftSimplex w).val (2 + 2) ≤ (shiftSimplex w).val (2 + 1) := by
      simpa [shiftSimplex, Equiv.coe_addRight] using h0
    rw [triFacePoint_eq_sectorPt hconn htri (G.facePerm d) (shiftSimplex w) 2 h0',
      triFacePoint_eq_sectorPt hconn htri d w 0 h0]
    unfold sectorPt
    refine congrArg₂ (TauCeti.equilateralQuotMk (hconn := hconn))
      (facePerm_iterate_three htri d) (Subtype.ext ?_)
    dsimp only [sectorStdTri, shiftSimplex]
    simp [Equiv.coe_addRight, show (2 : Fin 3) + 2 = 1 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (1 : Fin 3) + 1 = 2 from rfl]
  · by_cases h1 : w.val 0 ≤ w.val 1 ∧ w.val 0 ≤ w.val 2
    · have h1' : (shiftSimplex w).val (0 + 2) ≤ (shiftSimplex w).val 0 ∧
          (shiftSimplex w).val (0 + 2) ≤ (shiftSimplex w).val (0 + 1) := by
        simpa [shiftSimplex, Equiv.coe_addRight] using h1
      rw [triFacePoint_eq_sectorPt hconn htri (G.facePerm d) (shiftSimplex w) 0 h1',
        triFacePoint_eq_sectorPt hconn htri d w 1 h1]
      unfold sectorPt
      refine congrArg₂ (TauCeti.equilateralQuotMk (hconn := hconn)) rfl (Subtype.ext ?_)
      dsimp only [sectorStdTri, shiftSimplex]
      simp [Equiv.coe_addRight, show (0 : Fin 3) + 2 = 2 from rfl,
        show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl]
    · have h2 : w.val (2 + 2) ≤ w.val 2 ∧ w.val (2 + 2) ≤ w.val (2 + 1) :=
        openFaceSimplex_sector2_of_not h0 h1
      have h2' : (shiftSimplex w).val (1 + 2) ≤ (shiftSimplex w).val 1 ∧
          (shiftSimplex w).val (1 + 2) ≤ (shiftSimplex w).val (1 + 1) := by
        simpa [shiftSimplex, Equiv.coe_addRight] using h2
      rw [triFacePoint_eq_sectorPt hconn htri (G.facePerm d) (shiftSimplex w) 1 h2',
        triFacePoint_eq_sectorPt hconn htri d w 2 h2]
      unfold sectorPt
      refine congrArg₂ (TauCeti.equilateralQuotMk (hconn := hconn)) rfl (Subtype.ext ?_)
      dsimp only [sectorStdTri, shiftSimplex]
      simp [Equiv.coe_addRight, show (1 : Fin 3) + 2 = 0 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl]

private lemma equilateralApothem_three :
    TauCeti.equilateralApothem 3 = Real.sqrt 3 / 6 := by
  rw [TauCeti.equilateralApothem_def]
  norm_num [Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hne]; linarith

private lemma triEuclidVert_ones_one : triEuclidVert (fun _ ↦ 1) 1 = 1 := by
  rw [triEuclidVert_one, Complex.ofReal_one]

private lemma triEuclidVert_ones_two :
    triEuclidVert (fun _ ↦ 1) 2 = ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [triEuclidVert_two]
  have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 - ((1 ^ 2 + 1 ^ 2 - 1 ^ 2) / (2 * 1)) ^ 2) =
      Real.sqrt 3 / 2 := by
    rw [show (1 : ℝ) ^ 2 - ((1 ^ 2 + 1 ^ 2 - 1 ^ 2) / (2 * 1)) ^ 2 = 3 / 2 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; norm_num

private lemma spokeToNextMotion_three_smul (z : ℂ) :
    TauCeti.spokeToNextMotion 3 • z =
      (((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
        (z - (((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 6 : ℝ) : ℂ) * Complex.I)) +
        (((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 6 : ℝ) : ℂ) * Complex.I) := by
  rw [TauCeti.spokeToNextMotion_smul, TauCeti.spokeRotToNext_def, TauCeti.wedgeApex_def,
    equilateralApothem_three, Nat.cast_ofNat]
  have hexp : Complex.exp (((-(2 * Real.pi / (3 : ℝ)) : ℝ) : ℂ) * Complex.I) =
      ((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      show 2 * Real.pi / (3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  rw [hexp]; push_cast; ring

/-- Cyclic shift of barycentric coordinates in `openFaceSimplex` corresponds to rotation by
`-2π / 3` about the triangle center under `triEuclidPoint (fun _ ↦ 1)`. -/
theorem triEuclidPoint_ones_shift (w : openFaceSimplex) :
    triEuclidPoint (fun _ ↦ 1) (w.val ∘ Equiv.addRight (1 : Fin 3)) =
      TauCeti.spokeToNextMotion 3 • triEuclidPoint (fun _ ↦ 1) w.val := by
  have hsumC : (w.val 0 : ℂ) + (w.val 1 : ℂ) + (w.val 2 : ℂ) = 1 := by
    exact_mod_cast openFaceSimplex_sum_three w
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : TauCeti.spokeToNextMotion 3 • triEuclidVert (fun _ ↦ 1) 0 =
      triEuclidVert (fun _ ↦ 1) 2 := by
    rw [spokeToNextMotion_three_smul, triEuclidVert_zero, triEuclidVert_ones_two]
    apply Complex.ext <;> simp <;> nlinarith
  have h1 : TauCeti.spokeToNextMotion 3 • triEuclidVert (fun _ ↦ 1) 1 =
      triEuclidVert (fun _ ↦ 1) 0 := by
    rw [spokeToNextMotion_three_smul, triEuclidVert_ones_one, triEuclidVert_zero]
    apply Complex.ext <;> simp <;> nlinarith
  have h2 : TauCeti.spokeToNextMotion 3 • triEuclidVert (fun _ ↦ 1) 2 =
      triEuclidVert (fun _ ↦ 1) 1 := by
    rw [spokeToNextMotion_three_smul, triEuclidVert_ones_two, triEuclidVert_ones_one]
    apply Complex.ext <;> simp <;> nlinarith
  rw [TauCeti.EuclideanMotion2D.smul_def] at h0 h1 h2 ⊢
  simp only [triEuclidPoint_eq, Function.comp_apply, Equiv.coe_addRight,
    show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl]
  linear_combination -(w.val 0 : ℂ) * h0 - (w.val 1 : ℂ) * h1 - (w.val 2 : ℂ) * h2 +
    (TauCeti.spokeToNextMotion 3).trans * hsumC

private lemma triEuclidPoint_ones_re (w : openFaceSimplex) :
    (triEuclidPoint (fun _ ↦ 1) w.val).re = w.val 1 + w.val 2 / 2 := by
  rw [triEuclidPoint_eq, triEuclidVert_zero, triEuclidVert_ones_one, triEuclidVert_ones_two]
  simp; ring

private lemma triEuclidPoint_ones_im (w : openFaceSimplex) :
    (triEuclidPoint (fun _ ↦ 1) w.val).im = w.val 2 * (Real.sqrt 3 / 2) := by
  rw [triEuclidPoint_eq, triEuclidVert_zero, triEuclidVert_ones_one, triEuclidVert_ones_two]
  simp

private lemma stdTriBary_wedgeToStd_triEuclidPoint_ones (w : openFaceSimplex) :
    stdTriBary 0 (TauCeti.wedgeToStd 3 (triEuclidPoint (fun _ ↦ 1) w.val)) = w.val 0 - w.val 2 ∧
    stdTriBary 1 (TauCeti.wedgeToStd 3 (triEuclidPoint (fun _ ↦ 1) w.val)) = w.val 1 - w.val 2 ∧
    stdTriBary 2 (TauCeti.wedgeToStd 3 (triEuclidPoint (fun _ ↦ 1) w.val)) = 3 * w.val 2 := by
  have hb := TauCeti.stdTriBary_wedgeToStd 3 (triEuclidPoint (fun _ ↦ 1) w.val)
  have hsum := openFaceSimplex_sum_three w
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  rw [triEuclidPoint_ones_re w, triEuclidPoint_ones_im w, equilateralApothem_three] at hb
  refine ⟨?_, ?_, ?_⟩
  · rw [hb.1]; field_simp [hne]; linarith
  · rw [hb.2.1]; field_simp [hne]; ring
  · rw [hb.2.2]; field_simp [hne]; ring

private lemma triFacePoint_eq_wedgeToStd_of_sector0 {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation) (d : G.D) (w : openFaceSimplex)
    (h0 : w.val 2 ≤ w.val 0 ∧ w.val 2 ≤ w.val 1)
    (hmem : TauCeti.wedgeToStd (G.faceDegree (G.faceOf d)) (triEuclidPoint (fun _ ↦ 1) w.val) ∈
      stdTriangle) :
    triFacePoint hconn htri d w = TauCeti.equilateralQuotMk (hconn := hconn) d ⟨_, hmem⟩ := by
  have hdeg : G.faceDegree (G.faceOf d) = 3 := G.isTriangulation_iff.mp htri (G.faceOf d)
  have hcomb := stdTriBary_comb0 (a := w.val 0 - w.val 2) (b := w.val 1 - w.val 2) (c :=
      3 * w.val 2)
    (by linarith [openFaceSimplex_sum_three w])
  rw [triFacePoint_eq_sectorPt hconn htri d w 0 h0]
  unfold sectorPt
  congr 1
  apply TauCeti.stdTriangle_ext_bary <;> dsimp only [sectorStdTri] <;>
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
  · rw [hcomb.1, hdeg, (stdTriBary_wedgeToStd_triEuclidPoint_ones w).1]
  · rw [hcomb.2.1, hdeg, (stdTriBary_wedgeToStd_triEuclidPoint_ones w).2.1]
  · rw [hcomb.2.2, hdeg, (stdTriBary_wedgeToStd_triEuclidPoint_ones w).2.2]

private lemma continuous_smul_triEuclidPoint_ones (m : TauCeti.EuclideanMotion2D) :
    Continuous (fun w : openFaceSimplex ↦ m • triEuclidPoint (fun _ ↦ 1) w.val) := by
  refine (continuous_const_smul m).comp ?_
  have hc : ∀ j : Fin 3, Continuous (fun w : openFaceSimplex ↦ (w.val j : ℂ)) := fun j ↦
    Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_subtypeVal)
  change Continuous (fun w : openFaceSimplex ↦
    (w.val 0 : ℂ) * triEuclidVert (fun _ ↦ 1) 0 + (w.val 1 : ℂ) * triEuclidVert (fun _ ↦ 1) 1 +
      (w.val 2 : ℂ) * triEuclidVert (fun _ ↦ 1) 2)
  exact (((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)).add
    ((hc 2).mul continuous_const)

private abbrev eqSmoothPt {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) (d : G.D) (w : openFaceSimplex) :
    (equilateralPolyhedralMetric hconn htri).SmoothLocus :=
  ⟨triFacePoint hconn htri d w,
    surfHomeomorph_triFacePoint_not_mem_coneSet (equilateralPolyhedralMetric hconn htri)
      hconn htri (Equiv.refl G.Vertex) (Homeomorph.refl _)
      (fun v ↦ (equilateralVertexEmbed_apply hconn v).symm) d w⟩

private def eqOpenFaceAt {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) (d : G.D) (w₀ : openFaceSimplex) : Prop :=
  ∃ m : TauCeti.EuclideanMotion2D, ∀ᶠ w : openFaceSimplex in 𝓝 w₀,
    (equilateralPolyhedralMetric hconn htri).flatChartAt (eqSmoothPt hconn htri d w₀)
      (eqSmoothPt hconn htri d w) = m • triEuclidPoint (fun _ ↦ 1) w.val

private lemma openFaceFlatRealization_of_embed_eventually {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation) (d : G.D) (w₀ : openFaceSimplex)
    (i : TauCeti.EquilateralFlatChartIdx G) (m' : TauCeti.EuclideanMotion2D)
    (hmem₀ : m' • triEuclidPoint (fun _ ↦ 1) w₀.val ∈ TauCeti.equilateralFlatChartOpens G i)
    (hev : ∀ᶠ w : openFaceSimplex in 𝓝 w₀,
      ∃ hm : m' • triEuclidPoint (fun _ ↦ 1) w.val ∈ TauCeti.equilateralFlatChartOpens G i,
        triFacePoint hconn htri d w =
          (TauCeti.equilateralFlatChartEmbed hconn
            (faceDegree_ge_three_of_isTriangulation htri) i
            ⟨m' • triEuclidPoint (fun _ ↦ 1) w.val, hm⟩).val) :
    eqOpenFaceAt hconn htri d w₀ := by
  let hface := faceDegree_ge_three_of_isTriangulation htri
  let x₀ := eqSmoothPt hconn htri d w₀
  let z₀ : TauCeti.equilateralFlatChartOpens G i := ⟨m' • triEuclidPoint (fun _ ↦ 1) w₀.val, hmem₀⟩
  have hz₀ : TauCeti.equilateralFlatChartEmbed hconn hface i z₀ = x₀ :=
    Subtype.ext hev.self_of_nhds.2.symm
  let k := (TauCeti.equilateralFlatChart_cover hconn hface x₀).choose
  obtain ⟨y, hy⟩ := (TauCeti.equilateralFlatChart_cover hconn hface x₀).choose_spec
  obtain ⟨m₁, -, hev₁⟩ := TauCeti.equilateralFlatChart_overlap_smul hconn hface i k z₀ y
    (hz₀.trans hy.symm)
  obtain ⟨S_sub, hS_ev, hS_open, hz₀S⟩ := eventually_nhds_iff.mp hev₁
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hS_open
  have hz₀W : m' • triEuclidPoint (fun _ ↦ 1) w₀.val ∈ W := by
    have : z₀ ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hz₀S; exact this
  refine ⟨m₁ * m', ?_⟩
  filter_upwards [hev,
    (continuous_smul_triEuclidPoint_ones m').continuousAt.eventually (hW_open.mem_nhds hz₀W)] with
    w ⟨hm_w, hval_w⟩ hwW
  let z_w : TauCeti.equilateralFlatChartOpens G i := ⟨m' • triEuclidPoint (fun _ ↦ 1) w.val, hm_w⟩
  have hzwS : z_w ∈ S_sub := by rw [← hW_eq]; exact hwW
  obtain ⟨_, hval_k⟩ := hS_ev z_w hzwS
  have hsub_eq : eqSmoothPt hconn htri d w = TauCeti.equilateralFlatChartEmbed hconn hface i z_w :=
    Subtype.ext hval_w
  rw [hsub_eq]
  unfold equilateralPolyhedralMetric
  change TauCeti.equilateralFlatChart hconn hface k
    (TauCeti.equilateralFlatChartEmbed hconn hface i z_w) = _
  rw [hval_k, TauCeti.equilateralFlatChart_apply, mul_smul]

private lemma openFaceFlatRealization_step {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) (d : G.D) (w₀ : openFaceSimplex)
    (hnext : eqOpenFaceAt hconn htri (G.facePerm d) (shiftSimplex w₀)) :
    eqOpenFaceAt hconn htri d w₀ := by
  have hshift_cont : Continuous shiftSimplex := by
    refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
    exact (continuous_apply _).comp continuous_subtypeVal
  obtain ⟨m, hm⟩ := hnext
  refine ⟨m * TauCeti.spokeToNextMotion 3, ?_⟩
  filter_upwards [hshift_cont.continuousAt.eventually hm] with w hw
  have hpt₀ : eqSmoothPt hconn htri (G.facePerm d) (shiftSimplex w₀) =
      eqSmoothPt hconn htri d w₀ := Subtype.ext (triFacePoint_facePerm hconn htri d w₀)
  have hpt : eqSmoothPt hconn htri (G.facePerm d) (shiftSimplex w) =
      eqSmoothPt hconn htri d w := Subtype.ext (triFacePoint_facePerm hconn htri d w)
  change (equilateralPolyhedralMetric hconn htri).flatChartAt _ _ = _ at hw ⊢
  rw [← hpt₀, ← hpt, hw, triEuclidPoint_ones_shift w, mul_smul]

private lemma triEuclidPoint_ones_mem_edgeDiamond {G : PaperLib.RibbonGraph.{0}}
    (htri : G.IsTriangulation) (d : G.D) {w : openFaceSimplex}
    (h0 : w.val 2 < w.val 0) (h1 : w.val 2 < w.val 1) :
    triEuclidPoint (fun _ ↦ 1) w.val ∈ TauCeti.edgeDiamond G d := by
  have hd : G.faceDegree (G.faceOf d) = 3 := G.isTriangulation_iff.mp htri _
  have hr : G.faceDegree (G.faceOf (G.edgeRev d)) = 3 := G.isTriangulation_iff.mp htri _
  have hsq3 : 0 < Real.sqrt 3 := by positivity
  have hsum := openFaceSimplex_sum_three w
  have hw0 := w.property.1 0; have hw1 := w.property.1 1; have hw2 := w.property.1 2
  change (triEuclidPoint (fun _ ↦ 1) w.val).im <
      2 * TauCeti.equilateralApothem (G.faceDegree (G.faceOf d)) *
        (triEuclidPoint (fun _ ↦ 1) w.val).re ∧
    (triEuclidPoint (fun _ ↦ 1) w.val).im <
      2 * TauCeti.equilateralApothem (G.faceDegree (G.faceOf d)) *
        (1 - (triEuclidPoint (fun _ ↦ 1) w.val).re) ∧
    -(triEuclidPoint (fun _ ↦ 1) w.val).im <
      2 * TauCeti.equilateralApothem (G.faceDegree (G.faceOf (G.edgeRev d))) *
        (triEuclidPoint (fun _ ↦ 1) w.val).re ∧
    -(triEuclidPoint (fun _ ↦ 1) w.val).im <
      2 * TauCeti.equilateralApothem (G.faceDegree (G.faceOf (G.edgeRev d))) *
        (1 - (triEuclidPoint (fun _ ↦ 1) w.val).re)
  rw [hd, hr, equilateralApothem_three, triEuclidPoint_ones_re, triEuclidPoint_ones_im]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma triEuclidPoint_ones_mem_spokeDiamond {G : PaperLib.RibbonGraph.{0}}
    (htri : G.IsTriangulation) (d : G.D) {w : openFaceSimplex}
    (h21 : w.val 2 < w.val 1) (h01 : w.val 0 < w.val 1) :
    triEuclidPoint (fun _ ↦ 1) w.val ∈ TauCeti.spokeDiamond (G.faceDegree (G.faceOf d)) := by
  have hd : G.faceDegree (G.faceOf d) = 3 := G.isTriangulation_iff.mp htri _
  have hsq3 : 0 < Real.sqrt 3 := by positivity
  have hw0 := w.property.1 0; have hw2 := w.property.1 2; have hsum := openFaceSimplex_sum_three w
  have hrot : TauCeti.spokeRotToNext 3 (triEuclidPoint (fun _ ↦ 1) w.val) =
      triEuclidPoint (fun _ ↦ 1) (shiftSimplex w).val := by
    rw [← TauCeti.spokeToNextMotion_smul, ← triEuclidPoint_ones_shift]
  rw [hd, TauCeti.mem_spokeDiamond_iff, equilateralApothem_three, hrot,
    triEuclidPoint_ones_re, triEuclidPoint_ones_im, triEuclidPoint_ones_re,
    triEuclidPoint_ones_im]
  have h1' : (shiftSimplex w).val 1 = w.val 2 := rfl
  have h2' : (shiftSimplex w).val 2 = w.val 0 := rfl
  rw [h1', h2']
  exact ⟨⟨by positivity, by nlinarith⟩, ⟨by positivity, by nlinarith⟩⟩

private lemma openFaceFlatRealization_equilateral_edge {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation) (d : G.D) (w₀ : openFaceSimplex)
    (h20 : w₀.val 2 < w₀.val 0) (h21 : w₀.val 2 < w₀.val 1) :
    eqOpenFaceAt hconn htri d w₀ := by
  let hface := faceDegree_ge_three_of_isTriangulation htri
  have hcont : ∀ j : Fin 3, Continuous (fun w : openFaceSimplex ↦ w.val j) := fun j ↦
    (continuous_apply j).comp continuous_subtypeVal
  have hev_lt : ∀ᶠ w : openFaceSimplex in 𝓝 w₀, w.val 2 < w.val 0 ∧ w.val 2 < w.val 1 :=
    ((isOpen_lt (hcont 2) (hcont 0)).inter (isOpen_lt (hcont 2) (hcont 1))).mem_nhds ⟨h20, h21⟩
  refine openFaceFlatRealization_of_embed_eventually hconn htri d w₀ (.edge d) 1
    (by rw [one_smul]; exact triEuclidPoint_ones_mem_edgeDiamond htri d h20 h21) ?_
  filter_upwards [hev_lt] with w ⟨hw20, hw21⟩
  have hm : (1 : TauCeti.EuclideanMotion2D) • triEuclidPoint (fun _ ↦ 1) w.val ∈
      TauCeti.equilateralFlatChartOpens G (.edge d) := by
    rw [one_smul]; exact triEuclidPoint_ones_mem_edgeDiamond htri d hw20 hw21
  refine ⟨hm, ?_⟩
  change triFacePoint hconn htri d w = TauCeti.equilateralEdgeEmbed hconn hface d ⟨_, hm⟩
  have him : 0 ≤ ((1 : TauCeti.EuclideanMotion2D) • triEuclidPoint (fun _ ↦ 1) w.val).im := by
    rw [one_smul, triEuclidPoint_ones_im]; exact mul_nonneg (w.property.1 2).le (by positivity)
  rw [TauCeti.equilateralEdgeEmbed_of_im_nonneg hconn hface d _ him]
  have hmem_tri := TauCeti.wedgeToStd_mem_of_edgeDiamond_nonneg hface hm him
  rw [one_smul] at hmem_tri
  rw [triFacePoint_eq_wedgeToStd_of_sector0 hconn htri d w ⟨hw20.le, hw21.le⟩ hmem_tri]
  congr 1; exact Subtype.ext (by dsimp only; rw [one_smul])

private lemma openFaceFlatRealization_equilateral_spoke {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation) (d : G.D) (w₀ : openFaceSimplex)
    (h21 : w₀.val 2 < w₀.val 1) (h01 : w₀.val 0 < w₀.val 1) :
    eqOpenFaceAt hconn htri d w₀ := by
  let hface := faceDegree_ge_three_of_isTriangulation htri
  have hdeg : G.faceDegree (G.faceOf d) = 3 := G.isTriangulation_iff.mp htri _
  have hcont : ∀ j : Fin 3, Continuous (fun w : openFaceSimplex ↦ w.val j) := fun j ↦
    (continuous_apply j).comp continuous_subtypeVal
  have hev_lt : ∀ᶠ w : openFaceSimplex in 𝓝 w₀, w.val 2 < w.val 1 ∧ w.val 0 < w.val 1 :=
    ((isOpen_lt (hcont 2) (hcont 1)).inter (isOpen_lt (hcont 0) (hcont 1))).mem_nhds ⟨h21, h01⟩
  refine openFaceFlatRealization_of_embed_eventually hconn htri d w₀ (.spoke d) 1
    (by rw [one_smul]; exact triEuclidPoint_ones_mem_spokeDiamond htri d h21 h01) ?_
  filter_upwards [hev_lt] with w ⟨hw21, hw01⟩
  have hm : (1 : TauCeti.EuclideanMotion2D) • triEuclidPoint (fun _ ↦ 1) w.val ∈
      TauCeti.equilateralFlatChartOpens G (.spoke d) := by
    rw [one_smul]; exact triEuclidPoint_ones_mem_spokeDiamond htri d hw21 hw01
  refine ⟨hm, ?_⟩
  change triFacePoint hconn htri d w = TauCeti.equilateralSpokeEmbed hconn hface d ⟨_, hm⟩
  have hdiff : (triEuclidPoint (fun _ ↦ 1) w.val).im -
      2 * TauCeti.equilateralApothem (G.faceDegree (G.faceOf d)) *
        (1 - (triEuclidPoint (fun _ ↦ 1) w.val).re) =
      (Real.sqrt 3 / 3) * (w.val 2 - w.val 0) := by
    rw [hdeg, equilateralApothem_three, triEuclidPoint_ones_re, triEuclidPoint_ones_im]
    linear_combination (Real.sqrt 3 / 3) * openFaceSimplex_sum_three w
  by_cases hle : w.val 2 ≤ w.val 0
  · have hline_val : (triEuclidPoint (fun _ ↦ 1) w.val).im ≤
        2 * TauCeti.equilateralApothem (G.faceDegree (G.faceOf d)) *
          (1 - (triEuclidPoint (fun _ ↦ 1) w.val).re) := by
      have : (Real.sqrt 3 / 3) * (w.val 2 - w.val 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)
      linarith
    have hline : ((⟨_, hm⟩ : TauCeti.spokeDiamond (G.faceDegree (G.faceOf d))).val).im ≤
        2 * TauCeti.equilateralApothem (G.faceDegree (G.faceOf d)) *
          (1 - ((⟨_, hm⟩ : TauCeti.spokeDiamond (G.faceDegree (G.faceOf d))).val).re) := by
      simpa only [one_smul] using hline_val
    rw [TauCeti.equilateralSpokeEmbed_of_le hconn hface d _ hline]
    have hmem_tri := TauCeti.wedgeToStd_mem_of_spokeDiamond_left (hface (G.faceOf d)) hm hline
    rw [one_smul] at hmem_tri
    rw [triFacePoint_eq_wedgeToStd_of_sector0 hconn htri d w ⟨hle, hw21.le⟩ hmem_tri]
    congr 1; exact Subtype.ext (by dsimp only; rw [one_smul])
  · push Not at hle
    have hline_val : 2 * TauCeti.equilateralApothem (G.faceDegree (G.faceOf d)) *
          (1 - (triEuclidPoint (fun _ ↦ 1) w.val).re) <
        (triEuclidPoint (fun _ ↦ 1) w.val).im := by
      have : 0 < (Real.sqrt 3 / 3) * (w.val 2 - w.val 0) :=
        mul_pos (by positivity) (sub_pos.mpr hle)
      linarith
    have hline : 2 * TauCeti.equilateralApothem (G.faceDegree (G.faceOf d)) *
          (1 - ((⟨_, hm⟩ : TauCeti.spokeDiamond (G.faceDegree (G.faceOf d))).val).re) <
        ((⟨_, hm⟩ : TauCeti.spokeDiamond (G.faceDegree (G.faceOf d))).val).im := by
      simpa only [one_smul] using hline_val
    rw [TauCeti.equilateralSpokeEmbed_of_gt hconn hface d _ hline]
    have hrot : TauCeti.spokeRotToNext (G.faceDegree (G.faceOf d))
        ((1 : TauCeti.EuclideanMotion2D) • triEuclidPoint (fun _ ↦ 1) w.val) =
        triEuclidPoint (fun _ ↦ 1) (shiftSimplex w).val := by
      rw [one_smul, hdeg, ← TauCeti.spokeToNextMotion_smul, ← triEuclidPoint_ones_shift]
    have hmem_tri : TauCeti.wedgeToStd (G.faceDegree (G.faceOf (G.facePerm d)))
        (triEuclidPoint (fun _ ↦ 1) (shiftSimplex w).val) ∈ stdTriangle := by
      have hmem_sp := TauCeti.wedgeToStd_spokeRotToNext_mem_of_spokeDiamond_right
        (hface (G.faceOf d)) hm hline.le
      rw [G.faceOf_facePerm]
      rwa [hrot] at hmem_sp
    rw [← triFacePoint_facePerm hconn htri d w,
      triFacePoint_eq_wedgeToStd_of_sector0 hconn htri (G.facePerm d) (shiftSimplex w)
        ⟨hw01.le, hle.le⟩ hmem_tri]
    congr 1; apply Subtype.ext; dsimp only; rw [G.faceOf_facePerm, hrot]

private lemma openFaceFlatRealization_equilateral_face {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation) (d : G.D) (w₀ : openFaceSimplex)
    (h20 : w₀.val 2 = w₀.val 0) (h21 : w₀.val 2 = w₀.val 1) :
    eqOpenFaceAt hconn htri d w₀ := by
  let hface := faceDegree_ge_three_of_isTriangulation htri
  have hdeg : G.faceDegree (G.faceOf d) = 3 := G.isTriangulation_iff.mp htri _
  obtain ⟨j₀, hj₀, -⟩ := TauCeti.existsUnique_faceCycleDart G d
  let f := G.faceOf d
  let m' := TauCeti.wedgeToFaceMotion (G.faceDegree f) j₀
  have hw₀_eq : w₀ = faceBarycenter := by
    have hsum := openFaceSimplex_sum_three w₀
    apply Subtype.ext; ext k; fin_cases k <;>
      [change w₀.val 0 = 1 / 3; change w₀.val 1 = 1 / 3; change w₀.val 2 = 1 / 3] <;> linarith
  have hm'_zero : m' • triEuclidPoint (fun _ ↦ 1) w₀.val = 0 := by
    have hap : triEuclidPoint (fun _ ↦ 1) w₀.val = TauCeti.wedgeApex (G.faceDegree f) := by
      rw [hw₀_eq, TauCeti.wedgeApex_def, hdeg, equilateralApothem_three]
      apply Complex.ext
      · rw [triEuclidPoint_ones_re]; simp [faceBarycenter_apply]; norm_num
      · rw [triEuclidPoint_ones_im]; simp [faceBarycenter_apply]; ring
    dsimp only [m']
    rw [hap, TauCeti.wedgeToFaceMotion_smul, TauCeti.wedgeToFaceSector_def, sub_self, mul_zero]
  have hmem₀ : m' • triEuclidPoint (fun _ ↦ 1) w₀.val ∈
      TauCeti.equilateralFlatChartOpens G (.face f) := by
    change m' • triEuclidPoint (fun _ ↦ 1) w₀.val ∈ TauCeti.faceCenterBall (G.faceDegree f)
    rw [hm'_zero]; exact TauCeti.zero_mem_faceCenterBall (hface f)
  refine openFaceFlatRealization_of_embed_eventually hconn htri d w₀ (.face f) m' hmem₀ ?_
  filter_upwards [(continuous_smul_triEuclidPoint_ones m').continuousAt.eventually
    (Metric.isOpen_ball.mem_nhds hmem₀)] with w hm
  refine ⟨hm, ?_⟩
  change triFacePoint hconn htri d w = TauCeti.equilateralFaceEmbed hconn hface f ⟨_, hm⟩
  have hbranch : ∀ (j : Fin (G.faceDegree f)) (d' : G.D) (w' : openFaceSimplex),
      w'.val 2 ≤ w'.val 0 ∧ w'.val 2 ≤ w'.val 1 →
      TauCeti.faceCycleDart G f j = d' →
      TauCeti.faceSectorToWedge (G.faceDegree f) j (m' • triEuclidPoint (fun _ ↦ 1) w.val) =
        triEuclidPoint (fun _ ↦ 1) w'.val →
      triFacePoint hconn htri d' w' = triFacePoint hconn htri d w →
      triFacePoint hconn htri d w = TauCeti.equilateralFaceEmbed hconn hface f ⟨_, hm⟩ := by
    intro j d' w' hw' hjd hfj hpt
    have hsec : m' • triEuclidPoint (fun _ ↦ 1) w.val ∈
        TauCeti.faceClosedSector (G.faceDegree f) j := by
      rw [TauCeti.mem_faceClosedSector_iff, hfj, hdeg, equilateralApothem_three,
        triEuclidPoint_ones_re, triEuclidPoint_ones_im]
      have hsum := openFaceSimplex_sum_three w'
      have hsq3 : 0 ≤ Real.sqrt 3 := by positivity
      exact ⟨by nlinarith [hw'.2], by nlinarith [hw'.1]⟩
    have hmem_w : TauCeti.wedgeToStd (G.faceDegree (G.faceOf d'))
        (triEuclidPoint (fun _ ↦ 1) w'.val) ∈ stdTriangle := by
      have ht := TauCeti.wedgeToStd_faceCenterBall_mem (hface f) hm hsec
      rw [← hjd, TauCeti.faceOf_faceCycleDart]
      rwa [hfj] at ht
    rw [TauCeti.equilateralFaceEmbed_eq_quot hconn hface f j _ hsec, hjd, ← hpt,
      triFacePoint_eq_wedgeToStd_of_sector0 hconn htri d' w' hw' hmem_w]
    congr 1; apply Subtype.ext; dsimp only; rw [← hjd, TauCeti.faceOf_faceCycleDart, hfj]
  have hf0 : TauCeti.faceSectorToWedge (G.faceDegree f) j₀
      (m' • triEuclidPoint (fun _ ↦ 1) w.val) = triEuclidPoint (fun _ ↦ 1) w.val := by
    dsimp only [m']
    rw [TauCeti.wedgeToFaceMotion_smul, TauCeti.faceSectorToWedge_wedgeToFaceSector]
  by_cases hw0 : w.val 2 ≤ w.val 0 ∧ w.val 2 ≤ w.val 1
  · exact hbranch j₀ d w hw0 hj₀ hf0 rfl
  · let j₁ := finRotate (G.faceDegree f) j₀
    have hf1 : TauCeti.faceSectorToWedge (G.faceDegree f) j₁
        (m' • triEuclidPoint (fun _ ↦ 1) w.val) =
            triEuclidPoint (fun _ ↦ 1) (shiftSimplex w).val := by
      dsimp only [j₁]
      rw [TauCeti.faceSectorToWedge_finRotate (hface f), hf0, hdeg,
        ← TauCeti.spokeToNextMotion_smul, ← triEuclidPoint_ones_shift]
    have hj₁ : TauCeti.faceCycleDart G f j₁ = G.facePerm d := by
      dsimp only [j₁]; rw [← TauCeti.facePerm_faceCycleDart, hj₀]
    by_cases hw1 : w.val 0 ≤ w.val 1 ∧ w.val 0 ≤ w.val 2
    · exact hbranch j₁ (G.facePerm d) (shiftSimplex w) hw1 hj₁ hf1
        (triFacePoint_facePerm hconn htri d w)
    · have hw2 : w.val 1 ≤ w.val 2 ∧ w.val 1 ≤ w.val 0 := openFaceSimplex_sector2_of_not hw0 hw1
      let j₂ := finRotate (G.faceDegree f) j₁
      have hf2 : TauCeti.faceSectorToWedge (G.faceDegree f) j₂
          (m' • triEuclidPoint (fun _ ↦ 1) w.val) =
          triEuclidPoint (fun _ ↦ 1) (shiftSimplex (shiftSimplex w)).val := by
        dsimp only [j₂]
        rw [TauCeti.faceSectorToWedge_finRotate (hface f), hf1, hdeg,
          ← TauCeti.spokeToNextMotion_smul, ← triEuclidPoint_ones_shift]
      have hj₂ : TauCeti.faceCycleDart G f j₂ = G.facePerm (G.facePerm d) := by
        dsimp only [j₂]; rw [← TauCeti.facePerm_faceCycleDart, hj₁]
      exact hbranch j₂ (G.facePerm (G.facePerm d)) (shiftSimplex (shiftSimplex w)) hw2 hj₂ hf2
        ((triFacePoint_facePerm hconn htri (G.facePerm d) (shiftSimplex w)).trans
          (triFacePoint_facePerm hconn htri d w))

private lemma openFaceFlatRealization_equilateral_sector0 {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation) (d : G.D) (w₀ : openFaceSimplex)
    (hsec0 : w₀.val 2 ≤ w₀.val 0 ∧ w₀.val 2 ≤ w₀.val 1) :
    eqOpenFaceAt hconn htri d w₀ := by
  rcases lt_or_eq_of_le hsec0.1 with h20 | h20 <;>
  rcases lt_or_eq_of_le hsec0.2 with h21 | h21
  · exact openFaceFlatRealization_equilateral_edge hconn htri d w₀ h20 h21
  · refine openFaceFlatRealization_step hconn htri d w₀ ?_
    refine openFaceFlatRealization_step hconn htri (G.facePerm d) (shiftSimplex w₀) ?_
    exact openFaceFlatRealization_equilateral_spoke hconn htri (G.facePerm (G.facePerm d))
      (shiftSimplex (shiftSimplex w₀))
      (by change w₀.val 1 < w₀.val 0; linarith) (by change w₀.val 2 < w₀.val 0; exact h20)
  · exact openFaceFlatRealization_equilateral_spoke hconn htri d w₀ h21 (by linarith)
  · exact openFaceFlatRealization_equilateral_face hconn htri d w₀ h20 h21

/-- Canonical equilateral geodesic triangulations realize every open `2`-dimensional face locally
as an orientation-preserving `EuclideanMotion2D` image of the unit equilateral triangle. -/
theorem openFaceFlatRealization_equilateral {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) :
    OpenFaceFlatRealization (equilateralPolyhedralMetric hconn htri) hconn htri
      (Equiv.refl G.Vertex) (Homeomorph.refl _)
      (fun v ↦ (equilateralVertexEmbed_apply hconn v).symm) (fun _ ↦ 1) false := fun d w₀ ↦ by
  simp only [Bool.false_eq_true, ↓reduceIte]
  change eqOpenFaceAt hconn htri d w₀
  by_cases h0 : w₀.val 2 ≤ w₀.val 0 ∧ w₀.val 2 ≤ w₀.val 1
  · exact openFaceFlatRealization_equilateral_sector0 hconn htri d w₀ h0
  · by_cases h1 : w₀.val 0 ≤ w₀.val 1 ∧ w₀.val 0 ≤ w₀.val 2
    · exact openFaceFlatRealization_step hconn htri d w₀
        (openFaceFlatRealization_equilateral_sector0 hconn htri (G.facePerm d)
          (shiftSimplex w₀) h1)
    · exact openFaceFlatRealization_step hconn htri d w₀
        (openFaceFlatRealization_step hconn htri (G.facePerm d) (shiftSimplex w₀)
          (openFaceFlatRealization_equilateral_sector0 hconn htri (G.facePerm (G.facePerm d))
            (shiftSimplex (shiftSimplex w₀)) (openFaceSimplex_sector2_of_not h0 h1)))

end PaperLib.DiscreteConformal

end

end

namespace DiscreteConformal

noncomputable section

/-- Canonical unit-edge-length `GeodesicTriangulation` of `equilateralPolyhedralMetric hconn htri`.
-/
def equilateralGeodesicTriangulation {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) :
    GeodesicTriangulation (equilateralPolyhedralMetric hconn htri) where
  G := G
  hconn := hconn
  htri := htri
  vertEquiv := Equiv.refl G.Vertex
  surfHomeomorph := Homeomorph.refl _
  surfHomeomorph_vertexPoint _ := rfl
  edgeLen _ := 1
  edge_admissible _ := isVertexScalingAdmissible_ones
  vertexConeAngle_eq_sum v := by
    rw [equilateralPolyhedralMetric_vertexConeAngle]
    symm
    refine (Finset.sum_congr (g := fun _ ↦ Real.pi / 3) rfl fun d _ ↦ ?_).trans ?_
    · exact vertexScalingAngle_ones 0
    · rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
  geodesic_edge d t₀ ht₀ := by
    let hface := faceDegree_ge_three_of_isTriangulation htri
    let g := equilateralPolyhedralMetric hconn htri
    let x₀ : g.SmoothLocus :=
      ⟨triEdgePoint hconn htri d ht₀,
        surfHomeomorph_triEdgePoint_not_mem_coneSet g hconn htri (Equiv.refl G.Vertex)
          (Homeomorph.refl _) (fun _ ↦ rfl) d ht₀⟩
    let z₀ : TauCeti.equilateralFlatChartOpens G (.edge d) :=
      ⟨(t₀ : ℂ), ofReal_mem_edgeDiamond_of_mem_Ioo htri d ht₀⟩
    have hz₀ : TauCeti.equilateralFlatChartEmbed hconn hface (.edge d) z₀ = x₀ := rfl
    let k := (TauCeti.equilateralFlatChart_cover hconn hface x₀).choose
    obtain ⟨y, hy⟩ := (TauCeti.equilateralFlatChart_cover hconn hface x₀).choose_spec
    obtain ⟨m, -, hev⟩ := TauCeti.equilateralFlatChart_overlap_smul hconn hface (.edge d) k z₀ y
      (hz₀.trans hy.symm)
    obtain ⟨S_sub, hS_ev, hS_open, hz₀S⟩ := eventually_nhds_iff.mp hev
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hS_open
    have hz₀W : (t₀ : ℂ) ∈ W := by
      have hz₀_pre : z₀ ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hz₀S
      exact hz₀_pre
    have hev_t : ∀ᶠ t : ℝ in 𝓝 t₀, t ∈ Set.Ioo (0 : ℝ) 1 ∧ (t : ℂ) ∈ W :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds ht₀)
        (Complex.continuous_ofReal.continuousAt.eventually (hW_open.mem_nhds hz₀W))
    refine ⟨m.rot, m.trans, ?_⟩
    filter_upwards [hev_t] with t ⟨ht, htW⟩
    refine ⟨ht, ?_⟩
    let z_t : TauCeti.equilateralFlatChartOpens G (.edge d) :=
      ⟨(t : ℂ), ofReal_mem_edgeDiamond_of_mem_Ioo htri d ht⟩
    have hztS : z_t ∈ S_sub := by
      rw [← hW_eq]
      exact htW
    obtain ⟨hm_t, hval_t⟩ := hS_ev z_t hztS
    unfold equilateralPolyhedralMetric
    change TauCeti.equilateralFlatChart hconn hface k
      (TauCeti.equilateralFlatChartEmbed hconn hface (.edge d) z_t) = _
    rw [hval_t, TauCeti.equilateralFlatChart_apply]
    change m • (t : ℂ) = (m.rot : ℂ) * ((t * 1 : ℝ) : ℂ) + m.trans
    rw [TauCeti.EuclideanMotion2D.smul_def, mul_one]
  flat_face := Or.inl (PaperLib.DiscreteConformal.openFaceFlatRealization_equilateral hconn htri)

@[simp, grind =]
theorem equilateralGeodesicTriangulation_G {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) :
    (equilateralGeodesicTriangulation hconn htri).G = G := by
  unfold equilateralGeodesicTriangulation
  rfl

/-- Surface homeomorphism of `equilateralGeodesicTriangulation hconn htri` is `Homeomorph.refl`. -/
theorem equilateralGeodesicTriangulation_surfHomeomorph_heq {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation) :
    HEq (equilateralGeodesicTriangulation hconn htri).surfHomeomorph
      (Homeomorph.refl (TauCeti.EquilateralSurface G hconn)) := by
  unfold equilateralGeodesicTriangulation
  rfl

@[simp, grind =]
theorem equilateralGeodesicTriangulation_edgeLen {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation)
    (e : (equilateralGeodesicTriangulation hconn htri).G.Edge) :
    (equilateralGeodesicTriangulation hconn htri).edgeLen e = 1 := by
  unfold equilateralGeodesicTriangulation
  rfl

/-- Every canonical equilateral geodesic triangulation is Delaunay (`2π / 3 ≤ π`). -/
theorem isDelaunay_equilateralGeodesicTriangulation {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation) :
    (equilateralGeodesicTriangulation hconn htri).IsDelaunay := by
  rw [GeodesicTriangulation.isDelaunay_def]
  intro d
  rw [GeodesicTriangulation.dartAngle_def, GeodesicTriangulation.dartAngle_def,
    GeodesicTriangulation.dartCornerAngle_def, GeodesicTriangulation.dartCornerAngle_def]
  unfold equilateralGeodesicTriangulation
  dsimp only
  have h1 : vertexScalingAngle (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ : Fin 3 ↦ (0 : ℝ)) 0 =
      Real.pi / 3 := vertexScalingAngle_ones 0
  change vertexScalingAngle (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ : Fin 3 ↦ (0 : ℝ)) 0 +
      vertexScalingAngle (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ : Fin 3 ↦ (0 : ℝ)) 0 ≤ Real.pi
  rw [h1]
  linarith [Real.pi_pos]

/-! ### Part 3: Non-Vacuity and Non-Tautology Witnesses on `[Nontrivial]` Carriers -/

/-- Two-point marked embedding `Fin 2 ↪ ℂ` (`0 ↦ 0`, `1 ↦ 1`). -/
def flatPlaneEmbed : Fin 2 ↪ ℂ :=
  ⟨fun i ↦ (i.val : ℂ), fun _ _ hij ↦ Fin.ext (Nat.cast_injective hij)⟩

@[simp, grind =]
theorem flatPlaneEmbed_apply (i : Fin 2) : flatPlaneEmbed i = (i.val : ℂ) := by rfl

/-- Standard flat Euclidean polyhedral metric on `(ℂ, flatPlaneEmbed)` with empty cone set. -/
def flatPlaneMetric : PolyhedralMetric ℂ flatPlaneEmbed :=
  let pHomeo := TauCeti.emptyConeHomeomorph ℂ
  { chartedSpace := inferInstance
    isManifold := inferInstance
    coneSurface :=
      { coneSet := ∅
        coneAngle := fun _ ↦ 2 * Real.pi
        coneAngle_pos := fun _ ↦ by positivity
        coneAngle_eq_two_pi_of_not_mem := fun _ _ ↦ rfl
        coneAngle_ne_two_pi_of_mem := fun _ h ↦ (Finset.notMem_empty _ h).elim
        flatAtlas := pHomeo.pullbackChartedSpace
        hasGroupoid_flat := by
          have : HasGroupoid ℂ (TauCeti.smulGroupoid TauCeti.EuclideanMotion2D ℂ) :=
            { compatible := fun {e e'} he he' ↦ by
                have he1 : e = OpenPartialHomeomorph.refl ℂ := he
                have he2 : e' = OpenPartialHomeomorph.refl ℂ := he'
                subst he1
                subst he2
                rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans]
                exact (TauCeti.smulGroupoid TauCeti.EuclideanMotion2D ℂ).id_mem }
          exact pHomeo.pullback_hasGroupoid (TauCeti.smulGroupoid TauCeti.EuclideanMotion2D ℂ)
        hasConeChart := fun p ↦ by
          let shiftHomeo : ℂ ≃ₜ ℂ :=
            { toFun := fun z ↦ z - p
              invFun := fun z ↦ z + p
              left_inv := fun z ↦ sub_add_cancel z p
              right_inv := fun z ↦ add_sub_cancel_right z p
              continuous_toFun := continuous_id.sub continuous_const
              continuous_invFun := continuous_id.add continuous_const }
          let shift := shiftHomeo.toOpenPartialHomeomorph
          let U : Set ℂ := shift ⁻¹' Metric.ball (0 : ℂ) 1
          have hopen : IsOpen U := Metric.isOpen_ball.preimage shiftHomeo.continuous
          let e := shift.restr U
          have hshift_max : shift ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 ℂ := by
            have hshift_mem : shift ∈ contDiffGroupoid 1 𝓘(ℂ) := by
              rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
              exact ⟨by simpa [shift, shiftHomeo] using
                  ((contDiff_id (𝕜 := ℂ)).sub (contDiff_const (c := p))).contDiffOn,
                by simpa [shift, shiftHomeo] using
                  ((contDiff_id (𝕜 := ℂ)).add (contDiff_const (c := p))).contDiffOn⟩
            rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
            intro e' he'
            have he1 : e' = OpenPartialHomeomorph.refl ℂ := he'
            subst he1
            exact ⟨by rw [OpenPartialHomeomorph.trans_refl]
                      exact (contDiffGroupoid 1 𝓘(ℂ)).symm hshift_mem,
              by rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans]
                 exact hshift_mem⟩
          have he_max : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 ℂ :=
            restr_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ)) hshift_max hopen
          have hp_src : p ∈ e.source := by
            rw [OpenPartialHomeomorph.restr_source, interior_eq_iff_isOpen.mpr hopen]
            exact ⟨trivial, by simp [U, shift, shiftHomeo]⟩
          have hep : e p = 0 := by simp [e, shift, shiftHomeo]
          have he_tgt : e.target = Metric.ball (0 : ℂ) 1 := by
            ext w
            rw [OpenPartialHomeomorph.restr_target, interior_eq_iff_isOpen.mpr hopen]
            constructor
            · rintro ⟨-, hw⟩
              simpa [U, shift, shiftHomeo] using hw
            · intro hw
              exact ⟨trivial, by simpa [U, shift, shiftHomeo] using hw⟩
          refine ⟨1, e, one_pos, he_max, hp_src, hep, he_tgt,
            fun _ _ hq ↦ (Finset.notMem_empty _ hq).elim, fun x hx ↦ ?_⟩
          have hpb : TauCeti.pullbackChart (∅ : Finset ℂ) e
              (@chartAt ℂ _ _ _ pHomeo.pullbackChartedSpace x) =ᶠ[𝓝 (e x.val)]
              fun w ↦ w + p := by
            filter_upwards [Metric.isOpen_ball.mem_nhds (he_tgt ▸ e.map_source hx)] with w _
            rw [TauCeti.pullbackChart_apply_of_not_mem (Finset.notMem_empty _),
              Homeomorph.pullbackChartedSpace_chartAt]
            simp [pHomeo, e, shift, shiftHomeo]
          have hderiv : ∀ᶠ w in 𝓝 (e x.val),
              HasDerivAt (TauCeti.pullbackChart (∅ : Finset ℂ) e
                (@chartAt ℂ _ _ _ pHomeo.pullbackChartedSpace x)) 1 w := by
            obtain ⟨W, hW_eq, hW_open, hexW⟩ := eventually_nhds_iff.mp hpb
            filter_upwards [hW_open.mem_nhds hexW] with w hw
            exact ((hasDerivAt_id w).add_const p).congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem (hW_open.mem_nhds hw) hW_eq)
          refine ⟨fun hne ↦ ?_, fun heq ↦ ⟨1, one_ne_zero, by simpa [heq, hep] using hderiv⟩⟩
          have hex_ne : e x.val ≠ 0 := fun h0 ↦ hne <| by
            calc x.val = e.symm (e x.val) := (e.left_inv hx).symm
              _ = e.symm (e p) := by rw [h0, hep]
              _ = p := e.left_inv hp_src
          have hmem1 : (e x.val)⁻¹ * e x.val ∈ Complex.slitPlane := by
            rw [inv_mul_cancel₀ hex_ne]
            exact Complex.one_mem_slitPlane
          let logBranch : ℂ → ℂ := fun w ↦ Complex.log ((e x.val)⁻¹ * w) + Complex.log (e x.val)
          refine ⟨1, logBranch, one_ne_zero, ?_⟩
          filter_upwards [(continuousAt_const.mul continuousAt_id).eventually
            (Complex.isOpen_slitPlane.mem_nhds hmem1), hderiv] with w hw hdw
          have hw_slit : (e x.val)⁻¹ * w ∈ Complex.slitPlane := hw
          refine ⟨((Complex.differentiableAt_log hw_slit).comp w
              ((differentiableAt_const _).mul differentiableAt_id)).add (differentiableAt_const _),
            ?_, ?_⟩
          · dsimp only [logBranch]
            rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hw_slit),
              Complex.exp_log hex_ne, mul_comm ((e x.val)⁻¹ * w) (e x.val), ← mul_assoc,
              mul_inv_cancel₀ hex_ne, one_mul]
          · have hzero : (2 * Real.pi / (2 * Real.pi) - 1 : ℝ) = 0 := by
              rw [div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), sub_self]
            simpa only [hzero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] using hdw }
    coneSet_subset_range := fun _ h ↦ (Finset.notMem_empty _ h).elim }

@[simp, grind =]
theorem flatPlaneMetric_coneSet : flatPlaneMetric.coneSet = ∅ := by
  unfold flatPlaneMetric
  rfl

@[simp, grind =]
theorem flatPlaneMetric_flatChartAt_apply (x z : flatPlaneMetric.SmoothLocus) :
    flatPlaneMetric.flatChartAt x z = z.val := by
  rcases x with ⟨xv, hxv⟩
  rcases z with ⟨zv, hzv⟩
  unfold flatPlaneMetric at hxv hzv ⊢
  change @chartAt ℂ _ _ _
    (TauCeti.emptyConeHomeomorph ℂ).pullbackChartedSpace ⟨xv, hxv⟩ ⟨zv, hzv⟩ = zv
  rw [Homeomorph.pullbackChartedSpace_chartAt]
  simp

/-- Non-tautology witness (`[Nontrivial (Fin 2)]`): `flatPlaneMetric` is **not** marked-isometric to
`flatPlaneMetric.scale 2 two_pos` because any marked isometry fixes `0` and `1` while contracting
smooth-locus distances by `1 / 2`. -/
theorem not_isMarkedIsometric_flatPlaneMetric_scale_two :
    ¬ IsMarkedIsometric flatPlaneMetric (flatPlaneMetric.scale 2 two_pos) := by
  rw [isMarkedIsometric_def]
  rintro ⟨φ, hcone, hhom, -, hflat⟩
  have h0 : φ 0 = 0 := hhom.fst_eq_snd ⟨0, by simp [flatPlaneEmbed_apply]⟩
  have h1 : φ 1 = 1 := hhom.fst_eq_snd ⟨1, by simp [flatPlaneEmbed_apply]⟩
  have hnot : ∀ s : ℝ, (s : ℂ) ∉ flatPlaneMetric.coneSet := fun s ↦ by
    rw [flatPlaneMetric_coneSet]
    exact Finset.notMem_empty _
  have hderiv : ∀ t : ℝ,
      ∃ d : ℂ, HasDerivAt (fun s : ℝ ↦ φ (s : ℂ)) d t ∧ ‖d‖ ≤ 1 / 2 := fun t ↦ by
    let x : flatPlaneMetric.SmoothLocus := ⟨(t : ℂ), hnot t⟩
    obtain ⟨m, hev⟩ := hflat x
    have hcont : Continuous (fun s : ℝ ↦
        (⟨(s : ℂ), hnot s⟩ : flatPlaneMetric.SmoothLocus)) :=
      Complex.continuous_ofReal.subtype_mk _
    have hev_s : ∀ᶠ s : ℝ in 𝓝 t, φ (s : ℂ) = ((m.rot : ℂ) / 2) * (s : ℂ) + m.trans / 2 := by
      filter_upwards [hcont.continuousAt.eventually hev] with s hs
      have hs' : (2 : ℂ) * φ (s : ℂ) = (m.rot : ℂ) * (s : ℂ) + m.trans := by
        have hs1 := PolyhedralMetric.flatChartAt_scale_apply flatPlaneMetric 2 two_pos
          (x := φ x.val) (y := φ (s : ℂ)) (by simp) (by simp)
        rw [hs1, TauCeti.EuclideanMotion2D.smul_def, flatPlaneMetric_flatChartAt_apply,
          flatPlaneMetric_flatChartAt_apply] at hs
        simpa using hs
      calc φ (s : ℂ) = ((2 : ℂ) * φ (s : ℂ)) / 2 := by ring
        _ = ((m.rot : ℂ) * (s : ℂ) + m.trans) / 2 := by rw [hs']
        _ = ((m.rot : ℂ) / 2) * (s : ℂ) + m.trans / 2 := by ring
    have hlin : HasDerivAt (fun s : ℝ ↦ ((m.rot : ℂ) / 2) * (s : ℂ) + m.trans / 2)
        ((m.rot : ℂ) / 2) t := by
      have hc := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((m.rot : ℂ) / 2) |>.add_const
        (m.trans / 2)
      simpa using hc
    refine ⟨(m.rot : ℂ) / 2, hlin.congr_of_eventuallyEq hev_s, ?_⟩
    rw [norm_div, Circle.norm_coe, Complex.norm_two]
  choose d hd hnorm using hderiv
  have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ ↦ φ (s : ℂ))
    (f' := d) (C := 1 / 2) (s := Set.Icc 0 1)
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ hnorm t) (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, h1, h0, sub_zero, norm_one, mul_one] at hbound
  linarith

/-- Non-tautology witness (`[Nontrivial tetraRibbonGraph.Vertex]`): there exists a conformal factor
`u` violating `IsAdmissible` on `equilateralGeodesicTriangulation`. -/
theorem exists_not_isAdmissible_tetraGeodesicTriangulation :
    ∃ u : tetraRibbonGraph.Vertex → ℝ,
      ¬ (equilateralGeodesicTriangulation isConnected_tetraRibbonGraph
          isTriangulation_tetraRibbonGraph).IsAdmissible u := by
  classical
  let v₀ := tetraRibbonGraph.vertexOf (0 : Fin 12)
  refine ⟨fun v ↦ if v = v₀ then 0 else 4, fun hadm ↦ ?_⟩
  rw [GeodesicTriangulation.isAdmissible_def] at hadm
  unfold equilateralGeodesicTriangulation at hadm
  dsimp only at hadm
  have hd := hadm (0 : Fin 12)
  rw [isVertexScalingAdmissible_iff, isEuclidTriAdmissible_iff] at hd
  have hv0 : triCornerVert tetraRibbonGraph (0 : Fin 12) 0 = v₀ := rfl
  have hv1 : triCornerVert tetraRibbonGraph (0 : Fin 12) 1 ≠ v₀ := by decide
  have hv2 : triCornerVert tetraRibbonGraph (0 : Fin 12) 2 ≠ v₀ := by decide
  have htri0 := hd.2.2 0
  have hu0 : (if triCornerVert tetraRibbonGraph (0 : Fin 12) 0 = v₀ then (0 : ℝ) else 4) = 0 := by
    simp [hv0]
  have hu1 : (if triCornerVert tetraRibbonGraph (0 : Fin 12) 1 = v₀ then (0 : ℝ) else 4) = 4 := by
    simp [hv1]
  have hu2 : (if triCornerVert tetraRibbonGraph (0 : Fin 12) 2 = v₀ then (0 : ℝ) else 4) = 4 := by
    simp [hv2]
  have hlen := euclidEdgeLen_vertexScaling
    (l := (fun _ : tetraRibbonGraph.Edge ↦ (1 : ℝ)) ∘ triOppEdge tetraRibbonGraph (0 : Fin 12))
    (fun _ ↦ zero_le_one)
    ((fun v ↦ if v = v₀ then (0 : ℝ) else 4) ∘ Equiv.refl _ ∘
      triCornerVert tetraRibbonGraph (0 : Fin 12))
  simp only [hlen, Function.comp_apply, Equiv.refl_apply, one_mul] at htri0
  change Real.exp (((if triCornerVert tetraRibbonGraph (0 : Fin 12) 1 = v₀ then (0 : ℝ) else 4) +
      (if triCornerVert tetraRibbonGraph (0 : Fin 12) 2 = v₀ then (0 : ℝ) else 4)) / 2) <
    Real.exp (((if triCornerVert tetraRibbonGraph (0 : Fin 12) 2 = v₀ then (0 : ℝ) else 4) +
      (if triCornerVert tetraRibbonGraph (0 : Fin 12) 0 = v₀ then (0 : ℝ) else 4)) / 2) +
    Real.exp (((if triCornerVert tetraRibbonGraph (0 : Fin 12) 0 = v₀ then (0 : ℝ) else 4) +
      (if triCornerVert tetraRibbonGraph (0 : Fin 12) 1 = v₀ then (0 : ℝ) else 4)) / 2) at htri0
  rw [hu0, hu1, hu2] at htri0
  norm_num at htri0
  have hexp2 : (2 : ℝ) < Real.exp 2 := by
    linarith [Real.add_one_lt_exp (two_ne_zero : (2 : ℝ) ≠ 0)]
  have hexp4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos 2]

end

end DiscreteConformal

section

noncomputable section

open DiscreteConformal

namespace PaperLib.DiscreteConformal

/-- Canonical equilateral geodesic triangulations realize every open face with positive orientation
(`conj = false`). -/
theorem isFaceOrientationPreserving_equilateralGeodesicTriangulation
    {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected) (htri : G.IsTriangulation) :
    IsFaceOrientationPreserving (equilateralGeodesicTriangulation hconn htri) :=
  openFaceFlatRealization_equilateral hconn htri

end PaperLib.DiscreteConformal

end

end
