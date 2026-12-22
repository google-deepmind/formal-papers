module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Embedded Segment Graphs, Endpoint Bounds, and Metric Chain Shortcutting

Domain-agnostic theory of embedded segment graphs (`EuclideanGeometry.SegmentGraph`), affine edge
parameterization (`edgePoint`, `edgeSegment`), metric edge and total lengths (`edgeLength`,
`totalLength`), endpoint distance bounds (`endpointDistMax`, `endpointDistMin`), convex-hull
diameter estimates (`dist_mem_convexHull_le_sup`, `diam_convexHull_finset_eq_sup`), polygonal
chain and closed tour shortcutting (`chainLength`, `tourLength`), and planar sharpness and
crossing-segment witnesses in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `EuclideanGeometry.SegmentGraph`, `SegmentGraph.startPt`, `SegmentGraph.endPt`,
  `SegmentGraph.reverse`, `SegmentGraph.map`, `SegmentGraph.edgePoint`,
  `SegmentGraph.edgeSegment`, `SegmentGraph.edgeLength`, `SegmentGraph.totalLength`.
* `SegmentGraph.edgePoint_zero`, `SegmentGraph.edgePoint_one`,
  `SegmentGraph.edgePoint_mem_segment_of_mem_Icc`, `SegmentGraph.dist_edgePoint_edgePoint_eq`,
  `SegmentGraph.dist_edgePoint_le_edgeLength`, `SegmentGraph.diam_edgeSegment`.
* `EuclideanGeometry.endpointDistMax`, `EuclideanGeometry.endpointDistMin`,
  `EuclideanGeometry.dist_mem_segment_le_endpointDistMax`,
  `SegmentGraph.dist_edgePoint_le_endpointDistMax`, `EuclideanGeometry.dist_mem_convexHull_le_sup`,
  `EuclideanGeometry.diam_convexHull_finset_eq_sup`, `SegmentGraph.dist_edgePoint_le_sup_vertex`.
* `EuclideanGeometry.chainLength`, `EuclideanGeometry.chainLength_collapse`,
  `EuclideanGeometry.chainLength_le_of_sublist`, `EuclideanGeometry.tourLength`,
  `EuclideanGeometry.tourLength_collapse`, `EuclideanGeometry.tourLength_le_of_sublist`,
  `EuclideanGeometry.two_mul_dist_le_tourLength`.
* `EuclideanGeometry.unitSquareCycleGraph`, `EuclideanGeometry.totalLength_unitSquareCycleGraph`,
  `EuclideanGeometry.dist_unitSquareCycleGraph_opp_eq_endpointDistMax`,
  `EuclideanGeometry.tourLength_unitSquare_shortcut_lt`, `EuclideanGeometry.crossingSegmentGraph`,
  `EuclideanGeometry.totalLength_crossingSegmentGraph`,
  `EuclideanGeometry.not_endpointDistMin_le_dist_of_crossing`,
  `EuclideanGeometry.not_endpointDistMin_le_dist_segments_crossing`.

## References

* Lavinia Amorosi, Justo Puerto, Carlos Valverde, *Coordinating drones with mothership vehicles:
  The mothership and multiple drones routing problem with Graphs*, arXiv:2109.01447 (2021)
  (source licensed under CC0 1.0).
-/

@[expose] public section

namespace EuclideanGeometry

/-! ### Embedded segment graphs and endpoint operations -/

section Core
variable {V EId E E' E'' : Type*}

/-- An embedded segment graph with vertices indexed by `V`, edges indexed by `EId`, vertex
positions `pos : V → E`, and edge endpoints `src, dst : EId → V`. -/
@[ext]
structure SegmentGraph (V EId E : Type*) where
  /-- Ambient position of each vertex in `E`. -/
  pos : V → E
  /-- Source vertex index of each edge. -/
  src : EId → V
  /-- Target vertex index of each edge. -/
  dst : EId → V

namespace SegmentGraph

/-- The ambient start endpoint `G.pos (G.src e)` of edge `e`. -/
def startPt (G : SegmentGraph V EId E) (e : EId) : E := G.pos (G.src e)

/-- Definitional unfolding of `SegmentGraph.startPt`. -/
theorem startPt_def (G : SegmentGraph V EId E) (e : EId) :
    G.startPt e = G.pos (G.src e) := rfl

@[simp, grind =] theorem startPt_mk (pos : V → E) (src dst : EId → V) (e : EId) :
    (⟨pos, src, dst⟩ : SegmentGraph V EId E).startPt e = pos (src e) := rfl

/-- The ambient target endpoint `G.pos (G.dst e)` of edge `e`. -/
def endPt (G : SegmentGraph V EId E) (e : EId) : E := G.pos (G.dst e)

/-- Definitional unfolding of `SegmentGraph.endPt`. -/
theorem endPt_def (G : SegmentGraph V EId E) (e : EId) :
    G.endPt e = G.pos (G.dst e) := rfl

@[simp, grind =] theorem endPt_mk (pos : V → E) (src dst : EId → V) (e : EId) :
    (⟨pos, src, dst⟩ : SegmentGraph V EId E).endPt e = pos (dst e) := rfl

/-- Reversing the orientation of every edge in `G` by swapping `src` and `dst`. -/
def reverse (G : SegmentGraph V EId E) : SegmentGraph V EId E := ⟨G.pos, G.dst, G.src⟩

/-- Definitional unfolding of `SegmentGraph.reverse`. -/
theorem reverse_def (G : SegmentGraph V EId E) : G.reverse = ⟨G.pos, G.dst, G.src⟩ := rfl

@[simp, grind =] theorem reverse_pos (G : SegmentGraph V EId E) : G.reverse.pos = G.pos := rfl

@[simp, grind =] theorem reverse_src (G : SegmentGraph V EId E) : G.reverse.src = G.dst := rfl

@[simp, grind =] theorem reverse_dst (G : SegmentGraph V EId E) : G.reverse.dst = G.src := rfl

@[simp, grind =] theorem startPt_reverse (G : SegmentGraph V EId E) (e : EId) :
    G.reverse.startPt e = G.endPt e := rfl

@[simp, grind =] theorem endPt_reverse (G : SegmentGraph V EId E) (e : EId) :
    G.reverse.endPt e = G.startPt e := rfl

@[simp, grind =] theorem reverse_reverse (G : SegmentGraph V EId E) : G.reverse.reverse = G := rfl

/-- Mapping the vertex positions of a segment graph along `f : E → E'`. -/
def map (f : E → E') (G : SegmentGraph V EId E) : SegmentGraph V EId E' :=
  ⟨f ∘ G.pos, G.src, G.dst⟩

/-- Definitional unfolding of `SegmentGraph.map`. -/
theorem map_def (f : E → E') (G : SegmentGraph V EId E) :
    G.map f = ⟨f ∘ G.pos, G.src, G.dst⟩ := rfl

@[simp, grind =] theorem map_pos (f : E → E') (G : SegmentGraph V EId E) :
    (G.map f).pos = f ∘ G.pos := rfl

@[simp, grind =] theorem map_src (f : E → E') (G : SegmentGraph V EId E) :
    (G.map f).src = G.src := rfl

@[simp, grind =] theorem map_dst (f : E → E') (G : SegmentGraph V EId E) :
    (G.map f).dst = G.dst := rfl

@[simp, grind =] theorem startPt_map (f : E → E') (G : SegmentGraph V EId E) (e : EId) :
    (G.map f).startPt e = f (G.startPt e) := rfl

@[simp, grind =] theorem endPt_map (f : E → E') (G : SegmentGraph V EId E) (e : EId) :
    (G.map f).endPt e = f (G.endPt e) := rfl

@[simp, grind =] theorem map_id (G : SegmentGraph V EId E) : G.map id = G := rfl

/-- Mapping a segment graph by `g ∘ f` agrees with successive mapping by `f` then `g`. -/
theorem map_comp (g : E' → E'') (f : E → E') (G : SegmentGraph V EId E) :
    G.map (g ∘ f) = (G.map f).map g := rfl

end SegmentGraph
end Core

/-! ### Affine edge parameterization and segments -/

namespace SegmentGraph

section RealModule
variable {V EId E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Affine parameterization `t ↦ AffineMap.lineMap (G.startPt e) (G.endPt e) t` along `e`. -/
def edgePoint (G : SegmentGraph V EId E) (e : EId) (t : ℝ) : E :=
  AffineMap.lineMap (G.startPt e) (G.endPt e) t

/-- Definitional unfolding of `SegmentGraph.edgePoint`. -/
theorem edgePoint_def (G : SegmentGraph V EId E) (e : EId) (t : ℝ) :
    G.edgePoint e t = AffineMap.lineMap (G.startPt e) (G.endPt e) t := rfl

/-- Explicit convex-combination formula `(1 - t) • G.startPt e + t • G.endPt e`. -/
theorem edgePoint_apply (G : SegmentGraph V EId E) (e : EId) (t : ℝ) :
    G.edgePoint e t = (1 - t) • G.startPt e + t • G.endPt e :=
  AffineMap.lineMap_apply_module (G.startPt e) (G.endPt e) t

@[simp, grind =] theorem edgePoint_zero (G : SegmentGraph V EId E) (e : EId) :
    G.edgePoint e 0 = G.startPt e := AffineMap.lineMap_apply_zero (G.startPt e) (G.endPt e)

@[simp, grind =] theorem edgePoint_one (G : SegmentGraph V EId E) (e : EId) :
    G.edgePoint e 1 = G.endPt e := AffineMap.lineMap_apply_one (G.startPt e) (G.endPt e)

@[simp, grind =] theorem edgePoint_reverse (G : SegmentGraph V EId E) (e : EId) (t : ℝ) :
    G.reverse.edgePoint e t = G.edgePoint e (1 - t) := by
  rw [edgePoint_def, startPt_reverse, endPt_reverse, ← AffineMap.lineMap_apply_one_sub,
    edgePoint_def]

/-- The closed line segment in `E` spanned by edge `e` of `G`. -/
def edgeSegment (G : SegmentGraph V EId E) (e : EId) : Set E :=
  segment ℝ (G.startPt e) (G.endPt e)

/-- Definitional unfolding of `SegmentGraph.edgeSegment`. -/
theorem edgeSegment_def (G : SegmentGraph V EId E) (e : EId) :
    G.edgeSegment e = segment ℝ (G.startPt e) (G.endPt e) := rfl

@[simp, grind =] theorem mem_edgeSegment_iff (G : SegmentGraph V EId E) (e : EId) {x : E} :
    x ∈ G.edgeSegment e ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, G.edgePoint e t = x := by
  rw [edgeSegment_def, segment_eq_image_lineMap, Set.mem_image]
  rfl

@[simp, grind =] theorem edgeSegment_reverse (G : SegmentGraph V EId E) (e : EId) :
    G.reverse.edgeSegment e = G.edgeSegment e := by
  rw [edgeSegment_def, startPt_reverse, endPt_reverse, segment_symm, ← edgeSegment_def]

/-- Any point `G.edgePoint e t` with `t ∈ [0, 1]` lies in `segment ℝ (G.startPt e) (G.endPt e)`. -/
theorem edgePoint_mem_segment_of_mem_Icc (G : SegmentGraph V EId E) (e : EId) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    G.edgePoint e t ∈ segment ℝ (G.startPt e) (G.endPt e) :=
  lineMap_mem_segment ℝ (G.startPt e) (G.endPt e) ht

/-- Any point `G.edgePoint e t` with `t ∈ [0, 1]` lies in `G.edgeSegment e`. -/
theorem edgePoint_mem_edgeSegment (G : SegmentGraph V EId E) (e : EId) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : G.edgePoint e t ∈ G.edgeSegment e :=
  G.edgePoint_mem_segment_of_mem_Icc e ht

end RealModule

section RealModuleMap
variable {V EId E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
@[simp, grind =] theorem edgePoint_map (f : E →ᵃ[ℝ] E') (G : SegmentGraph V EId E) (e : EId)
    (t : ℝ) : (G.map f).edgePoint e t = f (G.edgePoint e t) := by
  rw [edgePoint_def, startPt_map, endPt_map, ← f.apply_lineMap, ← edgePoint_def]

@[simp, grind =] theorem edgeSegment_map (f : E →ᵃ[ℝ] E') (G : SegmentGraph V EId E) (e : EId) :
    (G.map f).edgeSegment e = f '' G.edgeSegment e := by
  rw [edgeSegment_def, startPt_map, endPt_map, ← image_segment, ← edgeSegment_def]
end RealModuleMap

/-! ### Metric edge lengths, total length, and linear distance scaling -/

section Metric
variable {V EId E : Type*} [PseudoMetricSpace E]
/-- The metric length `dist (G.startPt e) (G.endPt e)` of edge `e` in a segment graph. -/
def edgeLength (G : SegmentGraph V EId E) (e : EId) : ℝ := dist (G.startPt e) (G.endPt e)

/-- Definitional unfolding of `SegmentGraph.edgeLength`. -/
theorem edgeLength_def (G : SegmentGraph V EId E) (e : EId) :
    G.edgeLength e = dist (G.startPt e) (G.endPt e) := rfl

/-- Every edge length is nonnegative. -/
theorem edgeLength_nonneg (G : SegmentGraph V EId E) (e : EId) : 0 ≤ G.edgeLength e := dist_nonneg

@[simp, grind =] theorem edgeLength_reverse (G : SegmentGraph V EId E) (e : EId) :
    G.reverse.edgeLength e = G.edgeLength e := by
  rw [edgeLength_def, startPt_reverse, endPt_reverse, dist_comm, ← edgeLength_def]

@[simp, grind =] theorem edgeLength_map_isometry {E' : Type*} [PseudoMetricSpace E'] {f : E → E'}
    (hf : Isometry f) (G : SegmentGraph V EId E) (e : EId) :
    (G.map f).edgeLength e = G.edgeLength e := by
  rw [edgeLength_def, startPt_map, endPt_map, hf.dist_eq, ← edgeLength_def]

/-- Total edge length `∑ e : EId, G.edgeLength e` of a finite-edge segment graph. -/
def totalLength [Fintype EId] (G : SegmentGraph V EId E) : ℝ := ∑ e : EId, G.edgeLength e

/-- Definitional unfolding of `SegmentGraph.totalLength`. -/
theorem totalLength_def [Fintype EId] (G : SegmentGraph V EId E) :
    G.totalLength = ∑ e : EId, G.edgeLength e := rfl

/-- Total edge length of any finite-edge segment graph is nonnegative. -/
theorem totalLength_nonneg [Fintype EId] (G : SegmentGraph V EId E) : 0 ≤ G.totalLength :=
  Finset.sum_nonneg fun e _ ↦ G.edgeLength_nonneg e

@[simp, grind =] theorem totalLength_empty [Fintype EId] [IsEmpty EId]
    (G : SegmentGraph V EId E) : G.totalLength = 0 := by simp [totalLength_def]

@[simp, grind =] theorem totalLength_reverse [Fintype EId] (G : SegmentGraph V EId E) :
    G.reverse.totalLength = G.totalLength := by simp only [totalLength_def, edgeLength_reverse]

@[simp, grind =] theorem totalLength_map_isometry {E' : Type*} [PseudoMetricSpace E'] [Fintype EId]
    {f : E → E'} (hf : Isometry f) (G : SegmentGraph V EId E) :
    (G.map f).totalLength = G.totalLength := by
  simp only [totalLength_def, edgeLength_map_isometry hf]
end Metric

section MetricSpace
variable {V EId E : Type*} [MetricSpace E]
@[simp, grind =] theorem edgeLength_eq_zero_iff (G : SegmentGraph V EId E) (e : EId) :
    G.edgeLength e = 0 ↔ G.startPt e = G.endPt e := dist_eq_zero

/-- In a metric space, an edge has strictly positive length iff its endpoints are distinct. -/
theorem edgeLength_pos_iff (G : SegmentGraph V EId E) (e : EId) :
    0 < G.edgeLength e ↔ G.startPt e ≠ G.endPt e := dist_pos
end MetricSpace

section NormedParam
variable {V EId E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
/-- Distance between two parameterized points on edge `e` equals `|ρ - lam| * G.edgeLength e`. -/
theorem dist_edgePoint_edgePoint_eq (G : SegmentGraph V EId E) (e : EId) (ρ lam : ℝ) :
    dist (G.edgePoint e ρ) (G.edgePoint e lam) = |ρ - lam| * G.edgeLength e := by
  rw [edgePoint_def, edgePoint_def, dist_lineMap_lineMap, Real.dist_eq, edgeLength_def]

/-- For `ρ, lam ∈ [0, 1]`, `dist (G.edgePoint e ρ) (G.edgePoint e lam) ≤ G.edgeLength e`. -/
theorem dist_edgePoint_le_edgeLength (G : SegmentGraph V EId E) (e : EId) {ρ lam : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    dist (G.edgePoint e ρ) (G.edgePoint e lam) ≤ G.edgeLength e := by
  rw [dist_edgePoint_edgePoint_eq]
  refine mul_le_of_le_one_left (G.edgeLength_nonneg e) ?_
  rw [abs_sub_le_iff]
  constructor <;> linarith [hρ.1, hρ.2, hlam.1, hlam.2]

/-- Splitting an edge at `t ∈ [0, 1]` partitions its metric length additively. -/
theorem dist_startPt_edgePoint_add_dist_edgePoint_endPt (G : SegmentGraph V EId E) (e : EId)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (G.startPt e) (G.edgePoint e t) + dist (G.edgePoint e t) (G.endPt e) =
      G.edgeLength e := by
  have h1 : dist (G.startPt e) (G.edgePoint e t) = t * G.edgeLength e := by
    simpa [abs_of_nonneg ht.1] using G.dist_edgePoint_edgePoint_eq e 0 t
  have h2 : dist (G.edgePoint e t) (G.endPt e) = (1 - t) * G.edgeLength e := by
    have heq := G.dist_edgePoint_edgePoint_eq e t 1
    rw [edgePoint_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at heq
    exact heq
  rw [h1, h2]
  ring

@[simp, grind =] theorem diam_edgeSegment (G : SegmentGraph V EId E) (e : EId) :
    Metric.diam (G.edgeSegment e) = G.edgeLength e := by
  rw [edgeSegment_def, ← convexHull_pair, convexHull_diam, Metric.diam_pair, edgeLength_def]
end NormedParam
end SegmentGraph

/-! ### Endpoint distance bounds and convex-hull diameter estimates -/

section EndpointDistances
variable {E : Type*} [PseudoMetricSpace E]
/-- Maximum pairwise distance between `(B₁, C₁)` and `(B₂, C₂)`. -/
def endpointDistMax (B₁ C₁ B₂ C₂ : E) : ℝ :=
  max (max (dist B₁ C₂) (dist B₁ B₂)) (max (dist C₁ B₂) (dist C₁ C₂))

/-- Definitional unfolding of `EuclideanGeometry.endpointDistMax`. -/
theorem endpointDistMax_def (B₁ C₁ B₂ C₂ : E) :
    endpointDistMax B₁ C₁ B₂ C₂ =
      max (max (dist B₁ C₂) (dist B₁ B₂)) (max (dist C₁ B₂) (dist C₁ C₂)) := rfl

@[simp, grind =] theorem endpointDistMax_le_iff (B₁ C₁ B₂ C₂ : E) (r : ℝ) :
    endpointDistMax B₁ C₁ B₂ C₂ ≤ r ↔
      dist B₁ C₂ ≤ r ∧ dist B₁ B₂ ≤ r ∧ dist C₁ B₂ ≤ r ∧ dist C₁ C₂ ≤ r := by
  simp only [endpointDistMax_def, max_le_iff, and_assoc]

@[simp, grind =] theorem endpointDistMax_same (x y : E) :
    endpointDistMax x x y y = dist x y := by simp only [endpointDistMax_def, max_self]

@[simp, grind =] theorem endpointDistMax_self (x y : E) :
    endpointDistMax x y x y = dist x y := by
  simp only [endpointDistMax_def, dist_self, dist_comm y x, max_eq_left dist_nonneg, max_self]

/-- Symmetry of `EuclideanGeometry.endpointDistMax` when swapping the two endpoint pairs. -/
theorem endpointDistMax_comm (B₁ C₁ B₂ C₂ : E) :
    endpointDistMax B₁ C₁ B₂ C₂ = endpointDistMax B₂ C₂ B₁ C₁ := by
  rw [endpointDistMax_def, endpointDistMax_def, dist_comm B₁ C₂, dist_comm B₁ B₂,
    dist_comm C₁ B₂, dist_comm C₁ C₂]
  ac_rfl

/-- `EuclideanGeometry.endpointDistMax` is always nonnegative. -/
theorem endpointDistMax_nonneg (B₁ C₁ B₂ C₂ : E) : 0 ≤ endpointDistMax B₁ C₁ B₂ C₂ :=
  le_max_of_le_left (le_max_of_le_left dist_nonneg)

/-- Minimum pairwise distance between `(B₁, C₁)` and `(B₂, C₂)`. -/
def endpointDistMin (B₁ C₁ B₂ C₂ : E) : ℝ :=
  min (min (dist B₁ C₂) (dist B₁ B₂)) (min (dist C₁ B₂) (dist C₁ C₂))

/-- Definitional unfolding of `EuclideanGeometry.endpointDistMin`. -/
theorem endpointDistMin_def (B₁ C₁ B₂ C₂ : E) :
    endpointDistMin B₁ C₁ B₂ C₂ =
      min (min (dist B₁ C₂) (dist B₁ B₂)) (min (dist C₁ B₂) (dist C₁ C₂)) := rfl

@[simp, grind =] theorem le_endpointDistMin_iff (r : ℝ) (B₁ C₁ B₂ C₂ : E) :
    r ≤ endpointDistMin B₁ C₁ B₂ C₂ ↔
      r ≤ dist B₁ C₂ ∧ r ≤ dist B₁ B₂ ∧ r ≤ dist C₁ B₂ ∧ r ≤ dist C₁ C₂ := by
  simp only [endpointDistMin_def, le_min_iff, and_assoc]

@[simp, grind =] theorem endpointDistMin_same (x y : E) :
    endpointDistMin x x y y = dist x y := by simp only [endpointDistMin_def, min_self]

@[simp, grind =] theorem endpointDistMin_self (x y : E) :
    endpointDistMin x y x y = 0 := by
  simp only [endpointDistMin_def, dist_self, dist_comm y x, min_eq_right dist_nonneg, min_self]

/-- `EuclideanGeometry.endpointDistMin` is always nonnegative. -/
theorem endpointDistMin_nonneg (B₁ C₁ B₂ C₂ : E) : 0 ≤ endpointDistMin B₁ C₁ B₂ C₂ := by
  simp only [le_endpointDistMin_iff]
  exact ⟨dist_nonneg, dist_nonneg, dist_nonneg, dist_nonneg⟩

/-- Endpoint-minimum distance never exceeds endpoint-maximum distance. -/
theorem endpointDistMin_le_endpointDistMax (B₁ C₁ B₂ C₂ : E) :
    endpointDistMin B₁ C₁ B₂ C₂ ≤ endpointDistMax B₁ C₁ B₂ C₂ :=
  (min_le_left _ _).trans ((min_le_right _ _).trans (le_max_of_le_left (le_max_right _ _)))
end EndpointDistances

section ConvexHullBounds
variable {V EId E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Distance between two points on two segments is bounded by the maximum pairwise distance
between their four endpoints. -/
theorem dist_mem_segment_le_endpointDistMax {B₁ C₁ B₂ C₂ x y : E}
    (hx : x ∈ segment ℝ B₁ C₁) (hy : y ∈ segment ℝ B₂ C₂) :
    dist x y ≤ endpointDistMax B₁ C₁ B₂ C₂ := by
  rw [← convexHull_pair] at hx hy
  obtain ⟨a, ha, b, hb, hab⟩ := convexHull_exists_dist_ge2 hx hy
  rw [endpointDistMax_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hab.trans (le_max_of_le_left (le_max_right _ _))
  · exact hab.trans (le_max_of_le_left (le_max_left _ _))
  · exact hab.trans (le_max_of_le_right (le_max_left _ _))
  · exact hab.trans (le_max_of_le_right (le_max_right _ _))

/-- Distance between parameterized points on two edges of a `SegmentGraph` (for parameters in
`[0, 1]`) is bounded by `endpointDistMax` of their endpoints. -/
theorem SegmentGraph.dist_edgePoint_le_endpointDistMax (G : SegmentGraph V EId E) (e₁ e₂ : EId)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    dist (G.edgePoint e₁ t₁) (G.edgePoint e₂ t₂) ≤
      endpointDistMax (G.startPt e₁) (G.endPt e₁) (G.startPt e₂) (G.endPt e₂) :=
  dist_mem_segment_le_endpointDistMax
    (G.edgePoint_mem_segment_of_mem_Icc e₁ ht₁) (G.edgePoint_mem_segment_of_mem_Icc e₂ ht₂)

/-- For a finite nonempty vertex finset `S : Finset E`, any `x, y ∈ convexHull ℝ (S : Set E)`
satisfy `dist x y ≤ S.sup' hS (fun a ↦ S.sup' hS (fun b ↦ dist a b))`. -/
theorem dist_mem_convexHull_le_sup {S : Finset E} (hS : S.Nonempty) {x y : E}
    (hx : x ∈ convexHull ℝ (S : Set E)) (hy : y ∈ convexHull ℝ (S : Set E)) :
    dist x y ≤ S.sup' hS (fun a ↦ S.sup' hS (fun b ↦ dist a b)) := by
  obtain ⟨a, ha, b, hb, hab⟩ := convexHull_exists_dist_ge2 hx hy
  exact hab.trans ((Finset.le_sup' (fun b ↦ dist a b) hb).trans
    (Finset.le_sup' (fun a ↦ S.sup' hS (fun b ↦ dist a b)) ha))

/-- The metric diameter of `convexHull ℝ (S : Set E)` for a nonempty finite set `S` equals the
supremum of pairwise distances in `S`. -/
theorem diam_convexHull_finset_eq_sup {S : Finset E} (hS : S.Nonempty) :
    Metric.diam (convexHull ℝ (S : Set E)) =
      S.sup' hS (fun a ↦ S.sup' hS (fun b ↦ dist a b)) := by
  rw [convexHull_diam]
  refine le_antisymm ?_ ?_
  · have ⟨a₀, ha₀⟩ := hS
    have hnonneg : 0 ≤ S.sup' hS (fun a ↦ S.sup' hS (fun b ↦ dist a b)) :=
      (dist_nonneg (x := a₀) (y := a₀)).trans
        ((Finset.le_sup' (fun b ↦ dist a₀ b) ha₀).trans
          (Finset.le_sup' (fun a ↦ S.sup' hS (fun b ↦ dist a b)) ha₀))
    refine Metric.diam_le_of_forall_dist_le hnonneg fun a ha b hb ↦ ?_
    exact (Finset.le_sup' (fun b ↦ dist a b) hb).trans
      (Finset.le_sup' (fun a ↦ S.sup' hS (fun b ↦ dist a b)) ha)
  · refine Finset.sup'_le hS _ fun a ha ↦ Finset.sup'_le hS _ fun b hb ↦ ?_
    exact Metric.dist_le_diam_of_mem S.finite_toSet.isBounded ha hb

/-- For a nonempty finite vertex subset `S : Finset V` containing the endpoints of edges `e₁, e₂`,
any two points `G.edgePoint e₁ t₁` and `G.edgePoint e₂ t₂` (`t₁, t₂ ∈ [0, 1]`) are separated by
at most the maximum pairwise vertex distance in `S`. -/
theorem SegmentGraph.dist_edgePoint_le_sup_vertex (G : SegmentGraph V EId E) {S : Finset V}
    (hS : S.Nonempty) {e₁ e₂ : EId} (hs₁ : G.src e₁ ∈ S) (hd₁ : G.dst e₁ ∈ S)
    (hs₂ : G.src e₂ ∈ S) (hd₂ : G.dst e₂ ∈ S)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    dist (G.edgePoint e₁ t₁) (G.edgePoint e₂ t₂) ≤
      S.sup' hS (fun u ↦ S.sup' hS (fun v ↦ dist (G.pos u) (G.pos v))) := by
  have hx : G.edgePoint e₁ t₁ ∈ convexHull ℝ (G.pos '' (S : Set V)) :=
    segment_subset_convexHull (Set.mem_image_of_mem G.pos hs₁)
      (Set.mem_image_of_mem G.pos hd₁) (G.edgePoint_mem_segment_of_mem_Icc e₁ ht₁)
  have hy : G.edgePoint e₂ t₂ ∈ convexHull ℝ (G.pos '' (S : Set V)) :=
    segment_subset_convexHull (Set.mem_image_of_mem G.pos hs₂)
      (Set.mem_image_of_mem G.pos hd₂) (G.edgePoint_mem_segment_of_mem_Icc e₂ ht₂)
  obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩ := convexHull_exists_dist_ge2 hx hy
  exact huv.trans ((Finset.le_sup' (fun v ↦ dist (G.pos u) (G.pos v)) hv).trans
    (Finset.le_sup' (fun u ↦ S.sup' hS (fun v ↦ dist (G.pos u) (G.pos v))) hu))

end ConvexHullBounds

/-! ### Polygonal chain and closed tour shortcutting -/

section ChainShortcutting
variable {E : Type*} [PseudoMetricSpace E]

/-- Total metric length of an open polygonal chain, summing consecutive distances. -/
def chainLength : List E → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => dist x y + chainLength (y :: xs)

/-- Definitional unfolding of `EuclideanGeometry.chainLength`. -/
theorem chainLength_def (xs : List E) :
    chainLength xs = match xs with
      | [] => 0 | [_] => 0 | x :: y :: rest => dist x y + chainLength (y :: rest) := by
  cases xs with | nil => rfl | cons x rest => cases rest <;> rfl

@[simp, grind =] theorem chainLength_nil : chainLength ([] : List E) = 0 := rfl

@[simp, grind =] theorem chainLength_singleton (x : E) : chainLength [x] = 0 := rfl

@[simp, grind =] theorem chainLength_cons_cons (x y : E) (xs : List E) :
    chainLength (x :: y :: xs) = dist x y + chainLength (y :: xs) := rfl

/-- Open polygonal chain length is always nonnegative. -/
theorem chainLength_nonneg (xs : List E) : 0 ≤ chainLength xs := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases rest with | nil => simp | cons y ys => exact add_nonneg dist_nonneg ih

private theorem chainLength_append_singleton_le (x : E) (as : List E) (a b : E) :
    chainLength (x :: as ++ [b]) ≤ chainLength (x :: as ++ [a]) + dist a b := by
  induction as generalizing x with
  | nil => simpa using dist_triangle x a b
  | cons c cs ih =>
    simp only [List.cons_append, chainLength_cons_cons, add_assoc]
    exact add_le_add_right (ih c) (dist x c)

private theorem chainLength_append_pair_right (l : List E) (a b : E) :
    chainLength (l ++ [a, b]) = chainLength (l ++ [a]) + dist a b := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    cases cs with
    | nil => simp [add_comm]
    | cons d ds =>
      simp only [List.cons_append, chainLength_cons_cons] at ih ⊢
      rw [ih, add_assoc]

/-- Concatenating two nonempty open polygonal chains at a shared junction `y` adds lengths. -/
theorem chainLength_append_cons (x : E) (xs : List E) (y : E) (ys : List E) :
    chainLength (x :: (xs ++ y :: ys)) =
      chainLength (x :: (xs ++ [y])) + chainLength (y :: ys) := by
  induction xs generalizing x with
  | nil => simp
  | cons z zs ih =>
    simp only [List.cons_append, chainLength_cons_cons] at ih ⊢
    rw [ih z, add_assoc]

@[simp, grind =] theorem chainLength_reverse (xs : List E) :
    chainLength xs.reverse = chainLength xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        chainLength_append_pair_right, ← List.reverse_cons, ih, dist_comm,
        chainLength_cons_cons, add_comm]

/-- Collapsing an intermediate point `y` in an open polygonal chain never increases length. -/
theorem chainLength_collapse (xs₁ : List E) (y : E) (xs₂ : List E) :
    chainLength (xs₁ ++ xs₂) ≤ chainLength (xs₁ ++ y :: xs₂) := by
  induction xs₁ with
  | nil =>
    cases xs₂ with
    | nil => simp
    | cons z zs =>
      simp only [List.nil_append, chainLength_cons_cons]
      exact le_add_of_nonneg_left dist_nonneg
  | cons a as ih =>
    cases as with
    | nil =>
      cases xs₂ with
      | nil => simp [dist_nonneg]
      | cons b bs =>
        simp only [List.singleton_append, chainLength_cons_cons, ← add_assoc]
        exact add_le_add_left (dist_triangle a y b) _
    | cons b bs =>
      simp only [List.cons_append, chainLength_cons_cons]
      exact add_le_add_right ih (dist a b)

private theorem chainLength_append_le_of_sublist (xs₁ : List E) {l₁ l₂ : List E}
    (h : List.Sublist l₁ l₂) :
    chainLength (xs₁ ++ l₁) ≤ chainLength (xs₁ ++ l₂) := by
  induction h generalizing xs₁ with
  | slnil => exact le_rfl
  | cons a _ ih => exact (ih xs₁).trans (chainLength_collapse xs₁ a _)
  | cons_cons a _ ih =>
    simpa only [List.append_assoc, List.singleton_append] using ih (xs₁ ++ [a])

/-- Extracting a sublist never increases open polygonal chain length. -/
theorem chainLength_le_of_sublist {l₁ l₂ : List E} (h : List.Sublist l₁ l₂) :
    chainLength l₁ ≤ chainLength l₂ := chainLength_append_le_of_sublist [] h

/-- Distance between endpoints of an open polygonal chain is at most the total chain length. -/
theorem dist_le_chainLength (a : E) (xs : List E) (b : E) :
    dist a b ≤ chainLength (a :: xs ++ [b]) := by
  have hsub : List.Sublist [a, b] (a :: xs ++ [b]) :=
    List.Sublist.cons_cons a ((List.nil_sublist xs).append (List.Sublist.refl [b]))
  simpa using chainLength_le_of_sublist hsub

/-- Total metric length of a closed tour visiting the points of `xs` in cyclic order. -/
def tourLength : List E → ℝ
  | [] => 0
  | x :: xs => chainLength (x :: xs ++ [x])

/-- Definitional unfolding of `EuclideanGeometry.tourLength`. -/
theorem tourLength_def (xs : List E) :
    tourLength xs = match xs with | [] => 0 | x :: rest => chainLength (x :: rest ++ [x]) := by
  cases xs <;> rfl

@[simp, grind =] theorem tourLength_nil : tourLength ([] : List E) = 0 := rfl

@[simp, grind =] theorem tourLength_singleton (x : E) : tourLength [x] = 0 := by
  simp [tourLength_def]

@[simp, grind =] theorem tourLength_cons_cons (x y : E) (xs : List E) :
    tourLength (x :: y :: xs) = dist x y + chainLength (y :: xs ++ [x]) := rfl

/-- Closed tour length of a two-point list `[x, y]` equals `2 * dist x y`. -/
theorem tourLength_pair (x y : E) : tourLength [x, y] = 2 * dist x y := by
  simp [dist_comm, two_mul]

/-- Closed tour length is always nonnegative. -/
theorem tourLength_nonneg (xs : List E) : 0 ≤ tourLength xs := by
  cases xs with | nil => simp | cons x rest => exact chainLength_nonneg _

/-- Collapsing an intermediate point `y` in a closed metric tour reduces or preserves total
distance. -/
theorem tourLength_collapse (xs₁ : List E) (y : E) (xs₂ : List E) :
    tourLength (xs₁ ++ xs₂) ≤ tourLength (xs₁ ++ y :: xs₂) := by
  cases xs₁ with
  | nil =>
    cases xs₂ with
    | nil => simp
    | cons z zs =>
      simp only [List.nil_append]
      rw [tourLength_def, tourLength_cons_cons, add_comm]
      exact chainLength_append_singleton_le z zs y z
  | cons x rest =>
    simp only [List.cons_append, tourLength_def]
    simpa only [List.cons_append, List.append_assoc] using
      chainLength_collapse (x :: rest) y (xs₂ ++ [x])

private theorem tourLength_append_le_of_sublist (xs₁ : List E) {l₁ l₂ : List E}
    (h : List.Sublist l₁ l₂) :
    tourLength (xs₁ ++ l₁) ≤ tourLength (xs₁ ++ l₂) := by
  induction h generalizing xs₁ with
  | slnil => exact le_rfl
  | cons a _ ih => exact (ih xs₁).trans (tourLength_collapse xs₁ a _)
  | cons_cons a _ ih =>
    simpa only [List.append_assoc, List.singleton_append] using ih (xs₁ ++ [a])

/-- Extracting a sublist never increases closed metric tour length. -/
theorem tourLength_le_of_sublist {l₁ l₂ : List E} (h : List.Sublist l₁ l₂) :
    tourLength l₁ ≤ tourLength l₂ := tourLength_append_le_of_sublist [] h

/-- Cyclic permutation of a closed tour preserves its total length. -/
theorem tourLength_append_comm (xs₁ xs₂ : List E) :
    tourLength (xs₁ ++ xs₂) = tourLength (xs₂ ++ xs₁) := by
  cases xs₁ with
  | nil => simp
  | cons a as =>
    cases xs₂ with
    | nil => simp
    | cons b bs =>
      simp only [tourLength_def, List.cons_append, List.append_assoc]
      rw [chainLength_append_cons a as b (bs ++ [a]),
        chainLength_append_cons b bs a (as ++ [b]), add_comm]

@[simp, grind =] theorem tourLength_reverse (xs : List E) :
    tourLength xs.reverse = tourLength xs := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    rw [List.reverse_cons, tourLength_append_comm]
    simp only [tourLength_def, List.singleton_append]
    have hrev : (x :: rest.reverse ++ [x]) = (x :: rest ++ [x]).reverse := by
      simp [List.reverse_cons]
    rw [hrev, chainLength_reverse]

/-- Double-chord inequality for closed tours: `2 * dist a b ≤ tourLength (a :: xs₁ ++ b :: xs₂)`. -/
theorem two_mul_dist_le_tourLength (a b : E) (xs₁ xs₂ : List E) :
    2 * dist a b ≤ tourLength (a :: xs₁ ++ b :: xs₂) := by
  have hsub : List.Sublist [a, b] (a :: xs₁ ++ b :: xs₂) :=
    List.Sublist.cons_cons a ((List.nil_sublist xs₁).append
      (List.Sublist.cons_cons b (List.nil_sublist xs₂)))
  rw [← tourLength_pair a b]
  exact tourLength_le_of_sublist hsub

end ChainShortcutting

/-! ### Planar sharpness, crossing-segment counterexample, and cycle witnesses -/

section PlanarWitnesses

private lemma dist_fin2_eq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y₂] =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Concrete `4`-vertex unit-square cycle segment graph in `EuclideanSpace ℝ (Fin 2)` with
vertices `(0, 0), (1, 0), (1, 1), (0, 1)` and cycle edges `(vᵢ, vᵢ₊₁)`. -/
noncomputable def unitSquareCycleGraph :
    SegmentGraph (Fin 4) (Fin 4) (EuclideanSpace ℝ (Fin 2)) where
  pos := ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]
  src := id
  dst := finRotate 4

/-- Definitional unfolding of `EuclideanGeometry.unitSquareCycleGraph`. -/
theorem unitSquareCycleGraph_def :
    unitSquareCycleGraph = ⟨![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]], id, finRotate 4⟩ := rfl

@[simp, grind =] theorem unitSquareCycleGraph_pos (i : Fin 4) :
    unitSquareCycleGraph.pos i = ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]] i := rfl

@[simp, grind =] theorem unitSquareCycleGraph_src (i : Fin 4) :
    unitSquareCycleGraph.src i = i := rfl

@[simp, grind =] theorem unitSquareCycleGraph_dst (i : Fin 4) :
    unitSquareCycleGraph.dst i = finRotate 4 i := rfl

/-- Every edge of `unitSquareCycleGraph` has Euclidean length `1`. -/
theorem edgeLength_unitSquareCycleGraph (i : Fin 4) : unitSquareCycleGraph.edgeLength i = 1 := by
  rw [SegmentGraph.edgeLength_def, SegmentGraph.startPt_def, SegmentGraph.endPt_def]
  fin_cases i <;> simp [dist_fin2_eq]

/-- Total edge length of `unitSquareCycleGraph` is `4`. -/
theorem totalLength_unitSquareCycleGraph : unitSquareCycleGraph.totalLength = 4 := by
  rw [SegmentGraph.totalLength_def, Fin.sum_univ_four]
  simp only [edgeLength_unitSquareCycleGraph]
  norm_num

/-- Endpoint-maximum distance between opposite edges `0` and `2` of `unitSquareCycleGraph` is
`√2`. -/
theorem endpointDistMax_unitSquareCycleGraph_zero_two :
    endpointDistMax (unitSquareCycleGraph.startPt 0) (unitSquareCycleGraph.endPt 0)
      (unitSquareCycleGraph.startPt 2) (unitSquareCycleGraph.endPt 2) = Real.sqrt 2 := by
  rw [endpointDistMax_def]
  simp only [SegmentGraph.startPt_def, SegmentGraph.endPt_def, unitSquareCycleGraph_src,
    unitSquareCycleGraph_dst, Fin.isValue, finRotate_apply, Fin.reduceAdd,
    unitSquareCycleGraph_pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    dist_fin2_eq]
  norm_num

/-- Sharpness witness: opposite edges `0` and `2` of `unitSquareCycleGraph` attain
`endpointDistMax` at parameter `0` (`dist (0, 0) (1, 1) = √2`). -/
theorem dist_unitSquareCycleGraph_opp_eq_endpointDistMax :
    dist (unitSquareCycleGraph.edgePoint 0 0) (unitSquareCycleGraph.edgePoint 2 0) =
      endpointDistMax (unitSquareCycleGraph.startPt 0) (unitSquareCycleGraph.endPt 0)
        (unitSquareCycleGraph.startPt 2) (unitSquareCycleGraph.endPt 2) := by
  rw [SegmentGraph.edgePoint_zero, SegmentGraph.edgePoint_zero,
    endpointDistMax_unitSquareCycleGraph_zero_two]
  simp only [SegmentGraph.startPt_def, unitSquareCycleGraph_src, unitSquareCycleGraph_pos,
    Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue, dist_fin2_eq]
  norm_num

/-- Closed tour length around the unit-square vertices equals `4`. -/
theorem tourLength_unitSquare_eq :
    tourLength ([!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]] :
      List (EuclideanSpace ℝ (Fin 2))) = 4 := by
  simp only [tourLength_cons_cons, chainLength_cons_cons, List.cons_append, List.nil_append,
    chainLength_singleton, add_zero, dist_fin2_eq]
  norm_num

/-- Shortcutting `(1, 0)` out of the unit-square closed tour strictly reduces tour length from
`4` to `2 + √2`. -/
theorem tourLength_unitSquare_shortcut_lt :
    tourLength ([!₂[0, 0], !₂[1, 1], !₂[0, 1]] : List (EuclideanSpace ℝ (Fin 2))) <
      tourLength ([!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]] :
        List (EuclideanSpace ℝ (Fin 2))) := by
  rw [tourLength_unitSquare_eq]
  simp only [tourLength_cons_cons, chainLength_cons_cons, List.cons_append, List.nil_append,
    chainLength_singleton, add_zero, dist_fin2_eq]
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num
  linarith

/-- Concrete `4`-vertex crossing-segments graph in `EuclideanSpace ℝ (Fin 2)` with diagonal
edges `[(0, 0), (2, 2)]` and `[(0, 2), (2, 0)]` meeting at `(1, 1)`. -/
noncomputable def crossingSegmentGraph :
    SegmentGraph (Fin 4) (Fin 2) (EuclideanSpace ℝ (Fin 2)) where
  pos := ![!₂[0, 0], !₂[2, 2], !₂[0, 2], !₂[2, 0]]
  src := ![0, 2]
  dst := ![1, 3]

/-- Definitional unfolding of `EuclideanGeometry.crossingSegmentGraph`. -/
theorem crossingSegmentGraph_def :
    crossingSegmentGraph =
      ⟨![!₂[0, 0], !₂[2, 2], !₂[0, 2], !₂[2, 0]], ![0, 2], ![1, 3]⟩ := rfl

@[simp, grind =] theorem crossingSegmentGraph_pos (i : Fin 4) :
    crossingSegmentGraph.pos i = ![!₂[0, 0], !₂[2, 2], !₂[0, 2], !₂[2, 0]] i := rfl

@[simp, grind =] theorem crossingSegmentGraph_src (i : Fin 2) :
    crossingSegmentGraph.src i = ![0, 2] i := rfl

@[simp, grind =] theorem crossingSegmentGraph_dst (i : Fin 2) :
    crossingSegmentGraph.dst i = ![1, 3] i := rfl

/-- Both edges of `crossingSegmentGraph` have Euclidean length `2 * √2`. -/
theorem edgeLength_crossingSegmentGraph (i : Fin 2) :
    crossingSegmentGraph.edgeLength i = 2 * Real.sqrt 2 := by
  rw [SegmentGraph.edgeLength_def, SegmentGraph.startPt_def, SegmentGraph.endPt_def]
  have hsqrt8 : Real.sqrt ((2 : ℝ) ^ 2 + 2 ^ 2) = 2 * Real.sqrt 2 := by
    rw [show (2 : ℝ) ^ 2 + 2 ^ 2 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  fin_cases i <;> simp [dist_fin2_eq, hsqrt8]

/-- Total edge length of `crossingSegmentGraph` is `4 * √2`. -/
theorem totalLength_crossingSegmentGraph : crossingSegmentGraph.totalLength = 4 * Real.sqrt 2 := by
  rw [SegmentGraph.totalLength_def, Fin.sum_univ_two, edgeLength_crossingSegmentGraph 0,
    edgeLength_crossingSegmentGraph 1]
  ring

/-- Edge `0` of `crossingSegmentGraph` passes through `(1, 1)` at parameter `1 / 2`. -/
theorem crossingSegmentGraph_midpoint_zero :
    crossingSegmentGraph.edgePoint 0 (1 / 2 : ℝ) = !₂[1, 1] := by
  rw [SegmentGraph.edgePoint_apply, SegmentGraph.startPt_def, SegmentGraph.endPt_def]
  ext i; fin_cases i <;> simp

/-- Edge `1` of `crossingSegmentGraph` passes through `(1, 1)` at parameter `1 / 2`. -/
theorem crossingSegmentGraph_midpoint_one :
    crossingSegmentGraph.edgePoint 1 (1 / 2 : ℝ) = !₂[1, 1] := by
  rw [SegmentGraph.edgePoint_apply, SegmentGraph.startPt_def, SegmentGraph.endPt_def]
  ext i
  fin_cases i
  · simp
  · simp; norm_num

/-- The endpoint-minimum distance between the two crossing edges of `crossingSegmentGraph` is
`2`. -/
theorem endpointDistMin_crossingSegmentGraph :
    endpointDistMin (crossingSegmentGraph.startPt 0) (crossingSegmentGraph.endPt 0)
      (crossingSegmentGraph.startPt 1) (crossingSegmentGraph.endPt 1) = 2 := by
  rw [endpointDistMin_def]
  simp only [SegmentGraph.startPt_def, SegmentGraph.endPt_def, crossingSegmentGraph_src,
    crossingSegmentGraph_dst, crossingSegmentGraph_pos, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, dist_fin2_eq]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hsqrt4]

/-- Counterexample on `crossingSegmentGraph`: the two crossing segments meet at `(1, 1)` with
distance `0 < 2 = endpointDistMin`, refuting `endpointDistMin` as a segment-distance lower
bound. -/
theorem not_endpointDistMin_le_dist_of_crossing :
    ¬ (∀ x ∈ crossingSegmentGraph.edgeSegment 0, ∀ y ∈ crossingSegmentGraph.edgeSegment 1,
      endpointDistMin (crossingSegmentGraph.startPt 0) (crossingSegmentGraph.endPt 0)
        (crossingSegmentGraph.startPt 1) (crossingSegmentGraph.endPt 1) ≤ dist x y) := by
  intro h
  have hmid0 : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ crossingSegmentGraph.edgeSegment 0 := by
    rw [← crossingSegmentGraph_midpoint_zero]
    exact crossingSegmentGraph.edgePoint_mem_edgeSegment 0 ⟨by norm_num, by norm_num⟩
  have hmid1 : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ crossingSegmentGraph.edgeSegment 1 := by
    rw [← crossingSegmentGraph_midpoint_one]
    exact crossingSegmentGraph.edgePoint_mem_edgeSegment 1 ⟨by norm_num, by norm_num⟩
  have hle := h !₂[1, 1] hmid0 !₂[1, 1] hmid1
  rw [endpointDistMin_crossingSegmentGraph, dist_self] at hle
  norm_num at hle

/-- Explicit segment counterexample: `[(0, 0), (2, 2)]` and `[(0, 2), (2, 0)]` satisfy
`endpointDistMin = 2` while intersecting at `(1, 1)`, so `endpointDistMin` is not a general
lower bound on segment-to-segment distance. -/
theorem not_endpointDistMin_le_dist_segments_crossing :
    ¬ (∀ x ∈ segment ℝ (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 2],
        ∀ y ∈ segment ℝ (!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) !₂[2, 0],
          endpointDistMin (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 2]
            !₂[0, 2] !₂[2, 0] ≤ dist x y) :=
  not_endpointDistMin_le_dist_of_crossing

end PlanarWitnesses

end EuclideanGeometry
