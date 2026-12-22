module

public import PaperLib.Analysis.MetricGraph.Walk
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Shortest-Path Metric, Global Ray Isometries, and Open-Edge Decomposition on Metric Multigraphs

This module equips walk-preconnected metric multigraphs with their intrinsic shortest-path
pseudometric and metric space structures and establishes their fundamental distance formulas,
combinatorial-isomorphism global isometries, and open/closed/compact subset decompositions:
1. **Shortest-path distance and $1$-Lipschitz potential duality**: `MetricGraph.walkLengths`,
   `PseudoMetricSpace G.Point` under `[Fact G.IsPreconnected]`, $1$-Lipschitz continuity of
   `MetricGraph.edgeMap` and `MetricGraph.rayMap`, and global $1$-Lipschitz extension of
   edgewise/raywise $1$-Lipschitz real potentials.
2. **Global ray isometries, bounded-edge chord-or-detour formula, `MetricSpace`, and isomorphism
   isometries**: exact ray distance `MetricGraph.dist_rayMap_eq_abs_sub` and isometry
   `MetricGraph.isometry_rayMap_Ici`, vertex-set distances `MetricGraph.infDist_ray_vertexSet` and
   `MetricGraph.infDist_edge_vertexSet`, exact bounded-edge chord-or-detour distance
   `MetricGraph.dist_edgeMap_eq_min`, vertex separation `MetricGraph.le_dist_vertex_of_ne`,
   `MetricSpace G.Point` under `[Fact G.HasPosInfEdgeLen]`, and global surjective isometry
   `MetricGraph.CombIso.toIsometryEquiv`.
3. **Open, closed, and compact subsets**: openness of open edges and rays, closedness of
   `MetricGraph.vertexSet`, compactness of closed edges and `MetricGraph.compactCore`,
   `MetricGraph.compactSpace_of_isCompactGraph`, and closedness of closed edges and rays under
   `[Fact G.HasPosInfEdgeLen]`.

## Main declarations

- `MetricGraph.walkLengths`, `MetricGraph.instPseudoMetricSpacePoint`,
  `MetricGraph.instMetricSpacePoint`: shortest-path pseudometric and metric space structures
- `MetricGraph.abs_sub_le_dist_of_edge_ray_lipschitz`,
  `MetricGraph.lipschitzWith_one_of_edge_ray_lipschitz`: $1$-Lipschitz potential duality
- `MetricGraph.dist_rayMap_eq_abs_sub`, `MetricGraph.isometry_rayMap_Ici`,
  `MetricGraph.infDist_ray_vertexSet`, `MetricGraph.infDist_edge_vertexSet`,
  `MetricGraph.dist_edgeMap_eq_min`, `MetricGraph.dist_edgeMap_eq_abs_sub_of_le_half`,
  `MetricGraph.le_dist_vertex_of_ne`: exact ray and bounded-edge metric formulas
- `MetricGraph.CombIso.pointEquiv`, `MetricGraph.CombIso.toIsometryEquiv`: global surjective
  isometry induced by a combinatorial metric-graph isomorphism
- `MetricGraph.isOpen_openEdgeSet`, `MetricGraph.isOpen_openRaySet`,
  `MetricGraph.isClosed_vertexSet`, `MetricGraph.isCompact_closedEdgeSet`,
  `MetricGraph.isCompact_compactCore`, `MetricGraph.compactSpace_of_isCompactGraph`,
  `MetricGraph.isClosed_closedEdgeSet`, `MetricGraph.isClosed_closedRaySet`: topological subsets
-/

@[expose] public section

namespace MetricGraph

section PathDistAndPseudoMetric
variable {V BEdge Ray : Type*}

/-- Set of lengths of all piecewise segment walks joining `x` and `y` in `G`. -/
noncomputable def walkLengths (G : MetricGraph V BEdge Ray) (x y : G.Point) : Set ℝ :=
  Set.range (SegWalk.length : G.SegWalk x y → ℝ)

/-- Definitional unfolding of `G.walkLengths x y` as the range of `SegWalk.length`. -/
lemma walkLengths_def (G : MetricGraph V BEdge Ray) (x y : G.Point) :
    G.walkLengths x y = Set.range (SegWalk.length : G.SegWalk x y → ℝ) := rfl

/-- Membership characterization of `G.walkLengths x y`: `L ∈ G.walkLengths x y` iff some piecewise
segment walk from `x` to `y` has length `L`. -/
@[grind =] lemma mem_walkLengths_iff (G : MetricGraph V BEdge Ray) {x y : G.Point} {L : ℝ} :
    L ∈ G.walkLengths x y ↔ ∃ γ : G.SegWalk x y, γ.length = L := Iff.rfl

/-- The set `G.walkLengths x y` of segment-walk lengths is bounded below by `0`. -/
lemma bddBelow_walkLengths (G : MetricGraph V BEdge Ray) (x y : G.Point) :
    BddBelow (G.walkLengths x y) := ⟨0, by rintro _ ⟨γ, rfl⟩; exact γ.length_nonneg⟩

/-- The infimum `sInf (G.walkLengths x y)` is at most the length of any segment walk `γ` from `x`
to `y`. -/
lemma sInf_walkLengths_le (G : MetricGraph V BEdge Ray) {x y : G.Point} (γ : G.SegWalk x y) :
    sInf (G.walkLengths x y) ≤ γ.length :=
  csInf_le (G.bddBelow_walkLengths x y) ⟨γ, rfl⟩

section PreconnectedDist
variable (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]

/-- On a walk-preconnected metric multigraph, `G.walkLengths x y` is nonempty for all `x, y`. -/
lemma walkLengths_nonempty (x y : G.Point) : (G.walkLengths x y).Nonempty := by
  obtain ⟨γ⟩ := exists_segWalk (Fact.out : G.IsPreconnected) x y
  exact ⟨γ.length, γ, rfl⟩

/-- On a walk-preconnected metric multigraph, `c ≤ sInf (G.walkLengths x y)` iff `c ≤ γ.length`
for every segment walk `γ` from `x` to `y`. -/
lemma le_sInf_walkLengths_iff {x y : G.Point} {c : ℝ} :
    c ≤ sInf (G.walkLengths x y) ↔ ∀ γ : G.SegWalk x y, c ≤ γ.length :=
  ⟨fun hc γ ↦ hc.trans (G.sInf_walkLengths_le γ),
   fun h ↦ le_csInf (G.walkLengths_nonempty x y) (by rintro _ ⟨γ, rfl⟩; exact h γ)⟩

/-- Canonical shortest-path `PseudoMetricSpace` structure on `G.Point` for a walk-preconnected
metric multigraph `G`. -/
noncomputable instance instPseudoMetricSpacePoint : PseudoMetricSpace G.Point where
  dist x y := sInf (G.walkLengths x y)
  dist_self x := le_antisymm (by simpa using G.sInf_walkLengths_le (.nil x))
    (G.le_sInf_walkLengths_iff.mpr fun γ ↦ γ.length_nonneg)
  dist_comm x y := le_antisymm
    (G.le_sInf_walkLengths_iff.mpr fun γ ↦ by simpa using G.sInf_walkLengths_le γ.reverse)
    (G.le_sInf_walkLengths_iff.mpr fun γ ↦ by simpa using G.sInf_walkLengths_le γ.reverse)
  dist_triangle x y z := by
    rw [← sub_le_iff_le_add', G.le_sInf_walkLengths_iff]; intro q
    rw [sub_le_comm, G.le_sInf_walkLengths_iff]; intro p
    linarith [G.sInf_walkLengths_le (p.append q), SegWalk.length_append p q]

/-- On a walk-preconnected metric multigraph, `dist x y` is `sInf (G.walkLengths x y)`. -/
theorem dist_eq_sInf_walkLengths (x y : G.Point) : dist x y = sInf (G.walkLengths x y) := rfl

/-- On a walk-preconnected metric multigraph, `c ≤ dist x y` iff `c ≤ γ.length` for every segment
walk `γ` from `x` to `y`. -/
lemma le_dist_iff_segWalk {x y : G.Point} {c : ℝ} :
    c ≤ dist x y ↔ ∀ γ : G.SegWalk x y, c ≤ γ.length := G.le_sInf_walkLengths_iff

/-- `dist x y` is bounded above by the length of any piecewise segment walk from `x` to `y`. -/
theorem dist_le_segWalk_length {x y : G.Point} (γ : G.SegWalk x y) : dist x y ≤ γ.length :=
  G.sInf_walkLengths_le γ

/-- `dist (.vertex u) (.vertex v)` is bounded above by the length of any combinatorial walk `p`. -/
theorem dist_vertex_le_walk_length {u v : V} (p : G.Walk u v) :
    dist (Point.vertex u : G.Point) (.vertex v) ≤ p.length := by
  simpa using G.dist_le_segWalk_length p.toSegWalk

/-- For every `ε > dist x y`, there exists a piecewise segment walk of length `< ε`. -/
theorem exists_segWalk_length_lt (x y : G.Point) {ε : ℝ} (hε : dist x y < ε) :
    ∃ γ : G.SegWalk x y, γ.length < ε := by
  obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ := exists_lt_of_csInf_lt (G.walkLengths_nonempty x y) hε
  exact ⟨γ, hγ⟩

/-- Along any bounded edge `e`, `dist (G.edgeMap e s) (G.edgeMap e t) ≤ |t - s|` for all
`s, t : ℝ`. -/
theorem dist_edgeMap_le (e : BEdge) (s t : ℝ) :
    dist (G.edgeMap e s) (G.edgeMap e t) ≤ |t - s| := by
  let s' := max 0 (min (G.edgeLen e) s)
  let t' := max 0 (min (G.edgeLen e) t)
  have hs' : s' ∈ Set.Icc 0 (G.edgeLen e) :=
    ⟨le_max_left _ _, max_le (G.edgeLen_nonneg e) (min_le_left _ _)⟩
  have ht' : t' ∈ Set.Icc 0 (G.edgeLen e) :=
    ⟨le_max_left _ _, max_le (G.edgeLen_nonneg e) (min_le_left _ _)⟩
  have hseg : dist (G.edgeMap e s') (G.edgeMap e t') ≤ |t' - s'| := by
    simpa using G.dist_le_segWalk_length (.edgeSeg e s' t' hs' ht' (.nil _))
  rw [← G.edgeMap_clamp e s, ← G.edgeMap_clamp e t]
  exact hseg.trans
    (((abs_max_sub_max_le_max 0 _ 0 _).trans (by simp [abs_nonneg])).trans
      ((abs_min_sub_min_le_max (G.edgeLen e) t (G.edgeLen e) s).trans (by simp [abs_nonneg])))

/-- Along any ray `r`, `dist (G.rayMap r s) (G.rayMap r t) ≤ |t - s|` for all `s, t : ℝ`. -/
theorem dist_rayMap_le (r : Ray) (s t : ℝ) : dist (G.rayMap r s) (G.rayMap r t) ≤ |t - s| := by
  let s' := max 0 s
  let t' := max 0 t
  have hseg : dist (G.rayMap r s') (G.rayMap r t') ≤ |t' - s'| := by
    simpa using G.dist_le_segWalk_length
      (.raySeg r s' t' (le_max_left 0 s) (le_max_left 0 t) (.nil _))
  rw [← G.rayMap_max_zero r s, ← G.rayMap_max_zero r t]
  exact hseg.trans ((abs_max_sub_max_le_max 0 t 0 s).trans (by simp [abs_nonneg]))

/-- Every clamped bounded-edge parameterization `G.edgeMap e : ℝ → G.Point` is `1`-Lipschitz. -/
theorem lipschitzWith_one_edgeMap (e : BEdge) : LipschitzWith 1 (G.edgeMap e) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    simpa [Real.dist_eq, abs_sub_comm] using G.dist_edgeMap_le e s t

/-- Every clamped ray parameterization `G.rayMap r : ℝ → G.Point` is `1`-Lipschitz. -/
theorem lipschitzWith_one_rayMap (r : Ray) : LipschitzWith 1 (G.rayMap r) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    simpa [Real.dist_eq, abs_sub_comm] using G.dist_rayMap_le r s t

/-- Every clamped bounded-edge parameterization `G.edgeMap e : ℝ → G.Point` is continuous. -/
theorem continuous_edgeMap (e : BEdge) : Continuous (G.edgeMap e) :=
  (G.lipschitzWith_one_edgeMap e).continuous

/-- Every clamped ray parameterization `G.rayMap r : ℝ → G.Point` is continuous. -/
theorem continuous_rayMap (r : Ray) : Continuous (G.rayMap r) :=
  (G.lipschitzWith_one_rayMap r).continuous

/-- $1$-Lipschitz potential duality: any `f : G.Point → ℝ` that is $1$-Lipschitz along each
bounded edge `[0, ℓ_e]` and each ray `[0, +∞)` satisfies `|f y - f x| ≤ dist x y`. -/
theorem abs_sub_le_dist_of_edge_ray_lipschitz {f : G.Point → ℝ}
    (hedge : ∀ e, ∀ s ∈ Set.Icc 0 (G.edgeLen e), ∀ t ∈ Set.Icc 0 (G.edgeLen e),
      |f (G.edgeMap e t) - f (G.edgeMap e s)| ≤ |t - s|)
    (hray : ∀ r, ∀ s ≥ 0, ∀ t ≥ 0, |f (G.rayMap r t) - f (G.rayMap r s)| ≤ |t - s|)
    (x y : G.Point) : |f y - f x| ≤ dist x y :=
  G.le_dist_iff_segWalk.mpr fun γ ↦ abs_sub_le_segWalk_length hedge hray γ

/-- Global `LipschitzWith 1 f` conclusion for edgewise and raywise $1$-Lipschitz potentials. -/
theorem lipschitzWith_one_of_edge_ray_lipschitz {f : G.Point → ℝ}
    (hedge : ∀ e, ∀ s ∈ Set.Icc 0 (G.edgeLen e), ∀ t ∈ Set.Icc 0 (G.edgeLen e),
      |f (G.edgeMap e t) - f (G.edgeMap e s)| ≤ |t - s|)
    (hray : ∀ r, ∀ s ≥ 0, ∀ t ≥ 0, |f (G.rayMap r t) - f (G.rayMap r s)| ≤ |t - s|) :
    LipschitzWith 1 f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, abs_sub_comm] using G.abs_sub_le_dist_of_edge_ray_lipschitz hedge hray x y

end PreconnectedDist
end PathDistAndPseudoMetric

section RayEdgeMetricAndIsometry
variable {V BEdge Ray : Type*}

section RayAndEdgeBounds
variable (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]

private lemma abs_rayCoord_sub_le_dist [DecidableEq Ray] (r : Ray) (x y : G.Point) :
    |G.mkFun (fun _ ↦ 0) (fun _ _ ↦ 0) (fun r' u ↦ if r' = r then u else 0) y -
      G.mkFun (fun _ ↦ 0) (fun _ _ ↦ 0) (fun r' u ↦ if r' = r then u else 0) x| ≤ dist x y := by
  refine G.abs_sub_le_dist_of_edge_ray_lipschitz (fun e s hs t ht ↦ ?_) (fun r' s hs t ht ↦ ?_) x y
  · rw [G.mkFun_edgeMap _ _ _ e rfl rfl ht, G.mkFun_edgeMap _ _ _ e rfl rfl hs]; simp
  · rw [G.mkFun_rayMap _ _ _ r' (by simp) ht, G.mkFun_rayMap _ _ _ r' (by simp) hs]
    by_cases h : r' = r <;> simp [h]

/-- Exact shortest-path distance along any ray `r`: for `0 ≤ s` and `0 ≤ t`,
`dist (G.rayMap r s) (G.rayMap r t) = |t - s|`. -/
@[simp, grind =] theorem dist_rayMap_eq_abs_sub (r : Ray) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (G.rayMap r s) (G.rayMap r t) = |t - s| := by
  classical
  refine le_antisymm (G.dist_rayMap_le r s t) ?_
  have h := G.abs_rayCoord_sub_le_dist r (G.rayMap r s) (G.rayMap r t)
  rw [G.mkFun_rayMap _ _ _ r (by simp) ht, G.mkFun_rayMap _ _ _ r (by simp) hs] at h
  simpa using h

/-- Restriction of `G.rayMap r` to `Set.Ici (0 : ℝ)` is a global `Isometry`. -/
theorem isometry_rayMap_Ici (r : Ray) : Isometry (fun s : Set.Ici (0 : ℝ) ↦ G.rayMap r s.val) :=
  Isometry.of_dist_eq fun s t ↦ by
    rw [G.dist_rayMap_eq_abs_sub r s.property t.property, Subtype.dist_eq, Real.dist_eq,
        abs_sub_comm]

/-- Any point `y ∉ G.openRaySet r` lies at distance at least `s` from `.ray r ⟨s, hs⟩`. -/
theorem le_dist_ray_of_notMem_openRaySet (r : Ray) (s : Set.Ioi (0 : ℝ)) {y : G.Point}
    (hy : y ∉ G.openRaySet r) : s.val ≤ dist (Point.ray r s : G.Point) y := by
  classical
  have hy0 : G.mkFun (fun _ ↦ (0 : ℝ)) (fun _ _ ↦ 0)
      (fun r' u ↦ if r' = r then u else 0) y = 0 := by
    cases y with
    | vertex _ | edge _ _ => rfl
    | ray r' t =>
      have hne : r' ≠ r := fun h ↦ hy (h ▸ G.ray_mem_openRaySet r' t)
      simp [hne]
  have h := G.abs_rayCoord_sub_le_dist r (.ray r s) y
  rw [hy0, mkFun_ray, zero_sub, abs_neg] at h
  simpa [abs_of_pos s.property] using h

/-- Every vertex point has zero distance to `G.vertexSet`. -/
@[simp, grind =] theorem infDist_vertex_vertexSet (v : V) :
    Metric.infDist (Point.vertex v : G.Point) G.vertexSet = 0 :=
  le_antisymm
    ((Metric.infDist_le_dist_of_mem (G.vertex_mem_vertexSet v)).trans_eq (dist_self _))
    Metric.infDist_nonneg

/-- Exact distance from an interior ray point `.ray r s` to `G.vertexSet`. -/
@[simp, grind =] theorem infDist_ray_vertexSet (r : Ray) (s : Set.Ioi (0 : ℝ)) :
    Metric.infDist (Point.ray r s : G.Point) G.vertexSet = s.val := by
  have hne : G.vertexSet.Nonempty := ⟨.vertex (G.rayOrigin r), G.vertex_mem_vertexSet _⟩
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem (G.vertex_mem_vertexSet (G.rayOrigin r))).trans ?_
    simpa [G.rayMap_coe_Ioi r s, G.rayMap_zero r, abs_of_pos s.property] using G.dist_rayMap_le r
        s.val 0
  · rw [← not_lt, Metric.infDist_lt_iff hne]
    rintro ⟨y, hyV, hlt⟩
    exact hlt.not_ge (G.le_dist_ray_of_notMem_openRaySet r s
      (Set.disjoint_left.mp (G.disjoint_vertexSet_openRaySet r) hyV))

/-- Any point `y ∉ G.openEdgeSet e` lies at distance at least `min s (G.edgeLen e - s)` from
`.edge e s`. -/
theorem min_le_dist_edge_of_notMem_openEdgeSet (e : BEdge) (s : Set.Ioo (0 : ℝ) (G.edgeLen e))
    {y : G.Point} (hy : y ∉ G.openEdgeSet e) :
    min s.val (G.edgeLen e - s.val) ≤ dist (Point.edge e s : G.Point) y := by
  classical
  let d := min s.val (G.edgeLen e - s.val)
  have hd0 : 0 < d := lt_min s.property.1 (sub_pos.mpr s.property.2)
  let uE : BEdge → ℝ → ℝ := fun e' u ↦ if e' = e then max 0 (d - |u - s.val|) else 0
  have h0 : max 0 (d - |(0 : ℝ) - s.val|) = 0 := by
    rw [zero_sub, abs_neg, abs_of_pos s.property.1, max_eq_left_iff]
    exact sub_nonpos.mpr (min_le_left _ _)
  have hl : max 0 (d - |G.edgeLen e - s.val|) = 0 := by
    rw [abs_of_pos (sub_pos.mpr s.property.2), max_eq_left_iff]; exact sub_nonpos.mpr
        (min_le_right _ _)
  have hbound := G.abs_sub_le_dist_of_edge_ray_lipschitz
    (f := G.mkFun (fun _ ↦ 0) uE (fun _ _ ↦ 0))
    (fun e' u hu v hv ↦ by
      by_cases he : e' = e
      · subst he
        have he0 : uE e' 0 = 0 := by simpa [uE] using h0
        have hel : uE e' (G.edgeLen e') = 0 := by simpa [uE] using hl
        rw [G.mkFun_edgeMap _ uE _ e' he0 hel hv, G.mkFun_edgeMap _ uE _ e' he0 hel hu]
        simp only [uE, ↓reduceIte]
        refine (abs_max_sub_max_le_max 0 _ 0 _).trans ?_
        rw [sub_zero, abs_zero, max_eq_right (abs_nonneg _),
          show d - |v - s.val| - (d - |u - s.val|) = |u - s.val| - |v -
              s.val| by ring, abs_sub_comm]
        exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by ring_nf)
      · rw [G.mkFun_edgeMap _ uE _ e' (by simp [uE, he]) (by simp [uE, he]) hv,
          G.mkFun_edgeMap _ uE _ e' (by simp [uE, he]) (by simp [uE, he]) hu]
        simp [uE, he])
    (fun r u hu v hv ↦ by
      rw [G.mkFun_rayMap _ uE _ r rfl hv, G.mkFun_rayMap _ uE _ r rfl hu]; simp)
    (.edge e s) y
  have hy0 : G.mkFun (fun _ ↦ 0) uE (fun _ _ ↦ 0) y = 0 := by
    cases y with
    | vertex _ | ray _ _ => rfl
    | edge e' t =>
      have hne : e' ≠ e := fun h ↦ hy (h ▸ G.edge_mem_openEdgeSet e' t)
      simp [uE, hne]
  have hx : G.mkFun (fun _ ↦ 0) uE (fun _ _ ↦ 0) (.edge e s) = d := by simp [uE, hd0.le]
  rwa [hy0, hx, zero_sub, abs_neg, abs_of_pos hd0] at hbound

/-- Exact distance from an interior bounded-edge point `.edge e s` to `G.vertexSet`. -/
@[simp, grind =] theorem infDist_edge_vertexSet (e : BEdge) (s : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    Metric.infDist (Point.edge e s : G.Point) G.vertexSet = min s.val (G.edgeLen e - s.val) := by
  have hne : G.vertexSet.Nonempty := ⟨.vertex (G.src e), G.vertex_mem_vertexSet _⟩
  refine le_antisymm (min_rec' (Metric.infDist (.edge e s) G.vertexSet ≤ ·) ?_ ?_) ?_
  · refine (Metric.infDist_le_dist_of_mem (G.vertex_mem_vertexSet (G.src e))).trans ?_
    simpa [G.edgeMap_coe_Ioo e s, G.edgeMap_zero e, abs_of_pos s.property.1] using
      G.dist_edgeMap_le e s.val 0
  · refine (Metric.infDist_le_dist_of_mem (G.vertex_mem_vertexSet (G.tgt e))).trans ?_
    simpa [G.edgeMap_coe_Ioo e s, G.edgeMap_edgeLen e, abs_of_pos (sub_pos.mpr s.property.2)] using
      G.dist_edgeMap_le e s.val (G.edgeLen e)
  · rw [← not_lt, Metric.infDist_lt_iff hne]
    rintro ⟨y, hyV, hlt⟩
    exact hlt.not_ge (G.min_le_dist_edge_of_notMem_openEdgeSet e s
      (Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e) hyV))

/-- Exact chord-or-detour distance formula along any bounded edge `e` (including self-loops): for
`s, t ∈ Set.Icc 0 (G.edgeLen e)`, `dist (G.edgeMap e s) (G.edgeMap e t)` equals
`min |t - s| (G.edgeLen e - |t - s| + dist (.vertex (G.src e)) (.vertex (G.tgt e)))`. -/
theorem dist_edgeMap_eq_min (e : BEdge) {s t : ℝ} (hs : s ∈ Set.Icc 0 (G.edgeLen e))
    (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    dist (G.edgeMap e s) (G.edgeMap e t) =
      min |t - s| (G.edgeLen e - |t - s| +
        dist (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e))) := by
  classical
  let d := dist (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e))
  let L := G.edgeLen e
  refine le_antisymm (le_min (G.dist_edgeMap_le e s t) ?_) ?_
  · rcases le_total s t with hle | hle
    · calc dist (G.edgeMap e s) (G.edgeMap e t)
          ≤ dist (G.edgeMap e s) (.vertex (G.src e)) +
              (d + dist (.vertex (G.tgt e)) (G.edgeMap e t)) :=
            (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
        _ ≤ s + (d + (L - t)) := add_le_add
            (by simpa [G.edgeMap_zero, abs_of_nonneg hs.1] using G.dist_edgeMap_le e s 0)
            (add_le_add le_rfl (by
              have hlt := G.dist_edgeMap_le e L t
              rwa [G.edgeMap_edgeLen, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hlt))
        _ = L - |t - s| + d := by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    · calc dist (G.edgeMap e s) (G.edgeMap e t)
          ≤ dist (G.edgeMap e s) (.vertex (G.tgt e)) +
              (dist (Point.vertex (G.tgt e) : G.Point) (.vertex (G.src e)) +
                dist (.vertex (G.src e)) (G.edgeMap e t)) :=
            (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
        _ ≤ (L - s) + (d + t) := by
            have hcomm : dist (Point.vertex (G.tgt e) : G.Point) (.vertex (G.src e)) = d :=
              dist_comm _ _
            rw [hcomm]
            exact add_le_add
              (by
                have hsl := G.dist_edgeMap_le e s L
                rwa [G.edgeMap_edgeLen, abs_of_nonneg (sub_nonneg.mpr hs.2)] at hsl)
              (add_le_add le_rfl (by
                have h0t := G.dist_edgeMap_le e 0 t
                rwa [G.edgeMap_zero, sub_zero, abs_of_nonneg ht.1] at h0t))
        _ = L - |t - s| + d := by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  · let fV : V → ℝ := fun v ↦ min (s + dist (Point.vertex (G.src e) : G.Point) (.vertex v))
      (L - s + dist (Point.vertex (G.tgt e) : G.Point) (.vertex v))
    let fE : BEdge → ℝ → ℝ := fun e' u ↦
      if e' = e then min |u - s| (L - |u - s| + d)
      else min (s + dist (Point.vertex (G.src e) : G.Point) (G.edgeMap e' u))
               (L - s + dist (Point.vertex (G.tgt e) : G.Point) (G.edgeMap e' u))
    let fR : Ray → ℝ → ℝ := fun r u ↦
      min (s + dist (Point.vertex (G.src e) : G.Point) (G.rayMap r u))
          (L - s + dist (Point.vertex (G.tgt e) : G.Point) (G.rayMap r u))
    let g : G.Point → ℝ := G.mkFun fV fE fR
    have habs : ∀ p x y : G.Point, |dist p y - dist p x| ≤ dist x y := fun p x y ↦ by
      rw [abs_sub_comm, dist_comm p x, dist_comm p y]; exact abs_dist_sub_le x y p
    have hgE : ∀ e', ∀ u ∈ Set.Icc 0 (G.edgeLen e'), g (G.edgeMap e' u) = fE e' u :=
      fun e' u hu ↦ G.mkFun_edgeMap fV fE fR e'
        (by by_cases h : e' = e
            · subst h; simp only [fE, fV, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg hs.1,
                dist_self, add_zero]
              congr 1; dsimp only [d]; rw [dist_comm]
            · simp [fE, fV, h, G.edgeMap_zero])
        (by by_cases h : e' = e
            · subst h; simp only [fE, fV, ↓reduceIte, dist_self, add_zero]
              rw [abs_of_nonneg (sub_nonneg.mpr hs.2), min_comm]; congr 1; dsimp [L, d]; ring
            · simp [fE, fV, h, G.edgeMap_edgeLen]) hu
    have hgR : ∀ r, ∀ u ≥ 0, g (G.rayMap r u) = fR r u :=
      fun r u hu ↦ G.mkFun_rayMap fV fE fR r (by simp [fV, fR, G.rayMap_zero]) hu
    have h1lip : ∀ x y : G.Point, |g y - g x| ≤ dist x y := by
      refine G.abs_sub_le_dist_of_edge_ray_lipschitz (fun e' u₁ hu₁ u₂ hu₂ ↦ ?_)
        (fun r u₁ hu₁ u₂ hu₂ ↦ ?_)
      · rw [hgE e' u₁ hu₁, hgE e' u₂ hu₂]; dsimp only [fE]
        split_ifs with h
        · refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
          have hsub : |(|u₂ - s| - |u₁ - s|)| ≤ |u₂ - u₁| := by
            simpa using abs_abs_sub_abs_le_abs_sub (u₂ - s) (u₁ - s)
          exact max_le hsub (by rw [show L - |u₂ - s| + d - (L - |u₁ - s| + d) =
            -(|u₂ - s| - |u₁ - s|) by ring, abs_neg]; exact hsub)
        · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
          · simpa [add_sub_add_left_eq_sub] using
              (habs _ _ _).trans (G.dist_edgeMap_le e' u₁ u₂)
          · simpa [add_sub_add_left_eq_sub] using
              (habs _ _ _).trans (G.dist_edgeMap_le e' u₁ u₂)
      · rw [hgR r u₁ hu₁, hgR r u₂ hu₂]; dsimp only [fR]
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
        · simpa [add_sub_add_left_eq_sub] using (habs _ _ _).trans (G.dist_rayMap_le r u₁ u₂)
        · simpa [add_sub_add_left_eq_sub] using (habs _ _ _).trans (G.dist_rayMap_le r u₁ u₂)
    have hgs : g (G.edgeMap e s) = 0 := by
      rw [hgE e s hs]; simp only [fE, ↓reduceIte, sub_self, abs_zero]
      exact min_eq_left (by linarith [G.edgeLen_nonneg e, (dist_nonneg : 0 ≤ d)])
    have hle := h1lip (G.edgeMap e s) (G.edgeMap e t)
    rw [hgs, sub_zero, hgE e t ht] at hle; simp only [fE, ↓reduceIte] at hle
    exact (le_abs_self _).trans hle

/-- Two-sided bounded-edge distance lower bound `min |t - s| (G.edgeLen e - |t - s|) ≤ dist`. -/
theorem min_abs_sub_le_dist_edgeMap (e : BEdge) {s t : ℝ} (hs : s ∈ Set.Icc 0 (G.edgeLen e))
    (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    min |t - s| (G.edgeLen e - |t - s|) ≤ dist (G.edgeMap e s) (G.edgeMap e t) := by
  rw [G.dist_edgeMap_eq_min e hs ht]
  exact min_le_min_left _ (le_add_of_nonneg_right dist_nonneg)

/-- On any subinterval of length `|t - s| ≤ G.edgeLen e / 2`, `G.edgeMap e` is an exact isometry
(including on self-loops). -/
theorem dist_edgeMap_eq_abs_sub_of_le_half (e : BEdge) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (G.edgeLen e)) (ht : t ∈ Set.Icc 0 (G.edgeLen e))
    (h : |t - s| ≤ G.edgeLen e / 2) : dist (G.edgeMap e s) (G.edgeMap e t) = |t - s| :=
  le_antisymm (G.dist_edgeMap_le e s t)
    ((min_eq_left (by linarith) : min |t - s| (G.edgeLen e - |t - s|) = |t - s|) ▸
      G.min_abs_sub_le_dist_edgeMap e hs ht)

private lemma vertexSep_le_dist [DecidableEq V] (v : V) {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀)
    (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e) (y : G.Point) :
    G.mkFun (fun w ↦ if w = v then 0 else ℓ₀)
      (fun e u ↦ if G.src e = v then if G.tgt e = v then min (min u (G.edgeLen e - u)) ℓ₀
        else min u ℓ₀ else if G.tgt e = v then min (G.edgeLen e - u) ℓ₀ else ℓ₀)
      (fun r u ↦ if G.rayOrigin r = v then min u ℓ₀ else ℓ₀) y ≤
      dist (Point.vertex v : G.Point) y := by
  let uV : V → ℝ := fun w ↦ if w = v then 0 else ℓ₀
  let uE : BEdge → ℝ → ℝ := fun e u ↦ if G.src e = v then
      if G.tgt e = v then min (min u (G.edgeLen e - u)) ℓ₀ else min u ℓ₀
    else if G.tgt e = v then min (G.edgeLen e - u) ℓ₀ else ℓ₀
  let uR : Ray → ℝ → ℝ := fun r u ↦ if G.rayOrigin r = v then min u ℓ₀ else ℓ₀
  have hE0 : ∀ e, uE e 0 = uV (G.src e) := fun e ↦ by
    by_cases hs : G.src e = v <;> by_cases ht : G.tgt e = v <;>
      simp [uE, uV, hs, ht, hℓ₀_pos.le, G.edgeLen_nonneg e, hℓ₀ e]
  have hEl : ∀ e, uE e (G.edgeLen e) = uV (G.tgt e) := fun e ↦ by
    by_cases hs : G.src e = v <;> by_cases ht : G.tgt e = v <;>
      simp [uE, uV, hs, ht, hℓ₀_pos.le, G.edgeLen_nonneg e, hℓ₀ e]
  have hR0 : ∀ r, uR r 0 = uV (G.rayOrigin r) := fun r ↦ by
    by_cases hr : G.rayOrigin r = v <;> simp [uR, uV, hr, hℓ₀_pos.le]
  have hb := G.abs_sub_le_dist_of_edge_ray_lipschitz (f := G.mkFun uV uE uR)
    (fun e s hs t ht ↦ by
      rw [G.mkFun_edgeMap uV uE uR e (hE0 e) (hEl e) hs,
        G.mkFun_edgeMap uV uE uR e (hE0 e) (hEl e) ht]
      by_cases hsrc : G.src e = v <;> by_cases htgt : G.tgt e = v <;>
        simp only [uE, hsrc, htgt, ↓reduceIte]
      · refine (abs_min_sub_min_le_max _ ℓ₀ _ ℓ₀).trans ?_
        rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
        exact (abs_min_sub_min_le_max _ _ _ _).trans
          (max_le le_rfl (by rw [sub_sub_sub_cancel_left, abs_sub_comm]))
      · exact (abs_min_sub_min_le_max _ ℓ₀ _ ℓ₀).trans (by simp [abs_nonneg])
      · exact (abs_min_sub_min_le_max _ ℓ₀ _ ℓ₀).trans
          (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), sub_sub_sub_cancel_left,
            abs_sub_comm])
      · simp)
    (fun r s hs t ht ↦ by
      rw [G.mkFun_rayMap uV uE uR r (hR0 r) hs, G.mkFun_rayMap uV uE uR r (hR0 r) ht]
      by_cases hr : G.rayOrigin r = v <;> simp only [uR, hr, ↓reduceIte]
      · exact (abs_min_sub_min_le_max _ ℓ₀ _ ℓ₀).trans (by simp [abs_nonneg])
      · simp)
    (.vertex v) y
  have hv0 : G.mkFun uV uE uR (.vertex v) = 0 := by simp [uV]
  rw [hv0, sub_zero] at hb
  exact (le_abs_self _).trans hb

/-- Distinct vertices on a walk-preconnected graph with `∀ e, ℓ₀ ≤ G.edgeLen e` (`ℓ₀ > 0`) sit at
distance at least `ℓ₀`. -/
theorem le_dist_vertex_of_ne {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀) (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e)
    {v w : V} (hvw : v ≠ w) : ℓ₀ ≤ dist (Point.vertex v : G.Point) (.vertex w) := by
  classical
  simpa [hvw.symm] using G.vertexSep_le_dist v hℓ₀_pos hℓ₀ (.vertex w)

/-- On a walk-preconnected graph with positive infimal edge length, zero distance implies point
equality. -/
theorem eq_of_dist_eq_zero_point [Fact G.HasPosInfEdgeLen] {x y : G.Point}
    (hxy : dist x y = 0) : x = y := by
  classical
  obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀⟩ := Fact.out (p := G.HasPosInfEdgeLen)
  cases x with
  | vertex v =>
    have hle := (G.vertexSep_le_dist v hℓ₀_pos hℓ₀ y).trans_eq hxy
    cases y with
    | vertex w =>
      by_cases hw : w = v
      · exact congrArg Point.vertex hw.symm
      · simp only [mkFun_vertex, hw, ↓reduceIte] at hle; linarith
    | edge e t =>
      simp only [mkFun_edge] at hle
      by_cases hs : G.src e = v <;> by_cases ht : G.tgt e = v <;>
        simp only [hs, ht, ↓reduceIte] at hle
      · linarith [lt_min (lt_min t.property.1 (sub_pos.mpr t.property.2)) hℓ₀_pos]
      · linarith [lt_min t.property.1 hℓ₀_pos]
      · linarith [lt_min (sub_pos.mpr t.property.2) hℓ₀_pos]
      · linarith
    | ray r t =>
      simp only [mkFun_ray] at hle
      by_cases hr : G.rayOrigin r = v <;> simp only [hr, ↓reduceIte] at hle
      · linarith [lt_min t.property hℓ₀_pos]
      · linarith
  | edge e s =>
    by_cases hy : y ∈ G.openEdgeSet e
    · rcases hy with ⟨t, rfl⟩
      have hmin : min |t.val - s.val| (G.edgeLen e - |t.val - s.val|) ≤ 0 := by
        simpa [G.edgeMap_coe_Ioo e s, G.edgeMap_coe_Ioo e t, hxy] using
          G.min_abs_sub_le_dist_edgeMap e ⟨s.property.1.le, s.property.2.le⟩ ⟨t.property.1.le,
              t.property.2.le⟩
      have hlt : |t.val - s.val| < G.edgeLen e :=
        abs_lt.mpr ⟨by linarith [s.property.2, t.property.1], by linarith [s.property.1,
            t.property.2]⟩
      rcases min_le_iff.mp hmin with h0 | h0
      · exact congrArg (Point.edge e) (Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h0)).symm)
      · linarith
    · linarith [G.min_le_dist_edge_of_notMem_openEdgeSet e s hy,
        lt_min s.property.1 (sub_pos.mpr s.property.2)]
  | ray r s =>
    by_cases hy : y ∈ G.openRaySet r
    · rcases hy with ⟨t, rfl⟩
      have h := G.dist_rayMap_eq_abs_sub r s.property.le t.property.le
      rw [G.rayMap_coe_Ioi r s, G.rayMap_coe_Ioi r t, hxy] at h
      exact congrArg (Point.ray r) (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h.symm)).symm)
    · have hs_pos : (0 : ℝ) < s.val := s.property
      linarith [G.le_dist_ray_of_notMem_openRaySet r s hy]

/-- Canonical shortest-path `MetricSpace` structure on `G.Point` for a walk-preconnected metric
multigraph with positive infimal edge length. -/
noncomputable instance instMetricSpacePoint [Fact G.HasPosInfEdgeLen] : MetricSpace G.Point where
  toPseudoMetricSpace := G.instPseudoMetricSpacePoint
  eq_of_dist_eq_zero := G.eq_of_dist_eq_zero_point

end RayAndEdgeBounds

section CombIsoIsometry
variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
  {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}

/-- Underlying point map induced by `φ : G₁.CombIso G₂`. -/
noncomputable def CombIso.pointFun (φ : G₁.CombIso G₂) : G₁.Point → G₂.Point
  | .vertex u => .vertex (φ.vEquiv u)
  | .edge e₁ s => by
    classical
    exact if G₂.src (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.src e₁) ∧
        G₂.tgt (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.tgt e₁) then
      .edge (φ.bEdgeEquiv e₁) ⟨s.val, s.property.1, s.property.2.trans_eq (φ.edgeLen_eq e₁).symm⟩
    else .edge (φ.bEdgeEquiv e₁)
      ⟨G₁.edgeLen e₁ - s.val, sub_pos.mpr s.property.2,
        (sub_lt_self _ s.property.1).trans_eq (φ.edgeLen_eq e₁).symm⟩
  | .ray r₁ s => .ray (φ.rayEquiv r₁) s

/-- `φ.pointFun` maps a vertex `.vertex u` to `.vertex (φ.vEquiv u)`. -/
@[simp, grind =] lemma CombIso.pointFun_vertex (φ : G₁.CombIso G₂) (u : V₁) :
    φ.pointFun (.vertex u) = .vertex (φ.vEquiv u) := rfl

/-- `φ.pointFun` maps an interior ray point `.ray r₁ s` to `.ray (φ.rayEquiv r₁) s`. -/
@[simp, grind =] lemma CombIso.pointFun_ray (φ : G₁.CombIso G₂) (r₁ : Ray₁)
    (s : Set.Ioi (0 : ℝ)) : φ.pointFun (.ray r₁ s) = .ray (φ.rayEquiv r₁) s := rfl

/-- `φ.symm.pointFun` is a left inverse to `φ.pointFun`. -/
lemma CombIso.symm_pointFun_left_inv (φ : G₁.CombIso G₂) :
    Function.LeftInverse φ.symm.pointFun φ.pointFun := by
  classical
  have hedge_eq : ∀ {e e' : BEdge₁} (he : e = e') (s : Set.Ioo (0 : ℝ) (G₁.edgeLen e))
      (s' : Set.Ioo (0 : ℝ) (G₁.edgeLen e')), s.val = s'.val →
      (Point.edge e s : G₁.Point) = .edge e' s' := by
    intro e e' he s s' hs; subst he; exact congrArg (Point.edge e) (Subtype.ext hs)
  rintro (u | ⟨e₁, s⟩ | ⟨r₁, s⟩)
  · simp [CombIso.pointFun]
  · dsimp only [CombIso.pointFun]
    split_ifs with hc₁
    · have hc₂ : G₁.src (φ.symm.bEdgeEquiv (φ.bEdgeEquiv e₁)) =
          φ.symm.vEquiv (G₂.src (φ.bEdgeEquiv e₁)) ∧
        G₁.tgt (φ.symm.bEdgeEquiv (φ.bEdgeEquiv e₁)) =
          φ.symm.vEquiv (G₂.tgt (φ.bEdgeEquiv e₁)) := by simp [hc₁.1, hc₁.2]
      dsimp only [CombIso.pointFun]; simp only [hc₂, and_self, ↓reduceIte]
      exact hedge_eq (φ.bEdgeEquiv.symm_apply_apply e₁) _ _ rfl
    · have hc₂ : ¬ (G₁.src (φ.symm.bEdgeEquiv (φ.bEdgeEquiv e₁)) =
          φ.symm.vEquiv (G₂.src (φ.bEdgeEquiv e₁)) ∧
        G₁.tgt (φ.symm.bEdgeEquiv (φ.bEdgeEquiv e₁)) =
          φ.symm.vEquiv (G₂.tgt (φ.bEdgeEquiv e₁))) :=
        fun h ↦ hc₁ (by simpa [Equiv.eq_symm_apply, eq_comm] using h)
      dsimp only [CombIso.pointFun]; simp only [hc₂, ↓reduceIte]
      exact hedge_eq (φ.bEdgeEquiv.symm_apply_apply e₁) _ _ (by dsimp; rw [φ.edgeLen_eq e₁]; ring)
  · simp [CombIso.pointFun]

/-- Canonical point-carrier bijection `G₁.Point ≃ G₂.Point` induced by `φ : G₁.CombIso G₂`. -/
noncomputable def CombIso.pointEquiv (φ : G₁.CombIso G₂) : G₁.Point ≃ G₂.Point where
  toFun := φ.pointFun
  invFun := φ.symm.pointFun
  left_inv := φ.symm_pointFun_left_inv
  right_inv := φ.symm.symm_pointFun_left_inv

/-- Definitional evaluation of `φ.pointEquiv x` as `φ.pointFun x`. -/
lemma CombIso.pointEquiv_def (φ : G₁.CombIso G₂) (x : G₁.Point) :
    φ.pointEquiv x = φ.pointFun x := rfl

/-- The inverse equivalence of `φ.pointEquiv` is `φ.symm.pointEquiv`. -/
@[simp, grind =] lemma CombIso.pointEquiv_symm (φ : G₁.CombIso G₂) :
    φ.pointEquiv.symm = φ.symm.pointEquiv := rfl

/-- `φ.pointEquiv` maps a vertex `.vertex u` to `.vertex (φ.vEquiv u)`. -/
@[simp, grind =] lemma CombIso.pointEquiv_vertex (φ : G₁.CombIso G₂) (u : V₁) :
    φ.pointEquiv (.vertex u) = .vertex (φ.vEquiv u) := rfl

/-- `φ.pointEquiv` maps an interior ray point `.ray r₁ s` to `.ray (φ.rayEquiv r₁) s`. -/
@[simp, grind =] lemma CombIso.pointEquiv_ray (φ : G₁.CombIso G₂) (r₁ : Ray₁)
    (s : Set.Ioi (0 : ℝ)) : φ.pointEquiv (.ray r₁ s) = .ray (φ.rayEquiv r₁) s := rfl

/-- Piecewise orientation-dependent evaluation of `φ.pointEquiv` on an interior bounded-edge point
`.edge e₁ s`. -/
lemma CombIso.pointEquiv_edge [DecidableEq V₂] (φ : G₁.CombIso G₂) (e₁ : BEdge₁)
    (s : Set.Ioo (0 : ℝ) (G₁.edgeLen e₁)) :
    φ.pointEquiv (.edge e₁ s) =
      if G₂.src (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.src e₁) ∧
          G₂.tgt (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.tgt e₁) then
        .edge (φ.bEdgeEquiv e₁) ⟨s.val, s.property.1, s.property.2.trans_eq (φ.edgeLen_eq e₁).symm⟩
      else .edge (φ.bEdgeEquiv e₁)
        ⟨G₁.edgeLen e₁ - s.val, sub_pos.mpr s.property.2,
          (sub_lt_self _ s.property.1).trans_eq (φ.edgeLen_eq e₁).symm⟩ := by
  rw [CombIso.pointEquiv_def]; dsimp only [CombIso.pointFun]; split_ifs <;> rfl

/-- The identity combinatorial isomorphism `CombIso.refl G` induces `Equiv.refl G.Point`. -/
@[simp, grind =] lemma CombIso.refl_pointEquiv {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) : (CombIso.refl G).pointEquiv = Equiv.refl G.Point := by
  ext x; cases x with
  | vertex _ | ray _ _ => rfl
  | edge e s => rw [CombIso.pointEquiv_def]; simp [CombIso.pointFun]

/-- `φ.pointEquiv` intertwines `G₁.rayMap r₁` with `G₂.rayMap (φ.rayEquiv r₁)`. -/
@[simp, grind =] lemma CombIso.pointEquiv_rayMap (φ : G₁.CombIso G₂) (r₁ : Ray₁) (t : ℝ) :
    φ.pointEquiv (G₁.rayMap r₁ t) = G₂.rayMap (φ.rayEquiv r₁) t := by
  by_cases ht : t ≤ 0
  · rw [G₁.rayMap_of_le_zero r₁ ht, G₂.rayMap_of_le_zero _ ht, φ.pointEquiv_vertex, φ.rayOrigin_eq]
  · rw [G₁.rayMap_of_pos r₁ (not_le.mp ht), G₂.rayMap_of_pos _ (not_le.mp ht), φ.pointEquiv_ray]

/-- When `φ` preserves the orientation of bounded edge `e₁`, `φ.pointEquiv` maps `G₁.edgeMap e₁ t`
to `G₂.edgeMap (φ.bEdgeEquiv e₁) t`. -/
lemma CombIso.pointEquiv_edgeMap_of_preserve (φ : G₁.CombIso G₂) (e₁ : BEdge₁)
    (hc : G₂.src (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.src e₁) ∧
      G₂.tgt (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.tgt e₁)) (t : ℝ) :
    φ.pointEquiv (G₁.edgeMap e₁ t) = G₂.edgeMap (φ.bEdgeEquiv e₁) t := by
  by_cases ht0 : t ≤ 0
  · rw [G₁.edgeMap_of_le_zero e₁ ht0, G₂.edgeMap_of_le_zero _ ht0, φ.pointEquiv_vertex, hc.1]
  · by_cases htl : G₁.edgeLen e₁ ≤ t
    · rw [G₁.edgeMap_of_ge_edgeLen e₁ htl,
        G₂.edgeMap_of_ge_edgeLen _ ((φ.edgeLen_eq e₁).trans_le htl), φ.pointEquiv_vertex, hc.2]
    · have h1 := not_le.mp ht0; have h2 := not_le.mp htl
      rw [G₁.edgeMap_of_mem_Ioo e₁ ⟨h1, h2⟩,
        G₂.edgeMap_of_mem_Ioo _ ⟨h1, h2.trans_eq (φ.edgeLen_eq e₁).symm⟩]
      rw [CombIso.pointEquiv_def]; dsimp only [CombIso.pointFun]
      simp only [hc, and_self, ↓reduceIte]

/-- When `φ` reverses the orientation of bounded edge `e₁`, `φ.pointEquiv` maps `G₁.edgeMap e₁ t`
to `G₂.edgeMap (φ.bEdgeEquiv e₁) (G₁.edgeLen e₁ - t)`. -/
lemma CombIso.pointEquiv_edgeMap_of_reverse (φ : G₁.CombIso G₂) (e₁ : BEdge₁)
    (hc : ¬ (G₂.src (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.src e₁) ∧
      G₂.tgt (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.tgt e₁))) (t : ℝ) :
    φ.pointEquiv (G₁.edgeMap e₁ t) = G₂.edgeMap (φ.bEdgeEquiv e₁) (G₁.edgeLen e₁ - t) := by
  have hrev := (φ.endpoints_or e₁).resolve_left hc
  by_cases ht0 : t ≤ 0
  · rw [G₁.edgeMap_of_le_zero e₁ ht0, G₂.edgeMap_of_ge_edgeLen _ (by linarith [φ.edgeLen_eq e₁]),
      φ.pointEquiv_vertex, hrev.2]
  · by_cases htl : G₁.edgeLen e₁ ≤ t
    · rw [G₁.edgeMap_of_ge_edgeLen e₁ htl, G₂.edgeMap_of_le_zero _ (sub_nonpos.mpr htl),
        φ.pointEquiv_vertex, hrev.1]
    · have h1 := not_le.mp ht0; have h2 := not_le.mp htl
      rw [G₁.edgeMap_of_mem_Ioo e₁ ⟨h1, h2⟩, G₂.edgeMap_of_mem_Ioo _
        ⟨sub_pos.mpr h2, (sub_lt_self _ h1).trans_eq (φ.edgeLen_eq e₁).symm⟩]
      rw [CombIso.pointEquiv_def]; dsimp only [CombIso.pointFun]; simp only [hc, ↓reduceIte]

/-- Piecewise orientation-dependent evaluation of `φ.pointEquiv` along `G₁.edgeMap e₁`. -/
lemma CombIso.pointEquiv_edgeMap (φ : G₁.CombIso G₂) [DecidableEq V₂] (e₁ : BEdge₁)
    (t : ℝ) :
    φ.pointEquiv (G₁.edgeMap e₁ t) =
      if G₂.src (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.src e₁) ∧
          G₂.tgt (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.tgt e₁) then
        G₂.edgeMap (φ.bEdgeEquiv e₁) t
      else G₂.edgeMap (φ.bEdgeEquiv e₁) (G₁.edgeLen e₁ - t) := by
  split_ifs with hc
  · exact φ.pointEquiv_edgeMap_of_preserve e₁ hc t
  · exact φ.pointEquiv_edgeMap_of_reverse e₁ hc t

/-- Between walk-preconnected metric multigraphs, `φ.pointEquiv` is distance-nonincreasing. -/
lemma CombIso.dist_pointEquiv_le [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (φ : G₁.CombIso G₂) (x y : G₁.Point) :
    dist (φ.pointEquiv x) (φ.pointEquiv y) ≤ dist x y := by
  classical
  have hb := G₁.abs_sub_le_dist_of_edge_ray_lipschitz
    (f := fun z ↦ dist (φ.pointEquiv x) (φ.pointEquiv z))
    (fun e₁ s _ t _ ↦ by
      rw [dist_comm _ (φ.pointEquiv (G₁.edgeMap e₁ t)),
        dist_comm _ (φ.pointEquiv (G₁.edgeMap e₁ s))]
      refine (abs_dist_sub_le _ _ _).trans ?_
      rw [dist_comm, φ.pointEquiv_edgeMap e₁ s, φ.pointEquiv_edgeMap e₁ t]
      split_ifs
      · exact G₂.dist_edgeMap_le _ s t
      · exact (G₂.dist_edgeMap_le _ _ _).trans_eq
          (by rw [show G₁.edgeLen e₁ - t - (G₁.edgeLen e₁ - s) = -(t - s) by ring, abs_neg]))
    (fun r₁ s _ t _ ↦ by
      rw [dist_comm _ (φ.pointEquiv (G₁.rayMap r₁ t)),
        dist_comm _ (φ.pointEquiv (G₁.rayMap r₁ s))]
      exact (abs_dist_sub_le _ _ _).trans
        (by rw [dist_comm, φ.pointEquiv_rayMap, φ.pointEquiv_rayMap]
            exact G₂.dist_rayMap_le _ s t))
    x y
  simpa [dist_self, abs_of_nonneg dist_nonneg] using hb

/-- Canonical surjective global isometry `G₁.Point ≃ᵢ G₂.Point` induced by a combinatorial
metric-graph isomorphism `φ : G₁.CombIso G₂` between walk-preconnected metric multigraphs. -/
noncomputable def CombIso.toIsometryEquiv [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (φ : G₁.CombIso G₂) : G₁.Point ≃ᵢ G₂.Point where
  toEquiv := φ.pointEquiv
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ le_antisymm (φ.dist_pointEquiv_le x y) <| by
    have h := φ.symm.dist_pointEquiv_le (φ.pointEquiv x) (φ.pointEquiv y)
    rwa [← φ.pointEquiv_symm, φ.pointEquiv.symm_apply_apply, φ.pointEquiv.symm_apply_apply] at h

/-- Definitional evaluation of `φ.toIsometryEquiv x` as `φ.pointEquiv x`. -/
lemma CombIso.toIsometryEquiv_def [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (φ : G₁.CombIso G₂) (x : G₁.Point) : φ.toIsometryEquiv x = φ.pointEquiv x := rfl

/-- The underlying equivalence of `φ.toIsometryEquiv` is `φ.pointEquiv`. -/
@[simp, grind =] lemma CombIso.toIsometryEquiv_toEquiv [Fact G₁.IsPreconnected]
    [Fact G₂.IsPreconnected] (φ : G₁.CombIso G₂) : φ.toIsometryEquiv.toEquiv = φ.pointEquiv := rfl

/-- `CombIso.refl G` induces the identity isometry `IsometryEquiv.refl G.Point`. -/
@[simp, grind =] lemma CombIso.refl_toIsometryEquiv {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] :
    (CombIso.refl G).toIsometryEquiv = IsometryEquiv.refl G.Point := by
  ext x; exact DFunLike.congr_fun (CombIso.refl_pointEquiv G) x

/-- The inverse isometry of `φ.toIsometryEquiv` is `φ.symm.toIsometryEquiv`. -/
@[simp, grind =] lemma CombIso.toIsometryEquiv_symm [Fact G₁.IsPreconnected]
    [Fact G₂.IsPreconnected] (φ : G₁.CombIso G₂) :
    φ.toIsometryEquiv.symm = φ.symm.toIsometryEquiv := by ext x; rfl

/-- `φ.toIsometryEquiv` maps a vertex `.vertex u` to `.vertex (φ.vEquiv u)`. -/
@[simp, grind =] lemma CombIso.toIsometryEquiv_vertex [Fact G₁.IsPreconnected]
    [Fact G₂.IsPreconnected] (φ : G₁.CombIso G₂) (u : V₁) :
    φ.toIsometryEquiv (.vertex u) = .vertex (φ.vEquiv u) := rfl

/-- `φ.toIsometryEquiv` maps an interior ray point `.ray r₁ s` to `.ray (φ.rayEquiv r₁) s`. -/
@[simp, grind =] lemma CombIso.toIsometryEquiv_ray [Fact G₁.IsPreconnected]
    [Fact G₂.IsPreconnected] (φ : G₁.CombIso G₂) (r₁ : Ray₁) (s : Set.Ioi (0 : ℝ)) :
    φ.toIsometryEquiv (.ray r₁ s) = .ray (φ.rayEquiv r₁) s := rfl

/-- `φ.toIsometryEquiv` intertwines `G₁.rayMap r₁` with `G₂.rayMap (φ.rayEquiv r₁)`. -/
@[simp, grind =] lemma CombIso.toIsometryEquiv_rayMap [Fact G₁.IsPreconnected]
    [Fact G₂.IsPreconnected] (φ : G₁.CombIso G₂) (r₁ : Ray₁) (t : ℝ) :
    φ.toIsometryEquiv (G₁.rayMap r₁ t) = G₂.rayMap (φ.rayEquiv r₁) t :=
  φ.pointEquiv_rayMap r₁ t

/-- Piecewise orientation-dependent evaluation of `φ.toIsometryEquiv` along `G₁.edgeMap e₁`. -/
lemma CombIso.toIsometryEquiv_edgeMap [Fact G₁.IsPreconnected]
    [Fact G₂.IsPreconnected] (φ : G₁.CombIso G₂) [DecidableEq V₂] (e₁ : BEdge₁) (t : ℝ) :
    φ.toIsometryEquiv (G₁.edgeMap e₁ t) =
      if G₂.src (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.src e₁) ∧
          G₂.tgt (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.tgt e₁) then
        G₂.edgeMap (φ.bEdgeEquiv e₁) t
      else G₂.edgeMap (φ.bEdgeEquiv e₁) (G₁.edgeLen e₁ - t) :=
  φ.pointEquiv_edgeMap e₁ t

end CombIsoIsometry
end RayEdgeMetricAndIsometry

section OpenClosedCompactSubsets
variable {V BEdge Ray : Type*}

/-- Complement of `G.vertexSet` equals the union of all open bounded edges and open rays. -/
theorem compl_vertexSet (G : MetricGraph V BEdge Ray) :
    G.vertexSetᶜ = (⋃ e : BEdge, G.openEdgeSet e) ∪ (⋃ r : Ray, G.openRaySet r) := by
  have hdisj : Disjoint G.vertexSet
      ((⋃ e : BEdge, G.openEdgeSet e) ∪ (⋃ r : Ray, G.openRaySet r)) :=
    (Set.disjoint_iUnion_right.mpr G.disjoint_vertexSet_openEdgeSet).union_right
      (Set.disjoint_iUnion_right.mpr G.disjoint_vertexSet_openRaySet)
  have huniv : G.vertexSet ∪ ((⋃ e : BEdge, G.openEdgeSet e) ∪ (⋃ r : Ray, G.openRaySet r)) =
      Set.univ := by rw [← Set.union_assoc, ← G.univ_eq_vertexSet_union]
  exact (IsCompl.of_le hdisj.le_bot huniv.ge).compl_eq

section PreconnectedSubsets
variable (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]

/-- Every open bounded edge `G.openEdgeSet e` is open in `G.Point`. -/
theorem isOpen_openEdgeSet (e : BEdge) : IsOpen (G.openEdgeSet e) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨s, rfl⟩
  refine ⟨min s.val (G.edgeLen e -
      s.val), lt_min s.property.1 (sub_pos.mpr s.property.2), fun y hy ↦ ?_⟩
  by_contra hnot
  rw [Metric.mem_ball, dist_comm] at hy
  exact hy.not_ge (G.min_le_dist_edge_of_notMem_openEdgeSet e s hnot)

/-- Every open ray `G.openRaySet r` is open in `G.Point`. -/
theorem isOpen_openRaySet (r : Ray) : IsOpen (G.openRaySet r) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨s, rfl⟩
  refine ⟨s.val, s.property, fun y hy ↦ ?_⟩
  by_contra hnot
  rw [Metric.mem_ball, dist_comm] at hy
  exact hy.not_ge (G.le_dist_ray_of_notMem_openRaySet r s hnot)

/-- The interior bounded-edge map `Point.edge e : (0, ℓ_e) → G.Point` is continuous. -/
theorem continuous_point_edge (e : BEdge) :
    Continuous (Point.edge e : Set.Ioo (0 : ℝ) (G.edgeLen e) → G.Point) := by
  have h : (Point.edge e : Set.Ioo (0 : ℝ) (G.edgeLen e) → G.Point) =
      fun t ↦ G.edgeMap e t.val := funext fun t ↦ (G.edgeMap_coe_Ioo e t).symm
  rw [h]; exact (G.continuous_edgeMap e).comp continuous_subtypeVal

/-- The interior ray map `Point.ray r : (0, +∞) → G.Point` is continuous. -/
theorem continuous_point_ray (r : Ray) :
    Continuous (Point.ray r : Set.Ioi (0 : ℝ) → G.Point) := by
  have h : (Point.ray r : Set.Ioi (0 : ℝ) → G.Point) =
      fun t ↦ G.rayMap r t.val := funext fun t ↦ (G.rayMap_coe_Ioi r t).symm
  rw [h]; exact (G.continuous_rayMap r).comp continuous_subtypeVal

/-- `G.vertexSet` is closed in `G.Point`. -/
theorem isClosed_vertexSet : IsClosed G.vertexSet := by
  rw [← isOpen_compl_iff, G.compl_vertexSet]
  exact (isOpen_iUnion G.isOpen_openEdgeSet).union (isOpen_iUnion G.isOpen_openRaySet)

/-- Every closed bounded edge `G.closedEdgeSet e` is compact. -/
theorem isCompact_closedEdgeSet (e : BEdge) : IsCompact (G.closedEdgeSet e) :=
  isCompact_Icc.image (G.continuous_edgeMap e)

/-- When `BEdge` is finite, `G.compactCore` is compact. -/
theorem isCompact_compactCore [Finite BEdge] : IsCompact G.compactCore :=
  isCompact_iUnion G.isCompact_closedEdgeSet

/-- When `BEdge` is finite, `G.compactCore` is closed in `G.Point`. -/
theorem isClosed_compactCore [Finite BEdge] : IsClosed G.compactCore :=
  G.isCompact_compactCore.isClosed

/-- Every closed bounded edge `G.closedEdgeSet e` is closed under `[Fact G.HasPosInfEdgeLen]`. -/
theorem isClosed_closedEdgeSet [Fact G.HasPosInfEdgeLen] (e : BEdge) :
    IsClosed (G.closedEdgeSet e) :=
  (G.isCompact_closedEdgeSet e).isClosed

/-- Every closed ray `G.closedRaySet r` is closed under `[Fact G.HasPosInfEdgeLen]`. -/
theorem isClosed_closedRaySet [Fact G.HasPosInfEdgeLen] (r : Ray) :
    IsClosed (G.closedRaySet r) := by
  have : CompleteSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  have hrange : Set.range (fun s : Set.Ici (0 : ℝ) ↦ G.rayMap r s.val) = G.closedRaySet r := by
    ext x; simp
  rw [← hrange]
  exact (G.isometry_rayMap_Ici r).isClosedEmbedding.isClosed_range

end PreconnectedSubsets

/-- Any connected, combinatorially compact metric multigraph has a compact point carrier
(`CompactSpace G.Point`). -/
theorem compactSpace_of_isCompactGraph (G : MetricGraph V BEdge Ray) [Fact G.IsConnected]
    [Fact G.IsCompactGraph] : CompactSpace G.Point := by
  obtain ⟨hfinE, hempR⟩ := Fact.out (p := G.IsCompactGraph)
  have hfinV : Finite V := (Fact.out : G.IsConnected).finite_of_finite_edges
  have huniv : (Set.univ : Set G.Point) = G.vertexSet ∪ G.compactCore := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.subset_univ _)
    have hempty : (⋃ r : Ray, G.openRaySet r) = ∅ := Set.iUnion_of_empty _
    rw [G.univ_eq_vertexSet_union, hempty, Set.union_empty] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
      exact Or.inr (G.mem_compactCore_iff.mpr ⟨e, G.openEdgeSet_subset_closedEdgeSet e he⟩)
  exact ⟨huniv ▸ (Set.finite_range Point.vertex).isCompact.union G.isCompact_compactCore⟩

end OpenClosedCompactSubsets

end MetricGraph
