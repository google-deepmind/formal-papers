module

public import PaperLib.Analysis.MetricGraph.BorelMeasure
public import PaperLib.Analysis.MetricGraph.MetricTree
public import PaperLib.Analysis.MetricGraph.TreeConvexity

/-!
# Length Measure on Finite Metric Trees: Metric Segments, Subtrees, and Tubular Growth

This module develops the interaction between the canonical one-dimensional Borel length measure
`MetricGraph.lengthMeasure` and the $\mathbb{R}$-tree geodesic convexity theory on finite metric
trees `G : MetricGraph V BEdge Ray` (`[Fact G.IsMetricTree]`):

1. **Finite-measure, positivity, and edge parameterization helpers**:
   `isFiniteMeasure_lengthMeasure_of_isMetricTree`,
   `instIsFiniteMeasureLengthMeasureOfIsMetricTree`, `lengthMeasure_ne_top`,
   `lengthMeasure_real_univ_pos_of_nonempty`, and `pointAtDist_src_tgt_eq_edgeMap`.
2. **Exact metric-segment length measure**: `lengthMeasure_metricSegment` and
   `lengthMeasure_real_metricSegment`, proved via leaf-peeling induction
   `IsMetricTree.induction` and lifted to arbitrary universes via `IsMetricTree.exists_combIso_fin`.
3. **Positivity and subset rigidity for connected subtrees**:
   `lengthMeasure_pos_of_isPreconnected_nontrivial`,
   `lengthMeasure_real_pos_of_isPreconnected_nontrivial`,
   `lengthMeasure_diff_pos_of_isPreconnected_nontrivial`,
   `lengthMeasure_real_diff_pos_of_isPreconnected_nontrivial`, and
   `eq_of_isClosed_isConnected_subset_lengthMeasure_eq`.
4. **Tubular neighborhoods, Lipschitz growth, generalized right-inverses, and bridge growth**:
   `isGeodesicallyConvex_infDist_le`, `isClosed_infDist_le`, `isPreconnected_infDist_le`,
   `isConnected_inter_infDist_le`, `lengthMeasure_real_inter_infDist_le_sdiff_le`,
   `lipschitzWith_lengthMeasure_real_inter_infDist_le`,
   `continuousOn_lengthMeasure_real_inter_infDist_le`,
   `monotoneOn_lengthMeasure_real_inter_infDist_le`, `exists_monotone_rightInverse_Icc`,
   `exists_antitone_rightInverse_Icc`, and `inter_infDist_le_eq_union_bridge_segment`.
5. **Intermediate-length subtree existence**:
   `exists_isClosed_isConnected_lengthMeasure_real_eq`.
6. **Positive and negative nontrivial witnesses**: witnesses on `segmentGraph 3`, `trivialTree`,
   and `cycleGraph 1`.

## Main declarations

- `MetricGraph.isFiniteMeasure_lengthMeasure_of_isMetricTree`,
  `MetricGraph.instIsFiniteMeasureLengthMeasureOfIsMetricTree`,
  `MetricGraph.lengthMeasure_ne_top`, `MetricGraph.lengthMeasure_real_univ_pos_of_nonempty`,
  `MetricGraph.pointAtDist_src_tgt_eq_edgeMap`
- `MetricGraph.lengthMeasure_metricSegment`, `MetricGraph.lengthMeasure_real_metricSegment`
- `MetricGraph.lengthMeasure_pos_of_isPreconnected_nontrivial`,
  `MetricGraph.lengthMeasure_real_pos_of_isPreconnected_nontrivial`,
  `MetricGraph.lengthMeasure_diff_pos_of_isPreconnected_nontrivial`,
  `MetricGraph.lengthMeasure_real_diff_pos_of_isPreconnected_nontrivial`,
  `MetricGraph.eq_of_isClosed_isConnected_subset_lengthMeasure_eq`
- `MetricGraph.isGeodesicallyConvex_infDist_le`, `MetricGraph.isClosed_infDist_le`,
  `MetricGraph.isPreconnected_infDist_le`, `MetricGraph.isConnected_inter_infDist_le`,
  `MetricGraph.lengthMeasure_real_inter_infDist_le_sdiff_le`,
  `MetricGraph.lipschitzWith_lengthMeasure_real_inter_infDist_le`,
  `MetricGraph.continuousOn_lengthMeasure_real_inter_infDist_le`,
  `MetricGraph.monotoneOn_lengthMeasure_real_inter_infDist_le`,
  `MetricGraph.exists_monotone_rightInverse_Icc`,
  `MetricGraph.exists_antitone_rightInverse_Icc`,
  `MetricGraph.inter_infDist_le_eq_union_bridge_segment`
- `MetricGraph.exists_isClosed_isConnected_lengthMeasure_real_eq`
- `MetricGraph.segmentGraph_three_treeMeasure_witness`,
  `MetricGraph.segmentGraph_three_bridge_tubular_witness`,
  `MetricGraph.trivialTree_treeMeasure_witness`,
  `MetricGraph.cycleGraph_one_not_tree_metricSegment_witness`

## References

* Thu-Le Tran, Cao Minh Quang, Nguyen Chi Tam, Kien Trung Nguyen, *A Crawling Metric on the
  Space of Subtrees of a Tree*, arXiv:2610.24448 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MetricGraph

open MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Finite-Measure, Positivity, and Edge Parameterization Helpers -/

section BasicHelpers

variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)

/-- On any walk-preconnected metric multigraph satisfying `G.IsMetricTree`, the canonical length
measure `G.lengthMeasure` is a finite measure. -/
theorem isFiniteMeasure_lengthMeasure_of_isMetricTree [Fact G.IsPreconnected]
    (hT : G.IsMetricTree) : IsFiniteMeasure G.lengthMeasure := by
  have := hT.finite_bEdge
  have := hT.isEmpty_ray
  infer_instance

/-- Every finite metric tree (`[Fact G.IsMetricTree]`) has finite length measure. -/
instance instIsFiniteMeasureLengthMeasureOfIsMetricTree [Fact G.IsMetricTree] :
    IsFiniteMeasure G.lengthMeasure :=
  G.isFiniteMeasure_lengthMeasure_of_isMetricTree Fact.out

/-- On any finite metric tree, every subset has finite `G.lengthMeasure` (`≠ ∞`). -/
theorem lengthMeasure_ne_top [Fact G.IsMetricTree] (s : Set G.Point) :
    G.lengthMeasure s ≠ ∞ :=
  measure_ne_top G.lengthMeasure s

/-- Every finite metric tree with at least one bounded edge has strictly positive total length. -/
theorem lengthMeasure_real_univ_pos_of_nonempty [Fact G.IsMetricTree] [Nonempty BEdge] :
    0 < G.lengthMeasure.real Set.univ := by
  have hT : G.IsMetricTree := Fact.out
  have := hT.finite_bEdge
  have := hT.isEmpty_ray
  cases nonempty_fintype BEdge
  rw [G.lengthMeasure_real_univ]
  exact Finset.sum_pos (fun e _ ↦ G.edgeLen_pos e) Finset.univ_nonempty

/-- Along any bounded edge `e` of an $\mathbb{R}$-tree metric multigraph,
`Metric.IsRealTree.pointAtDist` between `.vertex (G.src e)` and `.vertex (G.tgt e)` coincides
with `G.edgeMap e`. -/
theorem pointAtDist_src_tgt_eq_edgeMap [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    [Metric.IsRealTree G.Point] (e : BEdge) {t : ℝ} (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    Metric.IsRealTree.pointAtDist (.vertex (G.src e)) (.vertex (G.tgt e))
        ⟨t, ht.1, (G.dist_src_tgt_eq_edgeLen_of_isRealTree e).symm ▸ ht.2⟩ =
      G.edgeMap e t := by
  have hseg : G.edgeMap e t ∈
      Metric.metricSegment G.Point (.vertex (G.src e)) (.vertex (G.tgt e)) := by
    rw [G.metricSegment_src_tgt_eq_closedEdgeSet e]
    exact ⟨t, ht, rfl⟩
  have hdist : dist (Point.vertex (G.src e) : G.Point) (G.edgeMap e t) = t := by
    have h := G.dist_edgeMap_eq_abs_sub_of_isRealTree e
      (Set.left_mem_Icc.mpr (G.edgeLen_nonneg e)) ht
    rwa [G.edgeMap_zero e, sub_zero, abs_of_nonneg ht.1] at h
  exact (Metric.IsRealTree.eq_pointAtDist_of_mem_metricSegment hseg hdist).symm

end BasicHelpers

/-! ### 2. Length Measure of Metric Segments -/

section MetricSegmentMeasure

private lemma measurableSet_metricSegment {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (x y : X) :
    MeasurableSet (Metric.metricSegment X x y) := by
  have hclosed : IsClosed (Metric.metricSegment X x y) := by
    change IsClosed ((fun z : X ↦ dist x z + dist z y) ⁻¹' {dist x y})
    exact isClosed_singleton.preimage (by fun_prop)
  exact hclosed.measurableSet

private lemma icc_mem_metricSegment_iff' {L : ℝ} {a b z : Set.Icc (0 : ℝ) L}
    (hab : a.val ≤ b.val) :
    z ∈ Metric.metricSegment (Set.Icc (0 : ℝ) L) a b ↔ a.val ≤ z.val ∧ z.val ≤ b.val := by
  rw [Metric.mem_metricSegment_iff]
  change dist a.val z.val + dist z.val b.val = dist a.val b.val ↔ _
  simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · by_contra hlt; push Not at hlt; rw [abs_of_pos (sub_pos.mpr hlt)] at h
    linarith [neg_le_abs (z.val - b.val)]
  · by_contra hlt; push Not at hlt; rw [abs_of_pos (sub_pos.mpr hlt)] at h
    linarith [neg_le_abs (a.val - z.val)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2)]; ring

private lemma segmentGraph_metricSegment_eq_image_Icc (L : ℝ) (hL : 0 < L)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 L) (hb : b ∈ Set.Icc 0 L) (hab : a ≤ b) :
    Metric.metricSegment (segmentGraph L hL).Point
        ((segmentGraph L hL).edgeMap () a) ((segmentGraph L hL).edgeMap () b) =
      (segmentGraph L hL).edgeMap () '' Set.Icc a b := by
  let e := segmentGraphIccIsometryEquiv L hL
  have him := e.symm.image_metricSegment
    (e ((segmentGraph L hL).edgeMap () a)) (e ((segmentGraph L hL).edgeMap () b))
  simp only [IsometryEquiv.symm_apply_apply] at him
  have hae : (e ((segmentGraph L hL).edgeMap () a)).val = a :=
    segmentGraphIccIsometryEquiv_edgeMap L hL ha
  have hbe : (e ((segmentGraph L hL).edgeMap () b)).val = b :=
    segmentGraphIccIsometryEquiv_edgeMap L hL hb
  have hicc : Metric.metricSegment (Set.Icc (0 : ℝ) L)
      (e ((segmentGraph L hL).edgeMap () a)) (e ((segmentGraph L hL).edgeMap () b)) =
      {z : Set.Icc (0 : ℝ) L | a ≤ z.val ∧ z.val ≤ b} := by
    ext z; rw [icc_mem_metricSegment_iff' (by linarith : (e _).val ≤ (e _).val), hae, hbe]; rfl
  rw [← him, hicc]; ext z; constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; exact ⟨t.val, ⟨ht1, ht2⟩, rfl⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; exact ⟨⟨t, ha.1.trans ht1, ht2.trans hb.2⟩, ⟨ht1, ht2⟩, rfl⟩

private lemma lengthMeasure_segmentGraph_metricSegment (L : ℝ) (hL : 0 < L)
    (x y : (segmentGraph L hL).Point) :
    (segmentGraph L hL).lengthMeasure (Metric.metricSegment (segmentGraph L hL).Point x y) =
      ENNReal.ofReal (dist x y) := by
  let e := segmentGraphIccIsometryEquiv L hL
  wlog hxy : (e x).val ≤ (e y).val generalizing x y
  · rw [Metric.metricSegment_comm, dist_comm]; exact this y x (le_of_not_ge hxy)
  have hx_eq : (segmentGraph L hL).edgeMap () (e x).val = x := e.symm_apply_apply x
  have hy_eq : (segmentGraph L hL).edgeMap () (e y).val = y := e.symm_apply_apply y
  have hseg := segmentGraph_metricSegment_eq_image_Icc L hL (e x).property (e y).property hxy
  rw [hx_eq, hy_eq] at hseg
  rw [hseg, lengthMeasure_segmentGraph_image_Icc hL (e x).property.1 (e y).property.2]
  rw [← e.dist_eq x y, Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hxy)]

private lemma pointedWedgeRayless_point_mem_range_inl_or_inr {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (v₀ : V) (L : ℝ) (hL : 0 < L)
    (z : (G.pointedWedgeRayless (segmentGraph L hL) v₀ false).Point) :
    z ∈ Set.range (G.pointedWedgeRaylessInl (segmentGraph L hL) v₀ false) ∨
      z ∈ Set.range (G.pointedWedgeRaylessInr (segmentGraph L hL) v₀ false) := by
  let φ := G.pointedWedgeRaylessCombIso (segmentGraph L hL) v₀ false
  rcases pointedWedge_point_mem_range_inl_or_inr G (segmentGraph L hL) v₀ false
      (φ.pointEquiv z) with ⟨a, ha⟩ | ⟨b, hb⟩
  · refine Or.inl ⟨a, ?_⟩
    rw [pointedWedgeRaylessInl_def, ha, φ.pointEquiv.symm_apply_apply]
  · refine Or.inr ⟨b, ?_⟩
    rw [pointedWedgeRaylessInr_def, hb, φ.pointEquiv.symm_apply_apply]

private lemma lengthMeasure_pointedWedgeRayless_segmentGraph_metricSegment {V BEdge : Type}
    (G : MetricGraph V BEdge Empty) (hT : G.IsMetricTree)
    (ih : ∀ [Fact G.IsPreconnected], ∀ x y : G.Point,
      G.lengthMeasure (Metric.metricSegment G.Point x y) = ENNReal.ofReal (dist x y))
    (v₀ : V) (L : ℝ) (hL : 0 < L)
    [Fact (G.pointedWedgeRayless (segmentGraph L hL) v₀ false).IsPreconnected]
    (x y : (G.pointedWedgeRayless (segmentGraph L hL) v₀ false).Point) :
    (G.pointedWedgeRayless (segmentGraph L hL) v₀ false).lengthMeasure
        (Metric.metricSegment (G.pointedWedgeRayless (segmentGraph L hL) v₀ false).Point x y) =
      ENNReal.ofReal (dist x y) := by
  have hGpre : Fact G.IsPreconnected := ⟨hT.isPreconnected⟩
  have hGpos : Fact G.HasPosInfEdgeLen := ⟨hT.hasPosInfEdgeLen⟩
  let W := G.pointedWedgeRayless (segmentGraph L hL) v₀ false
  let inl := G.pointedWedgeRaylessInl (segmentGraph L hL) v₀ false
  let inr := G.pointedWedgeRaylessInr (segmentGraph L hL) v₀ false
  have hinl : Isometry inl := isometry_pointedWedgeRaylessInl G (segmentGraph L hL) v₀ false
  have hinr : Isometry inr := isometry_pointedWedgeRaylessInr G (segmentGraph L hL) v₀ false
  have hbase : ∀ a b : W.Point,
      W.lengthMeasure (Metric.metricSegment W.Point a b) =
        G.lengthMeasure (inl ⁻¹' Metric.metricSegment W.Point a b) +
          (segmentGraph L hL).lengthMeasure (inr ⁻¹' Metric.metricSegment W.Point a b) :=
    fun a b ↦ by
      rw [pointedWedgeRayless_lengthMeasure G (segmentGraph L hL) v₀ false, add_apply,
        Measure.map_apply hinl.continuous.measurable (measurableSet_metricSegment a b),
        Measure.map_apply hinr.continuous.measurable (measurableSet_metricSegment a b)]
  have hll : ∀ x₁ y₁ : G.Point,
      W.lengthMeasure (Metric.metricSegment W.Point (inl x₁) (inl y₁)) =
        ENNReal.ofReal (dist (inl x₁) (inl y₁)) := fun x₁ y₁ ↦ by
    have hpre_l : inl ⁻¹' Metric.metricSegment W.Point (inl x₁) (inl y₁) =
        Metric.metricSegment G.Point x₁ y₁ := by
      ext w; change inl w ∈ Metric.metricSegment W.Point (inl x₁) (inl y₁) ↔ _
      rw [Metric.mem_metricSegment_iff, Metric.mem_metricSegment_iff,
        hinl.dist_eq, hinl.dist_eq, hinl.dist_eq]
    have hpre_r : inr ⁻¹' Metric.metricSegment W.Point (inl x₁) (inl y₁) ⊆ {.vertex false} := by
      intro u hu; change inr u ∈ Metric.metricSegment W.Point (inl x₁) (inl y₁) at hu
      rw [Metric.mem_metricSegment_iff, dist_comm (inr u) (inl y₁)] at hu
      rw [dist_pointedWedgeRaylessInl_pointedWedgeRaylessInr,
        dist_pointedWedgeRaylessInl_pointedWedgeRaylessInr, hinl.dist_eq] at hu
      have htri := dist_triangle x₁ (.vertex v₀) y₁
      have hd0 : dist (Point.vertex false : (segmentGraph L hL).Point) u = 0 := by
        linarith [dist_nonneg (x := (Point.vertex false : (segmentGraph L hL).Point)) (y := u),
          dist_comm (Point.vertex v₀ : G.Point) y₁]
      exact Set.mem_singleton_iff.mpr (dist_eq_zero.mp hd0).symm
    have hzero :=
      measure_mono_null hpre_r ((segmentGraph L hL).lengthMeasure_singleton (.vertex false))
    rw [hbase, hpre_l, hzero, add_zero, ih x₁ y₁, hinl.dist_eq]
  have hrr : ∀ x₂ y₂ : (segmentGraph L hL).Point,
      W.lengthMeasure (Metric.metricSegment W.Point (inr x₂) (inr y₂)) =
        ENNReal.ofReal (dist (inr x₂) (inr y₂)) := fun x₂ y₂ ↦ by
    have hpre_l : inl ⁻¹' Metric.metricSegment W.Point (inr x₂) (inr y₂) ⊆ {.vertex v₀} := by
      intro w hw; change inl w ∈ Metric.metricSegment W.Point (inr x₂) (inr y₂) at hw
      rw [Metric.mem_metricSegment_iff, dist_comm (inr x₂) (inl w)] at hw
      rw [dist_pointedWedgeRaylessInl_pointedWedgeRaylessInr,
        dist_pointedWedgeRaylessInl_pointedWedgeRaylessInr, hinr.dist_eq] at hw
      have htri := dist_triangle x₂ (.vertex false) y₂
      have hd0 : dist w (Point.vertex v₀ : G.Point) = 0 := by
        linarith [dist_nonneg (x := w) (y := (Point.vertex v₀ : G.Point)),
          dist_comm (Point.vertex false : (segmentGraph L hL).Point) x₂]
      exact Set.mem_singleton_iff.mpr (dist_eq_zero.mp hd0)
    have hpre_r : inr ⁻¹' Metric.metricSegment W.Point (inr x₂) (inr y₂) =
        Metric.metricSegment (segmentGraph L hL).Point x₂ y₂ := by
      ext u; change inr u ∈ Metric.metricSegment W.Point (inr x₂) (inr y₂) ↔ _
      rw [Metric.mem_metricSegment_iff, Metric.mem_metricSegment_iff,
        hinr.dist_eq, hinr.dist_eq, hinr.dist_eq]
    have hzero := measure_mono_null hpre_l (G.lengthMeasure_singleton (.vertex v₀))
    rw [hbase, hzero, zero_add, hpre_r, lengthMeasure_segmentGraph_metricSegment, hinr.dist_eq]
  have hlr : ∀ (x₁ : G.Point) (y₂ : (segmentGraph L hL).Point),
      W.lengthMeasure (Metric.metricSegment W.Point (inl x₁) (inr y₂)) =
        ENNReal.ofReal (dist (inl x₁) (inr y₂)) := fun x₁ y₂ ↦ by
    have h12 : dist (inl x₁) (inr y₂) = dist x₁ (.vertex v₀) + dist (.vertex false) y₂ :=
      dist_pointedWedgeRaylessInl_pointedWedgeRaylessInr G (segmentGraph L hL) v₀ false x₁ y₂
    have hpre_l : inl ⁻¹' Metric.metricSegment W.Point (inl x₁) (inr y₂) =
        Metric.metricSegment G.Point x₁ (.vertex v₀) := by
      ext w; change inl w ∈ Metric.metricSegment W.Point (inl x₁) (inr y₂) ↔ _
      rw [Metric.mem_metricSegment_iff, Metric.mem_metricSegment_iff, hinl.dist_eq,
        dist_pointedWedgeRaylessInl_pointedWedgeRaylessInr, h12]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hpre_r : inr ⁻¹' Metric.metricSegment W.Point (inl x₁) (inr y₂) =
        Metric.metricSegment (segmentGraph L hL).Point (.vertex false) y₂ := by
      ext u; change inr u ∈ Metric.metricSegment W.Point (inl x₁) (inr y₂) ↔ _
      rw [Metric.mem_metricSegment_iff, Metric.mem_metricSegment_iff,
        dist_pointedWedgeRaylessInl_pointedWedgeRaylessInr, hinr.dist_eq, h12]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hbase, hpre_l, hpre_r, ih x₁ (.vertex v₀), lengthMeasure_segmentGraph_metricSegment,
      ← ENNReal.ofReal_add dist_nonneg dist_nonneg, h12]
  rcases pointedWedgeRayless_point_mem_range_inl_or_inr G v₀ L hL x with ⟨x₁, rfl⟩ | ⟨x₂, rfl⟩ <;>
    rcases pointedWedgeRayless_point_mem_range_inl_or_inr G v₀ L hL y with
      ⟨y₁, rfl⟩ | ⟨y₂, rfl⟩
  · exact hll x₁ y₁
  · exact hlr x₁ y₂
  · rw [Metric.metricSegment_comm, dist_comm]; exact hlr y₁ x₂
  · exact hrr x₂ y₂

private lemma lengthMeasure_metricSegment_type {V BEdge Ray : Type}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (hT : G.IsMetricTree)
    (x y : G.Point) :
    G.lengthMeasure (Metric.metricSegment G.Point x y) = ENNReal.ofReal (dist x y) := by
  have hmain : ∀ [Fact G.IsPreconnected],
      ∀ x y : G.Point, G.lengthMeasure (Metric.metricSegment G.Point x y) =
        ENNReal.ofReal (dist x y) :=
    IsMetricTree.induction
      (P := fun H ↦ ∀ [Fact H.IsPreconnected],
        ∀ x y : H.Point, H.lengthMeasure (Metric.metricSegment H.Point x y) =
          ENNReal.ofReal (dist x y))
      (by
        intro _ x y
        rw [trivialTree_point_eq_vertex x, trivialTree_point_eq_vertex y, dist_self,
          ENNReal.ofReal_zero, lengthMeasure_trivialTree, FunLike.coe_zero, Pi.zero_apply])
      (fun {V BEdge} H hH ih v₀ L hL ↦ by
        intro inst a b
        revert inst a b
        rw [H.attachLeafSegment_def v₀ L hL]
        intro inst a b
        exact lengthMeasure_pointedWedgeRayless_segmentGraph_metricSegment
          H hH (fun {_} ↦ ih) v₀ L hL a b)
      (by
        intro V₁ E₁ R₁ V₂ E₂ R₂ G₁ G₂ φ ih _ a b
        have hPre₁ : Fact G₁.IsPreconnected := ⟨φ.isPreconnected_iff.mpr Fact.out⟩
        let Φ := φ.toIsometryEquiv
        have him : Metric.metricSegment G₂.Point a b =
            Φ '' Metric.metricSegment G₁.Point (Φ.symm a) (Φ.symm b) := by
          rw [Φ.image_metricSegment, Φ.apply_symm_apply, Φ.apply_symm_apply]
        rw [him, φ.lengthMeasure_image, ih, Φ.symm.dist_eq])
      hT
  exact hmain x y

/-- On any finite metric tree, the length measure of the metric segment `[x, y]` equals
`ENNReal.ofReal (dist x y)`. -/
theorem lengthMeasure_metricSegment {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fact G.IsMetricTree] (x y : G.Point) :
    G.lengthMeasure (Metric.metricSegment G.Point x y) = ENNReal.ofReal (dist x y) := by
  obtain ⟨G₀, hT₀, ⟨φ⟩⟩ := (Fact.out : G.IsMetricTree).exists_combIso_fin
  have : Fact G₀.IsPreconnected := ⟨hT₀.isPreconnected⟩
  let Φ := φ.toIsometryEquiv
  have him : Metric.metricSegment G.Point x y =
      Φ '' Metric.metricSegment G₀.Point (Φ.symm x) (Φ.symm y) := by
    rw [Φ.image_metricSegment, Φ.apply_symm_apply, Φ.apply_symm_apply]
  rw [him, φ.lengthMeasure_image, lengthMeasure_metricSegment_type G₀ hT₀, Φ.symm.dist_eq]

/-- On any finite metric tree, the real-valued length measure of the metric segment `[x, y]`
equals `dist x y`. -/
@[grind =]
theorem lengthMeasure_real_metricSegment {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fact G.IsMetricTree] (x y : G.Point) :
    G.lengthMeasure.real (Metric.metricSegment G.Point x y) = dist x y := by
  rw [Measure.real_def, G.lengthMeasure_metricSegment x y, ENNReal.toReal_ofReal dist_nonneg]

end MetricSegmentMeasure

/-! ### 3. Positivity and Subset Rigidity for Connected Subtrees -/

section PositivityAndRigidity

variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree]

private lemma metricSegment_subset_of_mem_metricSegment {T : Type*} [MetricSpace T]
    {x y z : T} (hz : z ∈ Metric.metricSegment T x y) :
    Metric.metricSegment T x z ⊆ Metric.metricSegment T x y := by
  intro w hw
  rw [Metric.mem_metricSegment_iff] at hw hz ⊢
  have h1 := dist_triangle x w y
  have h2 := dist_triangle w z y
  linarith

/-- Any nontrivial preconnected subset of a finite metric tree has strictly positive
`lengthMeasure`. -/
theorem lengthMeasure_pos_of_isPreconnected_nontrivial {X : Set G.Point}
    (hX : _root_.IsPreconnected X) (hX_nt : X.Nontrivial) : 0 < G.lengthMeasure X := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hX_nt
  have hseg : Metric.metricSegment G.Point x y ⊆ X :=
    (Metric.IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
      (Metric.IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp hX)) x hx y hy
  have hpos : 0 < G.lengthMeasure (Metric.metricSegment G.Point x y) := by
    rw [G.lengthMeasure_metricSegment x y, ENNReal.ofReal_pos]
    exact dist_pos.mpr hxy
  exact hpos.trans_le (measure_mono hseg)

/-- Any nontrivial preconnected subset of a finite metric tree has strictly positive real-valued
length measure. -/
theorem lengthMeasure_real_pos_of_isPreconnected_nontrivial {X : Set G.Point}
    (hX : _root_.IsPreconnected X) (hX_nt : X.Nontrivial) : 0 < G.lengthMeasure.real X := by
  rw [Measure.real_def]
  exact ENNReal.toReal_pos (G.lengthMeasure_pos_of_isPreconnected_nontrivial hX hX_nt).ne'
    (G.lengthMeasure_ne_top X)

/-- If `X` is a nontrivial preconnected subset of a finite metric tree and `Y` is closed with
`X \ Y` nonempty, then `X \ Y` has strictly positive `lengthMeasure`. -/
theorem lengthMeasure_diff_pos_of_isPreconnected_nontrivial {X Y : Set G.Point}
    (hX : _root_.IsPreconnected X) (hX_nt : X.Nontrivial) (hY : IsClosed Y)
    (hne : (X \ Y).Nonempty) : 0 < G.lengthMeasure (X \ Y) := by
  obtain ⟨x, hxX, hxY⟩ := hne
  obtain ⟨y, hyX, hyx⟩ := hX_nt.exists_ne x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hY.isOpen_compl x hxY
  set δ := min (ε / 2) (dist x y)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (dist_pos.mpr hyx.symm)
  have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  set z := Metric.IsRealTree.pointAtDist x y ⟨δ, hδ_pos.le, min_le_right _ _⟩
  have hseg_xy : Metric.metricSegment G.Point x y ⊆ X :=
    (Metric.IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
      (Metric.IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp hX)) x hxX y hyX
  have hsub : Metric.metricSegment G.Point x z ⊆ X \ Y := fun w hw ↦ by
    refine ⟨hseg_xy (metricSegment_subset_of_mem_metricSegment
      (Metric.IsRealTree.pointAtDist_mem_metricSegment x y _) hw), fun hwY ↦ ?_⟩
    have hw_mem := Metric.mem_metricSegment_iff.mp hw
    have hxz : dist x z = δ := Metric.IsRealTree.dist_left_pointAtDist x y _
    exact hball (show dist w x < ε by rw [dist_comm]; linarith [dist_nonneg (x := w) (y := z)]) hwY
  have hpos : 0 < G.lengthMeasure (Metric.metricSegment G.Point x z) := by
    rw [G.lengthMeasure_metricSegment x z, Metric.IsRealTree.dist_left_pointAtDist,
      ENNReal.ofReal_pos]
    exact hδ_pos
  exact hpos.trans_le (measure_mono hsub)

/-- If `X` is a nontrivial preconnected subset of a finite metric tree and `Y` is closed with
`X \ Y` nonempty, then `X \ Y` has strictly positive real-valued length measure. -/
theorem lengthMeasure_real_diff_pos_of_isPreconnected_nontrivial {X Y : Set G.Point}
    (hX : _root_.IsPreconnected X) (hX_nt : X.Nontrivial) (hY : IsClosed Y)
    (hne : (X \ Y).Nonempty) : 0 < G.lengthMeasure.real (X \ Y) := by
  rw [Measure.real_def]
  exact ENNReal.toReal_pos
    (G.lengthMeasure_diff_pos_of_isPreconnected_nontrivial hX hX_nt hY hne).ne'
    (G.lengthMeasure_ne_top _)

/-- Subset rigidity for subtrees: if `Y ⊆ X` are closed connected subsets of a finite metric tree
with `G.lengthMeasure.real X ≤ G.lengthMeasure.real Y`, then `Y = X`. -/
theorem eq_of_isClosed_isConnected_subset_lengthMeasure_eq {X Y : Set G.Point}
    (hX_cl : IsClosed X) (hX_conn : _root_.IsConnected X)
    (hY_cl : IsClosed Y) (hY_conn : _root_.IsConnected Y)
    (hYX : Y ⊆ X) (hle : G.lengthMeasure.real X ≤ G.lengthMeasure.real Y) : Y = X := by
  rcases X.subsingleton_or_nontrivial with hX_sub | hX_nt
  · refine Set.Subset.antisymm hYX fun z hz ↦ ?_
    obtain ⟨y, hy⟩ := hY_conn.nonempty
    exact (hX_sub hz (hYX hy)).symm ▸ hy
  · by_contra hne
    have hdiff : (X \ Y).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hne (Set.Subset.antisymm hYX hempty)
    have hpos := G.lengthMeasure_real_diff_pos_of_isPreconnected_nontrivial
      hX_conn.isPreconnected hX_nt hY_cl hdiff
    have hunion : X = Y ∪ (X \ Y) := (Set.union_sdiff_cancel hYX).symm
    have hmeas : G.lengthMeasure X = G.lengthMeasure Y + G.lengthMeasure (X \ Y) := by
      conv_lhs => rw [hunion]
      exact measure_union disjoint_sdiff_self_right (hX_cl.measurableSet.diff hY_cl.measurableSet)
    have hreal : G.lengthMeasure.real X =
        G.lengthMeasure.real Y + G.lengthMeasure.real (X \ Y) := by
      simp only [Measure.real_def, hmeas]
      exact ENNReal.toReal_add (G.lengthMeasure_ne_top Y) (G.lengthMeasure_ne_top (X \ Y))
    linarith

end PositivityAndRigidity

/-! ### 4. Tubular Neighborhoods, Lipschitz Bounds, Right-Inverses, and Bridge Growth -/

section TubularAndRightInverse

section TreeTubular

variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree]

/-- Every closed tubular neighborhood `{z | Metric.infDist z X ≤ r}` of a nonempty compact
connected subset `X` of a finite metric tree is geodesically convex. -/
theorem isGeodesicallyConvex_infDist_le {X : Set G.Point} (hX_comp : IsCompact X)
    (hX_conn : _root_.IsConnected X) (r : ℝ) :
    Metric.IsGeodesicallyConvex {z : G.Point | Metric.infDist z X ≤ r} := by
  rw [Metric.IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment]
  intro a ha b hb w hw
  obtain ⟨c₀, t₁, t₂, -, ht₁, ht₁₂, ht₂, hform, -, -⟩ :=
    Metric.IsRealTree.infDist_metricSegment_formula hX_comp hX_conn a b
  have ha_eq : a = Metric.IsRealTree.pointAtDist a b ⟨0, le_rfl, dist_nonneg⟩ :=
    Metric.IsRealTree.eq_pointAtDist_of_mem_metricSegment (Metric.left_mem_metricSegment a b)
      (dist_self a)
  have hb_eq : b = Metric.IsRealTree.pointAtDist a b ⟨dist a b, dist_nonneg, le_rfl⟩ :=
    Metric.IsRealTree.eq_pointAtDist_of_mem_metricSegment (Metric.right_mem_metricSegment a b) rfl
  have hfa : Metric.infDist a X = c₀ + t₁ := by
    conv_lhs => rw [ha_eq]
    rw [hform 0 ⟨le_rfl, dist_nonneg⟩, sub_zero, max_eq_left (by linarith : 0 - t₂ ≤ 0),
      max_eq_left ht₁]
  have hfb : Metric.infDist b X = c₀ + (dist a b - t₂) := by
    conv_lhs => rw [hb_eq]
    rw [hform (dist a b) ⟨dist_nonneg, le_rfl⟩, max_eq_right (by linarith : 0 ≤ dist a b - t₂),
      max_eq_right (by linarith)]
  have htw : dist a w ∈ Set.Icc 0 (dist a b) :=
    ⟨dist_nonneg, by linarith [Metric.mem_metricSegment_iff.mp hw, dist_nonneg (x := w) (y := b)]⟩
  have hw_eq : w = Metric.IsRealTree.pointAtDist a b ⟨dist a w, htw⟩ :=
    Metric.IsRealTree.eq_pointAtDist_of_mem_metricSegment hw rfl
  change Metric.infDist w X ≤ r; conv_lhs => rw [hw_eq]
  rw [hform (dist a w) htw]
  change Metric.infDist a X ≤ r at ha; change Metric.infDist b X ≤ r at hb
  have hmax : max (t₁ - dist a w) (max 0 (dist a w - t₂)) ≤ max t₁ (dist a b - t₂) :=
    max_le (le_max_of_le_left (by linarith [htw.1]))
      (max_le (le_max_of_le_left ht₁) (le_max_of_le_right (by linarith [htw.2])))
  rcases le_max_iff.mp hmax with h | h <;> linarith

/-- Every closed tubular neighborhood `{z | Metric.infDist z X ≤ r}` is closed. -/
theorem isClosed_infDist_le (X : Set G.Point) (r : ℝ) :
    IsClosed {z : G.Point | Metric.infDist z X ≤ r} :=
  isClosed_Iic.preimage (Metric.continuous_infDist_pt X)

/-- Every closed tubular neighborhood `{z | Metric.infDist z X ≤ r}` of a nonempty compact
connected subset `X` of a finite metric tree is preconnected. -/
theorem isPreconnected_infDist_le {X : Set G.Point} (hX_comp : IsCompact X)
    (hX_conn : _root_.IsConnected X) (r : ℝ) :
    _root_.IsPreconnected {z : G.Point | Metric.infDist z X ≤ r} :=
  Metric.IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mpr
    (G.isGeodesicallyConvex_infDist_le hX_comp hX_conn r)

/-- Intersecting a preconnected set `Z ⊇ X` with `{z | Metric.infDist z X ≤ r}` (`0 ≤ r`)
yields a connected set when `X` is nonempty compact connected. -/
theorem isConnected_inter_infDist_le {X Z : Set G.Point} (hX_comp : IsCompact X)
    (hX_conn : _root_.IsConnected X) (hZ : _root_.IsPreconnected Z) (hXZ : X ⊆ Z)
    {r : ℝ} (hr : 0 ≤ r) :
    _root_.IsConnected (Z ∩ {z : G.Point | Metric.infDist z X ≤ r}) := by
  refine ⟨?_, Metric.IsRealTree.isPreconnected_inter hZ
      (G.isPreconnected_infDist_le hX_comp hX_conn r)⟩
  obtain ⟨x, hx⟩ := hX_conn.nonempty
  exact ⟨x, hXZ hx, by simpa [Metric.infDist_zero_of_mem hx] using hr⟩

private lemma edge_annulus_volume_real_le {X : Set G.Point} (hX_comp : IsCompact X)
    (hX_conn : _root_.IsConnected X) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (e : BEdge) :
    (G.edgeMeasure e).real {z : G.Point | r₁ < Metric.infDist z X ∧ Metric.infDist z X ≤ r₂} ≤
      2 * (r₂ - r₁) := by
  let D : Set G.Point := {z : G.Point | r₁ < Metric.infDist z X ∧ Metric.infDist z X ≤ r₂}
  rw [G.edgeMeasure_real_apply]
  obtain ⟨c₀, t₁, t₂, _, _, ht₁₂, _, hform, hmeet, hdisj⟩ :=
    Metric.IsRealTree.infDist_metricSegment_formula hX_comp hX_conn
      (.vertex (G.src e)) (.vertex (G.tgt e))
  have hcase : c₀ = 0 ∨ t₁ = t₂ := by
    by_cases hne :
        (X ∩ Metric.metricSegment G.Point (.vertex (G.src e)) (.vertex (G.tgt e))).Nonempty
    · exact Or.inl (hmeet hne).1
    · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hne
      exact Or.inr (hdisj hne).2
  let I₁ : Set ℝ := Set.Icc (t₁ - (r₂ - c₀)) (t₁ - max 0 (r₁ - c₀))
  let I₂ : Set ℝ := Set.Icc (t₂ + max 0 (r₁ - c₀)) (t₂ + (r₂ - c₀))
  have hsub : G.edgeMap e ⁻¹' D ∩ Set.Ioo 0 (G.edgeLen e) ⊆ I₁ ∪ I₂ := by
    intro t ⟨htD, ht_ioo⟩
    have ht_icc : t ∈ Set.Icc 0 (G.edgeLen e) := ⟨ht_ioo.1.le, ht_ioo.2.le⟩
    have hpt := G.pointAtDist_src_tgt_eq_edgeMap e ht_icc
    have hval := hform t ⟨ht_icc.1, (G.dist_src_tgt_eq_edgeLen_of_isRealTree e).symm ▸ ht_icc.2⟩
    rw [hpt] at hval
    have hlo : r₁ < c₀ + max (t₁ - t) (max 0 (t - t₂)) := hval ▸ htD.1
    have hhi : c₀ + max (t₁ - t) (max 0 (t - t₂)) ≤ r₂ := hval ▸ htD.2
    rcases le_or_gt t t₁ with htl | htl
    · have hm : max (t₁ - t) (max 0 (t - t₂)) = t₁ - t := by
        rw [max_eq_left (by linarith [ht₁₂] : t - t₂ ≤ 0), max_eq_left (by linarith : 0 ≤ t₁ - t)]
      rw [hm] at hlo hhi
      have hmax : max 0 (r₁ - c₀) ≤ t₁ - t := max_le (by linarith) (by linarith)
      exact Or.inl ⟨by linarith, by linarith⟩
    · rcases le_or_gt t₂ t with htr | htr
      · have hm : max (t₁ - t) (max 0 (t - t₂)) = t - t₂ := by
          rw [max_eq_right (by linarith : 0 ≤ t - t₂),
            max_eq_right (by linarith [ht₁₂] : t₁ - t ≤ t - t₂)]
        rw [hm] at hlo hhi
        have hmax : max 0 (r₁ - c₀) ≤ t - t₂ := max_le (by linarith) (by linarith)
        exact Or.inr ⟨by linarith, by linarith⟩
      · rcases hcase with rfl | heq
        · have hm : max (t₁ - t) (max 0 (t - t₂)) = 0 := by
            rw [max_eq_left (by linarith : t - t₂ ≤ 0), max_eq_right (by linarith : t₁ - t ≤ 0)]
          rw [hm, add_zero] at hlo
          linarith
        · exfalso; linarith
  have hI₁ : volume I₁ ≤ ENNReal.ofReal (r₂ - r₁) :=
    Real.volume_Icc.symm ▸ ENNReal.ofReal_le_ofReal (by linarith [le_max_right 0 (r₁ - c₀)])
  have hI₂ : volume I₂ ≤ ENNReal.ofReal (r₂ - r₁) :=
    Real.volume_Icc.symm ▸ ENNReal.ofReal_le_ofReal (by linarith [le_max_right 0 (r₁ - c₀)])
  have hvol : volume (G.edgeMap e ⁻¹' D ∩ Set.Ioo 0 (G.edgeLen e)) ≤
      ENNReal.ofReal (2 * (r₂ - r₁)) := by
    refine (measure_mono hsub).trans ((measure_union_le I₁ I₂).trans ?_)
    have hsum := add_le_add hI₁ hI₂
    rwa [← ENNReal.ofReal_add (sub_nonneg.mpr hr₁₂) (sub_nonneg.mpr hr₁₂), ← two_mul] at hsum
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
    (ENNReal.toReal_ofReal (by linarith))

/-- On a finite metric tree, the length measure of the tubular shell
`Z ∩ {z | Metric.infDist z X ≤ r₂} \ Z ∩ {z | Metric.infDist z X ≤ r₁}` grows at most at rate
`2 * Nat.card BEdge` for arbitrary `Z : Set G.Point`. -/
theorem lengthMeasure_real_inter_infDist_le_sdiff_le {X : Set G.Point}
    (hX_comp : IsCompact X) (hX_conn : _root_.IsConnected X) (Z : Set G.Point)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) :
    G.lengthMeasure.real (Z ∩ {z : G.Point | Metric.infDist z X ≤ r₂}) -
        G.lengthMeasure.real (Z ∩ {z : G.Point | Metric.infDist z X ≤ r₁}) ≤
      (2 * (Nat.card BEdge : ℝ)) * (r₂ - r₁) := by
  let D : Set G.Point := {z : G.Point | r₁ < Metric.infDist z X ∧ Metric.infDist z X ≤ r₂}
  have hsub : Z ∩ {z : G.Point | Metric.infDist z X ≤ r₂} ⊆
      (Z ∩ {z : G.Point | Metric.infDist z X ≤ r₁}) ∪ D := fun z ⟨hzZ, hz₂⟩ ↦
    (le_or_gt (Metric.infDist z X) r₁).imp (fun h ↦ ⟨hzZ, h⟩) fun h ↦ ⟨h, hz₂⟩
  have hreal_le : G.lengthMeasure.real (Z ∩ {z : G.Point | Metric.infDist z X ≤ r₂}) -
      G.lengthMeasure.real (Z ∩ {z : G.Point | Metric.infDist z X ≤ r₁}) ≤
      G.lengthMeasure.real D := by
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨G.lengthMeasure_ne_top _, G.lengthMeasure_ne_top D⟩)
      ((measure_mono hsub).trans (measure_union_le _ D))
    rw [ENNReal.toReal_add (G.lengthMeasure_ne_top _) (G.lengthMeasure_ne_top D)] at hto
    simp only [← Measure.real_def] at hto; linarith
  have hT : G.IsMetricTree := Fact.out
  have := hT.finite_bEdge; have := hT.isEmpty_ray; cases nonempty_fintype BEdge
  refine hreal_le.trans ?_
  rw [G.lengthMeasure_real_eq_sum D]
  calc ∑ e : BEdge, (G.edgeMeasure e).real D
      ≤ ∑ _e : BEdge, 2 * (r₂ - r₁) :=
        Finset.sum_le_sum fun e _ ↦ edge_annulus_volume_real_le G hX_comp hX_conn hr₁ hr₁₂ e
    _ = (2 * (Nat.card BEdge : ℝ)) * (r₂ - r₁) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]; ring

/-- Monotonicity of `r ↦ G.lengthMeasure.real (Z ∩ {z | Metric.infDist z X ≤ r})` on
`Set.Ici (0 : ℝ)`. -/
theorem monotoneOn_lengthMeasure_real_inter_infDist_le (X Z : Set G.Point) :
    MonotoneOn (fun r : ℝ ↦ G.lengthMeasure.real (Z ∩ {z | Metric.infDist z X ≤ r}))
      (Set.Ici (0 : ℝ)) := by
  intro r₁ _ r₂ _ hle
  exact measureReal_mono (Set.inter_subset_inter_right Z fun _ hz ↦ le_trans hz hle)
    (G.lengthMeasure_ne_top _)

/-- Lipschitz continuity of `r ↦ G.lengthMeasure.real (Z ∩ {z | Metric.infDist z X ≤ r})` on
`Set.Ici (0 : ℝ)` with constant `2 * Nat.card BEdge`. -/
theorem lipschitzWith_lengthMeasure_real_inter_infDist_le {X : Set G.Point}
    (hX_comp : IsCompact X) (hX_conn : _root_.IsConnected X) (Z : Set G.Point) :
    LipschitzOnWith (2 * (Nat.card BEdge : ℝ≥0))
      (fun r : ℝ ↦ G.lengthMeasure.real (Z ∩ {z | Metric.infDist z X ≤ r}))
      (Set.Ici (0 : ℝ)) := by
  refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ ?_
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
  · rw [dist_comm, dist_comm r₁ r₂]
    exact this r₂ hr₂ r₁ hr₁ (le_of_not_ge hle)
  have hmono := G.monotoneOn_lengthMeasure_real_inter_infDist_le X Z hr₁ hr₂ hle
  have hsdiff := G.lengthMeasure_real_inter_infDist_le_sdiff_le hX_comp hX_conn Z hr₁ hle
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub,
    abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] using hsdiff

/-- Continuity of `r ↦ G.lengthMeasure.real (Z ∩ {z | Metric.infDist z X ≤ r})` on
`Set.Ici (0 : ℝ)`. -/
theorem continuousOn_lengthMeasure_real_inter_infDist_le {X : Set G.Point}
    (hX_comp : IsCompact X) (hX_conn : _root_.IsConnected X) (Z : Set G.Point) :
    ContinuousOn (fun r : ℝ ↦ G.lengthMeasure.real (Z ∩ {z | Metric.infDist z X ≤ r}))
      (Set.Ici (0 : ℝ)) :=
  (G.lipschitzWith_lengthMeasure_real_inter_infDist_le hX_comp hX_conn Z).continuousOn

end TreeTubular

section RightInverse

/-- Existence of a monotone generalized right-inverse `r : ℝ → ℝ` on `[0, m]` for any
continuous monotone function `φ` on `[0, R]` with `φ 0 = L` and `φ R = L + m`. -/
theorem exists_monotone_rightInverse_Icc {φ : ℝ → ℝ} {R L m : ℝ} (hR : 0 ≤ R) (hm : 0 ≤ m)
    (hcont : ContinuousOn φ (Set.Icc 0 R)) (hmono : MonotoneOn φ (Set.Icc 0 R))
    (h0 : φ 0 = L) (hR_eq : φ R = L + m) :
    ∃ r : ℝ → ℝ, r 0 = 0 ∧ MonotoneOn r (Set.Icc 0 m) ∧
      ∀ a ∈ Set.Icc 0 m, r a ∈ Set.Icc 0 R ∧ φ (r a) = L + a := by
  let S : ℝ → Set ℝ := fun a ↦ Set.Icc 0 R ∩ φ ⁻¹' {L + a}
  let r : ℝ → ℝ := fun a ↦ sInf (S a)
  have hS_closed : ∀ a : ℝ, IsClosed (S a) := fun a ↦
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS_ne : ∀ a ∈ Set.Icc 0 m, (S a).Nonempty := fun a ha ↦ by
    have hmem : L + a ∈ Set.Icc (φ 0) (φ R) := by
      rw [h0, hR_eq]
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    exact intermediate_value_Icc hR hcont hmem
  have hS_bdd : ∀ a : ℝ, BddBelow (S a) := fun a ↦ ⟨0, fun _ ht ↦ ht.1.1⟩
  have hr_mem : ∀ a ∈ Set.Icc 0 m, r a ∈ S a := fun a ha ↦
    (hS_closed a).csInf_mem (hS_ne a ha) (hS_bdd a)
  have hr0 : r 0 = 0 := by
    have hmem0 : (0 : ℝ) ∈ S 0 := ⟨⟨le_rfl, hR⟩, show φ 0 = L + 0 by rw [add_zero, h0]⟩
    exact le_antisymm (csInf_le (hS_bdd 0) hmem0) (hr_mem 0 ⟨le_rfl, hm⟩).1.1
  refine ⟨r, hr0, fun a₁ ha₁ a₂ ha₂ ha₁₂ ↦ ?_, fun a ha ↦ hr_mem a ha⟩
  rcases eq_or_lt_of_le ha₁₂ with rfl | hlt
  · exact le_rfl
  · by_contra hgt
    push Not at hgt
    have hr₁ := hr_mem a₁ ha₁
    have hr₂ := hr_mem a₂ ha₂
    have hle := hmono hr₂.1 hr₁.1 hgt.le
    have h1 : φ (r a₁) = L + a₁ := hr₁.2
    have h2 : φ (r a₂) = L + a₂ := hr₂.2
    linarith

/-- Existence of an antitone generalized right-inverse `s : ℝ → ℝ` on `[0, m]` with `s m = 0`
and `φ (s a) = L + m - a` for any continuous monotone function `φ` on `[0, R]`. -/
theorem exists_antitone_rightInverse_Icc {φ : ℝ → ℝ} {R L m : ℝ} (hR : 0 ≤ R) (hm : 0 ≤ m)
    (hcont : ContinuousOn φ (Set.Icc 0 R)) (hmono : MonotoneOn φ (Set.Icc 0 R))
    (h0 : φ 0 = L) (hR_eq : φ R = L + m) :
    ∃ s : ℝ → ℝ, s m = 0 ∧ AntitoneOn s (Set.Icc 0 m) ∧
      ∀ a ∈ Set.Icc 0 m, s a ∈ Set.Icc 0 R ∧ φ (s a) = L + m - a := by
  obtain ⟨r, hr0, hr_mono, hr_spec⟩ :=
    exists_monotone_rightInverse_Icc hR hm hcont hmono h0 hR_eq
  refine ⟨fun a ↦ r (m - a), by simp [hr0], fun a₁ ha₁ a₂ ha₂ ha₁₂ ↦ ?_, fun a ha ↦ ?_⟩
  · exact hr_mono ⟨sub_nonneg.mpr ha₂.2, by linarith [ha₂.1]⟩
      ⟨sub_nonneg.mpr ha₁.2, by linarith [ha₁.1]⟩ (by linarith)
  · have hspec := hr_spec (m - a) ⟨sub_nonneg.mpr ha.2, by linarith [ha.1]⟩
    exact ⟨hspec.1, by linarith [hspec.2]⟩

end RightInverse

section BridgeFormula

variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree]

/-- Small-radius tubular intersection on the join `X ∪ P ∪ Y` of two disjoint compact connected
subtrees `X, Y` with bridge `P = [p, q]`: for `0 ≤ r < dist p q`,
`(X ∪ P ∪ Y) ∩ {z | infDist z X ≤ r} = X ∪ [p, pointAtDist p q r]` and its real length measure
equals `G.lengthMeasure.real X + r`. -/
theorem inter_infDist_le_eq_union_bridge_segment {X Y : Set G.Point}
    (hX_comp : IsCompact X) (hX_conn : _root_.IsConnected X)
    (hY_comp : IsCompact Y) (hY_conn : _root_.IsConnected Y) (hXY : Disjoint X Y)
    {r : ℝ} (hr0 : 0 ≤ r)
    (hr_lt : r < dist
      (Metric.IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).1
      (Metric.IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).2) :
    let pq := Metric.IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY
    (X ∪ Metric.metricSegment G.Point pq.1 pq.2 ∪ Y) ∩ {z | Metric.infDist z X ≤ r} =
      X ∪ Metric.metricSegment G.Point pq.1
        (Metric.IsRealTree.pointAtDist pq.1 pq.2 ⟨r, hr0, hr_lt.le⟩) ∧
    G.lengthMeasure.real
      ((X ∪ Metric.metricSegment G.Point pq.1 pq.2 ∪ Y) ∩ {z | Metric.infDist z X ≤ r}) =
      G.lengthMeasure.real X + r := by
  let pq := Metric.IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY
  let qr := Metric.IsRealTree.pointAtDist pq.1 pq.2 ⟨r, hr0, hr_lt.le⟩
  have hpX : pq.1 ∈ X :=
    Metric.IsRealTree.bridgeEndpoints_fst_mem hX_comp hX_conn hY_comp hY_conn hXY
  have hqY : pq.2 ∈ Y :=
    Metric.IsRealTree.bridgeEndpoints_snd_mem hX_comp hX_conn hY_comp hY_conn hXY
  have hPX : Metric.metricSegment G.Point pq.1 pq.2 ∩ X = {pq.1} :=
    Metric.IsRealTree.metricSegment_bridgeEndpoints_inter_left
      hX_comp hX_conn hY_comp hY_conn hXY
  have hsub_seg : ∀ x ∈ X, ∀ y ∈ Y,
      Metric.metricSegment G.Point pq.1 pq.2 ⊆ Metric.metricSegment G.Point x y := fun _ hx _ hy ↦
    Metric.IsRealTree.metricSegment_bridgeEndpoints_subset hX_comp hX_conn hY_comp hY_conn hXY hx hy
  have hsetDist : Metric.setDist X Y = dist pq.1 pq.2 :=
    Metric.IsRealTree.setDist_eq_dist_bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY
  have hinf_bridge : ∀ z ∈ Metric.metricSegment G.Point pq.1 pq.2,
      Metric.infDist z X = dist pq.1 z := fun z hz ↦ by
    refine le_antisymm ((Metric.infDist_le_dist_of_mem hpX).trans_eq (dist_comm z pq.1))
      ((Metric.le_infDist hX_conn.nonempty).2 fun x hx ↦ ?_)
    have hp_xp2 := Metric.mem_metricSegment_iff.mp
      (hsub_seg x hx pq.2 hqY (Metric.left_mem_metricSegment pq.1 pq.2))
    have hz_p := Metric.mem_metricSegment_iff.mp hz
    have htri := dist_triangle x z pq.2
    rw [dist_comm z x]; linarith [dist_nonneg (x := x) (y := pq.1)]
  have hqr_mem := Metric.IsRealTree.pointAtDist_mem_metricSegment pq.1 pq.2 ⟨r, hr0, hr_lt.le⟩
  have hqr_dist : dist pq.1 qr = r :=
    Metric.IsRealTree.dist_left_pointAtDist pq.1 pq.2 ⟨r, hr0, hr_lt.le⟩
  have hseg_sub := metricSegment_subset_of_mem_metricSegment hqr_mem
  have hset_eq : (X ∪ Metric.metricSegment G.Point pq.1 pq.2 ∪ Y) ∩
      {z | Metric.infDist z X ≤ r} = X ∪ Metric.metricSegment G.Point pq.1 qr := by
    ext z; constructor
    · rintro ⟨(hzX | hzP) | hzY, hzr⟩
      · exact Or.inl hzX
      · refine Or.inr ?_
        dsimp only [Set.mem_ofPred_eq] at hzr; rw [hinf_bridge z hzP] at hzr
        have hdzq := Metric.IsRealTree.dist_eq_abs_sub_of_mem_metricSegment hzP hqr_mem
        rw [hqr_dist, abs_of_nonpos (sub_nonpos.mpr hzr), neg_sub] at hdzq
        rw [Metric.mem_metricSegment_iff, hqr_dist]; linarith
      · exfalso
        have hle := (Metric.setDist_le_infDist_of_mem hzY).trans hzr
        rw [Metric.setDist_comm, hsetDist] at hle; linarith
    · rintro (hzX | hz_qr)
      · exact ⟨Or.inl (Or.inl hzX), by simpa [Metric.infDist_zero_of_mem hzX] using hr0⟩
      · have hzP := hseg_sub hz_qr
        refine ⟨Or.inl (Or.inr hzP), ?_⟩
        change Metric.infDist z X ≤ r; rw [hinf_bridge z hzP]
        have hzm := Metric.mem_metricSegment_iff.mp hz_qr
        linarith [dist_nonneg (x := z) (y := qr)]
  refine ⟨hset_eq, ?_⟩; rw [hset_eq]
  have hinter_zero : G.lengthMeasure (X ∩ Metric.metricSegment G.Point pq.1 qr) = 0 :=
    measure_mono_null (fun z ⟨hzX, hz_qr⟩ ↦ hPX ▸ ⟨hseg_sub hz_qr, hzX⟩)
      (G.lengthMeasure_singleton pq.1)
  have hmeas_sum : G.lengthMeasure (X ∪ Metric.metricSegment G.Point pq.1 qr) =
      G.lengthMeasure X + G.lengthMeasure (Metric.metricSegment G.Point pq.1 qr) := by
    have hadd := measure_union_add_inter₀ X (measurableSet_metricSegment pq.1 qr).nullMeasurableSet
      (μ := G.lengthMeasure)
    rwa [hinter_zero, add_zero] at hadd
  rw [Measure.real_def, hmeas_sum,
    ENNReal.toReal_add (G.lengthMeasure_ne_top X) (G.lengthMeasure_ne_top _)]
  change G.lengthMeasure.real X + G.lengthMeasure.real (Metric.metricSegment G.Point pq.1 qr) =
    G.lengthMeasure.real X + r
  rw [G.lengthMeasure_real_metricSegment pq.1 qr, hqr_dist]

end BridgeFormula

end TubularAndRightInverse

/-! ### 5. Intermediate-Length Subtree Existence -/

section IntermediateLength

variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree]

/-- Intermediate-length subtree theorem: for every `0 ≤ L ≤ G.lengthMeasure.real Set.univ`, there
exists a closed connected subset `X` of `G.Point` with `G.lengthMeasure.real X = L`. -/
theorem exists_isClosed_isConnected_lengthMeasure_real_eq {L : ℝ} (hL0 : 0 ≤ L)
    (hL_le : L ≤ G.lengthMeasure.real Set.univ) :
    ∃ X : Set G.Point, IsClosed X ∧ _root_.IsConnected X ∧ G.lengthMeasure.real X = L := by
  have hT : G.IsMetricTree := Fact.out
  obtain ⟨v₀⟩ := hT.isConnected.nonempty
  let x₀ : G.Point := .vertex v₀
  let X₀ : Set G.Point := {x₀}
  let R : ℝ := G.lengthMeasure.real Set.univ
  let φ : ℝ → ℝ := fun r ↦ G.lengthMeasure.real (Set.univ ∩ {z | Metric.infDist z X₀ ≤ r})
  have hcont : ContinuousOn φ (Set.Icc 0 R) :=
    (G.continuousOn_lengthMeasure_real_inter_infDist_le isCompact_singleton isConnected_singleton
      Set.univ).mono Set.Icc_subset_Ici_self
  have hmono : MonotoneOn φ (Set.Icc 0 R) :=
    (G.monotoneOn_lengthMeasure_real_inter_infDist_le X₀ Set.univ).mono Set.Icc_subset_Ici_self
  have hφ0 : φ 0 = 0 := by
    have hsub : Set.univ ∩ {z : G.Point | Metric.infDist z X₀ ≤ 0} = {x₀} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_ofPred_eq, true_and,
        X₀, Metric.infDist_singleton, Set.mem_singleton_iff]
      exact ⟨fun h ↦ dist_eq_zero.mp (le_antisymm h dist_nonneg), fun h ↦ by rw [h, dist_self]⟩
    change G.lengthMeasure.real (Set.univ ∩ {z | Metric.infDist z X₀ ≤ 0}) = 0
    rw [hsub, G.lengthMeasure_real_singleton x₀]
  have hφR : φ R = 0 + R := by
    have hsub : Set.univ ∩ {z : G.Point | Metric.infDist z X₀ ≤ R} = Set.univ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_ofPred_eq, true_and, iff_true,
        X₀, Metric.infDist_singleton]
      rw [dist_comm, ← G.lengthMeasure_real_metricSegment x₀ z]
      exact measureReal_mono (Set.subset_univ _) (G.lengthMeasure_ne_top _)
    change G.lengthMeasure.real (Set.univ ∩ {z | Metric.infDist z X₀ ≤ R}) = 0 + R
    rw [hsub, zero_add]
  obtain ⟨r, -, -, hr_spec⟩ :=
    exists_monotone_rightInverse_Icc measureReal_nonneg measureReal_nonneg hcont hmono hφ0 hφR
  obtain ⟨hr_icc, hr_eq⟩ := hr_spec L ⟨hL0, hL_le⟩
  have hpath : PathConnectedSpace G.Point := G.pathConnectedSpace_of_isMetricTree hT
  refine ⟨Set.univ ∩ {z : G.Point | Metric.infDist z X₀ ≤ r L},
    Set.univ_inter _ ▸ G.isClosed_infDist_le X₀ (r L),
    G.isConnected_inter_infDist_le isCompact_singleton isConnected_singleton isPreconnected_univ
      (Set.subset_univ _) hr_icc.1,
    by simpa [φ] using hr_eq⟩

end IntermediateLength

/-! ### 6. Positive and Negative Nontrivial Witnesses -/

section Witnesses

/-- Positive nontrivial witness on `segmentGraph 3`: nontrivial point carrier, `IsMetricTree`,
strictly positive total length `3`, exact segment measure `1` on `[1, 2]`, and intermediate-length
closed connected subtree of length `2`. -/
theorem segmentGraph_three_treeMeasure_witness :
    let G := segmentGraph 3 (by norm_num)
    Nontrivial G.Point ∧ G.IsMetricTree ∧ 0 < G.lengthMeasure.real Set.univ ∧
      G.lengthMeasure.real Set.univ = 3 ∧
      G.lengthMeasure.real (Metric.metricSegment G.Point (G.edgeMap () 1) (G.edgeMap () 2)) = 1 ∧
      ∃ X : Set G.Point, IsClosed X ∧ _root_.IsConnected X ∧ G.lengthMeasure.real X = 2 := by
  let G := segmentGraph 3 (by norm_num)
  have hT : G.IsMetricTree := isMetricTree_segmentGraph 3 (by norm_num)
  have : Fact G.IsMetricTree := ⟨hT⟩
  have huniv : G.lengthMeasure.real Set.univ = 3 := by
    rw [G.lengthMeasure_real_univ, Fintype.sum_unique, PUnit.default_eq_unit, segmentGraph_edgeLen]
  have hseg : G.lengthMeasure.real
      (Metric.metricSegment G.Point (G.edgeMap () 1) (G.edgeMap () 2)) = 1 := by
    rw [G.lengthMeasure_real_metricSegment, dist_segmentGraph_edgeMap_eq_abs_sub 3 (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩]
    norm_num
  obtain ⟨X, hXc, hXconn, hXL⟩ :=
    G.exists_isClosed_isConnected_lengthMeasure_real_eq (L := 2) (by norm_num)
      (by rw [huniv]; norm_num)
  exact ⟨inferInstance, hT, G.lengthMeasure_real_univ_pos_of_nonempty, huniv, hseg,
    X, hXc, hXconn, hXL⟩

/-- Positive nontrivial bridge and tubular-growth witness on `segmentGraph 3`: `[0, 1]` and
`[2, 3]` are disjoint compact connected subtrees with bridge `[1, 2]`, and growing `[0, 1]` by
radius `1 / 2` yields total real length `3 / 2`. -/
theorem segmentGraph_three_bridge_tubular_witness :
    let G := segmentGraph 3 (by norm_num)
    let X : Set G.Point := G.edgeMap () '' Set.Icc 0 1
    let Y : Set G.Point := G.edgeMap () '' Set.Icc 2 3
    ∃ (hXc : IsCompact X) (hXconn : _root_.IsConnected X)
      (hYc : IsCompact Y) (hYconn : _root_.IsConnected Y) (hXY : Disjoint X Y),
      Metric.IsRealTree.bridgeEndpoints hXc hXconn hYc hYconn hXY =
        (G.edgeMap () 1, G.edgeMap () 2) ∧
      G.lengthMeasure.real
        ((X ∪ Metric.metricSegment G.Point (G.edgeMap () 1) (G.edgeMap () 2) ∪ Y) ∩
          {z | Metric.infDist z X ≤ 1 / 2}) = 3 / 2 := by
  let G := segmentGraph 3 (by norm_num)
  have : Fact G.IsMetricTree := ⟨isMetricTree_segmentGraph 3 (by norm_num)⟩
  let X : Set G.Point := G.edgeMap () '' Set.Icc 0 1
  let Y : Set G.Point := G.edgeMap () '' Set.Icc 2 3
  have hXc : IsCompact X := isCompact_Icc.image (G.continuous_edgeMap ())
  have hXconn : _root_.IsConnected X :=
    (isConnected_Icc (by norm_num)).image (G.edgeMap ()) (G.continuous_edgeMap ()).continuousOn
  have hYc : IsCompact Y := isCompact_Icc.image (G.continuous_edgeMap ())
  have hYconn : _root_.IsConnected Y :=
    (isConnected_Icc (by norm_num)).image (G.edgeMap ()) (G.continuous_edgeMap ()).continuousOn
  have hinj : Set.InjOn (G.edgeMap ()) (Set.Icc 0 3) :=
    (G.injOn_edgeMap_Icc_iff ()).mpr Bool.false_ne_true
  have hXY : Disjoint X Y := Set.disjoint_left.mpr fun _ ⟨a, ha, haz⟩ ⟨b, hb, hbz⟩ ↦ by
    have hab := hinj ⟨ha.1, by linarith [ha.2]⟩ ⟨by linarith [hb.1], hb.2⟩ (haz.trans hbz.symm)
    linarith [ha.2, hb.1]
  have hp : G.edgeMap () 1 ∈ X := ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hq : G.edgeMap () 2 ∈ Y := ⟨2, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hpq_seg : Metric.metricSegment G.Point (G.edgeMap () 1) (G.edgeMap () 2) =
      G.edgeMap () '' Set.Icc 1 2 :=
    segmentGraph_metricSegment_eq_image_Icc 3 (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hPX : Metric.metricSegment G.Point (G.edgeMap () 1) (G.edgeMap () 2) ∩ X =
      {G.edgeMap () 1} := by
    rw [hpq_seg]; ext z; refine ⟨fun ⟨⟨a, ha, haz⟩, ⟨b, hb, hbz⟩⟩ ↦ ?_, fun h ↦ ?_⟩
    · have := hinj ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨hb.1, by linarith [hb.2]⟩
        (haz.trans hbz.symm)
      rw [← haz, show a = 1 by linarith [ha.1, hb.2]]; rfl
    · rw [Set.mem_singleton_iff.mp h]; exact ⟨⟨1, ⟨le_rfl, by norm_num⟩, rfl⟩, hp⟩
  have hPY : Metric.metricSegment G.Point (G.edgeMap () 1) (G.edgeMap () 2) ∩ Y =
      {G.edgeMap () 2} := by
    rw [hpq_seg]; ext z; refine ⟨fun ⟨⟨a, ha, haz⟩, ⟨b, hb, hbz⟩⟩ ↦ ?_, fun h ↦ ?_⟩
    · have := hinj ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], hb.2⟩
        (haz.trans hbz.symm)
      rw [← haz, show a = 2 by linarith [ha.2, hb.1]]; rfl
    · rw [Set.mem_singleton_iff.mp h]; exact ⟨⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩, hq⟩
  have hbe := (Metric.IsRealTree.eq_bridgeEndpoints_of_inter_eq
    hXc hXconn hYc hYconn hXY hp hq hPX hPY).symm
  have hd : dist (G.edgeMap () 1) (G.edgeMap () 2) = 1 := by
    rw [dist_segmentGraph_edgeMap_eq_abs_sub 3 (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩]; norm_num
  have hlt : (1 / 2 : ℝ) < dist
      (Metric.IsRealTree.bridgeEndpoints hXc hXconn hYc hYconn hXY).1
      (Metric.IsRealTree.bridgeEndpoints hXc hXconn hYc hYconn hXY).2 := by
    rw [hbe, hd]; norm_num
  obtain ⟨_, hlen⟩ :=
    G.inter_infDist_le_eq_union_bridge_segment hXc hXconn hYc hYconn hXY (by norm_num) hlt
  have hXlen : G.lengthMeasure.real X = 1 := by
    rw [lengthMeasure_real_segmentGraph_image_Icc (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; norm_num
  refine ⟨hXc, hXconn, hYc, hYconn, hXY, hbe, ?_⟩
  rw [hbe] at hlen; rw [hlen, hXlen]; norm_num

/-- Boundary witness on `trivialTree`: `trivialTree` is a finite metric tree of total length `0`,
and every closed connected subset has length `0` (showing `[Nonempty BEdge]` and `X.Nontrivial`
are sharp for strict positivity). -/
theorem trivialTree_treeMeasure_witness :
    trivialTree.IsMetricTree ∧ trivialTree.lengthMeasure.real Set.univ = 0 ∧
      ∀ X : Set trivialTree.Point, IsClosed X → _root_.IsConnected X →
        trivialTree.lengthMeasure.real X = 0 :=
  ⟨isMetricTree_trivialTree, lengthMeasure_real_trivialTree Set.univ,
    fun X _ _ ↦ lengthMeasure_real_trivialTree X⟩

/-- Negative nontrivial witness on `cycleGraph 1`: `cycleGraph 1` is not a finite metric tree, and
`lengthMeasure_real_metricSegment` fails for antipodal points `.vertex ()` and `edgeMidpoint 0`
(the metric segment covers the entire cycle of length `1`, whereas their distance is `1 / 2`). -/
theorem cycleGraph_one_not_tree_metricSegment_witness :
    let C := cycleGraph 1 zero_lt_one
    Nontrivial C.Point ∧ ¬ C.IsMetricTree ∧
      C.lengthMeasure.real (Metric.metricSegment C.Point (.vertex ()) (C.edgeMidpoint 0)) ≠
        dist (Point.vertex () : C.Point) (C.edgeMidpoint 0) := by
  let C := cycleGraph 1 zero_lt_one
  have hdist_mid : dist (Point.vertex () : C.Point) (C.edgeMidpoint 0) = 1 / 2 := by
    have h := dist_bouquetGraph_vertex_edgeMap 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hmid : (bouquetGraph 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).edgeMap 0 (1 / 2) =
        C.edgeMidpoint 0 := C.edgeMap_half_edgeLen 0
    rw [hmid] at h; norm_num at h; exact h
  have hseg_univ : Metric.metricSegment C.Point (.vertex ()) (C.edgeMidpoint 0) = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ ?_
    obtain ⟨t, ht, rfl⟩ := cycleGraph_exists_edgeMap 1 zero_lt_one z
    have h1 : dist (Point.vertex () : C.Point) (C.edgeMap 0 t) = min t (1 - t) :=
      dist_bouquetGraph_vertex_edgeMap 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0 ht
    have h2 : dist (C.edgeMap 0 t) (C.edgeMidpoint 0) = |1 / 2 - t| := by
      have hm := dist_cycleGraph_edgeMap 1 zero_lt_one ht (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      have hmid : C.edgeMap 0 (1 / 2) = C.edgeMidpoint 0 := C.edgeMap_half_edgeLen 0
      rw [hmid] at hm
      rw [hm, min_eq_left]
      have habs : |1 / 2 - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith
    rw [Metric.mem_metricSegment_iff, h1, h2, hdist_mid]
    rcases le_total t (1 / 2) with hle | hle
    · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
  have huniv : C.lengthMeasure.real Set.univ = 1 := by
    rw [C.lengthMeasure_real_univ, Fintype.sum_unique, Fin.default_eq_zero, cycleGraph_edgeLen]
  refine ⟨inferInstance, not_isMetricTree_cycleGraph 1 zero_lt_one, ?_⟩
  rw [hseg_univ, huniv, hdist_mid]; norm_num

end Witnesses

end MetricGraph
