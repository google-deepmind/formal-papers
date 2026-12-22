module

public import PaperLib.Analysis.MetricGraph.Gluing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Canonical Borel Measure and Edgewise Integration on Metric Multigraphs

This module equips the normal-form point carrier `G.Point` of a walk-preconnected metric
multigraph `G` with its Borel $\sigma$-algebra, edge and ray Lebesgue pushforward measures, and the
canonical one-dimensional length measure $\mu_{\mathcal{G}}$:

1. **Borel structure and interior embeddings**: `instMeasurableSpacePoint`,
   `instBorelSpacePoint`, open topological embeddings `isOpenEmbedding_point_edge` and
   `isOpenEmbedding_point_ray`, and Borel measurable embeddings `measurableEmbedding_point_edge` and
   `measurableEmbedding_point_ray`.
2. **Edge, ray, and canonical length measures**: `MetricGraph.edgeMeasure`,
   `MetricGraph.rayMeasure`, `MetricGraph.lengthMeasure`, agreement with pushforwards from
   $(0, \ell_e)$, $[0, \ell_e]$, $(0, +\infty)$, and $[0, +\infty)$, and evaluation APIs
   (`edgeMeasure_apply`, `rayMeasure_apply`, `lengthMeasure_apply`,
   `lengthMeasure_apply_of_rayless`, `lengthMeasure_real_eq_sum`).
3. **Subset measures, $\sigma$-finiteness, and finiteness characterization**:
   `lengthMeasure_vertexSet`, `lengthMeasure_singleton`, `lengthMeasure_openEdgeSet`,
   `lengthMeasure_closedEdgeSet`, `lengthMeasure_openRaySet`, `lengthMeasure_closedRaySet`,
   `lengthMeasure_compactCore`, `lengthMeasure_univ_of_rayless`,
   `instSigmaFiniteLengthMeasure`, `instIsFiniteMeasureLengthMeasure`, and
   `isFiniteMeasure_lengthMeasure_iff_isCompactGraph`.
4. **Tonelli and Bochner edgewise integration**: `lintegral_lengthMeasure`,
   `integrable_lengthMeasure_iff`, and `integral_lengthMeasure` (together with rayless finite-edge
   specializations).
5. **Isomorphism invariance, wedge decompositions, and canonical witnesses**:
   `CombIso.map_lengthMeasure`, `CombIso.lengthMeasure_image`, `CombIso.lengthMeasure_real_image`,
   `pointedWedge_lengthMeasure`, `pointedWedgeRayless_lengthMeasure`,
   `attachLeafSegment_lengthMeasure`, and benchmark identities on `trivialTree`, `segmentGraph`,
   and a one-ray graph.

## Main declarations

- `MetricGraph.instMeasurableSpacePoint`, `MetricGraph.instBorelSpacePoint`
- `MetricGraph.isOpenEmbedding_point_edge`, `MetricGraph.isOpenEmbedding_point_ray`,
  `MetricGraph.measurableEmbedding_point_edge`, `MetricGraph.measurableEmbedding_point_ray`
- `MetricGraph.edgeMeasure`, `MetricGraph.rayMeasure`, `MetricGraph.lengthMeasure`
- `MetricGraph.lengthMeasure_vertexSet`, `MetricGraph.lengthMeasure_singleton`,
  `MetricGraph.lengthMeasure_openEdgeSet`, `MetricGraph.lengthMeasure_closedEdgeSet`,
  `MetricGraph.lengthMeasure_openRaySet`, `MetricGraph.lengthMeasure_closedRaySet`,
  `MetricGraph.lengthMeasure_compactCore`, `MetricGraph.lengthMeasure_univ_of_rayless`
- `MetricGraph.instSigmaFiniteLengthMeasure`, `MetricGraph.instIsFiniteMeasureLengthMeasure`,
  `MetricGraph.isFiniteMeasure_lengthMeasure_iff_isCompactGraph`
- `MetricGraph.lintegral_lengthMeasure`, `MetricGraph.integrable_lengthMeasure_iff`,
  `MetricGraph.integral_lengthMeasure`
- `MetricGraph.CombIso.map_lengthMeasure`, `MetricGraph.pointedWedge_lengthMeasure`,
  `MetricGraph.pointedWedgeRayless_lengthMeasure`, `MetricGraph.attachLeafSegment_lengthMeasure`

## References

* Thu-Le Tran, Cao Minh Quang, Nguyen Chi Tam, Kien Trung Nguyen, *A Crawling Metric on the
  Space of Subtrees of a Tree*, arXiv:2610.24448 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MetricGraph

open MeasureTheory Set Topology
open scoped ENNReal

section BorelAndEmbeddings

variable {V BEdge Ray : Type*}

private lemma point_edge_injective (G : MetricGraph V BEdge Ray) (e : BEdge) :
    Function.Injective (Point.edge e : Set.Ioo (0 : ℝ) (G.edgeLen e) → G.Point) := by
  intro s t h; injection h

private lemma point_ray_injective (G : MetricGraph V BEdge Ray) (r : Ray) :
    Function.Injective (Point.ray r : Set.Ioi (0 : ℝ) → G.Point) := by
  intro s t h; injection h

private lemma min_lt_edgeLen_sub_abs (G : MetricGraph V BEdge Ray) (e : BEdge)
    (s t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    min s.val (G.edgeLen e - s.val) < G.edgeLen e - |t.val - s.val| := by
  rcases le_total s.val t.val with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (min_le_left _ _).trans_lt (by linarith [t.property.2])
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    exact (min_le_right _ _).trans_lt (by linarith [t.property.1])

section PreconnectedBorel

variable (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]

/-- Borel measurable space on `G.Point` induced by the shortest-path pseudometric topology. -/
noncomputable instance instMeasurableSpacePoint : MeasurableSpace G.Point := borel G.Point

/-- `G.Point` equipped with `instMeasurableSpacePoint` is a `BorelSpace` (for both
`instPseudoMetricSpacePoint` and `instMetricSpacePoint`, which share the same topology). -/
instance instBorelSpacePoint : BorelSpace G.Point := ⟨rfl⟩

private lemma abs_sub_le_dist_edge_of_lt (e : BEdge)
    {s t : Set.Ioo (0 : ℝ) (G.edgeLen e)}
    (h : dist (Point.edge e s : G.Point) (.edge e t) < min s.val (G.edgeLen e - s.val)) :
    |t.val - s.val| ≤ dist (Point.edge e s : G.Point) (.edge e t) := by
  have hmin := G.min_abs_sub_le_dist_edgeMap e ⟨s.property.1.le, s.property.2.le⟩
      ⟨t.property.1.le, t.property.2.le⟩
  rw [G.edgeMap_coe_Ioo e s, G.edgeMap_coe_Ioo e t] at hmin
  rcases min_le_iff.mp hmin with hle | hle
  · exact hle
  · exact absurd (hle.trans_lt h) (not_lt.mpr (min_lt_edgeLen_sub_abs G e s t).le)

/-- Every interior bounded-edge map `Point.edge e : (0, ℓ_e) → G.Point` is an open topological
embedding. -/
theorem isOpenEmbedding_point_edge (e : BEdge) :
    IsOpenEmbedding (Point.edge e : Set.Ioo (0 : ℝ) (G.edgeLen e) → G.Point) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (G.continuous_point_edge e) (point_edge_injective G e) fun U hU ↦ ?_
  rw [Metric.isOpen_iff]
  rintro _ ⟨s, hsU, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU s hsU
  refine ⟨min ε (min s.val (G.edgeLen e - s.val)),
    lt_min hε (lt_min s.property.1 (sub_pos.mpr s.property.2)), fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm] at hy
  have hy_mem : y ∈ G.openEdgeSet e := by
    by_contra hnot
    exact (hy.trans_le (min_le_right _ _)).not_ge
      (G.min_le_dist_edge_of_notMem_openEdgeSet e s hnot)
  obtain ⟨t, rfl⟩ := hy_mem
  have hdist : dist (Point.edge e s : G.Point) (.edge e t) < min s.val (G.edgeLen e - s.val) :=
    hy.trans_le (min_le_right _ _)
  have ht_dist : dist t s < ε := by
    rw [Subtype.dist_eq, Real.dist_eq]
    exact (abs_sub_le_dist_edge_of_lt G e hdist).trans_lt (hy.trans_le (min_le_left _ _))
  exact ⟨t, hball ht_dist, rfl⟩

/-- Every interior ray map `Point.ray r : (0, +∞) → G.Point` is an open topological embedding. -/
theorem isOpenEmbedding_point_ray (r : Ray) :
    IsOpenEmbedding (Point.ray r : Set.Ioi (0 : ℝ) → G.Point) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (G.continuous_point_ray r) (point_ray_injective G r) fun U hU ↦ ?_
  rw [Metric.isOpen_iff]
  rintro _ ⟨s, hsU, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU s hsU
  refine ⟨min ε s.val, lt_min hε s.property, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm] at hy
  have hy_mem : y ∈ G.openRaySet r := by
    by_contra hnot
    exact (hy.trans_le (min_le_right _ _)).not_ge
      (G.le_dist_ray_of_notMem_openRaySet r s hnot)
  obtain ⟨t, rfl⟩ := hy_mem
  have ht_dist : dist t s < ε := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hd := G.dist_rayMap_eq_abs_sub r s.property.le t.property.le
    rw [G.rayMap_coe_Ioi r s, G.rayMap_coe_Ioi r t] at hd
    exact hd ▸ (hy.trans_le (min_le_left _ _))
  exact ⟨t, hball ht_dist, rfl⟩

/-- Every interior bounded-edge map `Point.edge e : (0, ℓ_e) → G.Point` is a Borel
`MeasurableEmbedding`. -/
theorem measurableEmbedding_point_edge (e : BEdge) :
    MeasurableEmbedding (Point.edge e : Set.Ioo (0 : ℝ) (G.edgeLen e) → G.Point) :=
  (G.isOpenEmbedding_point_edge e).measurableEmbedding

/-- Every interior ray map `Point.ray r : (0, +∞) → G.Point` is a Borel `MeasurableEmbedding`. -/
theorem measurableEmbedding_point_ray (r : Ray) :
    MeasurableEmbedding (Point.ray r : Set.Ioi (0 : ℝ) → G.Point) :=
  (G.isOpenEmbedding_point_ray r).measurableEmbedding

end PreconnectedBorel
end BorelAndEmbeddings

section MeasureDefinitions

variable {V BEdge Ray : Type*}

private lemma image_subtype_val_preimage_point_edge (G : MetricGraph V BEdge Ray) (e : BEdge)
    (s : Set G.Point) :
    ((↑) : Set.Ioo (0 : ℝ) (G.edgeLen e) → ℝ) '' (Point.edge e ⁻¹' s) =
      G.edgeMap e ⁻¹' s ∩ Set.Ioo 0 (G.edgeLen e) := by
  ext t
  exact ⟨fun ⟨⟨t, ht⟩, hmem, h⟩ ↦ h ▸ ⟨by simpa [G.edgeMap_of_mem_Ioo e ht] using hmem, ht⟩,
    fun ⟨hmem, ht⟩ ↦ ⟨⟨t, ht⟩, by simpa [G.edgeMap_of_mem_Ioo e ht] using hmem, rfl⟩⟩

private lemma image_subtype_val_preimage_point_ray (G : MetricGraph V BEdge Ray) (r : Ray)
    (s : Set G.Point) :
    ((↑) : Set.Ioi (0 : ℝ) → ℝ) '' (Point.ray r ⁻¹' s) = G.rayMap r ⁻¹' s ∩ Set.Ioi 0 := by
  ext t
  exact ⟨fun ⟨⟨t, ht⟩, hmem, h⟩ ↦ h ▸ ⟨by simpa [G.rayMap_of_pos r ht] using hmem, ht⟩,
    fun ⟨hmem, ht⟩ ↦ ⟨⟨t, ht⟩, by simpa [G.rayMap_of_pos r ht] using hmem, rfl⟩⟩

section Measures

variable (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]

/-- Edge measure $\mu_e$ on `G.Point`, defined as the pushforward of one-dimensional Lebesgue
measure restricted to `(0, G.edgeLen e)` along `G.edgeMap e`. -/
noncomputable def edgeMeasure (e : BEdge) : Measure G.Point :=
  Measure.map (G.edgeMap e) (volume.restrict (Set.Ioo 0 (G.edgeLen e)))

/-- Definitional unfolding of `G.edgeMeasure e`. -/
lemma edgeMeasure_def (e : BEdge) :
    G.edgeMeasure e = Measure.map (G.edgeMap e) (volume.restrict (Set.Ioo 0 (G.edgeLen e))) :=
  rfl

/-- `G.edgeMeasure e` equals the pushforward of Lebesgue measure on `(0, G.edgeLen e)` under the
interior embedding `Point.edge e`. -/
theorem edgeMeasure_eq_map_point_edge (e : BEdge) :
    G.edgeMeasure e = Measure.map (Point.edge e) (volume.comap Subtype.val) := by
  have hcomp : (G.edgeMap e ∘ ((↑) : Set.Ioo (0 : ℝ) (G.edgeLen e) → ℝ)) = Point.edge e :=
    funext fun t ↦ G.edgeMap_coe_Ioo e t
  rw [edgeMeasure_def, ← map_comap_subtypeVal measurableSet_Ioo,
    Measure.map_map (G.continuous_edgeMap e).measurable measurable_subtypeVal, hcomp]

/-- `G.edgeMeasure e` agrees with the pushforward of Lebesgue measure restricted to
`[0, G.edgeLen e]`. -/
theorem edgeMeasure_eq_map_Icc (e : BEdge) :
    G.edgeMeasure e = Measure.map (G.edgeMap e) (volume.restrict (Set.Icc 0 (G.edgeLen e))) := by
  rw [edgeMeasure_def, Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- Evaluation of `G.edgeMeasure e` on any subset `s : Set G.Point`. -/
@[simp, grind =] lemma edgeMeasure_apply (e : BEdge) (s : Set G.Point) :
    G.edgeMeasure e s = volume (G.edgeMap e ⁻¹' s ∩ Set.Ioo 0 (G.edgeLen e)) := by
  rw [edgeMeasure_eq_map_point_edge, (G.measurableEmbedding_point_edge e).map_apply,
    (MeasurableEmbedding.subtypeVal measurableSet_Ioo).comap_apply,
    image_subtype_val_preimage_point_edge]

/-- Real-valued evaluation of `G.edgeMeasure e` on any subset `s : Set G.Point`. -/
@[simp, grind =] lemma edgeMeasure_real_apply (e : BEdge) (s : Set G.Point) :
    (G.edgeMeasure e).real s = volume.real (G.edgeMap e ⁻¹' s ∩ Set.Ioo 0 (G.edgeLen e)) := by
  rw [Measure.real_def, Measure.real_def, edgeMeasure_apply]

/-- Ray measure $\mu_r$ on `G.Point`, defined as the pushforward of one-dimensional Lebesgue measure
restricted to `(0, +∞)` along `G.rayMap r`. -/
noncomputable def rayMeasure (r : Ray) : Measure G.Point :=
  Measure.map (G.rayMap r) (volume.restrict (Set.Ioi 0))

/-- Definitional unfolding of `G.rayMeasure r`. -/
lemma rayMeasure_def (r : Ray) :
    G.rayMeasure r = Measure.map (G.rayMap r) (volume.restrict (Set.Ioi 0)) := rfl

/-- `G.rayMeasure r` equals the pushforward of Lebesgue measure on `(0, +∞)` under the interior
embedding `Point.ray r`. -/
theorem rayMeasure_eq_map_point_ray (r : Ray) :
    G.rayMeasure r = Measure.map (Point.ray r) (volume.comap Subtype.val) := by
  have hcomp : (G.rayMap r ∘ ((↑) : Set.Ioi (0 : ℝ) → ℝ)) = Point.ray r :=
    funext fun t ↦ G.rayMap_coe_Ioi r t
  rw [rayMeasure_def, ← map_comap_subtypeVal measurableSet_Ioi,
    Measure.map_map (G.continuous_rayMap r).measurable measurable_subtypeVal, hcomp]

/-- `G.rayMeasure r` agrees with the pushforward of Lebesgue measure restricted to `[0, +∞)`. -/
theorem rayMeasure_eq_map_Ici (r : Ray) :
    G.rayMeasure r = Measure.map (G.rayMap r) (volume.restrict (Set.Ici 0)) := by
  rw [rayMeasure_def, Measure.restrict_congr_set Ioi_ae_eq_Ici]

/-- Evaluation of `G.rayMeasure r` on any subset `s : Set G.Point`. -/
@[simp, grind =] lemma rayMeasure_apply (r : Ray) (s : Set G.Point) :
    G.rayMeasure r s = volume (G.rayMap r ⁻¹' s ∩ Set.Ioi 0) := by
  rw [rayMeasure_eq_map_point_ray, (G.measurableEmbedding_point_ray r).map_apply,
    (MeasurableEmbedding.subtypeVal measurableSet_Ioi).comap_apply,
    image_subtype_val_preimage_point_ray]

/-- Real-valued evaluation of `G.rayMeasure r` on any subset `s : Set G.Point`. -/
@[simp, grind =] lemma rayMeasure_real_apply (r : Ray) (s : Set G.Point) :
    (G.rayMeasure r).real s = volume.real (G.rayMap r ⁻¹' s ∩ Set.Ioi 0) := by
  rw [Measure.real_def, Measure.real_def, rayMeasure_apply]

/-- Canonical one-dimensional Borel length measure $\mu_{\mathcal{G}} := \sum_e \mu_e + \sum_r
\mu_r$ on `G.Point`. -/
noncomputable def lengthMeasure : Measure G.Point :=
  Measure.sum G.edgeMeasure + Measure.sum G.rayMeasure

/-- Definitional unfolding of `G.lengthMeasure`. -/
lemma lengthMeasure_def :
    G.lengthMeasure = Measure.sum G.edgeMeasure + Measure.sum G.rayMeasure := rfl

/-- Evaluation of `G.lengthMeasure` on any subset `s : Set G.Point` for countable `BEdge` and
`Ray`. -/
@[grind =] theorem lengthMeasure_apply [Countable BEdge] [Countable Ray] (s : Set G.Point) :
    G.lengthMeasure s = (∑' e : BEdge, G.edgeMeasure e s) + (∑' r : Ray, G.rayMeasure r s) := by
  rw [lengthMeasure_def, add_apply, Measure.sum_apply_of_countable,
    Measure.sum_apply_of_countable]

/-- On a finite-edge rayless metric multigraph, `G.lengthMeasure` equals the finite sum
`∑ e : BEdge, G.edgeMeasure e`. -/
theorem lengthMeasure_of_rayless [Fintype BEdge] [IsEmpty Ray] :
    G.lengthMeasure = ∑ e : BEdge, G.edgeMeasure e := by
  rw [lengthMeasure_def, Measure.sum_fintype, Measure.sum_of_isEmpty, add_zero]

/-- On a finite-edge rayless metric multigraph, `G.lengthMeasure s` equals the finite sum of
`G.edgeMeasure e s` over all `e : BEdge`. -/
@[grind =] theorem lengthMeasure_apply_of_rayless [Fintype BEdge] [IsEmpty Ray]
    (s : Set G.Point) :
    G.lengthMeasure s = ∑ e : BEdge, G.edgeMeasure e s := by
  rw [lengthMeasure_apply, tsum_fintype, tsum_empty, add_zero]

/-- Real-valued measure identity `G.lengthMeasure.real s = ∑ e : BEdge, (G.edgeMeasure e).real s`
on a finite-edge rayless metric multigraph. -/
@[grind =] theorem lengthMeasure_real_eq_sum [Fintype BEdge] [IsEmpty Ray] (s : Set G.Point) :
    G.lengthMeasure.real s = ∑ e : BEdge, (G.edgeMeasure e).real s := by
  have hne : ∀ e : BEdge, G.edgeMeasure e s ≠ ∞ := fun e ↦ by
    rw [edgeMeasure_apply]
    exact ((measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
  simp only [Measure.real_def, G.lengthMeasure_apply_of_rayless s,
    ENNReal.toReal_sum (fun e _ ↦ hne e)]

end Measures
end MeasureDefinitions

section SubsetMeasuresAndFiniteness

variable {V BEdge Ray : Type*}

private lemma edgeMap_preimage_eq_empty {G : MetricGraph V BEdge Ray} {e : BEdge}
    {s : Set G.Point} (hs : Disjoint s (G.openEdgeSet e)) :
    G.edgeMap e ⁻¹' s ∩ Set.Ioo 0 (G.edgeLen e) = ∅ := by
  ext t; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
  intro ht hmem; rw [G.edgeMap_of_mem_Ioo e hmem] at ht
  exact Set.disjoint_left.mp hs ht (G.edge_mem_openEdgeSet e _)

private lemma rayMap_preimage_eq_empty {G : MetricGraph V BEdge Ray} {r : Ray}
    {s : Set G.Point} (hs : Disjoint s (G.openRaySet r)) :
    G.rayMap r ⁻¹' s ∩ Set.Ioi 0 = ∅ := by
  ext t; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
  intro ht hmem; rw [G.rayMap_of_pos r hmem] at ht
  exact Set.disjoint_left.mp hs ht (G.ray_mem_openRaySet r _)

section PreconnectedSubsetMeasures

variable (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]

/-- Every edge measure assigns measure zero to `G.vertexSet`. -/
theorem edgeMeasure_vertexSet (e : BEdge) : G.edgeMeasure e G.vertexSet = 0 := by
  rw [edgeMeasure_apply, edgeMap_preimage_eq_empty (G.disjoint_vertexSet_openEdgeSet e),
    measure_empty]

/-- Every ray measure assigns measure zero to `G.vertexSet`. -/
theorem rayMeasure_vertexSet (r : Ray) : G.rayMeasure r G.vertexSet = 0 := by
  rw [rayMeasure_apply, rayMap_preimage_eq_empty (G.disjoint_vertexSet_openRaySet r),
    measure_empty]

/-- The vertex set `G.vertexSet` has `G.lengthMeasure`-measure zero unconditionally. -/
@[simp, grind =] theorem lengthMeasure_vertexSet : G.lengthMeasure G.vertexSet = 0 := by
  rw [lengthMeasure_def, add_apply, Measure.sum_apply _ G.isClosed_vertexSet.measurableSet,
    Measure.sum_apply _ G.isClosed_vertexSet.measurableSet]
  simp only [edgeMeasure_vertexSet, rayMeasure_vertexSet, tsum_zero, add_zero]

/-- Every edge measure is atomless on singletons. -/
theorem edgeMeasure_singleton (e : BEdge) (x : G.Point) : G.edgeMeasure e {x} = 0 := by
  rw [edgeMeasure_apply]
  refine Set.Subsingleton.measure_zero (fun s hs t ht ↦ ?_) volume
  have hs_eq : Point.edge e ⟨s, hs.2⟩ = x := by rw [← G.edgeMap_of_mem_Ioo e hs.2]; exact hs.1
  have ht_eq : Point.edge e ⟨t, ht.2⟩ = x := by rw [← G.edgeMap_of_mem_Ioo e ht.2]; exact ht.1
  exact congrArg Subtype.val (point_edge_injective G e (hs_eq.trans ht_eq.symm))

/-- Every ray measure is atomless on singletons. -/
theorem rayMeasure_singleton (r : Ray) (x : G.Point) : G.rayMeasure r {x} = 0 := by
  rw [rayMeasure_apply]
  refine Set.Subsingleton.measure_zero (fun s hs t ht ↦ ?_) volume
  have hs_eq : Point.ray r ⟨s, hs.2⟩ = x := by rw [← G.rayMap_of_pos r hs.2]; exact hs.1
  have ht_eq : Point.ray r ⟨t, ht.2⟩ = x := by rw [← G.rayMap_of_pos r ht.2]; exact ht.1
  exact congrArg Subtype.val (point_ray_injective G r (hs_eq.trans ht_eq.symm))

/-- Every singleton `{x}` in `G.Point` has `G.lengthMeasure`-measure zero unconditionally. -/
@[grind =] theorem lengthMeasure_singleton (x : G.Point) : G.lengthMeasure {x} = 0 := by
  cases x with
  | vertex v =>
    exact measure_mono_null (Set.singleton_subset_iff.mpr (G.vertex_mem_vertexSet v))
      G.lengthMeasure_vertexSet
  | edge e t =>
    have hm : MeasurableSet ({Point.edge e t} : Set G.Point) := by
      simpa only [Set.image_singleton] using
        (G.measurableEmbedding_point_edge e).measurableSet_image.mpr (measurableSet_singleton t)
    rw [lengthMeasure_def, add_apply, Measure.sum_apply _ hm, Measure.sum_apply _ hm]
    simp only [edgeMeasure_singleton, rayMeasure_singleton, tsum_zero, add_zero]
  | ray r t =>
    have hm : MeasurableSet ({Point.ray r t} : Set G.Point) := by
      simpa only [Set.image_singleton] using
        (G.measurableEmbedding_point_ray r).measurableSet_image.mpr (measurableSet_singleton t)
    rw [lengthMeasure_def, add_apply, Measure.sum_apply _ hm, Measure.sum_apply _ hm]
    simp only [edgeMeasure_singleton, rayMeasure_singleton, tsum_zero, add_zero]

/-- Real-valued length measure of every singleton `{x}` is zero. -/
@[simp, grind =] theorem lengthMeasure_real_singleton (x : G.Point) :
    G.lengthMeasure.real {x} = 0 := by
  rw [Measure.real_def, G.lengthMeasure_singleton, ENNReal.toReal_zero]

/-- `G.lengthMeasure` has no atoms. -/
instance instNullSingletonClassLengthMeasure :
    MeasureTheory.NullSingletonClass G.lengthMeasure :=
  ⟨G.lengthMeasure_singleton⟩

/-- Edge `e` assigns `ENNReal.ofReal (G.edgeLen e)` to `G.openEdgeSet e`. -/
theorem edgeMeasure_openEdgeSet_self (e : BEdge) :
    G.edgeMeasure e (G.openEdgeSet e) = ENNReal.ofReal (G.edgeLen e) := by
  have hinter : G.edgeMap e ⁻¹' G.openEdgeSet e ∩ Set.Ioo 0 (G.edgeLen e) =
      Set.Ioo 0 (G.edgeLen e) := inter_eq_right.mpr fun t ht ↦ by
    rw [mem_preimage, G.edgeMap_of_mem_Ioo e ht]; exact G.edge_mem_openEdgeSet e _
  rw [edgeMeasure_apply, hinter, Real.volume_Ioo, sub_zero]

/-- Distinct edges assign measure zero to each other's open interiors. -/
theorem edgeMeasure_openEdgeSet_of_ne {e e' : BEdge} (h : e ≠ e') :
    G.edgeMeasure e (G.openEdgeSet e') = 0 := by
  rw [edgeMeasure_apply, edgeMap_preimage_eq_empty (G.disjoint_openEdgeSet h.symm), measure_empty]

/-- Every ray measure assigns measure zero to every open bounded edge. -/
theorem rayMeasure_openEdgeSet (r : Ray) (e : BEdge) :
    G.rayMeasure r (G.openEdgeSet e) = 0 := by
  rw [rayMeasure_apply, rayMap_preimage_eq_empty (G.disjoint_openEdgeSet_openRaySet e r),
    measure_empty]

/-- Every open bounded edge `G.openEdgeSet e` has length measure `ENNReal.ofReal (G.edgeLen e)`. -/
@[simp, grind =] theorem lengthMeasure_openEdgeSet (e : BEdge) :
    G.lengthMeasure (G.openEdgeSet e) = ENNReal.ofReal (G.edgeLen e) := by
  classical
  rw [lengthMeasure_def, add_apply,
    Measure.sum_apply _ (G.isOpen_openEdgeSet e).measurableSet,
    Measure.sum_apply _ (G.isOpen_openEdgeSet e).measurableSet]
  have hE : (fun e' : BEdge ↦ G.edgeMeasure e' (G.openEdgeSet e)) =
      fun e' ↦ if e' = e then ENNReal.ofReal (G.edgeLen e) else 0 := by
    ext e'; by_cases h : e' = e
    · subst h; simp only [↓reduceIte]; exact G.edgeMeasure_openEdgeSet_self e'
    · simp only [h, ↓reduceIte]; exact G.edgeMeasure_openEdgeSet_of_ne h
  rw [hE, tsum_ite_eq]; simp only [rayMeasure_openEdgeSet, tsum_zero, add_zero]

/-- Every closed bounded edge `G.closedEdgeSet e` has length measure `ENNReal.ofReal (G.edgeLen e)`.
-/
@[simp, grind =] theorem lengthMeasure_closedEdgeSet (e : BEdge) :
    G.lengthMeasure (G.closedEdgeSet e) = ENNReal.ofReal (G.edgeLen e) := by
  have hsub : G.closedEdgeSet e ⊆ G.vertexSet ∪ G.openEdgeSet e := by
    rw [G.closedEdgeSet_eq_insert_union e]
    refine Set.union_subset ?_ Set.subset_union_right
    rintro x (rfl | rfl)
    exacts [Or.inl (G.vertex_mem_vertexSet _), Or.inl (G.vertex_mem_vertexSet _)]
  refine le_antisymm ?_ ?_
  · exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq
      (by rw [G.lengthMeasure_vertexSet, zero_add, G.lengthMeasure_openEdgeSet]))
  · exact (G.lengthMeasure_openEdgeSet e).symm.le.trans
      (measure_mono (G.openEdgeSet_subset_closedEdgeSet e))

/-- Real-valued length measure of `G.openEdgeSet e` equals `G.edgeLen e`. -/
@[simp, grind =] theorem lengthMeasure_real_openEdgeSet (e : BEdge) :
    G.lengthMeasure.real (G.openEdgeSet e) = G.edgeLen e := by
  rw [Measure.real_def, G.lengthMeasure_openEdgeSet, ENNReal.toReal_ofReal (G.edgeLen_nonneg e)]

/-- Real-valued length measure of `G.closedEdgeSet e` equals `G.edgeLen e`. -/
@[simp, grind =] theorem lengthMeasure_real_closedEdgeSet (e : BEdge) :
    G.lengthMeasure.real (G.closedEdgeSet e) = G.edgeLen e := by
  rw [Measure.real_def, G.lengthMeasure_closedEdgeSet, ENNReal.toReal_ofReal (G.edgeLen_nonneg e)]

/-- Every edge measure assigns measure zero to every open ray. -/
theorem edgeMeasure_openRaySet (e : BEdge) (r : Ray) :
    G.edgeMeasure e (G.openRaySet r) = 0 := by
  rw [edgeMeasure_apply, edgeMap_preimage_eq_empty (G.disjoint_openEdgeSet_openRaySet e r).symm,
    measure_empty]

/-- Ray `r` assigns `⊤` to `G.openRaySet r`. -/
theorem rayMeasure_openRaySet_self (r : Ray) : G.rayMeasure r (G.openRaySet r) = ⊤ := by
  have hinter : G.rayMap r ⁻¹' G.openRaySet r ∩ Set.Ioi 0 = Set.Ioi 0 :=
    inter_eq_right.mpr fun t ht ↦ by
      rw [mem_preimage, G.rayMap_of_pos r ht]; exact G.ray_mem_openRaySet r _
  rw [rayMeasure_apply, hinter, Real.volume_Ioi]

/-- Distinct rays assign measure zero to each other's open interiors. -/
theorem rayMeasure_openRaySet_of_ne {r r' : Ray} (h : r ≠ r') :
    G.rayMeasure r (G.openRaySet r') = 0 := by
  rw [rayMeasure_apply, rayMap_preimage_eq_empty (G.disjoint_openRaySet h.symm), measure_empty]

/-- Every open ray `G.openRaySet r` has infinite length measure `⊤`. -/
@[simp, grind =] theorem lengthMeasure_openRaySet (r : Ray) :
    G.lengthMeasure (G.openRaySet r) = ⊤ := by
  classical
  rw [lengthMeasure_def, add_apply,
    Measure.sum_apply _ (G.isOpen_openRaySet r).measurableSet,
    Measure.sum_apply _ (G.isOpen_openRaySet r).measurableSet]
  have hR : (fun r' : Ray ↦ G.rayMeasure r' (G.openRaySet r)) =
      fun r' ↦ if r' = r then (⊤ : ℝ≥0∞) else 0 := by
    ext r'; by_cases h : r' = r
    · subst h; simp only [↓reduceIte]; exact G.rayMeasure_openRaySet_self r'
    · simp only [h, ↓reduceIte]; exact G.rayMeasure_openRaySet_of_ne h
  rw [hR, tsum_ite_eq]; simp only [edgeMeasure_openRaySet, tsum_zero, zero_add]

/-- Every closed ray `G.closedRaySet r` has infinite length measure `⊤`. -/
@[simp, grind =] theorem lengthMeasure_closedRaySet (r : Ray) :
    G.lengthMeasure (G.closedRaySet r) = ⊤ :=
  eq_top_iff.mpr ((G.lengthMeasure_openRaySet r).symm.le.trans
    (measure_mono (G.openRaySet_subset_closedRaySet r)))

private lemma lengthMeasure_iUnion_openEdgeSet [Fintype BEdge] :
    G.lengthMeasure (⋃ e : BEdge, G.openEdgeSet e) = ENNReal.ofReal (∑ e : BEdge, G.edgeLen e) := by
  rw [measure_iUnion (fun _ _ h ↦ G.disjoint_openEdgeSet h)
      (fun e ↦ (G.isOpen_openEdgeSet e).measurableSet),
    tsum_fintype]
  simp_rw [G.lengthMeasure_openEdgeSet]
  exact (ENNReal.ofReal_sum_of_nonneg fun e _ ↦ G.edgeLen_nonneg e).symm

/-- For finitely many bounded edges, `G.compactCore` has length measure
`ENNReal.ofReal (∑ e : BEdge, G.edgeLen e)`. -/
@[simp, grind =] theorem lengthMeasure_compactCore [Fintype BEdge] :
    G.lengthMeasure G.compactCore = ENNReal.ofReal (∑ e : BEdge, G.edgeLen e) := by
  have hsub₁ : (⋃ e : BEdge, G.openEdgeSet e) ⊆ G.compactCore :=
    Set.iUnion_mono fun e ↦ G.openEdgeSet_subset_closedEdgeSet e
  have hsub₂ : G.compactCore ⊆ G.vertexSet ∪ ⋃ e : BEdge, G.openEdgeSet e := by
    rw [compactCore_def]
    refine Set.iUnion_subset fun e ↦ ?_
    rw [G.closedEdgeSet_eq_insert_union e]
    refine Set.union_subset ?_ (Set.subset_union_of_subset_right (Set.subset_iUnion _ e) _)
    rintro x (rfl | rfl)
    exacts [Or.inl (G.vertex_mem_vertexSet _), Or.inl (G.vertex_mem_vertexSet _)]
  refine le_antisymm ?_ ?_
  · exact (measure_mono hsub₂).trans ((measure_union_le _ _).trans_eq
      (by rw [G.lengthMeasure_vertexSet, zero_add, G.lengthMeasure_iUnion_openEdgeSet]))
  · exact (G.lengthMeasure_iUnion_openEdgeSet).symm.le.trans (measure_mono hsub₁)

/-- Real-valued length measure of `G.compactCore` equals `∑ e : BEdge, G.edgeLen e`. -/
@[simp, grind =] theorem lengthMeasure_real_compactCore [Fintype BEdge] :
    G.lengthMeasure.real G.compactCore = ∑ e : BEdge, G.edgeLen e := by
  rw [Measure.real_def, G.lengthMeasure_compactCore,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun e _ ↦ G.edgeLen_nonneg e)]

/-- On a finite-edge rayless metric multigraph, the total length measure of `Set.univ` equals
`ENNReal.ofReal (∑ e : BEdge, G.edgeLen e)`. -/
@[simp, grind =] theorem lengthMeasure_univ_of_rayless [Fintype BEdge] [IsEmpty Ray] :
    G.lengthMeasure Set.univ = ENNReal.ofReal (∑ e : BEdge, G.edgeLen e) := by
  have huniv : (Set.univ : Set G.Point) = G.vertexSet ∪ ⋃ e : BEdge, G.openEdgeSet e := by
    rw [G.univ_eq_vertexSet_union, Set.iUnion_of_empty (s := fun r : Ray ↦ G.openRaySet r),
      Set.union_empty]
  have hdisj : Disjoint G.vertexSet (⋃ e : BEdge, G.openEdgeSet e) :=
    Set.disjoint_iUnion_right.mpr G.disjoint_vertexSet_openEdgeSet
  rw [huniv,
    measure_union hdisj (MeasurableSet.iUnion fun e ↦ (G.isOpen_openEdgeSet e).measurableSet),
    G.lengthMeasure_vertexSet, zero_add, G.lengthMeasure_iUnion_openEdgeSet]

/-- Real-valued total length measure of `Set.univ` on a finite-edge rayless metric multigraph. -/
@[simp, grind =] theorem lengthMeasure_real_univ [Fintype BEdge] [IsEmpty Ray] :
    G.lengthMeasure.real Set.univ = ∑ e : BEdge, G.edgeLen e := by
  rw [Measure.real_def, G.lengthMeasure_univ_of_rayless,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun e _ ↦ G.edgeLen_nonneg e)]

/-- Every edge measure `G.edgeMeasure e` is finite. -/
instance instIsFiniteMeasureEdgeMeasure (e : BEdge) : IsFiniteMeasure (G.edgeMeasure e) where
  measure_univ_lt_top := by
    rw [edgeMeasure_apply, preimage_univ, univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top

/-- Every ray measure `G.rayMeasure r` is $\sigma$-finite. -/
instance instSigmaFiniteRayMeasure (r : Ray) : SigmaFinite (G.rayMeasure r) := by
  refine ⟨⟨⟨fun n ↦ (G.openRaySet r)ᶜ ∪
      Point.ray r '' {t : Set.Ioi (0 : ℝ) | t.val < (n : ℝ) + 1},
    fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [rayMeasure_apply]
    have hsub : G.rayMap r ⁻¹' ((G.openRaySet r)ᶜ ∪
        Point.ray r '' {t : Set.Ioi (0 : ℝ) | t.val < (n : ℝ) + 1}) ∩ Set.Ioi 0 ⊆
        Set.Ioo 0 ((n : ℝ) + 1) := by
      rintro t ⟨ht, ht0⟩
      rcases ht with hnot | ⟨s, hs, hst⟩
      · exact absurd (G.ray_mem_openRaySet r _) (G.rayMap_of_pos r ht0 ▸ hnot)
      · rw [G.rayMap_of_pos r ht0] at hst
        obtain rfl : s = ⟨t, ht0⟩ := point_ray_injective G r hst
        exact ⟨ht0, hs⟩
    exact (measure_mono hsub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ G.openRaySet r
    · obtain ⟨t, rfl⟩ := hx; obtain ⟨n, hn⟩ := exists_nat_gt t.val
      exact Set.mem_iUnion.mpr ⟨n, Or.inr ⟨t, by change t.val < (n : ℝ) + 1; linarith, rfl⟩⟩
    · exact Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩

/-- When `BEdge` and `Ray` are countable, `G.lengthMeasure` is $\sigma$-finite. -/
instance instSigmaFiniteLengthMeasure [Countable BEdge] [Countable Ray] :
    SigmaFinite G.lengthMeasure := by
  let cover : Option (BEdge ⊕ (Ray × ℕ)) → Set G.Point
    | none => G.vertexSet
    | some (.inl e) => G.openEdgeSet e
    | some (.inr (r, n)) => Point.ray r '' {t : Set.Ioi (0 : ℝ) | t.val < (n : ℝ) + 1}
  refine Measure.sigmaFinite_of_countable (Set.countable_range cover) ?_ ?_
  · rintro _ ⟨idx, rfl⟩
    rcases idx with _ | (e | ⟨r, n⟩)
    · rw [G.lengthMeasure_vertexSet]; exact ENNReal.zero_lt_top
    · rw [G.lengthMeasure_openEdgeSet]; exact ENNReal.ofReal_lt_top
    · have hs_sub : cover (some (.inr (r, n))) ⊆ G.openRaySet r := by
        rintro _ ⟨t, _, rfl⟩; exact G.ray_mem_openRaySet r t
      rw [G.lengthMeasure_apply]
      have hE : ∀ e : BEdge, G.edgeMeasure e (cover (some (.inr (r, n)))) = 0 := fun e ↦
        measure_mono_null hs_sub (G.edgeMeasure_openRaySet e r)
      have hR : ∀ r' : Ray, r' ≠ r → G.rayMeasure r' (cover (some (.inr (r, n)))) = 0 :=
        fun r' hr' ↦ measure_mono_null hs_sub (G.rayMeasure_openRaySet_of_ne hr')
      have hself : G.rayMeasure r (cover (some (.inr (r, n)))) < ⊤ := by
        rw [rayMeasure_apply]
        have hsub : G.rayMap r ⁻¹' cover (some (.inr (r, n))) ∩ Set.Ioi 0 ⊆
            Set.Ioo 0 ((n : ℝ) + 1) := by
          rintro t ⟨⟨s, hs, hst⟩, ht0⟩
          rw [G.rayMap_of_pos r ht0] at hst
          obtain rfl : s = ⟨t, ht0⟩ := point_ray_injective G r hst
          exact ⟨ht0, hs⟩
        exact (measure_mono hsub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      classical
      simp_rw [hE, tsum_zero, zero_add, tsum_eq_single r hR]
      exact hself
  · rw [Set.sUnion_range]
    refine Set.eq_univ_of_forall fun x ↦ ?_
    cases x with
    | vertex v => exact Set.mem_iUnion.mpr ⟨none, G.vertex_mem_vertexSet v⟩
    | edge e t => exact Set.mem_iUnion.mpr ⟨some (.inl e), G.edge_mem_openEdgeSet e t⟩
    | ray r t =>
      obtain ⟨n, hn⟩ := exists_nat_gt t.val
      exact Set.mem_iUnion.mpr ⟨some (.inr (r, n)), t, by change t.val < (n : ℝ) + 1; linarith, rfl⟩

/-- When `BEdge` is finite and `Ray` is empty, `G.lengthMeasure` is a finite measure. -/
instance instIsFiniteMeasureLengthMeasure [Finite BEdge] [IsEmpty Ray] :
    IsFiniteMeasure G.lengthMeasure := by
  cases nonempty_fintype BEdge
  exact ⟨G.lengthMeasure_univ_of_rayless ▸ ENNReal.ofReal_lt_top⟩

/-- If `G` has positive infimal edge length and finite `lengthMeasure`, then `G` is combinatorially
compact (`Finite BEdge ∧ IsEmpty Ray`). -/
theorem isCompactGraph_of_isFiniteMeasure_lengthMeasure [Fact G.HasPosInfEdgeLen]
    [IsFiniteMeasure G.lengthMeasure] : G.IsCompactGraph := by
  rw [isCompactGraph_iff]
  refine ⟨?_, ⟨fun r ↦ absurd (G.lengthMeasure_openRaySet r) (measure_ne_top _ _)⟩⟩
  obtain ⟨ℓ₀, hℓ₀, hb⟩ := (Fact.out : G.HasPosInfEdgeLen)
  have hfin := Measure.finite_const_le_meas_of_disjoint_iUnion G.lengthMeasure
    (ENNReal.ofReal_pos.mpr hℓ₀) (fun e ↦ (G.isOpen_openEdgeSet e).measurableSet)
    (fun _ _ h ↦ G.disjoint_openEdgeSet h) (measure_ne_top _ _)
  have huniv : {e : BEdge | ENNReal.ofReal ℓ₀ ≤ G.lengthMeasure (G.openEdgeSet e)} = Set.univ := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [G.lengthMeasure_openEdgeSet]; exact ENNReal.ofReal_le_ofReal (hb e)
  rw [← Set.finite_univ_iff, ← huniv]; exact hfin

/-- For a walk-preconnected metric multigraph with positive infimal edge length (in particular, any
admissible graph), `G.lengthMeasure` is a finite measure iff `G` is combinatorially compact. -/
theorem isFiniteMeasure_lengthMeasure_iff_isCompactGraph [Fact G.HasPosInfEdgeLen] :
    IsFiniteMeasure G.lengthMeasure ↔ G.IsCompactGraph := by
  refine ⟨fun _ ↦ G.isCompactGraph_of_isFiniteMeasure_lengthMeasure, fun hc ↦ ?_⟩
  rw [isCompactGraph_iff] at hc; have := hc.1; have := hc.2; infer_instance

end PreconnectedSubsetMeasures
end SubsetMeasuresAndFiniteness

section EdgewiseIntegration

variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]

/-- Lower Lebesgue integral along `G.edgeMeasure e`. -/
theorem lintegral_edgeMeasure (e : BEdge) (f : G.Point → ℝ≥0∞) :
    ∫⁻ x, f x ∂G.edgeMeasure e = ∫⁻ t in Set.Ioo 0 (G.edgeLen e), f (G.edgeMap e t) := by
  rw [edgeMeasure_eq_map_point_edge, (G.measurableEmbedding_point_edge e).lintegral_map,
    ← lintegral_subtype_comap measurableSet_Ioo]
  exact lintegral_congr fun t ↦ by rw [G.edgeMap_coe_Ioo e t]

/-- Lower Lebesgue integral along `G.rayMeasure r`. -/
theorem lintegral_rayMeasure (r : Ray) (f : G.Point → ℝ≥0∞) :
    ∫⁻ x, f x ∂G.rayMeasure r = ∫⁻ t in Set.Ioi 0, f (G.rayMap r t) := by
  rw [rayMeasure_eq_map_point_ray, (G.measurableEmbedding_point_ray r).lintegral_map,
    ← lintegral_subtype_comap measurableSet_Ioi]
  exact lintegral_congr fun t ↦ by rw [G.rayMap_coe_Ioi r t]

/-- Tonelli edgewise and raywise decomposition for lower Lebesgue integrals with respect to
`G.lengthMeasure`. -/
theorem lintegral_lengthMeasure (f : G.Point → ℝ≥0∞) :
    ∫⁻ x, f x ∂G.lengthMeasure =
      (∑' e : BEdge, ∫⁻ t in Set.Ioo 0 (G.edgeLen e), f (G.edgeMap e t)) +
        (∑' r : Ray, ∫⁻ t in Set.Ioi 0, f (G.rayMap r t)) := by
  rw [lengthMeasure_def, lintegral_add_measure, lintegral_sum_measure, lintegral_sum_measure]
  simp_rw [G.lintegral_edgeMeasure, G.lintegral_rayMeasure]

/-- Finite-edge rayless specialization of `lintegral_lengthMeasure`. -/
theorem lintegral_lengthMeasure_of_rayless [Fintype BEdge] [IsEmpty Ray] (f : G.Point → ℝ≥0∞) :
    ∫⁻ x, f x ∂G.lengthMeasure =
      ∑ e : BEdge, ∫⁻ t in Set.Ioo 0 (G.edgeLen e), f (G.edgeMap e t) := by
  rw [G.lintegral_lengthMeasure, tsum_fintype, tsum_empty, add_zero]

section Bochner

variable {E : Type*} [NormedAddCommGroup E]

/-- Bochner integrability with respect to `G.edgeMeasure e` is equivalent to `IntegrableOn` along
`G.edgeMap e` on `(0, G.edgeLen e)`. -/
theorem integrable_edgeMeasure_iff (e : BEdge) (f : G.Point → E) :
    Integrable f (G.edgeMeasure e) ↔
      IntegrableOn (fun t ↦ f (G.edgeMap e t)) (Set.Ioo 0 (G.edgeLen e)) volume := by
  rw [edgeMeasure_eq_map_point_edge, (G.measurableEmbedding_point_edge e).integrable_map_iff,
    IntegrableOn, ← map_comap_subtypeVal measurableSet_Ioo,
    (MeasurableEmbedding.subtypeVal measurableSet_Ioo).integrable_map_iff]
  exact integrable_congr (Filter.Eventually.of_forall fun t ↦
    congrArg f (G.edgeMap_coe_Ioo e t).symm)

/-- Bochner integrability with respect to `G.rayMeasure r` is equivalent to `IntegrableOn` along
`G.rayMap r` on `(0, +∞)`. -/
theorem integrable_rayMeasure_iff (r : Ray) (f : G.Point → E) :
    Integrable f (G.rayMeasure r) ↔
      IntegrableOn (fun t ↦ f (G.rayMap r t)) (Set.Ioi 0) volume := by
  rw [rayMeasure_eq_map_point_ray, (G.measurableEmbedding_point_ray r).integrable_map_iff,
    IntegrableOn, ← map_comap_subtypeVal measurableSet_Ioi,
    (MeasurableEmbedding.subtypeVal measurableSet_Ioi).integrable_map_iff]
  exact integrable_congr (Filter.Eventually.of_forall fun t ↦
    congrArg f (G.rayMap_coe_Ioi r t).symm)

/-- Characterization of Bochner integrability with respect to `G.lengthMeasure` for countable
`BEdge` and `Ray`. -/
theorem integrable_lengthMeasure_iff [Countable BEdge] [Countable Ray] (f : G.Point → E) :
    Integrable f G.lengthMeasure ↔
      (∀ e : BEdge,
        IntegrableOn (fun t ↦ f (G.edgeMap e t)) (Set.Ioo 0 (G.edgeLen e)) volume) ∧
      (∀ r : Ray, IntegrableOn (fun t ↦ f (G.rayMap r t)) (Set.Ioi 0) volume) ∧
      Summable (fun e : BEdge ↦ ∫ t in (0 : ℝ)..G.edgeLen e, ‖f (G.edgeMap e t)‖) ∧
      Summable (fun r : Ray ↦ ∫ t in Set.Ioi 0, ‖f (G.rayMap r t)‖) := by
  rw [lengthMeasure_def, integrable_add_measure, integrable_sum_measure_iff,
    integrable_sum_measure_iff]
  have hE : ∀ e : BEdge, ∫ x, ‖f x‖ ∂G.edgeMeasure e =
      ∫ t in (0 : ℝ)..G.edgeLen e, ‖f (G.edgeMap e t)‖ := fun e ↦ by
    rw [edgeMeasure_eq_map_point_edge, (G.measurableEmbedding_point_edge e).integral_map,
      intervalIntegral.integral_of_le (G.edgeLen_nonneg e),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← integral_subtype_comap measurableSet_Ioo]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦
      congrArg (fun p ↦ ‖f p‖) (G.edgeMap_coe_Ioo e t).symm)
  have hR : ∀ r : Ray, ∫ x, ‖f x‖ ∂G.rayMeasure r =
      ∫ t in Set.Ioi 0, ‖f (G.rayMap r t)‖ := fun r ↦ by
    rw [rayMeasure_eq_map_point_ray, (G.measurableEmbedding_point_ray r).integral_map,
      ← integral_subtype_comap measurableSet_Ioi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦
      congrArg (fun p ↦ ‖f p‖) (G.rayMap_coe_Ioi r t).symm)
  simp_rw [G.integrable_edgeMeasure_iff, G.integrable_rayMeasure_iff, hE, hR]
  tauto

/-- On a finite-edge rayless metric multigraph, `f` is `G.lengthMeasure`-integrable iff each edge
restriction is integrable on `(0, G.edgeLen e)`. -/
theorem integrable_lengthMeasure_of_rayless_iff [Finite BEdge] [IsEmpty Ray] (f : G.Point → E) :
    Integrable f G.lengthMeasure ↔
      ∀ e : BEdge, IntegrableOn (fun t ↦ f (G.edgeMap e t)) (Set.Ioo 0 (G.edgeLen e)) volume := by
  rw [G.integrable_lengthMeasure_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun r ↦ IsEmpty.elim ‹IsEmpty Ray› r,
    Summable.of_finite, Summable.of_finite⟩⟩

section NormedSpaceBochner

variable [NormedSpace ℝ E]

/-- Bochner integral along `G.edgeMeasure e`. -/
theorem integral_edgeMeasure (e : BEdge) (f : G.Point → E) :
    ∫ x, f x ∂G.edgeMeasure e = ∫ t in Set.Ioo 0 (G.edgeLen e), f (G.edgeMap e t) := by
  rw [edgeMeasure_eq_map_point_edge, (G.measurableEmbedding_point_edge e).integral_map,
    ← integral_subtype_comap measurableSet_Ioo]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦
    congrArg f (G.edgeMap_coe_Ioo e t).symm)

/-- Interval-integral form of `integral_edgeMeasure` over `0..(G.edgeLen e)`. -/
theorem integral_edgeMeasure_eq_intervalIntegral (e : BEdge) (f : G.Point → E) :
    ∫ x, f x ∂G.edgeMeasure e = ∫ t in (0 : ℝ)..G.edgeLen e, f (G.edgeMap e t) := by
  rw [G.integral_edgeMeasure e f, intervalIntegral.integral_of_le (G.edgeLen_nonneg e),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- Bochner integral along `G.rayMeasure r`. -/
theorem integral_rayMeasure (r : Ray) (f : G.Point → E) :
    ∫ x, f x ∂G.rayMeasure r = ∫ t in Set.Ioi 0, f (G.rayMap r t) := by
  rw [rayMeasure_eq_map_point_ray, (G.measurableEmbedding_point_ray r).integral_map,
    ← integral_subtype_comap measurableSet_Ioi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦
    congrArg f (G.rayMap_coe_Ioi r t).symm)

/-- Edgewise and raywise Bochner integral formula with respect to `G.lengthMeasure`. -/
theorem integral_lengthMeasure {f : G.Point → E} (hf : Integrable f G.lengthMeasure) :
    ∫ x, f x ∂G.lengthMeasure =
      (∑' e : BEdge, ∫ t in (0 : ℝ)..G.edgeLen e, f (G.edgeMap e t)) +
        (∑' r : Ray, ∫ t in Set.Ioi 0, f (G.rayMap r t)) := by
  rw [lengthMeasure_def] at hf ⊢
  obtain ⟨hfE, hfR⟩ := integrable_add_measure.mp hf
  rw [integral_add_measure hfE hfR, integral_sum_measure hfE, integral_sum_measure hfR]
  simp_rw [G.integral_edgeMeasure_eq_intervalIntegral, G.integral_rayMeasure]

/-- Finite-sum Bochner integral formula on a finite-edge rayless metric multigraph. -/
theorem integral_lengthMeasure_of_rayless [Fintype BEdge] [IsEmpty Ray] {f : G.Point → E}
    (hf : Integrable f G.lengthMeasure) :
    ∫ x, f x ∂G.lengthMeasure = ∑ e : BEdge, ∫ t in (0 : ℝ)..G.edgeLen e, f (G.edgeMap e t) := by
  rw [G.integral_lengthMeasure hf, tsum_fintype, tsum_empty, add_zero]

end NormedSpaceBochner
end Bochner
end EdgewiseIntegration

section CombIsoAndWedge

private lemma map_sub_left_volume_restrict_Ioo (L : ℝ) :
    Measure.map (fun t : ℝ ↦ L - t) (volume.restrict (Set.Ioo 0 L)) =
      volume.restrict (Set.Ioo 0 L) := by
  have hcomp : (fun t : ℝ ↦ L - t) = (fun t : ℝ ↦ L + t) ∘ (fun t : ℝ ↦ (-1 : ℝ) * t) := by
    ext t; simp [sub_eq_add_neg]
  have hmap_vol : Measure.map (fun t : ℝ ↦ L - t) (volume : Measure ℝ) = volume := by
    rw [hcomp, ← Measure.map_map (measurable_const_add L) (measurable_const_mul (-1 : ℝ)),
      Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0), abs_inv, abs_neg, abs_one, inv_one,
      ENNReal.ofReal_one, one_smul, map_add_left_eq_self]
  ext s hs
  have hpre_Ioo : (fun t : ℝ ↦ L - t) ⁻¹' Set.Ioo 0 L = Set.Ioo 0 L := by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have hm : Measurable (fun t : ℝ ↦ L - t) := measurable_const_sub L
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hs.preimage hm), Measure.restrict_apply hs]
  conv_lhs => rw [← hpre_Ioo, ← preimage_inter]
  rw [← Measure.map_apply hm (hs.inter measurableSet_Ioo), hmap_vol]

private lemma measure_sum_sum {α ι₁ ι₂ : Type*} [MeasurableSpace α] (μ : ι₁ ⊕ ι₂ → Measure α) :
    Measure.sum μ = Measure.sum (fun i ↦ μ (.inl i)) + Measure.sum (fun j ↦ μ (.inr j)) := by
  ext s hs
  rw [add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  exact CompleteLattice.summable.tsum_sum CompleteLattice.summable

section IsoLengthMeasure

variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
  {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
  [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]

/-- Every combinatorial metric-graph isomorphism pushes forward `G₁.lengthMeasure` to
`G₂.lengthMeasure` via `φ.toIsometryEquiv`. -/
@[simp, grind =] theorem CombIso.map_lengthMeasure (φ : G₁.CombIso G₂) :
    Measure.map φ.toIsometryEquiv G₁.lengthMeasure = G₂.lengthMeasure := by
  classical
  have hPhi : Measurable φ.toIsometryEquiv := φ.toIsometryEquiv.continuous.measurable
  have hE : ∀ e₁ : BEdge₁,
      Measure.map φ.toIsometryEquiv (G₁.edgeMeasure e₁) = G₂.edgeMeasure (φ.bEdgeEquiv e₁) := by
    intro e₁
    rw [edgeMeasure_def, Measure.map_map hPhi (G₁.continuous_edgeMap e₁).measurable]
    by_cases hc : G₂.src (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.src e₁) ∧
        G₂.tgt (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.tgt e₁)
    · have hfn : φ.toIsometryEquiv ∘ G₁.edgeMap e₁ = G₂.edgeMap (φ.bEdgeEquiv e₁) :=
        funext fun t ↦ φ.pointEquiv_edgeMap_of_preserve e₁ hc t
      rw [hfn, ← φ.edgeLen_eq e₁, edgeMeasure_def]
    · have hfn : φ.toIsometryEquiv ∘ G₁.edgeMap e₁ =
          G₂.edgeMap (φ.bEdgeEquiv e₁) ∘ (fun t ↦ G₁.edgeLen e₁ - t) :=
        funext fun t ↦ φ.pointEquiv_edgeMap_of_reverse e₁ hc t
      rw [hfn, ← Measure.map_map (G₂.continuous_edgeMap _).measurable (measurable_const_sub _),
        map_sub_left_volume_restrict_Ioo, ← φ.edgeLen_eq e₁, edgeMeasure_def]
  have hR : ∀ r₁ : Ray₁,
      Measure.map φ.toIsometryEquiv (G₁.rayMeasure r₁) = G₂.rayMeasure (φ.rayEquiv r₁) := by
    intro r₁
    have hfn : φ.toIsometryEquiv ∘ G₁.rayMap r₁ = G₂.rayMap (φ.rayEquiv r₁) :=
      funext fun t ↦ φ.toIsometryEquiv_rayMap r₁ t
    rw [rayMeasure_def, Measure.map_map hPhi (G₁.continuous_rayMap r₁).measurable, hfn,
      rayMeasure_def]
  rw [lengthMeasure_def, Measure.map_add _ _ hPhi, Measure.map_sum hPhi.aemeasurable,
    Measure.map_sum hPhi.aemeasurable]
  simp_rw [hE, hR]
  change Measure.sum (G₂.edgeMeasure ∘ φ.bEdgeEquiv) +
    Measure.sum (G₂.rayMeasure ∘ φ.rayEquiv) = G₂.lengthMeasure
  rw [Measure.sum_comp_equiv φ.bEdgeEquiv G₂.edgeMeasure,
    Measure.sum_comp_equiv φ.rayEquiv G₂.rayMeasure, ← lengthMeasure_def]

/-- `CombIso.toIsometryEquiv` preserves `lengthMeasure` of arbitrary subsets. -/
@[simp, grind =] theorem CombIso.lengthMeasure_image (φ : G₁.CombIso G₂) (s : Set G₁.Point) :
    G₂.lengthMeasure (φ.toIsometryEquiv '' s) = G₁.lengthMeasure s := by
  let e : G₁.Point ≃ᵐ G₂.Point := φ.toIsometryEquiv.toHomeomorph.toMeasurableEquiv
  have he : (e : G₁.Point → G₂.Point) = φ.toIsometryEquiv := rfl
  rw [← φ.map_lengthMeasure, ← he, MeasurableEquiv.map_apply, Set.preimage_image_eq s e.injective]

/-- `CombIso.toIsometryEquiv` preserves real-valued `lengthMeasure` of arbitrary subsets. -/
@[simp, grind =] theorem CombIso.lengthMeasure_real_image (φ : G₁.CombIso G₂) (s : Set G₁.Point) :
    G₂.lengthMeasure.real (φ.toIsometryEquiv '' s) = G₁.lengthMeasure.real s := by
  rw [Measure.real_def, Measure.real_def, φ.lengthMeasure_image]

end IsoLengthMeasure

section WedgeLengthMeasure

variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}

/-- Canonical length measure of a pointed wedge sum decomposes as the sum of the pushforward length
measures of its two branches. -/
theorem pointedWedge_lengthMeasure (G₁ : MetricGraph V₁ BEdge₁ Ray₁)
    (G₂ : MetricGraph V₂ BEdge₂ Ray₂) [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (v₁ : V₁) (v₂ : V₂) :
    (G₁.pointedWedge G₂ v₁ v₂).lengthMeasure =
      Measure.map (G₁.pointedWedgeInl G₂ v₁ v₂) G₁.lengthMeasure +
        Measure.map (G₁.pointedWedgeInr G₂ v₁ v₂) G₂.lengthMeasure := by
  let W := G₁.pointedWedge G₂ v₁ v₂
  let inl := G₁.pointedWedgeInl G₂ v₁ v₂
  let inr := G₁.pointedWedgeInr G₂ v₁ v₂
  have hinl : Measurable inl := (isometry_pointedWedgeInl G₁ G₂ v₁ v₂).continuous.measurable
  have hinr : Measurable inr := (isometry_pointedWedgeInr G₁ G₂ v₁ v₂).continuous.measurable
  have hE₁ : ∀ e : BEdge₁, Measure.map inl (G₁.edgeMeasure e) = W.edgeMeasure (.inl e) := by
    intro e
    have hfn : inl ∘ G₁.edgeMap e = W.edgeMap (.inl e) :=
      funext fun t ↦ pointedWedgeInl_edgeMap G₁ G₂ v₁ v₂ e t
    rw [edgeMeasure_def, Measure.map_map hinl (G₁.continuous_edgeMap e).measurable, hfn,
      ← pointedWedge_edgeLen_inl G₁ G₂ v₁ v₂ e, edgeMeasure_def]
  have hE₂ : ∀ e : BEdge₂, Measure.map inr (G₂.edgeMeasure e) = W.edgeMeasure (.inr e) := by
    intro e
    have hfn : inr ∘ G₂.edgeMap e = W.edgeMap (.inr e) :=
      funext fun t ↦ pointedWedgeInr_edgeMap G₁ G₂ v₁ v₂ e t
    rw [edgeMeasure_def, Measure.map_map hinr (G₂.continuous_edgeMap e).measurable, hfn,
      ← pointedWedge_edgeLen_inr G₁ G₂ v₁ v₂ e, edgeMeasure_def]
  have hR₁ : ∀ r : Ray₁, Measure.map inl (G₁.rayMeasure r) = W.rayMeasure (.inl r) := by
    intro r
    have hfn : inl ∘ G₁.rayMap r = W.rayMap (.inl r) :=
      funext fun t ↦ pointedWedgeInl_rayMap G₁ G₂ v₁ v₂ r t
    rw [rayMeasure_def, Measure.map_map hinl (G₁.continuous_rayMap r).measurable, hfn,
      rayMeasure_def]
  have hR₂ : ∀ r : Ray₂, Measure.map inr (G₂.rayMeasure r) = W.rayMeasure (.inr r) := by
    intro r
    have hfn : inr ∘ G₂.rayMap r = W.rayMap (.inr r) :=
      funext fun t ↦ pointedWedgeInr_rayMap G₁ G₂ v₁ v₂ r t
    rw [rayMeasure_def, Measure.map_map hinr (G₂.continuous_rayMap r).measurable, hfn,
      rayMeasure_def]
  rw [lengthMeasure_def, measure_sum_sum W.edgeMeasure, measure_sum_sum W.rayMeasure,
    add_add_add_comm, lengthMeasure_def, lengthMeasure_def,
    Measure.map_add _ _ hinl, Measure.map_add _ _ hinr,
    Measure.map_sum hinl.aemeasurable, Measure.map_sum hinl.aemeasurable,
    Measure.map_sum hinr.aemeasurable, Measure.map_sum hinr.aemeasurable]
  simp_rw [hE₁, hE₂, hR₁, hR₂]

/-- Canonical length measure of a rayless pointed wedge sum decomposes as the sum of the
pushforward length measures of its two branches. -/
theorem pointedWedgeRayless_lengthMeasure (G₁ : MetricGraph V₁ BEdge₁ Empty)
    (G₂ : MetricGraph V₂ BEdge₂ Empty) [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (v₁ : V₁) (v₂ : V₂) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).lengthMeasure =
      Measure.map (G₁.pointedWedgeRaylessInl G₂ v₁ v₂) G₁.lengthMeasure +
        Measure.map (G₁.pointedWedgeRaylessInr G₂ v₁ v₂) G₂.lengthMeasure := by
  let φ := G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂
  let Φ := φ.toIsometryEquiv
  have hΦsymm : Measurable Φ.symm := Φ.symm.continuous.measurable
  have hinl_m : Measurable (G₁.pointedWedgeInl G₂ v₁ v₂) :=
    (isometry_pointedWedgeInl G₁ G₂ v₁ v₂).continuous.measurable
  have hinr_m : Measurable (G₁.pointedWedgeInr G₂ v₁ v₂) :=
    (isometry_pointedWedgeInr G₁ G₂ v₁ v₂).continuous.measurable
  have hcomp_l : Φ.symm ∘ G₁.pointedWedgeInl G₂ v₁ v₂ = G₁.pointedWedgeRaylessInl G₂ v₁ v₂ :=
    funext fun x ↦ by
      rw [Function.comp_apply, CombIso.toIsometryEquiv_symm, CombIso.toIsometryEquiv_def,
        ← CombIso.pointEquiv_symm, pointedWedgeRaylessInl_def]
  have hcomp_r : Φ.symm ∘ G₁.pointedWedgeInr G₂ v₁ v₂ = G₁.pointedWedgeRaylessInr G₂ v₁ v₂ :=
    funext fun y ↦ by
      rw [Function.comp_apply, CombIso.toIsometryEquiv_symm, CombIso.toIsometryEquiv_def,
        ← CombIso.pointEquiv_symm, pointedWedgeRaylessInr_def]
  calc (G₁.pointedWedgeRayless G₂ v₁ v₂).lengthMeasure
      = Measure.map Φ.symm (Measure.map Φ (G₁.pointedWedgeRayless G₂ v₁ v₂).lengthMeasure) := by
        rw [Measure.map_map hΦsymm Φ.continuous.measurable,
          show (Φ.symm ∘ Φ : _ → _) = id from funext fun z ↦ Φ.symm_apply_apply z, Measure.map_id]
    _ = Measure.map Φ.symm (G₁.pointedWedge G₂ v₁ v₂).lengthMeasure := by rw [φ.map_lengthMeasure]
    _ = Measure.map (G₁.pointedWedgeRaylessInl G₂ v₁ v₂) G₁.lengthMeasure +
          Measure.map (G₁.pointedWedgeRaylessInr G₂ v₁ v₂) G₂.lengthMeasure := by
        rw [pointedWedge_lengthMeasure, Measure.map_add _ _ hΦsymm,
          Measure.map_map hΦsymm hinl_m, Measure.map_map hΦsymm hinr_m, hcomp_l, hcomp_r]

/-- Canonical length measure of `G.attachLeafSegment v₀ L hL` decomposes as the sum of the
pushforward length measures of `G` and the attached leaf segment `segmentGraph L hL`. -/
theorem attachLeafSegment_lengthMeasure (G : MetricGraph V₁ BEdge₁ Empty)
    [Fact G.IsPreconnected] (v₀ : V₁) (L : ℝ) (hL : 0 < L)
    [Fact (G.attachLeafSegment v₀ L hL).IsPreconnected] :
    (G.attachLeafSegment v₀ L hL).lengthMeasure =
      Measure.map (G.pointedWedgeRaylessInl (segmentGraph L hL) v₀ false) G.lengthMeasure +
        Measure.map (G.pointedWedgeRaylessInr (segmentGraph L hL) v₀ false)
          (segmentGraph L hL).lengthMeasure :=
  pointedWedgeRayless_lengthMeasure G (segmentGraph L hL) v₀ false

end WedgeLengthMeasure
end CombIsoAndWedge

section Witnesses

/-- The trivial single-vertex tree `trivialTree` has identically zero length measure. -/
theorem lengthMeasure_trivialTree : trivialTree.lengthMeasure = 0 := by
  rw [lengthMeasure_def, Measure.sum_of_isEmpty, Measure.sum_of_isEmpty, add_zero]

/-- Real-valued length measure on `trivialTree` vanishes on every subset. -/
theorem lengthMeasure_real_trivialTree (s : Set trivialTree.Point) :
    trivialTree.lengthMeasure.real s = 0 := by
  rw [lengthMeasure_trivialTree, measureReal_zero_apply]

/-- On `segmentGraph L hL`, the length measure of the image of `[a, b] ⊆ [0, L]` equals
`ENNReal.ofReal (b - a)`. -/
theorem lengthMeasure_segmentGraph_image_Icc {L : ℝ} (hL : 0 < L) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ L) :
    (segmentGraph L hL).lengthMeasure ((segmentGraph L hL).edgeMap () '' Set.Icc a b) =
      ENNReal.ofReal (b - a) := by
  have hinj : Set.InjOn ((segmentGraph L hL).edgeMap ()) (Set.Icc 0 L) :=
    ((segmentGraph L hL).injOn_edgeMap_Icc_iff ()).mpr Bool.false_ne_true
  have hinter : (segmentGraph L hL).edgeMap () ⁻¹'
      ((segmentGraph L hL).edgeMap () '' Set.Icc a b) ∩ Set.Ioo 0 ((segmentGraph L hL).edgeLen ()) =
      Set.Icc a b ∩ Set.Ioo 0 L := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_image, segmentGraph_edgeLen]
    refine ⟨?_, fun ⟨ht_ab, ht_L⟩ ↦ ⟨⟨t, ht_ab, rfl⟩, ht_L⟩⟩
    rintro ⟨⟨u, hu, hu_eq⟩, ht⟩
    exact ⟨hinj ⟨ha.trans hu.1, hu.2.trans hb⟩ ⟨ht.1.le, ht.2.le⟩ hu_eq ▸ hu, ht⟩
  have hsub₁ : Set.Ioo a b ⊆ Set.Icc a b ∩ Set.Ioo 0 L := fun t ht ↦
    ⟨⟨ht.1.le, ht.2.le⟩, ha.trans_lt ht.1, ht.2.trans_le hb⟩
  rw [lengthMeasure_apply_of_rayless, Fintype.sum_unique, PUnit.default_eq_unit, edgeMeasure_apply,
    hinter]
  exact le_antisymm ((measure_mono inter_subset_left).trans_eq (by rw [Real.volume_Icc]))
    ((by rw [Real.volume_Ioo] : ENNReal.ofReal (b - a) = volume (Set.Ioo a b)).trans_le
      (measure_mono hsub₁))

/-- On `segmentGraph L hL`, the real-valued length measure of the image of `[a, b] ⊆ [0, L]`
equals `b - a`. -/
theorem lengthMeasure_real_segmentGraph_image_Icc {L : ℝ} (hL : 0 < L) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    (segmentGraph L hL).lengthMeasure.real ((segmentGraph L hL).edgeMap () '' Set.Icc a b) =
      b - a := by
  rw [Measure.real_def, lengthMeasure_segmentGraph_image_Icc hL ha hb,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Positive witness on the unit segment graph: `closedEdgeSet ()` has real length measure `1`. -/
theorem lengthMeasure_real_unitSegment_closedEdgeSet :
    (segmentGraph 1 zero_lt_one).lengthMeasure.real
      ((segmentGraph 1 zero_lt_one).closedEdgeSet ()) = 1 := by
  simp

/-- Positive witness on the unit segment graph: subinterval `[a, b] ⊆ [0, 1]` has real length
measure `b - a`. -/
theorem lengthMeasure_real_unitSegment_image_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    (segmentGraph 1 zero_lt_one).lengthMeasure.real
      ((segmentGraph 1 zero_lt_one).edgeMap () '' Set.Icc a b) = b - a :=
  lengthMeasure_real_segmentGraph_image_Icc zero_lt_one ha hab hb

/-- Negative/unbounded witness: a single-ray admissible graph has $\sigma$-finite non-finite
`lengthMeasure` assigning `⊤` to its open ray (and real-valued totalization `0`). -/
theorem exists_not_isFiniteMeasure_lengthMeasure :
    ∃ (G : MetricGraph PUnit.{1} Empty PUnit.{1}) (_ : Fact G.IsAdmissible),
      SigmaFinite G.lengthMeasure ∧ G.lengthMeasure (G.openRaySet ()) = ⊤ ∧
      ¬ IsFiniteMeasure G.lengthMeasure ∧ G.lengthMeasure.real (G.openRaySet ()) = 0 := by
  let G : MetricGraph PUnit.{1} Empty PUnit.{1} :=
    ofEdgeLen Empty.elim Empty.elim Empty.elim (fun e ↦ e.elim) (fun _ ↦ ())
  have hconn : G.IsConnected := ⟨⟨()⟩, fun u v ↦ by cases u; cases v; exact ⟨.nil ()⟩⟩
  have hadm : G.IsAdmissible := by
    rw [isAdmissible_iff]
    exact ⟨hconn, ⟨.inr ()⟩, inferInstance, inferInstance, fun _ ↦ inferInstance,
      ⟨1, zero_lt_one, fun e ↦ e.elim⟩⟩
  have hFact : Fact G.IsAdmissible := ⟨hadm⟩
  refine ⟨G, hFact, inferInstance, G.lengthMeasure_openRaySet (), ?_, ?_⟩
  · intro hfin
    exact measure_ne_top G.lengthMeasure (G.openRaySet ()) (G.lengthMeasure_openRaySet ())
  · rw [Measure.real_def, G.lengthMeasure_openRaySet (), ENNReal.toReal_top]

end Witnesses

end MetricGraph
