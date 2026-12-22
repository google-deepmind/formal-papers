/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint

import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Measurable Metric Projections onto Compact Sets

This module develops Borel-measurable metric projections onto compact (not necessarily convex)
subsets of metric, normed, and real inner product spaces, consolidating single-valued nearest-point
maps onto `VariationalAnalysis.IsMetricProj`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Nearest-point maps on pseudometric, seminormed, and metric spaces**: `IsNearestPointMap`
   (consolidated onto `VariationalAnalysis.IsMetricProj`) characterizes maps `χ : E → E` sending
   every `x` to a distance minimizer in `D`, with pointwise distance and norm optimality
   (`IsNearestPointMap.dist_le`, `IsNearestPointMap.norm_sub_le`), exact attainment of
   `Metric.infDist x D` (`IsNearestPointMap.dist_eq_infDist`), and metric-space fixed-point,
   idempotence, and range identities (`IsNearestPointMap.apply_eq_self`, `IsNearestPointMap.idem`,
   `IsNearestPointMap.range_eq`).
2. **Borel-measurable metric projections onto compact sets**: `IsMeasurableProjectionOn` combines
   measurability with `IsNearestPointMap`, and `metricProjection D : E → E` provides a canonical
   proof-argument-free projection operator that is unconditionally measurable for every `D : Set E`
   (`measurable_metricProjection`). Over any metric space equipped with its Borel σ-algebra (without
   ambient separability or completeness assumptions), `exists_isMeasurableProjectionOn_of_isCompact`
   establishes existence on nonempty compact sets via `Continuous.exists_measurable_isMinOn` on the
   compact Polish subspace fiber `↥D`.
3. **Convex Hilbert-space specialization**: in a real inner product space, every nearest-point map
   onto a nonempty complete convex set coincides pointwise with `GameTheory.hilbertProjection`
   (`IsNearestPointMap.eq_hilbertProjection`). Consequently, for nonempty compact convex sets in a
   Borel real inner product space, `metricProjection D` equals `GameTheory.hilbertProjection`,
   satisfies the obtuse-angle variational inequality and firm non-expansiveness, is globally
   `1`-Lipschitz continuous (`lipschitzWith_one_metricProjection`), and satisfies the Fejér
   attraction bound `‖metricProjection D x - y‖ ≤ ‖x - y‖` for `y ∈ D`
   (`norm_metricProjection_sub_le_of_mem`).
4. **Nonconvex two-point benchmark and sharpness of convexity**: on `twoPointSet := {-1, 1} ⊆ ℝ`,
   `metricProjection twoPointSet` evaluates to `1` on `(0, ∞)` and `-1` on `(-∞, 0)`, fails to be
   continuous or `1`-Lipschitz, and strictly expands distance to `1 ∈ twoPointSet` at `x = -1 / 4`
   (`‖(-1 : ℝ) / 4 - 1‖ < ‖metricProjection twoPointSet ((-1 : ℝ) / 4) - 1‖`), proving that
   `Convex ℝ D` in `norm_metricProjection_sub_le_of_mem` is sharp.

## Main definitions

* `CompactProjection.IsNearestPointMap`: nearest-point map predicate on a pseudometric space
  (defined as `VariationalAnalysis.IsMetricProj`).
* `CompactProjection.IsMeasurableProjectionOn`: measurable nearest-point projection predicate.
* `CompactProjection.metricProjection`: canonical totalized Borel-measurable metric projection.
* `CompactProjection.twoPointSet`: symmetric two-point nonconvex benchmark `{-1, 1} ⊆ ℝ`.

## Main results

- `CompactProjection.isNearestPointMap_eq_isMetricProj`,
  `CompactProjection.isNearestPointMap_iff_isMetricProj`,
  `CompactProjection.IsNearestPointMap.mem`, `CompactProjection.IsNearestPointMap.isMinOn`,
  `CompactProjection.IsNearestPointMap.dist_le`,
  `CompactProjection.IsNearestPointMap.dist_eq_infDist`,
  `CompactProjection.IsNearestPointMap.norm_sub_le`,
  `CompactProjection.IsNearestPointMap.apply_eq_self`, `CompactProjection.IsNearestPointMap.idem`,
  `CompactProjection.IsNearestPointMap.range_eq`: nearest-point maps and their metric/normed API.
- `CompactProjection.IsMeasurableProjectionOn`, `CompactProjection.isMeasurableProjectionOn_def`,
  `CompactProjection.isMeasurableProjectionOn_iff`, `CompactProjection.metricProjection`,
  `CompactProjection.metricProjection_def`, `CompactProjection.measurable_metricProjection`,
  `CompactProjection.exists_isMeasurableProjectionOn_of_isCompact`,
  `CompactProjection.isMeasurableProjectionOn_metricProjection`,
  `CompactProjection.isNearestPointMap_metricProjection`, `CompactProjection.metricProjection_mem`,
  `CompactProjection.dist_metricProjection_le`, `CompactProjection.norm_sub_metricProjection_le`,
  `CompactProjection.dist_metricProjection_eq_infDist`,
  `CompactProjection.metricProjection_eq_self`, `CompactProjection.metricProjection_idem`,
  `CompactProjection.range_metricProjection`, `CompactProjection.metricProjection_singleton`:
  measurable metric projections and Kuratowski–Ryll-Nardzewski compact existence.
- `CompactProjection.IsNearestPointMap.eq_hilbertProjection`,
  `CompactProjection.metricProjection_eq_hilbertProjection`,
  `CompactProjection.inner_metricProjection_le_zero`,
  `CompactProjection.norm_metricProjection_sub_sq_le_inner`,
  `CompactProjection.lipschitzWith_one_metricProjection`,
  `CompactProjection.continuous_metricProjection`,
  `CompactProjection.norm_metricProjection_sub_le_of_mem`: convex Hilbert-space coincidence,
  `1`-Lipschitz continuity, and Fejér attraction.
- `CompactProjection.twoPointSet`, `CompactProjection.isCompact_twoPointSet`,
  `CompactProjection.twoPointSet_nonempty`, `CompactProjection.not_convex_twoPointSet`,
  `CompactProjection.metricProjection_twoPointSet_of_pos`,
  `CompactProjection.metricProjection_twoPointSet_of_neg`,
  `CompactProjection.not_continuous_metricProjection_twoPointSet`,
  `CompactProjection.not_lipschitzWith_one_metricProjection_twoPointSet`,
  `CompactProjection.norm_sub_lt_norm_metricProjection_twoPointSet_sub`: nonconvex two-point
  benchmark and hypothesis-sharpness witnesses.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer, Berlin, 1998, doi:10.1007/978-3-642-02431-3,
  ISBN 3-540-62772-3.
* J.-P. Aubin and H. Frankowska, *Set-Valued Analysis*, Modern Birkhäuser Classics, Birkhäuser,
  Boston, 2009, doi:10.1007/978-0-8176-4848-0, ISBN 978-0-8176-4847-3.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017,
  doi:10.1007/978-3-319-48311-5, ISBN 978-3-319-48310-8.
* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms I:
  Fundamentals*, Grundlehren der mathematischen Wissenschaften **305**, Springer, Berlin, 1993,
  doi:10.1007/978-3-662-02796-7, ISBN 978-3-540-56850-6.
* Kwok Pui Choi, Enzio Hai Hong Kam, Tze Leung Lai, Xin T. Tong, Weng Kee Wong, *Exploration
  Enhancement of Nature-Inspired Swarm-based Optimization Algorithms*, arXiv:2103.11113 (2021)
  (source licensed under CC BY 4.0).

## Tags

metric projection, measurable selection, compact sets, Kuratowski–Ryll-Nardzewski, Hilbert
projection, nonexpansive
-/

public section

open scoped Topology

namespace CompactProjection

/-! ### 1. Nearest-Point Maps on Pseudometric, Seminormed, and Metric Spaces -/

section NearestPointPseudoMetric

variable {E : Type*} [PseudoMetricSpace E]

/-- A map `χ : E → E` on a pseudometric space `E` is a nearest-point map onto `D : Set E` if
it is a single-valued metric projection selector onto `D` (`VariationalAnalysis.IsMetricProj`). -/
@[expose]
def IsNearestPointMap (D : Set E) (χ : E → E) : Prop :=
  VariationalAnalysis.IsMetricProj D χ

/-- Definitional equality identifying `CompactProjection.IsNearestPointMap` with
`VariationalAnalysis.IsMetricProj`. -/
theorem isNearestPointMap_eq_isMetricProj (D : Set E) (χ : E → E) :
    IsNearestPointMap D χ = VariationalAnalysis.IsMetricProj D χ :=
  rfl

/-- Logical equivalence identifying `CompactProjection.IsNearestPointMap` with
`VariationalAnalysis.IsMetricProj`. -/
theorem isNearestPointMap_iff_isMetricProj {D : Set E} {χ : E → E} :
    IsNearestPointMap D χ ↔ VariationalAnalysis.IsMetricProj D χ :=
  Iff.rfl

/-- Logical equivalence unfolding `CompactProjection.IsNearestPointMap`. -/
@[grind =]
theorem isNearestPointMap_iff {D : Set E} {χ : E → E} :
    IsNearestPointMap D χ ↔ ∀ x, χ x ∈ D ∧ IsMinOn (fun y ↦ dist y x) D (χ x) := by
  refine ⟨fun h x ↦ ⟨h.apply_mem x, isMinOn_iff.mpr fun y hy ↦ ?_⟩,
    fun h x ↦ ⟨(h x).1, fun z hz ↦ ?_⟩⟩
  · simpa only [dist_comm] using h.dist_le x hy
  · simpa only [dist_comm] using isMinOn_iff.mp (h x).2 z hz

/-- Definitional unfolding of `CompactProjection.IsNearestPointMap`. -/
theorem isNearestPointMap_def (D : Set E) (χ : E → E) :
    IsNearestPointMap D χ = (∀ x, χ x ∈ D ∧ IsMinOn (fun y ↦ dist y x) D (χ x)) :=
  propext isNearestPointMap_iff

/-- Any nearest-point map `χ` onto `D` maps every `x : E` into `D`. -/
theorem IsNearestPointMap.mem {D : Set E} {χ : E → E} (h : IsNearestPointMap D χ) (x : E) :
    χ x ∈ D :=
  VariationalAnalysis.IsMetricProj.apply_mem h x

/-- For any nearest-point map `χ` onto `D` and `x : E`, `y ↦ dist y x` attains its minimum on `D`
at `χ x`. -/
theorem IsNearestPointMap.isMinOn {D : Set E} {χ : E → E} (h : IsNearestPointMap D χ) (x : E) :
    IsMinOn (fun y ↦ dist y x) D (χ x) :=
  isMinOn_iff.mpr fun _ hy ↦ by
    simpa only [dist_comm] using VariationalAnalysis.IsMetricProj.dist_le h x hy

/-- Pointwise distance optimality of a nearest-point map: for every `x : E` and `y ∈ D`,
`dist (χ x) x ≤ dist y x`. -/
theorem IsNearestPointMap.dist_le {D : Set E} {χ : E → E} (h : IsNearestPointMap D χ) (x : E)
    {y : E} (hy : y ∈ D) : dist (χ x) x ≤ dist y x := by
  simpa only [dist_comm] using VariationalAnalysis.IsMetricProj.dist_le h x hy

/-- Every nearest-point map onto `D` attains the infimum set distance `Metric.infDist x D` at every
`x : E`. -/
theorem IsNearestPointMap.dist_eq_infDist {D : Set E} {χ : E → E} (h : IsNearestPointMap D χ)
    (x : E) : dist (χ x) x = Metric.infDist x D := by
  simpa only [dist_comm] using VariationalAnalysis.IsMetricProj.dist_eq_infDist h x

/-- On a nonempty space `E`, any subset `D` admitting a nearest-point map is nonempty. -/
theorem IsNearestPointMap.nonempty [Nonempty E] {D : Set E} {χ : E → E}
    (h : IsNearestPointMap D χ) : D.Nonempty :=
  ⟨χ (Classical.arbitrary E), h.mem (Classical.arbitrary E)⟩

/-- On a nonempty space `E`, there exists no nearest-point map onto the empty set `∅`. -/
theorem not_exists_isNearestPointMap_empty [Nonempty E] :
    ¬ ∃ χ : E → E, IsNearestPointMap (∅ : Set E) χ :=
  fun ⟨_, h⟩ ↦ Set.not_nonempty_empty h.nonempty

end NearestPointPseudoMetric

section NearestPointSeminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Norm optimality of a nearest-point map in a seminormed additive group: for every `x : E` and
`y ∈ D`, `‖χ x - x‖ ≤ ‖y - x‖`. -/
theorem IsNearestPointMap.norm_sub_le {D : Set E} {χ : E → E} (h : IsNearestPointMap D χ) (x : E)
    {y : E} (hy : y ∈ D) : ‖χ x - x‖ ≤ ‖y - x‖ := by
  simpa only [dist_eq_norm] using h.dist_le x hy

end NearestPointSeminormed

section NearestPointMetric

variable {E : Type*} [MetricSpace E]

/-- On a metric space, any nearest-point map onto `D` fixes every point `x ∈ D`. -/
theorem IsNearestPointMap.apply_eq_self {D : Set E} {χ : E → E} (h : IsNearestPointMap D χ)
    {x : E} (hx : x ∈ D) : χ x = x :=
  VariationalAnalysis.IsMetricProj.apply_eq_self_of_mem h hx

/-- Every nearest-point map onto `D` in a metric space is idempotent: `χ (χ x) = χ x`. -/
theorem IsNearestPointMap.idem {D : Set E} {χ : E → E} (h : IsNearestPointMap D χ) (x : E) :
    χ (χ x) = χ x :=
  VariationalAnalysis.IsMetricProj.idempotent h x

/-- The range of any nearest-point map onto `D` in a metric space equals `D`. -/
theorem IsNearestPointMap.range_eq {D : Set E} {χ : E → E} (h : IsNearestPointMap D χ) :
    Set.range χ = D :=
  Set.Subset.antisymm (Set.range_subset_iff.2 h.mem) fun x hx ↦ ⟨x, h.apply_eq_self hx⟩

end NearestPointMetric

/-! ### 2. Measurable Projections and Kuratowski–Ryll-Nardzewski Compact Existence -/

section MeasurableProjectionPseudoMetric

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- A map `χ : E → E` on a measurable pseudometric space is a measurable metric projection onto
`D : Set E` if `χ` is measurable and is a nearest-point map onto `D`. -/
@[expose]
def IsMeasurableProjectionOn (D : Set E) (χ : E → E) : Prop :=
  Measurable χ ∧ IsNearestPointMap D χ

/-- Definitional unfolding of `CompactProjection.IsMeasurableProjectionOn`. -/
theorem isMeasurableProjectionOn_def (D : Set E) (χ : E → E) :
    IsMeasurableProjectionOn D χ = (Measurable χ ∧ IsNearestPointMap D χ) :=
  rfl

/-- Logical equivalence unfolding `CompactProjection.IsMeasurableProjectionOn`. -/
@[grind =]
theorem isMeasurableProjectionOn_iff {D : Set E} {χ : E → E} :
    IsMeasurableProjectionOn D χ ↔ Measurable χ ∧ IsNearestPointMap D χ :=
  Iff.rfl

/-- Any measurable metric projection onto `D` is measurable. -/
theorem IsMeasurableProjectionOn.measurable {D : Set E} {χ : E → E}
    (h : IsMeasurableProjectionOn D χ) : Measurable χ :=
  h.1

/-- Any measurable metric projection onto `D` is a nearest-point map onto `D`. -/
theorem IsMeasurableProjectionOn.isNearestPointMap {D : Set E} {χ : E → E}
    (h : IsMeasurableProjectionOn D χ) : IsNearestPointMap D χ :=
  h.2

/-- On a nonempty space `E`, there exists no measurable metric projection onto `∅`. -/
theorem not_exists_isMeasurableProjectionOn_empty [Nonempty E] :
    ¬ ∃ χ : E → E, IsMeasurableProjectionOn (∅ : Set E) χ :=
  fun ⟨χ, h⟩ ↦ not_exists_isNearestPointMap_empty ⟨χ, h.isNearestPointMap⟩

/-- Canonical Borel-measurable metric projection onto `D : Set E`, selecting a measurable
nearest-point map onto `D` whenever one exists and defaulting to `id` otherwise. -/
@[expose]
noncomputable def metricProjection (D : Set E) : E → E := by
  classical
  exact if h : ∃ χ : E → E, IsMeasurableProjectionOn D χ then h.choose else id

/-- Definitional unfolding of `CompactProjection.metricProjection`. -/
theorem metricProjection_def (D : Set E) :
    metricProjection D = @dite (E → E) (∃ χ : E → E, IsMeasurableProjectionOn D χ)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ id) :=
  rfl

/-- The canonical metric projection `metricProjection D` is unconditionally measurable for every
subset `D : Set E`. -/
@[fun_prop]
theorem measurable_metricProjection (D : Set E) : Measurable (metricProjection D) := by
  rw [metricProjection_def]
  split_ifs with h
  · exact h.choose_spec.measurable
  · exact measurable_id

/-- Whenever no measurable metric projection onto `D` exists, `metricProjection D` reduces to the
identity map `id`. -/
theorem metricProjection_of_not_exists {D : Set E}
    (h : ¬ ∃ χ : E → E, IsMeasurableProjectionOn D χ) :
    metricProjection D = id := by
  rw [metricProjection_def, dite_eq_right h]

/-- On a nonempty space `E`, the canonical metric projection onto `∅` is `id`. -/
@[simp]
theorem metricProjection_empty [Nonempty E] : metricProjection (∅ : Set E) = id :=
  metricProjection_of_not_exists not_exists_isMeasurableProjectionOn_empty

end MeasurableProjectionPseudoMetric

section CompactMeasurableExistence

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Kuratowski–Ryll-Nardzewski existence of Borel-measurable compact metric projections**: for
every nonempty compact subset `D` of a metric space `E` equipped with its Borel σ-algebra, there
exists a Borel-measurable metric projection `χ : E → E` onto `D`. -/
theorem exists_isMeasurableProjectionOn_of_isCompact {D : Set E} (hD : IsCompact D)
    (hne : D.Nonempty) : ∃ χ : E → E, IsMeasurableProjectionOn D χ := by
  have : CompactSpace ↥D := isCompact_iff_compactSpace.mp hD
  have : Nonempty ↥D := hne.to_subtype
  let F : E → ↥D → ℝ := fun z y ↦ dist y.val z
  have hF_cont : Continuous (Function.uncurry F) :=
    (continuous_subtypeVal.comp continuous_snd).dist continuous_fst
  have hmin (z : E) : ∃ y : ↥D, IsMinOn (F z) Set.univ y := by
    have hFz : Continuous (F z) := continuous_subtypeVal.dist continuous_const
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hFz.continuousOn
    exact ⟨y, hy⟩
  obtain ⟨T, hT_meas, hT_min⟩ := hF_cont.exists_measurable_isMinOn hmin
  refine ⟨fun x ↦ (T x).val, measurable_subtypeVal.comp hT_meas, fun x ↦ ⟨(T x).property, ?_⟩⟩
  intro y hy
  simpa only [F, dist_comm] using isMinOn_iff.mp (hT_min x) ⟨y, hy⟩ (Set.mem_univ _)

/-- For any nonempty compact subset `D` of a Borel metric space `E`, `metricProjection D` is a
Borel-measurable metric projection onto `D`. -/
theorem isMeasurableProjectionOn_metricProjection {D : Set E} (hD : IsCompact D)
    (hne : D.Nonempty) : IsMeasurableProjectionOn D (metricProjection D) := by
  have hex := exists_isMeasurableProjectionOn_of_isCompact hD hne
  rw [metricProjection_def, dite_eq_left hex]
  exact hex.choose_spec

/-- For any nonempty compact subset `D` of a Borel metric space `E`, `metricProjection D` is a
nearest-point map onto `D`. -/
theorem isNearestPointMap_metricProjection {D : Set E} (hD : IsCompact D) (hne : D.Nonempty) :
    IsNearestPointMap D (metricProjection D) :=
  (isMeasurableProjectionOn_metricProjection hD hne).isNearestPointMap

/-- The canonical metric projection of any `x : E` onto a nonempty compact set `D` belongs to
`D`. -/
theorem metricProjection_mem {D : Set E} (hD : IsCompact D) (hne : D.Nonempty) (x : E) :
    metricProjection D x ∈ D :=
  (isNearestPointMap_metricProjection hD hne).mem x

/-- Pointwise distance optimality of `metricProjection D` onto a nonempty compact set `D`: for
every `x : E` and `y ∈ D`, `dist (metricProjection D x) x ≤ dist y x`. -/
theorem dist_metricProjection_le {D : Set E} (hD : IsCompact D) (hne : D.Nonempty) (x : E)
    {y : E} (hy : y ∈ D) : dist (metricProjection D x) x ≤ dist y x :=
  (isNearestPointMap_metricProjection hD hne).dist_le x hy

/-- `metricProjection D x` attains `Metric.infDist x D` for every nonempty compact set `D` and
`x : E`. -/
theorem dist_metricProjection_eq_infDist {D : Set E} (hD : IsCompact D) (hne : D.Nonempty)
    (x : E) : dist (metricProjection D x) x = Metric.infDist x D :=
  (isNearestPointMap_metricProjection hD hne).dist_eq_infDist x

/-- Every point `x` lying in a compact set `D` is fixed by `metricProjection D`. -/
@[simp]
theorem metricProjection_eq_self {D : Set E} (hD : IsCompact D) {x : E} (hx : x ∈ D) :
    metricProjection D x = x :=
  (isNearestPointMap_metricProjection hD ⟨x, hx⟩).apply_eq_self hx

/-- Idempotence of `metricProjection D` onto any nonempty compact subset `D` of a Borel metric
space. -/
@[simp]
theorem metricProjection_idem {D : Set E} (hD : IsCompact D) (hne : D.Nonempty) (x : E) :
    metricProjection D (metricProjection D x) = metricProjection D x :=
  (isNearestPointMap_metricProjection hD hne).idem x

/-- The range of `metricProjection D` equals `D` for any nonempty compact subset `D` of a Borel
metric space. -/
theorem range_metricProjection {D : Set E} (hD : IsCompact D) (hne : D.Nonempty) :
    Set.range (metricProjection D) = D :=
  (isNearestPointMap_metricProjection hD hne).range_eq

/-- Projecting onto a singleton `{a}` in a Borel metric space sends every point `x` to `a`. -/
@[simp]
theorem metricProjection_singleton (a x : E) : metricProjection ({a} : Set E) x = a :=
  Set.mem_singleton_iff.mp (metricProjection_mem isCompact_singleton (Set.singleton_nonempty a) x)

end CompactMeasurableExistence

section CompactMeasurableNormed

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Norm optimality of `metricProjection D` onto a nonempty compact subset `D` of a Borel normed
additive group: for every `x : E` and `y ∈ D`, `‖metricProjection D x - x‖ ≤ ‖y - x‖`. -/
theorem norm_sub_metricProjection_le {D : Set E} (hD : IsCompact D) (hne : D.Nonempty) (x : E)
    {y : E} (hy : y ∈ D) : ‖metricProjection D x - x‖ ≤ ‖y - x‖ :=
  (isNearestPointMap_metricProjection hD hne).norm_sub_le x hy

end CompactMeasurableNormed

/-! ### 3. Convex Hilbert-Space Specialization and Non-Expansiveness -/

section HilbertNearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space `E`, every nearest-point map `χ` onto a nonempty complete convex
subset `D` coincides pointwise with `GameTheory.hilbertProjection D hne hcomp hconv`. -/
theorem IsNearestPointMap.eq_hilbertProjection {D : Set E} {χ : E → E}
    (h : IsNearestPointMap D χ) (hne : D.Nonempty) (hcomp : IsComplete D) (hconv : Convex ℝ D)
    (x : E) : χ x = GameTheory.hilbertProjection D hne hcomp hconv x := by
  have hq : GameTheory.hilbertProjection D hne hcomp hconv x ∈
      VariationalAnalysis.nearestPts D x :=
    (VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex hconv).2
      ⟨GameTheory.hilbertProjection_mem D hne hcomp hconv x,
        fun _ hz ↦ GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv x hz⟩
  exact VariationalAnalysis.subsingleton_nearestPts_of_convex hconv x (h x) hq

end HilbertNearestPoint

section HilbertCompactProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- For a nonempty compact convex subset `D` of a Borel real inner product space `E`,
`metricProjection D` agrees pointwise with `GameTheory.hilbertProjection`. -/
theorem metricProjection_eq_hilbertProjection {D : Set E} (hD : IsCompact D) (hne : D.Nonempty)
    (hconv : Convex ℝ D) (x : E) :
    metricProjection D x = GameTheory.hilbertProjection D hne hD.isComplete hconv x :=
  (isNearestPointMap_metricProjection hD hne).eq_hilbertProjection hne hD.isComplete hconv x

/-- Obtuse-angle variational characterization of `metricProjection D` onto a nonempty compact
convex subset `D` of a Borel real inner product space. -/
theorem inner_metricProjection_le_zero {D : Set E} (hD : IsCompact D) (hne : D.Nonempty)
    (hconv : Convex ℝ D) (x : E) {y : E} (hy : y ∈ D) :
    inner ℝ (x - metricProjection D x) (y - metricProjection D x) ≤ 0 := by
  rw [metricProjection_eq_hilbertProjection hD hne hconv x]
  exact GameTheory.inner_hilbertProjection_le_zero hne hD.isComplete hconv x hy

/-- Firm non-expansiveness of `metricProjection D` onto a nonempty compact convex subset `D` of a
Borel real inner product space. -/
theorem norm_metricProjection_sub_sq_le_inner {D : Set E} (hD : IsCompact D) (hne : D.Nonempty)
    (hconv : Convex ℝ D) (x₁ x₂ : E) :
    ‖metricProjection D x₁ - metricProjection D x₂‖ ^ 2 ≤
      inner ℝ (x₁ - x₂) (metricProjection D x₁ - metricProjection D x₂) := by
  rw [metricProjection_eq_hilbertProjection hD hne hconv x₁,
    metricProjection_eq_hilbertProjection hD hne hconv x₂]
  exact GameTheory.norm_hilbertProjection_sub_sq_le_inner hne hD.isComplete hconv x₁ x₂

/-- Global `1`-Lipschitz continuity (non-expansiveness) of `metricProjection D` onto a nonempty
compact convex subset `D` of a Borel real inner product space. -/
theorem lipschitzWith_one_metricProjection {D : Set E} (hD : IsCompact D) (hne : D.Nonempty)
    (hconv : Convex ℝ D) : LipschitzWith 1 (metricProjection D) :=
  (isNearestPointMap_metricProjection hD hne).lipschitzWith_one_of_convex hconv

/-- Continuity of `metricProjection D` onto a nonempty compact convex subset `D` of a Borel real
inner product space. -/
theorem continuous_metricProjection {D : Set E} (hD : IsCompact D) (hne : D.Nonempty)
    (hconv : Convex ℝ D) : Continuous (metricProjection D) :=
  (lipschitzWith_one_metricProjection hD hne hconv).continuous

/-- Fejér attraction of `metricProjection D` to any feasible point `y ∈ D` when `D` is a compact
convex subset of a Borel real inner product space: `‖metricProjection D x - y‖ ≤ ‖x - y‖`. -/
theorem norm_metricProjection_sub_le_of_mem {D : Set E} (hD : IsCompact D) (hconv : Convex ℝ D)
    (x : E) {y : E} (hy : y ∈ D) : ‖metricProjection D x - y‖ ≤ ‖x - y‖ := by
  have hlip := (lipschitzWith_one_metricProjection hD ⟨y, hy⟩ hconv).dist_le_mul x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, metricProjection_eq_self hD hy] using hlip

end HilbertCompactProjection

/-! ### 4. Nonconvex Two-Point Benchmark and Sharpness of Convexity -/

section TwoPointBenchmark

/-- The symmetric two-point nonconvex compact benchmark subset `{-1, 1} ⊆ ℝ`. -/
@[expose]
def twoPointSet : Set ℝ :=
  {-1, 1}

/-- Definitional unfolding of `CompactProjection.twoPointSet`. -/
theorem twoPointSet_def : twoPointSet = ({-1, 1} : Set ℝ) :=
  rfl

/-- Membership characterization for `CompactProjection.twoPointSet`. -/
@[simp, grind =]
theorem mem_twoPointSet_iff {x : ℝ} : x ∈ twoPointSet ↔ x = -1 ∨ x = 1 := by
  simp [twoPointSet]

/-- The two-point set `{-1, 1} ⊆ ℝ` is compact. -/
theorem isCompact_twoPointSet : IsCompact twoPointSet :=
  ((Set.finite_singleton (1 : ℝ)).insert (-1)).isCompact

/-- The two-point set `{-1, 1} ⊆ ℝ` is nonempty. -/
theorem twoPointSet_nonempty : twoPointSet.Nonempty :=
  ⟨-1, by simp⟩

/-- The two-point set `{-1, 1} ⊆ ℝ` is not convex over `ℝ`. -/
theorem not_convex_twoPointSet : ¬ Convex ℝ twoPointSet := by
  intro hconv
  have hmid : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈ twoPointSet :=
    hconv (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)
  norm_num [mem_twoPointSet_iff] at hmid

/-- On the positive half-line `0 < x`, `metricProjection twoPointSet x = 1`. -/
theorem metricProjection_twoPointSet_of_pos {x : ℝ} (hx : 0 < x) :
    metricProjection twoPointSet x = 1 := by
  have hmem : metricProjection twoPointSet x ∈
      VariationalAnalysis.nearestPts ({-1, 1} : Set ℝ) x :=
    (isNearestPointMap_metricProjection isCompact_twoPointSet twoPointSet_nonempty) x
  rwa [VariationalAnalysis.nearestPts_pair_neg_one_one_of_pos hx, Set.mem_singleton_iff] at hmem

/-- On the negative half-line `x < 0`, `metricProjection twoPointSet x = -1`. -/
theorem metricProjection_twoPointSet_of_neg {x : ℝ} (hx : x < 0) :
    metricProjection twoPointSet x = -1 := by
  have hmem : metricProjection twoPointSet x ∈
      VariationalAnalysis.nearestPts ({-1, 1} : Set ℝ) x :=
    (isNearestPointMap_metricProjection isCompact_twoPointSet twoPointSet_nonempty) x
  rwa [VariationalAnalysis.nearestPts_pair_neg_one_one_of_neg hx, Set.mem_singleton_iff] at hmem

private lemma eq_of_continuous_metricProjection_twoPointSet_seq {u : ℕ → ℝ} {c : ℝ}
    (hcont : Continuous (metricProjection twoPointSet))
    (hlim : Filter.Tendsto u Filter.atTop (𝓝 0))
    (hconst : ∀ n, metricProjection twoPointSet (u n) = c) :
    metricProjection twoPointSet 0 = c := by
  have hseq : Filter.Tendsto (fun _ : ℕ ↦ c) Filter.atTop
      (𝓝 (metricProjection twoPointSet 0)) := by
    rw [← show metricProjection twoPointSet ∘ u = fun _ ↦ c from funext hconst]
    exact hcont.continuousAt.tendsto.comp hlim
  exact tendsto_nhds_unique hseq tendsto_const_nhds

/-- The canonical metric projection onto `twoPointSet = {-1, 1}` is not continuous on `ℝ`. -/
theorem not_continuous_metricProjection_twoPointSet :
    ¬ Continuous (metricProjection twoPointSet) := by
  intro hcont
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hu_pos : ∀ n, 0 < u n := fun _ ↦ Nat.one_div_pos_of_nat
  have hu_lim : Filter.Tendsto u Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h0_one := eq_of_continuous_metricProjection_twoPointSet_seq hcont hu_lim
    fun n ↦ metricProjection_twoPointSet_of_pos (hu_pos n)
  have h0_neg := eq_of_continuous_metricProjection_twoPointSet_seq hcont
    (by simpa using hu_lim.neg)
    fun n ↦ metricProjection_twoPointSet_of_neg (neg_lt_zero.mpr (hu_pos n))
  linarith

/-- For every Lipschitz constant `K : NNReal`, `metricProjection twoPointSet` fails to be
`K`-Lipschitz on `ℝ`. -/
theorem not_lipschitzWith_metricProjection_twoPointSet (K : NNReal) :
    ¬ LipschitzWith K (metricProjection twoPointSet) :=
  fun hlip ↦ not_continuous_metricProjection_twoPointSet hlip.continuous

/-- `metricProjection twoPointSet` is not `1`-Lipschitz continuous on `ℝ`, showing that convexity
in `lipschitzWith_one_metricProjection` cannot be omitted. -/
theorem not_lipschitzWith_one_metricProjection_twoPointSet :
    ¬ LipschitzWith 1 (metricProjection twoPointSet) :=
  not_lipschitzWith_metricProjection_twoPointSet 1

/-- At the query point `x = -1 / 4` and feasible point `1 ∈ twoPointSet`, projecting onto the
nonconvex compact set `twoPointSet` strictly increases distance (`5 / 4 < 2`), proving that
`Convex ℝ D` in `norm_metricProjection_sub_le_of_mem` is sharp. -/
theorem norm_sub_lt_norm_metricProjection_twoPointSet_sub :
    ‖(-1 : ℝ) / 4 - 1‖ < ‖metricProjection twoPointSet ((-1 : ℝ) / 4) - 1‖ := by
  rw [metricProjection_twoPointSet_of_neg (by norm_num : (-1 : ℝ) / 4 < 0)]
  norm_num

/-- Existential witness on `twoPointSet` showing that `‖metricProjection D x - y‖ ≤ ‖x - y‖` can
fail for `y ∈ D` when `D` is compact and nonempty but nonconvex. -/
theorem exists_mem_twoPointSet_norm_sub_lt_norm_metricProjection_sub :
    ∃ x y : ℝ, y ∈ twoPointSet ∧ ‖x - y‖ < ‖metricProjection twoPointSet x - y‖ :=
  ⟨(-1 : ℝ) / 4, 1, by simp, norm_sub_lt_norm_metricProjection_twoPointSet_sub⟩

end TwoPointBenchmark

end CompactProjection
