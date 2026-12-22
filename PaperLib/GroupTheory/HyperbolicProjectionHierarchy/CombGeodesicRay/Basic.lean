module

public import PaperLib.AlgebraicTopology.Cohomology.GromovBoundaryCohomology
public import PaperLib.Geometry.Horofunction.Compactification
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.FineGraph
public import PaperLib.Topology.MetricSpace.GromovBoundary.VisualMetric
public import Mathlib.Data.Nat.Dist
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Combinatorial Geodesic Rays, Polish Boundaries, and Horofunction Sectors

This module establishes the foundations of combinatorial geodesic ray bundles and horofunction
sectors on connected Rips-hyperbolic simple graphs, following Marquis and Sabok (2020,
Sections 3–4):

1. **Roughly geodesic graph metrics, boundary functoriality, and Polish boundary spaces**: for any
   connected simple graph `Γ`, its shortest-walk metric induces the discrete topology on `V` and is
   `0`-roughly geodesic (`SimpleGraph.Connected.isRoughlyGeodesicWith_zero`,
   `SimpleGraph.Connected.isRoughlyGeodesic`). Graph isomorphisms between connected Rips-hyperbolic
   graphs induce boundary maps and homeomorphisms unified directly onto the canonical
   `Metric.gromovBoundaryMap` and `Metric.gromovBoundaryHomeomorph` carriers. For countable `V`,
   `Metric.GromovBoundary o`, `Metric.HorofunctionCompactification o`, and `Metric.Horoboundary o`
   are Polish spaces.
2. **Combinatorial geodesic rays and bundles**: `SimpleGraph.IsCombGeodesicRay`,
   `SimpleGraph.cgrSet` ($\mathrm{CGR}(x, \eta)$), and `SimpleGraph.geodesicRayBundle`
   ($\mathrm{Geo}(x, \eta)$), with boundary limits, $2\nu$-closeness of coterminal rays,
   convergence criteria in `Metric.GromovBoundary o`, König ray extraction, and fine-graph ray
   existence.
3. **Horofunction limits, limit sets, and combinatorial sectors**: eventual stabilization of
   $m \mapsto d_\Gamma(z, \gamma(m)) - d_\Gamma(o, \gamma(m))$ along any ray `γ`, its horoboundary
   limit `SimpleGraph.cgrHoroLimit` ($\xi_\gamma$), the basepoint-independent limit set
   `SimpleGraph.horoLimitSet` ($\Xi(\eta)$), and the combinatorial sector `SimpleGraph.combSector`
   ($Q(x, \xi)$) with Marquis–Sabok's characterizations via metric betweenness and Busemann
   increments $\xi(y) - \xi(x) = -d_\Gamma(x, y)$.

## Main declarations

- `SimpleGraph.Connected.discreteTopology`, `SimpleGraph.Connected.isRoughlyGeodesicWith_zero`,
  `SimpleGraph.Connected.isRoughlyGeodesic`, `SimpleGraph.IsRipsHyperbolicWith.isGromovHyperbolic`,
  `SimpleGraph.Iso.gromovBoundaryMap`, `SimpleGraph.Iso.gromovBoundaryMap_mk`,
  `SimpleGraph.Iso.continuous_gromovBoundaryMap`, `SimpleGraph.Iso.gromovBoundaryHomeomorph`,
  `SimpleGraph.Iso.gromovBoundaryHomeomorph_mk`, `SimpleGraph.Iso.gromovBoundaryHomeomorph_apply`,
  `SimpleGraph.Iso.gromovBoundaryHomeomorph_symm`,
  `SimpleGraph.IsRipsHyperbolicWith.separableSpace_gromovBoundary`,
  `SimpleGraph.IsRipsHyperbolicWith.secondCountableTopology_gromovBoundary`,
  `SimpleGraph.IsRipsHyperbolicWith.polishSpace_gromovBoundary`,
  `SimpleGraph.Connected.polishSpace_horofunctionCompactification`,
  `SimpleGraph.Connected.polishSpace_horoboundary`
- `SimpleGraph.IsCombGeodesicRay`, `SimpleGraph.IsCombGeodesicRay.adj_succ`,
  `SimpleGraph.IsCombGeodesicRay.shift`, `SimpleGraph.IsCombGeodesicRay.walk`,
  `SimpleGraph.IsCombGeodesicRay.isGromovSeq`, `SimpleGraph.IsCombGeodesicRay.limit`,
  `SimpleGraph.IsCombGeodesicRay.limit_shift`,
  `SimpleGraph.IsCombGeodesicRay.limit_eq_iff_bdd_dist`,
  `SimpleGraph.IsCombGeodesicRay.dist_le_two_mul_of_limit_eq`, `SimpleGraph.cgrSet`,
  `SimpleGraph.geodesicRayBundle`, `SimpleGraph.dist_le_two_mul_of_mem_cgrSet`,
  `SimpleGraph.tendsto_gromovBoundary_iff_cgrSet_close`,
  `SimpleGraph.nonempty_cgrSet_of_finite_geodesic_slice`, `SimpleGraph.nonempty_cgrSet_of_isFine`
- `SimpleGraph.cgrHoroLimit`, `SimpleGraph.cgrHoroLimit_apply_eq`,
  `SimpleGraph.cgrHoroLimit_mem_horoboundary`, `SimpleGraph.cgrHoroLimit_shift`,
  `SimpleGraph.horoLimitSet`, `SimpleGraph.horoLimitSet_eq_of_basepoint`, `SimpleGraph.combSector`,
  `SimpleGraph.mem_combSector_iff_horofunction`, `SimpleGraph.mem_combSector_iff_exists_dist_add_eq`

## References

* Chris Karpinski, *Hyperfiniteness of boundary actions of relatively hyperbolic groups*,
  arXiv:2212.00236 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set TopologicalSpace Topology
open scoped ENNReal

namespace SimpleGraph

/-! ### 1. Discrete Graph Metric, Boundary Homeomorphisms, and Polishness -/

section PolishBoundaries

variable {V : Type*} {Γ : SimpleGraph V}

/-- The shortest-walk metric on any connected simple graph induces the discrete topology on its
vertex set `V`. -/
theorem Connected.discreteTopology (hconn : Γ.Connected) :
    @DiscreteTopology V hconn.metricSpace.toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace V := hconn.metricSpace
  rw [discreteTopology_iff_singleton_mem_nhds]
  intro x
  refine Filter.mem_of_superset (Metric.ball_mem_nhds x zero_lt_one) fun y hy ↦ ?_
  have hy' : (Γ.dist y x : ℝ) < 1 := Metric.mem_ball.mp hy
  have hlt : Γ.dist y x < 1 := by exact_mod_cast hy'
  exact hconn.dist_eq_zero_iff.mp (by omega)

/-- Every connected simple graph is `0`-roughly geodesic in its shortest-walk metric. -/
theorem Connected.isRoughlyGeodesicWith_zero (hconn : Γ.Connected) :
    @Metric.IsRoughlyGeodesicWith 0 V hconn.metricSpace.toPseudoMetricSpace := by
  let _ := hconn.metricSpace
  refine ⟨le_rfl, fun x y ↦ ⟨(hconn.geodesicWalk x y).length, (hconn.geodesicWalk x y).getVert,
    Walk.getVert_zero _, Walk.getVert_length _, fun i j hij hj ↦ ?_⟩⟩
  rw [Connected.metricSpace_dist_eq, (hconn.isGeodesic_geodesicWalk x y).dist_getVert hij hj,
    Nat.cast_sub hij, sub_self, abs_zero]

/-- Every connected simple graph is roughly geodesic in its shortest-walk metric. -/
theorem Connected.isRoughlyGeodesic (hconn : Γ.Connected) :
    @Metric.IsRoughlyGeodesic V hconn.metricSpace.toPseudoMetricSpace :=
  let _ := hconn.metricSpace; hconn.isRoughlyGeodesicWith_zero.isRoughlyGeodesic

/-- Every `ν`-Rips hyperbolic simple graph is Gromov hyperbolic in its shortest-walk metric. -/
theorem IsRipsHyperbolicWith.isGromovHyperbolic {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) :
    @Metric.IsGromovHyperbolic V hrips.connected.metricSpace.toPseudoMetricSpace :=
  let _ := hrips.connected.metricSpace; hrips.isGromovHyperbolicWith.isGromovHyperbolic

/-- A graph isomorphism maps Gromov-convergent sequences to Gromov-convergent sequences. -/
theorem Iso.isGromovSeq {W : Type*} {Δ : SimpleGraph W} (φ : Γ ≃g Δ)
    (hconn₁ : Γ.Connected) (hconn₂ : Δ.Connected) (o₁ : V) (o₂ : W) {u : ℕ → V}
    (hu : @Metric.IsGromovSeq V hconn₁.metricSpace.toPseudoMetricSpace o₁ u) :
    @Metric.IsGromovSeq W hconn₂.metricSpace.toPseudoMetricSpace o₂ (fun n ↦ φ (u n)) := by
  let _ := hconn₁.metricSpace; let _ := hconn₂.metricSpace
  exact Metric.IsGromovSeq.changeBasepoint o₂ (o := φ o₁) fun M ↦
    let ⟨N, hN⟩ := hu M
    ⟨N, fun m hm n hn ↦ by
      simpa [Metric.gromovProduct_eq, Connected.metricSpace_dist_eq, φ.dist_eq]
        using hN m hm n hn⟩

/-- A graph isomorphism preserves equivalence of Gromov-convergent sequences. -/
theorem Iso.gromovSeqEquiv {W : Type*} {Δ : SimpleGraph W} (φ : Γ ≃g Δ)
    (hconn₁ : Γ.Connected) (hconn₂ : Δ.Connected) (o₁ : V) (o₂ : W) {u v : ℕ → V}
    (huv : @Metric.GromovSeqEquiv V hconn₁.metricSpace.toPseudoMetricSpace o₁ u v) :
    @Metric.GromovSeqEquiv W hconn₂.metricSpace.toPseudoMetricSpace o₂
      (fun n ↦ φ (u n)) (fun n ↦ φ (v n)) := by
  let _ := hconn₁.metricSpace; let _ := hconn₂.metricSpace
  exact Metric.GromovSeqEquiv.changeBasepoint o₂ (o := φ o₁) fun M ↦
    let ⟨N, hN⟩ := huv M
    ⟨N, fun m hm n hn ↦ by
      simpa [Metric.gromovProduct_eq, Connected.metricSpace_dist_eq, φ.dist_eq]
        using hN m hm n hn⟩

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Map induced on sequential Gromov boundaries by a graph isomorphism `φ : Γ ≃g Δ`. -/
noncomputable abbrev Iso.gromovBoundaryMap {W : Type*} {Δ : SimpleGraph W} {ν₁ ν₂ : ℕ}
    (φ : Γ ≃g Δ) (hrips₁ : Γ.IsRipsHyperbolicWith ν₁) (hrips₂ : Δ.IsRipsHyperbolicWith ν₂)
    (o₁ : V) (o₂ : W) :
    @Metric.GromovBoundary V hrips₁.connected.metricSpace.toPseudoMetricSpace o₁
        hrips₁.isGromovHyperbolic →
      @Metric.GromovBoundary W hrips₂.connected.metricSpace.toPseudoMetricSpace o₂
        hrips₂.isGromovHyperbolic :=
  let _ := hrips₁.connected.metricSpace; let _ := hrips₂.connected.metricSpace
  let _ := hrips₁.isGromovHyperbolic; let _ := hrips₂.isGromovHyperbolic
  let _ := hrips₁.connected.isRoughlyGeodesic; let _ := hrips₂.connected.isRoughlyGeodesic
  Metric.gromovBoundaryMap
    (φ.isometryEquiv hrips₁.connected hrips₂.connected).isometry.isQuasiIsometricEmbedding o₁ o₂

/-- Evaluation of `SimpleGraph.Iso.gromovBoundaryMap` on a `Metric.GromovBoundary.mk`
representative. -/
theorem Iso.gromovBoundaryMap_mk {W : Type*} {Δ : SimpleGraph W} {ν₁ ν₂ : ℕ}
    (φ : Γ ≃g Δ) (hrips₁ : Γ.IsRipsHyperbolicWith ν₁) (hrips₂ : Δ.IsRipsHyperbolicWith ν₂)
    (o₁ : V) (o₂ : W) {u : ℕ → V}
    (hu : @Metric.IsGromovSeq V hrips₁.connected.metricSpace.toPseudoMetricSpace o₁ u)
    (hφu : @Metric.IsGromovSeq W hrips₂.connected.metricSpace.toPseudoMetricSpace o₂
      (fun n ↦ φ (u n))) :
    let _ := hrips₁.connected.metricSpace; let _ := hrips₂.connected.metricSpace
    let _ := hrips₁.isGromovHyperbolic; let _ := hrips₂.isGromovHyperbolic
    φ.gromovBoundaryMap hrips₁ hrips₂ o₁ o₂ (Metric.GromovBoundary.mk u hu) =
      Metric.GromovBoundary.mk (fun n ↦ φ (u n)) hφu := rfl

/-- Continuity of `SimpleGraph.Iso.gromovBoundaryMap`. -/
theorem Iso.continuous_gromovBoundaryMap {W : Type*} {Δ : SimpleGraph W} {ν₁ ν₂ : ℕ}
    (φ : Γ ≃g Δ) (hrips₁ : Γ.IsRipsHyperbolicWith ν₁) (hrips₂ : Δ.IsRipsHyperbolicWith ν₂)
    (o₁ : V) (o₂ : W) :
    let _ := hrips₁.connected.metricSpace; let _ := hrips₂.connected.metricSpace
    let _ := hrips₁.isGromovHyperbolic; let _ := hrips₂.isGromovHyperbolic
    Continuous (φ.gromovBoundaryMap hrips₁ hrips₂ o₁ o₂) :=
  let _ := hrips₁.connected.metricSpace; let _ := hrips₂.connected.metricSpace
  let _ := hrips₁.isGromovHyperbolic; let _ := hrips₂.isGromovHyperbolic
  let _ := hrips₁.connected.isRoughlyGeodesic; let _ := hrips₂.connected.isRoughlyGeodesic
  Metric.continuous_gromovBoundaryMap
    (φ.isometryEquiv hrips₁.connected hrips₂.connected).isometry.isQuasiIsometricEmbedding o₁ o₂

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- A graph isomorphism between connected Rips-hyperbolic graphs induces a homeomorphism between
their sequential Gromov boundaries (using any basepoints `o₁` and `o₂`). -/
noncomputable abbrev Iso.gromovBoundaryHomeomorph {W : Type*} {Δ : SimpleGraph W} {ν₁ ν₂ : ℕ}
    (φ : Γ ≃g Δ) (hrips₁ : Γ.IsRipsHyperbolicWith ν₁) (hrips₂ : Δ.IsRipsHyperbolicWith ν₂)
    (o₁ : V) (o₂ : W) :
    let _ := hrips₁.connected.metricSpace; let _ := hrips₂.connected.metricSpace
    let _ := hrips₁.isGromovHyperbolic; let _ := hrips₂.isGromovHyperbolic
    Metric.GromovBoundary o₁ ≃ₜ Metric.GromovBoundary o₂ :=
  let _ := hrips₁.connected.metricSpace; let _ := hrips₂.connected.metricSpace
  let _ := hrips₁.isGromovHyperbolic; let _ := hrips₂.isGromovHyperbolic
  let _ := hrips₁.connected.isRoughlyGeodesic; let _ := hrips₂.connected.isRoughlyGeodesic
  Metric.gromovBoundaryHomeomorph
    (φ.isometryEquiv hrips₁.connected hrips₂.connected).isQuasiIsometry o₁ o₂

/-- Evaluation of `SimpleGraph.Iso.gromovBoundaryHomeomorph` on a `Metric.GromovBoundary.mk`
representative. -/
theorem Iso.gromovBoundaryHomeomorph_mk {W : Type*} {Δ : SimpleGraph W} {ν₁ ν₂ : ℕ}
    (φ : Γ ≃g Δ) (hrips₁ : Γ.IsRipsHyperbolicWith ν₁) (hrips₂ : Δ.IsRipsHyperbolicWith ν₂)
    (o₁ : V) (o₂ : W) {u : ℕ → V}
    (hu : @Metric.IsGromovSeq V hrips₁.connected.metricSpace.toPseudoMetricSpace o₁ u)
    (hφu : @Metric.IsGromovSeq W hrips₂.connected.metricSpace.toPseudoMetricSpace o₂
      (fun n ↦ φ (u n))) :
    let _ := hrips₁.connected.metricSpace; let _ := hrips₂.connected.metricSpace
    let _ := hrips₁.isGromovHyperbolic; let _ := hrips₂.isGromovHyperbolic
    φ.gromovBoundaryHomeomorph hrips₁ hrips₂ o₁ o₂ (Metric.GromovBoundary.mk u hu) =
      Metric.GromovBoundary.mk (fun n ↦ φ (u n)) hφu := rfl

/-- Evaluation of `SimpleGraph.Iso.gromovBoundaryHomeomorph` agrees with
`SimpleGraph.Iso.gromovBoundaryMap`. -/
theorem Iso.gromovBoundaryHomeomorph_apply {W : Type*} {Δ : SimpleGraph W} {ν₁ ν₂ : ℕ}
    (φ : Γ ≃g Δ) (hrips₁ : Γ.IsRipsHyperbolicWith ν₁) (hrips₂ : Δ.IsRipsHyperbolicWith ν₂)
    (o₁ : V) (o₂ : W)
    (ξ : @Metric.GromovBoundary V hrips₁.connected.metricSpace.toPseudoMetricSpace o₁
      hrips₁.isGromovHyperbolic) :
    let _ := hrips₁.connected.metricSpace; let _ := hrips₂.connected.metricSpace
    let _ := hrips₁.isGromovHyperbolic; let _ := hrips₂.isGromovHyperbolic
    φ.gromovBoundaryHomeomorph hrips₁ hrips₂ o₁ o₂ ξ =
      φ.gromovBoundaryMap hrips₁ hrips₂ o₁ o₂ ξ := rfl

/-- The inverse of `SimpleGraph.Iso.gromovBoundaryHomeomorph` is induced by `φ.symm`. -/
theorem Iso.gromovBoundaryHomeomorph_symm {W : Type*} {Δ : SimpleGraph W} {ν₁ ν₂ : ℕ}
    (φ : Γ ≃g Δ) (hrips₁ : Γ.IsRipsHyperbolicWith ν₁) (hrips₂ : Δ.IsRipsHyperbolicWith ν₂)
    (o₁ : V) (o₂ : W) :
    let _ := hrips₁.connected.metricSpace; let _ := hrips₂.connected.metricSpace
    let _ := hrips₁.isGromovHyperbolic; let _ := hrips₂.isGromovHyperbolic
    (φ.gromovBoundaryHomeomorph hrips₁ hrips₂ o₁ o₂).symm =
      φ.symm.gromovBoundaryHomeomorph hrips₂ hrips₁ o₂ o₁ := by
  let _ := hrips₁.connected.metricSpace; let _ := hrips₂.connected.metricSpace
  let _ := hrips₁.isGromovHyperbolic; let _ := hrips₂.isGromovHyperbolic
  ext η; apply (φ.gromovBoundaryHomeomorph hrips₁ hrips₂ o₁ o₂).injective
  rw [Homeomorph.apply_symm_apply]
  induction η using Metric.GromovBoundary.ind with
  | h u hu =>
    rw [φ.symm.gromovBoundaryHomeomorph_mk hrips₂ hrips₁ o₂ o₁ hu
      (φ.symm.isGromovSeq hrips₂.connected hrips₁.connected o₂ o₁ hu),
      φ.gromovBoundaryHomeomorph_mk hrips₁ hrips₂ o₁ o₂ _
        (by simpa only [RelIso.apply_symm_apply] using hu)]
    simp only [RelIso.apply_symm_apply]

/-- The Gromov boundary of a countable connected Rips-hyperbolic simple graph is separable. -/
theorem IsRipsHyperbolicWith.separableSpace_gromovBoundary [Countable V] {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o : V) :
    let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
    SeparableSpace (Metric.GromovBoundary o) := by
  classical
  let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
  let U : V × ℕ → Set (Metric.GromovBoundary o) := fun p ↦
    {η | ENNReal.ofReal (p.2 : ℝ) < Metric.extGromovProduct o (.inl o p.1) (.inr o η)}
  let D : Set (Metric.GromovBoundary o) := ⋃ (p : V × ℕ) (hp : (U p).Nonempty), {hp.some}
  refine ⟨⟨D, Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _,
    fun ξ ↦ mem_closure_iff_nhds.mpr fun s hs ↦ ?_⟩⟩
  rw [(Metric.isClosedEmbedding_inr o).isInducing.nhds_eq_comap] at hs
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp hs
  obtain ⟨r, hr⟩ := Metric.mem_nhds_inr_iff.mp ht
  let dδ : ℝ := 2 * (3 * (ν : ℝ) + 1)
  obtain ⟨k, hk⟩ := exists_nat_ge (max r 0 + dδ + 1)
  obtain ⟨u, hu, rfl⟩ := ξ.exists_rep
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_top_iff_nat.mp
    (Metric.tendsto_inr_iff.mp (Metric.tendsto_inl_mk hu)) k)
  have hξU : Metric.GromovBoundary.mk u hu ∈ U (u N, k) := by
    simpa only [U, Set.mem_ofPred_eq, ENNReal.ofReal_natCast] using hN N le_rfl
  have hne : (U (u N, k)).Nonempty := ⟨Metric.GromovBoundary.mk u hu, hξU⟩
  refine ⟨hne.some, hsub (hr ?_), Set.mem_iUnion₂.mpr ⟨(u N, k), hne, rfl⟩⟩
  rw [Metric.mem_gromovNbhd_iff, Metric.extGromovProduct_inr_inr]
  have h1 : ENNReal.ofReal (k : ℝ) <
      Metric.extGromovProduct o (.inr o hne.some) (.inl o (u N)) := by
    rw [Metric.extGromovProduct_comm]; exact hne.some_mem
  have htri := Metric.min_extGromovProduct_le hrips.isGromovHyperbolicWith o
    (.inr o hne.some) (.inl o (u N)) (.inr o (Metric.GromovBoundary.mk u hu))
  rw [Metric.extGromovProduct_inr_inr] at htri
  have hadd : ENNReal.ofReal (max r 0 + 1) + ENNReal.ofReal dδ ≤ ENNReal.ofReal (k : ℝ) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlt : ENNReal.ofReal (max r 0 + 1) <
      Metric.boundaryGromovProduct o hne.some (Metric.GromovBoundary.mk u hu) :=
    (ENNReal.add_lt_add_iff_right (a := ENNReal.ofReal dδ) ENNReal.ofReal_ne_top).mp
      (lt_of_le_of_lt hadd (lt_of_lt_of_le (lt_min h1 hξU) htri))
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith [le_max_left r 0])) hlt

/-- The Gromov boundary of a countable connected Rips-hyperbolic simple graph is second
countable. -/
theorem IsRipsHyperbolicWith.secondCountableTopology_gromovBoundary [Countable V] {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o : V) :
    let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
    SecondCountableTopology (Metric.GromovBoundary o) := by
  let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
  have _ := hrips.separableSpace_gromovBoundary o
  let _ : PolishSpace (Metric.GromovBoundary o) := inferInstance
  infer_instance

/-- The Gromov boundary of a countable connected Rips-hyperbolic simple graph is a Polish space. -/
theorem IsRipsHyperbolicWith.polishSpace_gromovBoundary [Countable V] {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o : V) :
    let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
    PolishSpace (Metric.GromovBoundary o) := by
  let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
  have _ := hrips.separableSpace_gromovBoundary o; infer_instance

/-- The horofunction compactification of a countable connected simple graph is a Polish space. -/
theorem Connected.polishSpace_horofunctionCompactification [Countable V]
    (hconn : Γ.Connected) (o : V) :
    let _ := hconn.metricSpace
    PolishSpace (Metric.HorofunctionCompactification o) := by
  let _ := hconn.metricSpace
  let eval : Metric.HorofunctionCompactification o → (V → ℝ) := fun ξ v ↦ ξ.val v
  exact ((continuous_pi fun v ↦ (continuous_eval_const v).comp
    continuous_subtypeVal).isClosedEmbedding (f := eval)
    fun _ _ h ↦ Subtype.ext (ContinuousMap.ext fun v ↦ congrFun h v)).polishSpace

/-- The horoboundary of a countable connected simple graph is a Polish space. -/
theorem Connected.polishSpace_horoboundary [Countable V]
    (hconn : Γ.Connected) (o : V) :
    let _ := hconn.metricSpace
    PolishSpace (Metric.Horoboundary o) := by
  let _ := hconn.metricSpace
  have _ := hconn.polishSpace_horofunctionCompactification o
  have heq : Metric.Horoboundary o = ⋂ v : V, ({Metric.horofunctionEmb o v}ᶜ : Set _) := by
    ext ξ; simp only [Metric.mem_horoboundary_iff, Set.mem_range, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_singleton_iff, not_exists, eq_comm]
  exact (heq ▸ IsGδ.iInter_of_isOpen fun _ ↦ isClosed_singleton.isOpen_compl).polishSpace

end PolishBoundaries

/-! ### 2. Combinatorial Geodesic Rays, Bundles, and Fine-Graph Existence -/

section CombGeodesicRays

variable {V : Type*} {Γ : SimpleGraph V}

/-- A sequence `γ : ℕ → V` in a simple graph `Γ` is a *combinatorial geodesic ray* if
`Γ.dist (γ m) (γ n) = Nat.dist m n` for all `m, n : ℕ`. -/
def IsCombGeodesicRay (Γ : SimpleGraph V) (γ : ℕ → V) : Prop :=
  ∀ m n : ℕ, Γ.dist (γ m) (γ n) = Nat.dist m n

theorem isCombGeodesicRay_def (Γ : SimpleGraph V) (γ : ℕ → V) :
    Γ.IsCombGeodesicRay γ = ∀ m n : ℕ, Γ.dist (γ m) (γ n) = Nat.dist m n := rfl

@[simp, grind =]
theorem isCombGeodesicRay_iff {γ : ℕ → V} :
    Γ.IsCombGeodesicRay γ ↔ ∀ m n : ℕ, Γ.dist (γ m) (γ n) = Nat.dist m n := Iff.rfl

/-- Successive vertices along a combinatorial geodesic ray are adjacent. -/
theorem IsCombGeodesicRay.adj_succ {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) (n : ℕ) :
    Γ.Adj (γ n) (γ (n + 1)) :=
  (dist_eq_one_iff_adj (G := Γ)).mp
    (by rw [hγ n (n + 1), Nat.dist_eq_sub_of_le (Nat.le_succ n)]; omega)

/-- Along a combinatorial geodesic ray, `Γ.dist (γ m) (γ n) = n - m` whenever `m ≤ n`. -/
theorem IsCombGeodesicRay.dist_of_le {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) {m n : ℕ}
    (hmn : m ≤ n) : Γ.dist (γ m) (γ n) = n - m := by
  rw [hγ m n, Nat.dist_eq_sub_of_le hmn]

/-- Shifting a combinatorial geodesic ray forward by `k : ℕ` yields a combinatorial geodesic ray. -/
theorem IsCombGeodesicRay.shift {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) (k : ℕ) :
    Γ.IsCombGeodesicRay (fun n ↦ γ (k + n)) := fun m n ↦ by
  rw [hγ (k + m) (k + n), Nat.dist_add_add_left]

/-- Every graph isomorphism maps combinatorial geodesic rays to combinatorial geodesic rays. -/
theorem IsCombGeodesicRay.map_iso {W : Type*} {Δ : SimpleGraph W} (φ : Γ ≃g Δ)
    {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) : Δ.IsCombGeodesicRay (fun n ↦ φ (γ n)) :=
  fun m n ↦ by rw [φ.dist_eq, hγ m n]

/-- A sequence of adjacent vertices `γ : ℕ → V` whose `0`-to-`n` distances equal `n` is a
combinatorial geodesic ray. -/
theorem isCombGeodesicRay_of_adj_of_dist_zero (hconn : Γ.Connected) {γ : ℕ → V}
    (hadj : ∀ n : ℕ, Γ.Adj (γ n) (γ (n + 1))) (hdist : ∀ n : ℕ, Γ.dist (γ 0) (γ n) = n) :
    Γ.IsCombGeodesicRay γ := by
  have hwalk : ∀ a b : ℕ, a ≤ b → ∃ p : Γ.Walk (γ a) (γ b), p.length = b - a := fun a b hab ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact ⟨.nil, by simp⟩
    | succ d ih =>
      obtain ⟨p, hp⟩ := ih (Nat.le_add_right a d)
      exact ⟨p.append (.cons (hadj (a + d)) .nil), by simp [hp]⟩
  have hle : ∀ m n : ℕ, m ≤ n → Γ.dist (γ m) (γ n) = n - m := fun m n hmn ↦ by
    obtain ⟨p, hp⟩ := hwalk m n hmn
    have hupper : Γ.dist (γ m) (γ n) ≤ n - m := hp ▸ dist_le p
    have htri := hconn.dist_triangle (u := γ 0) (v := γ m) (w := γ n)
    rw [hdist n, hdist m] at htri; omega
  intro m n
  rcases le_total m n with hmn | hnm
  · rw [hle m n hmn, Nat.dist_eq_sub_of_le hmn]
  · rw [SimpleGraph.dist_comm, hle n m hnm, Nat.dist_comm, Nat.dist_eq_sub_of_le hnm]

/-- Finite geodesic walk from `γ a` to `γ (a + k)` along a combinatorial geodesic ray `γ`. -/
def IsCombGeodesicRay.walk {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) :
    ∀ (a k : ℕ), Γ.Walk (γ a) (γ (a + k))
  | _, 0 => .nil
  | a, k + 1 => (hγ.walk a k).append (.cons (hγ.adj_succ (a + k)) .nil)

@[simp]
theorem IsCombGeodesicRay.walk_length {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) (a k : ℕ) :
    (hγ.walk a k).length = k := by
  induction k with | zero => rfl | succ k ih => simp [IsCombGeodesicRay.walk, ih]

/-- The finite segment `hγ.walk a k` along a combinatorial geodesic ray is a geodesic walk. -/
theorem IsCombGeodesicRay.isGeodesic_walk {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) (a k : ℕ) :
    (hγ.walk a k).IsGeodesic := by
  rw [Walk.isGeodesic_iff, hγ.walk_length, hγ.dist_of_le (Nat.le_add_right a k),
    Nat.add_sub_cancel_left]

/-- The `i`-th vertex of `hγ.walk a k` (`i ≤ k`) is `γ (a + i)`. -/
theorem IsCombGeodesicRay.walk_getVert {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) (a k : ℕ)
    {i : ℕ} (hi : i ≤ k) : (hγ.walk a k).getVert i = γ (a + i) := by
  induction k with
  | zero => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; rfl
  | succ k ih =>
    simp only [IsCombGeodesicRay.walk]
    rcases lt_or_eq_of_le hi with hlt | rfl
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      rw [Walk.getVert_append, hγ.walk_length]
      split_ifs with hlt'
      · exact ih hik
      · obtain rfl : i = k := by omega
        simp
    · rw [Walk.getVert_append, hγ.walk_length]
      split_ifs with hlt'
      · omega
      · simp [Nat.add_assoc]

/-- Every vertex `γ (a + i)` (`i ≤ k`) lies in the support of `hγ.walk a k`. -/
theorem IsCombGeodesicRay.mem_support_walk {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) (a k : ℕ)
    {i : ℕ} (hi : i ≤ k) : γ (a + i) ∈ (hγ.walk a k).support := by
  rw [← hγ.walk_getVert a k hi]; exact Walk.getVert_mem_support _ i

/-- Every combinatorial geodesic ray in a connected simple graph is a Gromov-convergent sequence
with respect to any basepoint `o : V`. -/
theorem IsCombGeodesicRay.isGromovSeq (hconn : Γ.Connected) (o : V) {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) :
    @Metric.IsGromovSeq V hconn.metricSpace.toPseudoMetricSpace o γ := by
  let _ : MetricSpace V := hconn.metricSpace
  refine Metric.IsGromovSeq.changeBasepoint o (o := γ 0) fun M ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_ge M
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [Metric.gromovProduct_eq, Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
    Connected.metricSpace_dist_eq, hγ.dist_of_le (Nat.zero_le m), hγ.dist_of_le (Nat.zero_le n),
    Nat.sub_zero, Nat.sub_zero, hγ m n]
  rcases le_total m n with hmn | hnm
  · rw [Nat.dist_eq_sub_of_le hmn, Nat.cast_sub hmn]
    have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hnm, Nat.cast_sub hnm]
    have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith

/-- The Gromov boundary limit of a combinatorial geodesic ray `γ` in a `ν`-Rips hyperbolic graph
with basepoint `o : V`. -/
noncomputable def IsCombGeodesicRay.limit {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) :
    let _ : MetricSpace V := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
    Metric.GromovBoundary o := by
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  exact Metric.GromovBoundary.mk γ (hγ.isGromovSeq hrips.connected o)

/-- Shifting a combinatorial geodesic ray does not change its Gromov boundary limit. -/
theorem IsCombGeodesicRay.limit_shift {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) (k : ℕ) :
    (hγ.shift k).limit hrips o = hγ.limit hrips o := by
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  change Metric.GromovBoundary.mk (fun n ↦ γ (k + n)) _ = Metric.GromovBoundary.mk γ _
  rw [Metric.GromovBoundary.mk_eq_mk_iff]
  intro M; obtain ⟨N, hN⟩ := hγ.isGromovSeq hrips.connected o M
  exact ⟨N, fun m hm n hn ↦ hN (k + m) (by omega) n hn⟩

private lemma dist_add_dist_eq_of_mem_geodesic {a b : V} {q : Γ.Walk a b} (hq : q.IsGeodesic)
    {u : V} (hu : u ∈ q.support) : Γ.dist a u + Γ.dist u b = Γ.dist a b := by
  obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hu
  have hk_le : k ≤ q.length := by rw [Walk.length_support] at hk_lt; omega
  rw [← q.getVert_eq_support_getElem hk_le]
  have h1 := hq.dist_getVert (Nat.zero_le k) hk_le
  have h2 := hq.dist_getVert hk_le le_rfl
  rw [Walk.getVert_zero, Nat.sub_zero] at h1; rw [Walk.getVert_length, hq] at h2
  have hlen : q.length = Γ.dist a b := hq; omega

private lemma exists_mem_support_of_gromov_large {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν)
    {x a b : V} {p₁ : Γ.Walk x a} {p₂ : Γ.Walk x b} (hp₁ : p₁.IsGeodesic) (hp₂ : p₂.IsGeodesic)
    {t : ℕ} (ht : t ≤ p₁.length)
    (hgp : 2 * (t + ν + 1) + Γ.dist a b ≤ Γ.dist x a + Γ.dist x b) :
    ∃ u ∈ p₂.support, Γ.dist (p₁.getVert t) u ≤ ν := by
  obtain ⟨u, hu, hdu⟩ := hrips.2 hp₁ hp₂ (hrips.connected.isGeodesic_geodesicWalk b a)
    (p₁.getVert t) (p₁.getVert_mem_support t)
  rcases hu with hu₂ | hu₃
  · exact ⟨u, hu₂, hdu⟩
  · exfalso
    have hsum := dist_add_dist_eq_of_mem_geodesic (hrips.connected.isGeodesic_geodesicWalk b a) hu₃
    have hxt : Γ.dist x (p₁.getVert t) = t := by simpa using hp₁.dist_getVert (Nat.zero_le t) ht
    have hta : Γ.dist (p₁.getVert t) a = Γ.dist x a - t := by
      have h1 := hp₁.dist_getVert ht le_rfl; rwa [Walk.getVert_length, hp₁] at h1
    have h1 := hrips.connected.dist_triangle (u := p₁.getVert t) (v := u) (w := a)
    have h2 := hrips.connected.dist_triangle (u := x) (v := p₁.getVert t) (w := u)
    have h3 := hrips.connected.dist_triangle (u := x) (v := u) (w := b)
    rw [SimpleGraph.dist_comm (u := u) (v := b)] at h3
    have hcomm : Γ.dist b a = Γ.dist a b := SimpleGraph.dist_comm
    have hta_le : t ≤ Γ.dist x a := hp₁ ▸ ht; omega

private lemma dist_ray_le_two_mul_of_gromov_large {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν)
    {γ₁ γ₂ : ℕ → V} (hγ₁ : Γ.IsCombGeodesicRay γ₁) (hγ₂ : Γ.IsCombGeodesicRay γ₂)
    (h0 : γ₁ 0 = γ₂ 0) {t m : ℕ} (htm : t ≤ m)
    (hgp : 2 * (t + ν + 1) + Γ.dist (γ₁ m) (γ₂ m) ≤ 2 * m) :
    Γ.dist (γ₁ t) (γ₂ t) ≤ 2 * ν := by
  let p₁ : Γ.Walk (γ₁ 0) (γ₁ m) := (hγ₁.walk 0 m).copy rfl (by simp)
  let p₂ : Γ.Walk (γ₁ 0) (γ₂ m) := (hγ₂.walk 0 m).copy h0.symm (by simp)
  have hp₁ : p₁.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_copy, hγ₁.walk_length,
      hγ₁.dist_of_le (Nat.zero_le m), Nat.sub_zero]
  have hp₂ : p₂.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_copy, hγ₂.walk_length, h0,
      hγ₂.dist_of_le (Nat.zero_le m), Nat.sub_zero]
  have hp₁_t : p₁.getVert t = γ₁ t := by
    simp only [p₁, Walk.getVert_copy]; simpa using hγ₁.walk_getVert 0 m htm
  have hgp' : 2 * (t + ν + 1) + Γ.dist (γ₁ m) (γ₂ m) ≤
      Γ.dist (γ₁ 0) (γ₁ m) + Γ.dist (γ₁ 0) (γ₂ m) := by
    rw [hγ₁.dist_of_le (Nat.zero_le m), h0, hγ₂.dist_of_le (Nat.zero_le m), Nat.sub_zero]; omega
  obtain ⟨u, hu₂, hdu⟩ := exists_mem_support_of_gromov_large hrips hp₁ hp₂
    (by simp only [p₁, Walk.length_copy, hγ₁.walk_length]; exact htm) hgp'
  rw [hp₁_t] at hdu; rw [Walk.support_copy] at hu₂
  obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hu₂
  have hr_le : r ≤ (hγ₂.walk 0 m).length := by rw [Walk.length_support] at hr_lt; omega
  rw [← (hγ₂.walk 0 m).getVert_eq_support_getElem hr_le] at hdu
  rw [hγ₂.walk_length] at hr_le; rw [hγ₂.walk_getVert 0 m hr_le, Nat.zero_add] at hdu
  have htri₁ := hrips.connected.dist_triangle (u := γ₁ 0) (v := γ₁ t) (w := γ₂ r)
  have htri₂ := hrips.connected.dist_triangle (u := γ₁ 0) (v := γ₂ r) (w := γ₁ t)
  rw [hγ₁.dist_of_le (Nat.zero_le t), Nat.sub_zero, h0, hγ₂.dist_of_le (Nat.zero_le r),
    Nat.sub_zero] at htri₁
  rw [hγ₁.dist_of_le (Nat.zero_le t), Nat.sub_zero, h0, hγ₂.dist_of_le (Nat.zero_le r),
    Nat.sub_zero, SimpleGraph.dist_comm (u := γ₂ r) (v := γ₁ t)] at htri₂
  have hrt : Γ.dist (γ₂ r) (γ₂ t) = Nat.dist r t := hγ₂ r t
  have htri₃ := hrips.connected.dist_triangle (u := γ₁ t) (v := γ₂ r) (w := γ₂ t)
  rcases le_total r t with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle] at hrt; omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle] at hrt; omega

/-- Sharp $2\nu$-fellow-traveling bound for coterminal combinatorial geodesic rays starting at the
same vertex in a `ν`-Rips hyperbolic graph. -/
theorem IsCombGeodesicRay.dist_le_two_mul_of_limit_eq {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν)
    (o : V) {γ₁ γ₂ : ℕ → V} (hγ₁ : Γ.IsCombGeodesicRay γ₁) (hγ₂ : Γ.IsCombGeodesicRay γ₂)
    (h0 : γ₁ 0 = γ₂ 0) (hlim : hγ₁.limit hrips o = hγ₂.limit hrips o) (t : ℕ) :
    Γ.dist (γ₁ t) (γ₂ t) ≤ 2 * ν := by
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  have heqv : Metric.GromovSeqEquiv (γ₁ 0) γ₁ γ₂ :=
    ((Metric.GromovBoundary.mk_eq_mk_iff _ _).mp hlim).changeBasepoint (γ₁ 0)
  obtain ⟨N, hN⟩ := heqv ((t + ν + 1 : ℕ) : ℝ)
  set m : ℕ := max N (t + ν + 1)
  have hgp := hN m (le_max_left _ _) m (le_max_left _ _)
  rw [Metric.gromovProduct_eq, Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
    Connected.metricSpace_dist_eq, hγ₁.dist_of_le (Nat.zero_le m), h0,
    hγ₂.dist_of_le (Nat.zero_le m), Nat.sub_zero] at hgp
  have hgp_nat : 2 * (t + ν + 1) + Γ.dist (γ₁ m) (γ₂ m) ≤ 2 * m := by
    have hreal : (2 * (t + ν + 1) : ℝ) + (Γ.dist (γ₁ m) (γ₂ m) : ℝ) ≤ (2 * m : ℝ) := by
      push_cast at hgp ⊢; linarith
    exact_mod_cast hreal
  exact dist_ray_le_two_mul_of_gromov_large hrips hγ₁ hγ₂ h0 (by omega) hgp_nat

/-- The set $\mathrm{CGR}(x, \eta)$ of combinatorial geodesic rays based at `x` converging to
`η ∈ Metric.GromovBoundary o`. -/
def cgrSet {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) : Set (ℕ → V) :=
  {γ : ℕ → V | ∃ hγ : Γ.IsCombGeodesicRay γ, γ 0 = x ∧ hγ.limit hrips o = η}

theorem cgrSet_def {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) :
    cgrSet hrips o x η =
      {γ : ℕ → V | ∃ hγ : Γ.IsCombGeodesicRay γ, γ 0 = x ∧ hγ.limit hrips o = η} := rfl

@[simp, grind =]
theorem mem_cgrSet_iff {ν : ℕ} {hrips : Γ.IsRipsHyperbolicWith ν} {o x : V}
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic} {γ : ℕ → V} :
    γ ∈ cgrSet hrips o x η ↔
      ∃ hγ : Γ.IsCombGeodesicRay γ, γ 0 = x ∧ hγ.limit hrips o = η := Iff.rfl

/-- The combinatorial geodesic ray bundle $\mathrm{Geo}(x, \eta) = \bigcup_{\gamma \in
\mathrm{CGR}(x, \eta)} \gamma(\mathbb{N})$. -/
def geodesicRayBundle {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) : Set V :=
  {y : V | ∃ γ ∈ cgrSet hrips o x η, ∃ n : ℕ, γ n = y}

theorem geodesicRayBundle_def {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) :
    geodesicRayBundle hrips o x η =
      {y : V | ∃ γ ∈ cgrSet hrips o x η, ∃ n : ℕ, γ n = y} := rfl

@[simp, grind =]
theorem mem_geodesicRayBundle_iff {ν : ℕ} {hrips : Γ.IsRipsHyperbolicWith ν} {o x : V}
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic} {y : V} :
    y ∈ geodesicRayBundle hrips o x η ↔ ∃ γ ∈ cgrSet hrips o x η, ∃ n : ℕ, γ n = y := Iff.rfl

/-- Coterminal combinatorial geodesic rays starting at the same vertex `x` stay within graph
distance `2 * ν` at every time `t`. -/
theorem dist_le_two_mul_of_mem_cgrSet {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {γ₁ γ₂ : ℕ → V} (h₁ : γ₁ ∈ cgrSet hrips o x η) (h₂ : γ₂ ∈ cgrSet hrips o x η) (t : ℕ) :
    Γ.dist (γ₁ t) (γ₂ t) ≤ 2 * ν := by
  obtain ⟨hγ₁, hx₁, hlim₁⟩ := h₁; obtain ⟨hγ₂, hx₂, hlim₂⟩ := h₂
  exact hγ₁.dist_le_two_mul_of_limit_eq hrips o hγ₂ (hx₁.trans hx₂.symm)
    (hlim₁.trans hlim₂.symm) t

/-- Equivariance of `SimpleGraph.cgrSet` under graph isomorphisms. -/
theorem map_cgrSet_of_iso {W : Type*} {Δ : SimpleGraph W} {ν₁ ν₂ : ℕ}
    (φ : Γ ≃g Δ) (hrips₁ : Γ.IsRipsHyperbolicWith ν₁) (hrips₂ : Δ.IsRipsHyperbolicWith ν₂)
    (o₁ : V) (o₂ : W) (x : V)
    (η : @Metric.GromovBoundary V hrips₁.connected.metricSpace.toPseudoMetricSpace o₁
      hrips₁.isGromovHyperbolic) :
    let _ := hrips₁.connected.metricSpace; let _ := hrips₂.connected.metricSpace
    let _ := hrips₁.isGromovHyperbolic; let _ := hrips₂.isGromovHyperbolic
    let _ := hrips₁.connected.isRoughlyGeodesic; let _ := hrips₂.connected.isRoughlyGeodesic
    (fun (γ : ℕ → V) (n : ℕ) ↦ φ (γ n)) '' cgrSet hrips₁ o₁ x η =
      cgrSet hrips₂ o₂ (φ x) (Metric.gromovBoundaryHomeomorph
        (φ.isometryEquiv hrips₁.connected hrips₂.connected).isQuasiIsometry o₁ o₂ η) := by
  let _ := hrips₁.connected.metricSpace; let _ := hrips₂.connected.metricSpace
  let _ := hrips₁.isGromovHyperbolic; let _ := hrips₂.isGromovHyperbolic
  let _ := hrips₁.connected.isRoughlyGeodesic; let _ := hrips₂.connected.isRoughlyGeodesic
  let hqi := (φ.isometryEquiv hrips₁.connected hrips₂.connected).isQuasiIsometry
  ext γ'; simp only [Set.mem_image, mem_cgrSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨γ, ⟨hγ, rfl, rfl⟩, rfl⟩
    exact ⟨hγ.map_iso φ, rfl, ((Metric.gromovBoundaryHomeomorph_apply hqi o₁ o₂ _).trans
      (Metric.gromovBoundaryMap_mk _ _ _ _)).symm⟩
  · rintro ⟨hγ', hx', hlim'⟩
    have hc : (fun n ↦ φ (φ.symm (γ' n))) = γ' := funext fun n ↦ φ.apply_symm_apply _
    refine ⟨fun n ↦ φ.symm (γ' n), ⟨hγ'.map_iso φ.symm, by simp [hx'],
      (Metric.gromovBoundaryHomeomorph hqi o₁ o₂).injective
        (((Metric.gromovBoundaryHomeomorph_apply hqi o₁ o₂ _).trans
          (Metric.gromovBoundaryMap_mk _ _ _ _)).trans
            (by simpa [IsCombGeodesicRay.limit, Function.comp_def, hc] using hlim'))⟩,
      funext fun n ↦ φ.apply_symm_apply _⟩

/-- Equivariance of `SimpleGraph.geodesicRayBundle` under graph isomorphisms. -/
theorem map_geodesicRayBundle_of_iso {W : Type*} {Δ : SimpleGraph W} {ν₁ ν₂ : ℕ}
    (φ : Γ ≃g Δ) (hrips₁ : Γ.IsRipsHyperbolicWith ν₁) (hrips₂ : Δ.IsRipsHyperbolicWith ν₂)
    (o₁ : V) (o₂ : W) (x : V)
    (η : @Metric.GromovBoundary V hrips₁.connected.metricSpace.toPseudoMetricSpace o₁
      hrips₁.isGromovHyperbolic) :
    let _ := hrips₁.connected.metricSpace; let _ := hrips₂.connected.metricSpace
    let _ := hrips₁.isGromovHyperbolic; let _ := hrips₂.isGromovHyperbolic
    let _ := hrips₁.connected.isRoughlyGeodesic; let _ := hrips₂.connected.isRoughlyGeodesic
    φ '' geodesicRayBundle hrips₁ o₁ x η =
      geodesicRayBundle hrips₂ o₂ (φ x) (Metric.gromovBoundaryHomeomorph
        (φ.isometryEquiv hrips₁.connected hrips₂.connected).isQuasiIsometry o₁ o₂ η) := by
  have hm := map_cgrSet_of_iso φ hrips₁ hrips₂ o₁ o₂ x η; ext y'
  simp only [Set.mem_image, mem_geodesicRayBundle_iff]; constructor
  · rintro ⟨_, ⟨γ, hγ, n, rfl⟩, rfl⟩; exact ⟨fun k ↦ φ (γ k), hm ▸ ⟨γ, hγ, rfl⟩, n, rfl⟩
  · rintro ⟨_, hγ', n, rfl⟩
    obtain ⟨γ, hγ, h⟩ := hm ▸ hγ'; exact ⟨γ n, ⟨γ, hγ, n, rfl⟩, congrFun h n⟩

/-- Lower bound on the boundary Gromov product from two rays staying within distance `C` up to
time `m`. -/
theorem le_boundaryGromovProduct_of_cgrSet_close {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν)
    (o g : V)
    {μ η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {γ ρ : ℕ → V} (hγ : γ ∈ cgrSet hrips o g μ) (hρ : ρ ∈ cgrSet hrips o g η)
    {C m : ℕ} (hclose : Γ.dist (γ m) (ρ m) ≤ C) :
    let _ : MetricSpace V := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
    ENNReal.ofReal ((m : ℝ) - (C : ℝ) / 2 - (Γ.dist o g : ℝ)) ≤
      Metric.boundaryGromovProduct o μ η := by
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  obtain ⟨hγ_ray, hγ0, rfl⟩ := hγ; obtain ⟨hρ_ray, hρ0, rfl⟩ := hρ
  refine (Metric.le_seqPairLiminf_of_exists ⟨m, fun p hp q hq ↦
    ENNReal.ofReal_le_ofReal ?_⟩).trans (Metric.seqPairLiminf_le_boundaryGromovProduct _ _)
  have hshift := (abs_le.mp (Metric.abs_gromovProduct_sub_le_dist o g (γ p) (ρ q))).1
  have htri_pq : Γ.dist (γ p) (ρ q) ≤ (p - m) + C + (q - m) := by
    have h1 := hrips.connected.dist_triangle (u := γ p) (v := γ m) (w := ρ q)
    have h2 := hrips.connected.dist_triangle (u := γ m) (v := ρ m) (w := ρ q)
    rw [SimpleGraph.dist_comm (u := γ p) (v := γ m), hγ_ray.dist_of_le hp] at h1
    rw [hρ_ray.dist_of_le hq] at h2; omega
  have hgp_g : (m : ℝ) - (C : ℝ) / 2 ≤ Metric.gromovProduct g (γ p) (ρ q) := by
    rw [Metric.gromovProduct_eq, Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
      Connected.metricSpace_dist_eq]
    have h1 : Γ.dist g (γ p) = p := by rw [← hγ0, hγ_ray.dist_of_le (Nat.zero_le p), Nat.sub_zero]
    have h2 : Γ.dist g (ρ q) = q := by rw [← hρ0, hρ_ray.dist_of_le (Nat.zero_le q), Nat.sub_zero]
    rw [h1, h2]
    have hreal : (Γ.dist (γ p) (ρ q) : ℝ) ≤ ((p - m : ℕ) : ℝ) + (C : ℝ) + ((q - m : ℕ) : ℝ) := by
      exact_mod_cast htri_pq
    rw [Nat.cast_sub hp, Nat.cast_sub hq] at hreal; linarith
  rw [Connected.metricSpace_dist_eq] at hshift; linarith

/-- In a `ν`-Rips hyperbolic graph, if two rays starting at `g` have large boundary Gromov product,
then they stay within graph distance `2 * ν` up to time `m`. -/
theorem dist_le_two_mul_of_lt_boundaryGromovProduct {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν)
    (o g : V)
    {μ η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {γ ρ : ℕ → V} (hγ : γ ∈ cgrSet hrips o g μ) (hρ : ρ ∈ cgrSet hrips o g η) (m : ℕ)
    (hbig :
      let _ : MetricSpace V := hrips.connected.metricSpace
      let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
      ENNReal.ofReal ((m : ℝ) + (ν : ℝ) + (Γ.dist o g : ℝ) + 2 * (3 * (ν : ℝ) + 1) + 2) <
        Metric.boundaryGromovProduct o μ η) :
    ∀ t ≤ m, Γ.dist (γ t) (ρ t) ≤ 2 * ν := by
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  obtain ⟨hγ_ray, hγ0, rfl⟩ := hγ; obtain ⟨hρ_ray, hρ0, rfl⟩ := hρ
  have hup := Metric.boundaryGromovProduct_le_seqPairLiminf_add hrips.isGromovHyperbolicWith
    (hγ_ray.isGromovSeq hrips.connected o) (hρ_ray.isGromovSeq hrips.connected o)
  have hlt_spl : ENNReal.ofReal ((m : ℝ) + (ν : ℝ) + (Γ.dist o g : ℝ) + 2) <
      Metric.seqPairLiminf o γ ρ := by
    refine (ENNReal.add_lt_add_iff_right (a := ENNReal.ofReal (2 * (3 * (ν : ℝ) + 1)))
      ENNReal.ofReal_ne_top).mp ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    have heq : (m : ℝ) + (ν : ℝ) + (Γ.dist o g : ℝ) + 2 + 2 * (3 * (ν : ℝ) + 1) =
        (m : ℝ) + (ν : ℝ) + (Γ.dist o g : ℝ) + 2 * (3 * (ν : ℝ) + 1) + 2 := by ring
    rw [heq]; exact lt_of_lt_of_le hbig hup
  obtain ⟨N, hN⟩ := Metric.exists_nat_of_lt_seqPairLiminf hlt_spl
  set M : ℕ := max N (m + ν + 1)
  have hgp_o : (m : ℝ) + (ν : ℝ) + (Γ.dist o g : ℝ) + 2 < Metric.gromovProduct o (γ M) (ρ M) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp
      (hN M (le_max_left _ _) M (le_max_left _ _))
  have hshift := (abs_le.mp (Metric.abs_gromovProduct_sub_le_dist o g (γ M) (ρ M))).2
  rw [Connected.metricSpace_dist_eq] at hshift
  have hgp_g : (m : ℝ) + (ν : ℝ) + 2 < Metric.gromovProduct g (γ M) (ρ M) := by linarith
  rw [Metric.gromovProduct_eq, Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
    Connected.metricSpace_dist_eq] at hgp_g
  have h1 : Γ.dist g (γ M) = M := by rw [← hγ0, hγ_ray.dist_of_le (Nat.zero_le M), Nat.sub_zero]
  have h2 : Γ.dist g (ρ M) = M := by rw [← hρ0, hρ_ray.dist_of_le (Nat.zero_le M), Nat.sub_zero]
  rw [h1, h2] at hgp_g
  have hgp_nat : 2 * (m + ν + 1) + Γ.dist (γ M) (ρ M) ≤ 2 * M := by
    have hreal : (2 * (m + ν + 1) : ℝ) + (Γ.dist (γ M) (ρ M) : ℝ) ≤ (2 * M : ℝ) := by linarith
    exact_mod_cast hreal
  exact fun t ht ↦ dist_ray_le_two_mul_of_gromov_large hrips hγ_ray hρ_ray (hγ0.trans hρ0.symm)
    (m := M) (by omega) (by omega)

/-- Characterization of convergence in `Metric.GromovBoundary o` via $2\nu$-closeness of
combinatorial geodesic rays based at any vertex `g`, whenever `SimpleGraph.cgrSet` is nonempty. -/
theorem tendsto_gromovBoundary_iff_cgrSet_close {ι : Type*} {l : Filter ι} {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o g : V)
    (hne : ∀ μ, (cgrSet hrips o g μ).Nonempty)
    {ηs : ι → @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic} :
    let _ : MetricSpace V := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
    Tendsto ηs l (𝓝 η) ↔
      ∀ m : ℕ, ∀ᶠ i in l, ∃ γ ∈ cgrSet hrips o g (ηs i), ∃ ρ ∈ cgrSet hrips o g η,
        ∀ t ≤ m, Γ.dist (γ t) (ρ t) ≤ 2 * ν := by
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  rw [Metric.tendsto_gromovBoundary_iff, ENNReal.tendsto_nhds_top_iff_nnreal]
  constructor
  · intro htend m; obtain ⟨ρ, hρ⟩ := hne η
    let R : NNReal := ⟨(m : ℝ) + (ν : ℝ) + (Γ.dist o g : ℝ) + 2 * (3 * (ν : ℝ) + 1) + 2,
      by positivity⟩
    filter_upwards [htend R] with i hi
    obtain ⟨γ, hγ⟩ := hne (ηs i)
    refine ⟨γ, hγ, ρ, hρ, dist_le_two_mul_of_lt_boundaryGromovProduct hrips o g hγ hρ m ?_⟩
    have hR : ENNReal.ofReal ((m : ℝ) + (ν : ℝ) + (Γ.dist o g : ℝ) + 2 * (3 * (ν : ℝ) + 1) + 2) =
        (R : ℝ≥0∞) := by rw [← ENNReal.ofReal_coe_nnreal]; rfl
    rwa [hR]
  · intro hclose r; obtain ⟨m, hm⟩ := exists_nat_ge ((r : ℝ) + (ν : ℝ) + (Γ.dist o g : ℝ) + 1)
    filter_upwards [hclose m] with i ⟨γ, hγ, ρ, hρ, hdist⟩
    have hle := le_boundaryGromovProduct_of_cgrSet_close hrips o g hγ hρ (hdist m le_rfl)
    have hpos : 0 < (m : ℝ) - ((2 * ν : ℕ) : ℝ) / 2 - (Γ.dist o g : ℝ) := by
      push_cast; linarith [NNReal.coe_nonneg r]
    refine lt_of_lt_of_le ?_ hle
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by push_cast; linarith)

private noncomputable def konigSliceBuild {V : Type*} (f : ℕ → ℕ → V)
    (hstep : ∀ (i : ℕ) (S : Set ℕ), S.Infinite → ∃ v : V, (S ∩ {n | f n i = v}).Infinite) :
    ℕ → {q : V × Set ℕ // q.2.Infinite}
  | 0 =>
    let h := hstep 0 Set.univ Set.infinite_univ
    ⟨(h.choose, Set.univ ∩ {n | f n 0 = h.choose}), h.choose_spec⟩
  | i + 1 =>
    let prev := konigSliceBuild f hstep i
    let h := hstep (i + 1) prev.val.2 prev.property
    ⟨(h.choose, prev.val.2 ∩ {n | f n (i + 1) = h.choose}), h.choose_spec⟩

/-- König-type extraction of a combinatorial geodesic ray in `cgrSet hrips o x η` from a sequence
of geodesic walks `p n` from `x` to a Gromov-convergent sequence `z n` representing `η`, provided
that every time slice `{ (p n).getVert i | n ≥ N_i }` is finite. -/
theorem nonempty_cgrSet_of_finite_geodesic_slice {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν)
    (o x : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {z : ℕ → V}
    (hz : @Metric.IsGromovSeq V hrips.connected.metricSpace.toPseudoMetricSpace o z)
    (hη : @Metric.GromovBoundary.mk V hrips.connected.metricSpace.toPseudoMetricSpace
      hrips.isGromovHyperbolic o z hz = η)
    (p : ∀ n : ℕ, Γ.Walk x (z n)) (hp : ∀ n : ℕ, (p n).IsGeodesic)
    (hfin : ∀ i : ℕ, ∃ N : ℕ, {v : V | ∃ n ≥ N, (p n).getVert i = v}.Finite) :
    (cgrSet hrips o x η).Nonempty := by
  classical
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  have hdist_top : Tendsto (fun n ↦ Γ.dist x (z n)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (hz.changeBasepoint x).tendsto_dist_atTop (M : ℝ)
    exact ⟨N, fun n hn ↦ by
      have h := hN n hn; rw [Connected.metricSpace_dist_eq] at h; exact_mod_cast h⟩
  have hfin_all : ∀ i : ℕ, (Set.range (fun n ↦ (p n).getVert i)).Finite := fun i ↦ by
    obtain ⟨N, hN⟩ := hfin i
    refine (((Finset.range N).finite_toSet.image (fun n ↦ (p n).getVert i)).union hN).subset ?_
    rintro v ⟨n, rfl⟩
    exact if hn : n < N then Or.inl ⟨n, Finset.mem_range.mpr hn, rfl⟩
      else Or.inr ⟨n, Nat.le_of_not_lt hn, rfl⟩
  let f : ℕ → ℕ → V := fun n i ↦ (p n).getVert i
  have hstep : ∀ (i : ℕ) (S : Set ℕ), S.Infinite →
      ∃ v : V, (S ∩ {n : ℕ | f n i = v}).Infinite := fun i S hS ↦ by
    by_contra hall; push Not at hall
    exact hS (((hfin_all i).biUnion fun v _ ↦ hall v).subset fun n hn ↦
      Set.mem_iUnion₂.mpr ⟨f n i, ⟨n, rfl⟩, hn, rfl⟩)
  let B := konigSliceBuild f hstep
  let γ : ℕ → V := fun i ↦ (B i).val.1; let S : ℕ → Set ℕ := fun i ↦ (B i).val.2
  have hS_inf : ∀ i, (S i).Infinite := fun i ↦ (B i).property
  have hS_sub : ∀ {i j : ℕ}, i ≤ j → S j ⊆ S i := fun {i j} hij ↦ by
    induction hij with
    | refl => exact Subset.rfl
    | @step k _ ih => exact (Set.inter_subset_left : S (k + 1) ⊆ S k).trans ih
  have hS_eq : ∀ i n, n ∈ S i → (p n).getVert i = γ i := fun i n hn ↦ by
    cases i with | zero => exact hn.2 | succ _ => exact hn.2
  have hγ_prefix : ∀ i, ∃ n, i ≤ (p n).length ∧ ∀ j ≤ i, (p n).getVert j = γ j := fun i ↦ by
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hdist_top) i
    obtain ⟨n, hnS, hnge⟩ := (hS_inf i).exists_gt N
    exact ⟨n, by rw [hp n]; exact hN n hnge.le, fun j hj ↦ hS_eq j n (hS_sub hj hnS)⟩
  have hγ0 : γ 0 = x := by
    obtain ⟨n, _, hn⟩ := hγ_prefix 0; simpa [Walk.getVert_zero] using (hn 0 le_rfl).symm
  have hγ_ray : Γ.IsCombGeodesicRay γ := fun m n ↦ by
    obtain ⟨k, hk_len, hk⟩ := hγ_prefix (max m n)
    rw [← hk m (le_max_left _ _), ← hk n (le_max_right _ _)]
    rcases le_total m n with hmn | hnm
    · rw [(hp k).dist_getVert hmn ((le_max_right m n).trans hk_len), Nat.dist_eq_sub_of_le hmn]
    · rw [SimpleGraph.dist_comm, (hp k).dist_getVert hnm ((le_max_left m n).trans hk_len),
        Nat.dist_comm, Nat.dist_eq_sub_of_le hnm]
  refine ⟨γ, hγ_ray, hγ0, ?_⟩
  rw [← hη]; change Metric.GromovBoundary.mk γ _ = Metric.GromovBoundary.mk z hz
  rw [Metric.GromovBoundary.mk_eq_mk_iff]
  refine Metric.GromovSeqEquiv.changeBasepoint o (o := x) fun M ↦ ?_
  obtain ⟨N₁, hN₁⟩ := (hz.changeBasepoint x) (M + (3 * (ν : ℝ) + 1) + 1)
  obtain ⟨k, hk⟩ := exists_nat_ge (M + (3 * (ν : ℝ) + 1) + 1)
  refine ⟨max N₁ k, fun m hm n hn ↦ ?_⟩
  obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_atTop.mp hdist_top) m
  obtain ⟨r', hr'S, hr'_gt⟩ := (hS_inf m).exists_gt (max N₁ N₂)
  have hr'_len : m ≤ (p r').length := by rw [hp r']; exact hN₂ r' (by omega)
  have hgp_mr : Metric.gromovProduct x (γ m) (z r') = (m : ℝ) := by
    rw [Metric.gromovProduct_eq, Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
      Connected.metricSpace_dist_eq, ← hS_eq m r' hr'S]
    have h1 := (hp r').dist_getVert (Nat.zero_le m) hr'_len
    have h2 := (hp r').dist_getVert hr'_len le_rfl
    rw [Walk.getVert_zero, Nat.sub_zero] at h1; rw [Walk.getVert_length, hp r'] at h2
    rw [h1, h2, Nat.cast_sub (by rwa [hp r'] at hr'_len)]; ring
  have htri := hrips.isGromovHyperbolicWith.le_gromovProduct x (γ m) (z r') (z n)
  have hm_ge : M + (3 * (ν : ℝ) + 1) + 1 ≤ (m : ℝ) :=
    hk.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hm))
  linarith [le_min (hgp_mr ▸ hm_ge) (hN₁ r' (by omega) n ((le_max_left _ _).trans hn))]

private lemma mem_support_drop_take_dist_ge {x a : V} {p : Γ.Walk x a} (hp : p.IsGeodesic)
    {i k : ℕ} (hik : i + 1 ≤ k) (hk : k ≤ p.length) {u : V}
    (hu : u ∈ ((p.drop (i + 1)).take (k - (i + 1))).support) :
    i + 1 ≤ Γ.dist x u := by
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hu
  have hj_le : j ≤ ((p.drop (i + 1)).take (k - (i + 1))).length := by
    rw [Walk.length_support] at hj_lt; omega
  have hj_sub : j ≤ k - (i + 1) := by simp only [Walk.take_length, Walk.drop_length] at hj_le; omega
  have hj_eq' : p.getVert (i + 1 + j) = u := by
    have h1 := ((p.drop (i + 1)).take (k - (i + 1))).getVert_eq_support_getElem hj_le
    rw [Walk.take_getVert, min_eq_right hj_sub, Walk.drop_getVert] at h1; exact h1.trans hj_eq
  have hd : Γ.dist x (p.getVert (i + 1 + j)) = i + 1 + j := by
    simpa using hp.dist_getVert (Nat.zero_le _) (by omega)
  rw [hj_eq'] at hd; omega

/-- Every connected, Rips-hyperbolic, fine simple graph admits a combinatorial geodesic ray from
every vertex `x` to every point `η` of its Gromov boundary. -/
theorem nonempty_cgrSet_of_isFine {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (hfine : Γ.IsFine)
    (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) :
    (cgrSet hrips o x η).Nonempty := by
  classical
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  obtain ⟨z, hz, hη⟩ := η.exists_rep
  let p : ∀ n : ℕ, Γ.Walk x (z n) := fun n ↦ hrips.connected.geodesicWalk x (z n)
  have hp : ∀ n : ℕ, (p n).IsGeodesic := fun n ↦ hrips.connected.isGeodesic_geodesicWalk x (z n)
  have hdist_top : Tendsto (fun n ↦ Γ.dist x (z n)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (hz.changeBasepoint x).tendsto_dist_atTop (M : ℝ)
    exact ⟨N, fun n hn ↦ by
      have h := hN n hn; rw [Connected.metricSpace_dist_eq] at h; exact_mod_cast h⟩
  have hslice_fin : ∀ i : ℕ, ∃ N : ℕ, {v : V | ∃ n ≥ N, (p n).getVert i = v}.Finite := by
    intro i; induction i with
    | zero =>
      exact ⟨0, (Set.finite_singleton x).subset fun _ ⟨_, _, hv⟩ ↦ by simpa [p] using hv.symm⟩
    | succ i ih =>
      obtain ⟨N₀, hN₀⟩ := ih
      obtain ⟨N₁, hN₁⟩ := (hz.changeBasepoint x) ((i + 2 * ν + 4 : ℕ) : ℝ)
      obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_atTop.mp hdist_top) (i + 2 * ν + 4)
      let N : ℕ := max N₀ (max N₁ N₂)
      let S_prev : Set V := {u : V | ∃ n ≥ N, (p n).getVert i = u}
      have hS_prev_fin : S_prev.Finite :=
        hN₀.subset fun u ⟨n, hn, hu⟩ ↦ ⟨n, (le_max_left _ _).trans hn, hu⟩
      have hnext_fin : ∀ u ∈ S_prev,
          {v : V | ∃ n ≥ N, (p n).getVert i = u ∧ (p n).getVert (i + 1) = v}.Finite := by
        rintro u ⟨n₀, hn₀, hu₀⟩
        let v₀ := (p n₀).getVert (i + 1)
        have hlen₀ : i + 2 * ν + 4 ≤ (p n₀).length := by
          rw [hp n₀]; exact hN₂ n₀ ((le_max_right _ _).trans ((le_max_right _ _).trans hn₀))
        have hadj₀ : Γ.Adj u v₀ := by rw [← hu₀]; exact (p n₀).adj_getVert_succ (by omega)
        have hd_xu : Γ.dist x u = i := by
          rw [← hu₀]; simpa using (hp n₀).dist_getVert (Nat.zero_le i) (by omega)
        refine ((hfine hadj₀ (4 * ν + 4)).image (fun q ↦ q.getVert 1)).subset ?_
        rintro v ⟨n, hn, hun, hvn⟩
        have hlen_n : i + 2 * ν + 4 ≤ (p n).length := by
          rw [hp n]; exact hN₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
        have hadj_uv : Γ.Adj u v := by rw [← hun, ← hvn]; exact (p n).adj_getVert_succ (by omega)
        set t : ℕ := i + ν + 2; have ht_le : t ≤ (p n).length := by omega
        have hgp := hN₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
          n₀ ((le_max_left _ _).trans ((le_max_right _ _).trans hn₀))
        rw [Metric.gromovProduct_eq, Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
          Connected.metricSpace_dist_eq] at hgp
        have hgp_nat : 2 * (t + ν + 1) + Γ.dist (z n) (z n₀) ≤
            Γ.dist x (z n) + Γ.dist x (z n₀) := by
          have hnat : 2 * (i + 2 * ν + 4) + Γ.dist (z n) (z n₀) ≤
              Γ.dist x (z n) + Γ.dist x (z n₀) := by
            exact_mod_cast (show (2 * (i + 2 * ν + 4) : ℝ) + (Γ.dist (z n) (z n₀) : ℝ) ≤
              (Γ.dist x (z n) : ℝ) + (Γ.dist x (z n₀) : ℝ) by push_cast at hgp ⊢; linarith)
          omega
        obtain ⟨y, hy₀, hdy⟩ :=
          exists_mem_support_of_gromov_large hrips (hp n) (hp n₀) ht_le hgp_nat
        obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hy₀
        have hr_le : r ≤ (p n₀).length := by rw [Walk.length_support] at hr_lt; omega
        rw [← (p n₀).getVert_eq_support_getElem hr_le] at hdy
        have hd_xt : Γ.dist x ((p n).getVert t) = t := by
          simpa using (hp n).dist_getVert (Nat.zero_le t) ht_le
        have hd_xr : Γ.dist x ((p n₀).getVert r) = r := by
          simpa using (hp n₀).dist_getVert (Nat.zero_le r) hr_le
        have hr_ge : i + 2 ≤ r := by
          have := hrips.connected.dist_triangle (u := x) (v := (p n₀).getVert r)
            (w := (p n).getVert t)
          rw [SimpleGraph.dist_comm (u := (p n₀).getVert r) (v := (p n).getVert t)] at this; omega
        have hr_le' : r ≤ i + 2 * ν + 2 := by
          have := hrips.connected.dist_triangle (u := x) (v := (p n).getVert t)
            (w := (p n₀).getVert r); omega
        let w₁ : Γ.Walk v ((p n).getVert t) :=
          (((p n).drop (i + 1)).take (t - (i + 1))).copy hvn
            (by rw [Walk.drop_getVert, Nat.add_sub_of_le (by omega)])
        let w₂ := hrips.connected.geodesicWalk ((p n).getVert t) ((p n₀).getVert r)
        let w₃ : Γ.Walk ((p n₀).getVert r) v₀ :=
          ((((p n₀).drop (i + 1)).take (r - (i + 1))).copy rfl
            (by rw [Walk.drop_getVert, Nat.add_sub_of_le (by omega)])).reverse
        have hu_not_all : u ∉ ((w₁.append w₂).append w₃).support := fun huw ↦ by
          rw [Walk.support_append, List.mem_append, Walk.support_append, List.mem_append] at huw
          rcases huw with (h1 | h2) | h3
          · rw [Walk.support_copy] at h1
            have := mem_support_drop_take_dist_ge (hp n) (by omega) ht_le h1; omega
          · have hsum := dist_add_dist_eq_of_mem_geodesic
              (hrips.connected.isGeodesic_geodesicWalk ((p n).getVert t) ((p n₀).getVert r))
              (List.tail_subset _ h2)
            have htri := hrips.connected.dist_triangle (u := x) (v := u) (w := (p n).getVert t)
            rw [SimpleGraph.dist_comm (u := u) (v := (p n).getVert t)] at htri; omega
          · have h3' := List.tail_subset _ h3
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at h3'
            have := mem_support_drop_take_dist_ge (hp n₀) (by omega) hr_le h3'; omega
        let w_all : Γ.Walk v v₀ := (w₁.append w₂).append w₃
        let q : Γ.Walk u v₀ := Walk.cons hadj_uv w_all.toPath.val
        refine ⟨q, ⟨(Walk.cons_isPath_iff hadj_uv _).mpr
          ⟨w_all.toPath.property, fun huq ↦ hu_not_all
              (Walk.support_toPath_subset_support _ huq)⟩, ?_⟩,
          by simp [q]⟩
        have hle_tp : w_all.toPath.val.length ≤ w_all.length := Walk.length_bypass_le_length w_all
        have hw₁_len : w₁.length = ν + 1 := by
          simp only [w₁, Walk.length_copy, Walk.take_length, Walk.drop_length]; omega
        have hw₂_len : w₂.length ≤ ν := by rw [hrips.connected.geodesicWalk_length]; exact hdy
        have hw₃_len : w₃.length ≤ 2 * ν + 1 := by
          simp only [w₃, Walk.length_reverse, Walk.length_copy, Walk.take_length,
            Walk.drop_length]; omega
        simp only [q, Walk.length_cons, w_all, Walk.length_append] at hle_tp ⊢; omega
      exact ⟨N, (hS_prev_fin.biUnion hnext_fin).subset fun v ⟨n, hn, hv⟩ ↦
        Set.mem_iUnion₂.mpr ⟨(p n).getVert i, ⟨n, hn, rfl⟩, n, hn, rfl, hv⟩⟩
  exact nonempty_cgrSet_of_finite_geodesic_slice hrips o x hz hη p hp hslice_fin

end CombGeodesicRays

/-! ### 3. Horofunction Limits, Limit Sets, and Combinatorial Sectors -/

section HorofunctionSectors

variable {V : Type*} {Γ : SimpleGraph V}

/-- Along any combinatorial geodesic ray `γ`, the integer sequence
`m ↦ (Γ.dist z (γ m) : ℤ) - m` is antitone and bounded below, hence eventually constant. -/
theorem IsCombGeodesicRay.exists_const_dist_sub_nat (hconn : Γ.Connected) {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) (z : V) :
    ∃ (c : ℤ) (N : ℕ), ∀ m ≥ N, (Γ.dist z (γ m) : ℤ) - (m : ℤ) = c := by
  classical
  let f : ℕ → ℤ := fun m ↦ (Γ.dist z (γ m) : ℤ) - (m : ℤ)
  have hf_anti : ∀ m : ℕ, f (m + 1) ≤ f m := fun m ↦ by
    have htri := hconn.dist_triangle (u := z) (v := γ m) (w := γ (m + 1))
    have hadj : Γ.dist (γ m) (γ (m + 1)) = 1 := by rw [hγ.dist_of_le (Nat.le_succ m)]; omega
    dsimp only [f]; omega
  have hf_bdd : ∀ m : ℕ, -(Γ.dist z (γ 0) : ℤ) ≤ f m := fun m ↦ by
    have htri := hconn.dist_triangle (u := γ 0) (v := z) (w := γ m)
    rw [hγ.dist_of_le (Nat.zero_le m), Nat.sub_zero,
      SimpleGraph.dist_comm (u := γ 0) (v := z)] at htri
    dsimp only [f]; omega
  let g : ℕ → ℕ := fun m ↦ (f m + (Γ.dist z (γ 0) : ℤ)).toNat
  have hg_val : ∀ m : ℕ, (g m : ℤ) = f m + (Γ.dist z (γ 0) : ℤ) := fun m ↦
    Int.toNat_of_nonneg (by linarith [hf_bdd m])
  have hg_anti : Antitone g := antitone_nat_of_succ_le fun m ↦ by
    have := hf_anti m; have := hg_val m; have := hg_val (m + 1); omega
  have hne : ∃ k : ℕ, k ∈ Set.range g := ⟨g 0, 0, rfl⟩
  let m₀ : ℕ := Nat.find hne
  obtain ⟨N, hN⟩ : ∃ N, g N = m₀ := Nat.find_spec hne
  have hmin : ∀ m : ℕ, m₀ ≤ g m := fun m ↦ Nat.find_min' hne ⟨m, rfl⟩
  refine ⟨(m₀ : ℤ) - (Γ.dist z (γ 0) : ℤ), N, fun m hm ↦ ?_⟩
  have hgm : g m = m₀ := le_antisymm (hN ▸ hg_anti hm) (hmin m)
  have hv := hg_val m; rw [hgm] at hv; dsimp only [f] at hv; omega

/-- Along any combinatorial geodesic ray `γ`, the horofunction increment
`m ↦ (Γ.dist z (γ m) : ℤ) - (Γ.dist o (γ m) : ℤ)` is eventually constant for every `z : V`. -/
theorem IsCombGeodesicRay.exists_const_horofunction (hconn : Γ.Connected) (o : V) {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) (z : V) :
    ∃ (c : ℤ) (N : ℕ), ∀ m ≥ N, (Γ.dist z (γ m) : ℤ) - (Γ.dist o (γ m) : ℤ) = c := by
  obtain ⟨cz, Nz, hNz⟩ := hγ.exists_const_dist_sub_nat hconn z
  obtain ⟨co, No, hNo⟩ := hγ.exists_const_dist_sub_nat hconn o
  refine ⟨cz - co, max Nz No, fun m hm ↦ ?_⟩
  have := hNz m ((le_max_left _ _).trans hm)
  have := hNo m ((le_max_right _ _).trans hm); omega

/-- Every combinatorial geodesic ray `γ` converges in `Metric.HorofunctionCompactification o` to a
unique point `ξ` in `Metric.Horoboundary o`. -/
theorem IsCombGeodesicRay.exists_tendsto_horofunctionEmb (hconn : Γ.Connected) (o : V)
    {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) :
    let _ : MetricSpace V := hconn.metricSpace
    ∃ ξ : Metric.HorofunctionCompactification o,
      Tendsto (fun m ↦ Metric.horofunctionEmb o (γ m)) atTop (𝓝 ξ) := by
  classical
  let _ : MetricSpace V := hconn.metricSpace
  have _ : DiscreteTopology V := hconn.discreteTopology
  have hex : ∀ z : V, ∃ c : ℤ, ∃ N : ℕ,
      ∀ m ≥ N, (Γ.dist z (γ m) : ℤ) - (Γ.dist o (γ m) : ℤ) = c :=
    fun z ↦ hγ.exists_const_horofunction hconn o z
  let L : V → ℝ := fun z ↦ ((hex z).choose : ℝ)
  have hpt : ∀ z : V, Tendsto (fun m ↦ Metric.horofunctionMap o (γ m) z) atTop (𝓝 (L z)) :=
    fun z ↦ by
      obtain ⟨N, hN⟩ := (hex z).choose_spec
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      simp only [Metric.horofunctionMap_apply, Connected.metricSpace_dist_eq, L]
      exact_mod_cast (hN m hm).symm
  have hLip : LipschitzWith 1 L := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    simp only [NNReal.coe_one, one_mul]
    exact le_of_tendsto ((hpt x₁).dist (hpt x₂)) (Eventually.of_forall fun m ↦ by
      simpa only [NNReal.coe_one, one_mul] using
        (Metric.lipschitzWith_one_horofunctionMap o (γ m)).dist_le_mul x₁ x₂)
  let f : C(V, ℝ) := ⟨L, hLip.continuous⟩
  have hlimC : Tendsto (fun m ↦ Metric.horofunctionMap o (γ m)) atTop (𝓝 f) :=
    Metric.tendsto_compactOpen_of_pointwise_lipschitzWith_one
      (fun m ↦ Metric.lipschitzWith_one_horofunctionMap o (γ m)) hLip hpt
  exact ⟨⟨f, mem_closure_of_tendsto hlimC (Eventually.of_forall fun m ↦ ⟨γ m, rfl⟩)⟩,
    tendsto_subtype_rng.mpr hlimC⟩

/-- The horofunction limit $\xi_\gamma \in \overline{V}^h_o$ of a combinatorial geodesic ray `γ`
(with respect to basepoint `o`). -/
noncomputable def cgrHoroLimit (hconn : Γ.Connected) (o : V) {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) :
    @Metric.HorofunctionCompactification V hconn.metricSpace.toPseudoMetricSpace o :=
  (hγ.exists_tendsto_horofunctionEmb hconn o).choose

/-- Convergence of `Metric.horofunctionEmb o ∘ γ` to `SimpleGraph.cgrHoroLimit`. -/
theorem tendsto_horofunctionEmb_cgrHoroLimit (hconn : Γ.Connected) (o : V) {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) :
    let _ : MetricSpace V := hconn.metricSpace
    Tendsto (fun m ↦ Metric.horofunctionEmb o (γ m)) atTop (𝓝 (cgrHoroLimit hconn o hγ)) :=
  (hγ.exists_tendsto_horofunctionEmb hconn o).choose_spec

/-- Eventual stabilization formula for `SimpleGraph.cgrHoroLimit`: for every vertex `z : V`,
`(Γ.dist z (γ m) : ℝ) - (Γ.dist o (γ m) : ℝ)` is eventually identically equal to
`(cgrHoroLimit hconn o hγ).1 z`. -/
theorem cgrHoroLimit_apply_eq (hconn : Γ.Connected) (o : V) {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) (z : V) :
    ∃ N : ℕ, ∀ m ≥ N,
      (Γ.dist z (γ m) : ℝ) - (Γ.dist o (γ m) : ℝ) = (cgrHoroLimit hconn o hγ).val z := by
  let _ : MetricSpace V := hconn.metricSpace
  obtain ⟨c, N, hN⟩ := hγ.exists_const_horofunction hconn o z
  have hpt : Tendsto (fun m ↦ (Metric.horofunctionEmb o (γ m)).val z) atTop
      (𝓝 ((cgrHoroLimit hconn o hγ).val z)) :=
    ((continuous_eval_const z).comp continuous_subtypeVal).continuousAt.tendsto.comp
      (tendsto_horofunctionEmb_cgrHoroLimit hconn o hγ)
  have hconst : Tendsto (fun m ↦ (Metric.horofunctionEmb o (γ m)).val z) atTop (𝓝 (c : ℝ)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    simp only [Metric.horofunctionEmb_apply, Connected.metricSpace_dist_eq]
    exact_mod_cast (hN m hm).symm
  have hceq : (c : ℝ) = (cgrHoroLimit hconn o hγ).val z := tendsto_nhds_unique hconst hpt
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [← hceq]; exact_mod_cast hN m hm

/-- The horofunction limit of any combinatorial geodesic ray takes integer values everywhere. -/
theorem cgrHoroLimit_apply_int (hconn : Γ.Connected) (o : V) {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) (z : V) :
    ∃ c : ℤ, (cgrHoroLimit hconn o hγ).val z = (c : ℝ) := by
  obtain ⟨N, hN⟩ := cgrHoroLimit_apply_eq hconn o hγ z
  exact ⟨(Γ.dist z (γ N) : ℤ) - (Γ.dist o (γ N) : ℤ), by rw [← hN N le_rfl]; push_cast; rfl⟩

/-- Every horofunction limit `cgrHoroLimit hconn o hγ` lies in `Metric.Horoboundary o`. -/
theorem cgrHoroLimit_mem_horoboundary (hconn : Γ.Connected) (o : V) {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) :
    let _ : MetricSpace V := hconn.metricSpace
    cgrHoroLimit hconn o hγ ∈ Metric.Horoboundary o := by
  let _ : MetricSpace V := hconn.metricSpace
  rw [Metric.mem_horoboundary_iff]
  rintro ⟨y, hy⟩
  let k : ℕ := Γ.dist o (γ 0) + Γ.dist o y + 2
  obtain ⟨N, hN⟩ := cgrHoroLimit_apply_eq hconn o hγ (γ k)
  let m : ℕ := max N k
  have hm := hN m (le_max_left N k)
  rw [← hy, Metric.horofunctionEmb_apply, Connected.metricSpace_dist_eq,
    Connected.metricSpace_dist_eq] at hm
  have hd_km : Γ.dist (γ k) (γ m) = m - k := hγ.dist_of_le (le_max_right N k)
  have htri_om : Γ.dist (γ 0) (γ m) ≤ Γ.dist (γ 0) o + Γ.dist o (γ m) := hconn.dist_triangle
  rw [hγ.dist_of_le (Nat.zero_le m), Nat.sub_zero,
    SimpleGraph.dist_comm (u := γ 0) (v := o)] at htri_om
  have hge_lhs : -(Γ.dist o y : ℝ) ≤ (Γ.dist (γ k) y : ℝ) - (Γ.dist o y : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (Γ.dist (γ k) y)]
  have hle_rhs : (Γ.dist (γ k) (γ m) : ℝ) - (Γ.dist o (γ m) : ℝ) ≤
      (Γ.dist o (γ 0) : ℝ) - (k : ℝ) := by
    rw [hd_km, Nat.cast_sub (le_max_right N k)]
    have hreal : (m : ℝ) ≤ (Γ.dist o (γ 0) : ℝ) + (Γ.dist o (γ m) : ℝ) := by exact_mod_cast htri_om
    linarith
  have hk_cast : (k : ℝ) = (Γ.dist o (γ 0) : ℝ) + (Γ.dist o y : ℝ) + 2 := by
    simp only [k]; push_cast; ring
  linarith

/-- Shifting a combinatorial geodesic ray preserves its horofunction limit. -/
theorem cgrHoroLimit_shift (hconn : Γ.Connected) (o : V) {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) (k : ℕ) :
    cgrHoroLimit hconn o (hγ.shift k) = cgrHoroLimit hconn o hγ := by
  let _ : MetricSpace V := hconn.metricSpace
  refine tendsto_nhds_unique (tendsto_horofunctionEmb_cgrHoroLimit hconn o (hγ.shift k)) ?_
  exact (tendsto_horofunctionEmb_cgrHoroLimit hconn o hγ).comp
    ((tendsto_add_atTop_nat k).congr fun m ↦ Nat.add_comm m k)

/-- Two combinatorial geodesic rays that agree on a tail have the same horofunction limit. -/
theorem cgrHoroLimit_eq_of_eventually_shift (hconn : Γ.Connected) (o : V)
    {γ₁ γ₂ : ℕ → V} (hγ₁ : Γ.IsCombGeodesicRay γ₁) (hγ₂ : Γ.IsCombGeodesicRay γ₂)
    {a b : ℕ} (htail : ∀ k : ℕ, γ₁ (a + k) = γ₂ (b + k)) :
    cgrHoroLimit hconn o hγ₁ = cgrHoroLimit hconn o hγ₂ := by
  rw [← cgrHoroLimit_shift hconn o hγ₁ a, ← cgrHoroLimit_shift hconn o hγ₂ b]
  let _ : MetricSpace V := hconn.metricSpace
  exact tendsto_nhds_unique (tendsto_horofunctionEmb_cgrHoroLimit hconn o (hγ₁.shift a))
    ((tendsto_horofunctionEmb_cgrHoroLimit hconn o (hγ₂.shift b)).congr fun k ↦ by rw [htail k])

/-- Along a combinatorial geodesic ray `γ` with horofunction limit `ξ = cgrHoroLimit hconn o hγ`,
`ξ(γ k) - ξ(γ 0) = -k` for every `k : ℕ`. -/
theorem cgrHoroLimit_sub_zero (hconn : Γ.Connected) (o : V) {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) (k : ℕ) :
    (cgrHoroLimit hconn o hγ).val (γ k) - (cgrHoroLimit hconn o hγ).val (γ 0) = -(k : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := cgrHoroLimit_apply_eq hconn o hγ (γ k)
  obtain ⟨N₂, hN₂⟩ := cgrHoroLimit_apply_eq hconn o hγ (γ 0)
  let m : ℕ := max k (max N₁ N₂)
  rw [← hN₁ m ((le_max_left _ _).trans (le_max_right _ _)),
    ← hN₂ m ((le_max_right _ _).trans (le_max_right _ _)), hγ.dist_of_le (le_max_left _ _),
    hγ.dist_of_le (Nat.zero_le m), Nat.sub_zero, Nat.cast_sub (le_max_left _ _)]
  ring

/-- The horofunction limit set $\Xi(\eta) = \{\xi_\gamma \mid \gamma \in \mathrm{CGR}(o, \eta)\}$
associated to a boundary point $\eta \in \partial \Gamma$. -/
def horoLimitSet {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) :
    Set (@Metric.HorofunctionCompactification V
      hrips.connected.metricSpace.toPseudoMetricSpace o) :=
  {ξ | ∃ (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ),
    γ 0 = o ∧ hγ.limit hrips o = η ∧ cgrHoroLimit hrips.connected o hγ = ξ}

theorem horoLimitSet_def {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) :
    horoLimitSet hrips o η =
      {ξ | ∃ (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ),
        γ 0 = o ∧ hγ.limit hrips o = η ∧ cgrHoroLimit hrips.connected o hγ = ξ} := rfl

@[simp, grind =]
theorem mem_horoLimitSet_iff {ν : ℕ} {hrips : Γ.IsRipsHyperbolicWith ν} {o : V}
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {ξ : @Metric.HorofunctionCompactification V
      hrips.connected.metricSpace.toPseudoMetricSpace o} :
    ξ ∈ horoLimitSet hrips o η ↔
      ∃ (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ),
        γ 0 = o ∧ hγ.limit hrips o = η ∧ cgrHoroLimit hrips.connected o hγ = ξ := Iff.rfl

/-- Every element of `SimpleGraph.horoLimitSet` lies in `Metric.Horoboundary o`. -/
theorem horoLimitSet_subset_horoboundary {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) :
    horoLimitSet hrips o η ⊆
      @Metric.Horoboundary V hrips.connected.metricSpace.toPseudoMetricSpace o := by
  intro ξ hξ; obtain ⟨γ, hγ, -, -, rfl⟩ := hξ
  exact cgrHoroLimit_mem_horoboundary hrips.connected o hγ

/-- **Basepoint-change lemma for combinatorial geodesic rays** (Marquis–Sabok, Lemma 3.1): given
any combinatorial geodesic ray `γ` and any vertex `z : V`, there exists a combinatorial geodesic
ray `γ'` starting at `z` sharing a tail with `γ` (hence having the same Gromov boundary limit and
the same horofunction limit). -/
theorem IsCombGeodesicRay.exists_rebased_same_tail (hconn : Γ.Connected) {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) (z : V) :
    ∃ (γ' : ℕ → V) (_ : Γ.IsCombGeodesicRay γ') (a b : ℕ),
      γ' 0 = z ∧ ∀ k : ℕ, γ' (a + k) = γ (b + k) := by
  obtain ⟨c, N, hN⟩ := hγ.exists_const_dist_sub_nat hconn z
  let p := hconn.geodesicWalk z (γ N); let a : ℕ := Γ.dist z (γ N)
  have hp_len : p.length = a := hconn.geodesicWalk_length z (γ N)
  let γ' : ℕ → V := fun n ↦ if n ≤ a then p.getVert n else γ (N + (n - a))
  have hγ'_tail : ∀ k : ℕ, γ' (a + k) = γ (N + k) := fun k ↦ by
    cases k with
    | zero => simp only [Nat.add_zero, le_refl, ↓reduceIte, γ']; rw [← hp_len, Walk.getVert_length]
    | succ k =>
      simp only [show ¬ a + (k + 1) ≤ a by omega, ↓reduceIte, Nat.add_sub_cancel_left, γ']
  have hγ'_adj : ∀ n : ℕ, Γ.Adj (γ' n) (γ' (n + 1)) := fun n ↦ by
    by_cases hn : n + 1 ≤ a
    · simp only [show n ≤ a by omega, hn, ↓reduceIte, γ']; exact p.adj_getVert_succ (by omega)
    · by_cases hna : n = a
      · subst hna; simpa [γ', ← hp_len, Walk.getVert_length] using hγ.adj_succ N
      · simp only [show ¬ n ≤ a by omega, hn, ↓reduceIte, γ']
        rw [show N + (n + 1 - a) = N + (n - a) + 1 by omega]; exact hγ.adj_succ (N + (n - a))
  have hγ'_dist : ∀ n : ℕ, Γ.dist (γ' 0) (γ' n) = n := fun n ↦ by
    have h0 : γ' 0 = z := by simp [γ', p]
    rw [h0]
    by_cases hn : n ≤ a
    · simp only [hn, ↓reduceIte, γ']
      simpa using (hconn.isGeodesic_geodesicWalk z (γ N)).dist_getVert (Nat.zero_le n)
        (hp_len.symm ▸ hn)
    · simp only [hn, ↓reduceIte, γ']
      have h1 := hN (N + (n - a)) (by omega); have h2 := hN N le_rfl
      have hsub : (Γ.dist z (γ (N + (n - a))) : ℤ) = (Γ.dist z (γ N) : ℤ) + ((n - a : ℕ) : ℤ) := by
        push_cast at h1 ⊢; omega
      have hsub_nat : Γ.dist z (γ (N + (n - a))) = Γ.dist z (γ N) + (n - a) := by
        exact_mod_cast hsub
      dsimp only [a] at hn hsub_nat ⊢; omega
  exact ⟨γ', isCombGeodesicRay_of_adj_of_dist_zero hconn hγ'_adj hγ'_dist, a, N,
    by simp [γ', p], hγ'_tail⟩

private lemma limit_eq_of_eventually_shift {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    {γ₁ γ₂ : ℕ → V} (hγ₁ : Γ.IsCombGeodesicRay γ₁) (hγ₂ : Γ.IsCombGeodesicRay γ₂)
    {a b : ℕ} (htail : ∀ k : ℕ, γ₁ (a + k) = γ₂ (b + k)) :
    hγ₁.limit hrips o = hγ₂.limit hrips o := by
  rw [← hγ₁.limit_shift hrips o a, ← hγ₂.limit_shift hrips o b]
  have hfun : (fun k ↦ γ₁ (a + k)) = (fun k ↦ γ₂ (b + k)) := funext htail
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  change Metric.GromovBoundary.mk (fun k ↦ γ₁ (a + k)) _ =
    Metric.GromovBoundary.mk (fun k ↦ γ₂ (b + k)) _
  simp only [hfun]

/-- Two combinatorial geodesic rays have the same Gromov boundary limit if and only if the
pointwise distances `Γ.dist (γ₁ n) (γ₂ n)` are uniformly bounded. -/
theorem IsCombGeodesicRay.limit_eq_iff_bdd_dist {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    {γ₁ γ₂ : ℕ → V} (hγ₁ : Γ.IsCombGeodesicRay γ₁) (hγ₂ : Γ.IsCombGeodesicRay γ₂) :
    hγ₁.limit hrips o = hγ₂.limit hrips o ↔ ∃ C : ℕ, ∀ n : ℕ, Γ.dist (γ₁ n) (γ₂ n) ≤ C := by
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  refine ⟨fun heq ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · obtain ⟨γ₂', hγ₂', a, b, h0', htail⟩ := hγ₂.exists_rebased_same_tail hrips.connected (γ₁ 0)
    have hlim' : hγ₁.limit hrips o = hγ₂'.limit hrips o :=
      heq.trans (limit_eq_of_eventually_shift hrips o hγ₂' hγ₂ htail).symm
    refine ⟨2 * ν + 2 * a + 2 * b, fun n ↦ ?_⟩
    have h1 := hγ₁.dist_le_two_mul_of_limit_eq hrips o hγ₂' h0'.symm hlim' (n + a)
    have h2 : Γ.dist (γ₁ n) (γ₁ (n + a)) = a := by
      rw [hγ₁.dist_of_le (Nat.le_add_right n a), Nat.add_sub_cancel_left]
    have h3 : Γ.dist (γ₂ (b + n)) (γ₂ n) = b := by
      rw [SimpleGraph.dist_comm, hγ₂.dist_of_le (Nat.le_add_left n b), Nat.add_sub_cancel]
    rw [show γ₂' (n + a) = γ₂ (b + n) by rw [Nat.add_comm n a, htail n]] at h1
    have ht1 := hrips.connected.dist_triangle (u := γ₁ n) (v := γ₁ (n + a)) (w := γ₂ n)
    have ht2 := hrips.connected.dist_triangle (u := γ₁ (n + a)) (v := γ₂ (b + n)) (w := γ₂ n)
    omega
  · change Metric.GromovBoundary.mk γ₁ _ = Metric.GromovBoundary.mk γ₂ _
    rw [Metric.GromovBoundary.mk_eq_mk_iff]
    intro M; obtain ⟨N, hN⟩ := hγ₁.isGromovSeq hrips.connected o (M + (C : ℝ))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h2 := Metric.gromovProduct_sub_le_dist o (γ₁ n) (γ₂ n) (γ₁ m)
    rw [Metric.gromovProduct_comm o (γ₁ n) (γ₁ m),
      Metric.gromovProduct_comm o (γ₂ n) (γ₁ m), Connected.metricSpace_dist_eq] at h2
    have hCn : (Γ.dist (γ₁ n) (γ₂ n) : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr (hC n)
    linarith [hN m hm n hn]

/-- Basepoint independence of `SimpleGraph.horoLimitSet`: for every vertex `z : V`,
`horoLimitSet hrips o η` equals the set of horofunction limits of rays in `cgrSet hrips o z η`. -/
theorem horoLimitSet_eq_of_basepoint {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o z : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) :
    horoLimitSet hrips o η =
      {ξ | ∃ (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ),
        γ 0 = z ∧ hγ.limit hrips o = η ∧ cgrHoroLimit hrips.connected o hγ = ξ} := by
  ext ξ; simp only [mem_horoLimitSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨γ, hγ, -, hlim, rfl⟩
    obtain ⟨γ', hγ', a, b, hz', htail⟩ := hγ.exists_rebased_same_tail hrips.connected z
    exact ⟨γ', hγ', hz', (limit_eq_of_eventually_shift hrips o hγ' hγ htail).trans hlim,
      cgrHoroLimit_eq_of_eventually_shift hrips.connected o hγ' hγ htail⟩
  · rintro ⟨γ, hγ, -, hlim, rfl⟩
    obtain ⟨γ', hγ', a, b, ho', htail⟩ := hγ.exists_rebased_same_tail hrips.connected o
    exact ⟨γ', hγ', ho', (limit_eq_of_eventually_shift hrips o hγ' hγ htail).trans hlim,
      cgrHoroLimit_eq_of_eventually_shift hrips.connected o hγ' hγ htail⟩

/-- The combinatorial sector $Q(x, \xi)$ at vertex `x` towards horofunction limit `ξ` of `η`: the
set of vertices lying on some ray `γ ∈ CGR(x, η)` with `ξ_γ = ξ`. -/
def combSector {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic)
    (ξ : @Metric.HorofunctionCompactification V
      hrips.connected.metricSpace.toPseudoMetricSpace o) : Set V :=
  {y : V | ∃ (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ),
    γ 0 = x ∧ hγ.limit hrips o = η ∧ cgrHoroLimit hrips.connected o hγ = ξ ∧ ∃ n : ℕ, γ n = y}

theorem combSector_def {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic)
    (ξ : @Metric.HorofunctionCompactification V
      hrips.connected.metricSpace.toPseudoMetricSpace o) :
    combSector hrips o x η ξ =
      {y : V | ∃ (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ),
        γ 0 = x ∧ hγ.limit hrips o = η ∧ cgrHoroLimit hrips.connected o hγ = ξ ∧
          ∃ n : ℕ, γ n = y} := rfl

@[simp, grind =]
theorem mem_combSector_iff {ν : ℕ} {hrips : Γ.IsRipsHyperbolicWith ν} {o x : V}
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {ξ : @Metric.HorofunctionCompactification V
      hrips.connected.metricSpace.toPseudoMetricSpace o} {y : V} :
    y ∈ combSector hrips o x η ξ ↔
      ∃ (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ),
        γ 0 = x ∧ hγ.limit hrips o = η ∧ cgrHoroLimit hrips.connected o hγ = ξ ∧
          ∃ n : ℕ, γ n = y := Iff.rfl

/-- Every combinatorial sector $Q(x, \xi)$ is contained in the geodesic ray bundle
$\mathrm{Geo}(x, \eta)$. -/
theorem combSector_subset_geodesicRayBundle {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic)
    (ξ : @Metric.HorofunctionCompactification V
      hrips.connected.metricSpace.toPseudoMetricSpace o) :
    combSector hrips o x η ξ ⊆ geodesicRayBundle hrips o x η := fun _ ⟨γ, hγ, hx, hlim, _, n, hy⟩ ↦
  ⟨γ, ⟨hγ, hx, hlim⟩, n, hy⟩

/-- **Horofunction characterization of combinatorial sectors** (Marquis–Sabok, Lemma 4.2): for
every $\xi \in \Xi(\eta)$, a vertex `y` belongs to $Q(x, \xi)$ if and only if
$\xi(y) - \xi(x) = -d_\Gamma(x, y)$. -/
theorem mem_combSector_iff_horofunction {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {ξ : @Metric.HorofunctionCompactification V
      hrips.connected.metricSpace.toPseudoMetricSpace o}
    (hξ : ξ ∈ horoLimitSet hrips o η) (y : V) :
    y ∈ combSector hrips o x η ξ ↔ ξ.val y - ξ.val x = -(Γ.dist x y : ℝ) := by
  constructor
  · rintro ⟨γ, hγ, rfl, -, rfl, k, rfl⟩
    rw [cgrHoroLimit_sub_zero hrips.connected o hγ k, hγ.dist_of_le (Nat.zero_le k), Nat.sub_zero]
  · intro heq
    rw [horoLimitSet_eq_of_basepoint hrips o x η] at hξ
    obtain ⟨ρ, hρ, hρ0, hlim, hξρ⟩ := hξ
    obtain ⟨Ny, hNy⟩ := cgrHoroLimit_apply_eq hrips.connected o hρ y
    obtain ⟨Nx, hNx⟩ := cgrHoroLimit_apply_eq hrips.connected o hρ x
    let k : ℕ := Γ.dist x y; let N : ℕ := max k (max Ny Nx)
    have hsub : (Γ.dist y (ρ N) : ℝ) - (Γ.dist x (ρ N) : ℝ) = -(k : ℝ) := by
      have h1 := hNy N ((le_max_left _ _).trans (le_max_right _ _))
      have h2 := hNx N ((le_max_right _ _).trans (le_max_right _ _))
      rw [hξρ] at h1 h2; linarith
    have hdist_add : k + Γ.dist y (ρ N) = N := by
      have hdxN : Γ.dist x (ρ N) = N := by
        rw [← hρ0, hρ.dist_of_le (Nat.zero_le N), Nat.sub_zero]
      rw [hdxN] at hsub
      exact_mod_cast (show (k : ℝ) + (Γ.dist y (ρ N) : ℝ) = (N : ℝ) by linarith)
    let p₁ := hrips.connected.geodesicWalk x y
    let p₂ := hrips.connected.geodesicWalk y (ρ N)
    have hp₁_len : p₁.length = k := hrips.connected.geodesicWalk_length x y
    have hp₂_len : p₂.length = N - k := by rw [hrips.connected.geodesicWalk_length]; omega
    let p := p₁.append p₂
    have hp_len : p.length = N := by rw [Walk.length_append, hp₁_len, hp₂_len]; omega
    have hp_geo : p.IsGeodesic := by
      rw [Walk.isGeodesic_iff, hp_len, ← hρ0, hρ.dist_of_le (Nat.zero_le N), Nat.sub_zero]
    let γ : ℕ → V := fun n ↦ if n ≤ N then p.getVert n else ρ n
    have hγ_adj : ∀ n : ℕ, Γ.Adj (γ n) (γ (n + 1)) := fun n ↦ by
      by_cases hn : n + 1 ≤ N
      · simp only [show n ≤ N by omega, hn, ↓reduceIte, γ]; exact p.adj_getVert_succ (by omega)
      · by_cases hnN : n = N
        · subst hnN; simpa [γ, ← hp_len, Walk.getVert_length] using hρ.adj_succ N
        · simp only [show ¬ n ≤ N by omega, hn, ↓reduceIte, γ]; exact hρ.adj_succ n
    have hγ_dist : ∀ n : ℕ, Γ.dist (γ 0) (γ n) = n := fun n ↦ by
      have h0 : γ 0 = x := by simp [γ, p, p₁]
      rw [h0]
      by_cases hn : n ≤ N
      · simp only [hn, ↓reduceIte, γ]
        simpa using hp_geo.dist_getVert (Nat.zero_le n) (hp_len.symm ▸ hn)
      · simp only [hn, ↓reduceIte, γ, ← hρ0, hρ.dist_of_le (Nat.zero_le n), Nat.sub_zero]
    have hγ_ray : Γ.IsCombGeodesicRay γ :=
      isCombGeodesicRay_of_adj_of_dist_zero hrips.connected hγ_adj hγ_dist
    have hγ_tail : ∀ j : ℕ, γ (N + 1 + j) = ρ (N + 1 + j) := fun j ↦ by
      simp [γ, show ¬ N + 1 + j ≤ N by omega]
    have hγ_k : γ k = y := by
      have hkN : k ≤ N := le_max_left k (max Ny Nx)
      dsimp only [γ]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkN h)]
      simp only [p, Walk.getVert_append, hp₁_len, lt_irrefl, ↓reduceIte, Nat.sub_self,
        Walk.getVert_zero]
    exact ⟨γ, hγ_ray, by simp [γ, p, p₁],
      (limit_eq_of_eventually_shift hrips o hγ_ray hρ hγ_tail).trans hlim,
      (cgrHoroLimit_eq_of_eventually_shift hrips.connected o hγ_ray hρ hγ_tail).trans hξρ, k, hγ_k⟩

/-- **Betweenness characterization of combinatorial sectors** (Marquis–Sabok, Lemma 4.2): given
any single ray `ρ ∈ CGR(x, η)` with horofunction limit `ξ = ξ_ρ`, a vertex `y` belongs to
$Q(x, \xi)$ if and only if there exists `n : ℕ` with `Γ.dist x y + Γ.dist y (ρ n) = n`. -/
theorem mem_combSector_iff_exists_dist_add_eq {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {ρ : ℕ → V} (hρ : Γ.IsCombGeodesicRay ρ) (hρ0 : ρ 0 = x) (hlim : hρ.limit hrips o = η) (y : V) :
    y ∈ combSector hrips o x η (cgrHoroLimit hrips.connected o hρ) ↔
      ∃ n : ℕ, Γ.dist x y + Γ.dist y (ρ n) = n := by
  have hξ_mem : cgrHoroLimit hrips.connected o hρ ∈ horoLimitSet hrips o η := by
    rw [horoLimitSet_eq_of_basepoint hrips o x η]; exact ⟨ρ, hρ, hρ0, hlim, rfl⟩
  rw [mem_combSector_iff_horofunction hrips o x hξ_mem y]
  constructor
  · intro heq
    obtain ⟨Ny, hNy⟩ := cgrHoroLimit_apply_eq hrips.connected o hρ y
    obtain ⟨Nx, hNx⟩ := cgrHoroLimit_apply_eq hrips.connected o hρ x
    let n : ℕ := max Ny Nx
    have h1 := hNy n (le_max_left _ _); have h2 := hNx n (le_max_right _ _)
    have hxn : Γ.dist x (ρ n) = n := by rw [← hρ0, hρ.dist_of_le (Nat.zero_le n), Nat.sub_zero]
    rw [hxn] at h2
    refine ⟨n, ?_⟩
    exact_mod_cast (show (Γ.dist x y : ℝ) + (Γ.dist y (ρ n) : ℝ) = (n : ℝ) by linarith)
  · rintro ⟨n, hn⟩
    obtain ⟨Ny, hNy⟩ := cgrHoroLimit_apply_eq hrips.connected o hρ y
    obtain ⟨Nx, hNx⟩ := cgrHoroLimit_apply_eq hrips.connected o hρ x
    let m : ℕ := max n (max Ny Nx)
    have h1 := hNy m ((le_max_left _ _).trans (le_max_right _ _))
    have h2 := hNx m ((le_max_right _ _).trans (le_max_right _ _))
    have hxm : Γ.dist x (ρ m) = m := by rw [← hρ0, hρ.dist_of_le (Nat.zero_le m), Nat.sub_zero]
    have htri_hi : Γ.dist y (ρ m) ≤ Γ.dist y (ρ n) + (m - n) := by
      have h := hrips.connected.dist_triangle (u := y) (v := ρ n) (w := ρ m)
      rwa [hρ.dist_of_le (le_max_left _ _)] at h
    have htri_lo : m ≤ Γ.dist x y + Γ.dist y (ρ m) := by
      have h := hrips.connected.dist_triangle (u := x) (v := y) (w := ρ m); rwa [hxm] at h
    have heq_m : Γ.dist x y + Γ.dist y (ρ m) = m := by omega
    have hreal : (Γ.dist x y : ℝ) + (Γ.dist y (ρ m) : ℝ) = (m : ℝ) := by exact_mod_cast heq_m
    rw [hxm] at h2; linarith

/-- Any graph isomorphism `φ : Γ ≃g Δ` transforms `SimpleGraph.cgrHoroLimit` via basepoint shift
and composition with `φ.symm`. -/
theorem cgrHoroLimit_map_iso_apply {W : Type*} {Δ : SimpleGraph W} (φ : Γ ≃g Δ)
    (hconn₁ : Γ.Connected) (hconn₂ : Δ.Connected) (o₁ : V) (o₂ : W)
    {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) (w : W) :
    (cgrHoroLimit hconn₂ o₂ (hγ.map_iso φ)).val w =
      (cgrHoroLimit hconn₁ o₁ hγ).val (φ.symm w) - (cgrHoroLimit hconn₁ o₁ hγ).val (φ.symm o₂) := by
  obtain ⟨N₁, hN₁⟩ := cgrHoroLimit_apply_eq hconn₂ o₂ (hγ.map_iso φ) w
  obtain ⟨N₂, hN₂⟩ := cgrHoroLimit_apply_eq hconn₁ o₁ hγ (φ.symm w)
  obtain ⟨N₃, hN₃⟩ := cgrHoroLimit_apply_eq hconn₁ o₁ hγ (φ.symm o₂)
  let m : ℕ := max N₁ (max N₂ N₃)
  have h1 := hN₁ m (le_max_left _ _)
  have h2 := hN₂ m ((le_max_left _ _).trans (le_max_right _ _))
  have h3 := hN₃ m ((le_max_right _ _).trans (le_max_right _ _))
  have hdw : Δ.dist w (φ (γ m)) = Γ.dist (φ.symm w) (γ m) := by
    simpa using (φ.symm.dist_eq w (φ (γ m))).symm
  have hdo : Δ.dist o₂ (φ (γ m)) = Γ.dist (φ.symm o₂) (γ m) := by
    simpa using (φ.symm.dist_eq o₂ (φ (γ m))).symm
  rw [hdw, hdo] at h1; linarith

end HorofunctionSectors

end SimpleGraph
