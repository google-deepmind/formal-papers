module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.CombGeodesicRay.Basic

/-!
# Special Vertices, Modified Geodesic Ray Bundles, and Finite Symmetric Difference

This module develops the Marquis–Sabok theory of $\eta$-special vertices, minimal special sets,
and modified combinatorial geodesic ray bundles $\mathrm{Geo}_1(x, \eta)$ on arbitrary connected
Rips-hyperbolic simple graphs, following Marquis and Sabok (2020, Sections 4–5):

1. **Special vertices and canonical horofunction limits**: `SimpleGraph.specialVertices`
   ($V_{s, \eta}$), uniqueness of the minimal sector
   `SimpleGraph.existsUnique_combSector_eq_biInter` (Marquis–Sabok, Lemma 4.7), and
   `SimpleGraph.specialHoroLimit` ($\xi_{x, \eta}$).
2. **Minimal special sets and modified ray bundles**: `SimpleGraph.minSpecialSet` ($Y(x, \xi)$)
   and `SimpleGraph.modifiedGeodesicRayBundle` ($\mathrm{Geo}_1(x, \eta)$), together with the
   inclusion `SimpleGraph.modifiedGeodesicRayBundle_subset_geodesicRayBundle`.
3. **Uniform slice bounds and Marquis–Sabok Section 5**: assuming a uniform bound
   `∀ x η i, {γ i | γ ∈ CGR(x, η)}.encard ≤ B` and ray existence `∀ x η, (CGR(x, η)).Nonempty`,
   we prove compactness of `SimpleGraph.cgrSet`, finiteness and cardinality bound
   `SimpleGraph.finite_horoLimitSet_and_ncard_le` ($|\Xi(\eta)| \le B$, Proposition 5.2),
   eventual specialness along every ray (`SimpleGraph.eventually_mem_specialVertices`),
   nonemptiness and cardinality bound for `SimpleGraph.minSpecialSet`, cofinite ray coverage
   `SimpleGraph.finite_range_diff_modifiedGeodesicRayBundle` (Proposition 5.8), finite sector
   differences `SimpleGraph.finite_combSector_diff`, finite symmetric difference
   `SimpleGraph.finite_symmDiff_modifiedGeodesicRayBundle` (Theorem 5.9), and graph-isomorphism
   equivariance `SimpleGraph.iso_image_modifiedGeodesicRayBundle` (Lemma 5.10).
4. **Concrete witnesses on `SimpleGraph.addCayley {(1 : ℤ)}`**: explicit boundary points,
   uniform slice bound `B = 1`, and exact computation of `cgrSet`, `geodesicRayBundle`,
   `horoLimitSet`, `specialVertices`, `minSpecialSet`, and `modifiedGeodesicRayBundle`.

## Main declarations

- `SimpleGraph.specialVertices`, `SimpleGraph.existsUnique_combSector_eq_biInter`,
  `SimpleGraph.specialHoroLimit`, `SimpleGraph.specialHoroLimit_mem_horoLimitSet`,
  `SimpleGraph.combSector_specialHoroLimit_eq`, `SimpleGraph.specialHoroLimit_eq_of_eq`
- `SimpleGraph.minSpecialSet`, `SimpleGraph.modifiedGeodesicRayBundle`,
  `SimpleGraph.modifiedGeodesicRayBundle_subset_geodesicRayBundle`
- `SimpleGraph.isClosed_cgrSet`, `SimpleGraph.isCompact_cgrSet`,
  `SimpleGraph.finite_horoLimitSet_and_ncard_le`, `SimpleGraph.eventually_mem_specialVertices`,
  `SimpleGraph.nonempty_minSpecialSet`, `SimpleGraph.finite_minSpecialSet`,
  `SimpleGraph.ncard_minSpecialSet_le`, `SimpleGraph.finite_range_diff_modifiedGeodesicRayBundle`,
  `SimpleGraph.finite_combSector_diff`, `SimpleGraph.finite_symmDiff_modifiedGeodesicRayBundle`,
  `SimpleGraph.iso_image_modifiedGeodesicRayBundle`
- `SimpleGraph.posRayInt`, `SimpleGraph.posInfInt`, `SimpleGraph.cgrSet_int_posInf`,
  `SimpleGraph.geodesicRayBundle_int_posInf`, `SimpleGraph.modifiedGeodesicRayBundle_int_posInf`

## References

* Chris Karpinski, *Hyperfiniteness of boundary actions of relatively hyperbolic groups*,
  arXiv:2212.00236 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set TopologicalSpace Topology
open scoped ENNReal symmDiff

namespace SimpleGraph

/-! ### 1. Special Vertices and Canonical Horofunction Limits -/

section SpecialVertices

variable {V : Type*} {Γ : SimpleGraph V}

/-- The set $V_{s, \eta}$ of $\eta$-special vertices: vertices `x` for which the intersection
$\bigcap_{\xi \in \Xi(\eta)} Q(x, \xi)$ contains a combinatorial geodesic ray starting at `x`. -/
def specialVertices {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) : Set V :=
  {x : V | ∃ γ ∈ cgrSet hrips o x η,
    ∀ n : ℕ, γ n ∈ ⋂ ξ ∈ horoLimitSet hrips o η, combSector hrips o x η ξ}

theorem specialVertices_def {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) :
    specialVertices hrips o η =
      {x : V | ∃ γ ∈ cgrSet hrips o x η,
        ∀ n : ℕ, γ n ∈ ⋂ ξ ∈ horoLimitSet hrips o η, combSector hrips o x η ξ} := rfl

@[simp, grind =]
theorem mem_specialVertices_iff {ν : ℕ} {hrips : Γ.IsRipsHyperbolicWith ν} {o : V}
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic} {x : V} :
    x ∈ specialVertices hrips o η ↔
      ∃ γ ∈ cgrSet hrips o x η,
        ∀ n : ℕ, γ n ∈ ⋂ ξ ∈ horoLimitSet hrips o η, combSector hrips o x η ξ := Iff.rfl

private lemma horo_sub_le_graph_dist (hconn : Γ.Connected) (o : V)
    (ξ : @Metric.HorofunctionCompactification V hconn.metricSpace.toPseudoMetricSpace o)
    (u v : V) : ξ.val u - ξ.val v ≤ (Γ.dist u v : ℝ) := by
  let _ : MetricSpace V := hconn.metricSpace
  have h := ξ.lipschitzWith_one_val.dist_le_mul u v
  rw [Real.dist_eq, Connected.metricSpace_dist_eq, NNReal.coe_one, one_mul] at h
  exact (abs_le.mp h).2

private lemma neg_graph_dist_le_horo_sub (hconn : Γ.Connected) (o : V)
    (ξ : @Metric.HorofunctionCompactification V hconn.metricSpace.toPseudoMetricSpace o)
    (u v : V) : -(Γ.dist u v : ℝ) ≤ ξ.val u - ξ.val v := by
  have h := horo_sub_le_graph_dist hconn o ξ v u
  rw [SimpleGraph.dist_comm] at h; linarith

/-- If a ray `γ ∈ CGR(x, η)` stays inside $Q(x, \zeta)$ for some $\zeta \in \Xi(\eta)$, then
$\zeta(z) - \zeta(x) \le \xi_\gamma(z) - \xi_\gamma(x)$ for every vertex `z : V`. -/
private lemma horo_sub_le_cgrHoroLimit_sub_of_ray_in_sector {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) (hγ0 : γ 0 = x)
    {ζ : @Metric.HorofunctionCompactification V hrips.connected.metricSpace.toPseudoMetricSpace o}
    (hζ : ζ ∈ horoLimitSet hrips o η)
    (hmem : ∀ m : ℕ, γ m ∈ combSector hrips o x η ζ) (z : V) :
    ζ.val z - ζ.val x ≤
      (cgrHoroLimit hrips.connected o hγ).val z - (cgrHoroLimit hrips.connected o hγ).val x := by
  obtain ⟨Nz, hNz⟩ := cgrHoroLimit_apply_eq hrips.connected o hγ z
  obtain ⟨Nx, hNx⟩ := cgrHoroLimit_apply_eq hrips.connected o hγ x
  let m : ℕ := max Nz Nx
  have h1 := hNz m (le_max_left _ _)
  have h2 := hNx m (le_max_right _ _)
  have hxm : Γ.dist x (γ m) = m := by rw [← hγ0, hγ.dist_of_le (Nat.zero_le m), Nat.sub_zero]
  have hζm : ζ.val (γ m) - ζ.val x = -(m : ℝ) := by
    have hm := (mem_combSector_iff_horofunction hrips o x hζ (γ m)).mp (hmem m)
    rwa [hxm] at hm
  have hlip := horo_sub_le_graph_dist hrips.connected o ζ z (γ m)
  rw [hxm] at h2; linarith

/-- **Uniqueness of the minimal sector at an $\eta$-special vertex** (Marquis–Sabok, Lemma 4.7):
if `x ∈ specialVertices hrips o η`, then there exists a unique `ξ' ∈ horoLimitSet hrips o η`
such that `⋂ ξ ∈ horoLimitSet hrips o η, combSector hrips o x η ξ = combSector hrips o x η ξ'`. -/
theorem existsUnique_combSector_eq_biInter {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {x : V} (hx : x ∈ specialVertices hrips o η) :
    ∃! ξ' : @Metric.HorofunctionCompactification V
      hrips.connected.metricSpace.toPseudoMetricSpace o,
      ξ' ∈ horoLimitSet hrips o η ∧
        (⋂ ξ ∈ horoLimitSet hrips o η, combSector hrips o x η ξ) = combSector hrips o x η ξ' := by
  let _ : MetricSpace V := hrips.connected.metricSpace
  obtain ⟨γ, ⟨hγ, hγ0, hlim⟩, hγ_inter⟩ := hx
  let ξ' := cgrHoroLimit hrips.connected o hγ
  have hξ'_mem : ξ' ∈ horoLimitSet hrips o η := by
    rw [horoLimitSet_eq_of_basepoint hrips o x η]; exact ⟨γ, hγ, hγ0, hlim, rfl⟩
  have hγ_sec : ∀ ζ ∈ horoLimitSet hrips o η, ∀ m : ℕ, γ m ∈ combSector hrips o x η ζ :=
    fun ζ hζ m ↦ Set.mem_iInter₂.mp (hγ_inter m) ζ hζ
  have heq : (⋂ ξ ∈ horoLimitSet hrips o η, combSector hrips o x η ξ) =
      combSector hrips o x η ξ' := by
    refine Set.Subset.antisymm (Set.biInter_subset_of_mem hξ'_mem) ?_
    intro y hy
    refine Set.mem_iInter₂.mpr fun ζ hζ ↦ ?_
    rw [mem_combSector_iff_horofunction hrips o x hζ y]
    have hy' := (mem_combSector_iff_horofunction hrips o x hξ'_mem y).mp hy
    have hle := horo_sub_le_cgrHoroLimit_sub_of_ray_in_sector hrips o x hγ hγ0 hζ (hγ_sec ζ hζ) y
    have hge := neg_graph_dist_le_horo_sub hrips.connected o ζ y x
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at hge
    linarith
  refine ⟨ξ', ⟨hξ'_mem, heq⟩, ?_⟩
  rintro ξ₁ ⟨hξ₁_mem, heq₁⟩
  have hsec_eq : combSector hrips o x η ξ₁ = combSector hrips o x η ξ' := heq₁.symm.trans heq
  have hξ₁_copy := hξ₁_mem
  rw [horoLimitSet_eq_of_basepoint hrips o x η] at hξ₁_copy
  obtain ⟨ρ, hρ, hρ0, hρlim, hρhoro⟩ := hξ₁_copy
  have hρ_in_ξ' : ∀ m : ℕ, ρ m ∈ combSector hrips o x η ξ' := fun m ↦ by
    rw [← hsec_eq]; exact ⟨ρ, hρ, hρ0, hρlim, hρhoro, m, rfl⟩
  have hle₁ : ∀ z : V, ξ'.val z - ξ'.val x ≤ ξ₁.val z - ξ₁.val x := fun z ↦ by
    rw [← hρhoro]
    exact horo_sub_le_cgrHoroLimit_sub_of_ray_in_sector hrips o x hρ hρ0 hξ'_mem hρ_in_ξ' z
  have hle₂ : ∀ z : V, ξ₁.val z - ξ₁.val x ≤ ξ'.val z - ξ'.val x := fun z ↦
    horo_sub_le_cgrHoroLimit_sub_of_ray_in_sector hrips o x hγ hγ0 hξ₁_mem (hγ_sec ξ₁ hξ₁_mem) z
  have hdiff_eq : ∀ z : V, ξ₁.val z - ξ₁.val x = ξ'.val z - ξ'.val x := fun z ↦
    le_antisymm (hle₂ z) (hle₁ z)
  have hx_eq : ξ₁.val x = ξ'.val x := by
    have h0 := hdiff_eq o
    rw [Metric.HorofunctionCompactification.val_apply_base ξ₁,
      Metric.HorofunctionCompactification.val_apply_base ξ'] at h0
    linarith
  exact Subtype.ext (ContinuousMap.ext fun z ↦ by linarith [hdiff_eq z])

/-- The canonical horofunction limit $\xi_{x, \eta} \in \Xi(\eta)$ at an $\eta$-special vertex
`x ∈ specialVertices hrips o η`. -/
noncomputable def specialHoroLimit {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {x : V} (hx : x ∈ specialVertices hrips o η) :
    @Metric.HorofunctionCompactification V hrips.connected.metricSpace.toPseudoMetricSpace o :=
  (existsUnique_combSector_eq_biInter hrips o hx).choose

/-- `specialHoroLimit hrips o hx` belongs to `horoLimitSet hrips o η`. -/
theorem specialHoroLimit_mem_horoLimitSet {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {x : V} (hx : x ∈ specialVertices hrips o η) :
    specialHoroLimit hrips o hx ∈ horoLimitSet hrips o η :=
  (existsUnique_combSector_eq_biInter hrips o hx).choose_spec.1.1

/-- The sector $Q(x, \xi_{x, \eta})$ equals the intersection $\bigcap_{\xi \in \Xi(\eta)}
Q(x, \xi)$. -/
theorem combSector_specialHoroLimit_eq {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {x : V} (hx : x ∈ specialVertices hrips o η) :
    combSector hrips o x η (specialHoroLimit hrips o hx) =
      ⋂ ξ ∈ horoLimitSet hrips o η, combSector hrips o x η ξ :=
  (existsUnique_combSector_eq_biInter hrips o hx).choose_spec.1.2.symm

/-- Uniqueness characterization of `SimpleGraph.specialHoroLimit`. -/
theorem specialHoroLimit_eq_of_eq {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {x : V} (hx : x ∈ specialVertices hrips o η)
    {ξ : @Metric.HorofunctionCompactification V hrips.connected.metricSpace.toPseudoMetricSpace o}
    (hξ : ξ ∈ horoLimitSet hrips o η)
    (heq : (⋂ ζ ∈ horoLimitSet hrips o η, combSector hrips o x η ζ) = combSector hrips o x η ξ) :
    specialHoroLimit hrips o hx = ξ :=
  ((existsUnique_combSector_eq_biInter hrips o hx).choose_spec.2 ξ ⟨hξ, heq⟩).symm

/-- Any ray `γ ∈ CGR(x, η)` contained in $\bigcap_{\zeta \in \Xi(\eta)} Q(x, \zeta)$ has
horofunction limit equal to `specialHoroLimit hrips o hx`. -/
theorem cgrHoroLimit_eq_specialHoroLimit_of_mem_biInter {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν)
    (o x : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    (hx : x ∈ specialVertices hrips o η)
    {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) (hγ0 : γ 0 = x) (hlim : hγ.limit hrips o = η)
    (hmem : ∀ m : ℕ, γ m ∈ ⋂ ζ ∈ horoLimitSet hrips o η, combSector hrips o x η ζ) :
    cgrHoroLimit hrips.connected o hγ = specialHoroLimit hrips o hx := by
  have hξ_mem : cgrHoroLimit hrips.connected o hγ ∈ horoLimitSet hrips o η := by
    rw [horoLimitSet_eq_of_basepoint hrips o x η]; exact ⟨γ, hγ, hγ0, hlim, rfl⟩
  refine (specialHoroLimit_eq_of_eq hrips o hx hξ_mem ?_).symm
  refine Set.Subset.antisymm (Set.biInter_subset_of_mem hξ_mem) fun y hy ↦
    Set.mem_iInter₂.mpr fun ζ hζ ↦ ?_
  rw [mem_combSector_iff_horofunction hrips o x hζ y]
  have hy' := (mem_combSector_iff_horofunction hrips o x hξ_mem y).mp hy
  have hle := horo_sub_le_cgrHoroLimit_sub_of_ray_in_sector hrips o x hγ hγ0 hζ
    (fun m ↦ Set.mem_iInter₂.mp (hmem m) ζ hζ) y
  have hge := neg_graph_dist_le_horo_sub hrips.connected o ζ y x
  rw [SimpleGraph.dist_comm (u := y) (v := x)] at hge; linarith

/-- If `y ∈ specialVertices hrips o η`, then `specialHoroLimit` is proof-irrelevant in `hy`. -/
theorem specialHoroLimit_congr {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {x : V} (hx₁ hx₂ : x ∈ specialVertices hrips o η) :
    specialHoroLimit hrips o hx₁ = specialHoroLimit hrips o hx₂ := rfl

end SpecialVertices

/-! ### 2. Minimal Special Sets and Modified Geodesic Ray Bundles -/

section ModifiedBundles

variable {V : Type*} {Γ : SimpleGraph V}

/-- The minimal special set $Y(x, \xi)$: the set of $\eta$-special vertices $y \in
\mathrm{Geo}(x, \eta)$ with $\xi_{y, \eta} = \xi$ minimizing the distance $d_\Gamma(x, y)$. -/
def minSpecialSet {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic)
    (ξ : @Metric.HorofunctionCompactification V
      hrips.connected.metricSpace.toPseudoMetricSpace o) : Set V :=
  {y : V | y ∈ geodesicRayBundle hrips o x η ∧
    ∃ hy : y ∈ specialVertices hrips o η, specialHoroLimit hrips o hy = ξ ∧
      ∀ y' ∈ geodesicRayBundle hrips o x η, ∀ hy' : y' ∈ specialVertices hrips o η,
        specialHoroLimit hrips o hy' = ξ → Γ.dist x y ≤ Γ.dist x y'}

theorem minSpecialSet_def {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic)
    (ξ : @Metric.HorofunctionCompactification V
      hrips.connected.metricSpace.toPseudoMetricSpace o) :
    minSpecialSet hrips o x η ξ =
      {y : V | y ∈ geodesicRayBundle hrips o x η ∧
        ∃ hy : y ∈ specialVertices hrips o η, specialHoroLimit hrips o hy = ξ ∧
          ∀ y' ∈ geodesicRayBundle hrips o x η, ∀ hy' : y' ∈ specialVertices hrips o η,
            specialHoroLimit hrips o hy' = ξ → Γ.dist x y ≤ Γ.dist x y'} := rfl

@[simp, grind =]
theorem mem_minSpecialSet_iff {ν : ℕ} {hrips : Γ.IsRipsHyperbolicWith ν} {o x : V}
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {ξ : @Metric.HorofunctionCompactification V
      hrips.connected.metricSpace.toPseudoMetricSpace o} {y : V} :
    y ∈ minSpecialSet hrips o x η ξ ↔
      y ∈ geodesicRayBundle hrips o x η ∧
        ∃ hy : y ∈ specialVertices hrips o η, specialHoroLimit hrips o hy = ξ ∧
          ∀ y' ∈ geodesicRayBundle hrips o x η, ∀ hy' : y' ∈ specialVertices hrips o η,
            specialHoroLimit hrips o hy' = ξ → Γ.dist x y ≤ Γ.dist x y' := Iff.rfl

/-- The modified combinatorial geodesic ray bundle
$\mathrm{Geo}_1(x, \eta) = \bigcup_{\xi \in \Xi(\eta)} \bigcup_{y \in Y(x, \xi)} Q(y, \xi)$. -/
def modifiedGeodesicRayBundle {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) : Set V :=
  ⋃ ξ ∈ horoLimitSet hrips o η, ⋃ y ∈ minSpecialSet hrips o x η ξ, combSector hrips o y η ξ

theorem modifiedGeodesicRayBundle_def {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) :
    modifiedGeodesicRayBundle hrips o x η =
      ⋃ ξ ∈ horoLimitSet hrips o η, ⋃ y ∈ minSpecialSet hrips o x η ξ,
        combSector hrips o y η ξ := rfl

@[grind =]
theorem mem_modifiedGeodesicRayBundle_iff {ν : ℕ} {hrips : Γ.IsRipsHyperbolicWith ν} {o x : V}
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic} {z : V} :
    z ∈ modifiedGeodesicRayBundle hrips o x η ↔
      ∃ ξ ∈ horoLimitSet hrips o η, ∃ y ∈ minSpecialSet hrips o x η ξ,
        z ∈ combSector hrips o y η ξ := by
  simp only [modifiedGeodesicRayBundle, Set.mem_iUnion, exists_prop]

/-- Transitivity of combinatorial sectors: if `y ∈ Q(x, ξ)` and `z ∈ Q(y, ξ)` for `ξ ∈ Ξ(η)`,
then `z ∈ Q(x, ξ)`. -/
theorem mem_combSector_trans {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x y z : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {ξ : @Metric.HorofunctionCompactification V hrips.connected.metricSpace.toPseudoMetricSpace o}
    (hξ : ξ ∈ horoLimitSet hrips o η)
    (hy : y ∈ combSector hrips o x η ξ) (hz : z ∈ combSector hrips o y η ξ) :
    z ∈ combSector hrips o x η ξ := by
  rw [mem_combSector_iff_horofunction hrips o x hξ y] at hy
  rw [mem_combSector_iff_horofunction hrips o y hξ z] at hz
  rw [mem_combSector_iff_horofunction hrips o x hξ z]
  have htri : (Γ.dist x z : ℝ) ≤ (Γ.dist x y : ℝ) + (Γ.dist y z : ℝ) := by
    exact_mod_cast hrips.connected.dist_triangle (u := x) (v := y) (w := z)
  have hge := neg_graph_dist_le_horo_sub hrips.connected o ξ z x
  rw [SimpleGraph.dist_comm (u := z) (v := x)] at hge
  linarith

/-- The modified geodesic ray bundle $\mathrm{Geo}_1(x, \eta)$ is contained in the geodesic ray
bundle $\mathrm{Geo}(x, \eta)$. -/
theorem modifiedGeodesicRayBundle_subset_geodesicRayBundle {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) :
    modifiedGeodesicRayBundle hrips o x η ⊆ geodesicRayBundle hrips o x η := by
  intro z hz
  obtain ⟨ξ, -, y, ⟨⟨γ, ⟨hγ, hγ0, hlim⟩, k, rfl⟩, hy_sp, hξ_eq, -⟩, hz_sec⟩ :=
    mem_modifiedGeodesicRayBundle_iff.mp hz
  let ξ' := cgrHoroLimit hrips.connected o hγ
  have hξ'_mem : ξ' ∈ horoLimitSet hrips o η := by
    rw [horoLimitSet_eq_of_basepoint hrips o x η]; exact ⟨γ, hγ, hγ0, hlim, rfl⟩
  have hy_in : γ k ∈ combSector hrips o x η ξ' := ⟨γ, hγ, hγ0, hlim, rfl, k, rfl⟩
  have hz_in : z ∈ combSector hrips o (γ k) η ξ' := by
    rw [← hξ_eq, combSector_specialHoroLimit_eq hrips o hy_sp] at hz_sec
    exact Set.mem_iInter₂.mp hz_sec ξ' hξ'_mem
  exact combSector_subset_geodesicRayBundle hrips o x η ξ'
    (mem_combSector_trans hrips o x (γ k) z hξ'_mem hy_in hz_in)

end ModifiedBundles

/-! ### 3. Compactness, Finiteness, and Marquis–Sabok Theorem 5.9 under Uniform Slice Bounds -/

section UniformSliceBound

variable {V : Type*} {Γ : SimpleGraph V}

/-- The set `cgrSet hrips o x η` is closed in `ℕ → V` (with the discrete topology on `V`). -/
theorem isClosed_cgrSet {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) :
    let _ : MetricSpace V := hrips.connected.metricSpace
    IsClosed (cgrSet hrips o x η) := by
  let _ : MetricSpace V := hrips.connected.metricSpace
  have _ : DiscreteTopology V := hrips.connected.discreteTopology
  rw [← isSeqClosed_iff_isClosed]
  intro γs γ hγs htend
  have hpt : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, γs n m = γ m := fun m ↦ by
    have h := (tendsto_pi_nhds.mp htend m) (isOpen_discrete {γ m} |>.mem_nhds rfl)
    exact eventually_atTop.mp h
  have hγ0 : γ 0 = x := by
    obtain ⟨N, hN⟩ := hpt 0; rw [← hN N le_rfl]; exact (hγs N).choose_spec.1
  have hγ_ray : Γ.IsCombGeodesicRay γ := fun m k ↦ by
    obtain ⟨Nm, hNm⟩ := hpt m; obtain ⟨Nk, hNk⟩ := hpt k
    let N := max Nm Nk
    rw [← hNm N (le_max_left _ _), ← hNk N (le_max_right _ _)]
    exact (hγs N).choose m k
  refine ⟨hγ_ray, hγ0, ?_⟩
  obtain ⟨hγ₀, h0₀, hlim₀⟩ := hγs 0
  have hbdd : ∀ t : ℕ, Γ.dist (γ t) (γs 0 t) ≤ 2 * ν := fun t ↦ by
    obtain ⟨N, hN⟩ := hpt t
    rw [← hN N le_rfl]
    exact dist_le_two_mul_of_mem_cgrSet hrips o x (hγs N) (hγs 0) t
  exact ((hγ_ray.limit_eq_iff_bdd_dist hrips o hγ₀).mpr ⟨2 * ν, hbdd⟩).trans hlim₀

/-- Under a uniform slice bound, `cgrSet hrips o x η` is compact in `ℕ → V`. -/
theorem isCompact_cgrSet {ν B : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic)
    (hslice : ∀ i : ℕ, {v : V | ∃ γ ∈ cgrSet hrips o x η, γ i = v}.encard ≤ B) :
    let _ : MetricSpace V := hrips.connected.metricSpace
    IsCompact (cgrSet hrips o x η) := by
  let _ : MetricSpace V := hrips.connected.metricSpace
  have hbox : IsCompact (Set.pi Set.univ fun i : ℕ ↦
      {v : V | ∃ γ ∈ cgrSet hrips o x η, γ i = v}) :=
    isCompact_univ_pi fun i ↦ (Set.finite_of_encard_le_coe (hslice i)).isCompact
  exact hbox.of_isClosed_subset (isClosed_cgrSet hrips o x η) fun γ hγ i _ ↦ ⟨γ, hγ, rfl⟩

/-- **Finiteness and cardinality bound on the horofunction limit set** (Marquis–Sabok,
Proposition 5.2): if every time slice of `CGR(o, η)` has cardinality at most `B`, then `Ξ(η)` is
finite with `(horoLimitSet hrips o η).ncard ≤ B`. -/
theorem finite_horoLimitSet_and_ncard_le {ν B : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic)
    (hslice : ∀ i : ℕ, {v : V | ∃ γ ∈ cgrSet hrips o o η, γ i = v}.encard ≤ B) :
    (horoLimitSet hrips o η).Finite ∧ (horoLimitSet hrips o η).ncard ≤ B := by
  classical
  let _ : MetricSpace V := hrips.connected.metricSpace
  have hfin_card : ∀ s : Finset (@Metric.HorofunctionCompactification V
      hrips.connected.metricSpace.toPseudoMetricSpace o),
      (s : Set _) ⊆ horoLimitSet hrips o η → s.card ≤ B := by
    intro s hs
    have hray : ∀ ξ ∈ s, ∃ (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ),
        γ 0 = o ∧ hγ.limit hrips o = η ∧ cgrHoroLimit hrips.connected o hγ = ξ :=
      fun ξ hξ ↦ hs hξ
    choose γ hγ hγ0 hγlim hγhoro using hray
    have hsep : ∀ p : s × s, ∃ z : V, p.1.val ≠ p.2.val → p.1.val.val z ≠ p.2.val.val z :=
        fun p ↦ by
      by_cases heq : p.1.val = p.2.val
      · exact ⟨o, fun h ↦ absurd heq h⟩
      · have hne : ∃ z : V, p.1.val.val z ≠ p.2.val.val z := by
          by_contra hall; push Not at hall
          exact heq (Subtype.ext (ContinuousMap.ext hall))
        exact let ⟨z, hz⟩ := hne; ⟨z, fun _ ↦ hz⟩
    choose zsep hzsep using hsep
    let Z : Finset V := Finset.univ.image zsep
    have hstab : ∀ p : s × Z, ∃ N : ℕ, ∀ m ≥ N,
        (Γ.dist p.2.val (γ p.1.val p.1.property m) : ℝ) -
            (Γ.dist o (γ p.1.val p.1.property m) : ℝ) =
          p.1.val.val p.2.val := fun p ↦ by
      obtain ⟨N, hN⟩ := cgrHoroLimit_apply_eq hrips.connected o (hγ p.1.val p.1.property) p.2.val
      exact ⟨N, fun m hm ↦ (hN m hm).trans (congrArg
        (fun f : Metric.HorofunctionCompactification o ↦ f.val p.2.val)
            (hγhoro p.1.val p.1.property))⟩
    choose Nstab hNstab using hstab
    let N : ℕ := Finset.univ.sup Nstab
    let sliceN : Set V := {v : V | ∃ ρ ∈ cgrSet hrips o o η, ρ N = v}
    have hsliceN_fin : sliceN.Finite := Set.finite_of_encard_le_coe (hslice N)
    have hsliceN_ncard : sliceN.ncard ≤ B :=
      (Set.encard_le_coe_iff_finite_ncard_le.mp (hslice N)).2
    have hmaps : ∀ ξ (hξ : ξ ∈ s), γ ξ hξ N ∈ sliceN := fun ξ hξ ↦
      ⟨γ ξ hξ, ⟨hγ ξ hξ, hγ0 ξ hξ, hγlim ξ hξ⟩, rfl⟩
    have hinj : ∀ ξ₁ (h₁ : ξ₁ ∈ s) ξ₂ (h₂ : ξ₂ ∈ s), γ ξ₁ h₁ N = γ ξ₂ h₂ N → ξ₁ = ξ₂ := by
      intro ξ₁ h₁ ξ₂ h₂ heqN
      by_contra hne
      let z₀ : V := zsep (⟨ξ₁, h₁⟩, ⟨ξ₂, h₂⟩)
      have hz₀_mem : z₀ ∈ Z :=
        Finset.mem_image.mpr ⟨(⟨ξ₁, h₁⟩, ⟨ξ₂, h₂⟩), Finset.mem_univ _, rfl⟩
      have h1 := hNstab (⟨ξ₁, h₁⟩, ⟨z₀, hz₀_mem⟩) N (Finset.le_sup (Finset.mem_univ _))
      have h2 := hNstab (⟨ξ₂, h₂⟩, ⟨z₀, hz₀_mem⟩) N (Finset.le_sup (Finset.mem_univ _))
      rw [heqN] at h1
      exact hzsep (⟨ξ₁, h₁⟩, ⟨ξ₂, h₂⟩) hne (h1.symm.trans h2)
    have hcard_le : s.card ≤ hsliceN_fin.toFinset.card := by
      let f : s → hsliceN_fin.toFinset := fun a ↦
        ⟨γ a.val a.property N, hsliceN_fin.mem_toFinset.mpr (hmaps a.val a.property)⟩
      have hf_inj : Function.Injective f := fun a b hab ↦
        Subtype.ext (hinj a.val a.property b.val b.property (congrArg Subtype.val hab))
      simpa using Fintype.card_le_of_injective f hf_inj
    rw [← Set.ncard_eq_toFinset_card _ hsliceN_fin] at hcard_le
    exact hcard_le.trans hsliceN_ncard
  have hfin : (horoLimitSet hrips o η).Finite := by
    by_contra hinf
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    have hle := hfin_card s hs_sub; omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact hfin_card hfin.toFinset (by simp)

/-- **Eventual specialness along every ray**: if `Ξ(η)` is finite, then for every `γ ∈ CGR(x, η)`
there exists `N` such that for all `m ≥ N`, `γ m ∈ specialVertices hrips o η` and
`specialHoroLimit hrips o _ = cgrHoroLimit hrips.connected o hγ`. -/
theorem eventually_mem_specialVertices {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    (hΞ_fin : (horoLimitSet hrips o η).Finite)
    {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) (hγ0 : γ 0 = x) (hlim : hγ.limit hrips o = η) :
    ∃ N : ℕ, ∀ m ≥ N, ∃ hm : γ m ∈ specialVertices hrips o η,
      specialHoroLimit hrips o hm = cgrHoroLimit hrips.connected o hγ := by
  classical
  have hstab_each : ∀ ζ ∈ horoLimitSet hrips o η,
      ∃ Nζ : ℕ, ∀ m ≥ Nζ, ∀ k : ℕ, ζ.val (γ (m + k)) - ζ.val (γ m) = -(k : ℝ) := by
    intro ζ hζ
    have hζ_x := hζ
    rw [horoLimitSet_eq_of_basepoint hrips o x η] at hζ_x
    obtain ⟨ρ, hρ, hρ0, hρlim, hρhoro⟩ := hζ_x
    have hint : ∀ m : ℕ, ∃ c : ℤ, ζ.val (γ m) = (c : ℝ) := fun m ↦ by
      rw [← hρhoro]; exact cgrHoroLimit_apply_int hrips.connected o hρ (γ m)
    choose val hval using hint
    let f : ℕ → ℤ := fun m ↦ val m + (m : ℤ)
    have hf_mono : Monotone f := monotone_nat_of_le_succ fun m ↦ by
      have hlip := horo_sub_le_graph_dist hrips.connected o ζ (γ m) (γ (m + 1))
      have hd : Γ.dist (γ m) (γ (m + 1)) = 1 := by
        rw [hγ.dist_of_le (Nat.le_succ m)]; omega
      rw [hval m, hval (m + 1), hd, Nat.cast_one] at hlip
      have hreal : (val m : ℝ) + (m : ℝ) ≤ (val (m + 1) : ℝ) + ((m + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hreal
    have hf_bdd : ∀ m : ℕ, f m ≤ val 0 + (2 * ν : ℤ) := fun m ↦ by
      have hclose : Γ.dist (γ m) (ρ m) ≤ 2 * ν :=
        dist_le_two_mul_of_mem_cgrSet hrips o x ⟨hγ, hγ0, hlim⟩ ⟨hρ, hρ0, hρlim⟩ m
      have hlip := horo_sub_le_graph_dist hrips.connected o ζ (γ m) (ρ m)
      have hρm : ζ.val (ρ m) - ζ.val x = -(m : ℝ) := by
        rw [← hρhoro, ← hρ0]; exact cgrHoroLimit_sub_zero hrips.connected o hρ m
      have h0 : ζ.val x = (val 0 : ℝ) := by rw [← hγ0, hval 0]
      have hclose_r : (Γ.dist (γ m) (ρ m) : ℝ) ≤ (2 * ν : ℝ) := by exact_mod_cast hclose
      rw [hval m] at hlip
      have hreal : (val m : ℝ) + (m : ℝ) ≤ (val 0 : ℝ) + (2 * ν : ℝ) := by linarith
      exact_mod_cast hreal
    let g : ℕ → ℕ := fun m ↦ (val 0 + (2 * ν : ℤ) - f m).toNat
    have hg_val : ∀ m : ℕ, (g m : ℤ) = val 0 + (2 * ν : ℤ) - f m := fun m ↦
      Int.toNat_of_nonneg (by linarith [hf_bdd m])
    have hg_anti : Antitone g := antitone_nat_of_succ_le fun m ↦ by
      have hfm : f m ≤ f (m + 1) := hf_mono (Nat.le_succ m)
      have h1 := hg_val m; have h2 := hg_val (m + 1); omega
    have hne : ∃ k : ℕ, k ∈ Set.range g := ⟨g 0, 0, rfl⟩
    let m₀ : ℕ := Nat.find hne
    obtain ⟨Nζ, hNζ⟩ : ∃ Nζ, g Nζ = m₀ := Nat.find_spec hne
    have hmin : ∀ m : ℕ, m₀ ≤ g m := fun m ↦ Nat.find_min' hne ⟨m, rfl⟩
    refine ⟨Nζ, fun m hm k ↦ ?_⟩
    have hg1 : g m = m₀ := le_antisymm (hNζ ▸ hg_anti hm) (hmin m)
    have hg2 : g (m + k) = m₀ := le_antisymm (hNζ ▸ hg_anti (hm.trans (Nat.le_add_right m k)))
      (hmin (m + k))
    have hf_eq : f (m + k) = f m := by
      have h1 := hg_val m; have h2 := hg_val (m + k); rw [hg1] at h1; rw [hg2] at h2; omega
    have hsub : (val (m + k) : ℤ) - val m = -(k : ℤ) := by dsimp only [f] at hf_eq; omega
    rw [hval (m + k), hval m]; exact_mod_cast hsub
  let sΞ : Finset _ := hΞ_fin.toFinset
  have hstab' : ∀ ζ ∈ sΞ, ∃ Nζ : ℕ, ∀ m ≥ Nζ, ∀ k : ℕ, ζ.val (γ (m + k)) - ζ.val (γ m) = -(k : ℝ) :=
    fun ζ hζ ↦ hstab_each ζ (hΞ_fin.mem_toFinset.mp hζ)
  choose Nζ hNζ using hstab'
  let N : ℕ := sΞ.attach.sup (fun a ↦ Nζ a.val a.property)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hshift_in : ∀ k : ℕ,
      (fun j ↦ γ (m + j)) k ∈ ⋂ ζ ∈ horoLimitSet hrips o η, combSector hrips o (γ m) η ζ :=
    fun k ↦ Set.mem_iInter₂.mpr fun ζ hζ ↦ by
      rw [mem_combSector_iff_horofunction hrips o (γ m) hζ (γ (m + k))]
      have hζs : ζ ∈ sΞ := hΞ_fin.mem_toFinset.mpr hζ
      have hm_ge : Nζ ζ hζs ≤ m :=
        (Finset.le_sup (f := fun a : {z // z ∈ sΞ} ↦ Nζ a.val a.property)
          (Finset.mem_attach sΞ ⟨ζ, hζs⟩)).trans hm
      have hd : Γ.dist (γ m) (γ (m + k)) = k := by
        rw [hγ.dist_of_le (Nat.le_add_right m k), Nat.add_sub_cancel_left]
      rw [hd]; exact hNζ ζ hζs m hm_ge k
  have hm_sp : γ m ∈ specialVertices hrips o η :=
    ⟨fun j ↦ γ (m + j), ⟨hγ.shift m, by simp, (hγ.limit_shift hrips o m).trans hlim⟩, hshift_in⟩
  refine ⟨hm_sp, ?_⟩
  have heq := cgrHoroLimit_eq_specialHoroLimit_of_mem_biInter hrips o (γ m) hm_sp
    (hγ.shift m) (by simp) ((hγ.limit_shift hrips o m).trans hlim) hshift_in
  rw [cgrHoroLimit_shift] at heq
  exact heq.symm

/-- Nonemptiness of the minimal special set $Y(x, \xi)$ for every $\xi \in \Xi(\eta)$ when
$\Xi(\eta)$ is finite. -/
theorem nonempty_minSpecialSet {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    (hΞ_fin : (horoLimitSet hrips o η).Finite)
    {ξ : @Metric.HorofunctionCompactification V hrips.connected.metricSpace.toPseudoMetricSpace o}
    (hξ : ξ ∈ horoLimitSet hrips o η) :
    (minSpecialSet hrips o x η ξ).Nonempty := by
  classical
  have hξ_x := hξ
  rw [horoLimitSet_eq_of_basepoint hrips o x η] at hξ_x
  obtain ⟨γ, hγ, hγ0, hlim, hξγ⟩ := hξ_x
  obtain ⟨N, hN⟩ := eventually_mem_specialVertices hrips o x hΞ_fin hγ hγ0 hlim
  obtain ⟨hN_sp, hN_eq⟩ := hN N le_rfl
  have hex : ∃ d : ℕ, ∃ y ∈ geodesicRayBundle hrips o x η,
      ∃ hy : y ∈ specialVertices hrips o η, specialHoroLimit hrips o hy = ξ ∧ Γ.dist x y = d :=
    ⟨Γ.dist x (γ N), γ N, ⟨γ, ⟨hγ, hγ0, hlim⟩, N, rfl⟩, hN_sp, hN_eq.trans hξγ, rfl⟩
  let d₀ : ℕ := Nat.find hex
  obtain ⟨y, hy_geo, hy_sp, hy_eq, hy_dist⟩ := Nat.find_spec hex
  refine ⟨y, hy_geo, hy_sp, hy_eq, fun y' hy'_geo hy'_sp hy'_eq ↦ ?_⟩
  rw [hy_dist]
  exact Nat.find_min' hex ⟨y', hy'_geo, hy'_sp, hy'_eq, rfl⟩

/-- Every element of `minSpecialSet hrips o x η ξ` lies in the same time slice of `cgrSet`, hence
`minSpecialSet hrips o x η ξ` is finite with cardinality at most `B` under a uniform slice bound. -/
theorem finite_minSpecialSet_and_ncard_le {ν B : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    (hslice : ∀ i : ℕ, {v : V | ∃ γ ∈ cgrSet hrips o x η, γ i = v}.encard ≤ B)
    (ξ : @Metric.HorofunctionCompactification V hrips.connected.metricSpace.toPseudoMetricSpace o) :
    (minSpecialSet hrips o x η ξ).Finite ∧ (minSpecialSet hrips o x η ξ).ncard ≤ B := by
  by_cases hne : (minSpecialSet hrips o x η ξ).Nonempty
  · obtain ⟨y₀, hy₀_geo, hy₀_sp, hy₀_eq, hy₀_min⟩ := hne
    let d₀ : ℕ := Γ.dist x y₀
    have hsub : minSpecialSet hrips o x η ξ ⊆ {v : V | ∃ γ ∈ cgrSet hrips o x η, γ d₀ = v} := by
      rintro y ⟨⟨γ, hγ_mem, k, rfl⟩, hy_sp, hy_eq, hy_min⟩
      have hd_eq : Γ.dist x (γ k) = d₀ :=
        le_antisymm (hy_min y₀ hy₀_geo hy₀_sp hy₀_eq)
          (hy₀_min (γ k) ⟨γ, hγ_mem, k, rfl⟩ hy_sp hy_eq)
      obtain ⟨hγ_ray, hγ0, hγlim⟩ := hγ_mem
      have hk_eq : k = d₀ := by
        rw [← hd_eq, ← hγ0, hγ_ray.dist_of_le (Nat.zero_le k), Nat.sub_zero]
      exact ⟨γ, ⟨hγ_ray, hγ0, hγlim⟩, hk_eq ▸ rfl⟩
    exact Set.encard_le_coe_iff_finite_ncard_le.mp ((Set.encard_le_encard hsub).trans (hslice d₀))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]; exact ⟨Set.finite_empty, by simp⟩

/-- Finiteness of `SimpleGraph.minSpecialSet` under a uniform slice bound. -/
theorem finite_minSpecialSet {ν B : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    (hslice : ∀ i : ℕ, {v : V | ∃ γ ∈ cgrSet hrips o x η, γ i = v}.encard ≤ B)
    (ξ : @Metric.HorofunctionCompactification V hrips.connected.metricSpace.toPseudoMetricSpace o) :
    (minSpecialSet hrips o x η ξ).Finite :=
  (finite_minSpecialSet_and_ncard_le hrips o x hslice ξ).1

/-- Cardinality bound `ncard ≤ B` for `SimpleGraph.minSpecialSet` under a uniform slice bound. -/
theorem ncard_minSpecialSet_le {ν B : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    (hslice : ∀ i : ℕ, {v : V | ∃ γ ∈ cgrSet hrips o x η, γ i = v}.encard ≤ B)
    (ξ : @Metric.HorofunctionCompactification V hrips.connected.metricSpace.toPseudoMetricSpace o) :
    (minSpecialSet hrips o x η ξ).ncard ≤ B :=
  (finite_minSpecialSet_and_ncard_le hrips o x hslice ξ).2

/-- **Cofinite ray coverage by a sector**: if `γ ∈ CGR(x, η)` has horofunction limit `ξ = ξ_γ`,
then for ANY vertex `w : V`, `γ m ∈ combSector hrips o w η ξ` for all sufficiently large `m`. -/
theorem eventually_mem_combSector {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x w : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) (hγ0 : γ 0 = x) (hlim : hγ.limit hrips o = η) :
    ∃ N : ℕ, ∀ m ≥ N, γ m ∈ combSector hrips o w η (cgrHoroLimit hrips.connected o hγ) := by
  let ξ := cgrHoroLimit hrips.connected o hγ
  have hξ_mem : ξ ∈ horoLimitSet hrips o η := by
    rw [horoLimitSet_eq_of_basepoint hrips o x η]; exact ⟨γ, hγ, hγ0, hlim, rfl⟩
  obtain ⟨Nw, hNw⟩ := cgrHoroLimit_apply_eq hrips.connected o hγ w
  obtain ⟨Nx, hNx⟩ := cgrHoroLimit_apply_eq hrips.connected o hγ x
  refine ⟨max Nw Nx, fun m hm ↦ ?_⟩
  rw [mem_combSector_iff_horofunction hrips o w hξ_mem (γ m)]
  have h1 := hNw m ((le_max_left _ _).trans hm)
  have h2 := hNx m ((le_max_right _ _).trans hm)
  have hxm : Γ.dist x (γ m) = m := by rw [← hγ0, hγ.dist_of_le (Nat.zero_le m), Nat.sub_zero]
  have hγm : ξ.val (γ m) - ξ.val x = -(m : ℝ) := by
    rw [← hγ0]; exact cgrHoroLimit_sub_zero hrips.connected o hγ m
  rw [hxm] at h2; linarith

/-- **Cofinite ray coverage by the modified bundle** (Marquis–Sabok, Proposition 5.8): if `Ξ(η)` is
finite, then every ray `γ ∈ CGR(x, η)` has only finitely many vertices outside `Geo₁(x, η)`. -/
theorem finite_range_diff_modifiedGeodesicRayBundle {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν)
    (o x : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    (hΞ_fin : (horoLimitSet hrips o η).Finite)
    {γ : ℕ → V} (hγ : γ ∈ cgrSet hrips o x η) :
    (Set.range γ \ modifiedGeodesicRayBundle hrips o x η).Finite := by
  obtain ⟨hγ_ray, hγ0, hlim⟩ := hγ
  let ξ := cgrHoroLimit hrips.connected o hγ_ray
  have hξ_mem : ξ ∈ horoLimitSet hrips o η := by
    rw [horoLimitSet_eq_of_basepoint hrips o x η]; exact ⟨γ, hγ_ray, hγ0, hlim, rfl⟩
  obtain ⟨y, hy_min⟩ := nonempty_minSpecialSet hrips o x hΞ_fin hξ_mem
  obtain ⟨N, hN⟩ := eventually_mem_combSector hrips o x y hγ_ray hγ0 hlim
  refine ((Finset.range N).finite_toSet.image γ).subset ?_
  rintro v ⟨⟨m, rfl⟩, hv_not⟩
  by_cases hm : m < N
  · exact ⟨m, Finset.mem_range.mpr hm, rfl⟩
  · exfalso
    exact hv_not (mem_modifiedGeodesicRayBundle_iff.mpr
      ⟨ξ, hξ_mem, y, hy_min, hN m (Nat.le_of_not_lt hm)⟩)

private noncomputable def diagRayBuild {V : Type*} (γs : ℕ → ℕ → V)
    (hstep : ∀ (i : ℕ) (T : Set ℕ), T.Infinite → ∃ v : V, (T ∩ {n | γs n i = v}).Infinite) :
    ℕ → {q : V × Set ℕ // q.2.Infinite}
  | 0 =>
    let h := hstep 0 Set.univ Set.infinite_univ
    ⟨(h.choose, Set.univ ∩ {n | γs n 0 = h.choose}), h.choose_spec⟩
  | i + 1 =>
    let prev := diagRayBuild γs hstep i
    let h := hstep (i + 1) prev.val.2 prev.property
    ⟨(h.choose, prev.val.2 ∩ {n | γs n (i + 1) = h.choose}), h.choose_spec⟩

/-- **Finite sector difference at special vertices** (core of Marquis–Sabok, Theorem 5.9): if
`y ∈ specialVertices hrips o η` with `specialHoroLimit hrips o hy = ξ`, and every time slice of
`CGR(y, η)` has size at most `B`, then `combSector hrips o y η ξ \ combSector hrips o w η ξ` is
finite for every vertex `w : V`. -/
theorem finite_combSector_diff {ν B : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o y w : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    (hy : y ∈ specialVertices hrips o η)
    (hslice_y : ∀ i : ℕ, {v : V | ∃ γ ∈ cgrSet hrips o y η, γ i = v}.encard ≤ B) :
    (combSector hrips o y η (specialHoroLimit hrips o hy) \
      combSector hrips o w η (specialHoroLimit hrips o hy)).Finite := by
  classical
  let _ : MetricSpace V := hrips.connected.metricSpace
  have _ : DiscreteTopology V := hrips.connected.discreteTopology
  let ξ := specialHoroLimit hrips o hy
  have hξ_mem : ξ ∈ horoLimitSet hrips o η := specialHoroLimit_mem_horoLimitSet hrips o hy
  by_contra hinf
  have hball_fin : ∀ r : ℕ, {z : V | z ∈ combSector hrips o y η ξ ∧ Γ.dist y z ≤ r}.Finite :=
    fun r ↦ by
      refine ((Finset.range (r + 1)).finite_toSet.biUnion fun i _ ↦
        Set.finite_of_encard_le_coe (hslice_y i)).subset ?_
      rintro z ⟨⟨γ, hγ, hγ0, hlim, -, k, rfl⟩, hd⟩
      have hk : k ≤ r := by
        rwa [← hγ0, hγ.dist_of_le (Nat.zero_le k), Nat.sub_zero] at hd
      exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
        ⟨γ, ⟨hγ, hγ0, hlim⟩, rfl⟩⟩
  have hex_far : ∀ n : ℕ, ∃ z ∈ combSector hrips o y η ξ \ combSector hrips o w η ξ,
      n ≤ Γ.dist y z := fun n ↦ by
    by_contra hall; push Not at hall
    exact hinf ((hball_fin n).subset fun z hz ↦ ⟨hz.1, (hall z hz).le⟩)
  choose zfar hzfar hdist_far using hex_far
  have hray_far : ∀ n : ℕ, ∃ (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ),
      γ 0 = y ∧ hγ.limit hrips o = η ∧ cgrHoroLimit hrips.connected o hγ = ξ ∧
      γ (Γ.dist y (zfar n)) = zfar n := fun n ↦ by
    obtain ⟨γ, hγ, hγ0, hlim, hhoro, k, hk⟩ := (hzfar n).1
    have hkeq : k = Γ.dist y (zfar n) := by
      rw [← hk, ← hγ0, hγ.dist_of_le (Nat.zero_le k), Nat.sub_zero]
    exact ⟨γ, hγ, hγ0, hlim, hhoro, hkeq ▸ hk⟩
  choose γs hγs hγs0 hγslim hγshoro hγsz using hray_far
  have havoid : ∀ n j : ℕ, j ≤ Γ.dist y (zfar n) → γs n j ∉ combSector hrips o w η ξ := by
    intro n j hj hmem_w
    have hz_from_j : zfar n ∈ combSector hrips o (γs n j) η ξ := by
      rw [← hγsz n]
      refine ⟨fun k ↦ γs n (j + k), (hγs n).shift j, by simp,
        ((hγs n).limit_shift hrips o j).trans (hγslim n), ?_, Γ.dist y (zfar n) - j, ?_⟩
      · rw [cgrHoroLimit_shift]; exact hγshoro n
      · dsimp only; rw [Nat.add_sub_of_le hj]
    exact (hzfar n).2 (mem_combSector_trans hrips o w (γs n j) (zfar n) hξ_mem hmem_w hz_from_j)
  let S : ℕ → Set V := fun i ↦ {v : V | ∃ γ ∈ cgrSet hrips o y η, γ i = v}
  have hS_fin : ∀ i : ℕ, (S i).Finite := fun i ↦ Set.finite_of_encard_le_coe (hslice_y i)
  have hγs_mem : ∀ n : ℕ, γs n ∈ cgrSet hrips o y η := fun n ↦ ⟨hγs n, hγs0 n, hγslim n⟩
  have hstep : ∀ (i : ℕ) (T : Set ℕ), T.Infinite →
      ∃ v : V, (T ∩ {n : ℕ | γs n i = v}).Infinite := fun i T hT ↦ by
    by_contra hall; push Not at hall
    exact hT (((hS_fin i).biUnion fun v _ ↦ hall v).subset fun n hn ↦
      Set.mem_iUnion₂.mpr ⟨γs n i, ⟨γs n, hγs_mem n, rfl⟩, hn, rfl⟩)
  let B := diagRayBuild γs hstep
  let γ_inf : ℕ → V := fun i ↦ (B i).val.1
  let T : ℕ → Set ℕ := fun i ↦ (B i).val.2
  have hT_inf : ∀ i, (T i).Infinite := fun i ↦ (B i).property
  have hT_sub : ∀ {i j : ℕ}, i ≤ j → T j ⊆ T i := fun {i j} hij ↦ by
    induction hij with
    | refl => exact Subset.rfl
    | @step k _ ih => exact (Set.inter_subset_left : T (k + 1) ⊆ T k).trans ih
  have hT_eq : ∀ i n, n ∈ T i → γs n i = γ_inf i := fun i n hn ↦ by
    cases i with | zero => exact hn.2 | succ _ => exact hn.2
  have hγ_inf_mem : γ_inf ∈ cgrSet hrips o y η := by
    have h0 : γ_inf 0 = y := by
      obtain ⟨n, hn⟩ := (hT_inf 0).nonempty
      rw [← hT_eq 0 n hn, hγs0 n]
    have hray : Γ.IsCombGeodesicRay γ_inf := fun m k ↦ by
      obtain ⟨n, hn⟩ := (hT_inf (max m k)).nonempty
      rw [← hT_eq m n (hT_sub (le_max_left _ _) hn), ← hT_eq k n (hT_sub (le_max_right _ _) hn)]
      exact hγs n m k
    refine ⟨hray, h0, ?_⟩
    have hbdd : ∀ t : ℕ, Γ.dist (γ_inf t) (γs 0 t) ≤ 2 * ν := fun t ↦ by
      obtain ⟨n, hn⟩ := (hT_inf t).nonempty
      rw [← hT_eq t n hn]
      exact dist_le_two_mul_of_mem_cgrSet hrips o y (hγs_mem n) (hγs_mem 0) t
    exact ((hray.limit_eq_iff_bdd_dist hrips o (hγs 0)).mpr ⟨2 * ν, hbdd⟩).trans (hγslim 0)
  obtain ⟨hγ_inf_ray, hγ_inf0, hγ_inflim⟩ := hγ_inf_mem
  have hγ_inf_in : ∀ j : ℕ, γ_inf j ∈ combSector hrips o y η ξ := fun j ↦ by
    obtain ⟨n, hn⟩ := (hT_inf j).nonempty
    rw [← hT_eq j n hn]
    exact ⟨γs n, hγs n, hγs0 n, hγslim n, hγshoro n, j, rfl⟩
  have hγ_inf_not_w : ∀ j : ℕ, γ_inf j ∉ combSector hrips o w η ξ := fun j ↦ by
    obtain ⟨n, hnT, hnge⟩ := (hT_inf j).exists_gt j
    rw [← hT_eq j n hnT]
    exact havoid n j (hnge.le.trans (hdist_far n))
  have hγ_inf_horo : cgrHoroLimit hrips.connected o hγ_inf_ray = ξ := by
    refine cgrHoroLimit_eq_specialHoroLimit_of_mem_biInter hrips o y hy hγ_inf_ray hγ_inf0
      hγ_inflim fun j ↦ ?_
    rw [← combSector_specialHoroLimit_eq hrips o hy]
    exact hγ_inf_in j
  obtain ⟨M, hM⟩ := eventually_mem_combSector hrips o y w hγ_inf_ray hγ_inf0 hγ_inflim
  rw [hγ_inf_horo] at hM
  exact hγ_inf_not_w M (hM M le_rfl)

/-- **Marquis–Sabok Theorem 5.9 (Finite Symmetric Difference of Modified Geodesic Ray Bundles)**:
if every time slice of `CGR(z, η)` (`z : V`, `i : ℕ`) has cardinality at most `B`, then the
symmetric difference `modifiedGeodesicRayBundle hrips o x η ∆ modifiedGeodesicRayBundle hrips o y η`
is finite. -/
theorem finite_symmDiff_modifiedGeodesicRayBundle {ν B : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν)
    (o x y : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic)
    (hslice : ∀ (z : V) (i : ℕ), {v : V | ∃ γ ∈ cgrSet hrips o z η, γ i = v}.encard ≤ B) :
    (modifiedGeodesicRayBundle hrips o x η ∆ modifiedGeodesicRayBundle hrips o y η).Finite := by
  classical
  have hΞ_fin : (horoLimitSet hrips o η).Finite :=
    (finite_horoLimitSet_and_ncard_le hrips o η (hslice o)).1
  have hdiff : ∀ a b : V,
      (modifiedGeodesicRayBundle hrips o a η \ modifiedGeodesicRayBundle hrips o b η).Finite := by
    intro a b
    have hw : ∀ ξ ∈ horoLimitSet hrips o η, ∃ w : V, w ∈ minSpecialSet hrips o b η ξ :=
      fun ξ hξ ↦ nonempty_minSpecialSet hrips o b hΞ_fin hξ
    let wOf : @Metric.HorofunctionCompactification V
        hrips.connected.metricSpace.toPseudoMetricSpace o → V :=
      fun ξ ↦ if hξ : ξ ∈ horoLimitSet hrips o η then (hw ξ hξ).choose else o
    have hwOf_mem : ∀ ξ (hξ : ξ ∈ horoLimitSet hrips o η),
        wOf ξ ∈ minSpecialSet hrips o b η ξ := fun ξ hξ ↦ by
      simp only [wOf, hξ, ↓reduceDIte]; exact (hw ξ hξ).choose_spec
    let U : Set V := ⋃ ξ ∈ horoLimitSet hrips o η, ⋃ u ∈ minSpecialSet hrips o a η ξ,
      combSector hrips o u η ξ \ combSector hrips o (wOf ξ) η ξ
    have hU_fin : U.Finite := by
      refine hΞ_fin.biUnion fun ξ _ ↦
        (finite_minSpecialSet hrips o a (hslice a) ξ).biUnion fun u hu ↦ ?_
      obtain ⟨-, hu_sp, hu_eq, -⟩ := hu
      have hfin_u := finite_combSector_diff hrips o u (wOf ξ) hu_sp (hslice u)
      rwa [hu_eq] at hfin_u
    refine hU_fin.subset ?_
    rintro z ⟨hz_a, hz_not_b⟩
    obtain ⟨ξ, hξ, u, hu, hz_u⟩ := mem_modifiedGeodesicRayBundle_iff.mp hz_a
    refine Set.mem_iUnion₂.mpr ⟨ξ, hξ, Set.mem_iUnion₂.mpr ⟨u, hu, hz_u, fun hz_w ↦ hz_not_b ?_⟩⟩
    exact mem_modifiedGeodesicRayBundle_iff.mpr ⟨ξ, hξ, wOf ξ, hwOf_mem ξ hξ, hz_w⟩
  exact (hdiff x y).union (hdiff y x)

/-- Induced horofunction transformation on `Metric.HorofunctionCompactification o` for an
automorphism `φ : Γ ≃g Γ`. -/
private noncomputable def autHoroMap (hconn : Γ.Connected) (o : V) (φ : Γ ≃g Γ)
    (ξ : @Metric.HorofunctionCompactification V hconn.metricSpace.toPseudoMetricSpace o) :
    @Metric.HorofunctionCompactification V hconn.metricSpace.toPseudoMetricSpace o := by
  let _ : MetricSpace V := hconn.metricSpace
  let f : C(V, ℝ) :=
    ⟨fun w ↦ ξ.val (φ.symm w) - ξ.val (φ.symm o), by
      have _ : DiscreteTopology V := hconn.discreteTopology; exact continuous_of_discreteTopology⟩
  have hf_mem : f ∈ closure (Set.range (Metric.horofunctionMap o)) := by
    have hcont : Continuous (fun g : C(V, ℝ) ↦
        (⟨fun w ↦ g (φ.symm w) - g (φ.symm o), by
          have _ : DiscreteTopology V := hconn.discreteTopology
          exact continuous_of_discreteTopology⟩ : C(V, ℝ))) := by
      let _ : DiscreteTopology V := hconn.discreteTopology
      rw [continuous_iff_continuousAt]
      intro g
      rw [ContinuousAt, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
      intro K hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      have hK_fin : K.Finite := hK.finite_of_discrete
      let K' : Set V := insert (φ.symm o) (φ.symm '' K)
      have hK'_comp : IsCompact K' := (hK_fin.image φ.symm).insert _ |>.isCompact
      have hbase := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
        (tendsto_id (x := 𝓝 g)) K' hK'_comp
      refine (Metric.tendstoUniformlyOn_iff.mp hbase (ε / 2) (half_pos hε)).mono fun h hh w hw ↦ ?_
      have h1 : |g (φ.symm w) - h (φ.symm w)| < ε / 2 := by
        simpa [Real.dist_eq] using hh (φ.symm w) (Set.mem_insert_of_mem _ ⟨w, hw, rfl⟩)
      have h2 : |g (φ.symm o) - h (φ.symm o)| < ε / 2 := by
        simpa [Real.dist_eq] using hh (φ.symm o) (Set.mem_insert _ _)
      change Dist.dist (g (φ.symm w) - g (φ.symm o)) (h (φ.symm w) - h (φ.symm o)) < ε
      rw [Real.dist_eq, show g (φ.symm w) - g (φ.symm o) - (h (φ.symm w) - h (φ.symm o)) =
        (g (φ.symm w) - h (φ.symm w)) - (g (φ.symm o) - h (φ.symm o)) by ring]
      linarith [abs_sub (g (φ.symm w) - h (φ.symm w)) (g (φ.symm o) - h (φ.symm o))]
    have himg : (fun g : C(V, ℝ) ↦
        (⟨fun w ↦ g (φ.symm w) - g (φ.symm o), by
          have _ : DiscreteTopology V := hconn.discreteTopology
          exact continuous_of_discreteTopology⟩ : C(V, ℝ))) ''
        Set.range (Metric.horofunctionMap o) ⊆ Set.range (Metric.horofunctionMap o) := by
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨φ y, ContinuousMap.ext fun w ↦ ?_⟩
      simp only [Metric.horofunctionMap_apply, ContinuousMap.coe_mk, Connected.metricSpace_dist_eq]
      have h1 : Γ.dist w (φ y) = Γ.dist (φ.symm w) y := by
        simpa using (φ.symm.dist_eq w (φ y)).symm
      have h2 : Γ.dist o (φ y) = Γ.dist (φ.symm o) y := by
        simpa using (φ.symm.dist_eq o (φ y)).symm
      rw [h1, h2]; ring
    exact (closure_mono himg) (image_closure_subset_closure_image hcont ⟨ξ.val, ξ.property, rfl⟩)
  exact ⟨f, hf_mem⟩

private lemma autHoroMap_apply (hconn : Γ.Connected) (o : V) (φ : Γ ≃g Γ)
    (ξ : @Metric.HorofunctionCompactification V hconn.metricSpace.toPseudoMetricSpace o) (w : V) :
    (autHoroMap hconn o φ ξ).val w = ξ.val (φ.symm w) - ξ.val (φ.symm o) := rfl

private lemma autHoroMap_cgrHoroLimit (hconn : Γ.Connected) (o : V) (φ : Γ ≃g Γ)
    {γ : ℕ → V} (hγ : Γ.IsCombGeodesicRay γ) :
    autHoroMap hconn o φ (cgrHoroLimit hconn o hγ) =
      cgrHoroLimit hconn o (hγ.map_iso φ) := by
  let _ : MetricSpace V := hconn.metricSpace
  apply Subtype.ext; apply ContinuousMap.ext; intro w
  rw [autHoroMap_apply, cgrHoroLimit_map_iso_apply φ hconn hconn o o hγ w]

private lemma autHoroMap_symm_apply (hconn : Γ.Connected) (o : V) (φ : Γ ≃g Γ)
    (ξ : @Metric.HorofunctionCompactification V hconn.metricSpace.toPseudoMetricSpace o) :
    autHoroMap hconn o φ (autHoroMap hconn o φ.symm ξ) = ξ := by
  let _ : MetricSpace V := hconn.metricSpace
  apply Subtype.ext; apply ContinuousMap.ext; intro w
  simp only [autHoroMap_apply, RelIso.symm_symm, RelIso.apply_symm_apply,
    Metric.HorofunctionCompactification.val_apply_base]
  ring

private lemma autHoroMap_symm_apply' (hconn : Γ.Connected) (o : V) (φ : Γ ≃g Γ)
    (ξ : @Metric.HorofunctionCompactification V hconn.metricSpace.toPseudoMetricSpace o) :
    autHoroMap hconn o φ.symm (autHoroMap hconn o φ ξ) = ξ := by
  simpa using autHoroMap_symm_apply hconn o φ.symm ξ

private lemma autHoroMap_image_horoLimitSet {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    (φ : Γ ≃g Γ)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) :
    let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
    let _ := hrips.connected.isRoughlyGeodesic
    autHoroMap hrips.connected o φ '' horoLimitSet hrips o η =
      horoLimitSet hrips o (Metric.gromovBoundaryHomeomorph
        (φ.isometryEquiv hrips.connected hrips.connected).isQuasiIsometry o o η) := by
  let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
  let _ := hrips.connected.isRoughlyGeodesic
  ext ζ
  simp only [Set.mem_image]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    rw [horoLimitSet_eq_of_basepoint hrips o (φ o) _]
    obtain ⟨γ, hγ, hγ0, hlim, rfl⟩ := hξ
    refine ⟨fun n ↦ φ (γ n), hγ.map_iso φ, by simp [hγ0], ?_,
      (autHoroMap_cgrHoroLimit hrips.connected o φ hγ).symm⟩
    rw [← hlim]
    exact ((Metric.gromovBoundaryHomeomorph_apply _ o o _).trans
      (Metric.gromovBoundaryMap_mk _ o o _)).symm
  · intro hζ
    rw [horoLimitSet_eq_of_basepoint hrips o (φ o) _] at hζ
    obtain ⟨γ', hγ', hγ'0, hlim', rfl⟩ := hζ
    have hγ_mem : (fun n ↦ φ.symm (γ' n)) ∈ cgrSet hrips o o η := by
      have hm : γ' ∈ cgrSet hrips o (φ o) (Metric.gromovBoundaryHomeomorph
          (φ.isometryEquiv hrips.connected hrips.connected).isQuasiIsometry o o η) :=
        ⟨hγ', hγ'0, hlim'⟩
      rw [← map_cgrSet_of_iso φ hrips hrips o o o η] at hm
      obtain ⟨γ, hγ, hγeq⟩ := hm
      have heq : (fun n ↦ φ.symm (γ' n)) = γ := funext fun n ↦ by
        rw [← congrFun hγeq n]; simp
      rwa [heq]
    obtain ⟨hγ, hγ0, hlim⟩ := hγ_mem
    refine ⟨cgrHoroLimit hrips.connected o hγ, ⟨_, hγ, hγ0, hlim, rfl⟩, ?_⟩
    rw [autHoroMap_cgrHoroLimit hrips.connected o φ hγ]
    exact cgrHoroLimit_eq_of_eventually_shift hrips.connected o (hγ.map_iso φ) hγ'
      (a := 0) (b := 0) fun k ↦ by simp

private lemma iso_image_combSector {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (φ : Γ ≃g Γ)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic)
    {ξ : @Metric.HorofunctionCompactification V hrips.connected.metricSpace.toPseudoMetricSpace o}
    (hξ : ξ ∈ horoLimitSet hrips o η) :
    let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
    let _ := hrips.connected.isRoughlyGeodesic
    φ '' combSector hrips o x η ξ =
      combSector hrips o (φ x) (Metric.gromovBoundaryHomeomorph
        (φ.isometryEquiv hrips.connected hrips.connected).isQuasiIsometry o o η)
        (autHoroMap hrips.connected o φ ξ) := by
  let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
  let _ := hrips.connected.isRoughlyGeodesic
  have hξ' : autHoroMap hrips.connected o φ ξ ∈
      horoLimitSet hrips o (Metric.gromovBoundaryHomeomorph
        (φ.isometryEquiv hrips.connected hrips.connected).isQuasiIsometry o o η) := by
    rw [← autHoroMap_image_horoLimitSet hrips o φ η]; exact ⟨ξ, hξ, rfl⟩
  ext w
  rw [mem_combSector_iff_horofunction hrips o (φ x) hξ' w]
  simp only [Set.mem_image, mem_combSector_iff_horofunction hrips o x hξ, autHoroMap_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hd : Γ.dist (φ x) (φ y) = Γ.dist x y := φ.dist_eq x y
    simp only [RelIso.symm_apply_apply, hd]; linarith
  · intro hw
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    have hd : Γ.dist x (φ.symm w) = Γ.dist (φ x) w := by
      simpa using (φ.dist_eq x (φ.symm w)).symm
    simp only [RelIso.symm_apply_apply] at hw
    rw [hd]; linarith

private lemma iso_mem_specialVertices_iff {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    (φ : Γ ≃g Γ)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) (x : V) :
    let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
    let _ := hrips.connected.isRoughlyGeodesic
    φ x ∈ specialVertices hrips o (Metric.gromovBoundaryHomeomorph
      (φ.isometryEquiv hrips.connected hrips.connected).isQuasiIsometry o o η) ↔
      x ∈ specialVertices hrips o η := by
  let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
  let _ := hrips.connected.isRoughlyGeodesic
  constructor
  · rintro ⟨γ', hγ', hγ'_in⟩
    rw [← map_cgrSet_of_iso φ hrips hrips o o x η] at hγ'
    obtain ⟨γ, hγ, rfl⟩ := hγ'
    refine ⟨γ, hγ, fun n ↦ Set.mem_iInter₂.mpr fun ξ hξ ↦ ?_⟩
    have hξ' : autHoroMap hrips.connected o φ ξ ∈
        horoLimitSet hrips o (Metric.gromovBoundaryHomeomorph
          (φ.isometryEquiv hrips.connected hrips.connected).isQuasiIsometry o o η) := by
      rw [← autHoroMap_image_horoLimitSet hrips o φ η]; exact ⟨ξ, hξ, rfl⟩
    have hmem := Set.mem_iInter₂.mp (hγ'_in n) _ hξ'
    rw [← iso_image_combSector hrips o x φ η hξ] at hmem
    obtain ⟨y, hy, hy_eq⟩ := hmem
    rwa [← φ.injective hy_eq]
  · rintro ⟨γ, hγ, hγ_in⟩
    have hγ' : (fun n ↦ φ (γ n)) ∈
        cgrSet hrips o (φ x) (Metric.gromovBoundaryHomeomorph
          (φ.isometryEquiv hrips.connected hrips.connected).isQuasiIsometry o o η) := by
      rw [← map_cgrSet_of_iso φ hrips hrips o o x η]; exact ⟨γ, hγ, rfl⟩
    refine ⟨fun n ↦ φ (γ n), hγ', fun n ↦ Set.mem_iInter₂.mpr fun ζ hζ ↦ ?_⟩
    rw [← autHoroMap_image_horoLimitSet hrips o φ η] at hζ
    obtain ⟨ξ, hξ, rfl⟩ := hζ
    rw [← iso_image_combSector hrips o x φ η hξ]
    exact ⟨γ n, Set.mem_iInter₂.mp (hγ_in n) ξ hξ, rfl⟩

private lemma iso_specialHoroLimit {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o : V)
    (φ : Γ ≃g Γ)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {x : V} (hx : x ∈ specialVertices hrips o η) :
    specialHoroLimit hrips o ((iso_mem_specialVertices_iff hrips o φ η x).mpr hx) =
      autHoroMap hrips.connected o φ (specialHoroLimit hrips o hx) := by
  let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
  let _ := hrips.connected.isRoughlyGeodesic
  have hξ_mem : autHoroMap hrips.connected o φ (specialHoroLimit hrips o hx) ∈
      horoLimitSet hrips o (Metric.gromovBoundaryHomeomorph
        (φ.isometryEquiv hrips.connected hrips.connected).isQuasiIsometry o o η) := by
    rw [← autHoroMap_image_horoLimitSet hrips o φ η]
    exact ⟨_, specialHoroLimit_mem_horoLimitSet hrips o hx, rfl⟩
  refine specialHoroLimit_eq_of_eq hrips o ((iso_mem_specialVertices_iff hrips o φ η x).mpr hx)
    hξ_mem ?_
  rw [← iso_image_combSector hrips o x φ η (specialHoroLimit_mem_horoLimitSet hrips o hx),
    combSector_specialHoroLimit_eq hrips o hx]
  ext w
  simp only [Set.mem_iInter, Set.mem_image]
  constructor
  · intro hw
    refine ⟨φ.symm w, fun ξ hξ ↦ ?_, φ.apply_symm_apply w⟩
    have hξ' : autHoroMap hrips.connected o φ ξ ∈
        horoLimitSet hrips o (Metric.gromovBoundaryHomeomorph
          (φ.isometryEquiv hrips.connected hrips.connected).isQuasiIsometry o o η) := by
      rw [← autHoroMap_image_horoLimitSet hrips o φ η]; exact ⟨ξ, hξ, rfl⟩
    have hmem := hw _ hξ'
    rw [← iso_image_combSector hrips o x φ η hξ] at hmem
    obtain ⟨u, hu, hu_eq⟩ := hmem
    have : φ.symm w = u := by rw [← hu_eq]; simp
    rwa [this]
  · rintro ⟨u, hu, rfl⟩ ζ hζ
    rw [← autHoroMap_image_horoLimitSet hrips o φ η] at hζ
    obtain ⟨ξ, hξ, rfl⟩ := hζ
    rw [← iso_image_combSector hrips o x φ η hξ]
    exact ⟨u, hu ξ hξ, rfl⟩

/-- **Equivariance of modified geodesic ray bundles** (Marquis–Sabok, Lemma 5.10): every graph
automorphism `φ : Γ ≃g Γ` satisfies `φ '' Geo₁(x, η) = Geo₁(φ x, φ · η)`. -/
theorem iso_image_modifiedGeodesicRayBundle {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    (φ : Γ ≃g Γ)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) :
    let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
    let _ := hrips.connected.isRoughlyGeodesic
    φ '' modifiedGeodesicRayBundle hrips o x η =
      modifiedGeodesicRayBundle hrips o (φ x) (Metric.gromovBoundaryHomeomorph
        (φ.isometryEquiv hrips.connected hrips.connected).isQuasiIsometry o o η) := by
  let _ := hrips.connected.metricSpace; let _ := hrips.isGromovHyperbolic
  let _ := hrips.connected.isRoughlyGeodesic
  have hY : ∀ ξ ∈ horoLimitSet hrips o η,
      φ '' minSpecialSet hrips o x η ξ =
        minSpecialSet hrips o (φ x) (Metric.gromovBoundaryHomeomorph
          (φ.isometryEquiv hrips.connected hrips.connected).isQuasiIsometry o o η)
          (autHoroMap hrips.connected o φ ξ) := fun ξ hξ ↦ by
    ext w
    simp only [Set.mem_image, mem_minSpecialSet_iff]
    constructor
    · rintro ⟨y, ⟨hy_geo, hy_sp, hy_horo, hy_min⟩, rfl⟩
      refine ⟨(map_geodesicRayBundle_of_iso φ hrips hrips o o x η) ▸ ⟨y, hy_geo, rfl⟩,
        (iso_mem_specialVertices_iff hrips o φ η y).mpr hy_sp,
        (iso_specialHoroLimit hrips o φ hy_sp).trans (congrArg _ hy_horo), ?_⟩
      intro w' hw'_geo hw'_sp hw'_horo
      rw [← map_geodesicRayBundle_of_iso φ hrips hrips o o x η] at hw'_geo
      obtain ⟨y', hy'_geo, rfl⟩ := hw'_geo
      have hy'_sp : y' ∈ specialVertices hrips o η :=
        (iso_mem_specialVertices_iff hrips o φ η y').mp hw'_sp
      have hy'_horo : specialHoroLimit hrips o hy'_sp = ξ := by
        have h1 := (iso_specialHoroLimit hrips o φ hy'_sp).symm.trans hw'_horo
        have h2 := congrArg (autHoroMap hrips.connected o φ.symm) h1
        simpa only [autHoroMap_symm_apply'] using h2
      rw [φ.dist_eq x y, φ.dist_eq x y']
      exact hy_min y' hy'_geo hy'_sp hy'_horo
    · rintro ⟨hw_geo, hw_sp, hw_horo, hw_min⟩
      rw [← map_geodesicRayBundle_of_iso φ hrips hrips o o x η] at hw_geo
      obtain ⟨y, hy_geo, rfl⟩ := hw_geo
      have hy_sp : y ∈ specialVertices hrips o η :=
        (iso_mem_specialVertices_iff hrips o φ η y).mp hw_sp
      have hy_horo : specialHoroLimit hrips o hy_sp = ξ := by
        have h1 := (iso_specialHoroLimit hrips o φ hy_sp).symm.trans hw_horo
        have h2 := congrArg (autHoroMap hrips.connected o φ.symm) h1
        simpa only [autHoroMap_symm_apply'] using h2
      refine ⟨y, ⟨hy_geo, hy_sp, hy_horo, fun y' hy'_geo hy'_sp hy'_horo ↦ ?_⟩, rfl⟩
      have hle := hw_min (φ y')
        ((map_geodesicRayBundle_of_iso φ hrips hrips o o x η) ▸ ⟨y', hy'_geo, rfl⟩)
        ((iso_mem_specialVertices_iff hrips o φ η y').mpr hy'_sp)
        ((iso_specialHoroLimit hrips o φ hy'_sp).trans (congrArg _ hy'_horo))
      rwa [φ.dist_eq x y, φ.dist_eq x y'] at hle
  ext z
  simp only [Set.mem_image, mem_modifiedGeodesicRayBundle_iff]
  constructor
  · rintro ⟨u, ⟨ξ, hξ, y, hy, hu⟩, rfl⟩
    refine ⟨autHoroMap hrips.connected o φ ξ,
      (autHoroMap_image_horoLimitSet hrips o φ η) ▸ ⟨ξ, hξ, rfl⟩,
      φ y, (hY ξ hξ) ▸ ⟨y, hy, rfl⟩, ?_⟩
    rw [← iso_image_combSector hrips o y φ η hξ]
    exact ⟨u, hu, rfl⟩
  · rintro ⟨ζ, hζ, w, hw, hz⟩
    rw [← autHoroMap_image_horoLimitSet hrips o φ η] at hζ
    obtain ⟨ξ, hξ, rfl⟩ := hζ
    rw [← hY ξ hξ] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    rw [← iso_image_combSector hrips o y φ η hξ] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact ⟨u, ⟨ξ, hξ, y, hy, hu⟩, rfl⟩

end UniformSliceBound

/-! ### 4. Concrete Witness on the Integer Line `addCayley {(1 : ℤ)}` -/

section IntLineWitness

/-- The positive integer ray `n ↦ (n : ℤ)` in `addCayley {(1 : ℤ)}`. -/
def posRayInt : ℕ → ℤ := fun n ↦ (n : ℤ)

/-- `posRayInt` is a combinatorial geodesic ray in `addCayley {(1 : ℤ)}`. -/
theorem isCombGeodesicRay_posRayInt : (addCayley {(1 : ℤ)}).IsCombGeodesicRay posRayInt :=
  fun m n ↦ by
    rw [addCayley_int_singleton_one_dist]
    dsimp only [posRayInt]
    rcases le_total m n with hmn | hnm
    · rw [Nat.dist_eq_sub_of_le hmn]; omega
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hnm]; omega

/-- The positive-infinity boundary point of `addCayley {(1 : ℤ)}`. -/
noncomputable def posInfInt :
    let h := isRipsHyperbolicWith_zero_addCayley_int_singleton_one
    @Metric.GromovBoundary ℤ h.connected.metricSpace.toPseudoMetricSpace 0 h.isGromovHyperbolic :=
  isCombGeodesicRay_posRayInt.limit isRipsHyperbolicWith_zero_addCayley_int_singleton_one 0

/-- Every combinatorial geodesic ray in `addCayley {(1 : ℤ)}` starting at `x` and converging to
`posInfInt` is uniquely `n ↦ x + n`. -/
theorem cgrSet_int_posInf (x : ℤ) :
    cgrSet isRipsHyperbolicWith_zero_addCayley_int_singleton_one 0 x posInfInt =
      {fun n : ℕ ↦ x + (n : ℤ)} := by
  let hrips := isRipsHyperbolicWith_zero_addCayley_int_singleton_one
  have hshift_ray : (addCayley {(1 : ℤ)}).IsCombGeodesicRay (fun n : ℕ ↦ x + (n : ℤ)) :=
    fun m n ↦ by
      rw [addCayley_int_singleton_one_dist]
      dsimp only
      rcases le_total m n with hmn | hnm
      · rw [Nat.dist_eq_sub_of_le hmn]; omega
      · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hnm]; omega
  have hshift_mem : (fun n : ℕ ↦ x + (n : ℤ)) ∈ cgrSet hrips 0 x posInfInt := by
    refine ⟨hshift_ray, by simp, ?_⟩
    rw [posInfInt, hshift_ray.limit_eq_iff_bdd_dist hrips 0 isCombGeodesicRay_posRayInt]
    refine ⟨x.natAbs, fun n ↦ ?_⟩
    rw [addCayley_int_singleton_one_dist]; dsimp only [posRayInt]; omega
  ext γ
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hγ ↦ funext fun t ↦ ?_, fun heq ↦ heq ▸ hshift_mem⟩
  have h0 := dist_le_two_mul_of_mem_cgrSet hrips 0 x hγ hshift_mem t
  rw [addCayley_int_singleton_one_dist] at h0; omega

/-- The geodesic ray bundle from `x` to `posInfInt` in `addCayley {(1 : ℤ)}` is `[x, ∞)`. -/
theorem geodesicRayBundle_int_posInf (x : ℤ) :
    geodesicRayBundle isRipsHyperbolicWith_zero_addCayley_int_singleton_one 0 x posInfInt =
      {y : ℤ | x ≤ y} := by
  ext y
  rw [mem_geodesicRayBundle_iff, cgrSet_int_posInf]
  simp only [Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  exact ⟨fun ⟨n, hn⟩ ↦ by omega, fun hxy ↦ ⟨(y - x).toNat, by omega⟩⟩

/-- On `addCayley {(1 : ℤ)}`, the modified geodesic ray bundle `Geo₁(x, +∞)` agrees with `[x, ∞)`
and satisfies uniform slice bound `B = 1`. -/
theorem modifiedGeodesicRayBundle_int_posInf (x : ℤ) :
    modifiedGeodesicRayBundle isRipsHyperbolicWith_zero_addCayley_int_singleton_one 0 x posInfInt =
      {y : ℤ | x ≤ y} := by
  let hrips := isRipsHyperbolicWith_zero_addCayley_int_singleton_one
  have hΞ_eq : horoLimitSet hrips 0 posInfInt =
      {cgrHoroLimit hrips.connected 0 isCombGeodesicRay_posRayInt} := by
    ext ξ
    simp only [mem_horoLimitSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨γ, hγ, hγ0, hlim, rfl⟩
      have hγ_eq : γ = posRayInt := by
        have hmem : γ ∈ cgrSet hrips 0 0 posInfInt := ⟨hγ, hγ0, hlim⟩
        rw [cgrSet_int_posInf] at hmem
        funext n; simpa [posRayInt] using congrFun hmem n
      subst hγ_eq; rfl
    · rintro rfl; exact ⟨posRayInt, isCombGeodesicRay_posRayInt, rfl, rfl, rfl⟩
  let ξ₀ := cgrHoroLimit hrips.connected 0 isCombGeodesicRay_posRayInt
  have hsec : ∀ z : ℤ, combSector hrips 0 z posInfInt ξ₀ = {y : ℤ | z ≤ y} := fun z ↦ by
    ext y
    have hsub : combSector hrips 0 z posInfInt ξ₀ ⊆ geodesicRayBundle hrips 0 z posInfInt :=
      combSector_subset_geodesicRayBundle hrips 0 z posInfInt ξ₀
    refine ⟨fun hy ↦ (geodesicRayBundle_int_posInf z) ▸ hsub hy, fun hzy ↦ ?_⟩
    have hshift_mem : (fun n : ℕ ↦ z + (n : ℤ)) ∈ cgrSet hrips 0 z posInfInt := by
      rw [cgrSet_int_posInf]; rfl
    obtain ⟨hray, h0, hlim⟩ := hshift_mem
    have hhoro : cgrHoroLimit hrips.connected 0 hray = ξ₀ := by
      have hm : cgrHoroLimit hrips.connected 0 hray ∈ horoLimitSet hrips 0 posInfInt := by
        rw [horoLimitSet_eq_of_basepoint hrips 0 z posInfInt]
        exact ⟨fun n ↦ z + (n : ℤ), hray, h0, hlim, rfl⟩
      rwa [hΞ_eq, Set.mem_singleton_iff] at hm
    refine ⟨fun n ↦ z + (n : ℤ), hray, h0, hlim, hhoro, (y - z).toNat, ?_⟩
    have hle : z ≤ y := hzy; dsimp only; omega
  have hx_sp : x ∈ specialVertices hrips 0 posInfInt := by
    have hshift_mem : (fun n : ℕ ↦ x + (n : ℤ)) ∈ cgrSet hrips 0 x posInfInt := by
      rw [cgrSet_int_posInf]; rfl
    refine ⟨fun n ↦ x + (n : ℤ), hshift_mem, fun n ↦ Set.mem_iInter₂.mpr fun ξ hξ ↦ ?_⟩
    rw [hΞ_eq, Set.mem_singleton_iff] at hξ; subst hξ
    rw [hsec x]; simp
  have hx_horo : specialHoroLimit hrips 0 hx_sp = ξ₀ := by
    have hm := specialHoroLimit_mem_horoLimitSet hrips 0 hx_sp
    rwa [hΞ_eq, Set.mem_singleton_iff] at hm
  have hx_geo : x ∈ geodesicRayBundle hrips 0 x posInfInt := by
    change x ∈ geodesicRayBundle isRipsHyperbolicWith_zero_addCayley_int_singleton_one 0 x posInfInt
    rw [geodesicRayBundle_int_posInf]; exact (le_rfl : x ≤ x)
  have hY_eq : minSpecialSet hrips 0 x posInfInt ξ₀ = {x} := by
    ext y
    simp only [mem_minSpecialSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, -, -, hy_min⟩
      have hle := hy_min x hx_geo hx_sp hx_horo
      rw [addCayley_int_singleton_one_dist, addCayley_int_singleton_one_dist] at hle; omega
    · rintro rfl
      exact ⟨hx_geo, hx_sp, hx_horo,
        fun _ _ _ _ ↦ by rw [addCayley_int_singleton_one_dist]; simp⟩
  ext y
  rw [mem_modifiedGeodesicRayBundle_iff]
  change (∃ ξ ∈ horoLimitSet hrips 0 posInfInt, ∃ u ∈ minSpecialSet hrips 0 x posInfInt ξ,
    y ∈ combSector hrips 0 u posInfInt ξ) ↔ _
  rw [hΞ_eq]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  change (∃ u ∈ minSpecialSet hrips 0 x posInfInt ξ₀, y ∈ combSector hrips 0 u posInfInt ξ₀) ↔ _
  rw [hY_eq]
  simp only [Set.mem_singleton_iff, exists_eq_left, hsec]

end IntLineWitness

end SimpleGraph
