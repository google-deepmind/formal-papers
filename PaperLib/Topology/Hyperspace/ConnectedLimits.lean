module

public import PaperLib.Topology.Hyperspace.CompactLimits
public import PaperLib.Topology.Path.Lifting
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.MetricSpace.Closeds
public import TauCeti.Topology.Covering.Proper

import PaperLib.Topology.Hyperspace.Polish
import PaperLib.Topology.Hyperspace.Vietoris
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Connectedness of Hyperspace Limits, Blaschke Compactness, and Proper Covering Lifts

This module develops connectedness preservation for Vietoris and Hausdorff-metric limits of compact
connected subsets in `TopologicalSpace.NonemptyCompacts X` and `TopologicalSpace.Compacts X`,
Blaschke cluster-point and subsequential extraction inside compact subsets, the isolated-endpoint
obstruction for closed sets and continuous fibers accumulating compact continua, finite-fiber
covering and clopen-range theorems for proper local homeomorphisms, and unique path lifting,
path-component range invariance, and endpoint closing for lifts of nullhomotopic loops along
covering maps, together with concrete positive and negative witnesses on `ℝ` and
`AddCircle (1 : ℝ)`.

## Main declarations

- `TopologicalSpace.NonemptyCompacts.isConnected_coe_iff`,
  `TopologicalSpace.NonemptyCompacts.isClosed_setOf_isPreconnected`,
  `TopologicalSpace.NonemptyCompacts.isClosed_setOf_isConnected`,
  `TopologicalSpace.Compacts.isClosed_setOf_isConnected`,
  `TopologicalSpace.Compacts.isClosed_setOf_isPreconnected`,
  `TopologicalSpace.NonemptyCompacts.isConnected_of_clusterPt`,
  `TopologicalSpace.NonemptyCompacts.isConnected_of_tendsto`,
  `TopologicalSpace.NonemptyCompacts.isConnected_seqSetLiminf_of_tendsto`,
  `TopologicalSpace.NonemptyCompacts.isConnected_seqSetLimsup_of_tendsto`,
  `TopologicalSpace.NonemptyCompacts.tendsto_iff_tendsto_hausdorffDist`,
  `TopologicalSpace.NonemptyCompacts.isConnected_of_tendsto_hausdorffDist`:
  closedness of compact continua in the Vietoris topology over Hausdorff spaces and preservation of
  connectedness under Vietoris cluster points, Vietoris limits, Kuratowski sequential limits, and
  `Metric.hausdorffDist` limits.
- `TopologicalSpace.NonemptyCompacts.exists_clusterPt_of_subset_isCompact`,
  `TopologicalSpace.NonemptyCompacts.exists_isConnected_clusterPt_of_subset_isCompact`,
  `TopologicalSpace.NonemptyCompacts.exists_subseq_tendsto_of_subset_isCompact`,
  `TopologicalSpace.NonemptyCompacts.exists_isConnected_subseq_tendsto_hausdorffDist`:
  Blaschke cluster-point extraction in arbitrary and Hausdorff topological spaces, and Blaschke
  subsequential extraction in metrizable and metric spaces.
- `TopologicalSpace.NonemptyCompacts.mem_of_clusterPt_of_tendsto`,
  `IsConnected.not_exists_isOpen_inter_eq_singleton`,
  `TopologicalSpace.NonemptyCompacts.exists_connected_limit_subset_inter`,
  `TopologicalSpace.NonemptyCompacts.not_isolated_endpoints_of_connected_limit`,
  `TopologicalSpace.NonemptyCompacts.not_isolated_endpoints_fiber_of_connected_limit`:
  pointwise incidence along Vietoris cluster points and the isolated-endpoint topological
  obstruction for closed sets and continuous fibers accumulating compact continua.
- `IsLocalHomeomorph.finite_fiber_of_isProperMap`,
  `IsLocalHomeomorph.isClopen_range_of_isProperMap`,
  `IsLocalHomeomorph.surjective_of_isProperMap`,
  `IsLocalHomeomorph.isCoveringMap_of_isCompact_preimage`,
  `IsCoveringMap.isClopen_range_of_isProperMap`,
  `IsCoveringMap.exists_unique_path_lift`,
  `IsCoveringMap.hasPathLiftingProperty`,
  `IsCoveringMap.mem_range_of_joined`,
  `IsCoveringMap.mem_range_iff_of_joined`,
  `IsCoveringMap.lift_endpoint_eq_of_homotopic`,
  `IsCoveringMap.lift_endpoint_eq_of_homotopic_refl`:
  proper local homeomorphisms as finite-fiber covering maps with clopen range, unique path lifting,
  path-component invariance of covering ranges, and endpoint closing for lifts of nullhomotopic
  loops.
- `TopologicalSpace.NonemptyCompacts.shrinkingUnitInterval`,
  `TopologicalSpace.NonemptyCompacts.unitIntervalCompact`,
  `TopologicalSpace.NonemptyCompacts.tendsto_shrinkingUnitInterval`,
  `TopologicalSpace.NonemptyCompacts.not_isConnected_twoPointReal`,
  `TopologicalSpace.NonemptyCompacts.not_exists_tendsto_twoPointReal_of_isConnected`,
  `AddCircle.isProperMap_and_isCoveringMap_two_nsmul`,
  `not_isProperMap_subtypeVal_Ioo_zero_one`,
  `isLocalHomeomorph_and_not_isCoveringMap_subtypeVal_Ioo_zero_one`:
  concrete positive and negative witnesses on `ℝ` and `AddCircle (1 : ℝ)`.

## References

* Roman Prosanov, *Dual metrics on the boundary of strictly polyhedral hyperbolic 3-manifolds*,
  arXiv:2203.16971 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology TopologicalSpace
open scoped unitInterval

/-! ### Part 1: Connectedness of Vietoris and Hausdorff Limits and Blaschke Extraction -/

namespace TopologicalSpace

namespace NonemptyCompacts

section ConnectedLimitsTopological

variable {X : Type*} [TopologicalSpace X]

/-- Every element of `NonemptyCompacts X` is connected as a subset of `X` if and only if it is
preconnected. -/
@[simp, grind =]
theorem isConnected_coe_iff {K : NonemptyCompacts X} :
    IsConnected (K : Set X) ↔ IsPreconnected (K : Set X) :=
  ⟨IsConnected.isPreconnected, fun h ↦ ⟨K.nonempty, h⟩⟩

/-- In a Hausdorff space `X`, the preconnected nonempty compact subsets form a closed subset of
`NonemptyCompacts X` in the Vietoris topology. -/
theorem isClosed_setOf_isPreconnected [T2Space X] :
    IsClosed {K : NonemptyCompacts X | IsPreconnected (K : Set X)} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro K₀ hK₀
  rw [mem_compl_iff, mem_ofPred_eq] at hK₀
  simp only [IsPreconnected, not_forall, exists_prop] at hK₀
  obtain ⟨u, v, hu, hv, hcov, hKu, hKv, hdisj⟩ := hK₀
  rw [not_nonempty_iff_eq_empty] at hdisj
  let A : Set X := (K₀ : Set X) \ v
  let B : Set X := (K₀ : Set X) \ u
  have hA_comp : IsCompact A := K₀.isCompact.diff hv
  have hB_comp : IsCompact B := K₀.isCompact.diff hu
  have hAB_disj : Disjoint A B :=
    disjoint_left.mpr fun x hxA hxB ↦ (hcov hxA.1).elim hxB.2 hxA.2
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact hA_comp hB_comp hAB_disj
  refine ⟨vietorisUpper (U ∪ V) ∩ (vietorisLower U ∩ vietorisLower V), ?_,
    (isOpen_vietorisUpper (hU.union hV)).inter
      ((isOpen_vietorisLower hU).inter (isOpen_vietorisLower hV)), ?_⟩
  · intro K hK hpre
    rw [mem_inter_iff, mem_inter_iff, mem_vietorisUpper_iff,
      mem_vietorisLower_iff, mem_vietorisLower_iff] at hK
    obtain ⟨x, _, hxUV⟩ := hpre U V hU hV hK.1 hK.2.1 hK.2.2
    exact hUV.notMem_of_mem_left hxUV.1 hxUV.2
  · rw [mem_inter_iff, mem_inter_iff, mem_vietorisUpper_iff,
      mem_vietorisLower_iff, mem_vietorisLower_iff]
    refine ⟨fun x hxK₀ ↦ ?_, ?_, ?_⟩
    · by_cases hxv : x ∈ v
      · have hxu : x ∉ u := fun hxu ↦ eq_empty_iff_forall_notMem.mp hdisj x ⟨hxK₀, hxu, hxv⟩
        exact Or.inr (hBV ⟨hxK₀, hxu⟩)
      · exact Or.inl (hAU ⟨hxK₀, hxv⟩)
    · obtain ⟨x, hxK₀, hxu⟩ := hKu
      have hxv : x ∉ v := fun hxv ↦ eq_empty_iff_forall_notMem.mp hdisj x ⟨hxK₀, hxu, hxv⟩
      exact ⟨x, hxK₀, hAU ⟨hxK₀, hxv⟩⟩
    · obtain ⟨y, hyK₀, hyv⟩ := hKv
      have hyu : y ∉ u := fun hyu ↦ eq_empty_iff_forall_notMem.mp hdisj y ⟨hyK₀, hyu, hyv⟩
      exact ⟨y, hyK₀, hBV ⟨hyK₀, hyu⟩⟩

/-- In a Hausdorff space `X`, the connected nonempty compact subsets form a closed subset of
`NonemptyCompacts X` in the Vietoris topology. -/
theorem isClosed_setOf_isConnected [T2Space X] :
    IsClosed {K : NonemptyCompacts X | IsConnected (K : Set X)} := by
  simp_rw [isConnected_coe_iff]
  exact isClosed_setOf_isPreconnected

/-- In a Hausdorff space `X`, any Vietoris cluster point `K₀` of an eventually connected family
`K : ι → NonemptyCompacts X` along a filter `l` is connected. -/
theorem isConnected_of_clusterPt [T2Space X] {ι : Type*} {l : Filter ι}
    {K : ι → NonemptyCompacts X} {K₀ : NonemptyCompacts X}
    (hK : ∀ᶠ i in l, IsConnected (K i : Set X))
    (hcl : ClusterPt K₀ (Filter.map K l)) :
    IsConnected (K₀ : Set X) := by
  have hmem : K₀ ∈ closure {L : NonemptyCompacts X | IsConnected (L : Set X)} :=
    mem_closure_iff_clusterPt.mpr (hcl.mono (le_principal_iff.mpr hK))
  rwa [isClosed_setOf_isConnected.closure_eq] at hmem

/-- In a Hausdorff space `X`, the Vietoris limit `K₀` along any `NeBot` filter `l` of an eventually
connected family `K : ι → NonemptyCompacts X` is connected. -/
theorem isConnected_of_tendsto [T2Space X] {ι : Type*} {l : Filter ι} [l.NeBot]
    {K : ι → NonemptyCompacts X} {K₀ : NonemptyCompacts X}
    (hK : ∀ᶠ i in l, IsConnected (K i : Set X))
    (htend : Tendsto K l (𝓝 K₀)) :
    IsConnected (K₀ : Set X) := by
  have : (Filter.map K l).NeBot := map_neBot
  exact isConnected_of_clusterPt hK (.of_le_nhds htend)

/-- In a Hausdorff space `X`, if `K : ℕ → NonemptyCompacts X` is eventually connected and converges
in the Vietoris topology to `K₀`, then the Kuratowski sequential lower limit of `(K n)` is
connected. -/
theorem isConnected_seqSetLiminf_of_tendsto [T2Space X] {K : ℕ → NonemptyCompacts X}
    {K₀ : NonemptyCompacts X} (hK : ∀ᶠ n in atTop, IsConnected (K n : Set X))
    (htend : Tendsto K atTop (𝓝 K₀)) :
    IsConnected (seqSetLiminf fun n ↦ (K n : Set X)) := by
  have htend_c : Tendsto (fun n ↦ (K n).toCompacts) atTop (𝓝 K₀.toCompacts) :=
    continuous_toCompacts.continuousAt.tendsto.comp htend
  rw [show (fun n ↦ (K n : Set X)) = fun n ↦ ((K n).toCompacts : Set X) from rfl,
    Compacts.seqSetLiminf_eq_of_tendsto htend_c, coe_toCompacts]
  exact isConnected_of_tendsto hK htend

/-- In a Hausdorff space `X`, if `K : ℕ → NonemptyCompacts X` is eventually connected and converges
in the Vietoris topology to `K₀`, then the Kuratowski sequential upper limit of `(K n)` is
connected. -/
theorem isConnected_seqSetLimsup_of_tendsto [T2Space X] {K : ℕ → NonemptyCompacts X}
    {K₀ : NonemptyCompacts X} (hK : ∀ᶠ n in atTop, IsConnected (K n : Set X))
    (htend : Tendsto K atTop (𝓝 K₀)) :
    IsConnected (seqSetLimsup fun n ↦ (K n : Set X)) := by
  have htend_c : Tendsto (fun n ↦ (K n).toCompacts) atTop (𝓝 K₀.toCompacts) :=
    continuous_toCompacts.continuousAt.tendsto.comp htend
  rw [show (fun n ↦ (K n : Set X)) = fun n ↦ ((K n).toCompacts : Set X) from rfl,
    Compacts.seqSetLimsup_eq_of_tendsto htend_c, coe_toCompacts]
  exact isConnected_of_tendsto hK htend

/-- Blaschke cluster-point extraction in `NonemptyCompacts X`: for any compact set `C ⊆ X` and any
`NeBot` filter `l` along which `(K i : Set X) ⊆ C` eventually holds, there exists a Vietoris
cluster point `K₀ : NonemptyCompacts X` satisfying `(K₀ : Set X) ⊆ C`. -/
theorem exists_clusterPt_of_subset_isCompact {ι : Type*} {l : Filter ι} [l.NeBot]
    {C : Set X} (hC : IsCompact C) {K : ι → NonemptyCompacts X}
    (hKC : ∀ᶠ i in l, (K i : Set X) ⊆ C) :
    ∃ K₀ : NonemptyCompacts X, (K₀ : Set X) ⊆ C ∧ ClusterPt K₀ (Filter.map K l) := by
  have : (Filter.map K l).NeBot := map_neBot
  have hmem : {L : NonemptyCompacts X | (L : Set X) ⊆ C} ∈ Filter.map K l := hKC
  obtain ⟨K₀, hK₀C, hcl⟩ :=
    (isCompact_subsets_of_isCompact hC).exists_clusterPt (le_principal_iff.mpr hmem)
  exact ⟨K₀, hK₀C, hcl⟩

/-- Connected Blaschke cluster-point extraction in `NonemptyCompacts X`: in a Hausdorff space `X`,
if `C ⊆ X` is compact and `K : ι → NonemptyCompacts X` is eventually contained in `C` and eventually
connected along a `NeBot` filter `l`, then there exists a connected `K₀ : NonemptyCompacts X` with
`(K₀ : Set X) ⊆ C` that is a Vietoris cluster point of `K` along `l`. -/
theorem exists_isConnected_clusterPt_of_subset_isCompact [T2Space X] {ι : Type*}
    {l : Filter ι} [l.NeBot] {C : Set X} (hC : IsCompact C) {K : ι → NonemptyCompacts X}
    (hKC : ∀ᶠ i in l, (K i : Set X) ⊆ C) (hconn : ∀ᶠ i in l, IsConnected (K i : Set X)) :
    ∃ K₀ : NonemptyCompacts X,
      (K₀ : Set X) ⊆ C ∧ IsConnected (K₀ : Set X) ∧ ClusterPt K₀ (Filter.map K l) := by
  obtain ⟨K₀, hK₀C, hcl⟩ := exists_clusterPt_of_subset_isCompact hC hKC
  exact ⟨K₀, hK₀C, isConnected_of_clusterPt hconn hcl, hcl⟩

/-- Sequential Blaschke selection in metrizable spaces: if `X` is metrizable, `C ⊆ X` is compact,
and `(K n : Set X) ⊆ C` for all `n : ℕ`, then `K` admits a strictly increasing subsequence
converging in `NonemptyCompacts X` to some `K₀` with `(K₀ : Set X) ⊆ C`. -/
theorem exists_subseq_tendsto_of_subset_isCompact [MetrizableSpace X] {C : Set X}
    (hC : IsCompact C) {K : ℕ → NonemptyCompacts X} (hKC : ∀ n, (K n : Set X) ⊆ C) :
    ∃ (K₀ : NonemptyCompacts X) (φ : ℕ → ℕ),
      (K₀ : Set X) ⊆ C ∧ StrictMono φ ∧ Tendsto (K ∘ φ) atTop (𝓝 K₀) := by
  obtain ⟨K₀, hK₀C, φ, hφ, htend⟩ :=
    (isCompact_subsets_of_isCompact hC).tendsto_subseq hKC
  exact ⟨K₀, φ, hK₀C, hφ, htend⟩

end ConnectedLimitsTopological

section ConnectedLimitsMetric

variable {X : Type*} [MetricSpace X]

/-- In a metric space `X`, convergence in the Vietoris topology on `NonemptyCompacts X` is
equivalent to convergence of `Metric.hausdorffDist` to `0`. -/
@[simp]
theorem tendsto_iff_tendsto_hausdorffDist {ι : Type*} {l : Filter ι}
    {K : ι → NonemptyCompacts X} {K₀ : NonemptyCompacts X} :
    Tendsto K l (𝓝 K₀) ↔
      Tendsto (fun i ↦ Metric.hausdorffDist (K i : Set X) (K₀ : Set X)) l (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero

/-- In a metric space `X`, if `K : ι → NonemptyCompacts X` is eventually connected along a `NeBot`
filter `l` and `Metric.hausdorffDist (K i : Set X) (K₀ : Set X)` tends to `0` along `l`, then
`K₀` is connected. -/
theorem isConnected_of_tendsto_hausdorffDist {ι : Type*} {l : Filter ι} [l.NeBot]
    {K : ι → NonemptyCompacts X} {K₀ : NonemptyCompacts X}
    (hK : ∀ᶠ i in l, IsConnected (K i : Set X))
    (htend : Tendsto (fun i ↦ Metric.hausdorffDist (K i : Set X) (K₀ : Set X)) l (𝓝 0)) :
    IsConnected (K₀ : Set X) :=
  isConnected_of_tendsto hK (tendsto_iff_tendsto_hausdorffDist.mpr htend)

/-- Metric Blaschke selection for compact continua: in a metric space `X`, if `C ⊆ X` is compact,
`(K n : Set X) ⊆ C` for all `n : ℕ`, and `K n` is eventually connected, then there exist
`K₀ : NonemptyCompacts X` and a strictly increasing `φ : ℕ → ℕ` such that `(K₀ : Set X) ⊆ C`,
`IsConnected (K₀ : Set X)`, and `Metric.hausdorffDist (K (φ k) : Set X) (K₀ : Set X) → 0`. -/
theorem exists_isConnected_subseq_tendsto_hausdorffDist {C : Set X} (hC : IsCompact C)
    {K : ℕ → NonemptyCompacts X} (hKC : ∀ n, (K n : Set X) ⊆ C)
    (hconn : ∀ᶠ n in atTop, IsConnected (K n : Set X)) :
    ∃ (K₀ : NonemptyCompacts X) (φ : ℕ → ℕ),
      (K₀ : Set X) ⊆ C ∧ IsConnected (K₀ : Set X) ∧ StrictMono φ ∧
        Tendsto (fun k ↦ Metric.hausdorffDist (K (φ k) : Set X) (K₀ : Set X)) atTop (𝓝 0) := by
  obtain ⟨K₀, φ, hK₀C, hφ, htend⟩ := exists_subseq_tendsto_of_subset_isCompact hC hKC
  have hconn_sub : ∀ᶠ k in atTop, IsConnected (K (φ k) : Set X) :=
    hφ.tendsto_atTop.eventually hconn
  exact ⟨K₀, φ, hK₀C, isConnected_of_tendsto hconn_sub htend, hφ,
    tendsto_iff_tendsto_hausdorffDist.mp htend⟩

end ConnectedLimitsMetric

end NonemptyCompacts

namespace Compacts

section ClosedConnected

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- In a Hausdorff space `X`, the connected compact subsets form a closed subset of `Compacts X` in
the Vietoris topology. -/
theorem isClosed_setOf_isConnected :
    IsClosed {K : Compacts X | IsConnected (K : Set X)} := by
  have heq : {K : Compacts X | IsConnected (K : Set X)} =
      NonemptyCompacts.toCompacts '' {K : NonemptyCompacts X | IsConnected (K : Set X)} := by
    ext K
    simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun hK ↦ ⟨⟨K, hK.nonempty⟩, hK, rfl⟩, ?_⟩
    rintro ⟨L, hL, rfl⟩
    exact hL
  rw [heq]
  exact NonemptyCompacts.isClosedEmbedding_toCompacts.isClosedMap _
    NonemptyCompacts.isClosed_setOf_isConnected

/-- In a Hausdorff space `X`, the preconnected compact subsets form a closed subset of `Compacts X`
in the Vietoris topology. -/
theorem isClosed_setOf_isPreconnected :
    IsClosed {K : Compacts X | IsPreconnected (K : Set X)} := by
  have heq : {K : Compacts X | IsPreconnected (K : Set X)} =
      {(⊥ : Compacts X)} ∪ {K : Compacts X | IsConnected (K : Set X)} := by
    ext K
    simp only [mem_ofPred_eq, mem_union, mem_singleton_iff]
    rcases eq_or_ne K ⊥ with rfl | hne
    · simp [isPreconnected_empty]
    · simp only [hne, false_or]
      exact ⟨fun h ↦ ⟨Compacts.coe_nonempty.mpr hne, h⟩, IsConnected.isPreconnected⟩
  rw [heq]
  exact isClopen_singleton_bot.isClosed.union isClosed_setOf_isConnected

end ClosedConnected

end Compacts

end TopologicalSpace

/-! ### Part 2: Isolated-Endpoint Obstruction for Limits of Connected Sets -/

section NonIsolatedConnected

variable {X : Type*} [TopologicalSpace X] [T1Space X]

/-- In a $T_1$ space `X`, if a connected subset `K₀ ⊆ F` contains two distinct points `a₀ ≠ b₀`,
then `a₀` is not isolated in `F` (`¬ ∃ U, IsOpen U ∧ U ∩ F = {a₀}`) and `F ≠ {a₀, b₀}`. -/
theorem IsConnected.not_exists_isOpen_inter_eq_singleton {K₀ F : Set X} {a₀ b₀ : X}
    (hK₀ : IsConnected K₀) (hsub : K₀ ⊆ F) (ha₀ : a₀ ∈ K₀) (hb₀ : b₀ ∈ K₀) (hab : a₀ ≠ b₀) :
    (¬ ∃ U : Set X, IsOpen U ∧ U ∩ F = {a₀}) ∧ F ≠ {a₀, b₀} := by
  have hnot_iso : ¬ ∃ U : Set X, IsOpen U ∧ U ∩ F = {a₀} := by
    rintro ⟨U, hU, hUF⟩
    have ha₀U : a₀ ∈ U := by
      have : a₀ ∈ U ∩ F := hUF.symm ▸ mem_singleton a₀
      exact this.1
    obtain ⟨x, hxK₀, hxU, hxne⟩ := hK₀.isPreconnected U ({a₀}ᶜ) hU
      isClosed_singleton.isOpen_compl
      (fun x _ ↦ by by_cases hx : x = a₀ <;> [exact Or.inl (hx ▸ ha₀U); exact Or.inr hx])
      ⟨a₀, ha₀, ha₀U⟩ ⟨b₀, hb₀, hab.symm⟩
    have hxEq : x = a₀ := mem_singleton_iff.mp (hUF ▸ ⟨hxU, hsub hxK₀⟩)
    exact hxne hxEq
  refine ⟨hnot_iso, fun hFeq ↦ hnot_iso ⟨{b₀}ᶜ, isClosed_singleton.isOpen_compl, ?_⟩⟩
  ext x
  simp only [hFeq, mem_inter_iff, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨hxb, hxa⟩ ↦ hxa.resolve_right hxb, fun hxa ↦ ⟨hxa ▸ hab, Or.inl hxa⟩⟩

end NonIsolatedConnected

namespace TopologicalSpace.NonemptyCompacts

section IsolatedEndpointsObstruction

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- In a Hausdorff space `X`, if `K₀` is a Vietoris cluster point of `K : ι → NonemptyCompacts X`
along `l` and a selection `a : ι → X` with `∀ᶠ i in l, a i ∈ K i` converges along `l` to `a₀`,
then `a₀ ∈ K₀`. -/
theorem mem_of_clusterPt_of_tendsto {ι : Type*} {l : Filter ι}
    {K : ι → NonemptyCompacts X} {K₀ : NonemptyCompacts X} {a : ι → X} {a₀ : X}
    (hcl : ClusterPt K₀ (Filter.map K l)) (haK : ∀ᶠ i in l, a i ∈ (K i : Set X))
    (ha : Tendsto a l (𝓝 a₀)) :
    a₀ ∈ (K₀ : Set X) := by
  by_contra ha₀
  obtain ⟨U, V, hU, hV, hK₀U, ha₀V, hUV⟩ := K₀.isCompact.separation_of_notMem ha₀
  have hfreq : ∃ᶠ i in l, (K i : Set X) ⊆ U :=
    hcl.frequently ((isOpen_vietorisUpper hU).mem_nhds hK₀U)
  have hev : ∀ᶠ i in l, a i ∈ (K i : Set X) ∧ a i ∈ V :=
    haK.and (ha.eventually (hV.mem_nhds ha₀V))
  obtain ⟨i, hKiU, haiK, haiV⟩ := (hfreq.and_eventually hev).exists
  exact hUV.notMem_of_mem_left (hKiU haiK) haiV

/-- Continuum extraction inside `F ∩ C`: in a Hausdorff space `X`, suppose `C ⊆ X` is compact,
`F ⊆ X` is closed, `K : ι → NonemptyCompacts X` is eventually connected and eventually contained in
`C` along a `NeBot` filter `l`, selections `a i, b i ∈ K i` converge along `l` to `a₀, b₀`, and
every open `W ⊇ F` eventually contains `K i`. Then there exists a Vietoris cluster point
`K₀ : NonemptyCompacts X` of `K` along `l` such that `K₀` is connected, `(K₀ : Set X) ⊆ F ∩ C`,
`a₀ ∈ K₀`, and `b₀ ∈ K₀`. -/
theorem exists_connected_limit_subset_inter {ι : Type*} {l : Filter ι} [l.NeBot]
    {C F : Set X} (hC : IsCompact C) (hF : IsClosed F) {K : ι → NonemptyCompacts X}
    (hconn : ∀ᶠ i in l, IsConnected (K i : Set X)) (hKC : ∀ᶠ i in l, (K i : Set X) ⊆ C)
    {a b : ι → X} {a₀ b₀ : X}
    (haK : ∀ᶠ i in l, a i ∈ (K i : Set X)) (hbK : ∀ᶠ i in l, b i ∈ (K i : Set X))
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hKF : ∀ W : Set X, IsOpen W → F ⊆ W → ∀ᶠ i in l, (K i : Set X) ⊆ W) :
    ∃ K₀ : NonemptyCompacts X,
      IsConnected (K₀ : Set X) ∧ (K₀ : Set X) ⊆ F ∩ C ∧
        a₀ ∈ (K₀ : Set X) ∧ b₀ ∈ (K₀ : Set X) ∧ ClusterPt K₀ (Filter.map K l) := by
  obtain ⟨K₀, hK₀C, hK₀_conn, hcl⟩ := exists_isConnected_clusterPt_of_subset_isCompact hC hKC hconn
  have ha₀ : a₀ ∈ (K₀ : Set X) := mem_of_clusterPt_of_tendsto hcl haK ha
  have hb₀ : b₀ ∈ (K₀ : Set X) := mem_of_clusterPt_of_tendsto hcl hbK hb
  have hK₀F : (K₀ : Set X) ⊆ F := by
    intro x hxK₀
    by_contra hxF
    have hxFC : x ∉ F ∩ C := fun hx ↦ hxF hx.1
    obtain ⟨U, V, hU, hV, hFCU, hxV, hUV⟩ := (hC.inter_left hF).separation_of_notMem hxFC
    have hW_open : IsOpen (U ∪ Cᶜ) := hU.union hC.isClosed.isOpen_compl
    have hFW : F ⊆ U ∪ Cᶜ := fun z hzF ↦ by
      by_cases hzC : z ∈ C
      · exact Or.inl (hFCU ⟨hzF, hzC⟩)
      · exact Or.inr hzC
    have hevU : ∀ᶠ i in l, (K i : Set X) ⊆ U := by
      filter_upwards [hKF (U ∪ Cᶜ) hW_open hFW, hKC] with i hKiW hKiC z hzKi
      exact (hKiW hzKi).resolve_right (not_not.mpr (hKiC hzKi))
    have hfreqV : ∃ᶠ i in l, ((K i : Set X) ∩ V).Nonempty :=
      hcl.frequently ((isOpen_vietorisLower hV).mem_nhds ⟨x, hxK₀, hxV⟩)
    obtain ⟨i, ⟨z, hzKi, hzV⟩, hKiU⟩ := (hfreqV.and_eventually hevU).exists
    exact hUV.notMem_of_mem_left (hKiU hzKi) hzV
  exact ⟨K₀, hK₀_conn, subset_inter hK₀F hK₀C, ha₀, hb₀, hcl⟩

/-- Isolated-endpoint obstruction for limits of connected sets: in a Hausdorff space `X`, suppose
`C ⊆ X` is compact, `F ⊆ X` is closed, `K : ι → NonemptyCompacts X` is eventually connected and
eventually contained in `C` along a `NeBot` filter `l`, selections `a i, b i ∈ K i` converge along
`l` to distinct limits `a₀ ≠ b₀`, and every open `W ⊇ F` eventually contains `K i`. Then there
exists a compact connected subset `K₀ ⊆ F ∩ C` containing both `a₀` and `b₀`; in particular, neither
`a₀` nor `b₀` is isolated in `F`, and `F ≠ {a₀, b₀}`. -/
theorem not_isolated_endpoints_of_connected_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {C F : Set X} (hC : IsCompact C) (hF : IsClosed F) {K : ι → NonemptyCompacts X}
    (hconn : ∀ᶠ i in l, IsConnected (K i : Set X)) (hKC : ∀ᶠ i in l, (K i : Set X) ⊆ C)
    {a b : ι → X} {a₀ b₀ : X}
    (haK : ∀ᶠ i in l, a i ∈ (K i : Set X)) (hbK : ∀ᶠ i in l, b i ∈ (K i : Set X))
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (hab : a₀ ≠ b₀)
    (hKF : ∀ W : Set X, IsOpen W → F ⊆ W → ∀ᶠ i in l, (K i : Set X) ⊆ W) :
    (∃ K₀ : Set X, IsCompact K₀ ∧ IsConnected K₀ ∧ K₀ ⊆ F ∩ C ∧ a₀ ∈ K₀ ∧ b₀ ∈ K₀) ∧
      (¬ ∃ U : Set X, IsOpen U ∧ U ∩ F = {a₀}) ∧
      (¬ ∃ U : Set X, IsOpen U ∧ U ∩ F = {b₀}) ∧
      F ≠ {a₀, b₀} := by
  obtain ⟨K₀, hK₀_conn, hK₀_sub, ha₀, hb₀, -⟩ :=
    exists_connected_limit_subset_inter hC hF hconn hKC haK hbK ha hb hKF
  have hK₀F : (K₀ : Set X) ⊆ F := hK₀_sub.trans inter_subset_left
  obtain ⟨hnot_a, hF_ne⟩ := hK₀_conn.not_exists_isOpen_inter_eq_singleton hK₀F ha₀ hb₀ hab
  obtain ⟨hnot_b, -⟩ := hK₀_conn.not_exists_isOpen_inter_eq_singleton hK₀F hb₀ ha₀ hab.symm
  exact ⟨⟨K₀, K₀.isCompact, hK₀_conn, hK₀_sub, ha₀, hb₀⟩, hnot_a, hnot_b, hF_ne⟩

/-- Fiber isolated-endpoint obstruction for continuous maps into Hausdorff spaces: if `f : X → Y`
is continuous between Hausdorff spaces, `K : ι → NonemptyCompacts X` is eventually connected and
eventually contained in a compact set `C ⊆ X` along a `NeBot` filter `l`, selections
`a i, b i ∈ K i` converge along `l` to `a₀ ≠ b₀`, and for every `V ∈ 𝓝 y₀` eventually
`f '' (K i : Set X) ⊆ V`, then `f ⁻¹' {y₀} ∩ C` contains a compact connected subset joining `a₀`
and `b₀`, neither `a₀` nor `b₀` is isolated in `f ⁻¹' {y₀}`, and `f ⁻¹' {y₀} ≠ {a₀, b₀}`. -/
theorem not_isolated_endpoints_fiber_of_connected_limit {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} (hf : Continuous f) {y₀ : Y}
    {ι : Type*} {l : Filter ι} [l.NeBot] {C : Set X} (hC : IsCompact C)
    {K : ι → NonemptyCompacts X}
    (hconn : ∀ᶠ i in l, IsConnected (K i : Set X)) (hKC : ∀ᶠ i in l, (K i : Set X) ⊆ C)
    {a b : ι → X} {a₀ b₀ : X}
    (haK : ∀ᶠ i in l, a i ∈ (K i : Set X)) (hbK : ∀ᶠ i in l, b i ∈ (K i : Set X))
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (hab : a₀ ≠ b₀)
    (hfK : ∀ V ∈ 𝓝 y₀, ∀ᶠ i in l, f '' (K i : Set X) ⊆ V) :
    (∃ K₀ : Set X, IsCompact K₀ ∧ IsConnected K₀ ∧ K₀ ⊆ f ⁻¹' {y₀} ∩ C ∧ a₀ ∈ K₀ ∧ b₀ ∈ K₀) ∧
      (¬ ∃ U : Set X, IsOpen U ∧ U ∩ f ⁻¹' {y₀} = {a₀}) ∧
      (¬ ∃ U : Set X, IsOpen U ∧ U ∩ f ⁻¹' {y₀} = {b₀}) ∧
      f ⁻¹' {y₀} ≠ {a₀, b₀} := by
  refine not_isolated_endpoints_of_connected_limit hC (isClosed_singleton.preimage hf)
    hconn hKC haK hbK ha hb hab fun W hW hFW ↦ ?_
  have hKdiff_closed : IsClosed (f '' (C \ W)) := ((hC.diff hW).image hf).isClosed
  have hy₀_notMem : y₀ ∉ f '' (C \ W) := by
    rintro ⟨x, ⟨-, hxW⟩, hfx⟩
    exact hxW (hFW hfx)
  have hV_nhds : (f '' (C \ W))ᶜ ∈ 𝓝 y₀ := hKdiff_closed.isOpen_compl.mem_nhds hy₀_notMem
  filter_upwards [hfK _ hV_nhds, hKC] with i hfi hKiC x hxKi
  by_contra hxW
  exact hfi (mem_image_of_mem f hxKi) (mem_image_of_mem f ⟨hKiC hxKi, hxW⟩)

end IsolatedEndpointsObstruction

end TopologicalSpace.NonemptyCompacts

/-! ### Part 3: Proper Local Homeomorphisms and Covering Loop-Lift Closing -/

section ProperLocalHomeomorph

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : E → X}

/-- Every proper local homeomorphism `f : E → X` has finite fibers over all points of `X`. -/
theorem IsLocalHomeomorph.finite_fiber_of_isProperMap (hf : IsLocalHomeomorph f)
    (hp : IsProperMap f) (x : X) : Finite (f ⁻¹' {x}) :=
  ((hp.isCompact_preimage isCompact_singleton).finite <|
    hf.isLocalHomeomorphOn.isDiscrete_of_image
      (subsingleton_singleton.anti (image_preimage_subset _ _)).isDiscrete).to_subtype

/-- The range of a proper local homeomorphism `f : E → X` is clopen in `X`. -/
theorem IsLocalHomeomorph.isClopen_range_of_isProperMap (hf : IsLocalHomeomorph f)
    (hp : IsProperMap f) : IsClopen (Set.range f) :=
  ⟨hp.isClosedMap.isClosed_range, hf.isOpenMap.isOpen_range⟩

/-- A proper local homeomorphism from a nonempty space into a preconnected space is surjective. -/
theorem IsLocalHomeomorph.surjective_of_isProperMap [Nonempty E] [PreconnectedSpace X]
    (hf : IsLocalHomeomorph f) (hp : IsProperMap f) : Surjective f := by
  rw [← range_eq_univ]
  exact (hf.isClopen_range_of_isProperMap hp).eq_univ (range_nonempty f)

/-- Over a locally compact Hausdorff base `X` and Hausdorff domain `E`, any local homeomorphism
`f : E → X` under which every compact subset of `X` has compact preimage is a covering map. -/
theorem IsLocalHomeomorph.isCoveringMap_of_isCompact_preimage [T2Space E] [T2Space X]
    [LocallyCompactSpace X] (hf : IsLocalHomeomorph f)
    (hK : ∀ K : Set X, IsCompact K → IsCompact (f ⁻¹' K)) : IsCoveringMap f :=
  isCoveringMap_iff_isCoveringMapOn_univ.mpr <|
    IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ
      (by simpa [← isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] using hf)
      (fun K _ hKc ↦ hK K hKc)

/-- The range of any proper covering map is clopen in the base space. -/
theorem IsCoveringMap.isClopen_range_of_isProperMap {p : E → X} (hp : IsCoveringMap p)
    (hprop : IsProperMap p) : IsClopen (Set.range p) :=
  hp.isLocalHomeomorph.isClopen_range_of_isProperMap hprop

end ProperLocalHomeomorph

section CoveringPathLifting

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Unique path lifting for covering maps: given `hp : IsCoveringMap p`, a continuous curve
`γ : C(unitInterval, X)`, and `e₀ : E` with `p e₀ = γ 0`, there exists a unique continuous lift
`Γ : C(unitInterval, E)` satisfying `Γ 0 = e₀` and `∀ t, p (Γ t) = γ t`. -/
theorem IsCoveringMap.exists_unique_path_lift (hp : IsCoveringMap p) (γ : C(unitInterval, X))
    {e₀ : E} (he₀ : p e₀ = γ 0) :
    ∃! Γ : C(unitInterval, E), Γ 0 = e₀ ∧ ∀ t, p (Γ t) = γ t := by
  refine ⟨hp.liftPath γ e₀ he₀.symm,
    ⟨hp.liftPath_zero γ e₀ he₀.symm, fun t ↦ congr_fun (hp.liftPath_lifts γ e₀ he₀.symm) t⟩, ?_⟩
  rintro Γ ⟨h0, hlift⟩
  exact (hp.eq_liftPath_iff' he₀.symm).mpr ⟨funext hlift, h0⟩

/-- Every covering map `p : E → X` satisfies the real-parameterized path lifting property
`HasPathLiftingProperty p` on `[0, 1]`. -/
theorem IsCoveringMap.hasPathLiftingProperty (hp : IsCoveringMap p) :
    HasPathLiftingProperty p := by
  intro α e₀ hα he₀
  let γ : C(unitInterval, X) :=
    ⟨(Icc (0 : ℝ) 1).domRestrict α, continuousOn_iff_continuous_domRestrict.mp hα⟩
  have hγ0 : γ 0 = p e₀ := he₀.symm
  let Γ : C(unitInterval, E) := hp.liftPath γ e₀ hγ0
  refine ⟨fun t ↦ Γ (projIcc 0 1 zero_le_one t),
    (Γ.continuous.comp continuous_projIcc).continuousOn, ?_, fun t ht ↦ ?_⟩
  · change Γ (projIcc 0 1 zero_le_one 0) = e₀
    rw [projIcc_left]
    exact hp.liftPath_zero γ e₀ hγ0
  · change p (Γ (projIcc 0 1 zero_le_one t)) = α t
    rw [projIcc_of_mem zero_le_one ht]
    exact congr_fun (hp.liftPath_lifts γ e₀ hγ0) ⟨t, ht⟩

/-- Path-component invariance of the range of a covering map: if `p : E → X` is a covering map and
`x₀` is joined by a path in `X` to `x₁` with `x₀ ∈ Set.range p`, then `x₁ ∈ Set.range p`. -/
theorem IsCoveringMap.mem_range_of_joined {x₀ x₁ : X} (hp : IsCoveringMap p)
    (hjoin : Joined x₀ x₁) (hx₀ : x₀ ∈ Set.range p) : x₁ ∈ Set.range p := by
  obtain ⟨γ⟩ := hjoin
  obtain ⟨e₀, he₀⟩ := hx₀
  have h0 : γ.toContinuousMap 0 = p e₀ := γ.source.trans he₀.symm
  exact ⟨hp.liftPath γ.toContinuousMap e₀ h0 1,
    (congr_fun (hp.liftPath_lifts γ.toContinuousMap e₀ h0) 1).trans γ.target⟩

/-- Two path-joined points in the base of a covering map belong to `Set.range p` simultaneously. -/
theorem IsCoveringMap.mem_range_iff_of_joined {x₀ x₁ : X} (hp : IsCoveringMap p)
    (hjoin : Joined x₀ x₁) : x₀ ∈ Set.range p ↔ x₁ ∈ Set.range p :=
  ⟨hp.mem_range_of_joined hjoin, hp.mem_range_of_joined hjoin.symm⟩

/-- Homotopy monodromy for continuous path lifts along a covering map: if `γ₀, γ₁ : Path x₀ x₁`
are homotopic relative to `{0, 1}` and `Γ₀, Γ₁ : C(unitInterval, E)` lift `γ₀, γ₁` with
`Γ₀ 0 = Γ₁ 0`, then `Γ₀ 1 = Γ₁ 1`. -/
theorem IsCoveringMap.lift_endpoint_eq_of_homotopic {x₀ x₁ : X} (hp : IsCoveringMap p)
    {γ₀ γ₁ : Path x₀ x₁} (hH : Path.Homotopic γ₀ γ₁) {Γ₀ Γ₁ : C(unitInterval, E)}
    (hlift₀ : ∀ t, p (Γ₀ t) = γ₀ t) (hlift₁ : ∀ t, p (Γ₁ t) = γ₁ t)
    (h0 : Γ₀ 0 = Γ₁ 0) : Γ₀ 1 = Γ₁ 1 := by
  have he₀ : γ₀ 0 = p (Γ₀ 0) := (hlift₀ 0).symm
  have he₁ : γ₁ 0 = p (Γ₀ 0) := by
    rw [γ₁.source, ← γ₀.source, ← hlift₀ 0]
  have hEq₀ : Γ₀ = hp.liftPath γ₀.toContinuousMap (Γ₀ 0) he₀ :=
    (hp.eq_liftPath_iff' he₀).mpr ⟨funext hlift₀, rfl⟩
  have hEq₁ : Γ₁ = hp.liftPath γ₁.toContinuousMap (Γ₀ 0) he₁ :=
    (hp.eq_liftPath_iff' he₁).mpr ⟨funext hlift₁, h0.symm⟩
  rw [hEq₀, hEq₁]
  exact hp.liftPath_apply_one_eq_of_homotopicRel hH (Γ₀ 0) he₀ he₁

/-- Nullhomotopic loop-lift closing: if `p : E → X` is a covering map, `γ : Path x₀ x₀` is
homotopic relative to `{0, 1}` to `Path.refl x₀`, and `Γ : C(unitInterval, E)` is a continuous
lift satisfying `∀ t, p (Γ t) = γ t`, then `Γ 0 = Γ 1`. -/
theorem IsCoveringMap.lift_endpoint_eq_of_homotopic_refl {x₀ : X} (hp : IsCoveringMap p)
    {γ : Path x₀ x₀} (hγ : Path.Homotopic γ (Path.refl x₀)) {Γ : C(unitInterval, E)}
    (hlift : ∀ t, p (Γ t) = γ t) : Γ 0 = Γ 1 := by
  have hconst_lift : ∀ t : unitInterval, p (ContinuousMap.const unitInterval (Γ 0) t) =
      (Path.refl x₀) t := fun _ ↦ (hlift 0).trans γ.source
  exact (hp.lift_endpoint_eq_of_homotopic hγ hlift hconst_lift rfl).symm

end CoveringPathLifting

/-! ### Part 4: Concrete Positive and Negative Witnesses -/

namespace TopologicalSpace.NonemptyCompacts

section RealWitnesses

/-- The shrinking compact interval `[0, 1 - 1 / (n + 2)]` in `NonemptyCompacts ℝ`. -/
noncomputable def shrinkingUnitInterval (n : ℕ) : NonemptyCompacts ℝ :=
  ⟨⟨Icc 0 (1 - 1 / ((n : ℝ) + 2)), isCompact_Icc⟩,
    nonempty_Icc.mpr (by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      exact sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith)))⟩

/-- Definitional unfolding of `NonemptyCompacts.shrinkingUnitInterval`. -/
theorem shrinkingUnitInterval_def (n : ℕ) :
    shrinkingUnitInterval n =
      ⟨⟨Icc 0 (1 - 1 / ((n : ℝ) + 2)), isCompact_Icc⟩,
        nonempty_Icc.mpr (by
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          exact sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith)))⟩ := rfl

@[simp, grind =]
theorem coe_shrinkingUnitInterval (n : ℕ) :
    (shrinkingUnitInterval n : Set ℝ) = Icc 0 (1 - 1 / ((n : ℝ) + 2)) := rfl

/-- The unit compact interval `[0, 1]` in `NonemptyCompacts ℝ`. -/
noncomputable def unitIntervalCompact : NonemptyCompacts ℝ :=
  ⟨⟨Icc 0 1, isCompact_Icc⟩, nonempty_Icc.mpr zero_le_one⟩

/-- Definitional unfolding of `NonemptyCompacts.unitIntervalCompact`. -/
theorem unitIntervalCompact_def :
    unitIntervalCompact = ⟨⟨Icc 0 1, isCompact_Icc⟩, nonempty_Icc.mpr zero_le_one⟩ := rfl

@[simp, grind =]
theorem coe_unitIntervalCompact : (unitIntervalCompact : Set ℝ) = Icc 0 1 := rfl

/-- Positive continuum-limit witness on `ℝ`: the connected intervals `[0, 1 - 1 / (n + 2)]` are
pairwise distinct from `[0, 1]` and converge in `Metric.hausdorffDist` and in the Vietoris topology
on `NonemptyCompacts ℝ` to the connected interval `[0, 1]`. -/
theorem tendsto_shrinkingUnitInterval :
    (∀ n, IsConnected (shrinkingUnitInterval n : Set ℝ)) ∧
      (∀ n, shrinkingUnitInterval n ≠ unitIntervalCompact) ∧
      Tendsto (fun n ↦ Metric.hausdorffDist (shrinkingUnitInterval n : Set ℝ)
        (unitIntervalCompact : Set ℝ)) atTop (𝓝 0) ∧
      Tendsto shrinkingUnitInterval atTop (𝓝 unitIntervalCompact) ∧
      IsConnected (unitIntervalCompact : Set ℝ) := by
  have hnonneg : ∀ n : ℕ, (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith))
  have hconn : ∀ n, IsConnected (shrinkingUnitInterval n : Set ℝ) := fun n ↦
    isConnected_Icc (hnonneg n)
  have hne : ∀ n, shrinkingUnitInterval n ≠ unitIntervalCompact := fun n heq ↦ by
    have hmem : (1 : ℝ) ∈ (shrinkingUnitInterval n : Set ℝ) := by
      rw [heq, coe_unitIntervalCompact]
      exact right_mem_Icc.mpr zero_le_one
    rw [coe_shrinkingUnitInterval, mem_Icc] at hmem
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith [hmem.2]
  have hhd_le : ∀ n : ℕ, Metric.hausdorffDist (shrinkingUnitInterval n : Set ℝ)
      (unitIntervalCompact : Set ℝ) ≤ 1 / ((n : ℝ) + 2) := fun n ↦ by
    rw [coe_shrinkingUnitInterval, coe_unitIntervalCompact]
    set b : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hb0 : 0 ≤ b := hnonneg n
    have hb1 : b ≤ 1 := by
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
      linarith
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · intro x hx
      exact ⟨x, ⟨hx.1, hx.2.trans hb1⟩, by rw [dist_self]; positivity⟩
    · intro y hy
      refine ⟨min y b, ⟨le_min hy.1 hb0, min_le_right y b⟩, ?_⟩
      rcases le_total y b with hyb | hby
      · rw [min_eq_left hyb, dist_self]
        positivity
      · rw [min_eq_right hby, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hby)]
        have : y - b ≤ 1 - b := sub_le_sub_right hy.2 b
        simpa [b] using this
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    exact hshift.congr fun n ↦ by push_cast; ring
  have hhd_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (shrinkingUnitInterval n : Set ℝ)
      (unitIntervalCompact : Set ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_tendsto
      (fun _ ↦ Metric.hausdorffDist_nonneg) hhd_le
  have hviet : Tendsto shrinkingUnitInterval atTop (𝓝 unitIntervalCompact) :=
    tendsto_iff_tendsto_hausdorffDist.mpr hhd_tendsto
  exact ⟨hconn, hne, hhd_tendsto, hviet,
    isConnected_of_tendsto (Eventually.of_forall hconn) hviet⟩

/-- Negative witness on `ℝ`: the two-point compact subset `{0} ⊔ {1}` in `NonemptyCompacts ℝ` is
not connected. -/
theorem not_isConnected_twoPointReal :
    ¬ IsConnected ((({0} ⊔ {1} : NonemptyCompacts ℝ) : Set ℝ)) := by
  intro hconn
  have hcoe : ((({0} ⊔ {1} : NonemptyCompacts ℝ) : Set ℝ)) = {(0 : ℝ), 1} := by
    simp [coe_sup, pair_comm]
  rw [hcoe] at hconn
  obtain ⟨x, _, hx1, hx2⟩ := hconn.isPreconnected (Iio (1 / 2 : ℝ)) (Ioi (1 / 2 : ℝ))
    isOpen_Iio isOpen_Ioi
    (fun z hz ↦ by
      rcases mem_insert_iff.mp hz with rfl | hz1
      · exact Or.inl (by norm_num)
      · rw [mem_singleton_iff.mp hz1]
        exact Or.inr (by norm_num))
    ⟨0, mem_insert 0 {1}, by norm_num⟩
    ⟨1, mem_insert_of_mem 0 (Set.mem_singleton 1), by norm_num⟩
  linarith [mem_Iio.mp hx1, mem_Ioi.mp hx2]

/-- Negative continuum-limit witness on `ℝ`: along any `NeBot` filter `l`, no eventually connected
family `K : ι → NonemptyCompacts ℝ` can converge in the Vietoris topology to `{0} ⊔ {1}`. -/
theorem not_exists_tendsto_twoPointReal_of_isConnected {ι : Type*} {l : Filter ι} [l.NeBot] :
    ¬ ∃ K : ι → NonemptyCompacts ℝ,
        (∀ᶠ i in l, IsConnected (K i : Set ℝ)) ∧
          Tendsto K l (𝓝 ({0} ⊔ {1} : NonemptyCompacts ℝ)) := by
  rintro ⟨K, hconn, htend⟩
  exact not_isConnected_twoPointReal (isConnected_of_tendsto hconn htend)

end RealWitnesses

end TopologicalSpace.NonemptyCompacts

section CoveringWitnesses

/-- Positive proper-covering witness: the doubling endomorphism `z ↦ (2 : ℕ) • z` on
`AddCircle (1 : ℝ)` is a non-injective local homeomorphism and a proper map, hence a surjective
finite-fiber covering map. -/
theorem AddCircle.isProperMap_and_isCoveringMap_two_nsmul :
    let f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := fun z ↦ (2 : ℕ) • z
    IsLocalHomeomorph f ∧ IsProperMap f ∧ IsCoveringMap f ∧ Surjective f ∧
      (∀ z, Finite (f ⁻¹' {z})) ∧ ¬ Injective f := by
  intro f
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hcov_aux : IsCoveringMap f :=
    (AddCircle.isAddQuotientCoveringMap_nsmul (1 : ℝ) (n := 2) (by norm_num))
      |>.toMultiplicative.isCoveringMap
  have hloc : IsLocalHomeomorph f := hcov_aux.isLocalHomeomorph
  have hprop : IsProperMap f := hcov_aux.continuous.isProperMap
  have hcov : IsCoveringMap f := hloc.isCoveringMap_of_isProperMap hprop
  have hnot_inj : ¬ Injective f := by
    intro hinj
    have h0 : f (0 : AddCircle (1 : ℝ)) = 0 := smul_zero 2
    have hhalf : f (↑(1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      change (2 : ℕ) • (↑(1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [← AddCircle.coe_nsmul, show (2 : ℕ) • (1 / 2 : ℝ) = 1 by norm_num,
        AddCircle.coe_period]
    have heq : (0 : AddCircle (1 : ℝ)) = ↑(1 / 2 : ℝ) := hinj (h0.trans hhalf.symm)
    rw [← AddCircle.coe_zero (1 : ℝ)] at heq
    have h0_mem : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
    have hhalf_mem : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨by norm_num, by norm_num⟩
    have hreal : (0 : ℝ) = 1 / 2 :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico h0_mem hhalf_mem).mp heq
    norm_num at hreal
  exact ⟨hloc, hprop, hcov, hloc.surjective_of_isProperMap hprop,
    hloc.finite_fiber_of_isProperMap hprop, hnot_inj⟩

/-- Negative properness witness: the open-interval inclusion `Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ`
is not a proper map. -/
theorem not_isProperMap_subtypeVal_Ioo_zero_one :
    ¬ IsProperMap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) := by
  intro hprop
  have hclosed : IsClosed (Set.range (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)) :=
    hprop.isClosedMap.isClosed_range
  rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq] at hclosed
  have h0_cl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  rw [hclosed.closure_eq] at h0_cl
  exact lt_irrefl (0 : ℝ) h0_cl.1

/-- Sharpness witness for properness in `IsLocalHomeomorph.isCoveringMap_of_isProperMap`: the open
inclusion `Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ` is a local homeomorphism between Hausdorff locally
compact spaces that fails both `IsProperMap` and `IsCoveringMap`. -/
theorem isLocalHomeomorph_and_not_isCoveringMap_subtypeVal_Ioo_zero_one :
    IsLocalHomeomorph (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) ∧
      ¬ IsProperMap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) ∧
      ¬ IsCoveringMap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) := by
  refine ⟨isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph,
    not_isProperMap_subtypeVal_Ioo_zero_one, fun hcov ↦ ?_⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.range (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩
  have h0 : (0 : ℝ) ∈ Set.range (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) :=
    hcov.mem_range_of_joined (PathConnectedSpace.joined (1 / 2 : ℝ) 0) hhalf
  rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq] at h0
  exact lt_irrefl (0 : ℝ) h0.1

end CoveringWitnesses
