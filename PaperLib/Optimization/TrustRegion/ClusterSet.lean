module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cluster-Point Sets and Ostrowski's Connectedness Theorem

Reusable Layer 3 infrastructure for sequential cluster-point sets (`Optimization.clusterSet`) and
Ostrowski's connectedness theorem on topological, Hausdorff, pseudometric, metric, proper, and
normed spaces:

- **Cluster-point set (`clusterSet`)**: closedness in arbitrary topological spaces, congruence
  under eventual equality, closed-set containment, singleton collapse for convergent sequences in
  Hausdorff spaces, and compact-containment properties (nonemptiness, compactness, eventual entry
  into open supersets, and vanishing point-to-set distance `Metric.infDist (x k) (clusterSet x)`).
- **Ostrowski's connectedness theorem** (Ostrowski 1966, Ch. 26): any sequence eventually lying in
  a compact subset of a metric space with vanishing successive step lengths
  `dist (x (k + 1)) (x k) → 0` has a connected (and compact) cluster-point set; bounded sequences
  in proper metric and normed spaces satisfy the same conclusion, and an isolated cluster point
  forces collapse to a singleton and full-sequence convergence.
- **Concrete `[Nontrivial]` witnesses on `ℝ`**: harmonic singleton witness `1 / (k + 1)`,
  non-singleton continuum witness `Real.sin (Real.log (k + 1))` with cluster set `[-1, 1]`, and
  alternating `(-1) ^ k` sharpness counterexample with disconnected cluster set `{-1, 1}`.

## Main declarations

- `clusterSet`, `clusterSet_def`, `mem_clusterSet_iff`, `clusterSet_congr`, `isClosed_clusterSet`,
  `clusterSet_subset_of_eventually_mem`, `clusterSet_nonempty_of_isCompact`,
  `eventually_mem_of_isOpen_clusterSet_subset`, `clusterSet_eq_singleton_of_tendsto`,
  `isCompact_clusterSet_of_isCompact`, `clusterSet_eq_singleton_iff_tendsto_of_isCompact`,
  `tendsto_infDist_clusterSet_zero_of_isCompact`, `clusterSet_nonempty_of_isBounded_properSpace`,
  `isCompact_clusterSet_of_isBounded_properSpace`,
  `tendsto_infDist_clusterSet_zero_of_isBounded_properSpace`.
- `isConnected_clusterSet_of_isCompact_of_tendsto_dist_succ`,
  `isConnected_clusterSet_of_isBounded_properSpace`,
  `eq_singleton_and_tendsto_of_isolated_mem_clusterSet`,
  `eq_singleton_and_tendsto_of_isolated_mem_clusterSet_properSpace`,
  `isConnected_clusterSet_of_isCompact_of_tendsto_norm_sub_succ`,
  `isConnected_clusterSet_of_isBounded_normed_properSpace`,
  `eq_singleton_and_tendsto_of_isolated_mem_clusterSet_normed_properSpace`.
- `clusterSet_harmonic_eq_singleton`, `isCompact_and_isConnected_clusterSet_harmonic`,
  `tendsto_dist_succ_sin_log_zero`, `clusterSet_sin_log_eq_Icc`, `isConnected_clusterSet_sin_log`,
  `sin_log_nonSingleton_connected_witness`, `clusterSet_neg_one_pow_eq`,
  `not_isConnected_clusterSet_neg_one_pow`, `neg_one_pow_ostrowski_sharpness_witness`.

## References

* Mario González, Andrés Almansa, Mauricio Delbracio, Pablo Musé, Pauline Tan, *Solving Inverse
  Problems by Joint Posterior Maximization with a VAE Prior*, arXiv:1911.06379 (2019) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Optimization

/-! ### Cluster-point sets and compact containment -/

section ClusterSetTopological

variable {X : Type*} [TopologicalSpace X]

/-- The set of sequential cluster points (limit points along `Filter.atTop`) of `x : ℕ → X`. -/
def clusterSet (x : ℕ → X) : Set X := {y | MapClusterPt y atTop x}

/-- Definitional equality unfolding `Optimization.clusterSet`. -/
lemma clusterSet_def (x : ℕ → X) : clusterSet x = {y | MapClusterPt y atTop x} := rfl

/-- Membership characterization for `Optimization.clusterSet`. -/
@[simp, grind =]
lemma mem_clusterSet_iff {x : ℕ → X} {y : X} : y ∈ clusterSet x ↔ MapClusterPt y atTop x := Iff.rfl

/-- The cluster-point set is invariant under eventual equality of sequences. -/
theorem clusterSet_congr {x y : ℕ → X} (hxy : x =ᶠ[atTop] y) : clusterSet x = clusterSet y :=
  Set.ext fun _ ↦ hxy.mapClusterPt_iff

/-- The cluster-point set of any sequence in a topological space is closed. -/
theorem isClosed_clusterSet (x : ℕ → X) : IsClosed (clusterSet x) :=
  isClosed_setOfPred_clusterPt (f := map x atTop)

/-- If a sequence eventually lies in a closed set `K`, then its cluster-point set lies in `K`. -/
theorem clusterSet_subset_of_eventually_mem {x : ℕ → X} {K : Set X}
    (hK : IsClosed K) (hmem : ∀ᶠ k in atTop, x k ∈ K) : clusterSet x ⊆ K :=
  fun _ hy ↦ hK.mem_of_mapClusterPt hy hmem

/-- If a sequence eventually lies in a compact set `K`, then its cluster-point set is nonempty. -/
theorem clusterSet_nonempty_of_isCompact {x : ℕ → X} {K : Set X}
    (hK : IsCompact K) (hmem : ∀ᶠ k in atTop, x k ∈ K) : (clusterSet x).Nonempty :=
  let ⟨y, _, hy⟩ := hK.exists_mapClusterPt_of_frequently hmem.frequently
  ⟨y, hy⟩

/-- If a sequence eventually lies in a compact set `K` and `U` is an open set containing
`clusterSet x`, then the sequence eventually lies in `U`. -/
theorem eventually_mem_of_isOpen_clusterSet_subset {x : ℕ → X} {K U : Set X}
    (hK : IsCompact K) (hmem : ∀ᶠ k in atTop, x k ∈ K) (hU : IsOpen U)
    (hsub : clusterSet x ⊆ U) : ∀ᶠ k in atTop, x k ∈ U :=
  (hK.tendsto_nhdsSet_of_mapClusterPt hmem fun _ _ hy ↦ hy) (hU.mem_nhdsSet.mpr hsub)

end ClusterSetTopological

section ClusterSetT2

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- In a Hausdorff space, the cluster-point set of a sequence converging to `xStar` is `{xStar}`.
-/
theorem clusterSet_eq_singleton_of_tendsto {x : ℕ → X} {xStar : X}
    (hlim : Tendsto x atTop (𝓝 xStar)) : clusterSet x = {xStar} := by
  ext y
  simp only [mem_clusterSet_iff, mem_singleton_iff]
  exact ⟨fun hy ↦ eq_of_nhds_neBot (hy.clusterPt.mono hlim), fun h ↦ h ▸ hlim.mapClusterPt⟩

/-- In a Hausdorff space, if a sequence eventually lies in a compact set `K`, then its
cluster-point set is compact. -/
theorem isCompact_clusterSet_of_isCompact {x : ℕ → X} {K : Set X}
    (hK : IsCompact K) (hmem : ∀ᶠ k in atTop, x k ∈ K) : IsCompact (clusterSet x) :=
  hK.of_isClosed_subset (isClosed_clusterSet x)
    (clusterSet_subset_of_eventually_mem hK.isClosed hmem)

/-- In a Hausdorff space, for a sequence eventually lying in a compact set `K`, having singleton
cluster-point set `{xStar}` is equivalent to converging to `xStar`. -/
theorem clusterSet_eq_singleton_iff_tendsto_of_isCompact {x : ℕ → X} {K : Set X} {xStar : X}
    (hK : IsCompact K) (hmem : ∀ᶠ k in atTop, x k ∈ K) :
    clusterSet x = {xStar} ↔ Tendsto x atTop (𝓝 xStar) :=
  ⟨fun hEq ↦ hK.tendsto_nhds_of_unique_mapClusterPt hmem fun _ _ hy ↦
      mem_singleton_iff.mp (hEq ▸ hy),
    clusterSet_eq_singleton_of_tendsto⟩

end ClusterSetT2

section ClusterSetMetric

/-- If a sequence in a pseudometric space eventually lies in a compact set `K`, then its distance
to `clusterSet x` converges to `0`. (By `clusterSet_nonempty_of_isCompact`, `clusterSet x` is
nonempty, so `Metric.infDist` never hits its empty-set default.) -/
theorem tendsto_infDist_clusterSet_zero_of_isCompact {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} {K : Set X} (hK : IsCompact K) (hmem : ∀ᶠ k in atTop, x k ∈ K) :
    Tendsto (fun k ↦ Metric.infDist (x k) (clusterSet x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let U : Set X := {z | Metric.infDist z (clusterSet x) < ε}
  have hU : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have hsub : clusterSet x ⊆ U := fun y hy ↦ by
    simpa [U, Metric.infDist_zero_of_mem hy] using hε
  exact (eventually_mem_of_isOpen_clusterSet_subset hK hmem hU hsub).mono fun k hk ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]; exact hk

private lemma exists_isCompact_closedBall_of_isBounded {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x)) :
    ∃ K : Set X, IsCompact K ∧ ∀ᶠ k in atTop, x k ∈ K :=
  let ⟨C, hC⟩ := hbdd.subset_closedBall (x 0)
  ⟨Metric.closedBall (x 0) C, isCompact_closedBall (x 0) C,
    Eventually.of_forall fun k ↦ hC (mem_range_self k)⟩

/-- Every bounded sequence in a proper metric space has a nonempty cluster-point set. -/
theorem clusterSet_nonempty_of_isBounded_properSpace {X : Type*} [MetricSpace X] [ProperSpace X]
    {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x)) : (clusterSet x).Nonempty :=
  let ⟨_, hK, hmem⟩ := exists_isCompact_closedBall_of_isBounded hbdd
  clusterSet_nonempty_of_isCompact hK hmem

/-- Every bounded sequence in a proper metric space has a compact cluster-point set. -/
theorem isCompact_clusterSet_of_isBounded_properSpace {X : Type*} [MetricSpace X] [ProperSpace X]
    {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x)) : IsCompact (clusterSet x) :=
  let ⟨_, hK, hmem⟩ := exists_isCompact_closedBall_of_isBounded hbdd
  isCompact_clusterSet_of_isCompact hK hmem

/-- For any bounded sequence in a proper metric space, the distance `Metric.infDist (x k)` to
`clusterSet x` tends to `0`. -/
theorem tendsto_infDist_clusterSet_zero_of_isBounded_properSpace {X : Type*} [MetricSpace X]
    [ProperSpace X] {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x)) :
    Tendsto (fun k ↦ Metric.infDist (x k) (clusterSet x)) atTop (𝓝 0) :=
  let ⟨_, hK, hmem⟩ := exists_isCompact_closedBall_of_isBounded hbdd
  tendsto_infDist_clusterSet_zero_of_isCompact hK hmem

end ClusterSetMetric

/-! ### Ostrowski's connectedness theorem -/

section OstrowskiConnectedness

variable {X : Type*} [MetricSpace X]

/-- **Ostrowski's connectedness theorem** (Ostrowski 1966, Ch. 26): if a sequence `x : ℕ → X` in a
metric space eventually lies in a compact set `K` and satisfies `dist (x (k + 1)) (x k) → 0`, then
its cluster-point set `clusterSet x` is connected (and nonempty and compact). -/
theorem isConnected_clusterSet_of_isCompact_of_tendsto_dist_succ {x : ℕ → X} {K : Set X}
    (hK : IsCompact K) (hmem : ∀ᶠ k in atTop, x k ∈ K)
    (hstep : Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0)) :
    IsConnected (clusterSet x) := by
  refine ⟨clusterSet_nonempty_of_isCompact hK hmem, ?_⟩
  intro U V hU hV hcover hCU hCV
  by_contra hdisj
  let A : Set X := clusterSet x ∩ U
  let B : Set X := clusterSet x ∩ V
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun z hzA hzB ↦
    hdisj ⟨z, hzA.1, hzA.2, hzB.2⟩
  have hA_eq : A = clusterSet x ∩ Vᶜ := Set.ext fun z ↦
    ⟨fun ⟨hzC, hzU⟩ ↦ ⟨hzC, fun hzV ↦ hdisj ⟨z, hzC, hzU, hzV⟩⟩, fun ⟨hzC, hzV⟩ ↦
      (hcover hzC).elim (fun hzU ↦ ⟨hzC, hzU⟩) (fun hzV' ↦ absurd hzV' hzV)⟩
  have hB_eq : B = clusterSet x ∩ Uᶜ := Set.ext fun z ↦
    ⟨fun ⟨hzC, hzV⟩ ↦ ⟨hzC, fun hzU ↦ hdisj ⟨z, hzC, hzU, hzV⟩⟩, fun ⟨hzC, hzU⟩ ↦
      (hcover hzC).elim (fun hzU' ↦ absurd hzU' hzU) (fun hzV ↦ ⟨hzC, hzV⟩)⟩
  have hA_comp : IsCompact A := hA_eq ▸
    (isCompact_clusterSet_of_isCompact hK hmem).of_isClosed_subset
      ((isClosed_clusterSet x).inter hV.isClosed_compl) inter_subset_left
  have hB_closed : IsClosed B := hB_eq ▸ (isClosed_clusterSet x).inter hU.isClosed_compl
  obtain ⟨r, hr_pos, hsep_edist⟩ := Metric.exists_pos_forall_lt_edist hA_comp hB_closed hAB_disj
  let δ : ℝ := r
  have hδ : 0 < δ := NNReal.coe_pos.mpr hr_pos
  have hsep : ∀ a ∈ A, ∀ b ∈ B, δ < dist a b := fun a ha b hb ↦ by
    by_contra hle; push Not at hle
    exact (hsep_edist a ha b hb).not_ge
      (by simpa [edist_dist, δ] using ENNReal.ofReal_le_ofReal hle)
  let U' : Set X := {z | Metric.infDist z A < δ / 3}
  let V' : Set X := {z | Metric.infDist z B < δ / 3}
  have hδ3 : 0 < δ / 3 := by linarith
  have hU'_open : IsOpen U' := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have hV'_open : IsOpen V' := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have hA_sub : A ⊆ U' := fun _ ha ↦ by simpa [U', Metric.infDist_zero_of_mem ha] using hδ3
  have hB_sub : B ⊆ V' := fun _ hb ↦ by simpa [V', Metric.infDist_zero_of_mem hb] using hδ3
  have hC_sub : clusterSet x ⊆ U' ∪ V' := fun z hz ↦
    (hcover hz).elim (fun hzU ↦ Or.inl (hA_sub ⟨hz, hzU⟩)) (fun hzV ↦ Or.inr (hB_sub ⟨hz, hzV⟩))
  have hUV'_sep : ∀ u ∈ U', ∀ v ∈ V', δ / 3 < dist u v := by
    intro u hu v hv
    obtain ⟨a, haA, hua⟩ := (Metric.infDist_lt_iff hCU).mp hu
    obtain ⟨b, hbB, hvb⟩ := (Metric.infDist_lt_iff hCV).mp hv
    have hab := hsep a haA b hbB
    have htri1 := dist_triangle a u b; rw [dist_comm a u] at htri1
    linarith [dist_triangle u v b]
  have hev_UV' :=
    eventually_mem_of_isOpen_clusterSet_subset hK hmem (hU'_open.union hV'_open) hC_sub
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_UV'.and (hstep (Iio_mem_nhds hδ3)))
  obtain ⟨a₀, ha₀A⟩ := hCU; obtain ⟨b₀, hb₀B⟩ := hCV
  obtain ⟨m, hmN, hmU'⟩ :=
    (Filter.frequently_atTop.mp (ha₀A.1.frequently (hU'_open.mem_nhds (hA_sub ha₀A)))) N
  obtain ⟨n, hnm, hnV'⟩ :=
    (Filter.frequently_atTop.mp (hb₀B.1.frequently (hV'_open.mem_nhds (hB_sub hb₀B)))) m
  have hstay : ∀ d : ℕ, x (m + d) ∈ U' := by
    intro d; induction d with
    | zero => rw [Nat.add_zero]; exact hmU'
    | succ d ih =>
      rcases (hN (m + d + 1) (by omega)).1 with hU1 | hV1
      · simpa [Nat.add_assoc] using hU1
      · have hgt := hUV'_sep (x (m + d)) ih (x (m + d + 1)) hV1
        have hst : dist (x (m + d + 1)) (x (m + d)) < δ / 3 := (hN (m + d) (by omega)).2
        rw [dist_comm] at hgt; linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hcontra := hUV'_sep (x (m + d)) (hstay d) (x (m + d)) hnV'
  rw [dist_self] at hcontra; linarith

/-- **Ostrowski's connectedness theorem in a proper metric space**: if `x : ℕ → X` is bounded and
`dist (x (k + 1)) (x k) → 0`, then `clusterSet x` is connected (and compact by
`isCompact_clusterSet_of_isBounded_properSpace`). -/
theorem isConnected_clusterSet_of_isBounded_properSpace [ProperSpace X] {x : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range x))
    (hstep : Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0)) :
    IsConnected (clusterSet x) :=
  let ⟨_, hK, hmem⟩ := exists_isCompact_closedBall_of_isBounded hbdd
  isConnected_clusterSet_of_isCompact_of_tendsto_dist_succ hK hmem hstep

/-- **Isolated cluster-point corollary of Ostrowski's connectedness theorem**: if `x : ℕ → X`
eventually lies in a compact set `K`, satisfies `dist (x (k + 1)) (x k) → 0`, and `xStar` is an
isolated point of `clusterSet x`, then `clusterSet x = {xStar}` and `x` converges to `xStar`. -/
theorem eq_singleton_and_tendsto_of_isolated_mem_clusterSet {x : ℕ → X} {K : Set X} {xStar : X}
    (hK : IsCompact K) (hmem : ∀ᶠ k in atTop, x k ∈ K)
    (hstep : Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0))
    (hxStar : xStar ∈ clusterSet x) (hisol : ∃ U ∈ 𝓝 xStar, U ∩ clusterSet x ⊆ {xStar}) :
    clusterSet x = {xStar} ∧ Tendsto x atTop (𝓝 xStar) := by
  have hconn := isConnected_clusterSet_of_isCompact_of_tendsto_dist_succ hK hmem hstep
  obtain ⟨U, hU_nhds, hU_sub⟩ := hisol
  obtain ⟨V, hVU, hV_open, hxStar_V⟩ := mem_nhds_iff.mp hU_nhds
  let W : Set X := ({xStar} : Set X)ᶜ
  have hcover : clusterSet x ⊆ V ∪ W :=
    fun y _ ↦ (em (y = xStar)).elim (fun h ↦ Or.inl (h ▸ hxStar_V)) Or.inr
  have hCW_empty : ¬ (clusterSet x ∩ W).Nonempty := fun hCW ↦ by
    obtain ⟨y, hyC, hyV, hyW⟩ := hconn.isPreconnected V W hV_open isClosed_singleton.isOpen_compl
      hcover ⟨xStar, hxStar, hxStar_V⟩ hCW
    exact hyW (mem_singleton_iff.mp (hU_sub ⟨hVU hyV, hyC⟩))
  have hEq : clusterSet x = {xStar} := Set.ext fun y ↦
    ⟨fun hyC ↦ by_contra fun hne ↦ hCW_empty ⟨y, hyC, hne⟩,
      fun hy ↦ (mem_singleton_iff.mp hy) ▸ hxStar⟩
  exact ⟨hEq, (clusterSet_eq_singleton_iff_tendsto_of_isCompact hK hmem).mp hEq⟩

/-- **Isolated cluster-point corollary in a proper metric space**: a bounded sequence with
`dist (x (k + 1)) (x k) → 0` and an isolated cluster point `xStar` has `clusterSet x = {xStar}`
and converges to `xStar`. -/
theorem eq_singleton_and_tendsto_of_isolated_mem_clusterSet_properSpace [ProperSpace X]
    {x : ℕ → X} {xStar : X} (hbdd : Bornology.IsBounded (Set.range x))
    (hstep : Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0))
    (hxStar : xStar ∈ clusterSet x) (hisol : ∃ U ∈ 𝓝 xStar, U ∩ clusterSet x ⊆ {xStar}) :
    clusterSet x = {xStar} ∧ Tendsto x atTop (𝓝 xStar) :=
  let ⟨_, hK, hmem⟩ := exists_isCompact_closedBall_of_isBounded hbdd
  eq_singleton_and_tendsto_of_isolated_mem_clusterSet hK hmem hstep hxStar hisol

end OstrowskiConnectedness

section OstrowskiConnectednessNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- **Ostrowski's connectedness theorem in a normed additive group**, with step condition
`‖x (k + 1) - x k‖ → 0`. -/
theorem isConnected_clusterSet_of_isCompact_of_tendsto_norm_sub_succ {x : ℕ → E} {K : Set E}
    (hK : IsCompact K) (hmem : ∀ᶠ k in atTop, x k ∈ K)
    (hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    IsConnected (clusterSet x) :=
  isConnected_clusterSet_of_isCompact_of_tendsto_dist_succ hK hmem
    (by simpa only [← dist_eq_norm] using hstep)

/-- **Ostrowski's connectedness theorem in a proper normed additive group** (e.g.,
finite-dimensional real normed spaces), with step condition `‖x (k + 1) - x k‖ → 0`. -/
theorem isConnected_clusterSet_of_isBounded_normed_properSpace [ProperSpace E] {x : ℕ → E}
    (hbdd : Bornology.IsBounded (Set.range x))
    (hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    IsConnected (clusterSet x) :=
  isConnected_clusterSet_of_isBounded_properSpace hbdd
    (by simpa only [← dist_eq_norm] using hstep)

/-- **Isolated cluster-point corollary in a proper normed additive group**, with step condition
`‖x (k + 1) - x k‖ → 0`. -/
theorem eq_singleton_and_tendsto_of_isolated_mem_clusterSet_normed_properSpace [ProperSpace E]
    {x : ℕ → E} {xStar : E} (hbdd : Bornology.IsBounded (Set.range x))
    (hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0))
    (hxStar : xStar ∈ clusterSet x)
    (hisol : ∃ U ∈ 𝓝 xStar, U ∩ clusterSet x ⊆ {xStar}) :
    clusterSet x = {xStar} ∧ Tendsto x atTop (𝓝 xStar) :=
  eq_singleton_and_tendsto_of_isolated_mem_clusterSet_properSpace hbdd
    (by simpa only [← dist_eq_norm] using hstep) hxStar hisol

end OstrowskiConnectednessNormed

/-! ### Concrete `[Nontrivial]` witnesses on `ℝ` -/

section Witnesses

private lemma neg_one_pow_mem_pair (k : ℕ) : (-1 : ℝ) ^ k = -1 ∨ (-1 : ℝ) ^ k = 1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · right; rw [← two_mul, pow_mul]; norm_num
  · left; rw [pow_succ, pow_mul]; norm_num

private lemma abs_sin_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |Real.sin (Real.log b) - Real.sin (Real.log a)| ≤ (b - a) / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  calc
    |Real.sin (Real.log b) - Real.sin (Real.log a)|
        ≤ |Real.log b - Real.log a| := Real.abs_sin_sub_sin_le _ _
    _ = Real.log b - Real.log a := abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab))
    _ = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
    _ ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    _ = (b - a) / a := div_sub_one ha.ne'

/-- Positive singleton witness on `ℝ`: the harmonic sequence `1 / (k + 1)` has cluster-point set
`{0}`. -/
theorem clusterSet_harmonic_eq_singleton :
    clusterSet (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) = {0} :=
  clusterSet_eq_singleton_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat

/-- The cluster-point set of `1 / (k + 1)` is compact and connected. -/
theorem isCompact_and_isConnected_clusterSet_harmonic :
    IsCompact (clusterSet (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))) ∧
    IsConnected (clusterSet (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))) := by
  rw [clusterSet_harmonic_eq_singleton]
  exact ⟨isCompact_singleton, isConnected_singleton⟩

/-- The oscillating sequence `k ↦ Real.sin (Real.log (k + 1))` has vanishing successive step
lengths on `ℝ`. -/
theorem tendsto_dist_succ_sin_log_zero :
    Tendsto (fun k : ℕ ↦ dist (Real.sin (Real.log (((k + 1 : ℕ) : ℝ) + 1)))
      (Real.sin (Real.log ((k : ℝ) + 1)))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
  rw [hcast, Real.dist_eq]
  have h := abs_sin_log_sub_le (a := (k : ℝ) + 1) (b := (k : ℝ) + 2) (by positivity) (by linarith)
  simpa [show ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 by ring] using h

/-- The cluster-point set of `k ↦ Real.sin (Real.log (k + 1))` is the entire interval `[-1, 1]`.
-/
theorem clusterSet_sin_log_eq_Icc :
    clusterSet (fun k : ℕ ↦ Real.sin (Real.log ((k : ℝ) + 1))) = Set.Icc (-1 : ℝ) 1 := by
  let x : ℕ → ℝ := fun k ↦ Real.sin (Real.log ((k : ℝ) + 1))
  refine Set.Subset.antisymm (clusterSet_subset_of_eventually_mem isClosed_Icc
      (Eventually.of_forall fun _ ↦ Real.sin_mem_Icc _)) fun y hy ↦ ?_
  let θ : ℝ := Real.arcsin y
  let a : ℕ → ℝ := fun m ↦ Real.exp (2 * Real.pi * (m : ℝ) + θ)
  let φ : ℕ → ℕ := fun m ↦ ⌊a m⌋₊
  have ha_top : Tendsto a atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop).atTop_add
        tendsto_const_nhds)
  have hsub : Tendsto (fun m : ℕ ↦ x (φ m)) atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ha_top)
    have ham_pos : 0 < a m := Real.exp_pos _
    have hlt : a m < (φ m : ℝ) + 1 := Nat.lt_floor_add_one (a m)
    have hle : (φ m : ℝ) + 1 - a m ≤ 1 := by linarith [Nat.floor_le ham_pos.le]
    have hsin_eq : Real.sin (Real.log (a m)) = y := by
      rw [Real.log_exp, show 2 * Real.pi * (m : ℝ) + θ = θ + (m : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_arcsin' hy]
    rw [Real.dist_eq, ← hsin_eq]
    exact (abs_sin_log_sub_le ham_pos hlt.le).trans (div_le_div_of_nonneg_right hle ham_pos.le)
  exact hsub.mapClusterPt.of_comp (tendsto_nat_floor_atTop.comp ha_top)

/-- Connectedness of the cluster-point set of `k ↦ Real.sin (Real.log (k + 1))`, deduced directly
from Ostrowski's connectedness theorem. -/
theorem isConnected_clusterSet_sin_log :
    IsConnected (clusterSet (fun k : ℕ ↦ Real.sin (Real.log ((k : ℝ) + 1)))) :=
  isConnected_clusterSet_of_isCompact_of_tendsto_dist_succ isCompact_Icc
    (Eventually.of_forall fun _ ↦ Real.sin_mem_Icc _) tendsto_dist_succ_sin_log_zero

/-- Positive non-singleton connected witness on `[-1, 1]`: `k ↦ Real.sin (Real.log (k + 1))`
stays in the compact interval `[-1, 1]`, has vanishing steps, and has a compact connected
cluster-point set equal to `[-1, 1]` containing two distinct points `-1 ≠ 1`. -/
theorem sin_log_nonSingleton_connected_witness :
    let x : ℕ → ℝ := fun k ↦ Real.sin (Real.log ((k : ℝ) + 1))
    (∀ k : ℕ, x k ∈ Set.Icc (-1 : ℝ) 1) ∧
    Tendsto (fun k : ℕ ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
    IsCompact (clusterSet x) ∧
    IsConnected (clusterSet x) ∧
    clusterSet x = Set.Icc (-1 : ℝ) 1 ∧
    (-1 : ℝ) ∈ clusterSet x ∧
    (1 : ℝ) ∈ clusterSet x := by
  refine ⟨fun _ ↦ Real.sin_mem_Icc _, tendsto_dist_succ_sin_log_zero,
    isCompact_clusterSet_of_isCompact isCompact_Icc
      (Eventually.of_forall fun _ ↦ Real.sin_mem_Icc _),
    isConnected_clusterSet_sin_log, clusterSet_sin_log_eq_Icc, ?_, ?_⟩
  · rw [clusterSet_sin_log_eq_Icc]; norm_num
  · rw [clusterSet_sin_log_eq_Icc]; norm_num

/-- The alternating sequence `(-1 : ℝ) ^ k` has cluster-point set `{-1, 1}`. -/
theorem clusterSet_neg_one_pow_eq :
    clusterSet (fun k : ℕ ↦ (-1 : ℝ) ^ k) = {-1, 1} := by
  refine Set.Subset.antisymm
    (clusterSet_subset_of_eventually_mem ((isClosed_singleton (x := (-1 : ℝ))).union
      isClosed_singleton) (Eventually.of_forall neg_one_pow_mem_pair)) ?_
  rintro y (rfl | rfl)
  · have hsub : Tendsto (fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m + 1)) atTop (𝓝 (-1 : ℝ)) := by
      simp [pow_succ, pow_mul]
    exact hsub.mapClusterPt.of_comp (Filter.tendsto_atTop_mono
      (fun m : ℕ ↦ (by dsimp; omega : id m ≤ 2 * m + 1)) tendsto_id)
  · have hsub : Tendsto (fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m)) atTop (𝓝 (1 : ℝ)) := by simp [pow_mul]
    exact hsub.mapClusterPt.of_comp (Filter.tendsto_atTop_mono
      (fun m : ℕ ↦ (by dsimp; omega : id m ≤ 2 * m)) tendsto_id)

/-- The cluster-point set `{-1, 1}` of `(-1 : ℝ) ^ k` is not connected. -/
theorem not_isConnected_clusterSet_neg_one_pow :
    ¬ IsConnected (clusterSet (fun k : ℕ ↦ (-1 : ℝ) ^ k)) := by
  rw [clusterSet_neg_one_pow_eq]
  intro hconn
  have hcover : ({-1, 1} : Set ℝ) ⊆ Iio 0 ∪ Ioi 0 := by
    rintro z (rfl | rfl)
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)
  obtain ⟨z, _, hz1, hz2⟩ := hconn.isPreconnected (Iio 0) (Ioi 0) isOpen_Iio isOpen_Ioi hcover
    ⟨-1, Or.inl rfl, by norm_num⟩ ⟨1, Or.inr rfl, by norm_num⟩
  exact absurd (lt_trans hz2 hz1) (lt_irrefl 0)

/-- Negative sharpness witness for Ostrowski's connectedness theorem: `(-1 : ℝ) ^ k` remains in the
compact interval `[-1, 1]` and has cluster-point set `{-1, 1}`, yet `clusterSet` is disconnected
because `dist (x (k + 1)) (x k) = 2` does not tend to `0`. -/
theorem neg_one_pow_ostrowski_sharpness_witness :
    let x : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k
    IsCompact (Set.Icc (-1 : ℝ) 1) ∧
    (∀ k : ℕ, x k ∈ Set.Icc (-1 : ℝ) 1) ∧
    clusterSet x = {-1, 1} ∧
    ¬ IsConnected (clusterSet x) ∧
    (∀ k : ℕ, dist (x (k + 1)) (x k) = 2) := by
  refine ⟨isCompact_Icc, fun k ↦ ?_, clusterSet_neg_one_pow_eq,
    not_isConnected_clusterSet_neg_one_pow, fun k ↦ ?_⟩
  · dsimp only; rcases neg_one_pow_mem_pair k with h | h <;> rw [h] <;> norm_num
  · dsimp only; rw [Real.dist_eq, pow_succ]
    rcases neg_one_pow_mem_pair k with h | h <;> rw [h] <;> norm_num

end Witnesses

end Optimization
