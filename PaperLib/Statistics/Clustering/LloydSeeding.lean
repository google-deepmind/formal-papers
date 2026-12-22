module

public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Directed Quasi-Metrics, Tie-Preserving Lloyd Iteration, and $k$-Means++ Seeding

Foundational definitions and finite-termination / seeding-support lemmas for asymmetric
quasi-metric $k$-means clustering over arbitrary (possibly infinite) ambient spaces `V`:
directed quasi-metric axioms and pseudometric specialization, multi-center objective bridged to
`ProbabilityTheory.genCVTEnergy`, tie-preserving Lloyd alternating minimization with strict
descent on change and finite termination in at most `k ^ S.card` steps, adaptive $D$-sampling
(`dSamplePMF`), recursive $k$-means++ center seeding (`kmeansPPCentersPMF`), finite-support
expectation (`pmfFinsetExpectation` / `pmfExpectation`), and Markov probability recovery.

## Main declarations

- `ProbabilityTheory.IsDirectedQuasiMetric`, `ProbabilityTheory.isDirectedQuasiMetric_dist_one`
- `ProbabilityTheory.multiCenterLoss`,
  `ProbabilityTheory.genCVTEnergy_voronoiCluster_genVoronoiAssign`
- `ProbabilityTheory.lloydCluster`, `ProbabilityTheory.lloydCentroids`,
  `ProbabilityTheory.lloydClusterStep`, `ProbabilityTheory.lloydClusterLoss`,
  `ProbabilityTheory.lloydClusterLoss_lloydClusterStep_le`,
  `ProbabilityTheory.lloydClusterLoss_lloydClusterStep_lt`, `ProbabilityTheory.lloydRun`,
  `ProbabilityTheory.lloydClusterStep_lloydRun_eq`,
  `ProbabilityTheory.isIndexedGenCVT_of_lloydClusterStep_eq`
- `ProbabilityTheory.uniformFinsetPMF`, `ProbabilityTheory.dSamplePMF`,
  `ProbabilityTheory.kmeansPPCentersPMF`, `ProbabilityTheory.support_kmeansPPCentersPMF_subset`,
  `ProbabilityTheory.support_kmeansPPCentersPMF_subset_piFinset`,
  `ProbabilityTheory.finite_support_kmeansPPCentersPMF`,
  `ProbabilityTheory.pmfFinsetExpectation`, `ProbabilityTheory.pmfExpectation`,
  `ProbabilityTheory.markov_recovery_of_pmfFinsetExpectation_lt`

## References

* Fabian Lenzen, Lena Weis, *Tropical $k$-means clustering for phylogenetic trees*,
  arXiv:2602.24095 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Section 1: Directed Quasi-Metrics and Multi-Center Objective -/

section DirectedQuasiMetric
variable {V G : Type*}

/-- Directed quasi-metric predicate with skewness `σ ≥ 1`. -/
def IsDirectedQuasiMetric (d : V → V → ℝ) (σ : ℝ) : Prop :=
  1 ≤ σ ∧ (∀ x, d x x = 0) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
    (∀ x y, d x y ≤ σ * d y x)

lemma isDirectedQuasiMetric_def (d : V → V → ℝ) (σ : ℝ) : IsDirectedQuasiMetric d σ =
    (1 ≤ σ ∧ (∀ x, d x x = 0) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
      (∀ x y, d x y ≤ σ * d y x)) := rfl

@[simp, grind =] lemma isDirectedQuasiMetric_iff (d : V → V → ℝ) (σ : ℝ) :
    IsDirectedQuasiMetric d σ ↔ 1 ≤ σ ∧ (∀ x, d x x = 0) ∧ (∀ x y, 0 ≤ d x y) ∧
      (∀ x y z, d x z ≤ d x y + d y z) ∧ (∀ x y, d x y ≤ σ * d y x) := Iff.rfl

lemma IsDirectedQuasiMetric.one_le {d : V → V → ℝ} {σ : ℝ} (h : IsDirectedQuasiMetric d σ) :
    1 ≤ σ := h.1

lemma IsDirectedQuasiMetric.pos {d : V → V → ℝ} {σ : ℝ} (h : IsDirectedQuasiMetric d σ) :
    0 < σ := lt_of_lt_of_le zero_lt_one h.one_le

lemma IsDirectedQuasiMetric.self {d : V → V → ℝ} {σ : ℝ} (h : IsDirectedQuasiMetric d σ)
    (x : V) : d x x = 0 := h.2.1 x

lemma IsDirectedQuasiMetric.nonneg {d : V → V → ℝ} {σ : ℝ} (h : IsDirectedQuasiMetric d σ)
    (x y : V) : 0 ≤ d x y := h.2.2.1 x y

lemma IsDirectedQuasiMetric.triangle {d : V → V → ℝ} {σ : ℝ} (h : IsDirectedQuasiMetric d σ)
    (x y z : V) : d x z ≤ d x y + d y z := h.2.2.2.1 x y z

lemma IsDirectedQuasiMetric.skew {d : V → V → ℝ} {σ : ℝ} (h : IsDirectedQuasiMetric d σ)
    (x y : V) : d x y ≤ σ * d y x := h.2.2.2.2 x y

lemma IsDirectedQuasiMetric.dist_le_add_skew {d : V → V → ℝ} {σ : ℝ}
    (h : IsDirectedQuasiMetric d σ) (x y a : V) : d x y ≤ d x a + σ * d y a :=
  (h.triangle x a y).trans (add_le_add le_rfl (h.skew a y))

/-- Every `PseudoMetricSpace` distance is a directed quasi-metric with skewness `1`. -/
theorem isDirectedQuasiMetric_dist_one [PseudoMetricSpace V] :
    IsDirectedQuasiMetric (dist : V → V → ℝ) 1 :=
  ⟨le_rfl, dist_self, fun _ _ ↦ dist_nonneg, dist_triangle, fun x y ↦ by rw [one_mul, dist_comm]⟩

/-- Multi-center clustering objective $\sum_{s \in S} \min_i d(s, c_i)$ over `S : Finset V`. -/
def multiCenterLoss (S : Finset V) (d : V → G → ℝ) {k : ℕ} (c : Fin k → G) [NeZero k] : ℝ :=
  ∑ s ∈ S, Finset.univ.inf' Finset.univ_nonempty (fun i ↦ d s (c i))

lemma multiCenterLoss_def (S : Finset V) (d : V → G → ℝ) {k : ℕ} (c : Fin k → G) [NeZero k] :
    multiCenterLoss S d c = ∑ s ∈ S, Finset.univ.inf' Finset.univ_nonempty (fun i ↦ d s (c i)) :=
  rfl

@[simp, grind =] lemma multiCenterLoss_apply (S : Finset V) (d : V → G → ℝ) {k : ℕ}
    (c : Fin k → G) [NeZero k] : multiCenterLoss S d c =
      ∑ s ∈ S, Finset.univ.inf' Finset.univ_nonempty (fun i ↦ d s (c i)) := rfl

lemma multiCenterLoss_empty (d : V → G → ℝ) {k : ℕ} (c : Fin k → G) [NeZero k] :
    multiCenterLoss (∅ : Finset V) d c = 0 := by simp [multiCenterLoss_apply]

lemma multiCenterLoss_nonneg {S : Finset V} {d : V → G → ℝ} {k : ℕ} {c : Fin k → G} [NeZero k]
    (hnn : ∀ s ∈ S, ∀ i, 0 ≤ d s (c i)) : 0 ≤ multiCenterLoss S d c :=
  Finset.sum_nonneg fun s hs ↦ Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ hnn s hs i

lemma multiCenterLoss_comp_equiv (S : Finset V) (d : V → G → ℝ) {k k' : ℕ} [NeZero k] [NeZero k']
    (c : Fin k → G) (e : Fin k' ≃ Fin k) : multiCenterLoss S d (c ∘ e) = multiCenterLoss S d c :=
  Finset.sum_congr rfl fun s _ ↦ le_antisymm
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (Finset.inf'_le (fun j ↦ d s (c (e j)))
      (Finset.mem_univ (e.symm i))).trans_eq (by simp))
    (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
      Finset.inf'_le (fun i ↦ d s (c i)) (Finset.mem_univ (e j)))

/-- Bridge identifying `genCVTEnergy` of the canonical Voronoi partition with `multiCenterLoss`. -/
theorem genCVTEnergy_voronoiCluster_genVoronoiAssign (S : Finset V) (d : V → G → ℝ) {k : ℕ}
    [NeZero k] (c : Fin k → G) : genCVTEnergy d Finset.univ
      (voronoiCluster S (genVoronoiAssign d c)) c = multiCenterLoss S d c := by
  classical
  have hpart := isClusterPartition_voronoiCluster (S := S) (C := (Finset.univ : Finset (Fin k)))
    (assign := genVoronoiAssign d c) fun _ _ ↦ Finset.mem_univ _
  calc genCVTEnergy d Finset.univ (voronoiCluster S (genVoronoiAssign d c)) c
      = ∑ j : Fin k, ∑ s ∈ voronoiCluster S (genVoronoiAssign d c) j,
          d s (c (genVoronoiAssign d c s)) := by
        simp only [genCVTEnergy_apply, genClusterLoss_apply]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s hs ↦ by
          rw [((mem_voronoiCluster_iff S (genVoronoiAssign d c) j s).mp hs).2]
    _ = ∑ s ∈ S, d s (c (genVoronoiAssign d c s)) := (hpart.sum_biUnion _).symm
    _ = multiCenterLoss S d c := Finset.sum_congr rfl fun s _ ↦ loss_genVoronoiAssign_eq_inf' d c s
end DirectedQuasiMetric

/-! ### Section 2: Tie-Preserving Lloyd Iteration and Finite Termination -/

section LloydClusterStep
variable {V G : Type*}

/-- Subset of `S` assigned to cluster `j : Fin k` under `assign : {s // s ∈ S} → Fin k`. -/
def lloydCluster (S : Finset V) {k : ℕ} (assign : {s // s ∈ S} → Fin k) (j : Fin k) : Finset V :=
  (S.attach.filter fun s ↦ assign s = j).map ⟨Subtype.val, Subtype.val_injective⟩

lemma lloydCluster_def (S : Finset V) {k : ℕ} (assign : {s // s ∈ S} → Fin k) :
    lloydCluster S assign = fun j ↦
      (S.attach.filter fun s ↦ assign s = j).map ⟨Subtype.val, Subtype.val_injective⟩ := rfl

@[simp, grind =] lemma lloydCluster_apply (S : Finset V) {k : ℕ}
    (assign : {s // s ∈ S} → Fin k) (j : Fin k) : lloydCluster S assign j =
      (S.attach.filter fun s ↦ assign s = j).map ⟨Subtype.val, Subtype.val_injective⟩ := rfl

lemma mem_lloydCluster_iff (S : Finset V) {k : ℕ} (assign : {s // s ∈ S} → Fin k) (j : Fin k)
    (x : V) : x ∈ lloydCluster S assign j ↔ ∃ hx : x ∈ S, assign ⟨x, hx⟩ = j := by
  simp only [lloydCluster_apply, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨s, hs, hval⟩ ↦ hval ▸ ⟨s.property, hs⟩, fun ⟨hx, ha⟩ ↦ ⟨⟨x, hx⟩, ha, rfl⟩⟩

lemma lloydCluster_subset (S : Finset V) {k : ℕ} (assign : {s // s ∈ S} → Fin k) (j : Fin k) :
    lloydCluster S assign j ⊆ S := fun x hx ↦ ((mem_lloydCluster_iff S assign j x).mp hx).1

lemma sum_lloydCluster {M : Type*} [AddCommMonoid M] (S : Finset V) {k : ℕ}
    (assign : {s // s ∈ S} → Fin k) (f : Fin k → V → M) :
    ∑ j : Fin k, ∑ x ∈ lloydCluster S assign j, f j x = ∑ s ∈ S.attach, f (assign s) s.val := calc
  ∑ j : Fin k, ∑ x ∈ lloydCluster S assign j, f j x
      = ∑ j : Fin k, ∑ s ∈ S.attach, (if assign s = j then f (assign s) s.val else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [lloydCluster_apply, Finset.sum_map, Finset.sum_filter]
          exact Finset.sum_congr rfl fun s _ ↦ by split_ifs with hs <;> simp [hs]
  _ = ∑ s ∈ S.attach, ∑ j : Fin k, (if assign s = j then f (assign s) s.val else 0) :=
      Finset.sum_comm
  _ = ∑ s ∈ S.attach, f (assign s) s.val := Finset.sum_congr rfl fun s _ ↦ by simp

/-- M-step cluster centroids selected by `φ : Finset V → G` on each cluster of `assign`. -/
def lloydCentroids (S : Finset V) (φ : Finset V → G) {k : ℕ}
    (assign : {s // s ∈ S} → Fin k) (j : Fin k) : G := φ (lloydCluster S assign j)

lemma lloydCentroids_def (S : Finset V) (φ : Finset V → G) {k : ℕ} (assign : {s // s ∈ S} → Fin k) :
    lloydCentroids S φ assign = fun j ↦ φ (lloydCluster S assign j) := rfl

@[simp, grind =] lemma lloydCentroids_apply (S : Finset V) (φ : Finset V → G) {k : ℕ}
    (assign : {s // s ∈ S} → Fin k) (j : Fin k) :
    lloydCentroids S φ assign j = φ (lloydCluster S assign j) := rfl

/-- Tie-preserving Lloyd step on `S : Finset V` with centroid selector `φ`. -/
noncomputable def lloydClusterStep (d : V → G → ℝ) (S : Finset V) (φ : Finset V → G) {k : ℕ}
    [NeZero k] (assign : {s // s ∈ S} → Fin k) (s : {s // s ∈ S}) : Fin k := by
  classical let c : Fin k → G := lloydCentroids S φ assign
  exact if (∀ j, d s.val (c (assign s)) ≤
      d s.val (c j)) then assign s else genVoronoiAssign d c s.val

lemma lloydClusterStep_def (d : V → G → ℝ) (S : Finset V) (φ : Finset V → G) {k : ℕ} [NeZero k]
    (assign : {s // s ∈ S} → Fin k) : lloydClusterStep d S φ assign = fun s ↦ by
      classical exact if (∀ j, d s.val (lloydCentroids S φ assign (assign s)) ≤
          d s.val (lloydCentroids S φ assign j))
        then assign s else genVoronoiAssign d (lloydCentroids S φ assign) s.val := rfl

@[simp, grind =] lemma lloydClusterStep_apply (d : V → G → ℝ) (S : Finset V) (φ : Finset V → G)
    {k : ℕ} [NeZero k] (assign : {s // s ∈ S} → Fin k) (s : {s // s ∈ S}) :
    lloydClusterStep d S φ assign s = by
      classical exact if (∀ j, d s.val (lloydCentroids S φ assign (assign s)) ≤
          d s.val (lloydCentroids S φ assign j))
        then assign s else genVoronoiAssign d (lloydCentroids S φ assign) s.val := rfl

/-- Total empirical clustering loss of `assign` under centroid selector `φ`. -/
def lloydClusterLoss (S : Finset V) (d : V → G → ℝ) (φ : Finset V → G) {k : ℕ}
    (assign : {s // s ∈ S} → Fin k) : ℝ :=
  ∑ s ∈ S.attach, d s.val (lloydCentroids S φ assign (assign s))

lemma lloydClusterLoss_def (S : Finset V) (d : V → G → ℝ) (φ : Finset V → G) {k : ℕ}
    (assign : {s // s ∈ S} → Fin k) : lloydClusterLoss S d φ assign =
      ∑ s ∈ S.attach, d s.val (lloydCentroids S φ assign (assign s)) := rfl

@[simp, grind =] lemma lloydClusterLoss_apply (S : Finset V) (d : V → G → ℝ) (φ : Finset V → G)
    {k : ℕ} (assign : {s // s ∈ S} → Fin k) : lloydClusterLoss S d φ assign =
      ∑ s ∈ S.attach, d s.val (lloydCentroids S φ assign (assign s)) := rfl

lemma lloydClusterLoss_eq_sum_clusters (S : Finset V) (d : V → G → ℝ) (φ : Finset V → G)
    {k : ℕ} (assign : {s // s ∈ S} → Fin k) : lloydClusterLoss S d φ assign =
      ∑ j : Fin k, genClusterLoss d (lloydCluster S assign j) (lloydCentroids S φ assign j) := by
  rw [lloydClusterLoss_apply, ← sum_lloydCluster S assign
    (fun j x ↦ d x (lloydCentroids S φ assign j))]
  simp [genClusterLoss_apply]

private lemma lloydClusterLoss_mstep_le (S : Finset V) (d : V → G → ℝ) (φ : Finset V → G) {k : ℕ}
    (hφ : ∀ C : Finset V, C.Nonempty → C ⊆ S → IsGenCentroid d Set.univ C (φ C))
    (assign' : {s // s ∈ S} → Fin k) (c : Fin k → G) :
    lloydClusterLoss S d φ assign' ≤ ∑ s ∈ S.attach, d s.val (c (assign' s)) := by
  rw [lloydClusterLoss_eq_sum_clusters, ← sum_lloydCluster S assign' (fun j x ↦ d x (c j))]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hne : (lloydCluster S assign' j).Nonempty
  · rw [genClusterLoss_apply, lloydCentroids_apply]
    exact (hφ _ hne (lloydCluster_subset S assign' j)).2 (c j) (Set.mem_univ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, genClusterLoss_empty, Finset.sum_empty]

private lemma astep_pointwise_le {d : V → G → ℝ} {S : Finset V} {φ : Finset V → G} {k : ℕ}
    [NeZero k] (assign : {s // s ∈ S} → Fin k) (s : {s // s ∈ S}) :
    d s.val (lloydCentroids S φ assign (lloydClusterStep d S φ assign s)) ≤
      d s.val (lloydCentroids S φ assign (assign s)) := by
  classical rw [lloydClusterStep_apply]; split_ifs
  · exact le_rfl
  · rw [loss_genVoronoiAssign_eq_inf' d (lloydCentroids S φ assign) s.val]
    exact Finset.inf'_le (fun j ↦ d s.val (lloydCentroids S φ assign j)) (Finset.mem_univ _)

private lemma astep_pointwise_lt_of_ne {d : V → G → ℝ} {S : Finset V} {φ : Finset V → G} {k : ℕ}
    [NeZero k] {assign : {s // s ∈ S} → Fin k} {s : {s // s ∈ S}}
    (hne : lloydClusterStep d S φ assign s ≠ assign s) :
    d s.val (lloydCentroids S φ assign (lloydClusterStep d S φ assign s)) <
      d s.val (lloydCentroids S φ assign (assign s)) := by
  classical
  by_cases h : ∀ j, d s.val (lloydCentroids S φ assign (assign s)) ≤
      d s.val (lloydCentroids S φ assign j)
  · exfalso; apply hne; rw [lloydClusterStep_apply]; split_ifs; rfl
  · have step_eq : lloydClusterStep d S φ assign s =
        genVoronoiAssign d (lloydCentroids S φ assign) s.val := by
      rw [lloydClusterStep_apply]; split_ifs; rfl
    push Not at h; obtain ⟨j, hj⟩ := h
    rw [step_eq, loss_genVoronoiAssign_eq_inf' d (lloydCentroids S φ assign) s.val]
    exact (Finset.inf'_le (fun l ↦ d s.val (lloydCentroids S φ assign l))
      (Finset.mem_univ j)).trans_lt hj

/-- **Monotone Lloyd descent**: `lloydClusterStep` never increases `lloydClusterLoss`. -/
theorem lloydClusterLoss_lloydClusterStep_le (S : Finset V) (d : V → G → ℝ) (φ : Finset V → G)
    {k : ℕ} [NeZero k] (hφ : ∀ C : Finset V, C.Nonempty → C ⊆ S → IsGenCentroid d Set.univ C (φ C))
    (assign : {s // s ∈ S} → Fin k) :
    lloydClusterLoss S d φ (lloydClusterStep d S φ assign) ≤ lloydClusterLoss S d φ assign :=
  (lloydClusterLoss_mstep_le S d φ hφ _ (lloydCentroids S φ assign)).trans
    (Finset.sum_le_sum fun s _ ↦ astep_pointwise_le assign s)

/-- **Strict Lloyd descent on assignment change**: `lloydClusterStep` strictly decreases loss when
`assign` changes. -/
theorem lloydClusterLoss_lloydClusterStep_lt (S : Finset V) (d : V → G → ℝ) (φ : Finset V → G)
    {k : ℕ} [NeZero k] (hφ : ∀ C : Finset V, C.Nonempty → C ⊆ S → IsGenCentroid d Set.univ C (φ C))
    {assign : {s // s ∈ S} → Fin k} (hchg : lloydClusterStep d S φ assign ≠ assign) :
    lloydClusterLoss S d φ (lloydClusterStep d S φ assign) < lloydClusterLoss S d φ assign := by
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hchg
  refine (lloydClusterLoss_mstep_le S d φ hφ _ (lloydCentroids S φ assign)).trans_lt ?_
  rw [lloydClusterLoss_apply]
  exact Finset.sum_lt_sum (fun s _ ↦ astep_pointwise_le assign s)
    ⟨s₀, Finset.mem_attach _ _, astep_pointwise_lt_of_ne hs₀⟩

/-- Initial-step comparison against `multiCenterLoss`. -/
theorem lloydClusterLoss_init_le_multiCenterLoss (S : Finset V) (d : V → G → ℝ) (φ : Finset V → G)
    {k : ℕ} [NeZero k] (hφ : ∀ C : Finset V, C.Nonempty → C ⊆ S → IsGenCentroid d Set.univ C (φ C))
    (c₀ : Fin k → G) : lloydClusterLoss S d φ
      (fun s : {s // s ∈ S} ↦ genVoronoiAssign d c₀ s.val) ≤ multiCenterLoss S d c₀ := by
  refine (lloydClusterLoss_mstep_le S d φ hφ _ c₀).trans_eq ?_
  simp_rw [fun s : {s // s ∈ S} ↦ loss_genVoronoiAssign_eq_inf' d c₀ s.val]
  exact Finset.sum_attach S (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ d x (c₀ j)))

/-- Bounded-step Lloyd clustering runner stopping immediately at any fixed point. -/
noncomputable def lloydRun (d : V → G → ℝ) (S : Finset V) (φ : Finset V → G) {k : ℕ} [NeZero k] :
    ℕ → ({s // s ∈ S} → Fin k) → ({s // s ∈ S} → Fin k)
  | 0, assign => assign
  | n + 1, assign => by
    classical let next := lloydClusterStep d S φ assign
    exact if next = assign then assign else lloydRun d S φ n next

@[simp] lemma lloydRun_zero (d : V → G → ℝ) (S : Finset V) (φ : Finset V → G) {k : ℕ} [NeZero k]
    (assign : {s // s ∈ S} → Fin k) : lloydRun d S φ 0 assign = assign := rfl

lemma lloydRun_succ (d : V → G → ℝ) (S : Finset V) (φ : Finset V → G) {k : ℕ} [NeZero k]
    (n : ℕ) (assign : {s // s ∈ S} → Fin k) : lloydRun d S φ (n + 1) assign = by
      classical exact if lloydClusterStep d S φ assign = assign then assign
        else lloydRun d S φ n (lloydClusterStep d S φ assign) := rfl

/-- Exact equivalence between `lloydRun` and `Function.iterate` of `lloydClusterStep`. -/
theorem lloydRun_eq_iterate (d : V → G → ℝ) (S : Finset V) (φ : Finset V → G) {k : ℕ} [NeZero k]
    (n : ℕ) (assign : {s // s ∈ S} → Fin k) :
    lloydRun d S φ n assign = (lloydClusterStep d S φ)^[n] assign := by
  induction n generalizing assign with
  | zero => rfl
  | succ n ih =>
    classical rw [lloydRun_succ]; split_ifs with hfix
    · exact (Function.iterate_fixed hfix (n + 1)).symm
    · rw [ih (lloydClusterStep d S φ assign), Function.iterate_succ_apply]

/-- Running `lloydRun` for any number of steps does not increase `lloydClusterLoss`. -/
theorem lloydClusterLoss_lloydRun_le (S : Finset V) (d : V → G → ℝ) (φ : Finset V → G) {k : ℕ}
    [NeZero k] (hφ : ∀ C : Finset V, C.Nonempty → C ⊆ S → IsGenCentroid d Set.univ C (φ C))
    (n : ℕ) (assign : {s // s ∈ S} → Fin k) :
    lloydClusterLoss S d φ (lloydRun d S φ n assign) ≤ lloydClusterLoss S d φ assign := by
  rw [lloydRun_eq_iterate]
  have hant : Antitone fun m : ℕ ↦ lloydClusterLoss S d φ ((lloydClusterStep d S φ)^[m] assign) :=
    antitone_nat_of_succ_le fun m ↦ by
      change lloydClusterLoss S d φ ((lloydClusterStep d S φ)^[m + 1] assign) ≤ _
      rw [Function.iterate_succ_apply']; exact lloydClusterLoss_lloydClusterStep_le S d φ hφ _
  exact hant (Nat.zero_le n)

/-- **Finite termination of Lloyd clustering**: `lloydRun` reaches a fixed point in at most
`k ^ S.card` iterations (visiting at most `k ^ S.card + 1` states). -/
theorem lloydClusterStep_lloydRun_eq (d : V → G → ℝ) (S : Finset V) (φ : Finset V → G) {k : ℕ}
    [NeZero k] (hφ : ∀ C : Finset V, C.Nonempty → C ⊆ S → IsGenCentroid d Set.univ C (φ C))
    (assign : {s // s ∈ S} → Fin k) : lloydClusterStep d S φ (lloydRun d S φ (k ^ S.card) assign) =
      lloydRun d S φ (k ^ S.card) assign := by
  classical
  rw [lloydRun_eq_iterate]; let N : ℕ := k ^ S.card
  let step : ({s // s ∈ S} → Fin k) → ({s // s ∈ S} → Fin k) := lloydClusterStep d S φ
  by_contra hnot
  have hne : ∀ m ≤ N, step (step^[m] assign) ≠ step^[m] assign := fun m hm hfix ↦ by
    have hconst := Function.iterate_fixed hfix (N - m)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm] at hconst
    exact hnot (hconst.symm ▸ hfix)
  have hanti : Antitone fun m : ℕ ↦ lloydClusterLoss S d φ (step^[m] assign) :=
    antitone_nat_of_succ_le fun m ↦ by
      change lloydClusterLoss S d φ (step^[m + 1] assign) ≤ _
      rw [Function.iterate_succ_apply']; exact lloydClusterLoss_lloydClusterStep_le S d φ hφ _
  have hinj : Function.Injective fun i : Fin (N + 1) ↦ step^[i.val] assign := by
    have hlt : ∀ {a b : ℕ}, a < b → b ≤ N →
        lloydClusterLoss S d φ (step^[b] assign) < lloydClusterLoss S d φ (step^[a] assign) :=
      fun {a b} hab hb ↦ (hanti hab).trans_lt (by
        change lloydClusterLoss S d φ (step^[a + 1] assign) < _
        rw [Function.iterate_succ_apply']
        exact lloydClusterLoss_lloydClusterStep_lt S d φ hφ (hne a (hab.le.trans hb)))
    intro i j hij; rcases lt_trichotomy i j with h1 | rfl | h2
    · exact absurd (congrArg (lloydClusterLoss S d φ) hij)
        (ne_of_lt (hlt h1 (Nat.lt_succ_iff.mp j.isLt))).symm
    · rfl
    · exact absurd (congrArg (lloydClusterLoss S d φ) hij)
        (ne_of_lt (hlt h2 (Nat.lt_succ_iff.mp i.isLt)))
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard; omega

/-- Combined finite-termination and loss-descent guarantee from initial centers `c₀ : Fin k → G`. -/
theorem lloydClusterLoss_lloydRun_init_le (S : Finset V) (d : V → G → ℝ) (φ : Finset V → G)
    {k : ℕ} [NeZero k] (hφ : ∀ C : Finset V, C.Nonempty → C ⊆ S → IsGenCentroid d Set.univ C (φ C))
    (c₀ : Fin k → G) : lloydClusterLoss S d φ (lloydRun d S φ (k ^ S.card)
      (fun s : {s // s ∈ S} ↦ genVoronoiAssign d c₀ s.val)) ≤ multiCenterLoss S d c₀ :=
  (lloydClusterLoss_lloydRun_le S d φ hφ _ _).trans
    (lloydClusterLoss_init_le_multiCenterLoss S d φ hφ c₀)

/-- Fixed-point optimality bridge: any fixed point of `lloydClusterStep` forms an
`IsIndexedGenCVT` on `{s // s ∈ S}` with centroids `lloydCentroids S φ assign`. -/
theorem isIndexedGenCVT_of_lloydClusterStep_eq (d : V → G → ℝ) (S : Finset V) (φ : Finset V → G)
    {k : ℕ} [NeZero k] (hφ : ∀ C : Finset V, C.Nonempty → C ⊆ S → IsGenCentroid d Set.univ C (φ C))
    {assign : {s // s ∈ S} → Fin k} (hfix : lloydClusterStep d S φ assign = assign) :
    IsIndexedGenCVT d Subtype.val (fun _ ↦ Set.univ) assign (lloydCentroids S φ assign) := by
  classical refine ⟨fun s j ↦ ?_, fun j ↦ ⟨Set.mem_univ _, fun g' _ ↦ ?_⟩⟩
  · have hs : lloydClusterStep d S φ assign s = assign s := congrFun hfix s
    rw [lloydClusterStep_apply] at hs; split_ifs at hs with hvor
    · exact hvor j
    · rw [← hs]; exact isInGenVoronoiCell_genVoronoiAssign d (lloydCentroids S φ assign) s.val j
  · have hfib : (clusterFiber assign j).map ⟨Subtype.val, Subtype.val_injective⟩ =
        lloydCluster S assign j := by
      ext x; simp only [Finset.mem_map, mem_clusterFiber_iff, Function.Embedding.coeFn_mk,
        mem_lloydCluster_iff]
      exact ⟨fun ⟨s, hs, hval⟩ ↦ hval ▸ ⟨s.property, hs⟩, fun ⟨hx, ha⟩ ↦ ⟨⟨x, hx⟩, ha, rfl⟩⟩
    have hsum : ∀ g : G, indexedGenClusterLoss d Subtype.val (clusterFiber assign j) g =
        genClusterLoss d (lloydCluster S assign j) g := fun g ↦ by
      rw [indexedGenClusterLoss_apply, genClusterLoss_apply, ← hfib, Finset.sum_map]; rfl
    rw [hsum, hsum, lloydCentroids_apply]
    by_cases hne : (lloydCluster S assign j).Nonempty
    · exact (hφ _ hne (lloydCluster_subset S assign j)).2 g' (Set.mem_univ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, genClusterLoss_empty, genClusterLoss_empty]
end LloydClusterStep

/-! ### Section 3: $k$-Means++ Seeding, Finite Support, and Markov Recovery -/

section KMeansPlusPlusSeeding
open scoped BigOperators ENNReal
variable {V : Type*}

/-- Uniform PMF on `S : Finset V`, via `PMF.ofFinset` without `[Fintype V]`. -/
noncomputable def uniformFinsetPMF (S : Finset V) (hS : S.Nonempty) : PMF V := by
  classical
  refine PMF.ofFinset (fun v ↦ if v ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) S ?_ ?_
  · have hs : ∑ v ∈ S, (if v ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) =
        ∑ _v ∈ S, (S.card : ℝ≥0∞)⁻¹ := Finset.sum_congr rfl fun v hv ↦ by simp [hv]
    rw [hs, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_ne_zero) (ENNReal.natCast_ne_top _)
  · exact fun v hv ↦ by simp [hv]

lemma uniformFinsetPMF_apply_of_mem {S : Finset V} (hS : S.Nonempty) {v : V} (hv : v ∈ S) :
    uniformFinsetPMF S hS v = (S.card : ℝ≥0∞)⁻¹ := by classical simp [uniformFinsetPMF, hv]

lemma uniformFinsetPMF_apply_of_notMem {S : Finset V} (hS : S.Nonempty) {v : V} (hv : v ∉ S) :
    uniformFinsetPMF S hS v = 0 := by classical simp [uniformFinsetPMF, hv]

lemma uniformFinsetPMF_toReal_of_mem {S : Finset V} (hS : S.Nonempty) {v : V} (hv : v ∈ S) :
    (uniformFinsetPMF S hS v).toReal = (S.card : ℝ)⁻¹ := by
  rw [uniformFinsetPMF_apply_of_mem hS hv, ENNReal.toReal_inv, ENNReal.toReal_natCast]

@[simp] lemma support_uniformFinsetPMF (S : Finset V) (hS : S.Nonempty) :
    (uniformFinsetPMF S hS).support = (S : Set V) := by
  ext v; rw [PMF.mem_support_iff, Finset.mem_coe]; by_cases hv : v ∈ S
  · simp [uniformFinsetPMF_apply_of_mem hS hv, ENNReal.natCast_ne_top, hv]
  · simp [uniformFinsetPMF_apply_of_notMem hS hv, hv]

lemma mem_support_uniformFinsetPMF_iff (S : Finset V) (hS : S.Nonempty) (v : V) :
    v ∈ (uniformFinsetPMF S hS).support ↔ v ∈ S := by rw [support_uniformFinsetPMF, Finset.mem_coe]

lemma sum_uniformFinsetPMF_mul (S : Finset V) (hS : S.Nonempty) (f : V → ℝ) :
    ∑ v ∈ S, (uniformFinsetPMF S hS v).toReal * f v = (∑ v ∈ S, f v) / (S.card : ℝ) := by
  rw [Finset.sum_congr rfl fun v hv ↦ by rw [uniformFinsetPMF_toReal_of_mem hS hv],
    ← Finset.mul_sum, div_eq_inv_mul]

/-- Adaptive $D$-sampling PMF on `S : Finset V` with nonnegative weights `w`. -/
noncomputable def dSamplePMF (S : Finset V) (hS : S.Nonempty) (w : V → ℝ)
    (hw : ∀ s ∈ S, 0 ≤ w s) : PMF V := by
  classical
  exact if hpos : 0 < ∑ s ∈ S, w s then
    PMF.ofFinset (fun v ↦ if v ∈ S then ENNReal.ofReal (w v / ∑ t ∈ S, w t) else 0) S
      (by
        have hs : ∑ v ∈ S, (if v ∈ S then ENNReal.ofReal (w v / ∑ t ∈ S, w t) else 0) =
            ∑ v ∈ S, ENNReal.ofReal (w v / ∑ t ∈ S, w t) :=
          Finset.sum_congr rfl fun v hv ↦ by simp [hv]
        rw [hs, ← ENNReal.ofReal_sum_of_nonneg fun v hv ↦ div_nonneg (hw v hv) hpos.le,
          ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one])
      (fun v hv ↦ by simp [hv])
  else uniformFinsetPMF S hS

lemma dSamplePMF_apply_of_pos {S : Finset V} (hS : S.Nonempty) {w : V → ℝ}
    (hw : ∀ s ∈ S, 0 ≤ w s) (hpos : 0 < ∑ s ∈ S, w s) {v : V} (hv : v ∈ S) :
    dSamplePMF S hS w hw v = ENNReal.ofReal (w v / ∑ t ∈ S, w t) := by
  classical simp [dSamplePMF, hpos, hv]

lemma dSamplePMF_toReal_of_pos {S : Finset V} (hS : S.Nonempty) {w : V → ℝ}
    (hw : ∀ s ∈ S, 0 ≤ w s) (hpos : 0 < ∑ s ∈ S, w s) {v : V} (hv : v ∈ S) :
    (dSamplePMF S hS w hw v).toReal = w v / ∑ t ∈ S, w t := by
  rw [dSamplePMF_apply_of_pos hS hw hpos hv, ENNReal.toReal_ofReal (div_nonneg (hw v hv) hpos.le)]

lemma dSamplePMF_of_nonpos {S : Finset V} (hS : S.Nonempty) {w : V → ℝ}
    (hw : ∀ s ∈ S, 0 ≤ w s) (hnp : ∑ s ∈ S, w s ≤ 0) :
    dSamplePMF S hS w hw = uniformFinsetPMF S hS := by
  classical simp [dSamplePMF, not_lt_of_ge hnp]

lemma support_dSamplePMF_subset (S : Finset V) (hS : S.Nonempty) (w : V → ℝ)
    (hw : ∀ s ∈ S, 0 ≤ w s) : (dSamplePMF S hS w hw).support ⊆ (S : Set V) := fun v hv ↦ by
  by_contra hvS; have h0 : dSamplePMF S hS w hw v = 0 := by
    classical
    dsimp only [dSamplePMF]; split_ifs with hpos
    · rw [PMF.ofFinset_apply]; exact ite_eq_right_iff.2 fun h ↦ absurd h hvS
    · exact uniformFinsetPMF_apply_of_notMem hS hvS
  exact (PMF.mem_support_iff _ _).mp hv h0

lemma dSamplePMF_congr {S : Finset V} (hS : S.Nonempty) {w₁ w₂ : V → ℝ}
    {hw₁ : ∀ s ∈ S, 0 ≤ w₁ s} {hw₂ : ∀ s ∈ S, 0 ≤ w₂ s} (heq : ∀ s ∈ S, w₁ s = w₂ s) :
    dSamplePMF S hS w₁ hw₁ = dSamplePMF S hS w₂ hw₂ := by
  ext v; by_cases hv : v ∈ S
  · have hsum : ∑ s ∈ S, w₁ s = ∑ s ∈ S, w₂ s := Finset.sum_congr rfl heq
    by_cases hpos : 0 < ∑ s ∈ S, w₁ s
    · rw [dSamplePMF_apply_of_pos hS hw₁ hpos hv,
        dSamplePMF_apply_of_pos hS hw₂ (hsum ▸ hpos) hv, heq v hv, hsum]
    · rw [dSamplePMF_of_nonpos hS hw₁ (not_lt.mp hpos),
        dSamplePMF_of_nonpos hS hw₂ (hsum ▸ not_lt.mp hpos)]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr fun hm ↦ hv (support_dSamplePMF_subset S hS w₁ hw₁ hm),
      (PMF.apply_eq_zero_iff _ _).mpr fun hm ↦ hv (support_dSamplePMF_subset S hS w₂ hw₂ hm)]

lemma sum_dSamplePMF_mul_of_pos {S : Finset V} (hS : S.Nonempty) {w : V → ℝ}
    (hw : ∀ s ∈ S, 0 ≤ w s) (hpos : 0 < ∑ s ∈ S, w s) (f : V → ℝ) :
    ∑ v ∈ S, (dSamplePMF S hS w hw v).toReal * f v = (∑ v ∈ S, w v * f v) / ∑ t ∈ S, w t := by
  rw [Finset.sum_congr rfl fun v hv ↦ by
    rw [dSamplePMF_toReal_of_pos hS hw hpos hv, div_mul_eq_mul_div], ← Finset.sum_div]

/-- Recursive $k$-means++ center seeding distribution producing `(m + 1)` centers in `S`. -/
noncomputable def kmeansPPCentersPMF (S : Finset V) (hS : S.Nonempty) (d : V → V → ℝ) :
    (m : ℕ) → PMF (Fin (m + 1) → V)
  | 0 => (uniformFinsetPMF S hS).bind fun v ↦ pure (fun _ ↦ v)
  | m + 1 => (kmeansPPCentersPMF S hS d m).bind fun prev ↦
      (dSamplePMF S hS
        (fun s ↦ max 0 (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ d s (prev i))))
        (fun _ _ ↦ le_max_left 0 _)).bind fun v ↦ pure (Fin.snoc prev v)

lemma kmeansPPCentersPMF_zero (S : Finset V) (hS : S.Nonempty) (d : V → V → ℝ) :
    kmeansPPCentersPMF S hS d 0 = (uniformFinsetPMF S hS).bind fun v ↦ pure (fun _ ↦ v) := rfl

lemma kmeansPPCentersPMF_succ (S : Finset V) (hS : S.Nonempty) (d : V → V → ℝ) (m : ℕ) :
    kmeansPPCentersPMF S hS d (m + 1) = (kmeansPPCentersPMF S hS d m).bind fun prev ↦
      (dSamplePMF S hS
        (fun s ↦ max 0 (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ d s (prev i))))
        (fun _ _ ↦ le_max_left 0 _)).bind fun v ↦ pure (Fin.snoc prev v) := rfl

/-- Every center tuple in the support of `kmeansPPCentersPMF S hS d m` lies in `S`. -/
theorem support_kmeansPPCentersPMF_subset (S : Finset V) (hS : S.Nonempty) (d : V → V → ℝ)
    (m : ℕ) : ∀ c ∈ (kmeansPPCentersPMF S hS d m).support, ∀ i : Fin (m + 1), c i ∈ S := by
  induction m with
  | zero =>
    intro c hc i; rw [kmeansPPCentersPMF_zero, PMF.mem_support_bind_iff] at hc
    obtain ⟨v, hv, hcv⟩ := hc; change c ∈ (PMF.pure fun _ : Fin 1 ↦ v).support at hcv
    rw [PMF.mem_support_pure_iff] at hcv
    exact hcv ▸ (mem_support_uniformFinsetPMF_iff S hS v).mp hv
  | succ m ih =>
    intro c hc i; rw [kmeansPPCentersPMF_succ, PMF.mem_support_bind_iff] at hc
    obtain ⟨prev, hprev, v, hv, hcv⟩ := by simpa only [PMF.mem_support_bind_iff] using hc
    change c ∈ (PMF.pure (Fin.snoc prev v)).support at hcv; rw [PMF.mem_support_pure_iff] at hcv
    rw [hcv]; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last]; exact support_dSamplePMF_subset S hS _ _ hv
    · rw [Fin.snoc_castSucc]; exact ih prev hprev j

/-- Support containment of `kmeansPPCentersPMF S hS d m` inside `Fintype.piFinset (fun _ ↦ S)`. -/
theorem support_kmeansPPCentersPMF_subset_piFinset (S : Finset V) (hS : S.Nonempty)
    (d : V → V → ℝ) (m : ℕ) : (kmeansPPCentersPMF S hS d m).support ⊆
      ((Fintype.piFinset fun _ : Fin (m + 1) ↦ S : Finset (Fin (m + 1) → V)) :
        Set (Fin (m + 1) → V)) := fun c hc ↦
  Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr (support_kmeansPPCentersPMF_subset S hS d m c hc))

/-- Finiteness of the support of `kmeansPPCentersPMF S hS d m` without `[Fintype V]`. -/
theorem finite_support_kmeansPPCentersPMF (S : Finset V) (hS : S.Nonempty) (d : V → V → ℝ)
    (m : ℕ) : (kmeansPPCentersPMF S hS d m).support.Finite :=
  (Finset.finite_toSet _).subset (support_kmeansPPCentersPMF_subset_piFinset S hS d m)

section Expectation
variable {α β : Type*}

/-- Finite-support expectation $\sum_{a \in F} \mu(a) f(a)$ of `f : α → ℝ` under `μ : PMF α`. -/
def pmfFinsetExpectation (μ : PMF α) (F : Finset α) (f : α → ℝ) : ℝ :=
  ∑ a ∈ F, (μ a).toReal * f a

lemma pmfFinsetExpectation_def (μ : PMF α) (F : Finset α) (f : α → ℝ) :
    pmfFinsetExpectation μ F f = ∑ a ∈ F, (μ a).toReal * f a := rfl

@[simp, grind =] lemma pmfFinsetExpectation_apply (μ : PMF α) (F : Finset α) (f : α → ℝ) :
    pmfFinsetExpectation μ F f = ∑ a ∈ F, (μ a).toReal * f a := rfl

/-- Total expectation $\sum'_a \mu(a) f(a)$ of `f : α → ℝ` under `μ : PMF α`. -/
noncomputable def pmfExpectation (μ : PMF α) (f : α → ℝ) : ℝ := ∑' a, (μ a).toReal * f a

lemma pmfExpectation_def (μ : PMF α) (f : α → ℝ) :
    pmfExpectation μ f = ∑' a, (μ a).toReal * f a := rfl

@[simp, grind =] lemma pmfExpectation_apply (μ : PMF α) (f : α → ℝ) :
    pmfExpectation μ f = ∑' a, (μ a).toReal * f a := rfl

lemma pmfFinsetExpectation_sum_toReal_eq_one {μ : PMF α} {F : Finset α}
    (hsupp : μ.support ⊆ (F : Set α)) : ∑ a ∈ F, (μ a).toReal = 1 := by
  have hsum : ∑ a ∈ F, μ a = 1 := (tsum_eq_sum fun a ha ↦
    (μ.apply_eq_zero_iff a).mpr fun hm ↦ ha (hsupp hm)).symm.trans μ.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ ↦ μ.apply_ne_top a, hsum, ENNReal.toReal_one]

lemma pmfExpectation_eq_pmfFinsetExpectation {μ : PMF α} {F : Finset α}
    (hsupp : μ.support ⊆ (F : Set α)) (f : α → ℝ) :
    pmfExpectation μ f = pmfFinsetExpectation μ F f :=
  tsum_eq_sum fun a ha ↦ by simp [(μ.apply_eq_zero_iff a).mpr fun hm ↦ ha (hsupp hm)]

lemma pmfFinsetExpectation_mono {μ : PMF α} {F : Finset α} {f g : α → ℝ}
    (hle : ∀ a ∈ F, f a ≤ g a) : pmfFinsetExpectation μ F f ≤ pmfFinsetExpectation μ F g :=
  Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hle a ha) ENNReal.toReal_nonneg

lemma pmfFinsetExpectation_le_of_le (μ : PMF α) (F : Finset α) {f : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ a ∈ F, f a ≤ M) : pmfFinsetExpectation μ F f ≤ M :=
  PMF.sum_toReal_mul_le μ F hM hf

lemma pmfFinsetExpectation_bind {μ : PMF α} {F : Finset α} {G : Finset β}
    (hsupp : μ.support ⊆ (F : Set α)) (q : α → PMF β) (f : β → ℝ) :
    pmfFinsetExpectation (μ.bind q) G f =
      ∑ a ∈ F, (μ a).toReal * pmfFinsetExpectation (q a) G f := by
  have hpoint : ∀ b ∈ G, ((μ.bind q) b).toReal = ∑ a ∈ F, (μ a).toReal * (q a b).toReal :=
    fun b _ ↦ by
      rw [PMF.bind_apply, tsum_eq_sum (s := F) fun a ha ↦ by
        rw [(μ.apply_eq_zero_iff a).mpr fun hm ↦ ha (hsupp hm), zero_mul],
        ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top a) (PMF.apply_ne_top _ _)]
      exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  calc pmfFinsetExpectation (μ.bind q) G f
      = ∑ b ∈ G, ∑ a ∈ F, (μ a).toReal * ((q a b).toReal * f b) :=
        Finset.sum_congr rfl fun b hb ↦ by
          rw [hpoint b hb, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ mul_assoc _ _ _
    _ = ∑ a ∈ F, ∑ b ∈ G, (μ a).toReal * ((q a b).toReal * f b) := Finset.sum_comm
    _ = ∑ a ∈ F, (μ a).toReal * pmfFinsetExpectation (q a) G f :=
        Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum, pmfFinsetExpectation_apply]

lemma pmfFinsetExpectation_map {μ : PMF α} {F : Finset α} {G : Finset β}
    (hsupp : μ.support ⊆ (F : Set α)) {g : α → β} (hg : ∀ a ∈ F, g a ∈ G) (f : β → ℝ) :
    pmfFinsetExpectation (μ.map g) G f = pmfFinsetExpectation μ F (f ∘ g) := by
  change pmfFinsetExpectation (μ.bind (PMF.pure ∘ g)) G f = _
  rw [pmfFinsetExpectation_bind hsupp]; refine Finset.sum_congr rfl fun a ha ↦ ?_
  classical
  have hpure : pmfFinsetExpectation (PMF.pure (g a)) G f = f (g a) := by
    rw [pmfFinsetExpectation_apply, Finset.sum_eq_single (g a)
      (fun b _ hb ↦ by simp [PMF.pure_apply_of_ne (g a) b hb]) (fun hnot ↦ absurd (hg a ha) hnot)]
    simp
  rw [Function.comp_apply, hpure]; rfl

/-- **Markov recovery lemma**: for `μ` supported in `F : Finset α` and nonnegative `loss : α → ℝ`,
if every `a ∈ F \ {aStar}` satisfies `Lmin ≤ loss a` (`0 < Lmin`) and expected loss `E < Lmin`,
then `1 - E / Lmin ≤ (μ aStar).toReal` and `0 < μ aStar`. -/
theorem markov_recovery_of_pmfFinsetExpectation_lt {μ : PMF α} {F : Finset α}
    (hsupp : μ.support ⊆ (F : Set α)) {loss : α → ℝ} (hnn : ∀ a ∈ F, 0 ≤ loss a)
    {aStar : α} {Lmin : ℝ} (hLpos : 0 < Lmin) (hsep : ∀ a ∈ F, a ≠ aStar → Lmin ≤ loss a)
    (hlt : pmfFinsetExpectation μ F loss < Lmin) :
    1 - pmfFinsetExpectation μ F loss / Lmin ≤ (μ aStar).toReal ∧ 0 < μ aStar := by
  classical
  have hsum_one := pmfFinsetExpectation_sum_toReal_eq_one hsupp
  have herase_sum : ∑ a ∈ F.erase aStar, (μ a).toReal = 1 - (μ aStar).toReal := by
    by_cases ha : aStar ∈ F
    · linarith [Finset.add_sum_erase F (fun a ↦ (μ a).toReal) ha]
    · rw [Finset.erase_eq_of_notMem ha, hsum_one,
        (μ.apply_eq_zero_iff aStar).mpr fun hm ↦ ha (hsupp hm), ENNReal.toReal_zero, sub_zero]
  have hlow : (1 - (μ aStar).toReal) * Lmin ≤ pmfFinsetExpectation μ F loss := calc
    (1 - (μ aStar).toReal) * Lmin = ∑ a ∈ F.erase aStar, (μ a).toReal * Lmin := by
        rw [← Finset.sum_mul, herase_sum]
    _ ≤ ∑ a ∈ F.erase aStar, (μ a).toReal * loss a := Finset.sum_le_sum fun a ha ↦
        mul_le_mul_of_nonneg_left (hsep a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha))
          ENNReal.toReal_nonneg
    _ ≤ ∑ a ∈ F, (μ a).toReal * loss a := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) fun a ha _ ↦ mul_nonneg ENNReal.toReal_nonneg (hnn a ha)
  have hprob : 1 - pmfFinsetExpectation μ F loss / Lmin ≤ (μ aStar).toReal := by
    linarith [(le_div_iff₀ hLpos).mpr hlow]
  have hpos_real : 0 < (μ aStar).toReal := by linarith [(div_lt_one hLpos).mpr hlt]
  exact ⟨hprob, pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hpos_real⟩
end Expectation
end KMeansPlusPlusSeeding

end ProbabilityTheory
