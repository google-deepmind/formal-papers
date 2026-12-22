module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Process.PartitionFiltration
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.MeasureTheory.Function.Lp.One

import Mathlib.Algebra.Order.Star.Prod
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Process.LimitProcess
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra

/-!
# Martingale Partition Disintegration and Refining Borel Partitions

This module provides reusable infrastructure for refining finite Borel partitions with
vanishing mesh on compact metric spaces and lifting positive unital complex-linear maps
$\Gamma : M \to L^\infty(K, \mu)$ on unital $C^\star$-algebras to weak-$\star$ measurable
state-valued fields $\gamma : K \to \mathrm{stateSpace}(M)$:

1. **Refining finite Borel partitions with vanishing mesh**:
   - `ProbabilityTheory.borelMeshSequence` and
     `ProbabilityTheory.exists_refining_borelPartition_mesh`: interleaves an enumeration of a
     countable generating family of the Borel $\sigma$-algebra with a countable family of open
     metric balls centered along a dense sequence so that the generated finite partition filtration
     recovers the full Borel $\sigma$-algebra while the diameters of partition atoms tend uniformly
     to zero.
   - `ProbabilityTheory.partitionAvg`, `ProbabilityTheory.partitionAvgLp`,
     `ProbabilityTheory.norm_partitionAvg_sub_le_of_mesh`,
     `ProbabilityTheory.norm_borelMeshPartitionAvg_sub_le`,
     `ProbabilityTheory.tendsto_partitionAvgLp_of_mesh`, and
     `ProbabilityTheory.tendsto_borelMeshPartitionAvgLp`: uniform convergence on positive-measure
     atoms and convergence in $L^\infty(K, \mu)$ of conditional partition averages for continuous
     complex-valued functions against any finite Borel measure.

2. **Martingale lifting of positive unital maps into $L^\infty$ to pointwise states**:
   - `ProbabilityTheory.exists_stateSpace_lifting_of_positiveLinearMap` and
     `ProbabilityTheory.exists_stateSpace_lifting_of_positiveLinearMap_completion`: given a unital
     $C^\star$-algebra $M$, a compact metric Borel probability space $(K, \mu)$, and a unital
     positive $\mathbb{C}$-linear map $\Gamma : M \to L^\infty(K, \mu)$, constructs a pointwise
     state map $\gamma : K \to \mathrm{stateSpace}(M)$ that is null-measurable,
     a.e.-strongly measurable (and measurable with respect to $\mu.\mathrm{completion}$), agrees
     $\mu$-a.e. with $\Gamma T$ for every $T \in M$, and preserves both $\mu$- and
     $\mu.\mathrm{completion}$-integrals. The proof averages $\Gamma$ over atoms of
     `countableFiltration K`, passes to a weak-$\star$ cluster point along an ultrafilter refining
     `Filter.atTop`, and identifies the cluster limit $\mu$-a.e. via Doob's $L^1$-bounded
     martingale convergence theorem on real and imaginary parts.

3. **Non-vacuity and sharpness witnesses**:
   - `ProbabilityTheory.exists_bool_uniform_stateSpace_lifting_witness`: positive benchmark witness
     on $\mathrm{Bool}$ with uniform probability measure lifting the diagonal embedding of
     $\mathbb{C} \times \mathbb{C}$ into $L^\infty$ to the two pure coordinate states.
   - `ProbabilityTheory.exists_positiveLinearMap_not_unital_no_stateSpace_lifting`: sharpness
     witness showing that the zero positive linear map $\Gamma = 0$ on
     $\mathbb{C} \times \mathbb{C}$ fails unitality and admits no state-valued lifting.

## Main declarations

* `ProbabilityTheory.borelMeshSequence`, `ProbabilityTheory.borelMeshSequence_even`,
  `ProbabilityTheory.borelMeshSequence_odd`, `ProbabilityTheory.measurableSet_borelMeshSequence`,
  `ProbabilityTheory.generateFrom_range_borelMeshSequence`,
  `ProbabilityTheory.iSup_partitionFiltration_borelMeshSequence`,
  `ProbabilityTheory.memPartitionSet_borelMeshSequence_dist_lt`,
  `ProbabilityTheory.exists_refining_borelPartition_mesh`
* `ProbabilityTheory.partitionAvg`, `ProbabilityTheory.partitionAvg_apply`,
  `ProbabilityTheory.stronglyMeasurable_partitionFiltration_partitionAvg`,
  `ProbabilityTheory.stronglyMeasurable_partitionAvg`, `ProbabilityTheory.memLp_top_of_continuous`,
  `ProbabilityTheory.memLp_top_partitionAvg_of_continuous`, `ProbabilityTheory.partitionAvgLp`,
  `ProbabilityTheory.partitionAvgLp_def`, `ProbabilityTheory.norm_partitionAvg_sub_le_of_mesh`,
  `ProbabilityTheory.norm_borelMeshPartitionAvg_sub_le`,
  `ProbabilityTheory.tendsto_partitionAvgLp_of_mesh`,
  `ProbabilityTheory.tendsto_borelMeshPartitionAvgLp`,
  `ProbabilityTheory.tendsto_borelMeshPartitionAvgLp_continuousMap`
* `ProbabilityTheory.exists_stateSpace_lifting_of_positiveLinearMap`,
  `ProbabilityTheory.integral_completion_eq_of_aestronglyMeasurable`,
  `ProbabilityTheory.exists_stateSpace_lifting_of_positiveLinearMap_completion`
* `ProbabilityTheory.exists_bool_uniform_stateSpace_lifting_witness`,
  `ProbabilityTheory.exists_positiveLinearMap_not_unital_no_stateSpace_lifting`

## References

* Hridoyananda Saikia, *Choquet-Type Relations and a State Space Level Amendment of Arveson's
  Hyperrigidity Conjecture*, arXiv:2608.17868 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory MeasurableSpace Set
open scoped ComplexOrder ENNReal NNReal Topology

namespace ProbabilityTheory

section RefiningBorelPartition

private lemma memPartitionSet_succ_subset {α : Type*} (t : ℕ → Set α) (n : ℕ) (y : α) :
    memPartitionSet t (n + 1) y ⊆ memPartitionSet t n y := by
  classical
  rw [memPartitionSet_succ]
  split_ifs
  · exact inter_subset_left
  · exact sdiff_subset

private lemma memPartitionSet_antitone {α : Type*} (t : ℕ → Set α) {m n : ℕ}
    (hmn : m ≤ n) (y : α) :
    memPartitionSet t n y ⊆ memPartitionSet t m y :=
  antitone_nat_of_succ_le (f := fun k ↦ memPartitionSet t k y)
    (fun k ↦ memPartitionSet_succ_subset t k y) hmn

private lemma memPartitionSet_succ_mem_iff {α : Type*} (t : ℕ → Set α) (k : ℕ) {x y : α}
    (hx : x ∈ memPartitionSet t (k + 1) y) :
    x ∈ t k ↔ y ∈ t k := by
  classical
  rw [memPartitionSet_succ] at hx
  split_ifs at hx with hy
  · exact ⟨fun _ ↦ hy, fun _ ↦ hx.2⟩
  · exact ⟨fun h ↦ absurd h hx.2, fun h ↦ absurd h hy⟩

private lemma mem_of_memPartitionSet_eq_of_lt {α : Type*} (t : ℕ → Set α) {n k : ℕ}
    {x y : α} (hxy : memPartitionSet t n x = memPartitionSet t n y) (hk : k < n) :
    x ∈ t k ↔ y ∈ t k := by
  have hx_mem : x ∈ memPartitionSet t n y := hxy ▸ mem_memPartitionSet t n x
  exact memPartitionSet_succ_mem_iff t k (memPartitionSet_antitone t hk y hx_mem)

/-- An explicit countable sequence of Borel sets on a nonempty compact metric space `K` formed by
interleaving an enumeration of `countableGeneratingSet K` at even indices with open metric balls
`Metric.ball (denseSeq K k) (1 / (m + 1))` at odd indices. -/
noncomputable def borelMeshSequence (K : Type*) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] : ℕ → Set K := fun n ↦
  if n % 2 = 0 then
    enumerateCountable (countable_countableGeneratingSet (α := K)) ∅ (n / 2)
  else
    let p := Nat.unpair (n / 2)
    Metric.ball (TopologicalSpace.denseSeq K p.1) (1 / ((p.2 : ℝ) + 1))

@[simp]
theorem borelMeshSequence_even (K : Type*) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] (j : ℕ) :
    borelMeshSequence K (2 * j) =
      enumerateCountable (countable_countableGeneratingSet (α := K)) ∅ j := by
  simp [borelMeshSequence]

@[simp]
theorem borelMeshSequence_odd (K : Type*) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] (j : ℕ) :
    borelMeshSequence K (2 * j + 1) =
      Metric.ball (TopologicalSpace.denseSeq K (Nat.unpair j).1)
        (1 / (((Nat.unpair j).2 : ℝ) + 1)) := by
  simp [borelMeshSequence, Nat.add_div]

/-- Every set in `borelMeshSequence K` is Borel measurable. -/
theorem measurableSet_borelMeshSequence (K : Type*) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] (n : ℕ) :
    MeasurableSet (borelMeshSequence K n) := by
  dsimp only [borelMeshSequence]
  split_ifs
  · exact measurableSet_enumerateCountable_countableGeneratingSet K (n / 2)
  · exact Metric.isOpen_ball.measurableSet

/-- The range of `borelMeshSequence K` generates the Borel σ-algebra on `K`. -/
theorem generateFrom_range_borelMeshSequence (K : Type*) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] :
    generateFrom (Set.range (borelMeshSequence K)) = (inferInstance : MeasurableSpace K) := by
  refine le_antisymm ?_ ?_
  · refine generateFrom_le ?_
    rintro _ ⟨n, rfl⟩
    exact measurableSet_borelMeshSequence K n
  · have hgen : (inferInstance : MeasurableSpace K) =
        generateFrom (Set.range (natGeneratingSequence K)) :=
      (generateFrom_natGeneratingSequence K).symm
    rw [hgen]
    refine generateFrom_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨2 * j, borelMeshSequence_even K j⟩

/-- The partition filtration associated with `borelMeshSequence K` generates the full Borel
σ-algebra on `K` as `n → ∞`. -/
theorem iSup_partitionFiltration_borelMeshSequence (K : Type*) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] :
    ⨆ n, partitionFiltration (measurableSet_borelMeshSequence K) n =
      (inferInstance : MeasurableSpace K) :=
  iSup_partitionFiltration (measurableSet_borelMeshSequence K)
    (generateFrom_range_borelMeshSequence K)

/-- For `borelMeshSequence K`, the diameters of partition atoms vanish uniformly as `n → ∞`. -/
theorem memPartitionSet_borelMeshSequence_dist_lt (K : Type*) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x y : K,
      memPartitionSet (borelMeshSequence K) n x = memPartitionSet (borelMeshSequence K) n y →
        dist x y < ε := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  set r : ℝ := 1 / ((m : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  have hcover : (Set.univ : Set K) ⊆ ⋃ k : ℕ, Metric.ball (TopologicalSpace.denseSeq K k) r := by
    intro z _
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq K).exists_dist_lt z hr_pos
    exact Set.mem_iUnion.mpr ⟨k, by simpa [Metric.mem_ball, dist_comm] using hk⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun k : ℕ ↦ Metric.ball (TopologicalSpace.denseSeq K k) r)
    (fun _ ↦ Metric.isOpen_ball) hcover
  refine ⟨s.sup (fun k ↦ 2 * Nat.pair k m + 2), fun n hn x y hxy ↦ ?_⟩
  have hx_cov : x ∈ ⋃ k ∈ s, Metric.ball (TopologicalSpace.denseSeq K k) r := hs (Set.mem_univ x)
  simp only [Set.mem_iUnion, exists_prop] at hx_cov
  obtain ⟨k, hks, hxk⟩ := hx_cov
  set j : ℕ := 2 * Nat.pair k m + 1
  have hj_lt : j < n := by
    have hle : 2 * Nat.pair k m + 2 ≤ s.sup (fun k ↦ 2 * Nat.pair k m + 2) :=
      Finset.le_sup (f := fun k ↦ 2 * Nat.pair k m + 2) hks
    omega
  have hmem_iff := mem_of_memPartitionSet_eq_of_lt (borelMeshSequence K) hxy hj_lt
  have hj_ball : borelMeshSequence K j = Metric.ball (TopologicalSpace.denseSeq K k) r := by
    simp [j, borelMeshSequence_odd, r]
  rw [hj_ball] at hmem_iff
  have hyk : y ∈ Metric.ball (TopologicalSpace.denseSeq K k) r := hmem_iff.mp hxk
  calc dist x y
      ≤ dist x (TopologicalSpace.denseSeq K k) + dist y (TopologicalSpace.denseSeq K k) :=
        dist_triangle_right x y _
    _ < r + r := add_lt_add hxk hyk
    _ < ε / 2 + ε / 2 := add_lt_add hm hm
    _ = ε := add_halves ε

/-- **Refining Borel partition with vanishing mesh**: on any nonempty compact metric Borel space,
there exists a sequence of Borel sets whose membership partitions generate the full Borel
σ-algebra in the supremum and have uniformly vanishing mesh. -/
theorem exists_refining_borelPartition_mesh (K : Type*) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] :
    ∃ (t : ℕ → Set K) (ht : ∀ n, MeasurableSet (t n)),
      ⨆ n, partitionFiltration ht n = (inferInstance : MeasurableSpace K) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x y : K,
        memPartitionSet t n x = memPartitionSet t n y → dist x y < ε :=
  ⟨borelMeshSequence K, measurableSet_borelMeshSequence K,
    iSup_partitionFiltration_borelMeshSequence K,
    fun _ hε ↦ memPartitionSet_borelMeshSequence_dist_lt K hε⟩

/-- The conditional average of `f : K → ℂ` over the level-`n` partition atom containing `x`,
returning `0` on atoms of `μ`-measure zero. -/
noncomputable def partitionAvg {K : Type*} [MeasurableSpace K] (t : ℕ → Set K) (μ : Measure K)
    (n : ℕ) (f : K → ℂ) (x : K) : ℂ :=
  (μ.real (memPartitionSet t n x))⁻¹ • ∫ y in memPartitionSet t n x, f y ∂μ

@[simp]
theorem partitionAvg_apply {K : Type*} [MeasurableSpace K] (t : ℕ → Set K) (μ : Measure K)
    (n : ℕ) (f : K → ℂ) (x : K) :
    partitionAvg t μ n f x =
      (μ.real (memPartitionSet t n x))⁻¹ • ∫ y in memPartitionSet t n x, f y ∂μ :=
  rfl

/-- `partitionAvg t μ n f` is strongly measurable with respect to `partitionFiltration ht n`. -/
theorem stronglyMeasurable_partitionFiltration_partitionAvg {K : Type*} [MeasurableSpace K]
    (t : ℕ → Set K) (ht : ∀ n, MeasurableSet (t n)) (μ : Measure K) (n : ℕ) (f : K → ℂ) :
    StronglyMeasurable[partitionFiltration ht n] (partitionAvg t μ n f) := by
  let g : memPartition t n → ℂ := fun B ↦ (μ.real (B : Set K))⁻¹ • ∫ y in (B : Set K), f y ∂μ
  have hg_meas : @Measurable (memPartition t n) ℂ ⊤ _ g := measurable_from_top
  have hcomp : partitionAvg t μ n f =
      g ∘ (fun x ↦ ⟨memPartitionSet t n x, memPartitionSet_mem t n x⟩) := rfl
  rw [hcomp]
  exact (hg_meas.comp (measurable_memPartitionSet_subtype ht n ⊤)).stronglyMeasurable

/-- `partitionAvg t μ n f` is Borel strongly measurable. -/
theorem stronglyMeasurable_partitionAvg {K : Type*} [MeasurableSpace K]
    (t : ℕ → Set K) (ht : ∀ n, MeasurableSet (t n)) (μ : Measure K) (n : ℕ) (f : K → ℂ) :
    StronglyMeasurable (partitionAvg t μ n f) :=
  (stronglyMeasurable_partitionFiltration_partitionAvg t ht μ n f).mono
    ((partitionFiltration ht).le n)

/-- Every continuous function on a compact space belongs to `L^∞` for any Borel measure. -/
theorem memLp_top_of_continuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : Measure K)
    {f : K → ℂ} (hf : Continuous f) :
    MemLp f ⊤ μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact memLp_top_of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))

/-- For continuous `f : K → ℂ` on a compact space with finite Borel measure `μ`, the level-`n`
partition average `partitionAvg t μ n f` belongs to `L^∞(K, μ)`. -/
theorem memLp_top_partitionAvg_of_continuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] (t : ℕ → Set K)
    (ht : ∀ n, MeasurableSet (t n)) (μ : Measure K) [IsFiniteMeasure μ] (n : ℕ)
    {f : K → ℂ} (hf : Continuous f) :
    MemLp (partitionAvg t μ n f) ⊤ μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine memLp_top_of_bound
    (stronglyMeasurable_partitionAvg t ht μ n f).aestronglyMeasurable (max C 0)
    (Eventually.of_forall fun x ↦ ?_)
  rw [partitionAvg_apply]
  by_cases hB : μ.real (memPartitionSet t n x) = 0
  · simp [hB]
  · set B : Set K := memPartitionSet t n x
    have hB_pos : 0 < μ.real B := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hB)
    have hint : ‖∫ y in B, f y ∂μ‖ ≤ max C 0 * μ.real B := by
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ B) fun y _ ↦ ?_
      exact (hC y (Set.mem_univ y)).trans (le_max_left C 0)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le)]
    calc (μ.real B)⁻¹ * ‖∫ y in B, f y ∂μ‖
        ≤ (μ.real B)⁻¹ * (max C 0 * μ.real B) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hB_pos.le)
      _ = max C 0 := by
          rw [mul_comm (max C 0) (μ.real B), ← mul_assoc, inv_mul_cancel₀ hB, one_mul]

/-- The level-`n` partition average of a continuous function `f : K → ℂ` viewed in `Lp ℂ ⊤ μ`. -/
noncomputable def partitionAvgLp {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] (t : ℕ → Set K)
    (ht : ∀ n, MeasurableSet (t n)) (μ : Measure K) [IsFiniteMeasure μ] (n : ℕ)
    {f : K → ℂ} (hf : Continuous f) : Lp ℂ ⊤ μ :=
  (memLp_top_partitionAvg_of_continuous t ht μ n hf).toLp (partitionAvg t μ n f)

@[simp]
theorem partitionAvgLp_def {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] (t : ℕ → Set K)
    (ht : ∀ n, MeasurableSet (t n)) (μ : Measure K) [IsFiniteMeasure μ] (n : ℕ)
    {f : K → ℂ} (hf : Continuous f) :
    partitionAvgLp t ht μ n hf =
      (memLp_top_partitionAvg_of_continuous t ht μ n hf).toLp (partitionAvg t μ n f) :=
  rfl

/-- **Uniform partition-average error bound**: if the partitions associated with `t` have
vanishing mesh, then for any continuous `f : K → ℂ` and finite Borel measure `μ`, the partition
averages `(μ.real B)⁻¹ • ∫ y in B, f y ∂μ` converge uniformly to `f x` on all positive-measure
atoms `B = memPartitionSet t n x`. -/
theorem norm_partitionAvg_sub_le_of_mesh {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (t : ℕ → Set K)
    (hmesh : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x y : K,
      memPartitionSet t n x = memPartitionSet t n y → dist x y < δ)
    (μ : Measure K) [IsFiniteMeasure μ] {f : K → ℂ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : K, 0 < μ (memPartitionSet t n x) →
      ‖(μ.real (memPartitionSet t n x))⁻¹ • ∫ y in memPartitionSet t n x, f y ∂μ - f x‖ ≤ ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  obtain ⟨N, hN⟩ := hmesh δ hδ_pos
  refine ⟨N, fun n hn x hB_pos ↦ ?_⟩
  set B : Set K := memPartitionSet t n x
  have hB_real_pos : 0 < μ.real B := ENNReal.toReal_pos hB_pos.ne' (measure_ne_top μ B)
  have hf_int : IntegrableOn f B μ :=
    ((memLp_top_of_continuous μ hf).integrable le_top).integrableOn
  have hc_int : IntegrableOn (fun _ : K ↦ f x) B μ := integrableOn_const
  have hconst : (μ.real B)⁻¹ • ∫ _ in B, f x ∂μ = f x := by
    rw [setIntegral_const, smul_smul, inv_mul_cancel₀ hB_real_pos.ne', one_smul]
  have hsub_eq : (μ.real B)⁻¹ • ∫ y in B, f y ∂μ - f x =
      (μ.real B)⁻¹ • ∫ y in B, (f y - f x) ∂μ := by
    conv_lhs => rw [← hconst, ← smul_sub, ← integral_sub hf_int hc_int]
  rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB_real_pos.le)]
  have hint_le : ‖∫ y in B, (f y - f x) ∂μ‖ ≤ ε * μ.real B := by
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ B) fun y hy ↦ ?_
    have hyx_eq : memPartitionSet t n y = B :=
      memPartitionSet_of_mem (memPartitionSet_mem t n x) hy
    have hdist : dist y x < δ := hN n hn y x hyx_eq
    rw [← dist_eq_norm]
    exact (hδ hdist).le
  calc (μ.real B)⁻¹ * ‖∫ y in B, (f y - f x) ∂μ‖
      ≤ (μ.real B)⁻¹ * (ε * μ.real B) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hB_real_pos.le)
    _ = ε := by
        rw [mul_comm ε (μ.real B), ← mul_assoc, inv_mul_cancel₀ hB_real_pos.ne', one_mul]

/-- Specialization of `norm_partitionAvg_sub_le_of_mesh` to `borelMeshSequence K`. -/
theorem norm_borelMeshPartitionAvg_sub_le {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] (μ : Measure K) [IsFiniteMeasure μ]
    {f : K → ℂ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : K, 0 < μ (memPartitionSet (borelMeshSequence K) n x) →
      ‖(μ.real (memPartitionSet (borelMeshSequence K) n x))⁻¹ •
        ∫ y in memPartitionSet (borelMeshSequence K) n x, f y ∂μ - f x‖ ≤ ε :=
  norm_partitionAvg_sub_le_of_mesh (borelMeshSequence K)
    (fun _ hδ ↦ memPartitionSet_borelMeshSequence_dist_lt K hδ) μ hf hε

private lemma ae_pos_measure_memPartitionSet {K : Type*} [MeasurableSpace K]
    (t : ℕ → Set K) (μ : Measure K) (n : ℕ) :
    ∀ᵐ x ∂μ, 0 < μ (memPartitionSet t n x) := by
  rw [ae_iff]
  have hsub : {x : K | ¬ 0 < μ (memPartitionSet t n x)} ⊆
      ⋃ u ∈ {u ∈ memPartition t n | μ u = 0}, u := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hx
    exact Set.mem_biUnion ⟨memPartitionSet_mem t n x, hx⟩ (mem_memPartitionSet t n x)
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff ((finite_memPartition t n).sep (fun u ↦ μ u = 0)).countable]
  intro u hu
  exact hu.2

/-- **Convergence of partition averages in $L^\infty(K, \mu)$**: for any refining sequence `t` of
Borel sets with vanishing mesh and any continuous `f : K → ℂ`, the partition averages
`partitionAvgLp t ht μ n hf` converge in `Lp ℂ ⊤ μ` to `(memLp_top_of_continuous μ hf).toLp f`. -/
theorem tendsto_partitionAvgLp_of_mesh {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (t : ℕ → Set K) (ht : ∀ n, MeasurableSet (t n))
    (hmesh : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x y : K,
      memPartitionSet t n x = memPartitionSet t n y → dist x y < δ)
    (μ : Measure K) [IsFiniteMeasure μ] {f : K → ℂ} (hf : Continuous f) :
    Tendsto (fun n ↦ partitionAvgLp t ht μ n hf) atTop
      (𝓝 ((memLp_top_of_continuous μ hf).toLp f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := norm_partitionAvg_sub_le_of_mesh t hmesh μ hf (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [partitionAvgLp_def, Lp.dist_edist, Lp.edist_toLp_toLp]
  refine (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  refine (eLpNorm_le_of_ae_bound (C := ε / 2)
    ((stronglyMeasurable_partitionAvg t ht μ n f).sub hf.stronglyMeasurable).aestronglyMeasurable
    ?_).trans_eq (by simp)
  filter_upwards [ae_pos_measure_memPartitionSet t μ n] with x hx
  exact hN n hn x hx

/-- For `borelMeshSequence K`, the partition averages of any continuous `f : K → ℂ` converge in
`Lp ℂ ⊤ μ` to `(memLp_top_of_continuous μ hf).toLp f`. -/
theorem tendsto_borelMeshPartitionAvgLp {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] (μ : Measure K) [IsFiniteMeasure μ]
    {f : K → ℂ} (hf : Continuous f) :
    Tendsto
      (fun n ↦ partitionAvgLp (borelMeshSequence K) (measurableSet_borelMeshSequence K) μ n hf)
      atTop (𝓝 ((memLp_top_of_continuous μ hf).toLp f)) :=
  tendsto_partitionAvgLp_of_mesh (borelMeshSequence K) (measurableSet_borelMeshSequence K)
    (fun _ hδ ↦ memPartitionSet_borelMeshSequence_dist_lt K hδ) μ hf

/-- For `f : C(K, ℂ)`, the `borelMeshSequence K` partition averages converge in `Lp ℂ ⊤ μ` to
`ContinuousMap.toLp ⊤ μ ℂ f`. -/
theorem tendsto_borelMeshPartitionAvgLp_continuousMap {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] (μ : Measure K) [IsFiniteMeasure μ]
    (f : C(K, ℂ)) :
    Tendsto
      (fun n ↦ partitionAvgLp (borelMeshSequence K) (measurableSet_borelMeshSequence K)
        μ n f.continuous)
      atTop (𝓝 (ContinuousMap.toLp ⊤ μ ℂ f)) := by
  have h_eq : ContinuousMap.toLp ⊤ μ ℂ f = (memLp_top_of_continuous μ f.continuous).toLp f := by
    ext1
    exact (ContinuousMap.coeFn_toLp μ f).trans
      (MemLp.coeFn_toLp (memLp_top_of_continuous μ f.continuous)).symm
  rw [h_eq]
  exact tendsto_borelMeshPartitionAvgLp μ f.continuous

end RefiningBorelPartition

section MartingaleStateLifting

private noncomputable def atomLinearMap {M K : Type*} [CStarAlgebra M]
    [MeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ] (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ)
    (B : Set K) : M →ₗ[ℂ] ℂ where
  toFun T := (μ.real B)⁻¹ • ∫ y in B, (Γ T : K → ℂ) y ∂μ
  map_add' T₁ T₂ := by
    have h₁ : IntegrableOn (Γ T₁ : K → ℂ) B μ :=
      ((Lp.memLp (Γ T₁)).integrable le_top).integrableOn
    have h₂ : IntegrableOn (Γ T₂ : K → ℂ) B μ :=
      ((Lp.memLp (Γ T₂)).integrable le_top).integrableOn
    have hae : (Γ (T₁ + T₂) : K → ℂ) =ᵐ[μ.restrict B]
        fun y ↦ (Γ T₁ : K → ℂ) y + (Γ T₂ : K → ℂ) y := by
      refine ae_restrict_of_ae ?_
      rw [map_add]
      exact Lp.coeFn_add (Γ T₁) (Γ T₂)
    rw [integral_congr_ae hae, integral_add h₁ h₂, smul_add]
  map_smul' c T := by
    have hae : (Γ (c • T) : K → ℂ) =ᵐ[μ.restrict B] fun y ↦ c • (Γ T : K → ℂ) y := by
      refine ae_restrict_of_ae ?_
      rw [map_smul]
      exact Lp.coeFn_smul c (Γ T)
    rw [integral_congr_ae hae, integral_smul, RingHom.id_apply, smul_comm]

private lemma atomLinearMap_apply {M K : Type*} [CStarAlgebra M]
    [MeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ] (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ)
    (B : Set K) (T : M) :
    atomLinearMap μ Γ B T = (μ.real B)⁻¹ • ∫ y in B, (Γ T : K → ℂ) y ∂μ :=
  rfl

private lemma atomLinearMap_nonneg {M K : Type*} [CStarAlgebra M] [PartialOrder M]
    [MeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ) (hpos : ∀ a : M, 0 ≤ a → 0 ≤ Γ a) (B : Set K)
    {a : M} (ha : 0 ≤ a) :
    0 ≤ atomLinearMap μ Γ B a := by
  rw [atomLinearMap_apply, Complex.nonneg_iff]
  have hint : IntegrableOn (Γ a : K → ℂ) B μ :=
    ((Lp.memLp (Γ a)).integrable le_top).integrableOn
  have hae : ∀ᵐ y ∂(μ.restrict B), (0 : ℂ) ≤ (Γ a : K → ℂ) y :=
    ae_restrict_of_ae ((Lp.coeFn_nonneg (Γ a)).mpr (hpos a ha))
  have hre : 0 ≤ (∫ y in B, (Γ a : K → ℂ) y ∂μ).re := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae] with y hy
    exact (Complex.nonneg_iff.mp hy).1
  have him : 0 = (∫ y in B, (Γ a : K → ℂ) y ∂μ).im := by
    rw [← RCLike.im_eq_complex_im, ← integral_im hint]
    symm
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with y hy
    exact (Complex.nonneg_iff.mp hy).2.symm
  refine ⟨?_, ?_⟩
  · rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hre
  · simp [Complex.real_smul, ← him]

private lemma atomLinearMap_one {M K : Type*} [CStarAlgebra M]
    [MeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ) (h1 : Γ 1 = 1) {B : Set K} (hB : 0 < μ B) :
    atomLinearMap μ Γ B 1 = 1 := by
  have hB_real : 0 < μ.real B := ENNReal.toReal_pos hB.ne' (measure_ne_top μ B)
  have hae : (Γ 1 : K → ℂ) =ᵐ[μ.restrict B] fun _ ↦ (1 : ℂ) := by
    refine ae_restrict_of_ae ?_
    rw [h1]
    exact Lp.coeFn_one (E := ℂ) (μ := μ)
  rw [atomLinearMap_apply, integral_congr_ae hae, setIntegral_const, smul_smul,
    inv_mul_cancel₀ hB_real.ne', one_smul]

private noncomputable def atomStateFunctional {M K : Type*} [CStarAlgebra M] [PartialOrder M]
    [StarOrderedRing M] [MeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ) (hpos : ∀ a : M, 0 ≤ a → 0 ≤ Γ a) (B : Set K) :
    WeakDual ℂ M :=
  let ω : M →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀ (atomLinearMap μ Γ B) (fun _ ha ↦ atomLinearMap_nonneg μ Γ hpos B ha)
  StrongDual.toWeakDual (PositiveContinuousLinearMap.ofClass ω : M →L[ℂ] ℂ)

private lemma atomStateFunctional_apply {M K : Type*} [CStarAlgebra M] [PartialOrder M]
    [StarOrderedRing M] [MeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ) (hpos : ∀ a : M, 0 ≤ a → 0 ≤ Γ a) (B : Set K) (T : M) :
    atomStateFunctional μ Γ hpos B T = (μ.real B)⁻¹ • ∫ y in B, (Γ T : K → ℂ) y ∂μ := by
  simp only [atomStateFunctional, StrongDual.toWeakDual_apply,
    PositiveContinuousLinearMap.coe_toContinuousLinearMap,
    PositiveContinuousLinearMap.coe_ofClass]
  rfl

private lemma atomStateFunctional_mem_stateSpace {M K : Type*} [CStarAlgebra M] [PartialOrder M]
    [StarOrderedRing M] [MeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ) (h1 : Γ 1 = 1) (hpos : ∀ a : M, 0 ≤ a → 0 ≤ Γ a)
    {B : Set K} (hB : 0 < μ B) :
    atomStateFunctional μ Γ hpos B ∈ TauCeti.stateSpace M := by
  refine TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun a ha ↦ ?_, ?_⟩
  · rw [atomStateFunctional_apply]
    exact atomLinearMap_nonneg μ Γ hpos B ha
  · rw [atomStateFunctional_apply]
    exact atomLinearMap_one μ Γ h1 hB

private noncomputable def partitionStateSeq {M K : Type*} [CStarAlgebra M] [PartialOrder M]
    [StarOrderedRing M] [MeasurableSpace K] [CountablyGenerated K]
    (μ : Measure K) [IsFiniteMeasure μ] (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ)
    (hpos : ∀ a : M, 0 ≤ a → 0 ≤ Γ a) (γ₀ : WeakDual ℂ M) (n : ℕ) (x : K) :
    WeakDual ℂ M :=
  if 0 < μ (countablePartitionSet (α := K) n x) then
    atomStateFunctional μ Γ hpos (countablePartitionSet (α := K) n x)
  else
    γ₀

private lemma partitionStateSeq_mem_stateSpace {M K : Type*} [CStarAlgebra M] [PartialOrder M]
    [StarOrderedRing M] [MeasurableSpace K] [CountablyGenerated K]
    (μ : Measure K) [IsFiniteMeasure μ] (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ)
    (h1 : Γ 1 = 1) (hpos : ∀ a : M, 0 ≤ a → 0 ≤ Γ a)
    {γ₀ : WeakDual ℂ M} (hγ₀ : γ₀ ∈ TauCeti.stateSpace M) (n : ℕ) (x : K) :
    partitionStateSeq μ Γ hpos γ₀ n x ∈ TauCeti.stateSpace M := by
  dsimp only [partitionStateSeq]
  split_ifs with hB
  · exact atomStateFunctional_mem_stateSpace μ Γ h1 hpos hB
  · exact hγ₀

private lemma stronglyMeasurable_partitionStateSeq_apply {M K : Type*} [CStarAlgebra M]
    [PartialOrder M] [StarOrderedRing M] [MeasurableSpace K] [CountablyGenerated K]
    (μ : Measure K) [IsFiniteMeasure μ] (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ)
    (hpos : ∀ a : M, 0 ≤ a → 0 ≤ Γ a) (γ₀ : WeakDual ℂ M) (n : ℕ) (T : M) :
    StronglyMeasurable[countableFiltration K n]
      (fun x ↦ partitionStateSeq μ Γ hpos γ₀ n x T) := by
  let g : countablePartition K n → ℂ := fun B ↦
    if 0 < μ (B : Set K) then atomStateFunctional μ Γ hpos (B : Set K) T else γ₀ T
  have hg_meas : @Measurable (countablePartition K n) ℂ ⊤ _ g := measurable_from_top
  have hcomp : (fun x ↦ partitionStateSeq μ Γ hpos γ₀ n x T) =
      g ∘ (fun x ↦ ⟨countablePartitionSet (α := K) n x, countablePartitionSet_mem n x⟩) := by
    ext x
    dsimp only [Function.comp_apply, partitionStateSeq, g]
    split_ifs <;> rfl
  rw [hcomp]
  exact (hg_meas.comp (measurable_countablePartitionSet_subtype n ⊤)).stronglyMeasurable

private lemma integrable_partitionStateSeq_apply {M K : Type*} [CStarAlgebra M]
    [PartialOrder M] [StarOrderedRing M] [MeasurableSpace K] [CountablyGenerated K]
    (μ : Measure K) [IsFiniteMeasure μ] (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ)
    (h1 : Γ 1 = 1) (hpos : ∀ a : M, 0 ≤ a → 0 ≤ Γ a)
    {γ₀ : WeakDual ℂ M} (hγ₀ : γ₀ ∈ TauCeti.stateSpace M) (n : ℕ) (T : M) :
    Integrable (fun x ↦ partitionStateSeq μ Γ hpos γ₀ n x T) μ := by
  have hsm := (stronglyMeasurable_partitionStateSeq_apply μ Γ hpos γ₀ n T).mono
    ((countableFiltration K).le n)
  refine Integrable.of_bound hsm.aestronglyMeasurable ‖T‖ (Eventually.of_forall fun x ↦ ?_)
  exact TauCeti.norm_apply_le_of_mem_stateSpace
    (partitionStateSeq_mem_stateSpace μ Γ h1 hpos hγ₀ n x) T

private lemma setIntegral_partitionStateSeq_of_mem {M K : Type*} [CStarAlgebra M]
    [PartialOrder M] [StarOrderedRing M] [MeasurableSpace K] [CountablyGenerated K]
    (μ : Measure K) [IsFiniteMeasure μ] (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ)
    (hpos : ∀ a : M, 0 ≤ a → 0 ≤ Γ a) (γ₀ : WeakDual ℂ M) (n : ℕ) (T : M)
    {v : Set K} (hv : v ∈ countablePartition K n) :
    ∫ x in v, partitionStateSeq μ Γ hpos γ₀ n x T ∂μ = ∫ y in v, (Γ T : K → ℂ) y ∂μ := by
  have hv_meas : MeasurableSet v := measurableSet_countablePartition n hv
  by_cases hv0 : μ v = 0
  · have hrestr : μ.restrict v = 0 := Measure.restrict_eq_zero.mpr hv0
    simp [hrestr]
  · have hv_pos : 0 < μ v := pos_iff_ne_zero.mpr hv0
    have hv_real_pos : 0 < μ.real v := ENNReal.toReal_pos hv0 (measure_ne_top μ v)
    have hconst : ∀ x ∈ v, partitionStateSeq μ Γ hpos γ₀ n x T =
        (μ.real v)⁻¹ • ∫ y in v, (Γ T : K → ℂ) y ∂μ := by
      intro x hx
      have hset : countablePartitionSet (α := K) n x = v := countablePartitionSet_of_mem hv hx
      simp [partitionStateSeq, hset, hv_pos, atomStateFunctional_apply]
    rw [setIntegral_congr_fun hv_meas hconst, setIntegral_const, smul_smul,
      mul_inv_cancel₀ hv_real_pos.ne', one_smul]

open scoped Function in
private lemma setIntegral_partitionStateSeq {M K : Type*} [CStarAlgebra M]
    [PartialOrder M] [StarOrderedRing M] [MeasurableSpace K] [CountablyGenerated K]
    (μ : Measure K) [IsFiniteMeasure μ] (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ)
    (h1 : Γ 1 = 1) (hpos : ∀ a : M, 0 ≤ a → 0 ≤ Γ a)
    {γ₀ : WeakDual ℂ M} (hγ₀ : γ₀ ∈ TauCeti.stateSpace M)
    {i j : ℕ} (hij : i ≤ j) (T : M) {A : Set K}
    (hA : MeasurableSet[countableFiltration K i] A) :
    ∫ x in A, partitionStateSeq μ Γ hpos γ₀ j x T ∂μ = ∫ y in A, (Γ T : K → ℂ) y ∂μ := by
  have hAj : MeasurableSet[countableFiltration K j] A := (countableFiltration K).mono hij A hA
  obtain ⟨S, hS_sub, rfl⟩ := (measurableSet_generateFrom_countablePartition_iff j A).mp hAj
  have hS_meas : ∀ u ∈ S, MeasurableSet u :=
    fun u hu ↦ measurableSet_countablePartition j (hS_sub hu)
  have hS_disj : Set.Pairwise (↑S) (Disjoint on id) := fun u hu v hv huv ↦
    disjoint_countablePartition (hS_sub hu) (hS_sub hv) huv
  have hf_int : Integrable (fun x ↦ partitionStateSeq μ Γ hpos γ₀ j x T) μ :=
    integrable_partitionStateSeq_apply μ Γ h1 hpos hγ₀ j T
  have hΓ_int : Integrable (Γ T : K → ℂ) μ := (Lp.memLp (Γ T)).integrable le_top
  rw [Set.sUnion_eq_biUnion]
  simp only [Finset.mem_coe]
  rw [integral_biUnion_finset S hS_meas hS_disj (fun _ _ ↦ hf_int.integrableOn),
    integral_biUnion_finset S hS_meas hS_disj (fun _ _ ↦ hΓ_int.integrableOn)]
  exact Finset.sum_congr rfl fun v hv ↦
    setIntegral_partitionStateSeq_of_mem μ Γ hpos γ₀ j T (hS_sub hv)

private lemma martingale_re_partitionStateSeq {M K : Type*} [CStarAlgebra M]
    [PartialOrder M] [StarOrderedRing M] [MeasurableSpace K] [CountablyGenerated K]
    (μ : Measure K) [IsFiniteMeasure μ] (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ)
    (h1 : Γ 1 = 1) (hpos : ∀ a : M, 0 ≤ a → 0 ≤ Γ a)
    {γ₀ : WeakDual ℂ M} (hγ₀ : γ₀ ∈ TauCeti.stateSpace M) (T : M) :
    Martingale (fun n x ↦ (partitionStateSeq μ Γ hpos γ₀ n x T).re)
      (countableFiltration K) μ := by
  refine ⟨fun n ↦ ?_, fun {i j} hij ↦ ?_⟩
  · exact Complex.continuous_re.comp_stronglyMeasurable
      (stronglyMeasurable_partitionStateSeq_apply μ Γ hpos γ₀ n T)
  · have hint_j : Integrable (fun x ↦ (partitionStateSeq μ Γ hpos γ₀ j x T).re) μ :=
      (integrable_partitionStateSeq_apply μ Γ h1 hpos hγ₀ j T).re
    have hint_i : Integrable (fun x ↦ (partitionStateSeq μ Γ hpos γ₀ i x T).re) μ :=
      (integrable_partitionStateSeq_apply μ Γ h1 hpos hγ₀ i T).re
    have hsm_i : StronglyMeasurable[countableFiltration K i]
        (fun x ↦ (partitionStateSeq μ Γ hpos γ₀ i x T).re) :=
      Complex.continuous_re.comp_stronglyMeasurable
        (stronglyMeasurable_partitionStateSeq_apply μ Γ hpos γ₀ i T)
    refine (ae_eq_condExp_of_forall_setIntegral_eq ((countableFiltration K).le i) hint_j
      (fun _ _ _ ↦ hint_i.integrableOn) (fun A hA _ ↦ ?_) hsm_i.aestronglyMeasurable).symm
    have hcj := (integrable_partitionStateSeq_apply μ Γ h1 hpos hγ₀ j T).integrableOn (s := A)
    have hci := (integrable_partitionStateSeq_apply μ Γ h1 hpos hγ₀ i T).integrableOn (s := A)
    simp only [← RCLike.re_eq_complex_re]
    rw [integral_re hcj, integral_re hci,
      setIntegral_partitionStateSeq μ Γ h1 hpos hγ₀ hij T hA,
      setIntegral_partitionStateSeq μ Γ h1 hpos hγ₀ le_rfl T hA]

private lemma martingale_im_partitionStateSeq {M K : Type*} [CStarAlgebra M]
    [PartialOrder M] [StarOrderedRing M] [MeasurableSpace K] [CountablyGenerated K]
    (μ : Measure K) [IsFiniteMeasure μ] (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ)
    (h1 : Γ 1 = 1) (hpos : ∀ a : M, 0 ≤ a → 0 ≤ Γ a)
    {γ₀ : WeakDual ℂ M} (hγ₀ : γ₀ ∈ TauCeti.stateSpace M) (T : M) :
    Martingale (fun n x ↦ (partitionStateSeq μ Γ hpos γ₀ n x T).im)
      (countableFiltration K) μ := by
  refine ⟨fun n ↦ ?_, fun {i j} hij ↦ ?_⟩
  · exact Complex.continuous_im.comp_stronglyMeasurable
      (stronglyMeasurable_partitionStateSeq_apply μ Γ hpos γ₀ n T)
  · have hint_j : Integrable (fun x ↦ (partitionStateSeq μ Γ hpos γ₀ j x T).im) μ :=
      (integrable_partitionStateSeq_apply μ Γ h1 hpos hγ₀ j T).im
    have hint_i : Integrable (fun x ↦ (partitionStateSeq μ Γ hpos γ₀ i x T).im) μ :=
      (integrable_partitionStateSeq_apply μ Γ h1 hpos hγ₀ i T).im
    have hsm_i : StronglyMeasurable[countableFiltration K i]
        (fun x ↦ (partitionStateSeq μ Γ hpos γ₀ i x T).im) :=
      Complex.continuous_im.comp_stronglyMeasurable
        (stronglyMeasurable_partitionStateSeq_apply μ Γ hpos γ₀ i T)
    refine (ae_eq_condExp_of_forall_setIntegral_eq ((countableFiltration K).le i) hint_j
      (fun _ _ _ ↦ hint_i.integrableOn) (fun A hA _ ↦ ?_) hsm_i.aestronglyMeasurable).symm
    have hcj := (integrable_partitionStateSeq_apply μ Γ h1 hpos hγ₀ j T).integrableOn (s := A)
    have hci := (integrable_partitionStateSeq_apply μ Γ h1 hpos hγ₀ i T).integrableOn (s := A)
    simp only [← RCLike.im_eq_complex_im]
    rw [integral_im hcj, integral_im hci,
      setIntegral_partitionStateSeq μ Γ h1 hpos hγ₀ hij T hA,
      setIntegral_partitionStateSeq μ Γ h1 hpos hγ₀ le_rfl T hA]

private lemma ae_eq_of_forall_countableFiltration_setIntegral_eq {K : Type*} [MeasurableSpace K]
    [CountablyGenerated K] (μ : Measure K) [IsFiniteMeasure μ] {f g : K → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ n : ℕ, ∀ A : Set K, MeasurableSet[countableFiltration K n] A →
      ∫ x in A, f x ∂μ = ∫ x in A, g x ∂μ) :
    f =ᵐ[μ] g := by
  refine hf.ae_eq_of_forall_setIntegral_eq f g hg fun s hs _ ↦ ?_
  have hgen : (inferInstance : MeasurableSpace K) =
      generateFrom {A | ∃ n, MeasurableSet[countableFiltration K n] A} := by
    rw [Set.ofPred_exists, generateFrom_iUnion_measurableSet (countableFiltration K),
      iSup_countableFiltration]
  have hpi : IsPiSystem {A | ∃ n, MeasurableSet[countableFiltration K n] A} := by
    rw [Set.ofPred_exists]
    exact isPiSystem_iUnion_of_monotone _
      (fun n ↦ (countableFiltration K n).isPiSystem_measurableSet)
      fun _ _ ↦ (countableFiltration K).mono
  induction s, hs using induction_on_inter hgen hpi with
  | empty => simp
  | basic A hA =>
    rcases hA with ⟨n, hn⟩
    exact hfg n A hn
  | compl A hA hA_eq =>
    have hA_eq' : ∫ x in A, f x ∂μ = ∫ x in A, g x ∂μ := hA_eq (measure_lt_top μ A)
    have hf_compl := integral_add_compl hA hf
    have hg_compl := integral_add_compl hA hg
    have huniv : ∫ x, f x ∂μ = ∫ x, g x ∂μ := by
      simpa using hfg 0 Set.univ MeasurableSet.univ
    calc ∫ x in Aᶜ, f x ∂μ
        = ∫ x, f x ∂μ - ∫ x in A, f x ∂μ := eq_sub_of_add_eq' hf_compl
      _ = ∫ x, g x ∂μ - ∫ x in A, g x ∂μ := by rw [huniv, hA_eq']
      _ = ∫ x in Aᶜ, g x ∂μ := (eq_sub_of_add_eq' hg_compl).symm
  | iUnion u hu_disj hu hu_eq =>
    rw [integral_iUnion hu hu_disj hf.integrableOn, integral_iUnion hu hu_disj hg.integrableOn]
    exact tsum_congr fun i ↦ hu_eq i (measure_lt_top μ (u i))

/-- **Martingale conditional-expectation lifting of positive unital maps `M → L^∞(K, μ)` to
pointwise states**: given a unital $C^\star$-algebra `M`, a compact metric Borel probability space
`(K, μ)`, and a unital positive `ℂ`-linear map `Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ`, there exists a map
`γ : K → WeakDual ℂ M` taking values in `TauCeti.stateSpace M` at every point `x : K` such that
for every `T : M`, `x ↦ γ x T` is null-measurable and a.e.-strongly measurable, agrees `μ`-a.e.
with `Γ T`, and has the same integral as `Γ T`. -/
theorem exists_stateSpace_lifting_of_positiveLinearMap
    {M : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ]
    (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ) (h1 : Γ 1 = 1) (hpos : ∀ a : M, 0 ≤ a → 0 ≤ Γ a) :
    ∃ γ : K → WeakDual ℂ M,
      (∀ x : K, γ x ∈ TauCeti.stateSpace M) ∧
      (∀ T : M, NullMeasurable (fun x : K ↦ γ x T) μ ∧
        AEStronglyMeasurable (fun x : K ↦ γ x T) μ) ∧
      (∀ T : M, (fun x : K ↦ γ x T) =ᵐ[μ] Γ T) ∧
      (∀ T : M, ∫ x : K, γ x T ∂μ = ∫ x : K, (Γ T : K → ℂ) x ∂μ) := by
  have hM_nontrivial : Nontrivial M := by
    refine nontrivial_of_ne 1 0 fun h10 ↦ ?_
    have h_one_zero : (1 : Lp ℂ ⊤ μ) = 0 := by rw [← h1, h10, map_zero]
    have h_norm := Lp.norm_one_of_ne_zero (E := ℂ) (NeZero.ne μ)
    rw [h_one_zero, Lp.norm_zero, norm_one] at h_norm
    exact zero_ne_one h_norm
  obtain ⟨γ₀, hγ₀⟩ := @TauCeti.stateSpace_nonempty M _ _ _ hM_nontrivial
  let γSeq := partitionStateSeq μ Γ hpos γ₀
  have hγSeq : ∀ n x, γSeq n x ∈ TauCeti.stateSpace M :=
    partitionStateSeq_mem_stateSpace μ Γ h1 hpos hγ₀
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have hex : ∀ x : K, ∃ φ ∈ TauCeti.stateSpace M, Tendsto (fun n ↦ γSeq n x) 𝒰 (𝓝 φ) :=
    fun x ↦ TauCeti.isCompact_stateSpace.ultrafilter_le_nhds' (𝒰.map (fun n ↦ γSeq n x))
      (Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ hγSeq n x))
  let γ : K → WeakDual ℂ M := fun x ↦ (hex x).choose
  have hγ_mem : ∀ x : K, γ x ∈ TauCeti.stateSpace M := fun x ↦ (hex x).choose_spec.1
  have hγ_tendsto : ∀ x : K, Tendsto (fun n ↦ γSeq n x) 𝒰 (𝓝 (γ x)) :=
    fun x ↦ (hex x).choose_spec.2
  have hmain : ∀ T : M,
      (NullMeasurable (fun x : K ↦ γ x T) μ ∧ AEStronglyMeasurable (fun x : K ↦ γ x T) μ) ∧
      ((fun x : K ↦ γ x T) =ᵐ[μ] Γ T) := by
    intro T
    let reProc : ℕ → K → ℝ := fun n x ↦ (γSeq n x T).re
    let imProc : ℕ → K → ℝ := fun n x ↦ (γSeq n x T).im
    have hre_mart : Martingale reProc (countableFiltration K) μ :=
      martingale_re_partitionStateSeq μ Γ h1 hpos hγ₀ T
    have him_mart : Martingale imProc (countableFiltration K) μ :=
      martingale_im_partitionStateSeq μ Γ h1 hpos hγ₀ T
    have hre_bdd : ∀ n, eLpNorm (reProc n) 1 μ ≤ ‖T‖₊ := fun n ↦ by
      refine (eLpNorm_le_of_ae_bound (C := ‖T‖)
        ((hre_mart.stronglyMeasurable n).mono ((countableFiltration K).le n)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)).trans ?_
      · rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans
          (TauCeti.norm_apply_le_of_mem_stateSpace (hγSeq n x) T)
      · simp
    have him_bdd : ∀ n, eLpNorm (imProc n) 1 μ ≤ ‖T‖₊ := fun n ↦ by
      refine (eLpNorm_le_of_ae_bound (C := ‖T‖)
        ((him_mart.stronglyMeasurable n).mono ((countableFiltration K).le n)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)).trans ?_
      · rw [Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm _).trans
          (TauCeti.norm_apply_le_of_mem_stateSpace (hγSeq n x) T)
      · simp
    have hre_ae := hre_mart.submartingale.ae_tendsto_limitProcess
      ((iSup_le hre_bdd).trans_lt ENNReal.coe_lt_top)
    have him_ae := him_mart.submartingale.ae_tendsto_limitProcess
      ((iSup_le him_bdd).trans_lt ENNReal.coe_lt_top)
    let reLim : K → ℝ := (countableFiltration K).limitProcess reProc μ
    let imLim : K → ℝ := (countableFiltration K).limitProcess imProc μ
    let L : K → ℂ := fun x ↦ ↑(reLim x) + ↑(imLim x) * Complex.I
    have hreLim_sm : StronglyMeasurable reLim :=
      (countableFiltration K).stronglyMeasurable_limit_process'
    have himLim_sm : StronglyMeasurable imLim :=
      (countableFiltration K).stronglyMeasurable_limit_process'
    have hL_sm : StronglyMeasurable L :=
      (Complex.continuous_ofReal.comp_stronglyMeasurable hreLim_sm).add
        ((Complex.continuous_ofReal.comp_stronglyMeasurable himLim_sm).mul_const _)
    have hL_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n ↦ γSeq n x T) atTop (𝓝 (L x)) := by
      filter_upwards [hre_ae, him_ae] with x hrx hix
      have h_decomp : (fun n ↦ γSeq n x T) =
          fun n ↦ ↑(reProc n x) + ↑(imProc n x) * Complex.I :=
        funext fun n ↦ (Complex.re_add_im (γSeq n x T)).symm
      rw [h_decomp]
      exact (Complex.continuous_ofReal.tendsto (reLim x) |>.comp hrx).add
        ((Complex.continuous_ofReal.tendsto (imLim x) |>.comp hix).mul tendsto_const_nhds)
    have hγ_ae_L : (fun x : K ↦ γ x T) =ᵐ[μ] L := by
      filter_upwards [hL_tendsto] with x hx
      have hx_u : Tendsto (fun n ↦ γSeq n x T) 𝒰 (𝓝 (γ x T)) :=
        (WeakDual.continuous_eval continuous_id T).tendsto (γ x) |>.comp (hγ_tendsto x)
      exact tendsto_nhds_unique hx_u (hx.mono_left (Ultrafilter.of_le atTop))
    have hL_int : Integrable L μ := by
      refine Integrable.of_bound hL_sm.aestronglyMeasurable ‖T‖ ?_
      filter_upwards [hL_tendsto] with x hx
      exact le_of_tendsto hx.norm (Eventually.of_forall fun n ↦
        TauCeti.norm_apply_le_of_mem_stateSpace (hγSeq n x) T)
    have hL_setInt : ∀ i : ℕ, ∀ A : Set K, MeasurableSet[countableFiltration K i] A →
        ∫ x in A, L x ∂μ = ∫ y in A, (Γ T : K → ℂ) y ∂μ := by
      intro i A hA
      have h_dom : Tendsto (fun n ↦ ∫ x in A, γSeq n x T ∂μ) atTop (𝓝 (∫ x in A, L x ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (μ := μ.restrict A)
          (fun _ : K ↦ ‖T‖) (fun n ↦ ?_) (integrable_const ‖T‖) (fun n ↦ ?_)
          (ae_restrict_of_ae hL_tendsto)
        · exact ((stronglyMeasurable_partitionStateSeq_apply μ Γ hpos γ₀ n T).mono
            ((countableFiltration K).le n)).aestronglyMeasurable.restrict
        · exact ae_restrict_of_ae (Eventually.of_forall fun x ↦
            TauCeti.norm_apply_le_of_mem_stateSpace (hγSeq n x) T)
      have h_ev : Tendsto (fun n ↦ ∫ x in A, γSeq n x T ∂μ) atTop
          (𝓝 (∫ y in A, (Γ T : K → ℂ) y ∂μ)) := by
        refine tendsto_atTop_of_eventually_const (i₀ := i) fun n hn ↦ ?_
        exact setIntegral_partitionStateSeq μ Γ h1 hpos hγ₀ hn T hA
      exact tendsto_nhds_unique h_dom h_ev
    have hL_ae_Γ : L =ᵐ[μ] (Γ T : K → ℂ) :=
      ae_eq_of_forall_countableFiltration_setIntegral_eq μ hL_int
        ((Lp.memLp (Γ T)).integrable le_top) hL_setInt
    have hγ_ae_Γ : (fun x : K ↦ γ x T) =ᵐ[μ] (Γ T : K → ℂ) := hγ_ae_L.trans hL_ae_Γ
    have hγ_asm : AEStronglyMeasurable (fun x : K ↦ γ x T) μ :=
      hL_sm.aestronglyMeasurable.congr hγ_ae_L.symm
    have hγ_nm : NullMeasurable (fun x : K ↦ γ x T) μ :=
      hL_sm.measurable.nullMeasurable.congr hγ_ae_L.symm
    exact ⟨⟨hγ_nm, hγ_asm⟩, hγ_ae_Γ⟩
  exact ⟨γ, hγ_mem, fun T ↦ (hmain T).1, fun T ↦ (hmain T).2,
    fun T ↦ integral_congr_ae (hmain T).2⟩

/-- The Bochner integral of an a.e.-strongly measurable function with respect to the completion
`μ.completion` coincides with its Bochner integral with respect to `μ`. -/
theorem integral_completion_eq_of_aestronglyMeasurable {K E : Type*} [mK : MeasurableSpace K]
    (μ : Measure K) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : K → E} (hf : AEStronglyMeasurable f μ) :
    ∫ x : NullMeasurableSpace K μ, f x ∂μ.completion = ∫ x : K, f x ∂μ := by
  obtain ⟨g, hg_sm, hfg⟩ := hf
  have hm : mK ≤ NullMeasurableSpace.instMeasurableSpace (μ := μ) :=
    fun _ hs ↦ hs.nullMeasurableSet
  have htrim : μ.completion.trim hm = μ := by
    refine @Measure.ext K mK _ μ fun s hs ↦ ?_
    exact trim_measurableSet_eq (μ := μ.completion) hm hs
  have h1 : ∫ x : NullMeasurableSpace K μ, f x ∂μ.completion =
      ∫ x : NullMeasurableSpace K μ, g x ∂μ.completion :=
    integral_congr_ae hfg
  have h2 : ∫ x : NullMeasurableSpace K μ, g x ∂μ.completion = ∫ x : K, g x ∂μ := by
    have ht := integral_trim (μ := μ.completion) hm hg_sm
    rwa [htrim] at ht
  exact h1.trans (h2.trans (integral_congr_ae hfg.symm))

/-- Completion-measurable formulation of `exists_stateSpace_lifting_of_positiveLinearMap`,
recording explicit measurability with respect to `NullMeasurableSpace K μ` and equality of
integrals against `μ.completion`. -/
theorem exists_stateSpace_lifting_of_positiveLinearMap_completion
    {M : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ]
    (Γ : M →ₗ[ℂ] Lp ℂ ⊤ μ) (h1 : Γ 1 = 1) (hpos : ∀ a : M, 0 ≤ a → 0 ≤ Γ a) :
    ∃ γ : K → WeakDual ℂ M,
      (∀ x : K, γ x ∈ TauCeti.stateSpace M) ∧
      (∀ T : M, @Measurable (NullMeasurableSpace K μ) ℂ _ _
          (fun x : NullMeasurableSpace K μ ↦ γ x T) ∧
        AEStronglyMeasurable (fun x : K ↦ γ x T) μ) ∧
      (∀ T : M, (fun x : K ↦ γ x T) =ᵐ[μ] Γ T) ∧
      (∀ T : M, ∫ x : NullMeasurableSpace K μ, γ x T ∂μ.completion =
        ∫ x : K, (Γ T : K → ℂ) x ∂μ) := by
  obtain ⟨γ, hmem, hmeas, hae, hint⟩ :=
    exists_stateSpace_lifting_of_positiveLinearMap μ Γ h1 hpos
  refine ⟨γ, hmem, fun T ↦ ⟨(hmeas T).1.measurable', (hmeas T).2⟩, hae, fun T ↦ ?_⟩
  exact (integral_completion_eq_of_aestronglyMeasurable μ (hmeas T).2).trans (hint T)

end MartingaleStateLifting

section Witnesses

private noncomputable def boolUniformMeasure : Measure Bool :=
  Measure.uniformOfFinset (Finset.univ : Finset Bool)

private lemma isProbabilityMeasure_boolUniformMeasure :
    IsProbabilityMeasure boolUniformMeasure :=
  ⟨by rw [boolUniformMeasure, Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩

private lemma boolUniformMeasure_singleton (b : Bool) :
    boolUniformMeasure {b} = 2⁻¹ := by
  rw [boolUniformMeasure, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ b)]
  simp

private lemma boolUniformMeasure_singleton_pos (b : Bool) :
    0 < boolUniformMeasure {b} := by
  rw [boolUniformMeasure_singleton]
  simp

private lemma boolUniformMeasure_ae_iff {f g : Bool → ℂ} :
    f =ᵐ[boolUniformMeasure] g ↔ ∀ b : Bool, f b = g b := by
  refine ⟨fun h b ↦ ?_, fun h ↦ Eventually.of_forall h⟩
  by_contra hne
  have hsub : ({b} : Set Bool) ⊆ {x : Bool | f x ≠ g x} := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    simpa [hx] using hne
  have hzero : boolUniformMeasure {b} = 0 := measure_mono_null hsub (ae_iff.mp h)
  exact (boolUniformMeasure_singleton_pos b).ne' hzero

/-- **Positive benchmark witness on `Bool`**: equipping `Bool` with its uniform probability
measure (`μ {true} = 2⁻¹`, `μ {false} = 2⁻¹`) and `M = ℂ × ℂ` with the unital positive diagonal
embedding into `L^∞(Bool, μ)`, `exists_stateSpace_lifting_of_positiveLinearMap` lifts `Γ` to a
genuine state-valued map `γ` satisfying `γ true (z₁, z₂) = z₁` and `γ false (z₁, z₂) = z₂`
everywhere on `Bool`. -/
theorem exists_bool_uniform_stateSpace_lifting_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (Γ : (ℂ × ℂ) →ₗ[ℂ] Lp ℂ ⊤ μ) (γ : Bool → WeakDual ℂ (ℂ × ℂ)),
      μ {true} = 2⁻¹ ∧ μ {false} = 2⁻¹ ∧
      Γ 1 = 1 ∧
      (∀ a : ℂ × ℂ, 0 ≤ a → 0 ≤ Γ a) ∧
      (∀ b : Bool, γ b ∈ TauCeti.stateSpace (ℂ × ℂ)) ∧
      (∀ T : ℂ × ℂ, (fun b : Bool ↦ γ b T) =ᵐ[μ] Γ T) ∧
      (∀ T : ℂ × ℂ, γ true T = T.1 ∧ γ false T = T.2) := by
  let emb : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hemb : Topology.IsEmbedding emb :=
    (continuous_of_discreteTopology.isClosedEmbedding
      (by rintro (_ | _) (_ | _) h <;> simp_all [emb])).isEmbedding
  let mBool : MetricSpace Bool := hemb.comapMetricSpace emb
  let μ : Measure Bool := boolUniformMeasure
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_boolUniformMeasure
  let φ : (ℂ × ℂ) → Bool → ℂ := fun T b ↦ if b then T.1 else T.2
  have hφ_mem : ∀ T : ℂ × ℂ, MemLp (φ T) ⊤ μ := fun T ↦
    memLp_top_of_bound continuous_of_discreteTopology.aestronglyMeasurable
      (max ‖T.1‖ ‖T.2‖) (Eventually.of_forall fun b ↦ by cases b <;> simp [φ])
  let Γ : (ℂ × ℂ) →ₗ[ℂ] Lp ℂ ⊤ μ :=
    { toFun := fun T ↦ (hφ_mem T).toLp (φ T)
      map_add' := fun T₁ T₂ ↦ by
        rw [← MemLp.toLp_add (hφ_mem T₁) (hφ_mem T₂)]
        exact MemLp.toLp_congr (hφ_mem (T₁ + T₂)) ((hφ_mem T₁).add (hφ_mem T₂))
          (Eventually.of_forall fun b ↦ by cases b <;> rfl)
      map_smul' := fun c T ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (hφ_mem T)]
        exact MemLp.toLp_congr (hφ_mem (c • T)) ((hφ_mem T).const_smul c)
          (Eventually.of_forall fun b ↦ by cases b <;> rfl) }
  have h1 : Γ 1 = 1 := by
    ext1
    filter_upwards [(hφ_mem 1).coeFn_toLp, Lp.coeFn_one (E := ℂ) (μ := μ)] with b hb1 hb2
    cases b <;> simp [Γ, φ, hb2]
  have hpos : ∀ T : ℂ × ℂ, 0 ≤ T → 0 ≤ Γ T := by
    intro T hT
    rw [← Lp.coeFn_nonneg]
    filter_upwards [(hφ_mem T).coeFn_toLp] with b hb
    change (0 : ℂ) ≤ ((hφ_mem T).toLp (φ T) : Bool → ℂ) b
    rw [hb]
    cases b
    · exact hT.2
    · exact hT.1
  obtain ⟨γ, hγ_state, _, hγ_ae, _⟩ :=
    @exists_stateSpace_lifting_of_positiveLinearMap (ℂ × ℂ) _ _ _ Bool mBool _ _ _ μ hμ Γ h1 hpos
  refine ⟨μ, hμ, Γ, γ, boolUniformMeasure_singleton true, boolUniformMeasure_singleton false,
    h1, hpos, hγ_state, hγ_ae, fun T ↦ ?_⟩
  have hae_pt : (fun b : Bool ↦ γ b T) =ᵐ[μ] φ T := (hγ_ae T).trans (hφ_mem T).coeFn_toLp
  have hpt := boolUniformMeasure_ae_iff.mp hae_pt
  exact ⟨by simpa [φ] using hpt true, by simpa [φ] using hpt false⟩

/-- **Sharpness witness when unitality fails**: on `M = ℂ × ℂ` and `Bool` equipped with the
uniform probability measure, the zero linear map `Γ = 0` is `ℂ`-linear and positive, violates
`Γ 1 = 1`, and admits no `TauCeti.stateSpace`-valued lifting `γ` satisfying
`(fun b ↦ γ b T) =ᵐ[μ] Γ T`. -/
theorem exists_positiveLinearMap_not_unital_no_stateSpace_lifting :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (Γ : (ℂ × ℂ) →ₗ[ℂ] Lp ℂ ⊤ μ),
      (∀ a : ℂ × ℂ, 0 ≤ a → 0 ≤ Γ a) ∧
      Γ 1 ≠ 1 ∧
      ¬ ∃ γ : Bool → WeakDual ℂ (ℂ × ℂ),
        (∀ b : Bool, γ b ∈ TauCeti.stateSpace (ℂ × ℂ)) ∧
        (∀ T : ℂ × ℂ, (fun b : Bool ↦ γ b T) =ᵐ[μ] Γ T) := by
  let μ : Measure Bool := boolUniformMeasure
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_boolUniformMeasure
  let Γ : (ℂ × ℂ) →ₗ[ℂ] Lp ℂ ⊤ μ := 0
  refine ⟨μ, hμ, Γ, fun _ _ ↦ le_rfl, ?_, ?_⟩
  · intro h1
    have hnorm := Lp.norm_one_of_ne_zero (E := ℂ) (NeZero.ne μ)
    have hzero : (1 : Lp ℂ ⊤ μ) = 0 := h1.symm
    rw [hzero, Lp.norm_zero, norm_one] at hnorm
    exact zero_ne_one hnorm
  · rintro ⟨γ, hγ_state, hγ_ae⟩
    have hae1 : (fun b : Bool ↦ γ b 1) =ᵐ[μ] (fun _ : Bool ↦ (0 : ℂ)) :=
      (hγ_ae 1).trans (Lp.coeFn_zero ℂ ⊤ μ)
    have htrue : γ true 1 = 0 := boolUniformMeasure_ae_iff.mp hae1 true
    have hone : γ true 1 = 1 := TauCeti.map_one_of_mem_stateSpace (hγ_state true)
    exact one_ne_zero (hone.symm.trans htrue)

end Witnesses

end ProbabilityTheory
