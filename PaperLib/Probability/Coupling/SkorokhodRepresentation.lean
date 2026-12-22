module

public import PaperLib.MeasureTheory.Constructions.SuslinProbability
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Skorokhod Representation Theorem on Complete Separable Metric and Polish Spaces

This module proves the Skorokhod representation theorem: whenever a sequence of Borel probability
measures `μ : ℕ → ProbabilityMeasure E` converges weakly to `μ₀ : ProbabilityMeasure E` on a
complete separable metric space (or any Polish Borel space), there exist measurable random elements
`X : ℕ → unitInterval → E` and `X₀ : unitInterval → E` on `(unitInterval, volume)` with exact
pushforward laws `μ n` and `μ₀` such that `X n ω → X₀ ω` for `volume`-almost every `ω`.

The proof follows Billingsley's nested continuity-partition construction: form the dominating
convex-combination probability measure `μ_tot = (1 / 2) • μ₀ + ∑' n, 2^{-(n + 2)} • μ n`
(`ProbabilityTheory.dominatingProbabilityMeasure`), build nested finite `μ_tot`-continuity
partitions of shrinking mesh using
`MeasureTheory.Measure.exists_partition_null_frontier_small_last`, transport cells onto contiguous
subintervals of `unitInterval` via `ProbabilityTheory.partitionLeftEndpoint` and
`ProbabilityTheory.partitionRightEndpoint`, take pointwise limits of measurable step approximations
in complete `E`, identify laws by dominated convergence against bounded continuous functions, and
obtain almost-everywhere convergence from portmanteau convergence of interval endpoints.

## Main declarations

- `ProbabilityTheory.dominatingProbabilityMeasure`,
  `ProbabilityTheory.dominatingProbabilityMeasure_def`,
  `ProbabilityTheory.dominatingProbabilityMeasure_apply`,
  `ProbabilityTheory.le_two_mul_dominatingProbabilityMeasure`,
  `ProbabilityTheory.le_pow_mul_dominatingProbabilityMeasure`,
  `ProbabilityTheory.measure_eq_zero_of_dominatingProbabilityMeasure_eq_zero`,
  `ProbabilityTheory.frontier_eq_zero_of_dominatingProbabilityMeasure`:
  dominating probability measure of a sequence and its limit.
- `ProbabilityTheory.partitionLeftEndpoint`,
  `ProbabilityTheory.partitionRightEndpoint`,
  `ProbabilityTheory.partitionLeftEndpoint_def`,
  `ProbabilityTheory.partitionRightEndpoint_def`,
  `ProbabilityTheory.partitionRightEndpoint_eq_left_add`,
  `ProbabilityTheory.partitionLeftEndpoint_bot`,
  `ProbabilityTheory.partitionLeftEndpoint_nonneg`,
  `ProbabilityTheory.partitionLeftEndpoint_le_right`,
  `ProbabilityTheory.partitionRightEndpoint_le_left_of_lt`,
  `ProbabilityTheory.partitionRightEndpoint_le_one`,
  `ProbabilityTheory.existsUnique_mem_Ico_partitionEndpoints`,
  `ProbabilityTheory.tendsto_partitionLeftEndpoint`,
  `ProbabilityTheory.tendsto_partitionRightEndpoint`:
  cumulative partition endpoints on `unitInterval` and their portmanteau convergence.
- `ProbabilityTheory.exists_ae_tendsto_of_tendsto_probabilityMeasure`:
  Skorokhod representation theorem on a complete separable metric Borel space.
- `ProbabilityTheory.exists_ae_tendsto_of_tendsto_probabilityMeasure_polish`:
  Skorokhod representation theorem on any Polish Borel space.
- `ProbabilityTheory.exists_ae_tendsto_of_tendsto_probabilityMeasure_nnreal_prod_unitInterval`:
  specialization to weak convergence on `ProbabilityMeasure (ℝ≥0 × unitInterval)`.
- `ProbabilityTheory.tendsto_diracProba_inv_succ`,
  `ProbabilityTheory.exists_ae_tendsto_diracProba_inv_succ`,
  `ProbabilityTheory.not_exists_ae_tendsto_diracProba_nat`:
  explicit Dirac examples and a counterexample on `ℝ`.

## References

* Siva Athreya, Frank den Hollander, Adrian Röllin, *The Moran model with random resampling
  rates*, arXiv:2402.01333 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Topology unitInterval BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### Dominating probability measure of a sequence -/

section DominatingMeasure

variable {E : Type*} [MeasurableSpace E]

private lemma tsum_inv_two_pow_eq_two : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n) = 2 := by
  rw [ENNReal.tsum_geometric, ← ENNReal.inv_two_add_inv_two,
    ENNReal.add_sub_cancel_right (by simp), inv_inv]

private lemma tsum_inv_two_pow_add_one : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) = 1 := by
  have hshift :
      (fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) = fun k ↦ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k :=
    funext fun k ↦ by rw [pow_succ']
  rw [hshift, ENNReal.tsum_mul_left, tsum_inv_two_pow_eq_two,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma tsum_inv_two_pow_add_two :
    (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 2)) = (1 / 2 : ℝ≥0∞) := by
  have hshift :
      (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 2)) = fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ n :=
    funext fun n ↦ by rw [add_comm, pow_add]
  rw [hshift, ENNReal.tsum_mul_left, tsum_inv_two_pow_eq_two, pow_two, mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one, one_div]

/-- The countable convex combination `(1 / 2) • μ₀ + ∑' n, 2^{-(n + 2)} • μ n` dominating a
probability measure `μ₀` and a sequence `μ : ℕ → ProbabilityMeasure E`. Every set null under this
dominating measure is simultaneously null under `μ₀` and under every `μ n`. -/
noncomputable def dominatingProbabilityMeasure (μ₀ : ProbabilityMeasure E)
    (μ : ℕ → ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨(1 / 2 : ℝ≥0∞) • (μ₀ : Measure E) +
    Measure.sum (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 2) • (μ n : Measure E)), by
      refine ⟨?_⟩
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        measure_univ, mul_one, Measure.sum_apply _ MeasurableSet.univ, tsum_inv_two_pow_add_two,
        one_div, ENNReal.inv_two_add_inv_two]⟩

/-- Definitional expansion of `dominatingProbabilityMeasure` as a measure on `E`. -/
theorem dominatingProbabilityMeasure_def (μ₀ : ProbabilityMeasure E)
    (μ : ℕ → ProbabilityMeasure E) :
    (dominatingProbabilityMeasure μ₀ μ : Measure E) =
      (1 / 2 : ℝ≥0∞) • (μ₀ : Measure E) +
        Measure.sum (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 2) • (μ n : Measure E)) := by
  rfl

@[simp, grind =]
theorem dominatingProbabilityMeasure_apply (μ₀ : ProbabilityMeasure E)
    (μ : ℕ → ProbabilityMeasure E) {s : Set E} (hs : MeasurableSet s) :
    (dominatingProbabilityMeasure μ₀ μ : Measure E) s =
      (1 / 2 : ℝ≥0∞) * (μ₀ : Measure E) s +
        ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 2) * (μ n : Measure E) s := by
  rw [dominatingProbabilityMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Measure.sum_apply _ hs]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- The limit measure `μ₀` is bounded everywhere by `2` times the dominating probability measure. -/
theorem le_two_mul_dominatingProbabilityMeasure (μ₀ : ProbabilityMeasure E)
    (μ : ℕ → ProbabilityMeasure E) (s : Set E) :
    (μ₀ : Measure E) s ≤ 2 * (dominatingProbabilityMeasure μ₀ μ : Measure E) s := by
  have hle : (1 / 2 : ℝ≥0∞) • (μ₀ : Measure E) ≤ dominatingProbabilityMeasure μ₀ μ := by
    rw [dominatingProbabilityMeasure_def]
    exact Measure.le_add_right le_rfl
  have hs := hle s
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, one_div] at hs
  calc
    (μ₀ : Measure E) s = 2 * ((2 : ℝ≥0∞)⁻¹ * (μ₀ : Measure E) s) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (dominatingProbabilityMeasure μ₀ μ : Measure E) s := by gcongr

/-- Each term `μ n` is bounded everywhere by `2 ^ (n + 2)` times the dominating measure. -/
theorem le_pow_mul_dominatingProbabilityMeasure (μ₀ : ProbabilityMeasure E)
    (μ : ℕ → ProbabilityMeasure E) (n : ℕ) (s : Set E) :
    (μ n : Measure E) s ≤ 2 ^ (n + 2) * (dominatingProbabilityMeasure μ₀ μ : Measure E) s := by
  have hle : (2 : ℝ≥0∞)⁻¹ ^ (n + 2) • (μ n : Measure E) ≤ dominatingProbabilityMeasure μ₀ μ := by
    rw [dominatingProbabilityMeasure_def]
    exact (Measure.le_sum (fun m : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (m + 2) • (μ m : Measure E)) n).trans
      (Measure.le_add_left le_rfl)
  have hs := hle s
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hs
  have hcancel : (2 : ℝ≥0∞) ^ (n + 2) * (2 : ℝ≥0∞)⁻¹ ^ (n + 2) = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  calc
    (μ n : Measure E) s = 2 ^ (n + 2) * ((2 : ℝ≥0∞)⁻¹ ^ (n + 2) * (μ n : Measure E) s) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ 2 ^ (n + 2) * (dominatingProbabilityMeasure μ₀ μ : Measure E) s := by gcongr

/-- Any set null for `dominatingProbabilityMeasure μ₀ μ` is simultaneously null for `μ₀` and
every `μ n`. -/
theorem measure_eq_zero_of_dominatingProbabilityMeasure_eq_zero (μ₀ : ProbabilityMeasure E)
    (μ : ℕ → ProbabilityMeasure E) {s : Set E}
    (hs : (dominatingProbabilityMeasure μ₀ μ : Measure E) s = 0) :
    (μ₀ : Measure E) s = 0 ∧ ∀ n, (μ n : Measure E) s = 0 :=
  ⟨by simpa [hs] using le_two_mul_dominatingProbabilityMeasure μ₀ μ s,
    fun n ↦ by simpa [hs] using le_pow_mul_dominatingProbabilityMeasure μ₀ μ n s⟩

/-- Any continuity set for `dominatingProbabilityMeasure μ₀ μ` is simultaneously a continuity set
for `μ₀` and every `μ n`. -/
theorem frontier_eq_zero_of_dominatingProbabilityMeasure [TopologicalSpace E]
    (μ₀ : ProbabilityMeasure E) (μ : ℕ → ProbabilityMeasure E) {s : Set E}
    (hs : (dominatingProbabilityMeasure μ₀ μ : Measure E) (frontier s) = 0) :
    (μ₀ : Measure E) (frontier s) = 0 ∧ ∀ n, (μ n : Measure E) (frontier s) = 0 :=
  measure_eq_zero_of_dominatingProbabilityMeasure_eq_zero μ₀ μ hs

end DominatingMeasure

/-! ### Cumulative partition endpoints on the unit interval -/

section PartitionEndpoints

private lemma sum_measureReal_eq_measureReal_biUnion {E ι : Type*} [MeasurableSpace E]
    (ν : ProbabilityMeasure E) (P : ι → Set E) (hPm : ∀ i, MeasurableSet (P i))
    (hPd : Pairwise (Disjoint on P)) (s : Finset ι) :
    ∑ i ∈ s, (ν : Measure E).real (P i) = (ν : Measure E).real (⋃ i ∈ s, P i) := by
  rw [measureReal_biUnion_finset (fun i _ j _ hij ↦ hPd hij) (fun i _ ↦ hPm i)]

private lemma sum_measureReal_univ_eq_one {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    (ν : ProbabilityMeasure E) {P : ι → Set E} (hPm : ∀ i, MeasurableSet (P i))
    (hPd : Pairwise (Disjoint on P)) (hPu : (⋃ i, P i) = univ) :
    ∑ i : ι, (ν : Measure E).real (P i) = 1 := by
  rw [sum_measureReal_eq_measureReal_biUnion ν P hPm hPd]
  have huniv : (⋃ i ∈ (Finset.univ : Finset ι), P i) = univ := by
    simpa only [Finset.mem_univ, iUnion_true] using hPu
  rw [huniv]
  simp [measureReal_def]

private lemma tendsto_measureReal_of_null_frontier {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {μ : ℕ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E} (hμ : Tendsto μ atTop (𝓝 μ₀))
    {s : Set E} (hs : (μ₀ : Measure E) (frontier s) = 0) :
    Tendsto (fun n ↦ (μ n : Measure E).real s) atTop (𝓝 ((μ₀ : Measure E).real s)) := by
  have hnn : Tendsto (fun n ↦ μ n s) atTop (𝓝 (μ₀ s)) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hμ
      (by simpa [ProbabilityMeasure.null_iff_toMeasure_null] using hs)
  have hcoe : Tendsto (fun n ↦ ((μ n s : ℝ≥0) : ℝ)) atTop (𝓝 ((μ₀ s : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp hnn
  simpa only [ProbabilityMeasure.coeFn_def, measureReal_def, ENNReal.coe_toNNReal_eq_toReal] using
    hcoe

variable {E ι : Type*} [MeasurableSpace E] [Fintype ι] [LinearOrder ι]

/-- Left endpoint in `[0, 1]` assigned to cell `i` of a finitely indexed family `P` under a
probability measure `ν`, defined as the cumulative `ν`-mass of strictly preceding cells. -/
noncomputable def partitionLeftEndpoint (ν : ProbabilityMeasure E) (P : ι → Set E) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· < i), (ν : Measure E).real (P j)

/-- Right endpoint in `[0, 1]` assigned to cell `i` of a finitely indexed family `P` under a
probability measure `ν`, defined as the cumulative `ν`-mass of cells up to and including `i`. -/
noncomputable def partitionRightEndpoint (ν : ProbabilityMeasure E) (P : ι → Set E) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ i), (ν : Measure E).real (P j)

/-- Definitional formula for `partitionLeftEndpoint`. -/
theorem partitionLeftEndpoint_def (ν : ProbabilityMeasure E) (P : ι → Set E) (i : ι) :
    partitionLeftEndpoint ν P i =
      ∑ j ∈ Finset.univ.filter (· < i), (ν : Measure E).real (P j) := by
  rfl

/-- Definitional formula for `partitionRightEndpoint`. -/
theorem partitionRightEndpoint_def (ν : ProbabilityMeasure E) (P : ι → Set E) (i : ι) :
    partitionRightEndpoint ν P i =
      ∑ j ∈ Finset.univ.filter (· ≤ i), (ν : Measure E).real (P j) := by
  rfl

@[simp, grind =]
theorem partitionRightEndpoint_eq_left_add (ν : ProbabilityMeasure E) (P : ι → Set E) (i : ι) :
    partitionRightEndpoint ν P i = partitionLeftEndpoint ν P i + (ν : Measure E).real (P i) := by
  rw [partitionRightEndpoint_def, partitionLeftEndpoint_def]
  have hfilter : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j; simp [le_iff_eq_or_lt]
  rw [hfilter, Finset.sum_insert (by simp), add_comm]

@[simp, grind =]
theorem partitionLeftEndpoint_bot [OrderBot ι] (ν : ProbabilityMeasure E) (P : ι → Set E) :
    partitionLeftEndpoint ν P ⊥ = 0 := by
  simp [partitionLeftEndpoint_def]

/-- Cumulative left endpoints are nonnegative. -/
theorem partitionLeftEndpoint_nonneg (ν : ProbabilityMeasure E) (P : ι → Set E) (i : ι) :
    0 ≤ partitionLeftEndpoint ν P i :=
  Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- Each cell's left endpoint is at most its right endpoint. -/
theorem partitionLeftEndpoint_le_right (ν : ProbabilityMeasure E) (P : ι → Set E) (i : ι) :
    partitionLeftEndpoint ν P i ≤ partitionRightEndpoint ν P i := by
  rw [partitionRightEndpoint_eq_left_add]
  exact le_add_of_nonneg_right measureReal_nonneg

/-- For strictly ordered indices `i < j`, the right endpoint of cell `i` is at most the left
endpoint of cell `j`. -/
theorem partitionRightEndpoint_le_left_of_lt (ν : ProbabilityMeasure E) (P : ι → Set E)
    {i j : ι} (hij : i < j) :
    partitionRightEndpoint ν P i ≤ partitionLeftEndpoint ν P j := by
  rw [partitionRightEndpoint_def, partitionLeftEndpoint_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ measureReal_nonneg)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_le_of_lt hk hij

/-- For a measurable pairwise-disjoint family `P`, every right endpoint is at most `1`. -/
theorem partitionRightEndpoint_le_one (ν : ProbabilityMeasure E) {P : ι → Set E}
    (hPm : ∀ i, MeasurableSet (P i)) (hPd : Pairwise (Disjoint on P)) (i : ι) :
    partitionRightEndpoint ν P i ≤ 1 := by
  rw [partitionRightEndpoint_def, sum_measureReal_eq_measureReal_biUnion ν P hPm hPd]
  exact measureReal_le_one

/-- Every point `ω : unitInterval` with `ω.1 < 1` falls in a unique half-open cell interval
`[partitionLeftEndpoint ν P i, partitionRightEndpoint ν P i)` of a finite measurable partition
`P` of `E`. -/
theorem existsUnique_mem_Ico_partitionEndpoints [Nonempty ι] (ν : ProbabilityMeasure E)
    {P : ι → Set E} (hPm : ∀ i, MeasurableSet (P i)) (hPd : Pairwise (Disjoint on P))
    (hPu : (⋃ i, P i) = univ) {ω : I} (hω : (ω : ℝ) < 1) :
    ∃! i : ι, partitionLeftEndpoint ν P i ≤ (ω : ℝ) ∧ (ω : ℝ) < partitionRightEndpoint ν P i := by
  let S : Finset ι := Finset.univ.filter (fun j ↦ (ω : ℝ) < partitionRightEndpoint ν P j)
  have hS : S.Nonempty := by
    let imax := (Finset.univ : Finset ι).max' Finset.univ_nonempty
    refine ⟨imax, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have hmax_filter : Finset.univ.filter (· ≤ imax) = Finset.univ := by
      ext j; simp [imax, Finset.le_max']
    rw [partitionRightEndpoint_def, hmax_filter, sum_measureReal_univ_eq_one ν hPm hPd hPu]
    exact hω
  let i₀ := S.min' hS
  have hi₀_lt : (ω : ℝ) < partitionRightEndpoint ν P i₀ :=
    (Finset.mem_filter.1 (Finset.min'_mem S hS)).2
  have hi₀_le : partitionLeftEndpoint ν P i₀ ≤ (ω : ℝ) := by
    by_cases hlt : (Finset.univ.filter (· < i₀)).Nonempty
    · let iprev := (Finset.univ.filter (· < i₀)).max' hlt
      have hiprev_lt : iprev < i₀ := (Finset.mem_filter.1 (Finset.max'_mem _ hlt)).2
      have hiprev_le : partitionRightEndpoint ν P iprev ≤ (ω : ℝ) := by
        have hnot : iprev ∉ S := fun hmem ↦ (not_le_of_gt hiprev_lt) (Finset.min'_le S iprev hmem)
        simpa [S] using hnot
      have hfilter_eq : Finset.univ.filter (· < i₀) = Finset.univ.filter (· ≤ iprev) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hj ↦ Finset.le_max' _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩),
          fun hj ↦ lt_of_le_of_lt hj hiprev_lt⟩
      rw [partitionLeftEndpoint_def, hfilter_eq, ← partitionRightEndpoint_def]
      exact hiprev_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hlt
      rw [partitionLeftEndpoint_def, hlt, Finset.sum_empty]
      exact ω.property.1
  refine ⟨i₀, ⟨hi₀_le, hi₀_lt⟩, fun j ⟨hj_le, hj_lt⟩ ↦ ?_⟩
  rcases lt_trichotomy j i₀ with hlt | rfl | hgt
  · exact absurd (lt_of_lt_of_le hj_lt
      ((partitionRightEndpoint_le_left_of_lt ν P hlt).trans hi₀_le)) (lt_irrefl _)
  · rfl
  · exact absurd (lt_of_lt_of_le hi₀_lt
      ((partitionRightEndpoint_le_left_of_lt ν P hgt).trans hj_le)) (lt_irrefl _)

/-- Under weak convergence `μ n → μ₀`, cumulative left endpoints of a `μ₀`-continuity family
converge to those of `μ₀`. -/
theorem tendsto_partitionLeftEndpoint [TopologicalSpace E] [OpensMeasurableSpace E]
    [HasOuterApproxClosed E] {μ : ℕ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) {P : ι → Set E}
    (hPf : ∀ j, (μ₀ : Measure E) (frontier (P j)) = 0) (i : ι) :
    Tendsto (fun n ↦ partitionLeftEndpoint (μ n) P i) atTop
      (𝓝 (partitionLeftEndpoint μ₀ P i)) := by
  simp_rw [partitionLeftEndpoint_def]
  exact tendsto_finsetSum _ fun j _ ↦ tendsto_measureReal_of_null_frontier hμ (hPf j)

/-- Under weak convergence `μ n → μ₀`, cumulative right endpoints of a `μ₀`-continuity family
converge to those of `μ₀`. -/
theorem tendsto_partitionRightEndpoint [TopologicalSpace E] [OpensMeasurableSpace E]
    [HasOuterApproxClosed E] {μ : ℕ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) {P : ι → Set E}
    (hPf : ∀ j, (μ₀ : Measure E) (frontier (P j)) = 0) (i : ι) :
    Tendsto (fun n ↦ partitionRightEndpoint (μ n) P i) atTop
      (𝓝 (partitionRightEndpoint μ₀ P i)) := by
  simp_rw [partitionRightEndpoint_def]
  exact tendsto_finsetSum _ fun j _ ↦ tendsto_measureReal_of_null_frontier hμ (hPf j)

end PartitionEndpoints

/-! ### Nested continuity partitions and Skorokhod representation -/

section SkorokhodMain

private def NestedIdx (M : ℕ → ℕ) : ℕ → Type
  | 0 => Fin (M 0 + 1)
  | k + 1 => NestedIdx M k ×ₗ Fin (M (k + 1) + 1)

@[instance_reducible]
private def instFintypeNestedIdx (M : ℕ → ℕ) : ∀ k, Fintype (NestedIdx M k)
  | 0 => inferInstanceAs (Fintype (Fin (M 0 + 1)))
  | k + 1 =>
    let _ := instFintypeNestedIdx M k
    Lex.fintype (NestedIdx M k × Fin (M (k + 1) + 1))

@[instance_reducible]
private def instLinearOrderNestedIdx (M : ℕ → ℕ) : ∀ k, LinearOrder (NestedIdx M k)
  | 0 => inferInstanceAs (LinearOrder (Fin (M 0 + 1)))
  | k + 1 =>
    let _ := instLinearOrderNestedIdx M k
    Prod.Lex.instLinearOrder (NestedIdx M k) (Fin (M (k + 1) + 1))

private theorem instNonemptyNestedIdx (M : ℕ → ℕ) : ∀ k, Nonempty (NestedIdx M k)
  | 0 => ⟨(0 : Fin (M 0 + 1))⟩
  | k + 1 =>
    let _ := instNonemptyNestedIdx M k
    ⟨toLex (Classical.arbitrary (NestedIdx M k), (0 : Fin (M (k + 1) + 1)))⟩

attribute [local instance] instFintypeNestedIdx instLinearOrderNestedIdx instNonemptyNestedIdx

private def nestedCell {E : Type*} {M : ℕ → ℕ}
    (A : ∀ k, Fin (M k + 1) → Set E) : ∀ k, NestedIdx M k → Set E
  | 0, i => A 0 i
  | k + 1, p => nestedCell A k (ofLex p).1 ∩ A (k + 1) (ofLex p).2

private def nestedLastCoord {M : ℕ → ℕ} : ∀ k, NestedIdx M k → Fin (M k + 1)
  | 0, i => i
  | _ + 1, p => (ofLex p).2

private lemma nestedCell_subset_last {E : Type*} {M : ℕ → ℕ}
    (A : ∀ k, Fin (M k + 1) → Set E) :
    ∀ k (p : NestedIdx M k), nestedCell A k p ⊆ A k (nestedLastCoord k p)
  | 0, _ => Subset.rfl
  | _ + 1, _ => inter_subset_right

private lemma measurableSet_nestedCell {E : Type*} [MeasurableSpace E] {M : ℕ → ℕ}
    {A : ∀ k, Fin (M k + 1) → Set E} (hAm : ∀ k i, MeasurableSet (A k i)) :
    ∀ k (p : NestedIdx M k), MeasurableSet (nestedCell A k p)
  | 0, i => hAm 0 i
  | k + 1, p => (measurableSet_nestedCell hAm k (ofLex p).1).inter (hAm (k + 1) (ofLex p).2)

private lemma pairwise_disjoint_nestedCell {E : Type*} {M : ℕ → ℕ}
    {A : ∀ k, Fin (M k + 1) → Set E} (hAd : ∀ k, Pairwise (Disjoint on A k)) :
    ∀ k, Pairwise (Disjoint on nestedCell A k)
  | 0 => hAd 0
  | k + 1 => fun p q hpq ↦ by
    have hne : ofLex p ≠ ofLex q := fun h ↦ hpq (ofLex.injective h)
    by_cases h1 : (ofLex p).1 = (ofLex q).1
    · exact (hAd (k + 1) fun h2 ↦ hne (Prod.ext h1 h2)).mono inter_subset_right inter_subset_right
    · exact (pairwise_disjoint_nestedCell hAd k h1).mono inter_subset_left inter_subset_left

private lemma iUnion_nestedCell {E : Type*} {M : ℕ → ℕ}
    {A : ∀ k, Fin (M k + 1) → Set E} (hAu : ∀ k, (⋃ i, A k i) = univ) :
    ∀ k, (⋃ p : NestedIdx M k, nestedCell A k p) = univ
  | 0 => hAu 0
  | k + 1 => by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx1 : x ∈ ⋃ p, nestedCell A k p := by rw [iUnion_nestedCell hAu k]; trivial
    have hx2 : x ∈ ⋃ i, A (k + 1) i := by rw [hAu (k + 1)]; trivial
    obtain ⟨p, hp⟩ := mem_iUnion.1 hx1
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx2
    exact ⟨toLex (p, i), hp, hi⟩

private lemma frontier_nestedCell_eq_zero {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {M : ℕ → ℕ} {A : ∀ k, Fin (M k + 1) → Set E}
    (hAf : ∀ k i, μ (frontier (A k i)) = 0) :
    ∀ k (p : NestedIdx M k), μ (frontier (nestedCell A k p)) = 0
  | 0, i => hAf 0 i
  | k + 1, p =>
    null_frontier_inter (frontier_nestedCell_eq_zero hAf k (ofLex p).1) (hAf (k + 1) (ofLex p).2)

private lemma cellIco_measurableSet {E ι : Type*} [MeasurableSpace E] [Fintype ι] [LinearOrder ι]
    (ν : ProbabilityMeasure E) (P : ι → Set E) (i : ι) :
    MeasurableSet
      {ω : I | partitionLeftEndpoint ν P i ≤ (ω : ℝ) ∧ (ω : ℝ) < partitionRightEndpoint ν P i} :=
  measurableSet_Ico.preimage measurable_subtypeVal

private lemma volume_cellIco {E ι : Type*} [MeasurableSpace E] [Fintype ι] [LinearOrder ι]
    (ν : ProbabilityMeasure E) {P : ι → Set E} (hPm : ∀ i, MeasurableSet (P i))
    (hPd : Pairwise (Disjoint on P)) (i : ι) :
    (volume : Measure I)
        {ω : I | partitionLeftEndpoint ν P i ≤ (ω : ℝ) ∧ (ω : ℝ) < partitionRightEndpoint ν P i} =
      (ν : Measure E) (P i) := by
  let L : I := ⟨partitionLeftEndpoint ν P i, partitionLeftEndpoint_nonneg ν P i,
    (partitionLeftEndpoint_le_right ν P i).trans (partitionRightEndpoint_le_one ν hPm hPd i)⟩
  let R : I := ⟨partitionRightEndpoint ν P i,
    (partitionLeftEndpoint_nonneg ν P i).trans (partitionLeftEndpoint_le_right ν P i),
    partitionRightEndpoint_le_one ν hPm hPd i⟩
  change (volume : Measure I) (Ico L R) = _
  rw [unitInterval.volume_Ico]
  change ENNReal.ofReal (partitionRightEndpoint ν P i - partitionLeftEndpoint ν P i) = _
  rw [partitionRightEndpoint_eq_left_add, add_sub_cancel_left, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private noncomputable def cellRep {E : Type*} (x₀ : E) (s : Set E) : E := by
  classical
  exact if h : s.Nonempty then h.choose else x₀

private lemma cellRep_mem {E : Type*} {x₀ : E} {s : Set E} (hs : s.Nonempty) :
    cellRep x₀ s ∈ s := by
  unfold cellRep; split_ifs; exact hs.choose_spec

private lemma ae_notMem_of_measure_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : μ s = 0) : ∀ᵐ x ∂μ, x ∉ s := by
  rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hs

private lemma exists_forall_ge_notMem_of_notMem_limsup {α : Type*} {s : ℕ → Set α} {x : α}
    (hx : x ∉ limsup s atTop) : ∃ K : ℕ, ∀ k ≥ K, x ∉ s k := by
  rw [limsup_eq_iInf_iSup_of_nat] at hx
  simpa only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, mem_iInter, mem_iUnion,
    not_forall, not_exists] using hx

private lemma ae_lt_one_unitInterval : ∀ᵐ ω : I ∂(volume : Measure I), (ω : ℝ) < 1 := by
  filter_upwards [ae_notMem_of_measure_eq_zero (measure_singleton (1 : I))] with ω hω
  exact lt_of_le_of_ne ω.property.2 fun h ↦ hω (Subtype.ext h)

private lemma exists_pow_half_succ_lt {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ k ≥ K, (1 / 2 : ℝ) ^ (k + 1) < ε := by
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨k₀, hk₀⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
  refine ⟨max K k₀, le_max_left K k₀, ?_⟩
  exact (pow_le_pow_of_le_one (by positivity) (by norm_num)
    (Nat.add_le_add_right (le_max_right K k₀) 1)).trans_lt hk₀

private lemma dist_lt_pow_half_of_mem_ball {E : Type*} [PseudoMetricSpace E] {c x y : E} {k : ℕ}
    (hx : x ∈ Metric.ball c ((1 / 2 : ℝ) ^ (k + 2)))
    (hy : y ∈ Metric.ball c ((1 / 2 : ℝ) ^ (k + 2))) :
    dist x y < (1 / 2 : ℝ) ^ (k + 1) := by
  have htri := dist_triangle_right x y c
  have h1 := Metric.mem_ball.1 hx
  have h2 := Metric.mem_ball.1 hy
  have hsum : (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) := by ring
  linarith

section CellHelpers

variable {E ι : Type*} [MeasurableSpace E] [Fintype ι] [LinearOrder ι] [Nonempty ι]
  (ν : ProbabilityMeasure E) {P : ι → Set E} (hPm : ∀ i, MeasurableSet (P i))
  (hPd : Pairwise (Disjoint on P)) (hPu : (⋃ i, P i) = univ)

private noncomputable def cellIndex (ω : I) : ι :=
  if hω : (ω : ℝ) < 1 then
    (existsUnique_mem_Ico_partitionEndpoints ν hPm hPd hPu hω).exists.choose
  else
    Classical.arbitrary ι

private lemma cellIndex_spec {ω : I} (hω : (ω : ℝ) < 1) :
    partitionLeftEndpoint ν P (cellIndex ν hPm hPd hPu ω) ≤ (ω : ℝ) ∧
      (ω : ℝ) < partitionRightEndpoint ν P (cellIndex ν hPm hPd hPu ω) := by
  unfold cellIndex; split_ifs
  exact (existsUnique_mem_Ico_partitionEndpoints ν hPm hPd hPu hω).exists.choose_spec

private lemma cellIndex_eq_of_mem {ω : I} (hω : (ω : ℝ) < 1) {i : ι}
    (hL : partitionLeftEndpoint ν P i ≤ (ω : ℝ))
    (hR : (ω : ℝ) < partitionRightEndpoint ν P i) :
    cellIndex ν hPm hPd hPu ω = i :=
  (existsUnique_mem_Ico_partitionEndpoints ν hPm hPd hPu hω).unique
    (cellIndex_spec ν hPm hPd hPu hω) ⟨hL, hR⟩

private lemma nonempty_of_cellIndex {ω : I} (hω : (ω : ℝ) < 1) :
    (P (cellIndex ν hPm hPd hPu ω)).Nonempty := by
  have hspec := cellIndex_spec ν hPm hPd hPu hω
  have hpos : 0 < (ν : Measure E).real (P (cellIndex ν hPm hPd hPu ω)) := by
    have hlt := lt_of_le_of_lt hspec.1 hspec.2
    rw [partitionRightEndpoint_eq_left_add] at hlt; linarith
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hpos

private lemma measurable_stepFun (x : ι → E) (x₀ : E) :
    Measurable (fun ω : I ↦ if (ω : ℝ) < 1 then x (cellIndex ν hPm hPd hPu ω) else x₀) := by
  classical
  intro s _
  have hpre :
      (fun ω : I ↦ if (ω : ℝ) < 1 then x (cellIndex ν hPm hPd hPu ω) else x₀) ⁻¹' s =
        (⋃ i ∈ Finset.univ.filter (fun i ↦ x i ∈ s),
          {ω : I | partitionLeftEndpoint ν P i ≤ (ω : ℝ) ∧
            (ω : ℝ) < partitionRightEndpoint ν P i}) ∪
        ({ω : I | ¬ (ω : ℝ) < 1} ∩ {ω : I | x₀ ∈ s}) := by
    ext ω
    by_cases hω : (ω : ℝ) < 1
    · simp only [mem_preimage, hω, ite_true, mem_union, mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_inter_iff, mem_ofPred_eq, not_true_eq_false, false_and,
        or_false]
      refine ⟨fun hx ↦ ⟨cellIndex ν hPm hPd hPu ω, hx, cellIndex_spec ν hPm hPd hPu hω⟩, ?_⟩
      rintro ⟨i, hi, hL, hR⟩
      rwa [cellIndex_eq_of_mem ν hPm hPd hPu hω hL hR]
    · simp only [mem_preimage, hω, ite_false, mem_union, mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_inter_iff, mem_ofPred_eq, not_false_eq_true, true_and]
      refine ⟨Or.inr, ?_⟩
      rintro (⟨i, _, _, hR⟩ | hx)
      · exact absurd (lt_of_lt_of_le hR (partitionRightEndpoint_le_one ν hPm hPd i)) hω
      · exact hx
  rw [hpre]
  refine (Finset.measurableSet_biUnion _ fun i _ ↦ cellIco_measurableSet ν P i).union ?_
  refine ((measurableSet_lt measurable_subtypeVal measurable_const).compl).inter ?_
  by_cases hx₀ : x₀ ∈ s <;> simp [hx₀]

private lemma integral_stepFun_eq_sum (x : ι → E) (x₀ : E) (f : E → ℝ) :
    ∫ ω : I, f (if (ω : ℝ) < 1 then x (cellIndex ν hPm hPd hPu ω) else x₀) ∂(volume : Measure I) =
      ∑ i : ι, (ν : Measure E).real (P i) * f (x i) := by
  have hae_eq :
      (fun ω : I ↦ f (if (ω : ℝ) < 1 then x (cellIndex ν hPm hPd hPu ω) else x₀)) =ᵐ[volume]
        fun ω : I ↦ ∑ i : ι,
          {ω : I | partitionLeftEndpoint ν P i ≤ (ω : ℝ) ∧
            (ω : ℝ) < partitionRightEndpoint ν P i}.indicator (fun _ ↦ f (x i)) ω := by
    filter_upwards [ae_lt_one_unitInterval] with ω hω
    simp only [hω, ite_true]
    symm
    refine (Finset.sum_eq_single (cellIndex ν hPm hPd hPu ω) ?_ (by simp)).trans ?_
    · intro j _ hj
      refine indicator_of_notMem ?_ _
      rintro ⟨hL, hR⟩
      exact hj (cellIndex_eq_of_mem ν hPm hPd hPu hω hL hR).symm
    · exact indicator_of_mem (cellIndex_spec ν hPm hPd hPu hω) _
  rw [integral_congr_ae hae_eq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const _ (cellIco_measurableSet ν P i), smul_eq_mul, measureReal_def,
      volume_cellIco ν hPm hPd i, ← measureReal_def]
  · intro i _
    exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
      (cellIco_measurableSet ν P i)

end CellHelpers

section NestedHelpers

variable {E : Type*} [MeasurableSpace E] {M : ℕ → ℕ} {A : ∀ k, Fin (M k + 1) → Set E}
  (hAm : ∀ k i, MeasurableSet (A k i)) (hAd : ∀ k, Pairwise (Disjoint on A k))
  (hAu : ∀ k, (⋃ i, A k i) = univ)

include hAm hAd hAu in
private lemma sum_measureReal_nestedCell_filter_fst (ν : ProbabilityMeasure E) (k : ℕ)
    (P : NestedIdx M k → Prop) [DecidablePred P] :
    ∑ q ∈ Finset.univ.filter (fun q : NestedIdx M (k + 1) ↦ P (ofLex q).1),
        (ν : Measure E).real (nestedCell A (k + 1) q) =
      ∑ γ ∈ Finset.univ.filter P, (ν : Measure E).real (nestedCell A k γ) := by
  have hbij :
      ∑ q ∈ Finset.univ.filter (fun q : NestedIdx M (k + 1) ↦ P (ofLex q).1),
          (ν : Measure E).real (nestedCell A (k + 1) q) =
        ∑ x ∈ (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin (M (k + 1) + 1))),
          (ν : Measure E).real (nestedCell A (k + 1) (toLex x)) := by
    refine Finset.sum_bij (fun q _ ↦ ofLex q) ?_ (fun _ _ _ _ h ↦ ofLex.injective h) ?_
      (fun _ _ ↦ rfl)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp [Finset.mem_product, hq]
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hx
      exact ⟨toLex x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hm : ∀ j, MeasurableSet (nestedCell A k γ ∩ A (k + 1) j) :=
    fun j ↦ (measurableSet_nestedCell hAm k γ).inter (hAm (k + 1) j)
  have hd : Pairwise (Disjoint on fun j ↦ nestedCell A k γ ∩ A (k + 1) j) :=
    fun i j hij ↦ (hAd (k + 1) hij).mono inter_subset_right inter_subset_right
  have hu : (⋃ j ∈ (Finset.univ : Finset (Fin (M (k + 1) + 1))),
      (nestedCell A k γ ∩ A (k + 1) j)) = nestedCell A k γ := by
    simp only [Finset.mem_univ, iUnion_true, ← inter_iUnion, hAu (k + 1), inter_univ]
  change ∑ j ∈ Finset.univ, (ν : Measure E).real (nestedCell A k γ ∩ A (k + 1) j) = _
  rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hd hij) (fun j _ ↦ hm j), hu]

include hAm hAd hAu in
private lemma partitionLeftEndpoint_nestedCell_le (ν : ProbabilityMeasure E) (k : ℕ)
    (p : NestedIdx M (k + 1)) :
    partitionLeftEndpoint ν (nestedCell A k) (ofLex p).1 ≤
      partitionLeftEndpoint ν (nestedCell A (k + 1)) p := by
  rw [partitionLeftEndpoint_def, partitionLeftEndpoint_def,
    ← sum_measureReal_nestedCell_filter_fst hAm hAd hAu ν k (· < (ofLex p).1)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) (fun _ _ _ ↦ measureReal_nonneg)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  exact Prod.Lex.lt_iff.2 (Or.inl hq)

include hAm hAd hAu in
private lemma partitionRightEndpoint_nestedCell_le (ν : ProbabilityMeasure E) (k : ℕ)
    (p : NestedIdx M (k + 1)) :
    partitionRightEndpoint ν (nestedCell A (k + 1)) p ≤
      partitionRightEndpoint ν (nestedCell A k) (ofLex p).1 := by
  rw [partitionRightEndpoint_def, partitionRightEndpoint_def,
    ← sum_measureReal_nestedCell_filter_fst hAm hAd hAu ν k (· ≤ (ofLex p).1)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) (fun _ _ _ ↦ measureReal_nonneg)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  exact Prod.Lex.monotone_fst q p hq

private lemma cellIndex_nestedCell_proj (ν : ProbabilityMeasure E) (k : ℕ) {ω : I}
    (hω : (ω : ℝ) < 1) :
    (ofLex (cellIndex ν (measurableSet_nestedCell hAm (k + 1))
      (pairwise_disjoint_nestedCell hAd (k + 1)) (iUnion_nestedCell hAu (k + 1)) ω)).1 =
      cellIndex ν (measurableSet_nestedCell hAm k)
        (pairwise_disjoint_nestedCell hAd k) (iUnion_nestedCell hAu k) ω := by
  have hspec := cellIndex_spec ν (measurableSet_nestedCell hAm (k + 1))
    (pairwise_disjoint_nestedCell hAd (k + 1)) (iUnion_nestedCell hAu (k + 1)) hω
  have hL := (partitionLeftEndpoint_nestedCell_le hAm hAd hAu ν k _).trans hspec.1
  have hR := lt_of_lt_of_le hspec.2 (partitionRightEndpoint_nestedCell_le hAm hAd hAu ν k _)
  exact (cellIndex_eq_of_mem ν (measurableSet_nestedCell hAm k)
    (pairwise_disjoint_nestedCell hAd k) (iUnion_nestedCell hAu k) hω hL hR).symm

include hAm hAd hAu in
private lemma volume_badSet_eq (ν : ProbabilityMeasure E) (k : ℕ) :
    (volume : Measure I)
        (⋃ p ∈ Finset.univ.filter (fun p : NestedIdx M k ↦ nestedLastCoord k p = Fin.last (M k)),
          {ω : I | partitionLeftEndpoint ν (nestedCell A k) p ≤ (ω : ℝ) ∧
            (ω : ℝ) < partitionRightEndpoint ν (nestedCell A k) p}) =
      (ν : Measure E) (A k (Fin.last (M k))) := by
  have hdisj : Pairwise (Disjoint on fun p : NestedIdx M k ↦
      {ω : I | partitionLeftEndpoint ν (nestedCell A k) p ≤ (ω : ℝ) ∧
        (ω : ℝ) < partitionRightEndpoint ν (nestedCell A k) p}) := fun p q hpq ↦ by
    change Disjoint _ _
    rw [disjoint_left]
    intro ω hp hq
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact not_lt_of_ge ((partitionRightEndpoint_le_left_of_lt ν (nestedCell A k) hlt).trans hq.1)
        hp.2
    · exact not_lt_of_ge ((partitionRightEndpoint_le_left_of_lt ν (nestedCell A k) hgt).trans hp.1)
        hq.2
  rw [measure_biUnion_finset (fun p _ q _ hpq ↦ hdisj hpq) (fun p _ ↦ cellIco_measurableSet _ _ _)]
  have hvol : ∀ p : NestedIdx M k,
      (volume : Measure I)
          {ω : I | partitionLeftEndpoint ν (nestedCell A k) p ≤ (ω : ℝ) ∧
            (ω : ℝ) < partitionRightEndpoint ν (nestedCell A k) p} =
        (ν : Measure E) (nestedCell A k p) :=
    fun p ↦ volume_cellIco ν (measurableSet_nestedCell hAm k) (pairwise_disjoint_nestedCell hAd k) p
  simp_rw [hvol]
  rw [← measure_biUnion_finset (fun p _ q _ hpq ↦ pairwise_disjoint_nestedCell hAd k hpq)
    (fun p _ ↦ measurableSet_nestedCell hAm k p)]
  congr 1
  cases k with
  | zero =>
    ext x
    simp only [mem_iUnion, exists_prop]
    refine ⟨fun ⟨i, hi, hx⟩ ↦ ?_,
      fun hx ↦ ⟨Fin.last (M 0), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, hx⟩⟩
    rw [Finset.mem_filter] at hi
    exact hi.2 ▸ hx
  | succ k =>
    ext x
    simp only [mem_iUnion₂, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨p, hp, hx⟩ ↦ hp ▸ nestedCell_subset_last A (k + 1) p hx, fun hx ↦ ?_⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1
      (show x ∈ ⋃ q, nestedCell A k q by rw [iUnion_nestedCell hAu k]; trivial)
    exact ⟨toLex (q, Fin.last (M (k + 1))), rfl, hq, hx⟩

end NestedHelpers

private lemma tsum_le_const_of_dom {E : Type*} [MeasurableSpace E] {μ_tot : ProbabilityMeasure E}
    {M : ℕ → ℕ} {A : ∀ k, Fin (M k + 1) → Set E}
    (hAlast : ∀ k, (μ_tot : Measure E) (A k (Fin.last (M k))) ≤ (2 : ℝ≥0∞)⁻¹ ^ (k + 1))
    {ν : ProbabilityMeasure E} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hdom : ∀ s, (ν : Measure E) s ≤ C * (μ_tot : Measure E) s) :
    (∑' k : ℕ, (ν : Measure E) (A k (Fin.last (M k)))) ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := C) hC ?_
  calc
    ∑' k : ℕ, (ν : Measure E) (A k (Fin.last (M k)))
      ≤ ∑' k : ℕ, C * (2 : ℝ≥0∞)⁻¹ ^ (k + 1) :=
        tsum_le_tsum fun k ↦ (hdom _).trans (by gcongr; exact hAlast k)
    _ = C * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := ENNReal.tsum_mul_left
    _ = C := by rw [tsum_inv_two_pow_add_one, mul_one]

private lemma tendsto_sum_nestedCell_integral {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (x₀ : E) {μ_tot : ProbabilityMeasure E} {M : ℕ → ℕ}
    {A : ∀ k, Fin (M k + 1) → Set E} (hAm : ∀ k i, MeasurableSet (A k i))
    (hAd : ∀ k, Pairwise (Disjoint on A k)) (hAu : ∀ k, (⋃ i, A k i) = univ)
    (hAball : ∀ k (i : Fin (M k + 1)), i ≠ Fin.last (M k) →
      ∃ c : E, A k i ⊆ Metric.ball c ((1 / 2 : ℝ) ^ (k + 2)))
    (hAlast : ∀ k, (μ_tot : Measure E) (A k (Fin.last (M k))) ≤ (2 : ℝ≥0∞)⁻¹ ^ (k + 1))
    (ν : ProbabilityMeasure E) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hdom : ∀ s, (ν : Measure E) s ≤ C * (μ_tot : Measure E) s) (f : E →ᵇ ℝ) :
    Tendsto (fun k : ℕ ↦ ∑ p : NestedIdx M k,
        (ν : Measure E).real (nestedCell A k p) * f (cellRep x₀ (nestedCell A k p)))
      atTop (𝓝 (∫ x : E, f x ∂(ν : Measure E))) := by
  classical
  have hQm := measurableSet_nestedCell hAm
  have hQd := pairwise_disjoint_nestedCell hAd
  have hQu := iUnion_nestedCell hAu
  let idxE (k : ℕ) (x : E) : NestedIdx M k :=
    (mem_iUnion.1 (show x ∈ ⋃ p, nestedCell A k p by rw [hQu k]; trivial)).choose
  have hidxE_mem : ∀ k x, x ∈ nestedCell A k (idxE k x) :=
    fun k x ↦ (mem_iUnion.1 (show x ∈ ⋃ p, nestedCell A k p by rw [hQu k]; trivial)).choose_spec
  have hidxE_eq : ∀ k p x, x ∈ nestedCell A k p → idxE k x = p := fun k p x hx ↦ by
    by_contra hne
    exact disjoint_left.1 (hQd k hne) (hidxE_mem k x) hx
  let Z (k : ℕ) (x : E) : E := cellRep x₀ (nestedCell A k (idxE k x))
  have hZ_meas : ∀ k, Measurable (Z k) := fun k s _ ↦ by
    have hpre : Z k ⁻¹' s =
        ⋃ p ∈ Finset.univ.filter (fun p : NestedIdx M k ↦ cellRep x₀ (nestedCell A k p) ∈ s),
          nestedCell A k p := by
      ext x
      simp only [Z, mem_preimage, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ ⟨idxE k x, hx, hidxE_mem k x⟩,
        fun ⟨p, hp, hxp⟩ ↦ by rwa [hidxE_eq k p x hxp]⟩
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun p _ ↦ hQm k p
  have hint_Z : ∀ k, ∫ x : E, f (Z k x) ∂(ν : Measure E) =
      ∑ p : NestedIdx M k,
        (ν : Measure E).real (nestedCell A k p) * f (cellRep x₀ (nestedCell A k p)) := fun k ↦ by
    have heq : (fun y : E ↦ f (Z k y)) =
        fun y : E ↦ ∑ p : NestedIdx M k,
          (nestedCell A k p).indicator (fun _ ↦ f (cellRep x₀ (nestedCell A k p))) y := by
      ext y
      symm
      refine (Finset.sum_eq_single (idxE k y) ?_ (by simp)).trans ?_
      · intro q _ hq
        exact indicator_of_notMem (fun hy ↦ hq (hidxE_eq k q y hy).symm) _
      · exact indicator_of_mem (hidxE_mem k y) _
    rw [heq, integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_indicator_const _ (hQm k p), smul_eq_mul]
    · intro p _
      exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator (hQm k p)
  have hZ_ae : ∀ᵐ x : E ∂(ν : Measure E), Tendsto (fun k ↦ Z k x) atTop (𝓝 x) := by
    have hae_not := ae_notMem_of_measure_eq_zero
      (measure_limsup_atTop_eq_zero (tsum_le_const_of_dom hAlast hC hdom))
    filter_upwards [hae_not] with x hx
    obtain ⟨K, hK⟩ := exists_forall_ge_notMem_of_notMem_limsup hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k₀, hk₀K, hk₀ε⟩ := exists_pow_half_succ_lt hε K
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have hnot_last : nestedLastCoord k (idxE k x) ≠ Fin.last (M k) := fun heq ↦
      hK k (hk₀K.trans hk) (heq ▸ nestedCell_subset_last A k _ (hidxE_mem k x))
    obtain ⟨c, hc⟩ := hAball k (nestedLastCoord k (idxE k x)) hnot_last
    have hdist := dist_lt_pow_half_of_mem_ball
      (hc (nestedCell_subset_last A k _ (cellRep_mem (x₀ := x₀) ⟨x, hidxE_mem k x⟩)))
      (hc (nestedCell_subset_last A k _ (hidxE_mem k x)))
    have hle : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k₀ + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hk 1)
    exact lt_trans (hdist.trans_le hle) hk₀ε
  simp_rw [← hint_Z]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun k ↦ (f.continuous.measurable.comp (hZ_meas k)).aestronglyMeasurable)
    (integrable_const ‖f‖)
    (fun _ ↦ Eventually.of_forall fun x ↦ f.norm_coe_le_norm _) ?_
  filter_upwards [hZ_ae] with x hx using (f.continuous.tendsto x).comp hx

private lemma nestedCoupling_law_and_properties {E : Type*} [MetricSpace E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (x₀ : E) {μ_tot : ProbabilityMeasure E}
    {M : ℕ → ℕ} {A : ∀ k, Fin (M k + 1) → Set E}
    (hAm : ∀ k i, MeasurableSet (A k i)) (hAd : ∀ k, Pairwise (Disjoint on A k))
    (hAu : ∀ k, (⋃ i, A k i) = univ)
    (hAball : ∀ k (i : Fin (M k + 1)), i ≠ Fin.last (M k) →
      ∃ c : E, A k i ⊆ Metric.ball c ((1 / 2 : ℝ) ^ (k + 2)))
    (hAlast : ∀ k, (μ_tot : Measure E) (A k (Fin.last (M k))) ≤ (2 : ℝ≥0∞)⁻¹ ^ (k + 1))
    (ν : ProbabilityMeasure E) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hdom : ∀ s, (ν : Measure E) s ≤ C * (μ_tot : Measure E) s) :
    ∃ (X : I → E) (G : Set I),
      Measurable X ∧ (volume : Measure I).map X = (ν : Measure E) ∧
      (∀ᵐ ω : I ∂(volume : Measure I), ω ∈ G) ∧
      (∀ ω ∈ G, (ω : ℝ) < 1 ∧
        ∃ K : ℕ, ∀ k ≥ K,
          nestedLastCoord k (cellIndex ν (measurableSet_nestedCell hAm k)
            (pairwise_disjoint_nestedCell hAd k) (iUnion_nestedCell hAu k) ω) ≠ Fin.last (M k)) ∧
      (∀ ω ∈ G, ∀ (k : ℕ) (c : E),
        nestedCell A k (cellIndex ν (measurableSet_nestedCell hAm k)
          (pairwise_disjoint_nestedCell hAd k) (iUnion_nestedCell hAu k) ω) ⊆
            Metric.ball c ((1 / 2 : ℝ) ^ (k + 2)) →
        dist (X ω) c ≤ (1 / 2 : ℝ) ^ (k + 2)) := by
  classical
  have : Nonempty E := ⟨x₀⟩
  have hQm := measurableSet_nestedCell hAm
  have hQd := pairwise_disjoint_nestedCell hAd
  have hQu := iUnion_nestedCell hAu
  let rep : ∀ k, NestedIdx M k → E := fun k p ↦ cellRep x₀ (nestedCell A k p)
  let idx (k : ℕ) (ω : I) : NestedIdx M k := cellIndex ν (hQm k) (hQd k) (hQu k) ω
  let bad (k : ℕ) : Set I :=
    ⋃ p ∈ Finset.univ.filter (fun p : NestedIdx M k ↦ nestedLastCoord k p = Fin.last (M k)),
      {ω : I | partitionLeftEndpoint ν (nestedCell A k) p ≤ (ω : ℝ) ∧
        (ω : ℝ) < partitionRightEndpoint ν (nestedCell A k) p}
  let G : Set I := {ω : I | (ω : ℝ) < 1} ∩ (limsup bad atTop)ᶜ
  let Ystep (k : ℕ) (ω : I) : E := if (ω : ℝ) < 1 then rep k (idx k ω) else x₀
  let Y (k : ℕ) (ω : I) : E := if ω ∈ G then Ystep k ω else x₀
  let X (ω : I) : E := limUnder atTop (fun k ↦ Y k ω)
  have hQ_anti : ∀ {ω : I}, (ω : ℝ) < 1 → Antitone (fun k ↦ nestedCell A k (idx k ω)) :=
    fun {ω} hω ↦ antitone_nat_of_succ_le fun k ↦ by
      change nestedCell A (k + 1) (idx (k + 1) ω) ⊆ nestedCell A k (idx k ω)
      dsimp only [idx]
      rw [← cellIndex_nestedCell_proj hAm hAd hAu ν k hω, nestedCell]
      exact inter_subset_left
  have hrep_mem : ∀ (k : ℕ) {ω : I}, (ω : ℝ) < 1 →
      rep k (idx k ω) ∈ nestedCell A k (idx k ω) :=
    fun k _ hω ↦ cellRep_mem (nonempty_of_cellIndex ν (hQm k) (hQd k) (hQu k) hω)
  have hG_meas : MeasurableSet G := by
    have hlim : MeasurableSet (limsup bad atTop) := by
      rw [limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
        Finset.measurableSet_biUnion _ fun p _ ↦ cellIco_measurableSet ν (nestedCell A m) p
    exact (measurableSet_lt measurable_subtypeVal measurable_const).inter hlim.compl
  have hG_prop : ∀ ω ∈ G, (ω : ℝ) < 1 ∧
      ∃ K : ℕ, ∀ k ≥ K, nestedLastCoord k (idx k ω) ≠ Fin.last (M k) := fun ω hω ↦ by
    obtain ⟨K, hK⟩ := exists_forall_ge_notMem_of_notMem_limsup hω.2
    exact ⟨hω.1, K, fun k hk heq ↦ hK k hk (mem_iUnion₂.2 ⟨idx k ω,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩,
      cellIndex_spec ν (hQm k) (hQd k) (hQu k) hω.1⟩)⟩
  have hY_tendsto : ∀ ω : I, Tendsto (fun k ↦ Y k ω) atTop (𝓝 (X ω)) := fun ω ↦ by
    refine tendsto_nhds_limUnder ?_
    by_cases hωg : ω ∈ G
    · obtain ⟨hω1, K, hK⟩ := hG_prop ω hωg
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
      obtain ⟨k, hkK, hkε⟩ := exists_pow_half_succ_lt hε K
      obtain ⟨c, hc⟩ := hAball k (nestedLastCoord k (idx k ω)) (hK k hkK)
      refine ⟨k, fun m hm l hl ↦ ?_⟩
      have hball : ∀ r ≥ k, Y r ω ∈ Metric.ball c ((1 / 2 : ℝ) ^ (k + 2)) := fun r hr ↦ by
        simp only [Y, Ystep, hωg, ite_true, hω1]
        exact hc (nestedCell_subset_last A k _ (hQ_anti hω1 hr (hrep_mem r hω1)))
      exact (dist_lt_pow_half_of_mem_ball (hball m hm) (hball l hl)).trans hkε
    · exact ⟨x₀, by simp only [Y, hωg, ite_false]; exact tendsto_const_nhds⟩
  have hX_meas : Measurable X :=
    measurable_of_tendsto_metrizable
      (fun k ↦ (measurable_stepFun ν (hQm k) (hQd k) (hQu k) (rep k) x₀).ite hG_meas
        measurable_const)
      (tendsto_pi_nhds.2 hY_tendsto)
  have hG_ae : ∀ᵐ ω : I ∂(volume : Measure I), ω ∈ G := by
    have hvol : ∀ k, (volume : Measure I) (bad k) = (ν : Measure E) (A k (Fin.last (M k))) :=
      volume_badSet_eq hAm hAd hAu ν
    have hsum : (∑' k : ℕ, (volume : Measure I) (bad k)) ≠ ∞ := by
      simp_rw [hvol]
      exact tsum_le_const_of_dom hAlast hC hdom
    have hlim_ae := ae_notMem_of_measure_eq_zero (measure_limsup_atTop_eq_zero hsum)
    filter_upwards [ae_lt_one_unitInterval, hlim_ae] with ω h1 h2 using ⟨h1, h2⟩
  have hlaw : (volume : Measure I).map X = (ν : Measure E) := by
    have : IsProbabilityMeasure ((volume : Measure I).map X) :=
      ⟨by rw [Measure.map_apply hX_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [integral_map hX_meas.aemeasurable f.continuous.aestronglyMeasurable]
    have hint_eq : ∀ k, ∫ ω : I, f (Y k ω) ∂(volume : Measure I) =
        ∑ p : NestedIdx M k, (ν : Measure E).real (nestedCell A k p) * f (rep k p) := fun k ↦ by
      have hae_Y : (fun ω : I ↦ f (Y k ω)) =ᵐ[volume] fun ω : I ↦ f (Ystep k ω) := by
        filter_upwards [hG_ae] with ω hω
        simp [Y, hω]
      rw [integral_congr_ae hae_Y,
        integral_stepFun_eq_sum ν (hQm k) (hQd k) (hQu k) (rep k) x₀ f]
    have hlimL : Tendsto (fun k ↦ ∫ ω : I, f (Y k ω) ∂(volume : Measure I)) atTop
        (𝓝 (∫ ω : I, f (X ω) ∂(volume : Measure I))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun k ↦ (f.continuous.measurable.comp
          ((measurable_stepFun ν (hQm k) (hQd k) (hQu k) (rep k) x₀).ite hG_meas
            measurable_const)).aestronglyMeasurable)
        (integrable_const ‖f‖)
        (fun _ ↦ Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _)
        (Eventually.of_forall fun ω ↦ (f.continuous.tendsto _).comp (hY_tendsto ω))
    simp_rw [hint_eq] at hlimL
    exact tendsto_nhds_unique hlimL
      (tendsto_sum_nestedCell_integral x₀ hAm hAd hAu hAball hAlast ν hC hdom f)
  refine ⟨X, G, hX_meas, hlaw, hG_ae, hG_prop, fun ω hωg k c hsub ↦ ?_⟩
  have hω1 : (ω : ℝ) < 1 := hωg.1
  have hev : ∀ᶠ m in atTop, Y m ω ∈ Metric.closedBall c ((1 / 2 : ℝ) ^ (k + 2)) :=
    eventually_atTop.2 ⟨k, fun m hm ↦ by
      simp only [Y, Ystep, hωg, hω1, ite_true]
      exact Metric.ball_subset_closedBall (hsub (hQ_anti hω1 hm (hrep_mem m hω1)))⟩
  exact Metric.mem_closedBall.1 (Metric.isClosed_closedBall.mem_of_tendsto (hY_tendsto ω) hev)

/-- **Skorokhod Representation Theorem (complete separable metric spaces).**
If `μ : ℕ → ProbabilityMeasure E` converges weakly to `μ₀ : ProbabilityMeasure E` on a complete
separable metric space `E` equipped with its Borel `σ`-algebra, then there exist measurable maps
`X : ℕ → unitInterval → E` and `X₀ : unitInterval → E` with exact pushforward laws
`volume.map (X n) = μ n` and `volume.map X₀ = μ₀` such that `X n ω → X₀ ω` for `volume`-almost
every `ω : unitInterval`. -/
theorem exists_ae_tendsto_of_tendsto_probabilityMeasure {E : Type*} [MetricSpace E]
    [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    ∃ (X : ℕ → I → E) (X₀ : I → E),
      (∀ n, Measurable (X n)) ∧ Measurable X₀ ∧
      (∀ n, (volume : Measure I).map (X n) = (μ n : Measure E)) ∧
      (volume : Measure I).map X₀ = (μ₀ : Measure E) ∧
      ∀ᵐ ω ∂(volume : Measure I), Tendsto (fun n ↦ X n ω) atTop (𝓝 (X₀ ω)) := by
  classical
  have : Nonempty E := nonempty_of_isProbabilityMeasure (μ₀ : Measure E)
  let x₀ : E := Classical.arbitrary E
  let μ_tot : ProbabilityMeasure E := dominatingProbabilityMeasure μ₀ μ
  have hpart : ∀ k : ℕ,
      ∃ (m : ℕ) (A : Fin (m + 1) → Set E), (∀ i, MeasurableSet (A i)) ∧
        Pairwise (Disjoint on A) ∧ (⋃ i, A i) = univ ∧
        (∀ i, (μ_tot : Measure E) (frontier (A i)) = 0) ∧
        (∀ i : Fin (m + 1), i ≠ Fin.last m → ∃ c : E, A i ⊆ Metric.ball c ((1 / 2 : ℝ) ^ (k + 2))) ∧
        (μ_tot : Measure E) (A (Fin.last m)) ≤ (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := fun k ↦
    Measure.exists_partition_null_frontier_small_last (μ_tot : Measure E) (by positivity)
      (ENNReal.pow_pos (by simp) _)
  choose M A hAm hAd hAu hAf hAball hAlast using hpart
  have hQf₀ : ∀ k p, (μ₀ : Measure E) (frontier (nestedCell A k p)) = 0 := fun k p ↦
    (frontier_eq_zero_of_dominatingProbabilityMeasure μ₀ μ (frontier_nestedCell_eq_zero hAf k p)).1
  obtain ⟨X₀, G₀, hX₀m, hX₀law, hG₀ae, hG₀prop, hX₀ball⟩ :=
    nestedCoupling_law_and_properties x₀ hAm hAd hAu hAball hAlast μ₀ (C := 2) (by simp)
      (le_two_mul_dominatingProbabilityMeasure μ₀ μ)
  have hXn_ex : ∀ n : ℕ, ∃ (Xn : I → E) (Gn : Set I),
      Measurable Xn ∧ (volume : Measure I).map Xn = (μ n : Measure E) ∧
      (∀ᵐ ω : I ∂(volume : Measure I), ω ∈ Gn) ∧
      (∀ ω ∈ Gn, ∀ (k : ℕ) (c : E),
        nestedCell A k (cellIndex (μ n) (measurableSet_nestedCell hAm k)
          (pairwise_disjoint_nestedCell hAd k) (iUnion_nestedCell hAu k) ω) ⊆
            Metric.ball c ((1 / 2 : ℝ) ^ (k + 2)) →
        dist (Xn ω) c ≤ (1 / 2 : ℝ) ^ (k + 2)) := fun n ↦ by
    obtain ⟨Xn, Gn, hm, hlaw, hae, _, hball⟩ :=
      nestedCoupling_law_and_properties x₀ hAm hAd hAu hAball hAlast (μ n)
        (C := 2 ^ (n + 2)) (ENNReal.pow_ne_top (by simp))
        (le_pow_mul_dominatingProbabilityMeasure μ₀ μ n)
    exact ⟨Xn, Gn, hm, hlaw, hae, hball⟩
  choose X G hXm hXlaw hGae hXball using hXn_ex
  refine ⟨X, X₀, hXm, hX₀m, hXlaw, hX₀law, ?_⟩
  let D : Set I := ⋃ (k : ℕ) (p : NestedIdx M k),
    {ω : I | (ω : ℝ) = partitionLeftEndpoint μ₀ (nestedCell A k) p ∨
      (ω : ℝ) = partitionRightEndpoint μ₀ (nestedCell A k) p}
  have hD_null : (volume : Measure I) D = 0 := by
    have hD_cnt : D.Countable := countable_iUnion fun k ↦ countable_iUnion fun p ↦ by
      have hsub : {ω : I | (ω : ℝ) = partitionLeftEndpoint μ₀ (nestedCell A k) p ∨
          (ω : ℝ) = partitionRightEndpoint μ₀ (nestedCell A k) p} ⊆
            Subtype.val ⁻¹' ({partitionLeftEndpoint μ₀ (nestedCell A k) p,
              partitionRightEndpoint μ₀ (nestedCell A k) p} : Set ℝ) :=
        fun ω hω ↦ by
          simpa only [mem_preimage, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq] using hω
      exact ((countable_singleton _).union (countable_singleton _)).preimage Subtype.val_injective
        |>.mono hsub
    exact hD_cnt.measure_zero _
  filter_upwards [hG₀ae, ae_all_iff.2 hGae, ae_notMem_of_measure_eq_zero hD_null]
    with ω hω₀ hωn hωD
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨hω1, K, hK⟩ := hG₀prop ω hω₀
  obtain ⟨k, hkK, hkε⟩ := exists_pow_half_succ_lt hε K
  let α := cellIndex μ₀ (measurableSet_nestedCell hAm k)
    (pairwise_disjoint_nestedCell hAd k) (iUnion_nestedCell hAu k) ω
  obtain ⟨c, hc⟩ := hAball k (nestedLastCoord k α) (hK k hkK)
  have hQα_sub : nestedCell A k α ⊆ Metric.ball c ((1 / 2 : ℝ) ^ (k + 2)) :=
    (nestedCell_subset_last A k α).trans hc
  have hspec₀ := cellIndex_spec μ₀ (measurableSet_nestedCell hAm k)
    (pairwise_disjoint_nestedCell hAd k) (iUnion_nestedCell hAu k) hω1
  have hL_lt : partitionLeftEndpoint μ₀ (nestedCell A k) α < (ω : ℝ) :=
    lt_of_le_of_ne hspec₀.1 fun heq ↦
      hωD (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨α, Or.inl heq.symm⟩⟩)
  have hev : ∀ᶠ n in atTop,
      partitionLeftEndpoint (μ n) (nestedCell A k) α < (ω : ℝ) ∧
        (ω : ℝ) < partitionRightEndpoint (μ n) (nestedCell A k) α :=
    ((tendsto_partitionLeftEndpoint hμ (hQf₀ k) α).eventually (gt_mem_nhds hL_lt)).and
      ((tendsto_partitionRightEndpoint hμ (hQf₀ k) α).eventually (lt_mem_nhds hspec₀.2))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hα_eq : cellIndex (μ n) (measurableSet_nestedCell hAm k)
      (pairwise_disjoint_nestedCell hAd k) (iUnion_nestedCell hAu k) ω = α :=
    cellIndex_eq_of_mem (μ n) (measurableSet_nestedCell hAm k)
      (pairwise_disjoint_nestedCell hAd k) (iUnion_nestedCell hAu k) hω1
      (hN n hn).1.le (hN n hn).2
  have hd₀ : dist (X₀ ω) c ≤ (1 / 2 : ℝ) ^ (k + 2) := hX₀ball ω hω₀ k c hQα_sub
  have hdn : dist (X n ω) c ≤ (1 / 2 : ℝ) ^ (k + 2) :=
    hXball n ω (hωn n) k c (hα_eq.symm ▸ hQα_sub)
  have htri := dist_triangle_right (X n ω) (X₀ ω) c
  have hsum : (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) := by ring
  linarith

/-- **Skorokhod Representation Theorem (Polish Borel spaces).**
If `μ : ℕ → ProbabilityMeasure X` converges weakly to `μ₀ : ProbabilityMeasure X` on any Polish
space `X` equipped with its Borel `σ`-algebra, then there exist measurable maps
`Y : ℕ → unitInterval → X` and `Y₀ : unitInterval → X` with exact pushforward laws
`volume.map (Y n) = μ n` and `volume.map Y₀ = μ₀` such that `Y n ω → Y₀ ω` for `volume`-almost
every `ω : unitInterval`. -/
theorem exists_ae_tendsto_of_tendsto_probabilityMeasure_polish {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → ProbabilityMeasure X} {μ₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    ∃ (Y : ℕ → I → X) (Y₀ : I → X),
      (∀ n, Measurable (Y n)) ∧ Measurable Y₀ ∧
      (∀ n, (volume : Measure I).map (Y n) = (μ n : Measure X)) ∧
      (volume : Measure I).map Y₀ = (μ₀ : Measure X) ∧
      ∀ᵐ ω ∂(volume : Measure I), Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω)) := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact exists_ae_tendsto_of_tendsto_probabilityMeasure hμ

/-- **Skorokhod representation for random probability measures on `ℝ≥0 × unitInterval`.**
Because `ℝ≥0 × unitInterval` is a Polish Borel space, `ProbabilityMeasure (ℝ≥0 × unitInterval)` is
itself a Polish Borel space, so `exists_ae_tendsto_of_tendsto_probabilityMeasure_polish` applies
directly to weak convergence of probability measures on
`ProbabilityMeasure (ℝ≥0 × unitInterval)`. -/
theorem exists_ae_tendsto_of_tendsto_probabilityMeasure_nnreal_prod_unitInterval
    {μ : ℕ → ProbabilityMeasure (ProbabilityMeasure (ℝ≥0 × I))}
    {μ₀ : ProbabilityMeasure (ProbabilityMeasure (ℝ≥0 × I))}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    ∃ (Y : ℕ → I → ProbabilityMeasure (ℝ≥0 × I))
      (Y₀ : I → ProbabilityMeasure (ℝ≥0 × I)),
      (∀ n, Measurable (Y n)) ∧ Measurable Y₀ ∧
      (∀ n, (volume : Measure I).map (Y n) = (μ n : Measure (ProbabilityMeasure (ℝ≥0 × I)))) ∧
      (volume : Measure I).map Y₀ = (μ₀ : Measure (ProbabilityMeasure (ℝ≥0 × I))) ∧
      ∀ᵐ ω ∂(volume : Measure I), Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω)) :=
  exists_ae_tendsto_of_tendsto_probabilityMeasure_polish hμ

end SkorokhodMain

/-! ### Positive and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Positive weak-convergence witness: `diracProba (1 / (n + 1))` converges weakly to
`diracProba 0` in `ProbabilityMeasure ℝ`. -/
theorem tendsto_diracProba_inv_succ :
    Tendsto (fun n : ℕ ↦ diracProba (1 / ((n : ℝ) + 1))) atTop (𝓝 (diracProba (0 : ℝ))) :=
  (continuous_diracProba.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat

/-- Positive Skorokhod coupling witness on `ℝ`: the weakly convergent Dirac sequence
`diracProba (1 / (n + 1)) → diracProba 0` admits an almost-everywhere convergent coupling on
`(unitInterval, volume)`. -/
theorem exists_ae_tendsto_diracProba_inv_succ :
    ∃ (X : ℕ → I → ℝ) (X₀ : I → ℝ),
      (∀ n, Measurable (X n)) ∧ Measurable X₀ ∧
      (∀ n, (volume : Measure I).map (X n) = (diracProba (1 / ((n : ℝ) + 1)) : Measure ℝ)) ∧
      (volume : Measure I).map X₀ = (diracProba (0 : ℝ) : Measure ℝ) ∧
      ∀ᵐ ω ∂(volume : Measure I), Tendsto (fun n ↦ X n ω) atTop (𝓝 (X₀ ω)) :=
  exists_ae_tendsto_of_tendsto_probabilityMeasure tendsto_diracProba_inv_succ

/-- Sharpness witness on `ℝ`: without weak convergence, the escaping Dirac sequence
`diracProba (n : ℝ)` admits no almost-everywhere convergent coupling to `diracProba 0` on
`(unitInterval, volume)`. -/
theorem not_exists_ae_tendsto_diracProba_nat :
    ¬ ∃ (X : ℕ → I → ℝ) (X₀ : I → ℝ),
        (∀ n, Measurable (X n)) ∧ Measurable X₀ ∧
        (∀ n, (volume : Measure I).map (X n) = (diracProba (n : ℝ) : Measure ℝ)) ∧
        (volume : Measure I).map X₀ = (diracProba (0 : ℝ) : Measure ℝ) ∧
        ∀ᵐ ω ∂(volume : Measure I), Tendsto (fun n ↦ X n ω) atTop (𝓝 (X₀ ω)) := by
  rintro ⟨X, X₀, hXm, hX₀m, hXlaw, hX₀law, hae⟩
  have hXeq : ∀ n : ℕ, ∀ᵐ ω : I ∂(volume : Measure I), X n ω = (n : ℝ) := fun n ↦ by
    rw [ae_iff]
    have hpre : {ω : I | ¬ X n ω = (n : ℝ)} = X n ⁻¹' ({(n : ℝ)}ᶜ) := rfl
    rw [hpre, ← Measure.map_apply (hXm n) (measurableSet_singleton _).compl, hXlaw n]
    simp [diracProba]
  have hX₀eq : ∀ᵐ ω : I ∂(volume : Measure I), X₀ ω = 0 := by
    rw [ae_iff]
    have hpre : {ω : I | ¬ X₀ ω = (0 : ℝ)} = X₀ ⁻¹' ({(0 : ℝ)}ᶜ) := rfl
    rw [hpre, ← Measure.map_apply hX₀m (measurableSet_singleton _).compl, hX₀law]
    simp [diracProba]
  have hall : ∀ᵐ ω : I ∂(volume : Measure I),
      (∀ n : ℕ, X n ω = (n : ℝ)) ∧ X₀ ω = 0 ∧ Tendsto (fun n ↦ X n ω) atTop (𝓝 (X₀ ω)) := by
    filter_upwards [ae_all_iff.2 hXeq, hX₀eq, hae] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨ω, hωn, hω₀, hωlim⟩ := hall.exists
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hωn, hω₀] using hωlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hnat.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hlt : ((max N 1 : ℕ) : ℝ) < 1 := hN (max N 1) (le_max_left N 1)
  have hge : (1 : ℝ) ≤ ((max N 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right N 1
  linarith

end Witnesses

end ProbabilityTheory
