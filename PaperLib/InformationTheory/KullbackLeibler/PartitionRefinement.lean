module

public import PaperLib.InformationTheory.KullbackLeibler.SubSigma
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Null-Boundary Partitions, Monotone Refinements, and Partition Recovery Measures

Simultaneous null-boundary ball partitions on pseudometric spaces, monotone refining partition
sequences with relative entropy convergence `klDiv (ν.trim (hm k)) (μ.trim (hm k)) → klDiv ν μ`,
and partition conditional recovery measures for Γ-limsup constructions along weakly convergent
reference laws `μ_n → μ`.

## Main declarations

* Null-boundary radii & partitions: `MeasureTheory.countable_ball_frontier_ne_zero`,
  `MeasureTheory.exists_mem_Ioo_null_frontier_ball`,
  `MeasureTheory.exists_null_frontier_partition_of_isCompact`,
  `MeasureTheory.exists_monotone_null_frontier_partition_seq`.
* Monotone refinement convergence: `InformationTheory.tendsto_klDiv_trim_of_isCompact_cover`.
* Partition recovery measures: `InformationTheory.partitionRecoveryMeasure`,
  `InformationTheory.partitionRecoveryMeasure_def`,
  `InformationTheory.partitionRecoveryMeasure_apply`,
  `InformationTheory.partitionRecoveryMeasure_apply_cell`,
  `InformationTheory.integral_partitionRecoveryMeasure`,
  `InformationTheory.isFiniteMeasure_partitionRecoveryMeasure`,
  `InformationTheory.isProbabilityMeasure_partitionRecoveryMeasure`,
  `InformationTheory.klDiv_partitionRecoveryMeasure_eq_trim`,
  `InformationTheory.klDiv_partitionRecoveryMeasure_le`,
  `InformationTheory.tendsto_partitionRecoveryMeasure_of_tendsto`,
  `InformationTheory.tendsto_klDiv_partitionRecoveryMeasure_of_tendsto`,
  `InformationTheory.tendsto_partitionRecoveryMeasure_of_compact_exhaustion`,
  `InformationTheory.exists_diagonal_partitionRecoveryMeasure_tendsto`.

## References

* R. L. Dobrushin, "General formulation of Shannon's main theorem in information theory",
  *American Mathematical Society Translations: Series 2* (1963), DOI: `10.1090/trans2/033/11`.
* T. van Erven and P. Harremoës, "Rényi Divergence and Kullback-Leibler Divergence",
  *IEEE Transactions on Information Theory* (2014), DOI: `10.1109/tit.2014.2320500`.
* V. I. Bogachev, *Measure Theory*, Springer (2007), DOI: `10.1007/978-3-540-34514-5`.
* P. Dupuis and R. S. Ellis, *A Weak Convergence Approach to the Theory of Large Deviations*,
  Wiley (1997), DOI: `10.1002/9781118165904`.
-/

public section

open MeasureTheory Real Filter Set Function Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### Null-boundary radii, compact covers, and monotone partition refinements -/

namespace MeasureTheory

section NullBoundaryPartitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- For finite measures `μ, ν` and a center `x : X`, at most countably many radii `r : ℝ` have
positive `μ`- or `ν`-measure on `frontier (Metric.ball x r)`. -/
theorem countable_ball_frontier_ne_zero (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (x : X) :
    {r : ℝ | μ (frontier (Metric.ball x r)) ≠ 0 ∨
      ν (frontier (Metric.ball x r)) ≠ 0}.Countable := by
  have hdisj : Pairwise (Disjoint on fun r : ℝ ↦ frontier (Metric.ball x r)) := by
    simpa only [Metric.thickening_singleton] using Metric.frontier_thickening_disjoint ({x} : Set X)
  have hm : ∀ r : ℝ, MeasurableSet (frontier (Metric.ball x r)) := fun _ ↦
    isClosed_frontier.measurableSet
  have hμ := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) hm hdisj
  have hν := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) hm hdisj
  exact (hμ.union hν).mono fun r hr ↦ by
    simpa only [mem_union, Set.mem_ofPred_eq, pos_iff_ne_zero] using hr

/-- Every nonempty open interval `(a, b)` contains a radius `r` for which `frontier (ball x r)` is
simultaneously `μ`-null and `ν`-null. -/
theorem exists_mem_Ioo_null_frontier_ball (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (x : X) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b, μ (frontier (Metric.ball x r)) = 0 ∧ ν (frontier (Metric.ball x r)) = 0 := by
  obtain ⟨r, hr, hball⟩ :=
    (μ + ν).exists_forall_null_frontier_thickening (fun _ : Unit ↦ ({x} : Set X)) hab
  have h0 : (μ + ν) (frontier (Metric.ball x r)) = 0 := by
    simpa only [Metric.thickening_singleton] using hball ()
  simp only [add_apply, add_eq_zero] at h0
  exact ⟨r, hr, h0.1, h0.2⟩

omit [OpensMeasurableSpace X] in
private lemma null_frontier_sdiff {ρ : Measure X} {s t : Set X}
    (hs : ρ (frontier s) = 0) (ht : ρ (frontier t) = 0) :
    ρ (frontier (s \ t)) = 0 := by
  rw [Set.sdiff_eq]
  exact null_frontier_inter hs (by rwa [frontier_compl])

omit [OpensMeasurableSpace X] in
private lemma null_frontier_disjointed {n : ℕ}
    {ρ : Measure X} {f : Fin n → Set X} (hf : ∀ i, ρ (frontier (f i)) = 0) (i : Fin n) :
    ρ (frontier (disjointed f i)) = 0 :=
  disjointedRec (p := fun t ↦ ρ (frontier t) = 0)
    (fun _ j ht ↦ null_frontier_sdiff ht (hf j)) (hf i)

/-- **Simultaneous null-boundary finite measurable partition covering a compact set**: for finite
measures `μ, ν`, a compact set `K ⊆ X`, and `δ > 0`, there exist `N : ℕ` and a finite measurable
partition `E : Fin (N + 1) → Set X` of `X` into simultaneously `μ, ν`-null-boundary cells such that
`K ⊆ ⋃ i : Fin N, E i.castSucc` and every covering cell `E i.castSucc` has diameter at most `2 * δ`
(in fact contained in a ball of radius `< δ`). -/
theorem exists_null_frontier_partition_of_isCompact (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {K : Set X} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (E : Fin (N + 1) → Set X),
      (∀ i, MeasurableSet (E i)) ∧ Pairwise (Disjoint on E) ∧ (⋃ i, E i) = Set.univ ∧
      K ⊆ ⋃ i : Fin N, E i.castSucc ∧ (∀ i : Fin N, Metric.diam (E i.castSucc) ≤ 2 * δ) ∧
      (∀ i : Fin N, Bornology.IsBounded (E i.castSucc)) ∧
      (∀ i, μ (frontier (E i)) = 0 ∧ ν (frontier (E i)) = 0) := by
  choose r hr_mem hr_null using fun x : X ↦ exists_mem_Ioo_null_frontier_ball μ ν x hδ
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun x : X ↦ Metric.ball x (r x))
    (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self (hr_mem x).1⟩)
  let N : ℕ := t.card
  let e : Fin N ≃ {x // x ∈ t} := (t.equivFin).symm
  let f : Fin (N + 1) → Set X :=
    Fin.lastCases Set.univ (fun i : Fin N ↦ Metric.ball (e i).val (r (e i).val))
  have hf_meas : ∀ i, MeasurableSet (f i) :=
    Fin.lastCases (by simp [f]) fun i ↦ by simpa [f] using measurableSet_ball
  have hf_null_μ : ∀ i, μ (frontier (f i)) = 0 :=
    Fin.lastCases (by simp [f]) fun i ↦ by simpa [f] using (hr_null (e i).val).1
  have hf_null_ν : ∀ i, ν (frontier (f i)) = 0 :=
    Fin.lastCases (by simp [f]) fun i ↦ by simpa [f] using (hr_null (e i).val).2
  refine ⟨N, disjointed f,
    fun i ↦ disjointedRec (p := MeasurableSet) (fun _ j ht' ↦ ht'.diff (hf_meas j)) (hf_meas i),
    disjoint_disjointed f, ?_, ?_, ?_, ?_,
    fun i ↦ ⟨null_frontier_disjointed hf_null_μ i, null_frontier_disjointed hf_null_ν i⟩⟩
  · rw [iUnion_disjointed, eq_univ_iff_forall]
    exact fun x ↦ mem_iUnion.mpr ⟨Fin.last N, by simp [f]⟩
  · intro x hx
    have hx_ball : ∃ i : Fin N, x ∈ f i.castSucc := by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht_cov hx)
      exact ⟨e.symm ⟨y, hy⟩, by simpa [f] using hxy⟩
    classical
    let p : ℕ → Prop := fun m ↦ ∃ hm : m < N, x ∈ f ⟨m, Nat.lt_succ_of_lt hm⟩
    obtain ⟨i0, hi0⟩ := hx_ball
    have hex : ∃ m, p m := ⟨i0.val, i0.isLt, hi0⟩
    let m0 := Nat.find hex
    have hm0 : p m0 := Nat.find_spec hex
    obtain ⟨hm0_lt, hxm0⟩ := hm0
    refine mem_iUnion.mpr ⟨⟨m0, hm0_lt⟩, ?_⟩
    rw [disjointed_eq_inter_compl]
    refine ⟨hxm0, mem_iInter.mpr fun j ↦ mem_iInter.mpr fun hj hxj ↦ ?_⟩
    have hjN : j.val < N := lt_trans (Fin.lt_def.mp hj) hm0_lt
    exact Nat.find_min hex (Fin.lt_def.mp hj) ⟨hjN, hxj⟩
  · intro i
    have hbdd_i : Bornology.IsBounded (f i.castSucc) := by
      simp only [f, Fin.lastCases_castSucc]; exact Metric.isBounded_ball
    refine (Metric.diam_mono (disjointed_subset f i.castSucc) hbdd_i).trans ?_
    simp only [f, Fin.lastCases_castSucc]
    exact (Metric.diam_ball (hr_mem (e i).val).1.le).trans (by linarith [(hr_mem (e i).val).2])
  · intro i
    exact Metric.isBounded_ball.subset (by simpa [f] using disjointed_subset f i.castSucc)

/-- **Monotone refining sequence of simultaneous null-boundary finite measurable partitions**:
given compact sets `K k` and radii `δ k > 0`, there exists a sequence of finite measurable
partitions `P k : Fin (N k + 1) → Set X` with simultaneously `μ, ν`-null boundaries such that
each `P (k + 1)` refines `P k` (making `k ↦ generateFrom (range (P k))` monotone increasing),
`K k` is covered by cells `i ∈ cov k`, and every covering cell `P k i` (`i ∈ cov k`) is bounded
with diameter at most `2 * δ k`. -/
theorem exists_monotone_null_frontier_partition_seq (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (K : ℕ → Set X) (hK : ∀ k, IsCompact (K k))
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) :
    ∃ (N : ℕ → ℕ) (P : (k : ℕ) → Fin (N k + 1) → Set X) (cov : (k : ℕ) → Finset (Fin (N k + 1))),
      (∀ k i, MeasurableSet (P k i)) ∧
      (∀ k, Pairwise (Disjoint on P k)) ∧
      (∀ k, (⋃ i, P k i) = Set.univ) ∧
      (∀ k i, μ (frontier (P k i)) = 0 ∧ ν (frontier (P k i)) = 0) ∧
      Monotone (fun k ↦ MeasurableSpace.generateFrom (Set.range (P k))) ∧
      (∀ k, K k ⊆ ⋃ i ∈ cov k, P k i) ∧
      (∀ k, ∀ i ∈ cov k, Metric.diam (P k i) ≤ 2 * δ k) ∧
      (∀ k, ∀ i ∈ cov k, Bornology.IsBounded (P k i)) := by
  choose M E hEm hEd hEu hKcov hdiam hbdd hnull using
    fun k ↦ exists_null_frontier_partition_of_isCompact μ ν (hK k) (hδ k)
  let N : ℕ → ℕ := Nat.rec (M 0) fun k n ↦ (n + 1) * (M (k + 1) + 1) - 1
  have hN_succ : ∀ k, N (k + 1) + 1 = (N k + 1) * (M (k + 1) + 1) := fun k ↦
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  let e : (k : ℕ) → Fin (N (k + 1) + 1) ≃ Fin (N k + 1) × Fin (M (k + 1) + 1) := fun k ↦
    (finCongr (hN_succ k)).trans finProdFinEquiv.symm
  let P : (k : ℕ) → Fin (N k + 1) → Set X :=
    Nat.rec (E 0) fun k Pk idx ↦ Pk (e k idx).1 ∩ E (k + 1) (e k idx).2
  have hP_meas : ∀ k i, MeasurableSet (P k i) := fun k ↦ by
    induction k with
    | zero => exact hEm 0
    | succ k ih => intro i; exact (ih _).inter (hEm (k + 1) _)
  have hP_disj : ∀ k, Pairwise (Disjoint on P k) := fun k ↦ by
    induction k with
    | zero => exact hEd 0
    | succ k ih =>
      intro i j hij
      have hne : e k i ≠ e k j := fun h ↦ hij ((e k).injective h)
      rcases ne_or_eq (e k i).1 (e k j).1 with h1 | h1
      · exact (ih h1).mono inter_subset_left inter_subset_left
      · have h2 : (e k i).2 ≠ (e k j).2 := fun h2 ↦ hne (Prod.ext h1 h2)
        exact (hEd (k + 1) h2).mono inter_subset_right inter_subset_right
  have hP_univ : ∀ k, (⋃ i, P k i) = Set.univ := fun k ↦ by
    induction k with
    | zero => exact hEu 0
    | succ k ih =>
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨i1, hi1⟩ := mem_iUnion.mp (ih.symm ▸ mem_univ x)
      obtain ⟨i2, hi2⟩ := mem_iUnion.mp ((hEu (k + 1)).symm ▸ mem_univ x)
      exact ⟨(e k).symm (i1, i2), by simp [P, hi1, hi2]⟩
  have hP_null : ∀ k i, μ (frontier (P k i)) = 0 ∧ ν (frontier (P k i)) = 0 := fun k ↦ by
    induction k with
    | zero => exact hnull 0
    | succ k ih =>
      intro i
      exact ⟨null_frontier_inter (ih _).1 (hnull (k + 1) _).1,
        null_frontier_inter (ih _).2 (hnull (k + 1) _).2⟩
  have hP_mono : Monotone (fun k ↦ MeasurableSpace.generateFrom (Set.range (P k))) :=
    monotone_nat_of_le_succ fun k ↦ MeasurableSpace.generateFrom_le fun s hs ↦ by
      rcases hs with ⟨i1, rfl⟩
      have hrep : P k i1 = ⋃ i2 : Fin (M (k + 1) + 1), P (k + 1) ((e k).symm (i1, i2)) := by
        ext x
        simp only [P, Equiv.apply_symm_apply, mem_iUnion, mem_inter_iff]
        exact ⟨fun hx ↦ let ⟨i2, hi2⟩ := mem_iUnion.mp ((hEu (k + 1)).symm ▸ mem_univ x);
          ⟨i2, hx, hi2⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
      rw [hrep]
      exact MeasurableSet.iUnion fun i2 ↦
        MeasurableSpace.measurableSet_generateFrom ⟨(e k).symm (i1, i2), rfl⟩
  let cov : (k : ℕ) → Finset (Fin (N k + 1)) := fun k ↦
    match k with
    | 0 => (Finset.univ : Finset (Fin (M 0))).image Fin.castSucc
    | k + 1 => Finset.univ.filter fun idx ↦ (e k idx).2 ≠ Fin.last (M (k + 1))
  have hP_cov : ∀ k, K k ⊆ ⋃ i ∈ cov k, P k i := fun k ↦ by
    cases k with
    | zero =>
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hKcov 0 hx)
      exact mem_iUnion₂.mpr ⟨i.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
    | succ k =>
      intro x hx
      obtain ⟨i1, hi1⟩ := mem_iUnion.mp ((hP_univ k).symm ▸ mem_univ x)
      obtain ⟨i2, hi2⟩ := mem_iUnion.mp (hKcov (k + 1) hx)
      refine mem_iUnion₂.mpr ⟨(e k).symm (i1, i2.castSucc), ?_, by simp [P, hi1, hi2]⟩
      simp [cov, Fin.castSucc_ne_last]
  have hP_diam : ∀ k, ∀ i ∈ cov k, Metric.diam (P k i) ≤ 2 * δ k := fun k i hi ↦ by
    cases k with
    | zero =>
      rcases Finset.mem_image.mp hi with ⟨j, -, rfl⟩
      exact hdiam 0 j
    | succ k =>
      have hne : (e k i).2 ≠ Fin.last (M (k + 1)) := (Finset.mem_filter.mp hi).2
      obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hne
      have hsub : P (k + 1) i ⊆ E (k + 1) j.castSucc := by simp [P, hj]
      exact (Metric.diam_mono hsub (hbdd (k + 1) j)).trans (hdiam (k + 1) j)
  have hP_bdd : ∀ k, ∀ i ∈ cov k, Bornology.IsBounded (P k i) := fun k i hi ↦ by
    cases k with
    | zero =>
      rcases Finset.mem_image.mp hi with ⟨j, -, rfl⟩
      exact hbdd 0 j
    | succ k =>
      have hne : (e k i).2 ≠ Fin.last (M (k + 1)) := (Finset.mem_filter.mp hi).2
      obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hne
      have hsub : P (k + 1) i ⊆ E (k + 1) j.castSucc := by simp [P, hj]
      exact (hbdd (k + 1) j).subset hsub
  exact ⟨N, P, cov, hP_meas, hP_disj, hP_univ, hP_null, hP_mono, hP_cov, hP_diam, hP_bdd⟩

end NullBoundaryPartitions

end MeasureTheory

/-! ### Monotone refinement KL convergence and partition recovery measures -/

namespace InformationTheory

section RefinementConvergence

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma exists_lebesgue_oscillation {K : Set X} (hK : IsCompact K) (φ : X →ᵇ ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ y : X, dist x y < r → |φ y - φ x| ≤ η := by
  have hnhds : ∀ x ∈ K, {y : X | |φ y - φ x| < η / 2} ∈ 𝓝 x := fun x _ ↦
    Filter.mem_of_superset
      (φ.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (φ x) (half_pos hη)))
      fun y hy ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hy
  obtain ⟨r, hr0, hr⟩ :=
    Metric.uniformity_basis_dist.lebesgue_number_lemma_nhds hK hnhds
  refine ⟨r, hr0, fun x hx y hxy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hr x hx
  have hxz : |φ x - φ z| < η / 2 := hz (by simp [SetRel.ball, hr0])
  have hyz : |φ y - φ z| < η / 2 := hz (by simpa [SetRel.ball, dist_comm] using hxy)
  have htri : |φ y - φ x| ≤ |φ y - φ z| + |φ x - φ z| := by
    have : φ y - φ x = (φ y - φ z) - (φ x - φ z) := by ring
    rw [this]; exact abs_sub _ _
  linarith

omit [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma measurable_piecewise_partition {ι : Type*} [Fintype ι]
    (P : ι → Set X) (c : ι → ℝ) :
    @Measurable X ℝ (MeasurableSpace.generateFrom (Set.range P)) _
      (fun x ↦ ∑ i : ι, (P i).indicator (fun _ ↦ c i) x) := by
  let _m : MeasurableSpace X := MeasurableSpace.generateFrom (Set.range P)
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hi : MeasurableSet (P i) := MeasurableSpace.measurableSet_generateFrom ⟨i, rfl⟩
  exact measurable_const.indicator hi

/-- **Monotone partition refinement convergence of relative entropy**: on a pseudometric Borel
space, let `P k` be a sequence of finite measurable partitions with `hm k : generateFrom
(range (P k)) ≤ mX` such that compact sets `K k` exhaust the mass of `ν` and `μ`, `K k` is
covered by bounded cells `i ∈ cov k` of diameter `≤ d k`, and `d k → 0`. Then
`klDiv (ν.trim (hm k)) (μ.trim (hm k)) → klDiv ν μ` as `k → ∞`. -/
theorem tendsto_klDiv_trim_of_isCompact_cover (ν μ : Measure X) [IsFiniteMeasure ν]
    [IsFiniteMeasure μ]
    {N : ℕ → ℕ} {P : (k : ℕ) → Fin (N k + 1) → Set X}
    (hPm : ∀ k i, MeasurableSet (P k i))
    (hPd : ∀ k, Pairwise (Disjoint on P k))
    (hPu : ∀ k, (⋃ i, P k i) = Set.univ)
    (hm : ∀ k, MeasurableSpace.generateFrom (Set.range (P k)) ≤ ‹MeasurableSpace X›)
    {K : ℕ → Set X} (hK : ∀ k, IsCompact (K k)) (hK_mono : Monotone K)
    (hνK : Tendsto (fun k ↦ ν (K k)ᶜ) atTop (𝓝 0))
    (hμK : Tendsto (fun k ↦ μ (K k)ᶜ) atTop (𝓝 0))
    {cov : (k : ℕ) → Finset (Fin (N k + 1))}
    (hKcov : ∀ k, K k ⊆ ⋃ i ∈ cov k, P k i)
    {d : ℕ → ℝ} (hd_diam : ∀ k, ∀ i ∈ cov k, Metric.diam (P k i) ≤ d k)
    (hd_bdd : ∀ k, ∀ i ∈ cov k, Bornology.IsBounded (P k i))
    (hd_lim : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun k ↦ klDiv (ν.trim (hm k)) (μ.trim (hm k))) atTop (𝓝 (klDiv ν μ)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · rw [TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_integral_exp_sub_one]
    refine iSup_le fun φ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set M : ℝ := ‖φ‖ + 1
    have hM_pos : 0 < M := by positivity
    have hφ_bdd : ∀ x, |φ x| ≤ M := fun x ↦ by
      have h := φ.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at h
      linarith
    have hC1_pos : 0 < (ν Set.univ).toReal + exp M * (μ Set.univ).toReal + 1 := by positivity
    set η : ℝ := (ε : ℝ) / (2 * ((ν Set.univ).toReal + exp M * (μ Set.univ).toReal + 1))
    have hη_pos : 0 < η := div_pos (NNReal.coe_pos.mpr hε) (by positivity)
    set C2 : ℝ := M + (exp M + 1) + 1
    have hC2_pos : 0 < C2 := by positivity
    set τ : ℝ := (ε : ℝ) / (4 * C2)
    have hτ_pos : 0 < τ := div_pos (NNReal.coe_pos.mpr hε) (by positivity)
    obtain ⟨k1, hk1⟩ :=
      (hνK.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hτ_pos))).exists_forall_of_atTop
    obtain ⟨k2, hk2⟩ :=
      (hμK.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hτ_pos))).exists_forall_of_atTop
    let k0 : ℕ := max k1 k2
    obtain ⟨r0, hr0_pos, hr0⟩ := exists_lebesgue_oscillation (hK k0) φ hη_pos
    obtain ⟨k3, hk3⟩ := (hd_lim.eventually (gt_mem_nhds hr0_pos)).exists_forall_of_atTop
    let K0 : ℕ := max k0 k3
    have h_ev : ∀ k ≥ K0, ENNReal.ofReal (∫ x, φ x ∂ν - ∫ x, (exp (φ x) - 1) ∂μ) ≤
        klDiv (ν.trim (hm k)) (μ.trim (hm k)) + ε := fun k hk ↦ by
      classical
      have hk_k0 : k0 ≤ k := (le_max_left _ _).trans hk
      have hk_k3 : k3 ≤ k := (le_max_right _ _).trans hk
      have hν_tail : ν.real (K k0)ᶜ ≤ τ :=
        ENNReal.toReal_le_of_le_ofReal hτ_pos.le (hk1 k0 (le_max_left _ _)).le
      have hμ_tail : μ.real (K k0)ᶜ ≤ τ :=
        ENNReal.toReal_le_of_le_ofReal hτ_pos.le (hk2 k0 (le_max_right _ _)).le
      let c : Fin (N k + 1) → ℝ := fun i ↦
        if h : (P k i ∩ K k0).Nonempty then φ h.some else 0
      let g : X → ℝ := fun x ↦ ∑ i : Fin (N k + 1), (P k i).indicator (fun _ ↦ c i) x
      have hg_meas : @Measurable X ℝ (MeasurableSpace.generateFrom (Set.range (P k))) _ g :=
        measurable_piecewise_partition (P k) c
      have hg_val : ∀ i x, x ∈ P k i → g x = c i := fun i x hx ↦ by
        dsimp only [g]
        rw [Finset.sum_eq_single i]
        · simp [hx]
        · intro j _ hji
          simp [show x ∉ P k j from fun hxj ↦ (hPd k hji).le_bot ⟨hxj, hx⟩]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hg_bdd : ∀ x, |g x| ≤ M := fun x ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp ((hPu k).symm ▸ mem_univ x)
        rw [hg_val i x hi]; dsimp only [c]
        split_ifs with h
        · exact hφ_bdd _
        · rw [abs_zero]; exact hM_pos.le
      let S_in : Finset (Fin (N k + 1)) := (cov k).filter fun i ↦ (P k i ∩ K k0).Nonempty
      let V : Set X := ⋃ i ∈ S_in, P k i
      have hV_meas : MeasurableSet V :=
        Finset.measurableSet_biUnion _ fun i _ ↦ hPm k i
      have hK0_sub_V : K k0 ⊆ V := fun x hxK ↦ by
        obtain ⟨i, hi_cov, hxi⟩ := mem_iUnion₂.mp (hKcov k (hK_mono hk_k0 hxK))
        exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi_cov, ⟨x, hxi, hxK⟩⟩, hxi⟩
      have hν_Vcompl : ν.real Vᶜ ≤ τ :=
        (measureReal_mono (compl_subset_compl.mpr hK0_sub_V)).trans hν_tail
      have hμ_Vcompl : μ.real Vᶜ ≤ τ :=
        (measureReal_mono (compl_subset_compl.mpr hK0_sub_V)).trans hμ_tail
      have h_on_V : ∀ x ∈ V, |φ x - g x| ≤ η := fun x hx ↦ by
        obtain ⟨i, hi_S, hxi⟩ := mem_iUnion₂.mp hx
        obtain ⟨hi_cov, hne⟩ := Finset.mem_filter.mp hi_S
        rw [hg_val i x hxi]
        simp only [c, dite_eq_left hne]
        have hsome_mem : hne.some ∈ P k i ∧ hne.some ∈ K k0 := hne.some_mem
        have hdist_lt : dist hne.some x < r0 := by
          have hle : dist hne.some x ≤ Metric.diam (P k i) :=
            Metric.dist_le_diam_of_mem (hd_bdd k i hi_cov) hsome_mem.1 hxi
          exact (hle.trans (hd_diam k i hi_cov)).trans_lt (hk3 k hk_k3)
        exact hr0 hne.some hsome_mem.2 x hdist_lt
      have h_off_V : ∀ x, |φ x - g x| ≤ 2 * M := fun x ↦ by
        calc |φ x - g x| ≤ |φ x| + |g x| := abs_sub _ _
          _ ≤ M + M := add_le_add (hφ_bdd x) (hg_bdd x)
          _ = 2 * M := by ring
      have hφ_int_ν : Integrable (fun x ↦ φ x) ν :=
        Integrable.of_bound φ.continuous.measurable.aestronglyMeasurable M (ae_of_all _ hφ_bdd)
      have hg_int_ν : Integrable g ν :=
        Integrable.of_bound ((hg_meas.mono (hm k) le_rfl).aestronglyMeasurable) M
          (ae_of_all _ hg_bdd)
      have hdiff_ν : ∫ x, φ x ∂ν - ∫ x, g x ∂ν ≤ η * ν.real Set.univ + 2 * M * τ := by
        rw [← integral_sub hφ_int_ν hg_int_ν]
        have hsp : ∫ x, (φ x - g x) ∂ν =
            (∫ x in V, (φ x - g x) ∂ν) + ∫ x in Vᶜ, (φ x - g x) ∂ν :=
          (integral_add_compl hV_meas (hφ_int_ν.sub hg_int_ν)).symm
        rw [hsp]
        have hA : ∫ x in V, (φ x - g x) ∂ν ≤ η * ν.real V := by
          calc ∫ x in V, (φ x - g x) ∂ν
              ≤ ∫ _ in V, η ∂ν :=
                setIntegral_mono_on (hφ_int_ν.sub hg_int_ν).integrableOn
                  (integrable_const η).integrableOn hV_meas fun x hx ↦
                    (le_abs_self _).trans (h_on_V x hx)
            _ = η * ν.real V := by simp [Measure.real, mul_comm]
        have hB : ∫ x in Vᶜ, (φ x - g x) ∂ν ≤ 2 * M * ν.real Vᶜ := by
          calc ∫ x in Vᶜ, (φ x - g x) ∂ν
              ≤ ∫ _ in Vᶜ, (2 * M) ∂ν :=
                setIntegral_mono_on (hφ_int_ν.sub hg_int_ν).integrableOn
                  (integrable_const _).integrableOn hV_meas.compl fun x _ ↦
                    (le_abs_self _).trans (h_off_V x)
            _ = 2 * M * ν.real Vᶜ := by simp [Measure.real, mul_comm]
        have hV_le : ν.real V ≤ ν.real Set.univ := measureReal_mono (subset_univ _)
        nlinarith [hη_pos, hM_pos, hν_Vcompl]
      have heφ_int_μ : Integrable (fun x ↦ exp (φ x) - 1) μ :=
        (Integrable.of_bound φ.continuous.measurable.exp.aestronglyMeasurable (exp M)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
            exact exp_le_exp.mpr (le_of_abs_le (hφ_bdd x)))).sub (integrable_const 1)
      have heg_int_μ : Integrable (fun x ↦ exp (g x) - 1) μ :=
        (Integrable.of_bound (hg_meas.mono (hm k) le_rfl).exp.aestronglyMeasurable (exp M)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
            exact exp_le_exp.mpr (le_of_abs_le (hg_bdd x)))).sub (integrable_const 1)
      have hdiff_μ : ∫ x, (exp (g x) - 1) ∂μ - ∫ x, (exp (φ x) - 1) ∂μ ≤
          exp M * η * μ.real Set.univ + (exp M + 1) * τ := by
        rw [← integral_sub heg_int_μ heφ_int_μ]
        have hsp : ∫ x, ((exp (g x) - 1) - (exp (φ x) - 1)) ∂μ =
            (∫ x in V, ((exp (g x) - 1) - (exp (φ x) - 1)) ∂μ) +
              ∫ x in Vᶜ, ((exp (g x) - 1) - (exp (φ x) - 1)) ∂μ :=
          (integral_add_compl hV_meas (heg_int_μ.sub heφ_int_μ)).symm
        rw [hsp]
        have hA : ∫ x in V, ((exp (g x) - 1) - (exp (φ x) - 1)) ∂μ ≤
            exp M * η * μ.real V := by
          calc ∫ x in V, ((exp (g x) - 1) - (exp (φ x) - 1)) ∂μ
              ≤ ∫ _ in V, (exp M * η) ∂μ := by
                refine setIntegral_mono_on (heg_int_μ.sub heφ_int_μ).integrableOn
                  (integrable_const _).integrableOn hV_meas fun x hx ↦ ?_
                have hstep := mul_le_mul_of_nonneg_left (add_one_le_exp (φ x - g x))
                  (exp_pos (g x)).le
                rw [exp_sub, mul_div_cancel₀ _ (exp_pos (g x)).ne'] at hstep
                have hgM : exp (g x) ≤ exp M := exp_le_exp.mpr (le_of_abs_le (hg_bdd x))
                have habs : g x - φ x ≤ η :=
                  (show g x - φ x ≤ |φ x - g x| by
                    simpa [abs_sub_comm] using le_abs_self (g x - φ x)).trans (h_on_V x hx)
                nlinarith [exp_pos (g x)]
            _ = exp M * η * μ.real V := by simp [Measure.real, mul_comm]
        have hB : ∫ x in Vᶜ, ((exp (g x) - 1) - (exp (φ x) - 1)) ∂μ ≤
            (exp M + 1) * μ.real Vᶜ := by
          calc ∫ x in Vᶜ, ((exp (g x) - 1) - (exp (φ x) - 1)) ∂μ
              ≤ ∫ _ in Vᶜ, (exp M + 1) ∂μ :=
                setIntegral_mono_on (heg_int_μ.sub heφ_int_μ).integrableOn
                  (integrable_const _).integrableOn hV_meas.compl fun x _ ↦ by
                    have hgM : exp (g x) ≤ exp M := exp_le_exp.mpr (le_of_abs_le (hg_bdd x))
                    linarith [exp_pos (φ x)]
            _ = (exp M + 1) * μ.real Vᶜ := by simp [Measure.real, mul_comm]
        have hV_le : μ.real V ≤ μ.real Set.univ := measureReal_mono (subset_univ _)
        have h1' : exp M * η * μ.real V ≤ exp M * η * μ.real Set.univ :=
          mul_le_mul_of_nonneg_left hV_le (mul_nonneg (exp_pos M).le hη_pos.le)
        have h2' : (exp M + 1) * μ.real Vᶜ ≤ (exp M + 1) * τ :=
          mul_le_mul_of_nonneg_left hμ_Vcompl (by positivity)
        linarith
      have htot : (∫ x, φ x ∂ν - ∫ x, (exp (φ x) - 1) ∂μ) -
          (∫ x, g x ∂ν - ∫ x, (exp (g x) - 1) ∂μ) ≤ (ε : ℝ) := by
        have h1 : η * ν.real Set.univ + exp M * η * μ.real Set.univ ≤ (ε : ℝ) / 2 := by
          have hfac : η * ν.real Set.univ + exp M * η * μ.real Set.univ =
              η * ((ν Set.univ).toReal + exp M * (μ Set.univ).toReal) := by
            simp only [Measure.real]; ring
          rw [hfac]
          have hle : (ν Set.univ).toReal + exp M * (μ Set.univ).toReal ≤
              (ν Set.univ).toReal + exp M * (μ Set.univ).toReal + 1 := by linarith
          calc η * ((ν Set.univ).toReal + exp M * (μ Set.univ).toReal)
              ≤ η * ((ν Set.univ).toReal + exp M * (μ Set.univ).toReal + 1) :=
                mul_le_mul_of_nonneg_left hle hη_pos.le
            _ = (ε : ℝ) / 2 := by dsimp [η]; field_simp [hC1_pos.ne']
        have h2 : 2 * M * τ + (exp M + 1) * τ ≤ (ε : ℝ) / 2 := by
          have hle : 2 * M + (exp M + 1) ≤ 2 * C2 := by
            dsimp [C2]; linarith [exp_pos M]
          calc 2 * M * τ + (exp M + 1) * τ = (2 * M + (exp M + 1)) * τ := by ring
            _ ≤ (2 * C2) * τ := mul_le_mul_of_nonneg_right hle hτ_pos.le
            _ = (ε : ℝ) / 2 := by dsimp [τ]; field_simp [hC2_pos.ne']; ring
        linarith
      have hvar_g : ENNReal.ofReal (∫ x, g x ∂ν - ∫ x, (exp (g x) - 1) ∂μ) ≤
          klDiv (ν.trim (hm k)) (μ.trim (hm k)) := by
        rw [klDiv_trim_eq_iSup_bounded_measurable (hm k) ν μ]
        exact le_iSup₂_of_le g hg_meas (le_iSup_of_le ⟨M, hg_bdd⟩ le_rfl)
      calc ENNReal.ofReal (∫ x, φ x ∂ν - ∫ x, (exp (φ x) - 1) ∂μ)
          ≤ ENNReal.ofReal ((∫ x, g x ∂ν - ∫ x, (exp (g x) - 1) ∂μ) + (ε : ℝ)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ ENNReal.ofReal (∫ x, g x ∂ν - ∫ x, (exp (g x) - 1) ∂μ) + ε := by
            rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_add_le
        _ ≤ klDiv (ν.trim (hm k)) (μ.trim (hm k)) + ε := add_le_add_left hvar_g _
    have h_ev' : ∀ᶠ k in atTop,
        ENNReal.ofReal (∫ x, φ x ∂ν - ∫ x, (exp (φ x) - 1) ∂μ) ≤
          klDiv (ν.trim (hm k)) (μ.trim (hm k)) + ε :=
      Filter.eventually_atTop.mpr ⟨K0, h_ev⟩
    calc ENNReal.ofReal (∫ x, φ x ∂ν - ∫ x, (exp (φ x) - 1) ∂μ)
        ≤ liminf (fun k ↦ klDiv (ν.trim (hm k)) (μ.trim (hm k)) + (ε : ℝ≥0∞)) atTop :=
          le_liminf_of_le (by isBoundedDefault) h_ev'
      _ = liminf (fun k ↦ klDiv (ν.trim (hm k)) (μ.trim (hm k))) atTop + ε :=
          liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)
  · exact limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun k ↦ klDiv_trim_le ν μ (hm k))

end RefinementConvergence

/-! ### Partition recovery measures and diagonal Γ-limsup approximation -/

section PartitionRecovery

variable {X : Type*} [MeasurableSpace X]

/-- **Partition recovery measure**: reweights a reference measure `μ` inside each cell
`E i` of a finite measurable partition by the cell mass ratio `ν (E i) / μ (E i)`. On cells with
`μ (E i) = 0`, the ratio defaults cleanly to `0`. -/
noncomputable def partitionRecoveryMeasure {ι : Type*} [Fintype ι] (E : ι → Set X)
    (ν μ : Measure X) : Measure X :=
  μ.withDensity fun x ↦ ∑ i : ι, (E i).indicator (fun _ ↦ ν (E i) / μ (E i)) x

/-- Definitional unfolding of `partitionRecoveryMeasure`. -/
theorem partitionRecoveryMeasure_def {ι : Type*} [Fintype ι] (E : ι → Set X) (ν μ : Measure X) :
    partitionRecoveryMeasure E ν μ =
      μ.withDensity fun x ↦ ∑ i : ι, (E i).indicator (fun _ ↦ ν (E i) / μ (E i)) x := by
  rfl

private lemma measurable_partitionRecoveryDensity {ι : Type*} [Fintype ι] (E : ι → Set X)
    (hEm : ∀ i, MeasurableSet (E i)) (ν μ : Measure X) :
    Measurable fun x ↦ ∑ i : ι, (E i).indicator (fun _ ↦ ν (E i) / μ (E i)) x :=
  Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hEm i)

omit [MeasurableSpace X] in
private lemma sum_indicator_eq_of_mem {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    {E : ι → Set X} (hEd : Pairwise (Disjoint on E)) (f : ι → X → α) {i : ι} {x : X}
    (hx : x ∈ E i) :
    (∑ j : ι, (E j).indicator (f j) x) = f i x := by
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · intro j _ hji
    exact Set.indicator_of_notMem (fun hxj ↦ (hEd hji).le_bot ⟨hxj, hx⟩) _
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Measure of a cell `E i` under `partitionRecoveryMeasure E ν μ` equals `ν (E i)` whenever
`μ (E i) ≠ 0` and `μ (E i) ≠ ∞`. -/
theorem partitionRecoveryMeasure_apply_cell {ι : Type*} [Fintype ι] (E : ι → Set X)
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (Disjoint on E))
    (ν μ : Measure X) [IsFiniteMeasure μ] (i : ι) (hμi : μ (E i) ≠ 0) :
    partitionRecoveryMeasure E ν μ (E i) = ν (E i) := by
  rw [partitionRecoveryMeasure_def, withDensity_apply _ (hEm i)]
  rw [setLIntegral_congr_fun (hEm i) fun x hx ↦ sum_indicator_eq_of_mem hEd _ hx,
    setLIntegral_const, ENNReal.div_mul_cancel hμi (measure_ne_top μ (E i))]

/-- Evaluation of `partitionRecoveryMeasure E ν μ` on any measurable set `A` as a sum over cells. -/
theorem partitionRecoveryMeasure_apply {ι : Type*} [Fintype ι] (E : ι → Set X)
    (hEm : ∀ i, MeasurableSet (E i)) (ν μ : Measure X) {A : Set X} (hA : MeasurableSet A) :
    partitionRecoveryMeasure E ν μ A =
      ∑ i : ι, (ν (E i) / μ (E i)) * μ (A ∩ E i) := by
  rw [partitionRecoveryMeasure_def, withDensity_apply _ hA,
    lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hEm i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator (hEm i), Measure.restrict_restrict (hEm i), setLIntegral_const,
    inter_comm (E i) A]

/-- Integral of a bounded measurable function against `partitionRecoveryMeasure E ν μ`. -/
theorem integral_partitionRecoveryMeasure {ι : Type*} [Fintype ι] (E : ι → Set X)
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (Disjoint on E))
    (hEu : (⋃ i, E i) = Set.univ) (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hac : ∀ i, μ (E i) = 0 → ν (E i) = 0)
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(partitionRecoveryMeasure E ν μ) =
      ∑ i : ι, (ν.real (E i) / μ.real (E i)) * ∫ x in E i, f x ∂μ := by
  have hf_int_μ : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  let d : X → ℝ≥0∞ := fun x ↦ ∑ i : ι, (E i).indicator (fun _ ↦ ν (E i) / μ (E i)) x
  have hd_fin : ∀ x, d x < ∞ := fun x ↦
    ENNReal.sum_lt_top.mpr fun i _ ↦ by
      by_cases hxi : x ∈ E i
      · simp only [Set.indicator_of_mem hxi]
        by_cases hμi : μ (E i) = 0
        · simp [hac i hμi]
        · exact ENNReal.div_lt_top (measure_ne_top ν _) hμi
      · simp [hxi]
  rw [partitionRecoveryMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_partitionRecoveryDensity E hEm ν μ) (ae_of_all _ hd_fin)]
  simp only [smul_eq_mul]
  have hsplit : (fun x ↦ (d x).toReal * f x) =
      fun x ↦ ∑ i : ι, (E i).indicator (fun y ↦ (ν.real (E i) / μ.real (E i)) * f y) x := by
    ext x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hEu.symm ▸ mem_univ x)
    rw [show d x = ν (E i) / μ (E i) from sum_indicator_eq_of_mem hEd _ hi,
      sum_indicator_eq_of_mem hEd _ hi, ENNReal.toReal_div]
    rfl
  rw [hsplit, integral_finsetSum _ fun i _ ↦ (hf_int_μ.const_mul _).indicator (hEm i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator (hEm i), integral_const_mul]

/-- `partitionRecoveryMeasure E ν μ` is a finite measure whenever `ν` and `μ` are finite. -/
theorem isFiniteMeasure_partitionRecoveryMeasure {ι : Type*} [Fintype ι] (E : ι → Set X)
    (hEm : ∀ i, MeasurableSet (E i)) (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    IsFiniteMeasure (partitionRecoveryMeasure E ν μ) := by
  refine ⟨?_⟩
  rw [partitionRecoveryMeasure_apply E hEm ν μ .univ]
  refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
  by_cases hμi : μ (E i) = 0
  · simp [hμi]
  · rw [univ_inter, ENNReal.div_mul_cancel hμi (measure_ne_top μ (E i))]
    exact measure_lt_top ν (E i)

/-- `partitionRecoveryMeasure E ν μ` is a probability measure whenever `ν` is a probability
measure, `μ` is finite, and `∀ i, μ (E i) = 0 → ν (E i) = 0`. -/
theorem isProbabilityMeasure_partitionRecoveryMeasure {ι : Type*} [Fintype ι] (E : ι → Set X)
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (Disjoint on E))
    (hEu : (⋃ i, E i) = Set.univ) (ν μ : Measure X) [IsProbabilityMeasure ν] [IsFiniteMeasure μ]
    (hac : ∀ i, μ (E i) = 0 → ν (E i) = 0) :
    IsProbabilityMeasure (partitionRecoveryMeasure E ν μ) := by
  refine ⟨?_⟩
  rw [partitionRecoveryMeasure_apply E hEm ν μ .univ]
  have hterm : ∀ i : ι, (ν (E i) / μ (E i)) * μ (Set.univ ∩ E i) = ν (E i) := fun i ↦ by
    rw [univ_inter]
    by_cases hμi : μ (E i) = 0
    · simp [hμi, hac i hμi]
    · exact ENNReal.div_mul_cancel hμi (measure_ne_top μ (E i))
  simp_rw [hterm]
  have hm := measure_iUnion (μ := ν) hEd hEm
  rw [hEu, measure_univ, tsum_fintype] at hm
  exact hm.symm

/-- **Exact KL identity for the partition recovery measure**: assuming
`∀ i, μ (E i) = 0 → ν (E i) = 0`,
we have `klDiv (partitionRecoveryMeasure E ν μ) μ = klDiv (ν.trim hmE) (μ.trim hmE)`. -/
theorem klDiv_partitionRecoveryMeasure_eq_trim {ι : Type*} [Fintype ι] (E : ι → Set X)
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (Disjoint on E))
    (hEu : (⋃ i, E i) = Set.univ)
    (hmE : MeasurableSpace.generateFrom (Set.range E) ≤ ‹MeasurableSpace X›)
    (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hac : ∀ i, μ (E i) = 0 → ν (E i) = 0) :
    klDiv (partitionRecoveryMeasure E ν μ) μ = klDiv (ν.trim hmE) (μ.trim hmE) := by
  have hρ_fin : IsFiniteMeasure (partitionRecoveryMeasure E ν μ) :=
    isFiniteMeasure_partitionRecoveryMeasure E hEm ν μ
  have hρ_ac : partitionRecoveryMeasure E ν μ ≪ μ := withDensity_absolutelyContinuous _ _
  rw [klDiv_eq_lintegral_klFun_of_ac hρ_ac,
    klDiv_trim_generateFrom_partition_eq_sum_klFun E hEm hEd hEu hmE ν μ hac]
  let d : X → ℝ≥0∞ := fun x ↦ ∑ i : ι, (E i).indicator (fun _ ↦ ν (E i) / μ (E i)) x
  have hrn : (partitionRecoveryMeasure E ν μ).rnDeriv μ =ᵐ[μ] d :=
    Measure.rnDeriv_withDensity μ (measurable_partitionRecoveryDensity E hEm ν μ)
  rw [lintegral_congr_ae (hrn.mono fun x hx ↦ by rw [hx])]
  have hpart : ∀ x, ENNReal.ofReal (klFun (d x).toReal) =
      ∑ i : ι, (E i).indicator
        (fun _ ↦ ENNReal.ofReal (klFun (ν.real (E i) / μ.real (E i)))) x := fun x ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hEu.symm ▸ mem_univ x)
    rw [show d x = ν (E i) / μ (E i) from sum_indicator_eq_of_mem hEd _ hi,
      sum_indicator_eq_of_mem hEd _ hi, ENNReal.toReal_div]
    rfl
  simp_rw [hpart]
  rw [lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hEm i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator (hEm i), setLIntegral_const]

/-- **KL monotonicity bound for the partition recovery measure**:
`klDiv (partitionRecoveryMeasure E ν μ) μ ≤ klDiv ν μ`. -/
theorem klDiv_partitionRecoveryMeasure_le {ι : Type*} [Fintype ι] (E : ι → Set X)
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (Disjoint on E))
    (hEu : (⋃ i, E i) = Set.univ) (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hac : ∀ i, μ (E i) = 0 → ν (E i) = 0) :
    klDiv (partitionRecoveryMeasure E ν μ) μ ≤ klDiv ν μ := by
  have hmE : MeasurableSpace.generateFrom (Set.range E) ≤ ‹MeasurableSpace X› :=
    MeasurableSpace.generateFrom_le fun _ ⟨i, hi⟩ ↦ hi ▸ hEm i
  rw [klDiv_partitionRecoveryMeasure_eq_trim E hEm hEd hEu hmE ν μ hac]
  exact klDiv_trim_le ν μ hmE

end PartitionRecovery

section RecoveryConvergence

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma tendsto_setIntegral_of_null_frontier {μs : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (hμs : Tendsto μs atTop (𝓝 μ))
    {E : Set X} (hEm : MeasurableSet E) (hEf : (μ : Measure X) (frontier E) = 0)
    (f : X →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ x in E, f x ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x in E, f x ∂(μ : Measure X))) := by
  have h1 : Tendsto (fun n ↦ ∫ x in E, (f x + ‖f‖ + 1) ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x in E, (f x + ‖f‖ + 1) ∂(μ : Measure X))) := by
    let g : X →ᵇ ℝ := f + BoundedContinuousFunction.const X (‖f‖ + 1)
    have hg_pos : ∀ x, 0 ≤ g x := fun x ↦ by
      have h := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at h
      have h1 := neg_le_of_abs_le h
      simp only [g, add_apply, BoundedContinuousFunction.const_apply]
      linarith
    have hg_le : ∀ x, g x ≤ 2 * ‖f‖ + 1 := fun x ↦ by
      have h := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at h
      simp only [g, add_apply, BoundedContinuousFunction.const_apply]
      linarith [le_abs_self (f x)]
    have hfin_wd : ∀ ρ : ProbabilityMeasure X,
        IsFiniteMeasure ((ρ : Measure X).withDensity fun x ↦ ENNReal.ofReal (g x)) := fun ρ ↦
      ⟨by
        rw [withDensity_apply _ .univ, setLIntegral_univ]
        refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hg_le x)) ?_
        rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_lt_top⟩
    let νs : ℕ → FiniteMeasure X := fun n ↦
      ⟨(μs n : Measure X).withDensity fun x ↦ ENNReal.ofReal (g x), hfin_wd (μs n)⟩
    let ν : FiniteMeasure X :=
      ⟨(μ : Measure X).withDensity fun x ↦ ENNReal.ofReal (g x), hfin_wd μ⟩
    have hν_lim : Tendsto νs atTop (𝓝 ν) := by
      rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
      intro h
      have heq : ∀ ρ : ProbabilityMeasure X,
          ∫ x, h x ∂((ρ : Measure X).withDensity fun x ↦ ENNReal.ofReal (g x)) =
            ∫ x, (g * h) x ∂(ρ : Measure X) := fun ρ ↦ by
        rw [integral_withDensity_eq_integral_toReal_smul
          g.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp [ENNReal.toReal_ofReal (hg_pos x), smul_eq_mul]
      change Tendsto
          (fun n ↦ ∫ x, h x ∂((μs n : Measure X).withDensity fun x ↦ ENNReal.ofReal (g x)))
          atTop (𝓝 (∫ x, h x ∂((μ : Measure X).withDensity fun x ↦ ENNReal.ofReal (g x))))
      simp_rw [heq]
      exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμs) (g * h)
    have hν_null : (ν : Measure X) (frontier E) = 0 :=
      withDensity_absolutelyContinuous _ _ hEf
    have hmeas_lim := FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto hν_lim hν_null
    have htoReal := (ENNReal.continuousAt_toReal (measure_ne_top (ν : Measure X) E)).tendsto.comp
      hmeas_lim
    have heval : ∀ ρ : ProbabilityMeasure X,
        (((ρ : Measure X).withDensity fun x ↦ ENNReal.ofReal (g x)) E).toReal =
          ∫ x in E, (f x + ‖f‖ + 1) ∂(ρ : Measure X) := fun ρ ↦ by
      rw [withDensity_apply _ hEm,
        ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ hg_pos x)
          g.continuous.measurable.aestronglyMeasurable]
      refine setIntegral_congr_fun hEm fun x _ ↦ ?_
      simp [g, add_assoc]
    have htoReal' : Tendsto
        (fun n ↦ (((μs n : Measure X).withDensity fun x ↦ ENNReal.ofReal (g x)) E).toReal)
        atTop (𝓝 ((((μ : Measure X).withDensity fun x ↦ ENNReal.ofReal (g x)) E).toReal)) :=
      htoReal
    simpa only [heval] using htoReal'
  have h2 : Tendsto (fun n ↦ (‖f‖ + 1) * (μs n : Measure X).real E) atTop
      (𝓝 ((‖f‖ + 1) * (μ : Measure X).real E)) := by
    have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμs hEf
    have htr := (ENNReal.continuousAt_toReal (measure_ne_top (μ : Measure X) E)).tendsto.comp hm
    exact tendsto_const_nhds.mul htr
  have hsub := h1.sub h2
  have hsimp : ∀ ρ : ProbabilityMeasure X,
      (∫ x in E, (f x + ‖f‖ + 1) ∂(ρ : Measure X)) - (‖f‖ + 1) * (ρ : Measure X).real E =
        ∫ x in E, f x ∂(ρ : Measure X) := fun ρ ↦ by
    have hf_int : IntegrableOn (fun x ↦ f x) E (ρ : Measure X) :=
      (Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
        (ae_of_all _ f.norm_coe_le_norm)).integrableOn
    have hadd : (fun x ↦ f x + ‖f‖ + 1) = fun x ↦ f x + (‖f‖ + 1) := by ext x; ring
    rw [hadd, integral_add hf_int (integrable_const _).integrableOn]
    simp [Measure.real, mul_comm]
  simpa only [hsimp] using hsub

/-- **Weak convergence of fixed-partition recovery measures**: for a finite null-boundary
partition `E` of `X`, probability measures `μ_n → μ`, and a probability measure `ν ≪ μ`,
`partitionRecoveryMeasure E ν (μ_n)` converges narrowly to `partitionRecoveryMeasure E ν μ` as
`n → ∞` (after throwing away finitely many indices where a positive-`ν` cell has zero `μ_n`-mass).
-/
theorem tendsto_partitionRecoveryMeasure_of_tendsto {ι : Type*} [Fintype ι] (E : ι → Set X)
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (Disjoint on E))
    (hEu : (⋃ i, E i) = Set.univ)
    {μs : ℕ → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X}
    (hμs : Tendsto μs atTop (𝓝 μ))
    (hEf : ∀ i, (μ : Measure X) (frontier (E i)) = 0)
    (hac : ∀ i, (μ : Measure X) (E i) = 0 → (ν : Measure X) (E i) = 0) :
    ∀ f : X →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ x, f x ∂(partitionRecoveryMeasure E (ν : Measure X) (μs n : Measure X)))
        atTop (𝓝 (∫ x, f x ∂(partitionRecoveryMeasure E (ν : Measure X) (μ : Measure X)))) := by
  intro f
  have hcell_lim : ∀ i : ι,
      Tendsto (fun n ↦ (μs n : Measure X) (E i)) atTop (𝓝 ((μ : Measure X) (E i))) := fun i ↦
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμs (hEf i)
  have h_ev_ac : ∀ᶠ n in atTop,
      ∀ i : ι, (μs n : Measure X) (E i) = 0 → (ν : Measure X) (E i) = 0 := by
    have h_each : ∀ i : ι,
        ∀ᶠ n in atTop, (μs n : Measure X) (E i) = 0 → (ν : Measure X) (E i) = 0 := fun i ↦ by
      by_cases hμi : (μ : Measure X) (E i) = 0
      · exact Eventually.of_forall fun _ _ ↦ hac i hμi
      · filter_upwards [(hcell_lim i).eventually_ne hμi] with n hn h0 using (hn h0).elim
    exact eventually_all.mpr h_each
  have hlim_sum : Tendsto
      (fun n ↦ ∑ i : ι, ((ν : Measure X).real (E i) / (μs n : Measure X).real (E i)) *
        ∫ x in E i, f x ∂(μs n : Measure X))
      atTop
      (𝓝 (∑ i : ι, ((ν : Measure X).real (E i) / (μ : Measure X).real (E i)) *
        ∫ x in E i, f x ∂(μ : Measure X))) := by
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    by_cases hμi : (μ : Measure X) (E i) = 0
    · have hνi : (ν : Measure X).real (E i) = 0 := by simp [Measure.real, hac i hμi]
      simp [hνi]
    · have hμ_pos : (μ : Measure X).real (E i) ≠ 0 :=
        (ENNReal.toReal_pos hμi (measure_ne_top _ _)).ne'
      have hreal_lim : Tendsto (fun n ↦ (μs n : Measure X).real (E i)) atTop
          (𝓝 ((μ : Measure X).real (E i))) :=
        (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp (hcell_lim i)
      exact (tendsto_const_nhds.div hreal_lim hμ_pos).mul
        (tendsto_setIntegral_of_null_frontier hμs (hEm i) (hEf i) f)
  have hrhs := integral_partitionRecoveryMeasure E hEm hEd hEu (ν : Measure X) (μ : Measure X)
    hac f.continuous.measurable (C := ‖f‖)
    (fun x ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  rw [hrhs]
  refine hlim_sum.congr' ?_
  filter_upwards [h_ev_ac] with n hn
  exact (integral_partitionRecoveryMeasure E hEm hEd hEu (ν : Measure X) (μs n : Measure X)
    hn f.continuous.measurable (C := ‖f‖)
    (fun x ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)).symm

/-- **KL convergence of fixed-partition recovery measures**: under the hypotheses of
`tendsto_partitionRecoveryMeasure_of_tendsto`,
`klDiv (partitionRecoveryMeasure E ν (μ_n)) (μ_n) → klDiv (ν.trim hmE) (μ.trim hmE)` as `n → ∞`. -/
theorem tendsto_klDiv_partitionRecoveryMeasure_of_tendsto {ι : Type*} [Fintype ι] (E : ι → Set X)
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (Disjoint on E))
    (hEu : (⋃ i, E i) = Set.univ)
    (hmE : MeasurableSpace.generateFrom (Set.range E) ≤ ‹MeasurableSpace X›)
    {μs : ℕ → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X}
    (hμs : Tendsto μs atTop (𝓝 μ))
    (hEf : ∀ i, (μ : Measure X) (frontier (E i)) = 0)
    (hac : ∀ i, (μ : Measure X) (E i) = 0 → (ν : Measure X) (E i) = 0) :
    Tendsto (fun n ↦ klDiv (partitionRecoveryMeasure E (ν : Measure X) (μs n : Measure X))
      (μs n : Measure X)) atTop
      (𝓝 (klDiv ((ν : Measure X).trim hmE) ((μ : Measure X).trim hmE))) := by
  have hcell_lim : ∀ i : ι,
      Tendsto (fun n ↦ (μs n : Measure X) (E i)) atTop (𝓝 ((μ : Measure X) (E i))) := fun i ↦
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμs (hEf i)
  have h_ev_ac : ∀ᶠ n in atTop,
      ∀ i : ι, (μs n : Measure X) (E i) = 0 → (ν : Measure X) (E i) = 0 :=
    eventually_all.mpr fun i ↦ by
      by_cases hμi : (μ : Measure X) (E i) = 0
      · exact Eventually.of_forall fun _ _ ↦ hac i hμi
      · filter_upwards [(hcell_lim i).eventually_ne hμi] with n hn h0 using (hn h0).elim
  rw [klDiv_trim_generateFrom_partition_eq_ofReal_sum_log E hEm hEd hEu hmE _ _ hac]
  have hterm_lim : ∀ i : ι,
      Tendsto (fun n ↦ (ν : Measure X).real (E i) *
        log ((ν : Measure X).real (E i) / (μs n : Measure X).real (E i)))
        atTop (𝓝 ((ν : Measure X).real (E i) *
          log ((ν : Measure X).real (E i) / (μ : Measure X).real (E i)))) := fun i ↦ by
    by_cases hνi : (ν : Measure X) (E i) = 0
    · simp [Measure.real, hνi]
    · have hμi : (μ : Measure X) (E i) ≠ 0 := fun h0 ↦ hνi (hac i h0)
      have hν_pos : 0 < (ν : Measure X).real (E i) := ENNReal.toReal_pos hνi (measure_ne_top _ _)
      have hμ_pos : 0 < (μ : Measure X).real (E i) := ENNReal.toReal_pos hμi (measure_ne_top _ _)
      have hreal_lim : Tendsto (fun n ↦ (μs n : Measure X).real (E i)) atTop
          (𝓝 ((μ : Measure X).real (E i))) :=
        (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp (hcell_lim i)
      have hdiv_lim : Tendsto (fun n ↦ (ν : Measure X).real (E i) / (μs n : Measure X).real (E i))
          atTop (𝓝 ((ν : Measure X).real (E i) / (μ : Measure X).real (E i))) :=
        tendsto_const_nhds.div hreal_lim hμ_pos.ne'
      exact tendsto_const_nhds.mul
        ((continuousAt_log (div_pos hν_pos hμ_pos).ne').tendsto.comp hdiv_lim)
  have hsum_lim : Tendsto
      (fun n ↦ ENNReal.ofReal ((∑ i : ι, (ν : Measure X).real (E i) *
          log ((ν : Measure X).real (E i) / (μs n : Measure X).real (E i))) +
        (μs n : Measure X).real Set.univ - (ν : Measure X).real Set.univ))
      atTop
      (𝓝 (ENNReal.ofReal ((∑ i : ι, (ν : Measure X).real (E i) *
          log ((ν : Measure X).real (E i) / (μ : Measure X).real (E i))) +
        (μ : Measure X).real Set.univ - (ν : Measure X).real Set.univ))) := by
    simp only [probReal_univ]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((tendsto_finsetSum _ fun i _ ↦ hterm_lim i).add tendsto_const_nhds).sub tendsto_const_nhds)
  refine hsum_lim.congr' ?_
  filter_upwards [h_ev_ac] with n hn
  rw [klDiv_partitionRecoveryMeasure_eq_trim E hEm hEd hEu hmE _ _ hn,
    klDiv_trim_generateFrom_partition_eq_ofReal_sum_log E hEm hEd hEu hmE _ _ hn]

/-- **Narrow convergence of partition recovery measures along refining compact covers**: when
`ν ≪ μ` and finite partitions `P k` cover exhausting compact sets `K k` by bounded cells of
vanishing diameter `d k → 0`, the recovery measures `partitionRecoveryMeasure (P k) ν μ` converge
narrowly to `ν` as `k → ∞`. -/
theorem tendsto_partitionRecoveryMeasure_of_compact_exhaustion (ν μ : ProbabilityMeasure X)
    (hνμ : (ν : Measure X) ≪ (μ : Measure X))
    {N : ℕ → ℕ} {P : (k : ℕ) → Fin (N k + 1) → Set X}
    (hPm : ∀ k i, MeasurableSet (P k i))
    (hPd : ∀ k, Pairwise (Disjoint on P k))
    (hPu : ∀ k, (⋃ i, P k i) = Set.univ)
    {K : ℕ → Set X} (hK : ∀ k, IsCompact (K k)) (hK_mono : Monotone K)
    (hνK : Tendsto (fun k ↦ (ν : Measure X) (K k)ᶜ) atTop (𝓝 0))
    {cov : (k : ℕ) → Finset (Fin (N k + 1))}
    (hKcov : ∀ k, K k ⊆ ⋃ i ∈ cov k, P k i)
    {d : ℕ → ℝ} (hd_diam : ∀ k, ∀ i ∈ cov k, Metric.diam (P k i) ≤ d k)
    (hd_bdd : ∀ k, ∀ i ∈ cov k, Bornology.IsBounded (P k i))
    (hd_lim : Tendsto d atTop (𝓝 0)) :
    Tendsto
      (show ℕ → ProbabilityMeasure X from fun k ↦
        ⟨partitionRecoveryMeasure (P k) (ν : Measure X) (μ : Measure X),
          isProbabilityMeasure_partitionRecoveryMeasure (P k) (hPm k) (hPd k) (hPu k) _ _
            fun _ hi ↦ hνμ hi⟩)
      atTop (𝓝 ν) := by
  let recSeq : ℕ → ProbabilityMeasure X := fun k ↦
    ⟨partitionRecoveryMeasure (P k) (ν : Measure X) (μ : Measure X),
      isProbabilityMeasure_partitionRecoveryMeasure (P k) (hPm k) (hPd k) (hPu k) _ _
        fun i hi ↦ hνμ hi⟩
  change Tendsto recSeq atTop (𝓝 ν)
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := ‖f‖ + 1
  have hM_pos : 0 < M := by positivity
  have hf_bdd : ∀ x, |f x| ≤ M := fun x ↦ by
    have h := f.norm_coe_le_norm x; rw [Real.norm_eq_abs] at h; linarith
  obtain ⟨k1, hk1⟩ := (hνK.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.mpr (div_pos hε (by positivity : 0 < 4 * M))))).exists_forall_of_atTop
  obtain ⟨r0, hr0_pos, hr0⟩ :=
    exists_lebesgue_oscillation (hK k1) f (div_pos hε (by norm_num : (0 : ℝ) < 4))
  obtain ⟨k2, hk2⟩ := (hd_lim.eventually (gt_mem_nhds hr0_pos)).exists_forall_of_atTop
  refine ⟨max k1 k2, fun k hk ↦ ?_⟩
  have hk_k1 : k1 ≤ k := (le_max_left _ _).trans hk
  have hk_k2 : k2 ≤ k := (le_max_right _ _).trans hk
  have hac : ∀ i, (μ : Measure X) (P k i) = 0 → (ν : Measure X) (P k i) = 0 := fun i hi ↦ hνμ hi
  have hint_rec := integral_partitionRecoveryMeasure (P k) (hPm k) (hPd k) (hPu k)
    (ν : Measure X) (μ : Measure X) hac f.continuous.measurable (C := M) hf_bdd
  have hν_split : ∫ x, f x ∂(ν : Measure X) =
      ∑ i : Fin (N k + 1), ∫ x in P k i, f x ∂(ν : Measure X) := by
    have hpart : (fun x ↦ f x) =
        fun x ↦ ∑ i : Fin (N k + 1), (P k i).indicator (fun y ↦ f y) x := by
      ext x
      obtain ⟨i, hi⟩ := mem_iUnion.mp ((hPu k).symm ▸ mem_univ x)
      exact (sum_indicator_eq_of_mem (hPd k) (fun _ y ↦ f y) hi).symm
    have hf_int : Integrable (fun x ↦ f x) (ν : Measure X) :=
      Integrable.of_bound f.continuous.measurable.aestronglyMeasurable M (ae_of_all _ hf_bdd)
    calc ∫ x, f x ∂(ν : Measure X)
        = ∫ x, ∑ i : Fin (N k + 1), (P k i).indicator (fun y ↦ f y) x ∂(ν : Measure X) := by
            conv_lhs => rw [hpart]
      _ = ∑ i : Fin (N k + 1), ∫ x, (P k i).indicator (fun y ↦ f y) x ∂(ν : Measure X) :=
            integral_finsetSum _ fun i _ ↦ hf_int.indicator (hPm k i)
      _ = ∑ i : Fin (N k + 1), ∫ x in P k i, f x ∂(ν : Measure X) :=
            Finset.sum_congr rfl fun i _ ↦ integral_indicator (hPm k i)
  classical
  have hcell_bound : ∀ i : Fin (N k + 1),
      |((ν : Measure X).real (P k i) / (μ : Measure X).real (P k i)) *
          (∫ x in P k i, f x ∂(μ : Measure X)) - ∫ x in P k i, f x ∂(ν : Measure X)| ≤
        (if (P k i ∩ K k1).Nonempty then ε / 2 else 2 * M) * (ν : Measure X).real (P k i) := by
    intro i
    by_cases hμi : (μ : Measure X) (P k i) = 0
    · have hνi : (ν : Measure X) (P k i) = 0 := hνμ hμi
      simp [Measure.real, hμi, hνi, Measure.restrict_eq_zero.mpr hνi]
    · have hμ_pos : 0 < (μ : Measure X).real (P k i) := ENNReal.toReal_pos hμi (measure_ne_top _ _)
      split_ifs with hne
      · have hi_cov : i ∈ cov k := by
          obtain ⟨x0, hx0i, hx0K⟩ := hne
          obtain ⟨j, hj_cov, hx0j⟩ := mem_iUnion₂.mp (hKcov k (hK_mono hk_k1 hx0K))
          have hij : i = j := by
            by_contra hne_ij; exact (hPd k hne_ij).le_bot ⟨hx0i, hx0j⟩
          exact hij ▸ hj_cov
        let x0 : X := hne.some
        have hx0i : x0 ∈ P k i := hne.some_mem.1
        have hx0K : x0 ∈ K k1 := hne.some_mem.2
        have hosc : ∀ x ∈ P k i, |f x - f x0| ≤ ε / 4 := fun x hx ↦
          hr0 x0 hx0K x (((Metric.dist_le_diam_of_mem (hd_bdd k i hi_cov) hx0i hx).trans
            (hd_diam k i hi_cov)).trans_lt (hk2 k hk_k2))
        have hosc_bound : ∀ (ρ : ProbabilityMeasure X),
            |∫ x in P k i, f x ∂(ρ : Measure X) - f x0 * (ρ : Measure X).real (P k i)| ≤
              (ε / 4) * (ρ : Measure X).real (P k i) := fun ρ ↦ by
          have hf_int : IntegrableOn (fun x ↦ f x) (P k i) (ρ : Measure X) :=
            (Integrable.of_bound f.continuous.measurable.aestronglyMeasurable M
              (ae_of_all _ hf_bdd)).integrableOn
          have hsub : ∫ x in P k i, f x ∂(ρ : Measure X) - f x0 * (ρ : Measure X).real (P k i) =
              ∫ x in P k i, (f x - f x0) ∂(ρ : Measure X) := by
            rw [integral_sub hf_int (integrable_const _).integrableOn]
            simp [Measure.real, mul_comm]
          rw [hsub]
          calc |∫ x in P k i, (f x - f x0) ∂(ρ : Measure X)|
              ≤ ∫ x in P k i, |f x - f x0| ∂(ρ : Measure X) := abs_integral_le_integral_abs
            _ ≤ ∫ _ in P k i, (ε / 4) ∂(ρ : Measure X) :=
                setIntegral_mono_on (hf_int.sub (integrable_const _).integrableOn).abs
                  (integrable_const _).integrableOn (hPm k i) hosc
            _ = (ε / 4) * (ρ : Measure X).real (P k i) := by simp [Measure.real, mul_comm]
        have h1 := hosc_bound μ
        have h2 := hosc_bound ν
        set r := (ν : Measure X).real (P k i) / (μ : Measure X).real (P k i)
        have hr0' : 0 ≤ r := div_nonneg measureReal_nonneg hμ_pos.le
        have hr_mul : r * (μ : Measure X).real (P k i) = (ν : Measure X).real (P k i) :=
          div_mul_cancel₀ _ hμ_pos.ne'
        have hrew : r * (∫ x in P k i, f x ∂(μ : Measure X)) - ∫ x in P k i, f x ∂(ν : Measure X) =
            r * (∫ x in P k i, f x ∂(μ : Measure X) - f x0 * (μ : Measure X).real (P k i)) -
              (∫ x in P k i, f x ∂(ν : Measure X) - f x0 * (ν : Measure X).real (P k i)) := by
          have : r * (f x0 * (μ : Measure X).real (P k i)) =
              f x0 * (ν : Measure X).real (P k i) := by
            rw [← mul_assoc, mul_comm r, mul_assoc, hr_mul]
          linarith
        rw [hrew]
        calc |r * (∫ x in P k i, f x ∂(μ : Measure X) - f x0 * (μ : Measure X).real (P k i)) -
              (∫ x in P k i, f x ∂(ν : Measure X) - f x0 * (ν : Measure X).real (P k i))|
            ≤ |r * (∫ x in P k i, f x ∂(μ : Measure X) - f x0 * (μ : Measure X).real (P k i))| +
              |∫ x in P k i, f x ∂(ν : Measure X) - f x0 * (ν : Measure X).real (P k i)| :=
              abs_sub _ _
          _ = r * |∫ x in P k i, f x ∂(μ : Measure X) - f x0 * (μ : Measure X).real (P k i)| +
              |∫ x in P k i, f x ∂(ν : Measure X) - f x0 * (ν : Measure X).real (P k i)| := by
              rw [abs_mul, abs_of_nonneg hr0']
          _ ≤ r * ((ε / 4) * (μ : Measure X).real (P k i)) +
              (ε / 4) * (ν : Measure X).real (P k i) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 hr0') h2
          _ = (ε / 2) * (ν : Measure X).real (P k i) := by
              have : r * ((ε / 4) * (μ : Measure X).real (P k i)) =
                  (ε / 4) * (ν : Measure X).real (P k i) := by
                rw [← mul_assoc, mul_comm r, mul_assoc, hr_mul]
              linarith
      · have hbd : ∀ (ρ : ProbabilityMeasure X),
            |∫ x in P k i, f x ∂(ρ : Measure X)| ≤ M * (ρ : Measure X).real (P k i) := fun ρ ↦ by
          have hf_int : IntegrableOn (fun x ↦ f x) (P k i) (ρ : Measure X) :=
            (Integrable.of_bound f.continuous.measurable.aestronglyMeasurable M
              (ae_of_all _ hf_bdd)).integrableOn
          calc |∫ x in P k i, f x ∂(ρ : Measure X)|
              ≤ ∫ x in P k i, |f x| ∂(ρ : Measure X) := abs_integral_le_integral_abs
            _ ≤ ∫ _ in P k i, M ∂(ρ : Measure X) :=
                setIntegral_mono_on hf_int.abs (integrable_const M).integrableOn
                  (hPm k i) fun x _ ↦ hf_bdd x
            _ = M * (ρ : Measure X).real (P k i) := by simp [Measure.real, mul_comm]
        set r := (ν : Measure X).real (P k i) / (μ : Measure X).real (P k i)
        have hr0' : 0 ≤ r := div_nonneg measureReal_nonneg hμ_pos.le
        have hr_mul : r * (μ : Measure X).real (P k i) = (ν : Measure X).real (P k i) :=
          div_mul_cancel₀ _ hμ_pos.ne'
        calc |r * (∫ x in P k i, f x ∂(μ : Measure X)) - ∫ x in P k i, f x ∂(ν : Measure X)|
            ≤ |r * (∫ x in P k i, f x ∂(μ : Measure X))| + |∫ x in P k i, f x ∂(ν : Measure X)| :=
              abs_sub _ _
          _ = r * |∫ x in P k i, f x ∂(μ : Measure X)| + |∫ x in P k i, f x ∂(ν : Measure X)| := by
              rw [abs_mul, abs_of_nonneg hr0']
          _ ≤ r * (M * (μ : Measure X).real (P k i)) + M * (ν : Measure X).real (P k i) :=
              add_le_add (mul_le_mul_of_nonneg_left (hbd μ) hr0') (hbd ν)
          _ = (2 * M) * (ν : Measure X).real (P k i) := by
              have : r * (M * (μ : Measure X).real (P k i)) = M * (ν : Measure X).real (P k i) := by
                rw [← mul_assoc, mul_comm r, mul_assoc, hr_mul]
              linarith
  have hsum_all : ∑ i : Fin (N k + 1), (ν : Measure X).real (P k i) = 1 := by
    have hm := measure_iUnion (μ := (ν : Measure X)) (hPd k) (hPm k)
    rw [hPu k, measure_univ, tsum_fintype] at hm
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ← hm, ENNReal.toReal_one]
  let S_out : Finset (Fin (N k + 1)) := Finset.univ.filter fun i ↦ ¬ (P k i ∩ K k1).Nonempty
  have hsum_out : ∑ i ∈ S_out, (ν : Measure X).real (P k i) ≤ (ν : Measure X).real (K k1)ᶜ := by
    have hdisj_out : (S_out : Set (Fin (N k + 1))).PairwiseDisjoint (P k) := fun i _ j _ hij ↦
      hPd k hij
    have hsub : (⋃ i ∈ S_out, P k i) ⊆ (K k1)ᶜ := by
      intro x hx hxK
      obtain ⟨i, hi_mem, hxi⟩ := mem_iUnion₂.mp hx
      exact (Finset.mem_filter.mp hi_mem).2 ⟨x, hxi, hxK⟩
    have hm_out : (ν : Measure X) (⋃ i ∈ S_out, P k i) = ∑ i ∈ S_out, (ν : Measure X) (P k i) :=
      measure_biUnion_finset hdisj_out fun i _ ↦ hPm k i
    have hle : (∑ i ∈ S_out, (ν : Measure X) (P k i)) ≤ (ν : Measure X) (K k1)ᶜ :=
      hm_out ▸ measure_mono hsub
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle
  have htail_lt : (ν : Measure X).real (K k1)ᶜ < ε / (4 * M) := by
    have hlt := hk1 k1 le_rfl
    have hpos : 0 ≤ ε / (4 * M) := (div_pos hε (by positivity)).le
    have hto := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
    rwa [ENNReal.toReal_ofReal hpos] at hto
  change dist (∫ x, f x ∂(recSeq k : Measure X)) (∫ x, f x ∂(ν : Measure X)) < ε
  rw [Real.dist_eq, show (∫ x, f x ∂(recSeq k : Measure X)) - ∫ x, f x ∂(ν : Measure X) =
      ∑ i : Fin (N k + 1), (((ν : Measure X).real (P k i) / (μ : Measure X).real (P k i)) *
        (∫ x in P k i, f x ∂(μ : Measure X)) - ∫ x in P k i, f x ∂(ν : Measure X)) by
      change (∫ x, f x ∂partitionRecoveryMeasure (P k) (ν : Measure X) (μ : Measure X)) -
        ∫ x, f x ∂(ν : Measure X) = _
      rw [hint_rec, hν_split, Finset.sum_sub_distrib]]
  calc |∑ i : Fin (N k + 1), (((ν : Measure X).real (P k i) / (μ : Measure X).real (P k i)) *
        (∫ x in P k i, f x ∂(μ : Measure X)) - ∫ x in P k i, f x ∂(ν : Measure X))|
      ≤ ∑ i : Fin (N k + 1),
          |((ν : Measure X).real (P k i) / (μ : Measure X).real (P k i)) *
            (∫ x in P k i, f x ∂(μ : Measure X)) - ∫ x in P k i, f x ∂(ν : Measure X)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (N k + 1),
          (if (P k i ∩ K k1).Nonempty then ε / 2 else 2 * M) * (ν : Measure X).real (P k i) :=
        Finset.sum_le_sum fun i _ ↦ hcell_bound i
    _ ≤ (∑ i : Fin (N k + 1), (ε / 2) * (ν : Measure X).real (P k i)) +
          ∑ i ∈ S_out, (2 * M) * (ν : Measure X).real (P k i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ (P k i ∩ K k1).Nonempty)]
        have hA : ∑ i ∈ Finset.univ.filter (fun i ↦ (P k i ∩ K k1).Nonempty),
              (if (P k i ∩ K k1).Nonempty then ε / 2 else 2 * M) * (ν : Measure X).real (P k i) ≤
            ∑ i : Fin (N k + 1), (ε / 2) * (ν : Measure X).real (P k i) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun i ↦ (P k i ∩ K k1).Nonempty) Finset.univ)
            fun i _ _ ↦ mul_nonneg (by positivity) measureReal_nonneg).trans_eq' ?_
          exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        have hB : ∑ i ∈ S_out,
              (if (P k i ∩ K k1).Nonempty then ε / 2 else 2 * M) * (ν : Measure X).real (P k i) =
            ∑ i ∈ S_out, (2 * M) * (ν : Measure X).real (P k i) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        linarith
    _ = ε / 2 + (2 * M) * ∑ i ∈ S_out, (ν : Measure X).real (P k i) := by
        rw [← Finset.mul_sum, hsum_all, mul_one, ← Finset.mul_sum]
    _ < ε / 2 + (2 * M) * (ε / (4 * M)) := by
        have hle : (2 * M) * ∑ i ∈ S_out, (ν : Measure X).real (P k i) <
            (2 * M) * (ε / (4 * M)) :=
          mul_lt_mul_of_pos_left (hsum_out.trans_lt htail_lt) (by positivity)
        linarith
    _ = ε := by field_simp [hM_pos.ne']; ring

/-- **Diagonal partition recovery theorem (Γ-limsup for relative entropy)**: on a separable
pseudometric Borel space, if `μ_n → μ` narrowly in `ProbabilityMeasure X`, `ν` is a probability
measure with `klDiv ν μ ≠ ∞`, and `ν` is tight (`IsTightMeasureSet {(ν : Measure X)}`), then
there exists a recovery sequence `ν_n : ℕ → ProbabilityMeasure X` such that `ν_n → ν` narrowly
and `klDiv (ν_n n) (μ_n n) → klDiv ν μ` as `n → ∞`. -/
theorem exists_diagonal_partitionRecoveryMeasure_tendsto [TopologicalSpace.SeparableSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X}
    (hμs : Tendsto μs atTop (𝓝 μ)) (hfin : klDiv (ν : Measure X) (μ : Measure X) ≠ ∞)
    (hν_tight : IsTightMeasureSet {(ν : Measure X)}) :
    ∃ νs : ℕ → ProbabilityMeasure X,
      Tendsto νs atTop (𝓝 ν) ∧
      Tendsto (fun n ↦ klDiv (νs n : Measure X) (μs n : Measure X)) atTop
        (𝓝 (klDiv (ν : Measure X) (μ : Measure X))) := by
  classical
  have hνμ : (ν : Measure X) ≪ (μ : Measure X) := (klDiv_ne_top_iff.mp hfin).1
  choose K0 hK0_comp hK0_tail using fun k : ℕ ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hν_tight
      (ENNReal.ofReal ((k + 1 : ℝ)⁻¹)) (ENNReal.ofReal_pos.mpr (by positivity))
  let K : ℕ → Set X := fun k ↦ ⋃ j ≤ k, K0 j
  have hK_comp : ∀ k, IsCompact (K k) := fun k ↦
    (Set.finite_le_nat k).isCompact_biUnion fun j _ ↦ hK0_comp j
  have hK_mono : Monotone K := fun a b hab ↦
    iUnion₂_mono' fun j hj ↦ ⟨j, le_trans hj hab, subset_rfl⟩
  have hinv_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hνK : Tendsto (fun k ↦ (ν : Measure X) (K k)ᶜ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinv_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ bot_le)
      fun k ↦ ?_
    have hsub : K0 k ⊆ K k := subset_iUnion₂_of_subset k (le_refl k) subset_rfl
    exact (measure_mono (compl_subset_compl.mpr hsub)).trans (hK0_tail k _ rfl)
  let δ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  obtain ⟨N, P, cov, hPm, hPd, hPu, hPnull, -, hKcov, hdiam, hbdd⟩ :=
    exists_monotone_null_frontier_partition_seq (μ : Measure X) (ν : Measure X) K hK_comp δ hδ_pos
  have hd_lim : Tendsto (fun k ↦ 2 * δ k) atTop (𝓝 0) := by
    simpa [δ] using (tendsto_const_nhds (x := (2 : ℝ))).mul hinv_zero
  let hm : ∀ k, MeasurableSpace.generateFrom (Set.range (P k)) ≤ ‹MeasurableSpace X› := fun k ↦
    MeasurableSpace.generateFrom_le fun _ ⟨i, hi⟩ ↦ hi ▸ hPm k i
  let lp := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  let ρ_lim : ℕ → ProbabilityMeasure X := fun k ↦
    ⟨partitionRecoveryMeasure (P k) (ν : Measure X) (μ : Measure X),
      isProbabilityMeasure_partitionRecoveryMeasure (P k) (hPm k) (hPd k) (hPu k) _ _
        fun i hi ↦ hνμ hi⟩
  have hρ_lim_t : Tendsto ρ_lim atTop (𝓝 ν) :=
    tendsto_partitionRecoveryMeasure_of_compact_exhaustion ν μ hνμ hPm hPd hPu hK_comp hK_mono
      hνK hKcov hdiam hbdd hd_lim
  let ρ_kn : ℕ → ℕ → ProbabilityMeasure X := fun k n ↦
    if h : ∀ i, (μs n : Measure X) (P k i) = 0 → (ν : Measure X) (P k i) = 0 then
      (⟨partitionRecoveryMeasure (P k) (ν : Measure X) (μs n : Measure X),
        isProbabilityMeasure_partitionRecoveryMeasure (P k) (hPm k) (hPd k) (hPu k) _ _ h⟩ :
        ProbabilityMeasure X)
    else μs n
  have hρ_kn_ev : ∀ k : ℕ, ∀ᶠ n in atTop,
      (ρ_kn k n : Measure X) =
        partitionRecoveryMeasure (P k) (ν : Measure X) (μs n : Measure X) := fun k ↦ by
    have hcell_lim : ∀ i, Tendsto (fun n ↦ (μs n : Measure X) (P k i)) atTop
        (𝓝 ((μ : Measure X) (P k i))) := fun i ↦
      ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμs (hPnull k i).1
    have h_ev : ∀ᶠ n in atTop,
        ∀ i, (μs n : Measure X) (P k i) = 0 → (ν : Measure X) (P k i) = 0 :=
      eventually_all.mpr fun i ↦ by
        by_cases hμi : (μ : Measure X) (P k i) = 0
        · exact Eventually.of_forall fun _ _ ↦ hνμ hμi
        · filter_upwards [(hcell_lim i).eventually_ne hμi] with n hn h0 using (hn h0).elim
    filter_upwards [h_ev] with n hn
    exact congrArg ProbabilityMeasure.toMeasure (dite_eq_left hn)
  have hρ_kn_weak : ∀ k : ℕ, Tendsto (fun n ↦ ρ_kn k n) atTop (𝓝 (ρ_lim k)) := fun k ↦ by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    refine (tendsto_partitionRecoveryMeasure_of_tendsto (P k) (hPm k) (hPd k) (hPu k) hμs
      (fun i ↦ (hPnull k i).1) (fun i hi ↦ hνμ hi) f).congr' ?_
    filter_upwards [hρ_kn_ev k] with n hn
    rw [hn]
  have hρ_kn_kl : ∀ k : ℕ,
      Tendsto (fun n ↦ klDiv (ρ_kn k n : Measure X) (μs n : Measure X)) atTop
        (𝓝 (klDiv ((ν : Measure X).trim (hm k)) ((μ : Measure X).trim (hm k)))) := fun k ↦ by
    refine (tendsto_klDiv_partitionRecoveryMeasure_of_tendsto (P k) (hPm k) (hPd k) (hPu k)
      (hm k) hμs (fun i ↦ (hPnull k i).1) (fun i hi ↦ hνμ hi)).congr' ?_
    filter_upwards [hρ_kn_ev k] with n hn
    rw [hn]
  have h_exists_M : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M,
      dist (lp (ρ_kn k n)) (lp (ρ_lim k)) < ((k + 1 : ℝ)⁻¹) ∧
      klDiv (ρ_kn k n : Measure X) (μs n : Measure X) ≤
        klDiv (ν : Measure X) (μ : Measure X) + ENNReal.ofReal ((k + 1 : ℝ)⁻¹) := fun k ↦ by
    have h1 : ∀ᶠ n in atTop, dist (lp (ρ_kn k n)) (lp (ρ_lim k)) < ((k + 1 : ℝ)⁻¹) :=
      ((lp.continuous.continuousAt.tendsto.comp (hρ_kn_weak k)).eventually
        (Metric.ball_mem_nhds _ (by positivity)))
    have hlt : klDiv ((ν : Measure X).trim (hm k)) ((μ : Measure X).trim (hm k)) <
        klDiv (ν : Measure X) (μ : Measure X) + ENNReal.ofReal ((k + 1 : ℝ)⁻¹) :=
      (klDiv_trim_le (ν : Measure X) (μ : Measure X) (hm k)).trans_lt
        (ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    have h2 : ∀ᶠ n in atTop,
        klDiv (ρ_kn k n : Measure X) (μs n : Measure X) ≤
          klDiv (ν : Measure X) (μ : Measure X) + ENNReal.ofReal ((k + 1 : ℝ)⁻¹) :=
      ((hρ_kn_kl k).eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
    exact (h1.and h2).exists_forall_of_atTop
  choose M0 hM0 using h_exists_M
  let M : ℕ → ℕ := Nat.rec (M0 0) fun k m ↦ max (m + 1) (M0 (k + 1))
  have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_ge : ∀ k, M0 k ≤ M k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hM_gt : ∀ n : ℕ, ∃ k, n < M (k + 1) := fun n ↦
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hM_mono.id_le (n + 1))⟩
  let idx : ℕ → ℕ := fun n ↦ Nat.find (hM_gt n)
  have hidx_le : ∀ n, M 0 ≤ n → M (idx n) ≤ n := fun n hn ↦ by
    dsimp only [idx]
    generalize hm_def : Nat.find (hM_gt n) = k
    cases k with
    | zero => exact hn
    | succ j =>
      have hnot : ¬ (n < M (j + 1)) := Nat.find_min (hM_gt n) (hm_def ▸ Nat.lt_succ_self j)
      exact not_lt.mp hnot
  have hidx_ge : ∀ k n, M k ≤ n → k ≤ idx n := fun k n hkn ↦ by
    dsimp only [idx]
    have hlt : n < M (Nat.find (hM_gt n) + 1) := Nat.find_spec (hM_gt n)
    have hlt' : M k < M (Nat.find (hM_gt n) + 1) := lt_of_le_of_lt hkn hlt
    exact Nat.lt_succ_iff.mp (hM_mono.lt_iff_lt.mp hlt')
  let νs : ℕ → ProbabilityMeasure X := fun n ↦ ρ_kn (idx n) n
  have hνs_weak : Tendsto νs atTop (𝓝 ν) := by
    have hlp_lim : Tendsto (fun n ↦ lp (νs n)) atTop (𝓝 (lp ν)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hρ_lp : Tendsto (fun k ↦ lp (ρ_lim k)) atTop (𝓝 (lp ν)) :=
        lp.continuous.continuousAt.tendsto.comp hρ_lim_t
      obtain ⟨k1, hk1⟩ := Metric.tendsto_atTop.mp hρ_lp (ε / 2) (half_pos hε)
      obtain ⟨k2, hk2⟩ := Metric.tendsto_atTop.mp hinv_zero (ε / 2) (half_pos hε)
      let k0 := max k1 k2
      refine ⟨M k0, fun n hn ↦ ?_⟩
      have hkn : k0 ≤ idx n := hidx_ge k0 n hn
      have hM0_le : M 0 ≤ n := (hM_mono.monotone (Nat.zero_le k0)).trans hn
      have hM_idx : M0 (idx n) ≤ n := (hM_ge (idx n)).trans (hidx_le n hM0_le)
      have h1 : dist (lp (νs n)) (lp (ρ_lim (idx n))) < ((idx n + 1 : ℝ)⁻¹) :=
        (hM0 (idx n) n hM_idx).1
      have h2 : ((idx n + 1 : ℝ)⁻¹) < ε / 2 := by
        have hk2' := hk2 (idx n) ((le_max_right _ _).trans hkn)
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk2'
        exact hk2'
      have h3 : dist (lp (ρ_lim (idx n))) (lp ν) < ε / 2 :=
        hk1 (idx n) ((le_max_left _ _).trans hkn)
      calc dist (lp (νs n)) (lp ν)
          ≤ dist (lp (νs n)) (lp (ρ_lim (idx n))) + dist (lp (ρ_lim (idx n))) (lp ν) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (h1.trans h2) h3
        _ = ε := add_halves ε
    have hcomp := lp.symm.continuous.continuousAt.tendsto.comp hlp_lim
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using hcomp
  refine ⟨νs, hνs_weak, tendsto_of_le_liminf_of_limsup_le ?_ ?_⟩
  · have hlsc := TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (α := X)
    exact (hlsc.le_liminf (ν, μ)).trans (hνs_weak.prodMk_nhds hμs).liminf_le_liminf_comp
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨k0, hk0⟩ :=
      (hinv_zero.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hε))).exists_forall_of_atTop
    have hev : ∀ᶠ n in atTop, klDiv (νs n : Measure X) (μs n : Measure X) ≤
        klDiv (ν : Measure X) (μ : Measure X) + ε := by
      refine Filter.eventually_atTop.mpr ⟨M k0, fun n hn ↦ ?_⟩
      have hkn : k0 ≤ idx n := hidx_ge k0 n hn
      have hM0_le : M 0 ≤ n := (hM_mono.monotone (Nat.zero_le k0)).trans hn
      have hM_idx : M0 (idx n) ≤ n := (hM_ge (idx n)).trans (hidx_le n hM0_le)
      refine (hM0 (idx n) n hM_idx).2.trans (add_le_add_right ?_ _)
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hk0 (idx n) hkn).le
    exact limsup_le_of_le (by isBoundedDefault) hev

end RecoveryConvergence

end InformationTheory

