module

public import PaperLib.Dynamics.Topological.MeasureExpansive.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Probability.ProductMeasure

/-!
# Lévy–Prokhorov Approximation and Generic Measure-Expansivity

This module develops Prokhorov's one-sided distance (`PaperLib.Dynamics.prokhorovOneSidedDist`)
and its symmetry and exact coincidence with the Lévy–Prokhorov distance
(`MeasureTheory.levyProkhorovDist`) on probability measures, proves the Lévy–Prokhorov and weak*
density of finitely supported probability measures
(`PaperLib.Dynamics.IsFinitelySupportedProbMeasure`) on separable pseudometric spaces, establishes
the Lee–Morales–Shin $G_\delta$ theorem for the fixed-scale expansive probability locus
(`PaperLib.Dynamics.expansiveProbLocusWith`) on compact pseudometric spaces, and proves
dense-$G_\delta$ generic measure-expansivity (`PaperLib.Dynamics.IsDenselyMeasureExpansive`)
whenever a self-homeomorphism admits a finite expansive measure of full topological support. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Dynamics.prokhorovOneSidedDist`: Prokhorov's one-sided infimum formula over open
  `δ`-thickenings.
- `PaperLib.Dynamics.IsFinitelySupportedProbMeasure`: finitely supported Borel probability
  measures.
- `PaperLib.Dynamics.expansiveProbLocusWith`, `PaperLib.Dynamics.expansiveProbLocus`,
  `PaperLib.Dynamics.IsDenselyMeasureExpansive`: fixed-scale and total expansive probability loci
  in `MeasureTheory.ProbabilityMeasure X` and densely measure-expansive homeomorphisms.

## Main results

- `PaperLib.Dynamics.forall_le_thickening_add_iff`,
  `PaperLib.Dynamics.prokhorovOneSidedDist_eq_levyProkhorovDist`,
  `PaperLib.Dynamics.prokhorovOneSidedDist_symm`,
  `PaperLib.Dynamics.prokhorovOneSidedDist_self`,
  `PaperLib.Dynamics.prokhorovOneSidedDist_triangle`,
  `PaperLib.Dynamics.prokhorovOneSidedDist_mem_Icc`,
  `PaperLib.Dynamics.prokhorovOneSidedDist_eq_dist_levyProkhorov`,
  `PaperLib.Dynamics.tendsto_probabilityMeasure_iff_prokhorovOneSidedDist_tendsto_zero`,
  `PaperLib.Dynamics.dense_iff_forall_exists_prokhorovOneSidedDist_lt`: complement-duality
  symmetry of the one-sided thickening bound on probability measures, coincidence with
  `MeasureTheory.levyProkhorovDist`, `[0, 1]` range bounds, and weak* metrization bridges on
  separable pseudometric spaces via `MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph`.
- `PaperLib.Dynamics.exists_finitelySupported_levyProkhorovDist_lt`,
  `PaperLib.Dynamics.dense_setOf_isFinitelySupportedProbMeasure`: Lévy–Prokhorov and weak* density
  of finitely supported probability measures on separable pseudometric spaces.
- `PaperLib.Dynamics.expansiveProbLocusWith_subset_expansiveProbLocus`,
  `PaperLib.Dynamics.expansiveProbLocus_eq_iUnion_nat`,
  `PaperLib.Dynamics.isOpen_setOf_probMeasure_lt_of_isClosed`,
  `PaperLib.Dynamics.isGDelta_expansiveProbLocusWith`: countable-scale exhaustion, weak* openness
  of strict closed-set mass sublevel sets, and the Lee–Morales–Shin $G_\delta$ theorem on compact
  pseudometric spaces.
- `PaperLib.Dynamics.dense_expansiveProbLocusWith_of_support_eq_univ`,
  `PaperLib.Dynamics.isDenselyMeasureExpansive_of_support_eq_univ`,
  `PaperLib.Dynamics.exists_dense_isGDelta_subset_expansiveProbLocus_of_support_eq_univ`:
  conditional-measure smoothing from a full-support finite expansive measure to dense-$G_\delta$
  probability-measure expansivity.
- `PaperLib.Dynamics.isDenselyMeasureExpansive_twoSidedShift`,
  `PaperLib.Dynamics.isDenselyMeasureExpansive_twoSidedShift_bool`,
  `PaperLib.Dynamics.not_isMeasureExpansive_refl_of_ne_zero`,
  `PaperLib.Dynamics.expansiveProbLocus_refl_eq_empty`,
  `PaperLib.Dynamics.not_isDenselyMeasureExpansive_refl_of_nonempty`,
  `PaperLib.Dynamics.not_isDenselyMeasureExpansive_refl_unitInterval`: positive witness on bilateral
  symbolic shifts and negative witnesses for the identity homeomorphism on compact spaces and
  `unitInterval`.

## References

- Patrick Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, Inc.,
  New York, 1999, `doi:10.1002/9780470316962`.
- Yuri V. Prokhorov, *Convergence of random processes and limit theorems in probability theory*,
  Theory Probab. Appl. **1** (1956), 157–214, `doi:10.1137/1101016`.
- Alfonso Artigue and Dante Carrasco-Olivera, *A note on measure-expansive diffeomorphisms*,
  J. Math. Anal. Appl. **428** (2015), 713–716, `doi:10.1016/j.jmaa.2015.02.052`.
- Kazuhiro Sakai, Naoya Sumi, and Kenichiro Yamamoto, *Measure-expansive diffeomorphisms*,
  J. Math. Anal. Appl. **414** (2014), 546–552, `doi:10.1016/j.jmaa.2014.01.023`.
- Keonhee Lee, Carlos Arnoldo Morales, and B. Shin, *On the set of expansive measures*,
  Commun. Contemp. Math. **20** (2018), no. 7, 1750086.
* Gabriel Lacerda, *Typical expansive measures for infinite-dimensional maps*, arXiv:2610.09482
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology TopologicalSpace MeasureTheory
open _root_.Dynamics
open scoped NNReal ENNReal

namespace PaperLib.Dynamics

/-! ## Section 1: One-Sided Prokhorov Distance and Lévy–Prokhorov Equivalence -/

section ProkhorovOneSidedDist

/-- Prokhorov's one-sided distance `π₁(μ, ν)` between measures `μ, ν` on a pseudo-emetric
measurable space `X`, defined as the infimum over `δ > 0` such that
`μ A ≤ ν (Metric.thickening δ A) + ENNReal.ofReal δ` for every measurable set `A ⊆ X`.

On probability measures (`[IsProbabilityMeasure μ] [IsProbabilityMeasure ν]`), the set of
admissible radii `δ > 0` is nonempty (containing `1`) and bounded below by `0`, and
`prokhorovOneSidedDist μ ν` coincides with `MeasureTheory.levyProkhorovDist μ ν`. -/
@[expose] noncomputable def prokhorovOneSidedDist {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  sInf {δ : ℝ | 0 < δ ∧
    ∀ A : Set X, MeasurableSet A → μ A ≤ ν (Metric.thickening δ A) + ENNReal.ofReal δ}

/-- Definitional unfolding of `PaperLib.Dynamics.prokhorovOneSidedDist`. -/
lemma prokhorovOneSidedDist_def {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) :
    prokhorovOneSidedDist μ ν = sInf {δ : ℝ | 0 < δ ∧
      ∀ A : Set X, MeasurableSet A → μ A ≤ ν (Metric.thickening δ A) + ENNReal.ofReal δ} := rfl

private lemma bddBelow_prokhorovOneSidedSet {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) :
    BddBelow {δ : ℝ | 0 < δ ∧
      ∀ A : Set X, MeasurableSet A → μ A ≤ ν (Metric.thickening δ A) + ENNReal.ofReal δ} :=
  ⟨0, fun _ hδ ↦ hδ.1.le⟩

private lemma nonempty_prokhorovOneSidedSet {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] :
    {δ : ℝ | 0 < δ ∧
      ∀ A : Set X, MeasurableSet A → μ A ≤ ν (Metric.thickening δ A) + ENNReal.ofReal δ}.Nonempty :=
  ⟨1, zero_lt_one, fun A _ ↦ by
    rw [ENNReal.ofReal_one]
    exact prob_le_one.trans le_add_self⟩

/-- Prokhorov's one-sided distance from any probability measure `μ` to itself is `0`. -/
@[simp]
theorem prokhorovOneSidedDist_self {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    prokhorovOneSidedDist μ μ = 0 := by
  rw [prokhorovOneSidedDist_def]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf (nonempty_prokhorovOneSidedSet μ μ) fun _ hδ ↦ hδ.1.le)
  rw [zero_add]
  refine csInf_le (bddBelow_prokhorovOneSidedSet μ μ) ⟨hε, fun A _ ↦ ?_⟩
  exact (measure_mono (Metric.self_subset_thickening hε A)).trans le_self_add

private lemma forall_le_thickening_add_imp {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ}
    (h : ∀ A : Set X, MeasurableSet A → μ A ≤ ν (Metric.thickening η A) + ENNReal.ofReal η) :
    ∀ B : Set X, MeasurableSet B → ν B ≤ μ (Metric.thickening η B) + ENNReal.ofReal η := by
  intro B _
  have hsub : B ⊆ (Metric.thickening η (Metric.thickening η B)ᶜ)ᶜ :=
    Metric.subset_compl_thickening_compl_thickening_self η B
  refine (measure_mono hsub).trans ?_
  rw [prob_compl_eq_one_sub Metric.isOpen_thickening.measurableSet]
  have hcompl_meas : MeasurableSet (Metric.thickening η B)ᶜ :=
    Metric.isOpen_thickening.isClosed_compl.measurableSet
  have hA := h (Metric.thickening η B)ᶜ hcompl_meas
  rw [prob_compl_eq_one_sub Metric.isOpen_thickening.measurableSet] at hA
  have hsum := add_le_add (c := μ (Metric.thickening η B)) hA le_rfl
  rw [tsub_add_cancel_of_le prob_le_one, add_assoc] at hsum
  refine (tsub_le_tsub_right hsum _).trans ?_
  rw [ENNReal.add_sub_cancel_left (measure_ne_top ν _), add_comm (ENNReal.ofReal η)]

/-- **Complement-duality symmetry of the one-sided Prokhorov bound**: on a pseudo-emetric space
with an opens-measurable σ-algebra, two probability measures `μ, ν` satisfy
`μ A ≤ ν (Metric.thickening η A) + ENNReal.ofReal η` for all measurable `A` if and only if they
satisfy the reversed bound `ν B ≤ μ (Metric.thickening η B) + ENNReal.ofReal η` for all measurable
`B` (for `η > 0`, `ENNReal.ofReal η` is the coercion of `η`; for `η ≤ 0`, both sides are false). -/
theorem forall_le_thickening_add_iff {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} :
    (∀ A : Set X, MeasurableSet A → μ A ≤ ν (Metric.thickening η A) + ENNReal.ofReal η) ↔
      (∀ B : Set X, MeasurableSet B → ν B ≤ μ (Metric.thickening η B) + ENNReal.ofReal η) :=
  ⟨forall_le_thickening_add_imp μ ν, forall_le_thickening_add_imp ν μ⟩

/-- On probability measures over an opens-measurable pseudo-emetric space, Prokhorov's one-sided
distance `PaperLib.Dynamics.prokhorovOneSidedDist` coincides with Mathlib's symmetric
Lévy–Prokhorov distance `MeasureTheory.levyProkhorovDist`. -/
theorem prokhorovOneSidedDist_eq_levyProkhorovDist {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    prokhorovOneSidedDist μ ν = levyProkhorovDist μ ν := by
  rw [prokhorovOneSidedDist_def]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf (nonempty_prokhorovOneSidedSet μ ν) fun δ hδ ↦ ?_)
  · refine csInf_le (bddBelow_prokhorovOneSidedSet μ ν) ⟨?_, fun A hA ↦ ?_⟩
    · exact add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
    · have hnn : 0 ≤ levyProkhorovDist μ ν + ε :=
        add_nonneg ENNReal.toReal_nonneg hε.le
      have hpos : 0 < levyProkhorovDist μ ν + ε :=
        add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
      have hlt : levyProkhorovEDist μ ν < ENNReal.ofReal (levyProkhorovDist μ ν + ε) := by
        rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top μ ν)]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (lt_add_of_pos_right _ hε)
      have hmeas := left_measure_le_of_levyProkhorovEDist_lt hlt hA
      rwa [ENNReal.toReal_ofReal hnn] at hmeas
  · refine levyProkhorovDist_le_of_forall_le μ ν hδ.1.le fun ε B hδε hB ↦ ?_
    exact (hδ.2 B hB).trans (add_le_add
      (measure_mono (Metric.thickening_mono hδε.le B)) (ENNReal.ofReal_le_ofReal hδε.le))

/-- Symmetry of `PaperLib.Dynamics.prokhorovOneSidedDist` on probability measures. -/
theorem prokhorovOneSidedDist_symm {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    prokhorovOneSidedDist μ ν = prokhorovOneSidedDist ν μ := by
  rw [prokhorovOneSidedDist_eq_levyProkhorovDist, prokhorovOneSidedDist_eq_levyProkhorovDist,
    levyProkhorovDist_comm]

/-- Triangle inequality for `PaperLib.Dynamics.prokhorovOneSidedDist` on probability measures. -/
theorem prokhorovOneSidedDist_triangle {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ ν κ : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] :
    prokhorovOneSidedDist μ κ ≤ prokhorovOneSidedDist μ ν + prokhorovOneSidedDist ν κ := by
  rw [prokhorovOneSidedDist_eq_levyProkhorovDist, prokhorovOneSidedDist_eq_levyProkhorovDist,
    prokhorovOneSidedDist_eq_levyProkhorovDist]
  exact levyProkhorovDist_triangle μ ν κ

/-- On probability measures, `PaperLib.Dynamics.prokhorovOneSidedDist μ ν` lies in `[0, 1]`. -/
theorem prokhorovOneSidedDist_mem_Icc {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    prokhorovOneSidedDist μ ν ∈ Set.Icc (0 : ℝ) 1 := by
  rw [prokhorovOneSidedDist_eq_levyProkhorovDist]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hle : levyProkhorovEDist μ ν ≤ 1 := by
    simpa [measure_univ] using levyProkhorovEDist_le_max_measure_univ μ ν
  rw [levyProkhorovDist]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

/-- Bridge between `PaperLib.Dynamics.prokhorovOneSidedDist` on coerced probability measures and
the metric distance on `MeasureTheory.LevyProkhorov (MeasureTheory.ProbabilityMeasure X)`. -/
theorem prokhorovOneSidedDist_eq_dist_levyProkhorov {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ ν : ProbabilityMeasure X) :
    prokhorovOneSidedDist (μ : Measure X) (ν : Measure X) =
      dist (LevyProkhorov.ofMeasure μ) (LevyProkhorov.ofMeasure ν) := by
  rw [prokhorovOneSidedDist_eq_levyProkhorovDist, LevyProkhorov.dist_probabilityMeasure_def]

/-- **Weak* metrization via Prokhorov's one-sided distance (filter convergence form)**: on a
separable pseudometric space with an opens-measurable σ-algebra, a family of probability measures
converges in the weak* topology to `μ` if and only if its one-sided Prokhorov distance to `μ`
converges to `0`. -/
theorem tendsto_probabilityMeasure_iff_prokhorovOneSidedDist_tendsto_zero {X ι : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto μs l (𝓝 μ) ↔
      Tendsto (fun i ↦ prokhorovOneSidedDist (μs i : Measure X) (μ : Measure X)) l (𝓝 0) := by
  rw [(LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)).isInducing.tendsto_nhds_iff,
    tendsto_iff_dist_tendsto_zero]
  have heq : (fun i ↦ dist (LevyProkhorov.ofMeasure (μs i)) (LevyProkhorov.ofMeasure μ)) =
      fun i ↦ prokhorovOneSidedDist (μs i : Measure X) (μ : Measure X) :=
    funext fun i ↦ (prokhorovOneSidedDist_eq_dist_levyProkhorov (μs i) μ).symm
  exact heq ▸ Iff.rfl

/-- **Weak* metrization via Lévy–Prokhorov distance (density form)**: on a separable pseudometric
space with an opens-measurable σ-algebra, a set `S` of probability measures is weak*-dense if and
only if every probability measure can be approximated within any `ε > 0` in
`PaperLib.Dynamics.prokhorovOneSidedDist` by an element of `S`. -/
theorem dense_iff_forall_exists_prokhorovOneSidedDist_lt {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {S : Set (ProbabilityMeasure X)} :
    Dense S ↔ ∀ (μ : ProbabilityMeasure X), ∀ ε > 0,
      ∃ ν ∈ S, prokhorovOneSidedDist (μ : Measure X) (ν : Measure X) < ε := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  rw [e.isInducing.dense_iff]
  refine forall_congr' fun μ ↦ ?_
  rw [Metric.mem_closure_iff]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ ?_
  simp only [Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun ν ↦ and_congr_right fun _ ↦
    (prokhorovOneSidedDist_eq_dist_levyProkhorov μ ν).symm ▸ Iff.rfl

private lemma dense_iff_forall_exists_levyProkhorovDist_lt {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {S : Set (ProbabilityMeasure X)} :
    Dense S ↔ ∀ (μ : ProbabilityMeasure X), ∀ ε > 0,
      ∃ ν ∈ S, levyProkhorovDist (μ : Measure X) (ν : Measure X) < ε := by
  rw [dense_iff_forall_exists_prokhorovOneSidedDist_lt]
  simp_rw [prokhorovOneSidedDist_eq_levyProkhorovDist]

end ProkhorovOneSidedDist

/-! ## Section 2: Density of Finitely Supported Probability Measures -/

section FinitelySupportedProbMeasure

/-- A probability measure `β : MeasureTheory.ProbabilityMeasure X` is finitely supported if it is a
strictly positive finite convex combination of Dirac probability measures:
`(β : Measure X) = ∑ i : Fin N, (t i : ℝ≥0∞) • Measure.dirac (x i)` for some `N > 0`, points
`x : Fin N → X`, and strictly positive weights `t : Fin N → ℝ≥0` summing to `1`. -/
@[expose] def IsFinitelySupportedProbMeasure {X : Type*} [MeasurableSpace X]
    (β : ProbabilityMeasure X) : Prop :=
  ∃ (N : ℕ) (x : Fin N → X) (t : Fin N → ℝ≥0),
    0 < N ∧ (∀ i, 0 < t i) ∧ ∑ i, t i = 1 ∧
      (β : Measure X) = ∑ i, (t i : ℝ≥0∞) • Measure.dirac (x i)

/-- Definitional unfolding of `PaperLib.Dynamics.IsFinitelySupportedProbMeasure`. -/
lemma isFinitelySupportedProbMeasure_def {X : Type*} [MeasurableSpace X]
    (β : ProbabilityMeasure X) :
    IsFinitelySupportedProbMeasure β =
      ∃ (N : ℕ) (x : Fin N → X) (t : Fin N → ℝ≥0),
        0 < N ∧ (∀ i, 0 < t i) ∧ ∑ i, t i = 1 ∧
          (β : Measure X) = ∑ i, (t i : ℝ≥0∞) • Measure.dirac (x i) := rfl

@[grind =]
lemma isFinitelySupportedProbMeasure_iff {X : Type*} [MeasurableSpace X]
    {β : ProbabilityMeasure X} :
    IsFinitelySupportedProbMeasure β ↔
      ∃ (N : ℕ) (x : Fin N → X) (t : Fin N → ℝ≥0),
        0 < N ∧ (∀ i, 0 < t i) ∧ ∑ i, t i = 1 ∧
          (β : Measure X) = ∑ i, (t i : ℝ≥0∞) • Measure.dirac (x i) := Iff.rfl

/-- **Lévy–Prokhorov density of finitely supported probability measures**: on any separable
pseudometric space with an opens-measurable σ-algebra, every probability measure `lam` can be
approximated within any `ε > 0` in `MeasureTheory.levyProkhorovDist` by a finitely supported
probability measure `β`. -/
theorem exists_finitelySupported_levyProkhorovDist_lt {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (lam : ProbabilityMeasure X) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ProbabilityMeasure X, IsFinitelySupportedProbMeasure β ∧
      levyProkhorovDist (lam : Measure X) (β : Measure X) < ε := by
  classical
  let δ₀ : ℝ := min (ε / 2) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hε) (by norm_num)
  have hδ₀_lt_ε : δ₀ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ₀_le_half : δ₀ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨E, hE_meas, hE_bdd, hE_diam, hE_cov, hE_disj⟩ :=
    SeparableSpace.exists_measurable_partition_diam_le X hδ₀_pos
  obtain ⟨M, hM_tail⟩ : ∃ M : ℕ,
      (lam : Measure X) (⋃ k ∈ Finset.range M, E k)ᶜ < ENNReal.ofReal δ₀ := by
    have hexh := @tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint X _ (lam : Measure X) _
      E (fun k ↦ (hE_meas k).nullMeasurableSet) hE_disj
    simp only [tendsto_atTop_nhds, Function.comp_apply] at hexh
    obtain ⟨M, hM⟩ := hexh (Set.Iio (ENNReal.ofReal δ₀)) (ENNReal.ofReal_pos.mpr hδ₀_pos)
      isOpen_Iio
    refine ⟨M, ?_⟩
    have hcompl : (⋃ k, ⋃ (_ : M ≤ k), E k) = (⋃ k ∈ Finset.range M, E k)ᶜ := by
      have h1 := (biUnion_compl_eq_of_pairwise_disjoint_of_iUnion_eq_univ hE_cov hE_disj
        (Set.Iio M)).symm
      simpa only [Finset.mem_range, Set.mem_Iio, Set.compl_Iio, Set.mem_Ici] using h1
    simpa only [Set.mem_Iio, ← hcompl, gt_iff_lt] using hM M le_rfl
  let U : Set X := ⋃ k ∈ Finset.range M, E k
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion _ fun k _ ↦ hE_meas k
  have hU_pos : 0 < (lam : Measure X) U := by
    by_contra! hU0
    have hU_eq : (lam : Measure X) U = 0 := nonpos_iff_eq_zero.mp hU0
    have huniv : (lam : Measure X) Set.univ = (lam : Measure X) U + (lam : Measure X) Uᶜ := by
      rw [← Set.union_compl_self U, measure_union disjoint_compl_right hU_meas.compl]
    rw [measure_univ, hU_eq, zero_add] at huniv
    have hlt1 : ENNReal.ofReal δ₀ < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
    exact (huniv ▸ hM_tail).not_ge hlt1.le
  let S : Finset ℕ := (Finset.range M).filter (fun k ↦ 0 < lam (E k))
  have hU_sum : (lam : Measure X) U = ∑ k ∈ S, (lam : Measure X) (E k) := by
    rw [measure_biUnion_finset (fun k _ j _ hkj ↦ hE_disj hkj) (fun k _ ↦ hE_meas k)]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkS ↦ ?_).symm
    simp only [Finset.mem_filter, hk, true_and, not_lt, nonpos_iff_eq_zero] at hkS
    exact (ProbabilityMeasure.null_iff_toMeasure_null lam (E k)).mp hkS
  have hS_ne : S.Nonempty := by
    by_contra hS_emp
    rw [Finset.not_nonempty_iff_eq_empty.mp hS_emp, Finset.sum_empty] at hU_sum
    exact hU_pos.ne' hU_sum
  let N : ℕ := S.card
  have hN : 0 < N := Finset.card_pos.mpr hS_ne
  let e : Fin N ≃ S := S.equivFin.symm
  have hE_ne : ∀ i : Fin N, (E (e i).val).Nonempty := fun i ↦ by
    have hi : 0 < lam (E (e i).val) := (Finset.mem_filter.mp (e i).property).2
    have hi' : (lam : Measure X) (E (e i).val) ≠ 0 := by
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact ENNReal.coe_ne_zero.mpr hi.ne'
    exact nonempty_of_measure_ne_zero hi'
  let x : Fin N → X := fun i ↦ (hE_ne i).some
  have hx_mem : ∀ i : Fin N, x i ∈ E (e i).val := fun i ↦ (hE_ne i).some_mem
  let i₀ : Fin N := ⟨0, hN⟩
  let t : Fin N → ℝ≥0 := fun i ↦ lam (E (e i).val) + if i = i₀ then lam Uᶜ else 0
  have ht_pos : ∀ i : Fin N, 0 < t i := fun i ↦
    add_pos_of_pos_of_nonneg (Finset.mem_filter.mp (e i).property).2 bot_le
  have ht_sum_enn : ∑ i : Fin N, (t i : ℝ≥0∞) = 1 := by
    simp only [t, ENNReal.coe_add, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin N, (lam (E (e i).val) : ℝ≥0∞) = (lam : Measure X) U := by
      simp_rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      rw [hU_sum, ← Finset.sum_coe_sort S]
      exact Equiv.sum_comp e fun k : S ↦ (lam : Measure X) (E k.val)
    have h2 : (∑ i : Fin N, ((if i = i₀ then lam Uᶜ else 0 : ℝ≥0) : ℝ≥0∞)) =
        (lam : Measure X) Uᶜ := by
      have hite : ∀ i : Fin N,
          ((if i = i₀ then lam Uᶜ else 0 : ℝ≥0) : ℝ≥0∞) =
            if i = i₀ then (lam : Measure X) Uᶜ else 0 := fun i ↦ by
        split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, h2, ← measure_union disjoint_compl_right hU_meas.compl, Set.union_compl_self,
      measure_univ]
  have ht_sum : ∑ i : Fin N, t i = 1 := by
    rw [← ENNReal.coe_inj]
    push_cast
    exact ht_sum_enn
  let β_meas : Measure X := ∑ i : Fin N, (t i : ℝ≥0∞) • Measure.dirac (x i)
  have hβ_prob : IsProbabilityMeasure β_meas := ⟨by
    simp [β_meas, sum_apply, smul_apply, ht_sum_enn]⟩
  let β : ProbabilityMeasure X := ⟨β_meas, hβ_prob⟩
  refine ⟨β, ⟨N, x, t, hN, ht_pos, ht_sum, rfl⟩, lt_of_le_of_lt ?_ hδ₀_lt_ε⟩
  refine levyProkhorovDist_le_of_forall_le (lam : Measure X) (β : Measure X) hδ₀_pos.le
    fun ε' A hε' hA ↦ ?_
  have hA_sub : A ⊆ (A ∩ U) ∪ Uᶜ := fun w hw ↦ by
    by_cases hwU : w ∈ U
    · exact Or.inl ⟨hw, hwU⟩
    · exact Or.inr hwU
  have hAU_eq : (lam : Measure X) (A ∩ U) = ∑ i : Fin N, (lam : Measure X) (A ∩ E (e i).val) := by
    have hAU_union : A ∩ U = ⋃ k ∈ Finset.range M, (A ∩ E k) := by
      simp only [U, Set.inter_iUnion]
    rw [hAU_union, measure_biUnion_finset
      (fun k _ j _ hkj ↦ (hE_disj hkj).mono Set.inter_subset_right Set.inter_subset_right)
      (fun k _ ↦ hA.inter (hE_meas k))]
    have hfilt : ∑ k ∈ Finset.range M, (lam : Measure X) (A ∩ E k) =
        ∑ k ∈ S, (lam : Measure X) (A ∩ E k) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkS ↦ ?_).symm
      simp only [Finset.mem_filter, hk, true_and, not_lt, nonpos_iff_eq_zero] at hkS
      exact measure_mono_null Set.inter_subset_right
        ((ProbabilityMeasure.null_iff_toMeasure_null lam (E k)).mp hkS)
    rw [hfilt, ← Finset.sum_coe_sort S]
    exact (Equiv.sum_comp e fun k : S ↦ (lam : Measure X) (A ∩ E k.val)).symm
  have hterm : ∀ i : Fin N, (lam : Measure X) (A ∩ E (e i).val) ≤
      (t i : ℝ≥0∞) * Measure.dirac (x i) (Metric.thickening ε' A) := fun i ↦ by
    rcases (A ∩ E (e i).val).eq_empty_or_nonempty with hemp | ⟨w, hwA, hwE⟩
    · simp [hemp]
    · have hdist : dist (x i) w < ε' :=
        lt_of_le_of_lt ((Metric.dist_le_diam_of_mem (hE_bdd _) (hx_mem i) hwE).trans
          (hE_diam _)) hε'
      have hx_th : x i ∈ Metric.thickening ε' A :=
        Metric.mem_thickening_iff.mpr ⟨w, hwA, hdist⟩
      rw [Measure.dirac_apply' (x i) Metric.isOpen_thickening.measurableSet,
        Set.indicator_of_mem hx_th, Pi.one_apply, mul_one]
      have hle1 : (lam : Measure X) (A ∩ E (e i).val) ≤ (lam : Measure X) (E (e i).val) :=
        measure_mono Set.inter_subset_right
      have hle2 : (lam : Measure X) (E (e i).val) ≤ (t i : ℝ≥0∞) := by
        rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
        exact ENNReal.coe_le_coe.mpr le_self_add
      exact hle1.trans hle2
  calc (lam : Measure X) A
      ≤ (lam : Measure X) ((A ∩ U) ∪ Uᶜ) := measure_mono hA_sub
    _ ≤ (lam : Measure X) (A ∩ U) + (lam : Measure X) Uᶜ := measure_union_le _ _
    _ ≤ (∑ i : Fin N, (t i : ℝ≥0∞) * Measure.dirac (x i) (Metric.thickening ε' A)) +
          ENNReal.ofReal ε' := by
        rw [hAU_eq]
        exact add_le_add (Finset.sum_le_sum fun i _ ↦ hterm i)
          (hM_tail.le.trans (ENNReal.ofReal_le_ofReal hε'.le))
    _ = (β : Measure X) (Metric.thickening ε' A) + ENNReal.ofReal ε' := by
        simp [β, β_meas]

/-- **Weak* density of finitely supported probability measures**: on any separable pseudometric
space with an opens-measurable σ-algebra, the set of finitely supported probability measures is
dense in `MeasureTheory.ProbabilityMeasure X` with respect to the weak* topology. -/
theorem dense_setOf_isFinitelySupportedProbMeasure {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    Dense {β : ProbabilityMeasure X | IsFinitelySupportedProbMeasure β} :=
  dense_iff_forall_exists_levyProkhorovDist_lt.mpr fun lam _ hε ↦
    exists_finitelySupported_levyProkhorovDist_lt lam hε

end FinitelySupportedProbMeasure

/-! ## Section 3: Expansive Loci, Lee–Morales–Shin $G_\delta$ Theorem, and Genericity -/

section ExpansiveProbLocusDefs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The `δ`-expansive probability locus `𝓔_δ(f)` in `MeasureTheory.ProbabilityMeasure X`: the set
of probability measures `μ` with respect to which `f` is `δ`-measure-expansive. -/
@[expose] def expansiveProbLocusWith (δ : ℝ) (f : X ≃ₜ X) : Set (ProbabilityMeasure X) :=
  {μ | IsMeasureExpansiveWith δ f (μ : Measure X)}

/-- Definitional unfolding of `PaperLib.Dynamics.expansiveProbLocusWith`. -/
lemma expansiveProbLocusWith_def (δ : ℝ) (f : X ≃ₜ X) :
    expansiveProbLocusWith δ f =
      {μ : ProbabilityMeasure X | IsMeasureExpansiveWith δ f (μ : Measure X)} := rfl

@[simp, grind =]
lemma mem_expansiveProbLocusWith_iff {δ : ℝ} {f : X ≃ₜ X} {μ : ProbabilityMeasure X} :
    μ ∈ expansiveProbLocusWith δ f ↔ IsMeasureExpansiveWith δ f (μ : Measure X) := Iff.rfl

/-- For `δ ≤ 0`, the `δ`-expansive probability locus `PaperLib.Dynamics.expansiveProbLocusWith δ f`
is empty. -/
theorem expansiveProbLocusWith_eq_empty_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) (f : X ≃ₜ X) :
    expansiveProbLocusWith δ f = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hμ ↦ hμ.pos.not_ge hδ

/-- Downward monotonicity of `PaperLib.Dynamics.expansiveProbLocusWith` in a positive scale `δ`: if
`0 < δ₁ ≤ δ₂`, then `expansiveProbLocusWith δ₂ f ⊆ expansiveProbLocusWith δ₁ f`. -/
theorem expansiveProbLocusWith_anti {δ₁ δ₂ : ℝ} {f : X ≃ₜ X} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    expansiveProbLocusWith δ₂ f ⊆ expansiveProbLocusWith δ₁ f :=
  fun _ hμ ↦ hμ.anti hδ₁ hδ

/-- The expansive probability locus `𝓔(f)` in `MeasureTheory.ProbabilityMeasure X`: the set of
probability measures `μ` with respect to which `f` is measure-expansive. -/
@[expose] def expansiveProbLocus (f : X ≃ₜ X) : Set (ProbabilityMeasure X) :=
  {μ | IsMeasureExpansive f (μ : Measure X)}

/-- Definitional unfolding of `PaperLib.Dynamics.expansiveProbLocus`. -/
lemma expansiveProbLocus_def (f : X ≃ₜ X) :
    expansiveProbLocus f = {μ : ProbabilityMeasure X | IsMeasureExpansive f (μ : Measure X)} := rfl

@[simp, grind =]
lemma mem_expansiveProbLocus_iff {f : X ≃ₜ X} {μ : ProbabilityMeasure X} :
    μ ∈ expansiveProbLocus f ↔ IsMeasureExpansive f (μ : Measure X) := Iff.rfl

/-- Every fixed-scale locus `PaperLib.Dynamics.expansiveProbLocusWith δ f` is contained in
`PaperLib.Dynamics.expansiveProbLocus f`. -/
theorem expansiveProbLocusWith_subset_expansiveProbLocus {δ : ℝ} {f : X ≃ₜ X} :
    expansiveProbLocusWith δ f ⊆ expansiveProbLocus f :=
  fun _ hμ ↦ ⟨δ, hμ⟩

/-- Countable-scale exhaustion of the expansive probability locus:
`expansiveProbLocus f = ⋃ m : ℕ, expansiveProbLocusWith (1 / (m + 1 : ℝ)) f`. -/
theorem expansiveProbLocus_eq_iUnion_nat (f : X ≃ₜ X) :
    expansiveProbLocus f = ⋃ m : ℕ, expansiveProbLocusWith (1 / (m + 1 : ℝ)) f := by
  refine Set.Subset.antisymm (fun μ hμ ↦ ?_)
    (Set.iUnion_subset fun _ ↦ expansiveProbLocusWith_subset_expansiveProbLocus)
  obtain ⟨δ, hδ⟩ := mem_expansiveProbLocus_iff.mp hμ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ.pos
  exact Set.mem_iUnion.mpr ⟨m, hδ.anti (by positivity) hm.le⟩

/-- Following Lee, Morales, and Shin (2018), a self-homeomorphism `f : X ≃ₜ X` is densely
measure-expansive if `PaperLib.Dynamics.expansiveProbLocus f` is dense in
`MeasureTheory.ProbabilityMeasure X` with respect to the weak* topology. -/
@[expose] def IsDenselyMeasureExpansive [OpensMeasurableSpace X] (f : X ≃ₜ X) : Prop :=
  Dense (expansiveProbLocus f)

/-- Definitional unfolding of `PaperLib.Dynamics.IsDenselyMeasureExpansive`. -/
lemma isDenselyMeasureExpansive_def [OpensMeasurableSpace X] (f : X ≃ₜ X) :
    IsDenselyMeasureExpansive f = Dense (expansiveProbLocus f) := rfl

@[simp, grind =]
lemma isDenselyMeasureExpansive_iff [OpensMeasurableSpace X] {f : X ≃ₜ X} :
    IsDenselyMeasureExpansive f ↔ Dense (expansiveProbLocus f) := Iff.rfl

end ExpansiveProbLocusDefs

section LeeMoralesShinGenericity

/-- Portmanteau upper semicontinuity on closed sets in open-sublevel form: on a pseudometric space
with an opens-measurable σ-algebra, for every closed set `K ⊆ X` and threshold `r : ℝ≥0∞`, the set
`{μ : ProbabilityMeasure X | (μ : Measure X) K < r}` is open in the weak* topology. -/
theorem isOpen_setOf_probMeasure_lt_of_isClosed {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {K : Set X} (hK : IsClosed K) (r : ℝ≥0∞) :
    IsOpen {μ : ProbabilityMeasure X | (μ : Measure X) K < r} := by
  rw [isOpen_iff_mem_nhds]
  intro μ hμ
  exact eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hK).trans_lt hμ)

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Lee–Morales–Shin $G_\delta$ theorem**: on a compact pseudometric space with an
opens-measurable σ-algebra, for every scale `δ : ℝ` and self-homeomorphism `f : X ≃ₜ X`, the
`δ`-expansive probability locus `PaperLib.Dynamics.expansiveProbLocusWith δ f` is a $G_\delta$
subset of `MeasureTheory.ProbabilityMeasure X` in the weak* topology. -/
theorem isGDelta_expansiveProbLocusWith (δ : ℝ) (f : X ≃ₜ X) :
    IsGδ (expansiveProbLocusWith δ f) := by
  by_cases hδ : 0 < δ
  · let U : ℕ → Set (ProbabilityMeasure X) := fun k ↦
      {μ | ∀ x : X, (μ : Measure X) (twoSidedBowenClosedBall f δ x) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹}
    have h_eq : expansiveProbLocusWith δ f = ⋂ k : ℕ, U k := by
      ext μ
      simp only [mem_expansiveProbLocusWith_iff, isMeasureExpansiveWith_iff, Set.mem_iInter, U,
        Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, hzero⟩ k x ↦ ?_, fun hk ↦ ⟨hδ, fun x ↦ nonpos_iff_eq_zero.mp ?_⟩⟩
      · rw [hzero x]
        exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (k + 1))
      · exact ge_of_tendsto (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
          (Eventually.of_forall fun k ↦ (hk k x).le)
    rw [h_eq]
    refine IsGδ.iInter fun k ↦ IsOpen.isGδ ?_
    rw [isOpen_iff_forall_mem_open]
    intro μ₀ hμ₀
    let r : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
    have hex_nhd : ∀ x : X, ∃ (ε : ℝ) (V : Set X), 0 < ε ∧ IsOpen V ∧ x ∈ V ∧
        (μ₀ : Measure X) (Metric.cthickening ε (twoSidedBowenClosedBall f δ x)) < r ∧
        ∀ z ∈ V, twoSidedBowenClosedBall f δ z ⊆
          Metric.cthickening ε (twoSidedBowenClosedBall f δ x) := fun x ↦ by
      have htend : Tendsto
          (fun ε : ℝ ↦ (μ₀ : Measure X) (Metric.cthickening ε (twoSidedBowenClosedBall f δ x)))
          (𝓝[>] 0) (𝓝 ((μ₀ : Measure X) (twoSidedBowenClosedBall f δ x))) :=
        tendsto_nhdsWithin_of_tendsto_nhds <|
          tendsto_measure_cthickening_of_isClosed
            ⟨1, zero_lt_one, measure_ne_top (μ₀ : Measure X) _⟩ isClosed_twoSidedBowenClosedBall
      obtain ⟨ε, hlt, hε⟩ :=
        ((htend.eventually (gt_mem_nhds (hμ₀ x))).and self_mem_nhdsWithin).exists
      obtain ⟨V, hV_open, hxV, hV_sub⟩ := exists_isOpen_twoSidedBowenClosedBall_subset
        Metric.isOpen_thickening (Metric.self_subset_thickening hε (twoSidedBowenClosedBall f δ x))
      exact ⟨ε, V, hε, hV_open, hxV, hlt,
        fun z hz ↦ (hV_sub z hz).trans (Metric.thickening_subset_cthickening ε _)⟩
    choose ε V _ hV_open hxV hμ₀_lt hV_sub using hex_nhd
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV_open
      fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxV x⟩
    let O : Set (ProbabilityMeasure X) :=
      ⋂ x ∈ t, {μ | (μ : Measure X) (Metric.cthickening (ε x) (twoSidedBowenClosedBall f δ x)) < r}
    refine ⟨O, ?_, isOpen_biInter_finset fun x _ ↦
      isOpen_setOf_probMeasure_lt_of_isClosed Metric.isClosed_cthickening r, ?_⟩
    · intro μ hμ z
      obtain ⟨x, hxt, hzV⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
      exact (measure_mono (hV_sub x z hzV)).trans_lt (Set.mem_iInter₂.mp hμ x hxt)
    · exact Set.mem_iInter₂.mpr fun x _ ↦ hμ₀_lt x
  · rw [expansiveProbLocusWith_eq_empty_of_nonpos (not_lt.mp hδ) f]
    exact isOpen_empty.isGδ

/-- **Full-support genericity at fixed scale**: on a compact pseudometric space with an
opens-measurable σ-algebra, if `f : X ≃ₜ X` admits a finite measure `μ` of full topological support
(`μ.support = Set.univ`) with respect to which `f` is `δ`-measure-expansive, then
`PaperLib.Dynamics.expansiveProbLocusWith δ f` is weak*-dense in
`MeasureTheory.ProbabilityMeasure X`. -/
theorem dense_expansiveProbLocusWith_of_support_eq_univ {δ : ℝ} {f : X ≃ₜ X} {μ : Measure X}
    [IsFiniteMeasure μ] (hsupp : μ.support = Set.univ) (hexp : IsMeasureExpansiveWith δ f μ) :
    Dense (expansiveProbLocusWith δ f) := by
  refine dense_iff_forall_exists_levyProkhorovDist_lt.mpr fun lam ε hε ↦ ?_
  obtain ⟨β, hβ_fin, hβ_dist⟩ := exists_finitelySupported_levyProkhorovDist_lt lam (half_pos hε)
  obtain ⟨N, x, t, _, _, ht_sum, hβ_eq⟩ := isFinitelySupportedProbMeasure_iff.mp hβ_fin
  let F : Fin N → Set X := fun i ↦ Metric.ball (x i) (ε / 4)
  have hF_pos : ∀ i : Fin N, 0 < μ (F i) := fun i ↦ by
    have hmem : x i ∈ μ.support := hsupp ▸ Set.mem_univ (x i)
    rw [Measure.support_eq_forall_isOpen] at hmem
    exact hmem (F i) (Metric.mem_ball_self (by linarith)) Metric.isOpen_ball
  let ν_part : Fin N → Measure X := fun i ↦ (μ (F i))⁻¹ • μ.restrict (F i)
  have hν_part_univ : ∀ i : Fin N, ν_part i Set.univ = 1 := fun i ↦ by
    simp only [ν_part, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (hF_pos i).ne' (measure_ne_top μ (F i))
  let ν_meas : Measure X := ∑ i : Fin N, (t i : ℝ≥0∞) • ν_part i
  have hν_prob : IsProbabilityMeasure ν_meas := ⟨by
    simp only [ν_meas, sum_apply, smul_apply, hν_part_univ, smul_eq_mul, mul_one]
    have hcast : ∑ i : Fin N, (t i : ℝ≥0∞) = ((∑ i : Fin N, t i : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
    rw [hcast, ht_sum, ENNReal.coe_one]⟩
  have hν_ac : ν_meas ≪ μ := Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
    simp only [ν_meas, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hrest0 : μ.restrict (F i) s = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_le_self (μ := μ) (s := F i) s).trans_eq hs0)
    simp [ν_part, hrest0]
  let ν : ProbabilityMeasure X := ⟨ν_meas, hν_prob⟩
  refine ⟨ν, hexp.of_absolutelyContinuous hν_ac, ?_⟩
  have hβν : levyProkhorovDist (β : Measure X) (ν : Measure X) ≤ ε / 4 := by
    refine levyProkhorovDist_le_of_forall_le (β : Measure X) (ν : Measure X) (by linarith)
      fun ε' A hε' hA ↦ ?_
    have hterm : ∀ i : Fin N,
        Measure.dirac (x i) A ≤ ν_part i (Metric.thickening ε' A) := fun i ↦ by
      by_cases hxi : x i ∈ A
      · have hsub : F i ⊆ Metric.thickening ε' A := fun y hy ↦
          Metric.mem_thickening_iff.mpr
            ⟨x i, hxi, lt_of_lt_of_le (Metric.mem_ball.mp hy) hε'.le⟩
        have hrest : μ.restrict (F i) (Metric.thickening ε' A) = μ (F i) := by
          rw [Measure.restrict_apply Metric.isOpen_thickening.measurableSet,
            Set.inter_eq_right.mpr hsub]
        have hone : ν_part i (Metric.thickening ε' A) = 1 := by
          simp only [ν_part, smul_apply, smul_eq_mul, hrest]
          exact ENNReal.inv_mul_cancel (hF_pos i).ne' (measure_ne_top μ (F i))
        rw [hone]
        exact prob_le_one
      · rw [Measure.dirac_apply' (x i) hA, Set.indicator_of_notMem hxi]
        exact bot_le
    calc (β : Measure X) A
        = ∑ i : Fin N, (t i : ℝ≥0∞) * Measure.dirac (x i) A := by
          simp [hβ_eq]
      _ ≤ ∑ i : Fin N, (t i : ℝ≥0∞) * ν_part i (Metric.thickening ε' A) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i) bot_le
      _ = (ν : Measure X) (Metric.thickening ε' A) := by
          simp [ν, ν_meas]
      _ ≤ (ν : Measure X) (Metric.thickening ε' A) + ENNReal.ofReal ε' := le_self_add
  calc levyProkhorovDist (lam : Measure X) (ν : Measure X)
      ≤ levyProkhorovDist (lam : Measure X) (β : Measure X) +
          levyProkhorovDist (β : Measure X) (ν : Measure X) :=
        levyProkhorovDist_triangle (lam : Measure X) (β : Measure X) (ν : Measure X)
    _ < ε / 2 + ε / 4 := add_lt_add_of_lt_of_le hβ_dist hβν
    _ < ε := by linarith

/-- **Full-support sufficient condition for dense measure-expansivity**: on a compact pseudometric
space with an opens-measurable σ-algebra, any self-homeomorphism `f : X ≃ₜ X` admitting a finite
expansive measure `μ` with `μ.support = Set.univ` is densely measure-expansive. -/
theorem isDenselyMeasureExpansive_of_support_eq_univ {f : X ≃ₜ X} {μ : Measure X}
    [IsFiniteMeasure μ] (hsupp : μ.support = Set.univ) (hexp : IsMeasureExpansive f μ) :
    IsDenselyMeasureExpansive f := by
  obtain ⟨δ, hδ⟩ := isMeasureExpansive_iff.mp hexp
  exact isDenselyMeasureExpansive_iff.mpr <|
    (dense_expansiveProbLocusWith_of_support_eq_univ hsupp hδ).mono
      expansiveProbLocusWith_subset_expansiveProbLocus

/-- **Full-support dense-$G_\delta$ genericity**: on a compact pseudometric space with an
opens-measurable σ-algebra, if `f : X ≃ₜ X` admits a finite expansive measure `μ` with
`μ.support = Set.univ`, then `PaperLib.Dynamics.expansiveProbLocus f` contains a dense $G_\delta$
subset of `MeasureTheory.ProbabilityMeasure X`. -/
theorem exists_dense_isGDelta_subset_expansiveProbLocus_of_support_eq_univ {f : X ≃ₜ X}
    {μ : Measure X} [IsFiniteMeasure μ] (hsupp : μ.support = Set.univ)
    (hexp : IsMeasureExpansive f μ) :
    ∃ D : Set (ProbabilityMeasure X), Dense D ∧ IsGδ D ∧ D ⊆ expansiveProbLocus f := by
  obtain ⟨δ, hδ⟩ := isMeasureExpansive_iff.mp hexp
  exact ⟨expansiveProbLocusWith δ f,
    dense_expansiveProbLocusWith_of_support_eq_univ hsupp hδ,
    isGDelta_expansiveProbLocusWith δ f,
    expansiveProbLocusWith_subset_expansiveProbLocus⟩

end LeeMoralesShinGenericity

/-! ## Section 4: Positive and Negative Benchmark Witnesses -/

section ShiftPositiveWitness

section GeneralAlphabet

variable (A : Type*) [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] [Nontrivial A]

attribute [local instance] twoSidedShiftMetricSpace

/-- **Positive witness (finite nontrivial alphabet)**: for any finite nontrivial discrete alphabet
`A` with measurable singletons, the bilateral shift `Dynamics.twoSidedShift A` on `ℤ → A` equipped
with `Dynamics.twoSidedShiftMetricSpace A` is densely measure-expansive, witnessed by
`Measure.infinitePi (fun _ : ℤ ↦ ProbabilityTheory.uniformOn Set.univ)`. -/
theorem isDenselyMeasureExpansive_twoSidedShift :
    IsDenselyMeasureExpansive (twoSidedShift A) := by
  let _ : Fintype A := Fintype.ofFinite A
  have : OpensMeasurableSpace A :=
    ⟨fun s _ ↦ by
      rw [← s.biUnion_of_singleton]
      exact s.toFinite.measurableSet_biUnion fun x _ ↦ measurableSet_singleton x⟩
  have : OpensMeasurableSpace (ℤ → A) := Pi.opensMeasurableSpace
  let ν₀ : Measure A := ProbabilityTheory.uniformOn (Set.univ : Set A)
  let μ : Measure (ℤ → A) := Measure.infinitePi fun _ : ℤ ↦ ν₀
  have hcard_gt_one : 1 < Fintype.card A := Fintype.one_lt_card
  have hν₀_sing : ∀ a : A, ν₀ {a} = ((Fintype.card A : ℕ) : ℝ≥0∞)⁻¹ := fun a ↦ by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, ENNReal.div_eq_inv_mul, mul_one]
  have hopen_pos : μ.IsOpenPosMeasure := ⟨fun U hU hU_ne ↦ by
    obtain ⟨x, hxU⟩ := hU_ne
    have hU_pi : @IsOpen (ℤ → A) Pi.topologicalSpace U := hU
    obtain ⟨I, t, ht_open, ht_sub⟩ := isOpen_pi_iff.mp hU_pi x hxU
    have hpos_prod : 0 < ∏ i ∈ I, ν₀ (t i) := by
      rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro i hi
      rw [← pos_iff_ne_zero]
      have hsing_pos : 0 < ν₀ {x i} := by
        rw [hν₀_sing]
        exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (Fintype.card A))
      exact hsing_pos.trans_le (measure_mono (Set.singleton_subset_iff.mpr (ht_open i hi).2))
    have hpi_eq : μ (Set.pi (I : Set ℤ) t) = ∏ i ∈ I, ν₀ (t i) :=
      Measure.infinitePi_pi _ fun i hi ↦ (ht_open i hi).1.measurableSet
    exact ((hpi_eq ▸ hpos_prod).trans_le (measure_mono ht_sub)).ne'⟩
  have hnull_sing : NullSingletonClass μ := ⟨fun x ↦ nonpos_iff_eq_zero.mp <| by
    let p : ℝ≥0∞ := ((Fintype.card A : ℕ) : ℝ≥0∞)⁻¹
    have hp_lt_one : p < 1 := by
      dsimp only [p]
      rw [ENNReal.inv_lt_one]
      exact_mod_cast hcard_gt_one
    refine ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp_lt_one)
      (Eventually.of_forall fun n ↦ ?_)
    let I : Finset ℤ := (Finset.range n).map ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat.inj h⟩
    have hsub : ({x} : Set (ℤ → A)) ⊆ Set.pi (I : Set ℤ) (fun i ↦ {x i}) :=
      Set.singleton_subset_iff.mpr fun i _ ↦ rfl
    calc μ {x}
        ≤ μ (Set.pi (I : Set ℤ) (fun i ↦ {x i})) := measure_mono hsub
      _ = ∏ i ∈ I, ν₀ {x i} :=
          Measure.infinitePi_pi _ fun i _ ↦ measurableSet_singleton (x i)
      _ = p ^ n := by
          simp [I, hν₀_sing, p]⟩
  exact isDenselyMeasureExpansive_of_support_eq_univ (Measure.support_eq_univ (μ := μ))
    (IsTwoSidedExpansive.isMeasureExpansive (isTwoSidedExpansive_twoSidedShift A))

end GeneralAlphabet

attribute [local instance] twoSidedShiftMetricSpace in
/-- **Positive witness (`Bool`)**: on `ℤ → Bool` with `Dynamics.twoSidedShiftMetricSpace Bool`,
the bilateral full shift `Dynamics.twoSidedShift Bool` is densely measure-expansive. -/
theorem isDenselyMeasureExpansive_twoSidedShift_bool :
    IsDenselyMeasureExpansive (twoSidedShift Bool) :=
  isDenselyMeasureExpansive_twoSidedShift Bool

end ShiftPositiveWitness

section IdentityNegativeWitness

/-- On any compact pseudometric measurable space `X`, the identity homeomorphism `Homeomorph.refl X`
is not measure-expansive with respect to any nonzero measure `μ ≠ 0`. -/
theorem not_isMeasureExpansive_refl_of_ne_zero {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : μ ≠ 0) :
    ¬ IsMeasureExpansive (Homeomorph.refl X) μ := by
  rintro ⟨δ, hδ_exp⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X ↦ Metric.ball z δ) (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self hδ_exp.pos⟩)
  have hsub : (Set.univ : Set X) ⊆
      ⋃ z ∈ t, twoSidedBowenClosedBall (Homeomorph.refl X) δ z := by
    refine ht.trans (Set.iUnion₂_mono fun z _ ↦ ?_)
    rw [twoSidedBowenClosedBall_refl]
    exact Metric.ball_subset_closedBall
  have huniv0 : μ Set.univ = 0 := nonpos_iff_eq_zero.mp <|
    (measure_mono hsub).trans <| (measure_biUnion_finset_le t _).trans_eq <|
      Finset.sum_eq_zero fun z _ ↦ hδ_exp.measure_twoSidedBowenClosedBall_eq_zero z
  exact hμ (Measure.measure_univ_eq_zero.mp huniv0)

/-- On any compact pseudometric measurable space `X`, the expansive probability locus of the
identity homeomorphism `Homeomorph.refl X` is empty. -/
@[simp]
theorem expansiveProbLocus_refl_eq_empty (X : Type*) [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] :
    expansiveProbLocus (Homeomorph.refl X) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦
    not_isMeasureExpansive_refl_of_ne_zero (IsProbabilityMeasure.ne_zero (μ : Measure X)) hμ

/-- On any nonempty compact pseudometric space with an opens-measurable σ-algebra, the identity
homeomorphism `Homeomorph.refl X` is not densely measure-expansive. -/
theorem not_isDenselyMeasureExpansive_refl_of_nonempty (X : Type*) [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    ¬ IsDenselyMeasureExpansive (Homeomorph.refl X) := by
  rw [isDenselyMeasureExpansive_iff, expansiveProbLocus_refl_eq_empty, dense_iff_closure_eq,
    closure_empty]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have : Nonempty (ProbabilityMeasure X) :=
    ⟨⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure⟩⟩
  exact Set.empty_ne_univ

/-- **Negative witness**: on the compact unit interval `unitInterval`, the identity homeomorphism
`Homeomorph.refl unitInterval` is not densely measure-expansive. -/
theorem not_isDenselyMeasureExpansive_refl_unitInterval :
    ¬ IsDenselyMeasureExpansive (Homeomorph.refl unitInterval) :=
  not_isDenselyMeasureExpansive_refl_of_nonempty unitInterval

end IdentityNegativeWitness

end PaperLib.Dynamics
