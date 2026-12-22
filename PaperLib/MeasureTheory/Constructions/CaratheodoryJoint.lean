module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.MeasureTheory.MeasurableSpace.Card
import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet

/-!
# Carathéodory Joint Measurability from Dense Sections and Almost-Everywhere Continuity

This module establishes Carathéodory joint measurability and almost-everywhere measurable
modification theorems for two-variable maps $f : X \times Y \to Z$ whose left spatial factor $X$ is
pseudometrizable with measurable open sets and admits a countable dense sequence
$d : \mathbb{N} \to X$, requiring section measurability only along the countable dense sequence
$y \mapsto f(d_i, y)$ rather than at every spatial point $x \in X$. We accompany the positive
modification and product-measure `NullMeasurable` / `AEMeasurable` / `AEStronglyMeasurable`
theorems with a sharpness counterexample (under standard Lean axioms) on $[0, 1] \times [0, 1]$
showing that
$\nu$-almost-everywhere continuity cannot yield literal product-Borel measurability `Measurable f`.

## Main declarations

- `MeasureTheory.exists_dist_lt_inv_add_one`, `MeasureTheory.firstDenseIndex`,
  `MeasureTheory.firstDenseIndex_def`, `MeasureTheory.dist_apply_firstDenseIndex_lt`,
  `MeasureTheory.le_dist_of_lt_firstDenseIndex`, `MeasureTheory.firstDenseIndex_eq_iff`,
  `MeasureTheory.preimage_firstDenseIndex_singleton`, `MeasureTheory.measurable_firstDenseIndex`,
  `MeasureTheory.tendsto_apply_firstDenseIndex`,
  `MeasureTheory.exists_measurable_denseSeq_index_tendsto`: Borel first dense-point selectors
  $k_n(x) = \min\{i \in \mathbb{N} \mid \mathrm{dist}(d_i, x) < (n + 1)^{-1}\}$ and their fiberwise
  open-ball Boolean decomposition, Borel measurability, and uniform $(n + 1)^{-1}$ convergence.
- `MeasureTheory.denseStepApprox`, `MeasureTheory.denseStepApprox_def`,
  `MeasureTheory.denseStepApprox_apply`, `MeasureTheory.preimage_denseStepApprox`,
  `MeasureTheory.measurable_denseStepApprox`, `MeasureTheory.stronglyMeasurable_denseStepApprox`,
  `MeasureTheory.nullMeasurable_denseStepApprox`,
  `MeasureTheory.tendsto_denseStepApprox_of_continuousAt`: step approximations
  $g_n(x, y) = f(d_{k_n(x)}, y)$ and their joint Borel, strong, and product-null measurability.
- `MeasureTheory.measurable_of_continuous_left_of_measurable_denseSeq`,
  `MeasureTheory.stronglyMeasurable_of_continuous_left_of_stronglyMeasurable_denseSeq`,
  `MeasureTheory.measurable_of_continuous_right_of_measurable_denseSeq`: everywhere-continuous
  Carathéodory joint measurability and strong measurability from countable dense sections.
- `MeasureTheory.exists_measurable_eq_ae_of_ae_continuous_of_aemeasurable_denseSeq`,
  `MeasureTheory.exists_measurable_eq_ae_of_ae_continuous_of_measurable_denseSeq`,
  `MeasureTheory.exists_stronglyMeasurable_eq_ae_of_ae_continuous_denseSeq`,
  `MeasureTheory.ae_prod_eq_of_ae_forall_eq`,
  `MeasureTheory.aemeasurable_of_ae_continuous_of_aemeasurable_denseSeq`,
  `MeasureTheory.aemeasurable_of_ae_continuous_of_measurable_denseSeq`,
  `MeasureTheory.nullMeasurable_of_ae_continuous_of_measurable_denseSeq`,
  `MeasureTheory.nullMeasurable_of_ae_continuous_of_nullMeasurable_denseSeq`,
  `MeasureTheory.aestronglyMeasurable_of_ae_continuous_of_aestronglyMeasurable_denseSeq`,
  `MeasureTheory.aestronglyMeasurable_of_ae_continuous_of_measurable_denseSeq`:
  $\nu$-almost-everywhere indistinguishable Borel/strongly measurable Carathéodory modifications and
  $(\mu \otimes \nu)$-almost-everywhere, null, and strong measurability.
- `MeasureTheory.cardinal_measurableSet_le_continuum_of_secondCountableTopology`,
  `MeasureTheory.exists_subset_unitInterval_measure_zero_not_measurableSet`,
  `MeasureTheory.exists_denseSeq_unitInterval_not_irrational`,
  `MeasureTheory.exists_measurable_of_ae_continuous_of_measurable_denseSeq_unitInterval`,
  `MeasureTheory.exists_not_measurable_of_ae_continuous_of_measurable_denseSeq`: continuum
  cardinality bound on Borel sets, standard Lean axioms Lebesgue-null non-Borel subset of $[0, 1]$
  inside the
  middle-thirds Cantor set, positive witness, and sharpness counterexample on $[0, 1] \times [0, 1]$
  refuting literal Borel `Measurable f` under $\nu$-almost-everywhere continuity.

## References

* Balázs Bárány, Michał Rams, *Smoothness of random self-similar measures on the line and the
  existence of interior points*, arXiv:2412.06008 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped Cardinal Topology

namespace MeasureTheory

/-! ### Borel First Dense-Point Selectors and Step Approximants -/

section DenseApproximants

/-- For any dense sequence $d : \mathbb{N} \to X$ in a pseudometric space $X$, every
$n \in \mathbb{N}$, and every $x \in X$, there exists an index $i \in \mathbb{N}$ with
$\mathrm{dist}(d_i, x) < (n + 1)^{-1}$. -/
theorem exists_dist_lt_inv_add_one {X : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) (n : ℕ) (x : X) :
    ∃ i : ℕ, dist (d i) x < ((n : ℝ) + 1)⁻¹ := by
  obtain ⟨i, hi⟩ := hd.exists_dist_lt x (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))
  exact ⟨i, dist_comm x (d i) ▸ hi⟩

/-- The least index $i \in \mathbb{N}$ along a dense sequence $d : \mathbb{N} \to X$ satisfying
$\mathrm{dist}(d_i, x) < (n + 1)^{-1}$. -/
noncomputable def firstDenseIndex {X : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) (n : ℕ) (x : X) : ℕ :=
  @Nat.find (fun i ↦ dist (d i) x < ((n : ℝ) + 1)⁻¹) (Classical.decPred _)
    (exists_dist_lt_inv_add_one hd n x)

/-- Definitional formula for `MeasureTheory.firstDenseIndex`. -/
theorem firstDenseIndex_def {X : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) (n : ℕ) (x : X) :
    firstDenseIndex hd n x =
      @Nat.find (fun i ↦ dist (d i) x < ((n : ℝ) + 1)⁻¹) (Classical.decPred _)
        (exists_dist_lt_inv_add_one hd n x) :=
  rfl

/-- The selected dense point $d_{k_n(x)}$ lies within distance $(n + 1)^{-1}$ of $x$. -/
theorem dist_apply_firstDenseIndex_lt {X : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) (n : ℕ) (x : X) :
    dist (d (firstDenseIndex hd n x)) x < ((n : ℝ) + 1)⁻¹ :=
  @Nat.find_spec (fun i ↦ dist (d i) x < ((n : ℝ) + 1)⁻¹) (Classical.decPred _)
    (exists_dist_lt_inv_add_one hd n x)

/-- Every index $j < k_n(x)$ satisfies $(n + 1)^{-1} \le \mathrm{dist}(d_j, x)$. -/
theorem le_dist_of_lt_firstDenseIndex {X : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) {n : ℕ} {x : X} {j : ℕ} (hj : j < firstDenseIndex hd n x) :
    ((n : ℝ) + 1)⁻¹ ≤ dist (d j) x :=
  not_lt.mp <|
    @Nat.find_min (fun i ↦ dist (d i) x < ((n : ℝ) + 1)⁻¹) (Classical.decPred _)
      (exists_dist_lt_inv_add_one hd n x) j hj

/-- Characterization of `MeasureTheory.firstDenseIndex`: $k_n(x) = i$ if and only if
$\mathrm{dist}(d_i, x) < (n + 1)^{-1}$ and $(n + 1)^{-1} \le \mathrm{dist}(d_j, x)$ for all
$j < i$. -/
@[simp]
theorem firstDenseIndex_eq_iff {X : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) (n : ℕ) (x : X) (i : ℕ) :
    firstDenseIndex hd n x = i ↔
      dist (d i) x < ((n : ℝ) + 1)⁻¹ ∧ ∀ j < i, ((n : ℝ) + 1)⁻¹ ≤ dist (d j) x := by
  constructor
  · rintro rfl
    exact ⟨dist_apply_firstDenseIndex_lt hd n x, fun _ hj ↦ le_dist_of_lt_firstDenseIndex hd hj⟩
  · rintro ⟨hdist, hmin⟩
    rcases lt_trichotomy (firstDenseIndex hd n x) i with hlt | rfl | hgt
    · exact absurd (dist_apply_firstDenseIndex_lt hd n x) (not_lt.mpr (hmin _ hlt))
    · rfl
    · exact absurd hdist (not_lt.mpr (le_dist_of_lt_firstDenseIndex hd hgt))

/-- Each fiber $\{x \in X \mid k_n(x) = i\}$ is the difference between the open ball
$B(d_i, (n + 1)^{-1})$ and the finite union $\bigcup_{j < i} B(d_j, (n + 1)^{-1})$. -/
theorem preimage_firstDenseIndex_singleton {X : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) (n i : ℕ) :
    firstDenseIndex hd n ⁻¹' {i} =
      Metric.ball (d i) (((n : ℝ) + 1)⁻¹) \
        ⋃ j < i, Metric.ball (d j) (((n : ℝ) + 1)⁻¹) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, firstDenseIndex_eq_iff, Set.mem_sdiff,
    Metric.mem_ball, mem_iUnion, exists_prop, not_exists, not_and, not_lt, dist_comm]

/-- On any pseudometric space $X$ with measurable open sets, the first dense-point selector
$k_n : X \to \mathbb{N}$ is Borel measurable. -/
theorem measurable_firstDenseIndex {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {d : ℕ → X} (hd : DenseRange d) (n : ℕ) :
    Measurable (firstDenseIndex hd n) := by
  refine measurable_to_countable' fun i ↦ ?_
  rw [preimage_firstDenseIndex_singleton]
  exact Metric.isOpen_ball.measurableSet.diff
    ((Set.finite_lt_nat i).measurableSet_biUnion fun j _ ↦ Metric.isOpen_ball.measurableSet)

/-- Pointwise convergence $d_{k_n(x)} \to x$ as $n \to \infty$ for every $x \in X$. -/
theorem tendsto_apply_firstDenseIndex {X : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) (x : X) :
    Tendsto (fun n ↦ d (firstDenseIndex hd n x)) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ (dist_apply_firstDenseIndex_lt hd n x).le) ?_
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

/-- On any pseudometrizable space $X$ with measurable open sets and dense sequence
$d : \mathbb{N} \to X$, there exists a sequence of measurable index selectors
$k_n : X \to \mathbb{N}$ such that $d_{k_n(x)} \to x$ as $n \to \infty$ for every $x \in X$. -/
theorem exists_measurable_denseSeq_index_tendsto {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {d : ℕ → X}
    (hd : DenseRange d) :
    ∃ k : ℕ → X → ℕ, (∀ n, Measurable (k n)) ∧
      ∀ x, Tendsto (fun n ↦ d (k n x)) atTop (𝓝 x) := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact ⟨firstDenseIndex hd, measurable_firstDenseIndex hd, tendsto_apply_firstDenseIndex hd⟩

/-- Step approximation $g_n(x, y) = f(d_{k_n(x)}, y)$ of $f : X \times Y \to Z$ along the first
dense-point selector $k_n$ associated with $d : \mathbb{N} \to X$. -/
noncomputable def denseStepApprox {X Y Z : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) (f : X × Y → Z) (n : ℕ) (p : X × Y) : Z :=
  f (d (firstDenseIndex hd n p.1), p.2)

/-- Definitional formula for `MeasureTheory.denseStepApprox`. -/
theorem denseStepApprox_def {X Y Z : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) (f : X × Y → Z) (n : ℕ) :
    denseStepApprox hd f n = fun p : X × Y ↦ f (d (firstDenseIndex hd n p.1), p.2) :=
  rfl

/-- Evaluation of `MeasureTheory.denseStepApprox` on a pair $p \in X \times Y$. -/
@[simp, grind =]
theorem denseStepApprox_apply {X Y Z : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) (f : X × Y → Z) (n : ℕ) (p : X × Y) :
    denseStepApprox hd f n p = f (d (firstDenseIndex hd n p.1), p.2) :=
  rfl

/-- Cylinder decomposition of preimages under `MeasureTheory.denseStepApprox`:
$g_n^{-1}(S) = \bigcup_{i \in \mathbb{N}} \{x \mid k_n(x) = i\} \times \{y \mid f(d_i, y) \in S\}$.
-/
theorem preimage_denseStepApprox {X Y Z : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) (f : X × Y → Z) (n : ℕ) (S : Set Z) :
    denseStepApprox hd f n ⁻¹' S =
      ⋃ i : ℕ, (firstDenseIndex hd n ⁻¹' {i}) ×ˢ ((fun y : Y ↦ f (d i, y)) ⁻¹' S) := by
  ext ⟨x, y⟩
  simp only [mem_preimage, denseStepApprox_apply, mem_iUnion, mem_prod, mem_singleton_iff,
    exists_eq_left']

/-- Joint measurability of the step approximation $g_n : X \times Y \to Z$ whenever every dense
section $y \mapsto f(d_i, y)$ is measurable. -/
theorem measurable_denseStepApprox {X Y Z : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {d : ℕ → X}
    (hd : DenseRange d) {f : X × Y → Z}
    (hmeas : ∀ i : ℕ, Measurable (fun y : Y ↦ f (d i, y))) (n : ℕ) :
    Measurable (denseStepApprox hd f n) := by
  intro S hS
  rw [preimage_denseStepApprox]
  exact MeasurableSet.iUnion fun i ↦
    (measurable_firstDenseIndex hd n (measurableSet_singleton i)).prod (hmeas i hS)

/-- Joint strong measurability of the step approximation $g_n : X \times Y \to Z$ whenever every
dense section $y \mapsto f(d_i, y)$ is strongly measurable. -/
theorem stronglyMeasurable_denseStepApprox {X Y Z : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace Z]
    {d : ℕ → X} (hd : DenseRange d) {f : X × Y → Z}
    (hmeas : ∀ i : ℕ, StronglyMeasurable (fun y : Y ↦ f (d i, y))) (n : ℕ) :
    StronglyMeasurable (denseStepApprox hd f n) := by
  have hu : StronglyMeasurable (fun p : ℕ × Y ↦ f (d p.1, p.2)) :=
    stronglyMeasurable_uncurry_of_countable (ι := ℕ) hmeas
  exact hu.comp_measurable (((measurable_firstDenseIndex hd n).comp measurable_fst).prodMk
    measurable_snd)

/-- Product-null measurability of the step approximation $g_n : X \times Y \to Z$ under
$(\mu \otimes \nu)$ whenever every dense section $y \mapsto f(d_i, y)$ is $\nu$-null measurable. -/
theorem nullMeasurable_denseStepApprox {X Y Z : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X}
    {ν : Measure Y} {d : ℕ → X} (hd : DenseRange d) {f : X × Y → Z}
    (hmeas : ∀ i : ℕ, NullMeasurable (fun y : Y ↦ f (d i, y)) ν) (n : ℕ) :
    NullMeasurable (denseStepApprox hd f n) (μ.prod ν) := by
  intro S hS
  rw [preimage_denseStepApprox]
  exact NullMeasurableSet.iUnion fun i ↦
    (measurable_firstDenseIndex hd n (measurableSet_singleton i)).nullMeasurableSet.prod
      (hmeas i hS)

/-- Pointwise convergence $g_n(x, y) \to f(x, y)$ at any pair $p = (x, y)$ where the spatial slice
$x' \mapsto f(x', y)$ is continuous at $x$. -/
theorem tendsto_denseStepApprox_of_continuousAt {X Y Z : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Z] {d : ℕ → X} (hd : DenseRange d) {f : X × Y → Z} {p : X × Y}
    (hcont : ContinuousAt (fun x : X ↦ f (x, p.2)) p.1) :
    Tendsto (fun n ↦ denseStepApprox hd f n p) atTop (𝓝 (f p)) :=
  hcont.tendsto.comp (tendsto_apply_firstDenseIndex hd p.1)

end DenseApproximants

/-! ### Everywhere-Continuous Carathéodory Theorem from a Countable Dense Sequence -/

section EverywhereContinuousCaratheodory

/-- **Everywhere-continuous Carathéodory joint measurability from countable dense sections.**
Let $X$ be a pseudometrizable space with measurable open sets and a countable dense sequence
$d : \mathbb{N} \to X$, let $Y$ be an arbitrary measurable space, and let $Z$ be a
pseudometrizable Borel space. If $x \mapsto f(x, y)$ is continuous for every $y \in Y$ and
$y \mapsto f(d_i, y)$ is measurable for every $i \in \mathbb{N}$, then $f : X \times Y \to Z$ is
jointly measurable. -/
theorem measurable_of_continuous_left_of_measurable_denseSeq {X Y Z : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] [TopologicalSpace Z] [PseudoMetrizableSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {f : X × Y → Z} {d : ℕ → X} (hd : DenseRange d)
    (hcont : ∀ y : Y, Continuous (fun x : X ↦ f (x, y)))
    (hmeas : ∀ i : ℕ, Measurable (fun y : Y ↦ f (d i, y))) :
    Measurable f := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact measurable_of_tendsto_metrizable (measurable_denseStepApprox hd hmeas)
    (tendsto_pi_nhds.mpr fun p ↦
      tendsto_denseStepApprox_of_continuousAt hd (hcont p.2).continuousAt)

/-- **Everywhere-continuous Carathéodory joint strong measurability from countable dense sections.**
Let $X$ be a pseudometrizable space with measurable open sets and a countable dense sequence
$d : \mathbb{N} \to X$, let $Y$ be a measurable space, and let $Z$ be a pseudometrizable space.
If $x \mapsto f(x, y)$ is continuous for every $y \in Y$ and $y \mapsto f(d_i, y)$ is strongly
measurable for every $i \in \mathbb{N}$, then $f : X \times Y \to Z$ is jointly strongly
measurable. -/
theorem stronglyMeasurable_of_continuous_left_of_stronglyMeasurable_denseSeq {X Y Z : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] [TopologicalSpace Z] [PseudoMetrizableSpace Z] {f : X × Y → Z}
    {d : ℕ → X} (hd : DenseRange d)
    (hcont : ∀ y : Y, Continuous (fun x : X ↦ f (x, y)))
    (hmeas : ∀ i : ℕ, StronglyMeasurable (fun y : Y ↦ f (d i, y))) :
    StronglyMeasurable f := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact stronglyMeasurable_of_tendsto atTop (stronglyMeasurable_denseStepApprox hd hmeas)
    (tendsto_pi_nhds.mpr fun p ↦
      tendsto_denseStepApprox_of_continuousAt hd (hcont p.2).continuousAt)

/-- Symmetric everywhere-continuous Carathéodory joint measurability when $y \mapsto f(x, y)$ is
continuous for every $x \in X$ and $x \mapsto f(x, d_i)$ is measurable along a dense sequence
$d : \mathbb{N} \to Y$. -/
theorem measurable_of_continuous_right_of_measurable_denseSeq {X Y Z : Type*}
    [MeasurableSpace X] [TopologicalSpace Y] [PseudoMetrizableSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [TopologicalSpace Z] [PseudoMetrizableSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {f : X × Y → Z} {d : ℕ → Y} (hd : DenseRange d)
    (hcont : ∀ x : X, Continuous (fun y : Y ↦ f (x, y)))
    (hmeas : ∀ i : ℕ, Measurable (fun x : X ↦ f (x, d i))) :
    Measurable f :=
  (measurable_of_continuous_left_of_measurable_denseSeq (f := fun p : Y × X ↦ f p.swap) hd
    hcont hmeas).comp measurable_swap

end EverywhereContinuousCaratheodory

/-! ### $\nu$-Almost-Everywhere Continuous Carathéodory Modification and Product Measurability -/

section AECaratheodoryModification

private lemma exists_measurableSet_null_modification {X Y Z : Type*} [TopologicalSpace X]
    [MeasurableSpace Y] {ν : Measure Y} [TopologicalSpace Z] {f : X × Y → Z} {d : ℕ → X}
    {s : ℕ → Y → Z} (hcont : ∀ᵐ y ∂ν, Continuous (fun x : X ↦ f (x, y)))
    (hae_s : ∀ᵐ y ∂ν, ∀ i : ℕ, f (d i, y) = s i y) :
    ∃ N : Set Y, MeasurableSet N ∧ ν N = 0 ∧
      (∀ y ∉ N, Continuous (fun x : X ↦ f (x, y)) ∧ ∀ i : ℕ, f (d i, y) = s i y) := by
  let B : Set Y := {y : Y | ¬ Continuous (fun x : X ↦ f (x, y)) ∨ ∃ i : ℕ, f (d i, y) ≠ s i y}
  have hB_null : ν B = 0 := by
    rw [← compl_mem_ae_iff]
    filter_upwards [hcont, hae_s] with y hy_cont hy_s
    simp only [B, mem_compl_iff, mem_ofPred_eq, not_or, not_not, not_exists]
    exact ⟨hy_cont, hy_s⟩
  refine ⟨toMeasurable ν B, measurableSet_toMeasurable ν B, ?_, fun y hy ↦ ?_⟩
  · rw [measure_toMeasurable, hB_null]
  · have hyB : y ∉ B := fun h ↦ hy (subset_toMeasurable ν B h)
    simpa only [B, mem_ofPred_eq, not_or, not_not, not_exists] using hyB

/-- **Almost-everywhere continuous Carathéodory modification from $\nu$-a.e. measurable dense
sections.** If $x \mapsto f(x, y)$ is continuous for $\nu$-almost every $y \in Y$ and
$y \mapsto f(d_i, y)$ is $\nu$-almost-everywhere measurable along a dense sequence
$d : \mathbb{N} \to X$, then there exists a genuinely jointly measurable map
$g : X \times Y \to Z$ that is $\nu$-almost-everywhere indistinguishable from $f$, i.e.
$\forall^{\mathrm{m}} y \;\partial\nu,\; \forall x \in X,\; g(x, y) = f(x, y)$. -/
theorem exists_measurable_eq_ae_of_ae_continuous_of_aemeasurable_denseSeq {X Y Z : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] {ν : Measure Y} [TopologicalSpace Z] [PseudoMetrizableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {f : X × Y → Z} {d : ℕ → X} (hd : DenseRange d)
    (hcont : ∀ᵐ y ∂ν, Continuous (fun x : X ↦ f (x, y)))
    (hmeas : ∀ i : ℕ, AEMeasurable (fun y : Y ↦ f (d i, y)) ν) :
    ∃ g : X × Y → Z, Measurable g ∧ ∀ᵐ y ∂ν, ∀ x : X, g (x, y) = f (x, y) := by
  classical
  let s : ℕ → Y → Z := fun i ↦ (hmeas i).mk (fun y ↦ f (d i, y))
  obtain ⟨N, hN_meas, hN_null, hN_good⟩ :=
    exists_measurableSet_null_modification (s := s) hcont
      (ae_all_iff.mpr fun i ↦ (hmeas i).ae_eq_mk)
  let g : X × Y → Z := fun p ↦ if p.2 ∈ N then s 0 p.2 else f p
  have hg_cont : ∀ y : Y, Continuous (fun x : X ↦ g (x, y)) := fun y ↦ by
    by_cases hy : y ∈ N
    · simpa only [g, hy, ↓reduceIte] using continuous_const
    · simpa only [g, hy, ↓reduceIte] using (hN_good y hy).1
  have hg_meas : ∀ i : ℕ, Measurable (fun y : Y ↦ g (d i, y)) := fun i ↦ by
    have heq : (fun y : Y ↦ g (d i, y)) = N.piecewise (s 0) (s i) := by
      ext y
      by_cases hy : y ∈ N
      · simp [g, hy]
      · simp [g, hy, (hN_good y hy).2 i]
    rw [heq]
    exact Measurable.piecewise hN_meas (hmeas 0).measurable_mk (hmeas i).measurable_mk
  refine ⟨g, measurable_of_continuous_left_of_measurable_denseSeq hd hg_cont hg_meas, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr hN_null] with y hy x
  exact ite_eq_right hy

/-- **Almost-everywhere continuous Carathéodory modification from measurable dense sections.**
If $x \mapsto f(x, y)$ is continuous for $\nu$-almost every $y \in Y$ and $y \mapsto f(d_i, y)$ is
measurable along a dense sequence $d : \mathbb{N} \to X$, then there exists a jointly measurable
map $g : X \times Y \to Z$ such that $\forall^{\mathrm{m}} y \;\partial\nu,\; \forall x \in X,\;
g(x, y) = f(x, y)$. -/
theorem exists_measurable_eq_ae_of_ae_continuous_of_measurable_denseSeq {X Y Z : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] {ν : Measure Y} [TopologicalSpace Z] [PseudoMetrizableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {f : X × Y → Z} {d : ℕ → X} (hd : DenseRange d)
    (hcont : ∀ᵐ y ∂ν, Continuous (fun x : X ↦ f (x, y)))
    (hmeas : ∀ i : ℕ, Measurable (fun y : Y ↦ f (d i, y))) :
    ∃ g : X × Y → Z, Measurable g ∧ ∀ᵐ y ∂ν, ∀ x : X, g (x, y) = f (x, y) :=
  exists_measurable_eq_ae_of_ae_continuous_of_aemeasurable_denseSeq hd hcont fun i ↦
    (hmeas i).aemeasurable

/-- **Almost-everywhere continuous strongly measurable Carathéodory modification.**
For an arbitrary pseudometrizable target $Z$ (without Borel or second-countability assumptions),
if $x \mapsto f(x, y)$ is continuous for $\nu$-almost every $y \in Y$ and $y \mapsto f(d_i, y)$ is
$\nu$-almost-everywhere strongly measurable along a dense sequence $d : \mathbb{N} \to X$, then
there exists a jointly strongly measurable map $g : X \times Y \to Z$ satisfying
$\forall^{\mathrm{m}} y \;\partial\nu,\; \forall x \in X,\; g(x, y) = f(x, y)$. -/
theorem exists_stronglyMeasurable_eq_ae_of_ae_continuous_denseSeq
    {X Y Z : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace Y] {ν : Measure Y} [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] {f : X × Y → Z} {d : ℕ → X} (hd : DenseRange d)
    (hcont : ∀ᵐ y ∂ν, Continuous (fun x : X ↦ f (x, y)))
    (hmeas : ∀ i : ℕ, AEStronglyMeasurable (fun y : Y ↦ f (d i, y)) ν) :
    ∃ g : X × Y → Z, StronglyMeasurable g ∧ ∀ᵐ y ∂ν, ∀ x : X, g (x, y) = f (x, y) := by
  classical
  let s : ℕ → Y → Z := fun i ↦ (hmeas i).mk (fun y ↦ f (d i, y))
  obtain ⟨N, hN_meas, hN_null, hN_good⟩ :=
    exists_measurableSet_null_modification (s := s) hcont
      (ae_all_iff.mpr fun i ↦ (hmeas i).ae_eq_mk)
  let g : X × Y → Z := fun p ↦ if p.2 ∈ N then s 0 p.2 else f p
  have hg_cont : ∀ y : Y, Continuous (fun x : X ↦ g (x, y)) := fun y ↦ by
    by_cases hy : y ∈ N
    · simpa only [g, hy, ↓reduceIte] using continuous_const
    · simpa only [g, hy, ↓reduceIte] using (hN_good y hy).1
  have hg_meas : ∀ i : ℕ, StronglyMeasurable (fun y : Y ↦ g (d i, y)) := fun i ↦ by
    have heq : (fun y : Y ↦ g (d i, y)) = N.piecewise (s 0) (s i) := by
      ext y
      by_cases hy : y ∈ N
      · simp [g, hy]
      · simp [g, hy, (hN_good y hy).2 i]
    rw [heq]
    exact (hmeas 0).stronglyMeasurable_mk.piecewise hN_meas (hmeas i).stronglyMeasurable_mk
  refine ⟨g,
    stronglyMeasurable_of_continuous_left_of_stronglyMeasurable_denseSeq hd hg_cont hg_meas, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr hN_null] with y hy x
  exact ite_eq_right hy

/-- Fiberwise $\nu$-almost-everywhere indistinguishability implies $(\mu \otimes \nu)$-almost-
everywhere equality for every measure $\mu$ on $X$. -/
theorem ae_prod_eq_of_ae_forall_eq {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {ν : Measure Y} {g f : X × Y → Z}
    (h : ∀ᵐ y ∂ν, ∀ x : X, g (x, y) = f (x, y)) :
    g =ᵐ[μ.prod ν] f :=
  ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae h).mono fun p hp ↦ hp p.1

/-- Product $(\mu \otimes \nu)$-almost-everywhere measurability from $\nu$-almost-everywhere
spatial continuity and $\nu$-almost-everywhere measurability along a dense sequence. -/
theorem aemeasurable_of_ae_continuous_of_aemeasurable_denseSeq {X Y Z : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z] {f : X × Y → Z} {d : ℕ → X}
    (hd : DenseRange d) (hcont : ∀ᵐ y ∂ν, Continuous (fun x : X ↦ f (x, y)))
    (hmeas : ∀ i : ℕ, AEMeasurable (fun y : Y ↦ f (d i, y)) ν) :
    AEMeasurable f (μ.prod ν) := by
  obtain ⟨g, hg_meas, hgf⟩ :=
    exists_measurable_eq_ae_of_ae_continuous_of_aemeasurable_denseSeq hd hcont hmeas
  exact ⟨g, hg_meas, (ae_prod_eq_of_ae_forall_eq μ hgf).symm⟩

/-- Product $(\mu \otimes \nu)$-almost-everywhere measurability from $\nu$-almost-everywhere
spatial continuity and measurability along a dense sequence. -/
theorem aemeasurable_of_ae_continuous_of_measurable_denseSeq {X Y Z : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z] {f : X × Y → Z} {d : ℕ → X}
    (hd : DenseRange d) (hcont : ∀ᵐ y ∂ν, Continuous (fun x : X ↦ f (x, y)))
    (hmeas : ∀ i : ℕ, Measurable (fun y : Y ↦ f (d i, y))) :
    AEMeasurable f (μ.prod ν) :=
  aemeasurable_of_ae_continuous_of_aemeasurable_denseSeq hd hcont fun i ↦ (hmeas i).aemeasurable

/-- Product $(\mu \otimes \nu)$-null measurability from $\nu$-almost-everywhere spatial continuity
and measurability along a dense sequence. -/
theorem nullMeasurable_of_ae_continuous_of_measurable_denseSeq {X Y Z : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z] {f : X × Y → Z} {d : ℕ → X}
    (hd : DenseRange d) (hcont : ∀ᵐ y ∂ν, Continuous (fun x : X ↦ f (x, y)))
    (hmeas : ∀ i : ℕ, Measurable (fun y : Y ↦ f (d i, y))) :
    NullMeasurable f (μ.prod ν) :=
  (aemeasurable_of_ae_continuous_of_measurable_denseSeq hd hcont hmeas).nullMeasurable

/-- Product $(\mu \otimes \nu)$-null measurability from $\nu$-almost-everywhere spatial continuity
and $\nu$-null measurability along a dense sequence. -/
theorem nullMeasurable_of_ae_continuous_of_nullMeasurable_denseSeq {X Y Z : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z] {f : X × Y → Z} {d : ℕ → X}
    (hd : DenseRange d) (hcont : ∀ᵐ y ∂ν, Continuous (fun x : X ↦ f (x, y)))
    (hmeas : ∀ i : ℕ, NullMeasurable (fun y : Y ↦ f (d i, y)) ν) :
    NullMeasurable f (μ.prod ν) := by
  let f' : X × NullMeasurableSpace Y ν → Z := fun p ↦ f (p.1, p.2)
  have hcont' : ∀ᵐ y : NullMeasurableSpace Y ν ∂ν.completion,
      Continuous (fun x : X ↦ f' (x, y)) := by
    rwa [Measure.ae_completion]
  obtain ⟨g, hg_meas, hgf⟩ :=
    exists_measurable_eq_ae_of_ae_continuous_of_measurable_denseSeq (f := f') hd hcont'
      (fun i ↦ (hmeas i).measurable')
  let g₀ : X × Y → Z := fun p ↦ g (p.1, p.2)
  have hgf' : ∀ᵐ y ∂ν, ∀ x : X, g₀ (x, y) = f (x, y) := by
    rwa [Measure.ae_completion] at hgf
  let φ : NullMeasurableSpace (X × Y) (μ.prod ν) → X × NullMeasurableSpace Y ν :=
    fun p ↦ (p.1, p.2)
  have hφ : Measurable φ :=
    Measurable.prodMk measurable_fst.nullMeasurable
      (fun _ (hB : NullMeasurableSet _ ν) ↦
        hB.preimage (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)))
  have hg_null : NullMeasurable g₀ (μ.prod ν) := hg_meas.comp hφ
  exact hg_null.congr (ae_prod_eq_of_ae_forall_eq μ hgf')

/-- Product $(\mu \otimes \nu)$-almost-everywhere strong measurability from $\nu$-almost-everywhere
spatial continuity and $\nu$-almost-everywhere strong measurability along a dense sequence. -/
theorem aestronglyMeasurable_of_ae_continuous_of_aestronglyMeasurable_denseSeq {X Y Z : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] {f : X × Y → Z} {d : ℕ → X} (hd : DenseRange d)
    (hcont : ∀ᵐ y ∂ν, Continuous (fun x : X ↦ f (x, y)))
    (hmeas : ∀ i : ℕ, AEStronglyMeasurable (fun y : Y ↦ f (d i, y)) ν) :
    AEStronglyMeasurable f (μ.prod ν) := by
  obtain ⟨g, hg_sm, hgf⟩ :=
    exists_stronglyMeasurable_eq_ae_of_ae_continuous_denseSeq
      hd hcont hmeas
  exact ⟨g, hg_sm, (ae_prod_eq_of_ae_forall_eq μ hgf).symm⟩

/-- Product $(\mu \otimes \nu)$-almost-everywhere strong measurability into a second-countable
pseudometrizable space with measurable open sets from $\nu$-almost-everywhere spatial continuity
and measurability along a dense sequence. -/
theorem aestronglyMeasurable_of_ae_continuous_of_measurable_denseSeq {X Y Z : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {f : X × Y → Z} {d : ℕ → X} (hd : DenseRange d)
    (hcont : ∀ᵐ y ∂ν, Continuous (fun x : X ↦ f (x, y)))
    (hmeas : ∀ i : ℕ, Measurable (fun y : Y ↦ f (d i, y))) :
    AEStronglyMeasurable f (μ.prod ν) :=
  aestronglyMeasurable_of_ae_continuous_of_aestronglyMeasurable_denseSeq hd hcont fun i ↦
    (hmeas i).stronglyMeasurable.aestronglyMeasurable

end AECaratheodoryModification

/-! ### Non-Borel Sharpness Counterexample on $[0, 1] \times [0, 1]$ (under standard Lean axioms) -/

section SharpnessCounterexample

/-- On any second-countable Borel space $\alpha$, the Borel $\sigma$-algebra has cardinality at
most the continuum $\mathfrak{c} = 2^{\aleph_0}$. -/
theorem cardinal_measurableSet_le_continuum_of_secondCountableTopology (α : Type*)
    [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] :
    #{s : Set α | MeasurableSet s} ≤ 𝔠 := by
  have hgen : (‹MeasurableSpace α› : MeasurableSpace α) =
      MeasurableSpace.generateFrom (TopologicalSpace.countableBasis α) :=
    BorelSpace.measurable_eq.trans (TopologicalSpace.isBasis_countableBasis α).borel_eq_generateFrom
  have hcard_basis : #(TopologicalSpace.countableBasis α) ≤ 𝔠 := by
    have : Countable (TopologicalSpace.countableBasis α) :=
      (TopologicalSpace.countable_countableBasis α).to_subtype
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
  rw [hgen]
  exact MeasurableSpace.cardinal_measurableSet_le_continuum hcard_basis

/-- **Lebesgue-null non-Borel subset of $[0, 1]$. (under standard Lean axioms)** Because the
  middle-thirds Cantor set
$C \subseteq [0, 1]$ has cardinality $\mathfrak{c}$ and Lebesgue measure $0$, its power set has
cardinality $2^{\mathfrak{c}} > \mathfrak{c} \ge \#\mathcal{B}([0, 1])$, producing a subset
$S \subseteq [0, 1]$ of restricted Lebesgue probability measure $0$ (hence null measurable) that is
not Borel measurable. -/
theorem exists_subset_unitInterval_measure_zero_not_measurableSet :
    ∃ S : Set unitInterval,
      (volume : Measure unitInterval) S = 0 ∧
      NullMeasurableSet S (volume : Measure unitInterval) ∧
      ¬ MeasurableSet S := by
  let C₀ : Set unitInterval := Subtype.val ⁻¹' cantorSet
  have eC : C₀ ≃ cantorSet :=
    { toFun := fun y ↦ ⟨(y.val : ℝ), y.property⟩
      invFun := fun x ↦ ⟨⟨x.val, cantorSet_subset_unitInterval x.property⟩, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_C₀ : #C₀ = 𝔠 := by
    rw [Cardinal.mk_congr (eC.trans cantorSetEquivNatToBool)]
    simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_uzero,
      Cardinal.two_power_aleph0]
  have hvol : ∀ A : Set C₀, (volume : Measure unitInterval) (Subtype.val '' A) = 0 := fun A ↦ by
    rw [unitInterval.volume_apply]
    refine measure_mono_null (fun x hx ↦ ?_) TauCeti.volume_cantorSet
    rcases hx with ⟨u, ⟨v, _, rfl⟩, rfl⟩
    exact v.property
  by_contra! hall
  have h_all_meas : ∀ A : Set C₀, MeasurableSet (Subtype.val '' A : Set unitInterval) := fun A ↦
    hall (Subtype.val '' A) (hvol A) (.of_null (hvol A))
  let Φ : Set C₀ → {s : Set unitInterval | MeasurableSet s} :=
    fun A ↦ ⟨Subtype.val '' A, h_all_meas A⟩
  have hΦ_inj : Function.Injective Φ := fun A₁ A₂ hEq ↦
    Subtype.val_injective.image_injective (Subtype.mk.inj hEq)
  have hle : #(Set C₀) ≤ #{s : Set unitInterval | MeasurableSet s} :=
    Cardinal.mk_le_of_injective hΦ_inj
  rw [Cardinal.mk_set, hcard_C₀] at hle
  exact (Cardinal.cantor 𝔠).not_ge
    (hle.trans (cardinal_measurableSet_le_continuum_of_secondCountableTopology unitInterval))

/-- There exists a countable dense sequence $d : \mathbb{N} \to [0, 1]$ consisting entirely of
rational points ($\neg\,\mathrm{Irrational}(d_i)$ for every $i \in \mathbb{N}$). -/
theorem exists_denseSeq_unitInterval_not_irrational :
    ∃ d : ℕ → unitInterval, DenseRange d ∧ ∀ i : ℕ, ¬ Irrational (d i : ℝ) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let q : ℕ → ℚ := fun i ↦ max 0 (min 1 (e i))
  have hq_mem : ∀ i : ℕ, ((q i : ℚ) : ℝ) ∈ unitInterval := fun i ↦
    ⟨by exact_mod_cast le_max_left 0 _,
      by exact_mod_cast max_le zero_le_one (min_le_left 1 (e i))⟩
  let d : ℕ → unitInterval := fun i ↦ ⟨(q i : ℝ), hq_mem i⟩
  refine ⟨d, Metric.denseRange_iff.mpr fun x ε hε ↦ ?_, fun i ↦ (q i).not_irrational⟩
  let a : ℝ := max 0 ((x : ℝ) - ε / 2)
  let b : ℝ := min 1 ((x : ℝ) + ε / 2)
  have hx₀ : 0 ≤ (x : ℝ) := x.property.1
  have hx₁ : (x : ℝ) ≤ 1 := x.property.2
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
  have hr₀ : (0 : ℚ) ≤ r := (Rat.cast_nonneg (K := ℝ)).mp ((le_max_left 0 _).trans har.le)
  have hr₁ : r ≤ 1 :=
    (Rat.cast_le (K := ℝ)).mp ((hrb.le.trans (min_le_left 1 _)).trans_eq Rat.cast_one.symm)
  obtain ⟨i, hi⟩ := he r
  refine ⟨i, ?_⟩
  have hqi : q i = r := by simp only [q, hi, min_eq_right hr₁, max_eq_right hr₀]
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(x : ℝ) - (q i : ℝ)| < ε
  rw [hqi]
  have hlow : (x : ℝ) - ε / 2 < (r : ℝ) := (le_max_right 0 _).trans_lt har
  have hhigh : (r : ℝ) < (x : ℝ) + ε / 2 := hrb.trans_le (min_le_right 1 _)
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- **Positive non-vacuity witness on $[0, 1] \times [0, 1]$.** The addition map
$f(x, y) = x + y$ on $[0, 1] \times [0, 1]$ satisfies $\mu_{01}$-almost-everywhere (in fact
everywhere) left continuity, dense-sequence section measurability, and genuine product-Borel
measurability. -/
theorem exists_measurable_of_ae_continuous_of_measurable_denseSeq_unitInterval :
    ∃ f : unitInterval × unitInterval → ℝ,
      (∀ᵐ y ∂(volume : Measure unitInterval), Continuous (fun x : unitInterval ↦ f (x, y))) ∧
      (∃ d : ℕ → unitInterval, DenseRange d ∧
        ∀ i : ℕ, Measurable (fun y : unitInterval ↦ f (d i, y))) ∧
      Measurable f ∧ f (0, 0) ≠ f (1, 1) := by
  obtain ⟨d, hd, _⟩ := exists_denseSeq_unitInterval_not_irrational
  have hcont : ∀ y : unitInterval, Continuous (fun x : unitInterval ↦ (x : ℝ) + (y : ℝ)) :=
    fun _ ↦ continuous_subtypeVal.add continuous_const
  have hmeas : ∀ i : ℕ, Measurable (fun y : unitInterval ↦ (d i : ℝ) + (y : ℝ)) :=
    fun _ ↦ measurable_const.add measurable_subtypeVal
  exact ⟨fun p ↦ (p.1 : ℝ) + (p.2 : ℝ), Eventually.of_forall hcont, ⟨d, hd, hmeas⟩,
    measurable_of_continuous_left_of_measurable_denseSeq hd hcont hmeas, by norm_num⟩

/-- **Sharpness counterexample (under standard Lean axioms) refuting literal Borel measurability
  under $\nu$-a.e.
continuity.** On the compact Polish probability space $([0, 1], \mu_{01})$ (where
$\mu_{01} = \mathrm{Leb}|_{[0, 1]}$ satisfies `IsProbabilityMeasure`, `CompactSpace`,
`SeparableSpace`, `MetricSpace`, and `BorelSpace`), there exists $f : [0, 1] \times [0, 1] \to
\mathbb{R}$ such that:
1. $x \mapsto f(x, y)$ is continuous for $\mu_{01}$-almost every $y \in [0, 1]$;
2. there is a dense sequence $d : \mathbb{N} \to [0, 1]$ along which every section
   $y \mapsto f(d_i, y)$ is Borel measurable;
3. $f$ is $(\mu_{01} \otimes \mu_{01})$-null measurable (and hence $(\mu_{01} \otimes \mu_{01})$-
   almost-everywhere measurable and almost-everywhere strongly measurable);
4. $f$ is **not** Borel measurable on $[0, 1] \times [0, 1]$. -/
theorem exists_not_measurable_of_ae_continuous_of_measurable_denseSeq :
    ∃ f : unitInterval × unitInterval → ℝ,
      (∀ᵐ y ∂(volume : Measure unitInterval), Continuous (fun x : unitInterval ↦ f (x, y))) ∧
      (∃ d : ℕ → unitInterval, DenseRange d ∧
        ∀ i : ℕ, Measurable (fun y : unitInterval ↦ f (d i, y))) ∧
      NullMeasurable f ((volume : Measure unitInterval).prod (volume : Measure unitInterval)) ∧
      ¬ Measurable f := by
  classical
  obtain ⟨S, hS_zero, _, hS_not_meas⟩ := exists_subset_unitInterval_measure_zero_not_measurableSet
  obtain ⟨d, hd, hd_rat⟩ := exists_denseSeq_unitInterval_not_irrational
  have hxStar_mem : Real.sqrt 2 / 2 ∈ unitInterval := by
    refine ⟨by positivity, (div_le_one zero_lt_two).mpr ?_⟩
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
  let xStar : unitInterval := ⟨Real.sqrt 2 / 2, hxStar_mem⟩
  have hxStar_irr : Irrational (xStar : ℝ) :=
    irrational_sqrt_two.div_natCast (by norm_num : (2 : ℕ) ≠ 0)
  have hd_ne : ∀ i : ℕ, d i ≠ xStar := fun i hEq ↦
    hd_rat i (congrArg Subtype.val hEq ▸ hxStar_irr)
  let f : unitInterval × unitInterval → ℝ :=
    fun p ↦ if p.1 = xStar ∧ p.2 ∈ S then 1 else 0
  have hcont : ∀ᵐ y ∂(volume : Measure unitInterval),
      Continuous (fun x : unitInterval ↦ f (x, y)) := by
    filter_upwards [compl_mem_ae_iff.mpr hS_zero] with y hy
    have hzero : (fun x : unitInterval ↦ f (x, y)) = fun _ ↦ (0 : ℝ) := by
      ext x
      exact ite_eq_right fun h ↦ hy h.2
    rw [hzero]
    exact continuous_const
  have hmeas_d : ∀ i : ℕ, Measurable (fun y : unitInterval ↦ f (d i, y)) := fun i ↦ by
    have hzero : (fun y : unitInterval ↦ f (d i, y)) = fun _ ↦ (0 : ℝ) := by
      ext y
      exact ite_eq_right fun h ↦ hd_ne i h.1
    rw [hzero]
    exact measurable_const
  have hnull :
      NullMeasurable f ((volume : Measure unitInterval).prod (volume : Measure unitInterval)) :=
    nullMeasurable_of_ae_continuous_of_measurable_denseSeq hd hcont hmeas_d
  have hnot_meas : ¬ Measurable f := fun hf ↦ by
    have hslice : Measurable (fun y : unitInterval ↦ f (xStar, y)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    have hpre : (fun y : unitInterval ↦ f (xStar, y)) ⁻¹' ({1} : Set ℝ) = S := by
      ext y
      simp only [f, mem_preimage, mem_singleton_iff, true_and, ite_eq_left_iff, zero_ne_one,
        imp_false, not_not]
    exact hS_not_meas (hpre ▸ hslice (measurableSet_singleton (1 : ℝ)))
  exact ⟨f, hcont, ⟨d, hd, hmeas_d⟩, hnull, hnot_meas⟩

end SharpnessCounterexample

end MeasureTheory
