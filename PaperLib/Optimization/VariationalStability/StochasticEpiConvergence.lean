module

public import PaperLib.Optimization.Convex.ParametricStability.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stochastic Lower Epi-Convergence and Argmin Consistency

This module develops lower semicontinuous approximation in probability and stochastic
epi-convergence for sample-based optimization problems on topological and pseudometric spaces,
following Vogel and Lachout (2003, Parts I and II) and Rockafellar and Wets (2009, Chapter 7).

## Main declarations

- **Scalar lower approximation in probability**: `VariationalAnalysis.TendstoLowerInProb`,
  `VariationalAnalysis.tendstoLowerInProb_def`, `VariationalAnalysis.tendstoLowerInProb_iff`,
  `VariationalAnalysis.tendstoLowerInProb_iff_lt`,
  `VariationalAnalysis.tendstoLowerInProb_of_tendstoInMeasure`,
  `VariationalAnalysis.TendstoLowerInProb.mono_ae`,
  `VariationalAnalysis.TendstoLowerInProb.add`.
- **Pointwise and setwise lower approximation in probability**:
  `VariationalAnalysis.TendstoLowerInProbAt`, `VariationalAnalysis.tendstoLowerInProbAt_iff_ball`,
  `VariationalAnalysis.tendstoLowerInProbAt_iff_csInf_ball`,
  `VariationalAnalysis.TendstoLowerInProbOn`,
  `VariationalAnalysis.bddBelow_image_of_lowerSemicontinuousOn`,
  `VariationalAnalysis.tendstoLowerInProbOn_iff_csInf`.
- **Argmin attainment and variational convergence** (using canonical `Optimization.argminOn`):
  `VariationalAnalysis.isCompact_argminOn`, `VariationalAnalysis.nonempty_argminOn`,
  `VariationalAnalysis.csInf_image_eq_of_mem_argminOn`,
  `VariationalAnalysis.exists_mem_argminOn_dist_eq_infDist`,
  `VariationalAnalysis.tendstoLowerInProbAt_of_localInf`,
  `VariationalAnalysis.tendstoLowerInProbOn_of_forall_at`,
  `VariationalAnalysis.tendsto_measure_infDist_argminOn_gt_zero_of_approx`,
  `VariationalAnalysis.tendsto_measure_infDist_argminOn_gt_zero`,
  `VariationalAnalysis.tendsto_measure_infDist_argminOn_gt_zero_of_tendstoInMeasure`,
  `VariationalAnalysis.tendsto_measureReal_infDist_argminOn_gt_zero`,
  `VariationalAnalysis.tendstoInMeasure_sInf_of_tendstoLowerInProbOn`,
  `VariationalAnalysis.tendstoInMeasure_sInf_of_tendstoInMeasure`.
- **Uniform base case and concrete witnesses**:
  `VariationalAnalysis.tendstoLowerInProbOn_of_uniform_tendstoInMeasure`,
  `VariationalAnalysis.tendstoLowerInProbOn_real_pos_witness`,
  `VariationalAnalysis.exists_tendstoLowerInProbOn_not_argmin_consistent`.

## References

* Vrishabh Patil, Kara Hoppe, Yonatan Mintz, *Applications of 0-1 Neural Networks in
  Prescription and Prediction*, arXiv:2402.18851 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory PaperLib Set Topology
open scoped ENNReal

namespace VariationalAnalysis

private lemma tendsto_measure_zero_of_ae_subset {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {A B : ι → Set Ω}
    (hsub : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ω ∈ A i → ω ∈ B i)
    (hB : Tendsto (fun i ↦ μ (B i)) l (𝓝 0)) :
    Tendsto (fun i ↦ μ (A i)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ ↦ bot_le) (hsub.mono fun _ h ↦ measure_mono_ae h)

private lemma tendsto_measure_zero_of_ae_subset_union {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {A B C : ι → Set Ω}
    (hsub : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ω ∈ A i → ω ∈ B i ∨ ω ∈ C i)
    (hB : Tendsto (fun i ↦ μ (B i)) l (𝓝 0))
    (hC : Tendsto (fun i ↦ μ (C i)) l (𝓝 0)) :
    Tendsto (fun i ↦ μ (A i)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hB.add hC)
    (Eventually.of_forall fun _ ↦ bot_le)
    (hsub.mono fun i h ↦
      (measure_mono_ae (h.mono fun _ hω ↦ hω)).trans (measure_union_le (B i) (C i)))

private lemma tendsto_measure_zero_of_ae_subset_union3 {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {A B C D : ι → Set Ω}
    (hsub : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ω ∈ A i → ω ∈ B i ∨ ω ∈ C i ∨ ω ∈ D i)
    (hB : Tendsto (fun i ↦ μ (B i)) l (𝓝 0))
    (hC : Tendsto (fun i ↦ μ (C i)) l (𝓝 0))
    (hD : Tendsto (fun i ↦ μ (D i)) l (𝓝 0)) :
    Tendsto (fun i ↦ μ (A i)) l (𝓝 0) :=
  tendsto_measure_zero_of_ae_subset_union hsub hB
    (tendsto_measure_zero_of_ae_subset_union
      (Eventually.of_forall fun i ↦ ae_of_all μ fun _ (h : _ ∈ C i ∪ D i) ↦ h) hC hD)

private lemma tendsto_measure_upper_of_tendstoInMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ι → Ω → ℝ} {l : Filter ι} {c : ℝ}
    (h : TendstoInMeasure μ ξ l (fun _ ↦ c)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ μ {ω | c + δ ≤ ξ i ω}) l (𝓝 0) := by
  refine tendsto_measure_zero_of_ae_subset ?_ (tendstoInMeasure_iff_dist.mp h δ hδ)
  refine Eventually.of_forall fun i ↦ ae_of_all μ fun ω (hω : c + δ ≤ ξ i ω) ↦ ?_
  change δ ≤ dist (ξ i ω) c
  rw [Real.dist_eq]
  exact (le_abs_self _).trans' (by linarith)

/-! ### 1. Scalar Lower Approximation in Probability -/

section ScalarLowerInProb

/-- A family of real-valued random variables `ξ` approximates `ξ₀` from below in `μ`-measure
along `l` if for every `δ > 0`, `μ {ω | ξ i ω ≤ ξ₀ ω - δ}` converges to `0` along `l`. -/
def TendstoLowerInProb {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ξ : ι → Ω → ℝ)
    (l : Filter ι) (ξ₀ : Ω → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ μ {ω | ξ i ω ≤ ξ₀ ω - δ}) l (𝓝 0)

/-- Definitional equality for `TendstoLowerInProb`. -/
theorem tendstoLowerInProb_def {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ι → Ω → ℝ) (l : Filter ι) (ξ₀ : Ω → ℝ) :
    TendstoLowerInProb μ ξ l ξ₀ =
      (∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ μ {ω | ξ i ω ≤ ξ₀ ω - δ}) l (𝓝 0)) := by
  rfl

/-- Logical characterization of `TendstoLowerInProb`. -/
@[simp, grind =]
theorem tendstoLowerInProb_iff {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ι → Ω → ℝ} {l : Filter ι} {ξ₀ : Ω → ℝ} :
    TendstoLowerInProb μ ξ l ξ₀ ↔
      ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ μ {ω | ξ i ω ≤ ξ₀ ω - δ}) l (𝓝 0) :=
  Iff.rfl

/-- Strict-inequality characterization of `TendstoLowerInProb`. -/
theorem tendstoLowerInProb_iff_lt {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ι → Ω → ℝ} {l : Filter ι} {ξ₀ : Ω → ℝ} :
    TendstoLowerInProb μ ξ l ξ₀ ↔
      ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ μ {ω | ξ i ω < ξ₀ ω - δ}) l (𝓝 0) := by
  refine ⟨fun h δ hδ ↦ ?_, fun h δ hδ ↦ ?_⟩
  · refine tendsto_measure_zero_of_ae_subset ?_ (h δ hδ)
    exact Eventually.of_forall fun i ↦ ae_of_all μ fun ω (hω : ξ i ω < ξ₀ ω - δ) ↦ hω.le
  · refine tendsto_measure_zero_of_ae_subset ?_ (h (δ / 2) (half_pos hδ))
    exact Eventually.of_forall fun i ↦ ae_of_all μ fun ω (hω : ξ i ω ≤ ξ₀ ω - δ) ↦ by
      change ξ i ω < ξ₀ ω - δ / 2
      linarith

/-- Convergence in measure implies lower approximation in probability. -/
theorem tendstoLowerInProb_of_tendstoInMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ι → Ω → ℝ} {l : Filter ι} {ξ₀ : Ω → ℝ}
    (h : TendstoInMeasure μ ξ l ξ₀) : TendstoLowerInProb μ ξ l ξ₀ := by
  intro δ hδ
  refine tendsto_measure_zero_of_ae_subset ?_ (tendstoInMeasure_iff_dist.mp h δ hδ)
  refine Eventually.of_forall fun i ↦ ae_of_all μ fun ω (hω : ξ i ω ≤ ξ₀ ω - δ) ↦ ?_
  change δ ≤ dist (ξ i ω) (ξ₀ ω)
  rw [Real.dist_eq, abs_sub_comm]
  exact (le_abs_self _).trans' (by linarith)

/-- Pointwise a.e. domination preserves lower approximation in probability. -/
theorem TendstoLowerInProb.mono_ae {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ η : ι → Ω → ℝ} {l : Filter ι} {ξ₀ : Ω → ℝ}
    (hξ : TendstoLowerInProb μ ξ l ξ₀) (h_le : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ξ i ω ≤ η i ω) :
    TendstoLowerInProb μ η l ξ₀ := by
  intro δ hδ
  refine tendsto_measure_zero_of_ae_subset ?_ (hξ δ hδ)
  filter_upwards [h_le] with i hi
  filter_upwards [hi] with ω hω hη
  exact hω.trans hη

/-- Lower approximation in probability is closed under pointwise addition. -/
theorem TendstoLowerInProb.add {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ η : ι → Ω → ℝ} {l : Filter ι} {ξ₀ η₀ : Ω → ℝ}
    (hξ : TendstoLowerInProb μ ξ l ξ₀) (hη : TendstoLowerInProb μ η l η₀) :
    TendstoLowerInProb μ (fun i ω ↦ ξ i ω + η i ω) l (fun ω ↦ ξ₀ ω + η₀ ω) := by
  intro δ hδ
  refine tendsto_measure_zero_of_ae_subset_union ?_
    (hξ (δ / 2) (half_pos hδ)) (hη (δ / 2) (half_pos hδ))
  refine Eventually.of_forall fun i ↦ ae_of_all μ fun ω (hω : ξ i ω + η i ω ≤ ξ₀ ω + η₀ ω - δ) ↦ ?_
  change ξ i ω ≤ ξ₀ ω - δ / 2 ∨ η i ω ≤ η₀ ω - δ / 2
  by_contra! hnot
  linarith

end ScalarLowerInProb

/-! ### 2. Pointwise and Setwise Lower Approximation in Probability -/

section PointwiseAndSetwise

/-- Pointwise lower approximation in probability of `Φ` by `Φn` on `S` at `x`: for every `δ > 0`,
there exists a neighborhood `U ∈ 𝓝[S] x` such that `μ {ω | ∃ u ∈ U, Φn i ω u < Φ x - δ} → 0`
along `l`. Using strict existential violation avoids totalized `sInf` defaults on unbounded
fibers. -/
def TendstoLowerInProbAt {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    (μ : Measure Ω) (Φn : ι → Ω → X → ℝ) (l : Filter ι) (Φ : X → ℝ) (S : Set X)
    (x : X) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ U ∈ 𝓝[S] x, Tendsto (fun i ↦ μ {ω | ∃ u ∈ U, Φn i ω u < Φ x - δ}) l (𝓝 0)

/-- Definitional equality for `TendstoLowerInProbAt`. -/
theorem tendstoLowerInProbAt_def {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    (μ : Measure Ω) (Φn : ι → Ω → X → ℝ) (l : Filter ι) (Φ : X → ℝ) (S : Set X) (x : X) :
    TendstoLowerInProbAt μ Φn l Φ S x =
      (∀ δ : ℝ, 0 < δ → ∃ U ∈ 𝓝[S] x,
        Tendsto (fun i ↦ μ {ω | ∃ u ∈ U, Φn i ω u < Φ x - δ}) l (𝓝 0)) := by
  rfl

/-- Logical characterization of `TendstoLowerInProbAt`. -/
@[simp, grind =]
theorem tendstoLowerInProbAt_iff {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ} {S : Set X} {x : X} :
    TendstoLowerInProbAt μ Φn l Φ S x ↔
      ∀ δ : ℝ, 0 < δ → ∃ U ∈ 𝓝[S] x,
        Tendsto (fun i ↦ μ {ω | ∃ u ∈ U, Φn i ω u < Φ x - δ}) l (𝓝 0) :=
  Iff.rfl

/-- Metric-ball characterization of `TendstoLowerInProbAt` in a pseudometric space. -/
theorem tendstoLowerInProbAt_iff_ball {Ω ι X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ} {S : Set X} {x : X} :
    TendstoLowerInProbAt μ Φn l Φ S x ↔
      ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
        Tendsto (fun i ↦ μ {ω | ∃ u ∈ S ∩ Metric.ball x ε, Φn i ω u < Φ x - δ}) l (𝓝 0) := by
  refine ⟨fun h δ hδ ↦ ?_, fun h δ hδ ↦ ?_⟩
  · obtain ⟨U, hU, hlim⟩ := h δ hδ
    rw [Metric.mem_nhdsWithin_iff] at hU
    obtain ⟨ε, hε, hsub⟩ := hU
    refine ⟨ε, hε, tendsto_measure_zero_of_ae_subset ?_ hlim⟩
    exact Eventually.of_forall fun i ↦ ae_of_all μ fun ω ⟨u, hu, hlt⟩ ↦
      ⟨u, hsub ⟨hu.2, hu.1⟩, hlt⟩
  · obtain ⟨ε, hε, hlim⟩ := h δ hδ
    exact ⟨S ∩ Metric.ball x ε,
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hε)), hlim⟩

/-- Infimum-based characterization of `TendstoLowerInProbAt` on pseudometric spaces when
`Φn i ω '' S` is eventually almost everywhere bounded below and `x ∈ S`. -/
theorem tendstoLowerInProbAt_iff_csInf_ball {Ω ι X : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ}
    {S : Set X} {x : X} (hx : x ∈ S)
    (hbdd : ∀ᶠ i in l, ∀ᵐ ω ∂μ, BddBelow (Φn i ω '' S)) :
    TendstoLowerInProbAt μ Φn l Φ S x ↔
      ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
        Tendsto (fun i ↦
          μ {ω | sInf (Φn i ω '' (S ∩ Metric.ball x ε)) ≤ Φ x - δ}) l (𝓝 0) := by
  rw [tendstoLowerInProbAt_iff_ball]
  refine ⟨fun h δ hδ ↦ ?_, fun h δ hδ ↦ ?_⟩
  · obtain ⟨ε, hε, hlim⟩ := h (δ / 2) (half_pos hδ)
    refine ⟨ε, hε, tendsto_measure_zero_of_ae_subset ?_ hlim⟩
    filter_upwards [hbdd] with i hi
    filter_upwards [hi] with ω hω
      (hinf : sInf (Φn i ω '' (S ∩ Metric.ball x ε)) ≤ Φ x - δ)
    have hne_im : (Φn i ω '' (S ∩ Metric.ball x ε)).Nonempty :=
      ⟨Φn i ω x, x, ⟨hx, Metric.mem_ball_self hε⟩, rfl⟩
    have hbdd_sub : BddBelow (Φn i ω '' (S ∩ Metric.ball x ε)) :=
      hω.mono (image_mono inter_subset_left)
    have hlt : sInf (Φn i ω '' (S ∩ Metric.ball x ε)) < Φ x - δ / 2 := by linarith
    obtain ⟨_, ⟨u, hu, rfl⟩, hult⟩ := (csInf_lt_iff hbdd_sub hne_im).mp hlt
    exact ⟨u, hu, hult⟩
  · obtain ⟨ε, hε, hlim⟩ := h δ hδ
    refine ⟨ε, hε, tendsto_measure_zero_of_ae_subset ?_ hlim⟩
    filter_upwards [hbdd] with i hi
    filter_upwards [hi] with ω hω ⟨u, hu, hult⟩
    have hbdd_sub : BddBelow (Φn i ω '' (S ∩ Metric.ball x ε)) :=
      hω.mono (image_mono inter_subset_left)
    exact (csInf_le hbdd_sub (mem_image_of_mem _ hu)).trans hult.le

/-- Setwise lower approximation in probability of `Φ` by `Φn` on `S`: for every compact
nonempty `C ⊆ S` and every `δ > 0`, `μ {ω | ∃ u ∈ C, Φn i ω u < sInf (Φ '' C) - δ}` tends to
`0` along `l`. -/
def TendstoLowerInProbOn {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    (μ : Measure Ω) (Φn : ι → Ω → X → ℝ) (l : Filter ι) (Φ : X → ℝ) (S : Set X) : Prop :=
  ∀ C : Set X, C ⊆ S → IsCompact C → C.Nonempty → ∀ δ : ℝ, 0 < δ →
    Tendsto (fun i ↦ μ {ω | ∃ u ∈ C, Φn i ω u < sInf (Φ '' C) - δ}) l (𝓝 0)

/-- Definitional equality for `TendstoLowerInProbOn`. -/
theorem tendstoLowerInProbOn_def {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    (μ : Measure Ω) (Φn : ι → Ω → X → ℝ) (l : Filter ι) (Φ : X → ℝ) (S : Set X) :
    TendstoLowerInProbOn μ Φn l Φ S =
      (∀ C : Set X, C ⊆ S → IsCompact C → C.Nonempty → ∀ δ : ℝ, 0 < δ →
        Tendsto (fun i ↦ μ {ω | ∃ u ∈ C, Φn i ω u < sInf (Φ '' C) - δ}) l (𝓝 0)) := by
  rfl

/-- Logical characterization of `TendstoLowerInProbOn`. -/
@[simp, grind =]
theorem tendstoLowerInProbOn_iff {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ} {S : Set X} :
    TendstoLowerInProbOn μ Φn l Φ S ↔
      ∀ C : Set X, C ⊆ S → IsCompact C → C.Nonempty → ∀ δ : ℝ, 0 < δ →
        Tendsto (fun i ↦ μ {ω | ∃ u ∈ C, Φn i ω u < sInf (Φ '' C) - δ}) l (𝓝 0) :=
  Iff.rfl

/-- A lower semicontinuous function on `S` is bounded below on every compact subset `C ⊆ S`. -/
theorem bddBelow_image_of_lowerSemicontinuousOn {X : Type*} [TopologicalSpace X]
    {Φ : X → ℝ} {S C : Set X} (hΦ : LowerSemicontinuousOn Φ S) (hCS : C ⊆ S)
    (hC : IsCompact C) : BddBelow (Φ '' C) :=
  (hΦ.mono hCS).bddBelow_of_isCompact hC

/-- Infimum-based characterization of `TendstoLowerInProbOn` when `Φn i ω '' C` is eventually
almost everywhere bounded below for every nonempty compact `C ⊆ S`. -/
theorem tendstoLowerInProbOn_iff_csInf {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ} {S : Set X}
    (hbdd : ∀ C : Set X, C ⊆ S → IsCompact C → C.Nonempty →
      ∀ᶠ i in l, ∀ᵐ ω ∂μ, BddBelow (Φn i ω '' C)) :
    TendstoLowerInProbOn μ Φn l Φ S ↔
      ∀ C : Set X, C ⊆ S → IsCompact C → C.Nonempty → ∀ δ : ℝ, 0 < δ →
        Tendsto (fun i ↦ μ {ω | sInf (Φn i ω '' C) ≤ sInf (Φ '' C) - δ}) l (𝓝 0) := by
  refine ⟨fun h C hCS hC hne δ hδ ↦ ?_, fun h C hCS hC hne δ hδ ↦ ?_⟩
  · refine tendsto_measure_zero_of_ae_subset ?_ (h C hCS hC hne (δ / 2) (half_pos hδ))
    filter_upwards [hbdd C hCS hC hne] with i hi
    filter_upwards [hi] with ω hω (hinf : sInf (Φn i ω '' C) ≤ sInf (Φ '' C) - δ)
    have hlt : sInf (Φn i ω '' C) < sInf (Φ '' C) - δ / 2 := by linarith
    obtain ⟨_, ⟨u, hu, rfl⟩, hult⟩ := (csInf_lt_iff hω (hne.image _)).mp hlt
    exact ⟨u, hu, hult⟩
  · refine tendsto_measure_zero_of_ae_subset ?_ (h C hCS hC hne δ hδ)
    filter_upwards [hbdd C hCS hC hne] with i hi
    filter_upwards [hi] with ω hω ⟨u, hu, hult⟩
    exact (csInf_le hω (mem_image_of_mem _ hu)).trans hult.le

end PointwiseAndSetwise

/-! ### 3. Argmin Attainment and Core Variational Convergence Theorems -/

section ArgminAndConvergence

/-- Nonemptiness of `Optimization.argminOn S Φ` for a lower semicontinuous function on a nonempty
compact set. -/
theorem nonempty_argminOn {X : Type*} [TopologicalSpace X] {Φ : X → ℝ} {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty) (hΦ : LowerSemicontinuousOn Φ S) :
    (Optimization.argminOn S Φ).Nonempty := by
  obtain ⟨x, hx, hmin⟩ := hΦ.exists_isMinOn hne hS
  exact ⟨x, hx, hmin⟩

/-- Compactness of `Optimization.argminOn S Φ` for a lower semicontinuous function on a compact set
(in any topological space, without requiring separation). -/
theorem isCompact_argminOn {X : Type*} [TopologicalSpace X] {Φ : X → ℝ} {S : Set X}
    (hS : IsCompact S) (hΦ : LowerSemicontinuousOn Φ S) :
    IsCompact (Optimization.argminOn S Φ) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Set.eq_empty_of_subset (Optimization.argminOn_subset ∅ Φ) rfl]
    exact isCompact_empty
  obtain ⟨x₀, hx₀, hmin₀⟩ := nonempty_argminOn hS hne hΦ
  obtain ⟨v, hv, hsub⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hΦ (Φ x₀)
  have heq : Optimization.argminOn S Φ = S ∩ Φ ⁻¹' Iic (Φ x₀) := by
    ext x
    simp only [Optimization.mem_argminOn_iff, mem_inter_iff, mem_preimage, mem_Iic]
    exact ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, hmin x₀ hx₀⟩,
      fun ⟨hx, hle⟩ ↦ ⟨hx, fun y hy ↦ hle.trans (hmin₀ hy)⟩⟩
  rw [heq, hsub]
  exact hS.inter_right hv

/-- Evaluation of `sInf (Φ '' S)` at any point of `Optimization.argminOn S Φ`. -/
theorem csInf_image_eq_of_mem_argminOn {X : Type*} {Φ : X → ℝ} {S : Set X} {x : X}
    (hx : x ∈ Optimization.argminOn S Φ) : sInf (Φ '' S) = Φ x :=
  IsLeast.csInf_eq ⟨mem_image_of_mem Φ hx.1, fun _ ⟨_, hy, h⟩ ↦ h ▸ hx.2 hy⟩

/-- Metric projection onto `Optimization.argminOn S Φ`: for any `x` in a pseudometric space, the
infimum distance to `Optimization.argminOn S Φ` is attained at some
`y ∈ Optimization.argminOn S Φ`. -/
theorem exists_mem_argminOn_dist_eq_infDist {X : Type*} [PseudoMetricSpace X] {Φ : X → ℝ}
    {S : Set X} (hS : IsCompact S) (hne : S.Nonempty) (hΦ : LowerSemicontinuousOn Φ S)
    (x : X) :
    ∃ y ∈ Optimization.argminOn S Φ,
      dist x y = Metric.infDist x (Optimization.argminOn S Φ) ∧
        ∀ y' ∈ Optimization.argminOn S Φ, dist x y ≤ dist x y' := by
  obtain ⟨y, hy, hyd⟩ :=
    (isCompact_argminOn hS hΦ).exists_infDist_eq_dist (nonempty_argminOn hS hne hΦ) x
  exact ⟨y, hy, hyd.symm, fun y' hy' ↦ hyd ▸ Metric.infDist_le_dist_of_mem hy'⟩

/-- Sufficient condition for pointwise lower approximation in probability from local lower bounds
`H_emp ε` converging from below in probability to `H_pop ε` (Vogel and Lachout, Part II,
Theorem 3.2). -/
theorem tendstoLowerInProbAt_of_localInf {Ω ι X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ} {S : Set X} {x : X}
    (H_emp : ℝ → ι → Ω → ℝ) (H_pop : ℝ → ℝ)
    (h_lb : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ᵐ ω ∂μ, ∀ u ∈ S ∩ Metric.ball x ε, H_emp ε i ω ≤ Φn i ω u)
    (h_lim : ∀ ε : ℝ, 0 < ε → TendstoLowerInProb μ (H_emp ε) l (fun _ ↦ H_pop ε))
    (h_pop : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ Φ x - δ < H_pop ε) :
    TendstoLowerInProbAt μ Φn l Φ S x := by
  intro δ hδ
  obtain ⟨ε, hε, hlt⟩ := h_pop δ hδ
  refine ⟨S ∩ Metric.ball x ε,
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hε)), ?_⟩
  set η : ℝ := H_pop ε - (Φ x - δ)
  have hη : 0 < η := sub_pos.mpr hlt
  refine tendsto_measure_zero_of_ae_subset ?_ (h_lim ε hε η hη)
  filter_upwards [h_lb ε hε] with i hi
  filter_upwards [hi] with ω hω ⟨u, hu, hult⟩
  have hle : H_emp ε i ω ≤ Φn i ω u := hω u hu
  change H_emp ε i ω ≤ H_pop ε - η
  linarith

private lemma tendsto_finset_sum_zero {α ι : Type*} {s : Finset α} {l : Filter ι}
    {f : α → ι → ℝ≥0∞} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 0)) :
    Tendsto (fun i ↦ ∑ a ∈ s, f a i) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa only [zero_add] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Pointwise lower approximation at every point of `S`, together with lower semicontinuity of
`Φ` on `S`, implies setwise lower approximation on compact subsets (Vogel and Lachout, Part I,
Proposition 5.1). -/
theorem tendstoLowerInProbOn_of_forall_at {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ} {S : Set X}
    (hΦ : LowerSemicontinuousOn Φ S) (hat : ∀ x ∈ S, TendstoLowerInProbAt μ Φn l Φ S x) :
    TendstoLowerInProbOn μ Φn l Φ S := by
  intro C hCS hC _ δ hδ
  classical
  have hbdd : BddBelow (Φ '' C) := (hΦ.mono hCS).bddBelow_of_isCompact hC
  have h_open : ∀ x : C, ∃ V : Set X, IsOpen V ∧ x.val ∈ V ∧
      Tendsto (fun i ↦ μ {ω | ∃ u ∈ S ∩ V, Φn i ω u < Φ x.val - δ}) l (𝓝 0) := by
    intro ⟨x, hx⟩
    obtain ⟨U, hU, hlim⟩ := hat x (hCS hx) δ hδ
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hVo, hxV, hVU⟩ := hU
    refine ⟨V, hVo, hxV, tendsto_measure_zero_of_ae_subset ?_ hlim⟩
    exact Eventually.of_forall fun i ↦ ae_of_all μ fun ω ⟨u, hu, hlt⟩ ↦
      ⟨u, hVU ⟨hu.2, hu.1⟩, hlt⟩
  choose V hVo hxV hVlim using h_open
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover V hVo fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV _⟩
  refine tendsto_measure_zero_of_ae_subset (B := fun i ↦ ⋃ x ∈ t,
    {ω | ∃ u ∈ S ∩ V x, Φn i ω u < Φ x.val - δ}) ?_ ?_
  · refine Eventually.of_forall fun i ↦ ae_of_all μ fun ω ⟨u, huC, hult⟩ ↦ ?_
    obtain ⟨x, hxt, huV⟩ := mem_iUnion₂.mp (ht huC)
    refine mem_iUnion₂.mpr ⟨x, hxt, u, ⟨hCS huC, huV⟩, ?_⟩
    have hinf_le : sInf (Φ '' C) ≤ Φ x.val := csInf_le hbdd (mem_image_of_mem Φ x.property)
    linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_finset_sum_zero fun x _ ↦ hVlim x)
      (fun _ ↦ bot_le) (fun i ↦ measure_biUnion_finset_le t _)

/-- Consistency of approximate minimizers under setwise lower approximation in probability and
upper approximation at a minimizer `xStar ∈ Optimization.argminOn S Φ` (generalizing Vogel and
Lachout, Part I, Theorem 4.3 to `γ`-approximate minimizers with `γ₊ → 0` in probability). -/
theorem tendsto_measure_infDist_argminOn_gt_zero_of_approx {Ω ι X : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ}
    {S : Set X} {xStar : X} {xHat : ι → Ω → X} {γ : ι → Ω → ℝ}
    (hS : IsCompact S) (hΦ : LowerSemicontinuousOn Φ S)
    (hlprob : TendstoLowerInProbOn μ Φn l Φ S) (hxStar : xStar ∈ Optimization.argminOn S Φ)
    (hup : ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ μ {ω | Φ xStar + δ ≤ Φn i ω xStar}) l (𝓝 0))
    (hγ : ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ μ {ω | δ ≤ γ i ω}) l (𝓝 0))
    (hxHat : ∀ᶠ i in l, ∀ᵐ ω ∂μ,
      xHat i ω ∈ S ∧ ∀ y ∈ S, Φn i ω (xHat i ω) ≤ Φn i ω y + γ i ω)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ μ {ω | ε < Metric.infDist (xHat i ω) (Optimization.argminOn S Φ)}) l
      (𝓝 0) := by
  let Cε : Set X := {x ∈ S | ε ≤ Metric.infDist x (Optimization.argminOn S Φ)}
  have hCε_sub : Cε ⊆ S := fun _ hx ↦ hx.1
  have hCε_comp : IsCompact Cε := hS.inter_right
    (isClosed_Ici.preimage (Metric.continuous_infDist_pt (Optimization.argminOn S Φ)))
  rcases Cε.eq_empty_or_nonempty with hCε_empty | hCε_ne
  · refine tendsto_measure_zero_of_ae_subset (B := fun _ ↦ (∅ : Set Ω)) ?_
      (by simp only [measure_empty]; exact tendsto_const_nhds)
    filter_upwards [hxHat] with i hi
    filter_upwards [hi] with ω hω hdist
    have hmem : xHat i ω ∈ Cε := ⟨hω.1, hdist.le⟩
    rw [hCε_empty] at hmem
    exact hmem
  · obtain ⟨y₀, hy₀, hy₀_min⟩ :=
      (hΦ.mono hCε_sub).exists_isMinOn hCε_ne hCε_comp
    have hsInf_Cε : sInf (Φ '' Cε) = Φ y₀ :=
      IsLeast.csInf_eq ⟨mem_image_of_mem Φ hy₀, fun _ ⟨_, hy, h⟩ ↦ h ▸ hy₀_min hy⟩
    have hy₀_not : y₀ ∉ Optimization.argminOn S Φ := by
      intro hmem
      have h0 := Metric.infDist_zero_of_mem hmem
      linarith [hy₀.2]
    have hlt_min : Φ xStar < Φ y₀ := by
      refine lt_of_le_of_ne (hxStar.2 hy₀.1) fun heq ↦ hy₀_not ⟨hy₀.1, fun z hz ↦ ?_⟩
      exact heq ▸ hxStar.2 hz
    set η : ℝ := sInf (Φ '' Cε) - Φ xStar
    have hη : 0 < η := sub_pos.mpr (by rw [hsInf_Cε]; exact hlt_min)
    refine tendsto_measure_zero_of_ae_subset_union3 ?_
      (hlprob Cε hCε_sub hCε_comp hCε_ne (η / 3) (by positivity))
      (hup (η / 3) (by positivity)) (hγ (η / 3) (by positivity))
    filter_upwards [hxHat] with i hi
    filter_upwards [hi] with ω ⟨hxS, hmin⟩ hdist
    by_contra! hnot
    rcases hnot with ⟨hlow, hupp, hgam⟩
    have hCε_mem : xHat i ω ∈ Cε := ⟨hxS, hdist.le⟩
    have h1 := hlow (xHat i ω) hCε_mem
    have h2 := hmin xStar hxStar.1
    linarith

/-- Consistency of exact minimizers under setwise lower approximation in probability and upper
approximation at a minimizer `xStar ∈ Optimization.argminOn S Φ` (Vogel and Lachout, Part I,
Theorem 4.3). -/
theorem tendsto_measure_infDist_argminOn_gt_zero {Ω ι X : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ}
    {S : Set X} {xStar : X} {xHat : ι → Ω → X}
    (hS : IsCompact S) (hΦ : LowerSemicontinuousOn Φ S)
    (hlprob : TendstoLowerInProbOn μ Φn l Φ S) (hxStar : xStar ∈ Optimization.argminOn S Φ)
    (hup : ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ μ {ω | Φ xStar + δ ≤ Φn i ω xStar}) l (𝓝 0))
    (hxHat : ∀ᶠ i in l, ∀ᵐ ω ∂μ, xHat i ω ∈ S ∧ IsMinOn (Φn i ω) S (xHat i ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ μ {ω | ε < Metric.infDist (xHat i ω) (Optimization.argminOn S Φ)}) l
      (𝓝 0) :=
  tendsto_measure_infDist_argminOn_gt_zero_of_approx (γ := fun _ _ ↦ (0 : ℝ))
    hS hΦ hlprob hxStar hup
    (fun δ hδ ↦ by
      have hempty : {ω : Ω | δ ≤ (0 : ℝ)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h ↦ not_le.mpr hδ h
      have hconst : (fun _ : ι ↦ μ {ω : Ω | δ ≤ (0 : ℝ)}) = fun _ ↦ 0 := by
        funext _; rw [hempty, measure_empty]
      exact hconst ▸ tendsto_const_nhds)
    (hxHat.mono fun _ hi ↦ hi.mono fun _ ⟨hxS, hmin⟩ ↦
      ⟨hxS, fun y hy ↦ (hmin hy).trans (by simp)⟩)
    hε

/-- Convenience form of `tendsto_measure_infDist_argminOn_gt_zero` assuming convergence in
measure of `Φn i ω xStar` to `Φ xStar`. -/
theorem tendsto_measure_infDist_argminOn_gt_zero_of_tendstoInMeasure {Ω ι X : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ}
    {l : Filter ι} {Φ : X → ℝ} {S : Set X} {xStar : X} {xHat : ι → Ω → X}
    (hS : IsCompact S) (hΦ : LowerSemicontinuousOn Φ S)
    (hlprob : TendstoLowerInProbOn μ Φn l Φ S) (hxStar : xStar ∈ Optimization.argminOn S Φ)
    (hup : TendstoInMeasure μ (fun i ω ↦ Φn i ω xStar) l (fun _ ↦ Φ xStar))
    (hxHat : ∀ᶠ i in l, ∀ᵐ ω ∂μ, xHat i ω ∈ S ∧ IsMinOn (Φn i ω) S (xHat i ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ μ {ω | ε < Metric.infDist (xHat i ω) (Optimization.argminOn S Φ)}) l
      (𝓝 0) :=
  tendsto_measure_infDist_argminOn_gt_zero hS hΦ hlprob hxStar
    (fun _ hδ ↦ tendsto_measure_upper_of_tendstoInMeasure hup hδ) hxHat hε

/-- Real-valued measure version of `tendsto_measure_infDist_argminOn_gt_zero` for finite measure
spaces. -/
theorem tendsto_measureReal_infDist_argminOn_gt_zero {Ω ι X : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] {μ : Measure Ω} [IsFiniteMeasure μ] {Φn : ι → Ω → X → ℝ}
    {l : Filter ι} {Φ : X → ℝ} {S : Set X} {xStar : X} {xHat : ι → Ω → X}
    (hS : IsCompact S) (hΦ : LowerSemicontinuousOn Φ S)
    (hlprob : TendstoLowerInProbOn μ Φn l Φ S) (hxStar : xStar ∈ Optimization.argminOn S Φ)
    (hup : ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ μ {ω | Φ xStar + δ ≤ Φn i ω xStar}) l (𝓝 0))
    (hxHat : ∀ᶠ i in l, ∀ᵐ ω ∂μ, xHat i ω ∈ S ∧ IsMinOn (Φn i ω) S (xHat i ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ μ.real {ω | ε < Metric.infDist (xHat i ω) (Optimization.argminOn S Φ)}) l
      (𝓝 0) := by
  simp_rw [measureReal_def, ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top _ _)]
  exact tendsto_measure_infDist_argminOn_gt_zero hS hΦ hlprob hxStar hup hxHat hε

/-- Convergence in measure of optimal values `sInf (Φn i ω '' S)` to `sInf (Φ '' S)` under
setwise lower approximation in probability, upper approximation at a minimizer, and a.e.
lower boundedness of `Φn i ω '' S` (Vogel and Lachout, Part I, Theorem 4.3). -/
theorem tendstoInMeasure_sInf_of_tendstoLowerInProbOn {Ω ι X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ}
    {S : Set X} {xStar : X} (hS : IsCompact S)
    (hlprob : TendstoLowerInProbOn μ Φn l Φ S) (hxStar : xStar ∈ Optimization.argminOn S Φ)
    (hup : ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ μ {ω | Φ xStar + δ ≤ Φn i ω xStar}) l (𝓝 0))
    (hbdd : ∀ᶠ i in l, ∀ᵐ ω ∂μ, BddBelow (Φn i ω '' S)) :
    TendstoInMeasure μ (fun i ω ↦ sInf (Φn i ω '' S)) l (fun _ ↦ sInf (Φ '' S)) := by
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  have hne : S.Nonempty := ⟨xStar, hxStar.1⟩
  have hsInf : sInf (Φ '' S) = Φ xStar := csInf_image_eq_of_mem_argminOn hxStar
  refine tendsto_measure_zero_of_ae_subset_union ?_
    (hlprob S Subset.rfl hS hne (δ / 2) (half_pos hδ)) (hup δ hδ)
  filter_upwards [hbdd] with i hi
  filter_upwards [hi] with ω hω (hdist : δ ≤ dist (sInf (Φn i ω '' S)) (sInf (Φ '' S)))
  rw [Real.dist_eq, le_abs'] at hdist
  rcases hdist with h_lo | h_hi
  · left
    have hlt : sInf (Φn i ω '' S) < sInf (Φ '' S) - δ / 2 := by linarith
    obtain ⟨_, ⟨u, hu, rfl⟩, hult⟩ := (csInf_lt_iff hω (hne.image _)).mp hlt
    exact ⟨u, hu, hult⟩
  · right
    have hle : sInf (Φn i ω '' S) ≤ Φn i ω xStar :=
      csInf_le hω (mem_image_of_mem _ hxStar.1)
    change Φ xStar + δ ≤ Φn i ω xStar
    linarith

/-- Convenience form of `tendstoInMeasure_sInf_of_tendstoLowerInProbOn` assuming convergence in
measure of `Φn i ω xStar` to `Φ xStar`. -/
theorem tendstoInMeasure_sInf_of_tendstoInMeasure {Ω ι X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ}
    {S : Set X} {xStar : X} (hS : IsCompact S)
    (hlprob : TendstoLowerInProbOn μ Φn l Φ S) (hxStar : xStar ∈ Optimization.argminOn S Φ)
    (hup : TendstoInMeasure μ (fun i ω ↦ Φn i ω xStar) l (fun _ ↦ Φ xStar))
    (hbdd : ∀ᶠ i in l, ∀ᵐ ω ∂μ, BddBelow (Φn i ω '' S)) :
    TendstoInMeasure μ (fun i ω ↦ sInf (Φn i ω '' S)) l (fun _ ↦ sInf (Φ '' S)) :=
  tendstoInMeasure_sInf_of_tendstoLowerInProbOn hS hlprob hxStar
    (fun _ hδ ↦ tendsto_measure_upper_of_tendstoInMeasure hup hδ) hbdd

end ArgminAndConvergence

/-! ### 4. Uniform-Approximation Base Case and Concrete Witnesses -/

section BaseAndWitnesses

/-- Uniform deviation convergence in probability to `0` implies `TendstoLowerInProbOn` for any
lower semicontinuous objective `Φ` on `S`. -/
theorem tendstoLowerInProbOn_of_uniform_tendstoInMeasure {Ω ι X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ}
    {S : Set X} (hΦ : LowerSemicontinuousOn Φ S) {supDev : ι → Ω → ℝ}
    (hdev : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ∀ u ∈ S, |Φn i ω u - Φ u| ≤ supDev i ω)
    (hlim : TendstoInMeasure μ supDev l (fun _ ↦ 0)) :
    TendstoLowerInProbOn μ Φn l Φ S := by
  intro C hCS hC _ δ hδ
  have hbdd : BddBelow (Φ '' C) := bddBelow_image_of_lowerSemicontinuousOn hΦ hCS hC
  refine tendsto_measure_zero_of_ae_subset ?_ (tendstoInMeasure_iff_dist.mp hlim δ hδ)
  filter_upwards [hdev] with i hi
  filter_upwards [hi] with ω hω ⟨u, huC, hult⟩
  have hinf_le : sInf (Φ '' C) ≤ Φ u := csInf_le hbdd (mem_image_of_mem Φ huC)
  have h1 : δ < Φ u - Φn i ω u := by linarith
  have h2 : Φ u - Φn i ω u ≤ |Φn i ω u - Φ u| := by rw [abs_sub_comm]; exact le_abs_self _
  have h3 : |Φn i ω u - Φ u| ≤ supDev i ω := hω u (hCS huC)
  change δ ≤ dist (supDev i ω) 0
  rw [Real.dist_eq, sub_zero]
  exact (le_abs_self (supDev i ω)).trans' (by linarith)

/-- Concrete positive witness on `[0, 1]` illustrating uniform convergence in probability,
`TendstoLowerInProbOn`, optimal-value convergence, and argmin consistency. -/
theorem tendstoLowerInProbOn_real_pos_witness :
    let S : Set ℝ := Icc 0 1
    let Φ : ℝ → ℝ := fun x ↦ x
    let Φn : ℕ → Unit → ℝ → ℝ := fun n _ x ↦ x + 1 / ((n : ℝ) + 1)
    let xHat : ℕ → Unit → ℝ := fun _ _ ↦ 0
    TendstoLowerInProbOn (Measure.dirac ()) Φn atTop Φ S ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦
          Measure.dirac () {ω | ε < Metric.infDist (xHat n ω) (Optimization.argminOn S Φ)})
          atTop (𝓝 0)) ∧
      TendstoInMeasure (Measure.dirac ()) (fun n ω ↦ sInf (Φn n ω '' S)) atTop
        (fun _ ↦ sInf (Φ '' S)) := by
  intro S Φ Φn xHat
  have hS : IsCompact S := isCompact_Icc
  have hΦ : LowerSemicontinuousOn Φ S := continuous_id.lowerSemicontinuous.lowerSemicontinuousOn S
  have hxStar : (0 : ℝ) ∈ Optimization.argminOn S Φ :=
    ⟨⟨le_rfl, zero_le_one⟩, fun _ hy ↦ hy.1⟩
  have h_unif : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ Measure.dirac () {ω : Unit | δ ≤ dist (1 / ((n : ℝ) + 1)) 0})
        atTop (𝓝 0) := by
    intro δ hδ
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim δ hδ)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hlt : dist (1 / ((n : ℝ) + 1)) 0 < δ := hN n hn
    have hset : {ω : Unit | δ ≤ dist (1 / ((n : ℝ) + 1)) 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ not_le.mpr hlt h
    rw [hset, measure_empty]
  have h_sup : TendstoInMeasure (Measure.dirac ())
      (fun (n : ℕ) (_ : Unit) ↦ 1 / ((n : ℝ) + 1)) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_iff_dist.mpr h_unif
  have hlprob : TendstoLowerInProbOn (Measure.dirac ()) Φn atTop Φ S := by
    refine tendstoLowerInProbOn_of_uniform_tendstoInMeasure hΦ ?_ h_sup
    refine Eventually.of_forall fun n ↦ ae_of_all _ fun _ u _ ↦ ?_
    have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    simp only [Φn, Φ, add_sub_cancel_left]
    rw [abs_of_nonneg hpos]
  have hup : TendstoInMeasure (Measure.dirac ()) (fun n ω ↦ Φn n ω 0) atTop (fun _ ↦ Φ 0) := by
    rw [tendstoInMeasure_iff_dist]
    intro δ hδ
    simpa [Φn, Φ] using h_unif δ hδ
  have hxHat : ∀ᶠ n in atTop, ∀ᵐ ω ∂Measure.dirac (),
      xHat n ω ∈ S ∧ IsMinOn (Φn n ω) S (xHat n ω) :=
    Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦
      ⟨⟨le_rfl, zero_le_one⟩, fun y hy ↦ add_le_add hy.1 le_rfl⟩
  have hbdd : ∀ᶠ n in atTop, ∀ᵐ ω ∂Measure.dirac (), BddBelow (Φn n ω '' S) :=
    Eventually.of_forall fun n ↦ ae_of_all _ fun _ ↦
      ⟨0, by
        rintro _ ⟨u, hu, rfl⟩
        have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith [hu.1]⟩
  refine ⟨hlprob, fun _ hε ↦ ?_, ?_⟩
  · exact tendsto_measure_infDist_argminOn_gt_zero_of_tendstoInMeasure
      hS hΦ hlprob hxStar hup hxHat hε
  · exact tendstoInMeasure_sInf_of_tendstoInMeasure hS hlprob hxStar hup hbdd

/-- Sharpness witness showing that setwise lower approximation in probability alone does not
ensure argmin consistency when upper approximation fails at `Optimization.argminOn S Φ`: on
`S = {0, 1}`, `Φ x = x` has unique minimizer `0`, whereas `Φn _ _ x = 3 - x ≥ Φ x` satisfies
`TendstoLowerInProbOn` trivially while its minimizer `xHat = 1` stays at distance `1` from
`Optimization.argminOn S Φ`. -/
theorem exists_tendstoLowerInProbOn_not_argmin_consistent :
    ∃ (S : Set ℝ) (Φ : ℝ → ℝ) (Φn : ℕ → Unit → ℝ → ℝ) (xHat : ℕ → Unit → ℝ),
      IsCompact S ∧ S.Nonempty ∧ LowerSemicontinuousOn Φ S ∧
      TendstoLowerInProbOn (Measure.dirac ()) Φn atTop Φ S ∧
      (∀ n ω, xHat n ω ∈ S ∧ IsMinOn (Φn n ω) S (xHat n ω)) ∧
      ∃ ε : ℝ, 0 < ε ∧
        ¬ Tendsto (fun n ↦
          Measure.dirac () {ω | ε < Metric.infDist (xHat n ω) (Optimization.argminOn S Φ)})
          atTop (𝓝 0) := by
  let S : Set ℝ := {0, 1}
  let Φ : ℝ → ℝ := fun x ↦ x
  let Φn : ℕ → Unit → ℝ → ℝ := fun _ _ x ↦ 3 - x
  let xHat : ℕ → Unit → ℝ := fun _ _ ↦ 1
  refine ⟨S, Φ, Φn, xHat, ?_, ⟨0, Or.inl rfl⟩, ?_, ?_, ?_, 1 / 2, by positivity, ?_⟩
  · exact (Set.toFinite S).isCompact
  · exact continuous_id.lowerSemicontinuous.lowerSemicontinuousOn S
  · intro C hCS hC _ δ hδ
    have hbdd : BddBelow (Φ '' C) :=
      (continuous_id.lowerSemicontinuous.lowerSemicontinuousOn C).bddBelow_of_isCompact hC
    have hempty : ∀ n, {ω : Unit | ∃ u ∈ C, Φn n ω u < sInf (Φ '' C) - δ} = ∅ := by
      intro n
      ext ω
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
      intro u hu
      have hinf_le : sInf (Φ '' C) ≤ Φ u := csInf_le hbdd (mem_image_of_mem Φ hu)
      rcases hCS hu with rfl | rfl <;> simp only [Φn, Φ] at * <;> linarith
    simp [hempty]
  · intro _ _
    refine ⟨by simp [S, xHat], ?_⟩
    intro y hy
    rcases hy with rfl | rfl <;> simp [Φn, xHat]
  · have hargmin : Optimization.argminOn S Φ = {0} := by
      ext x
      simp only [Optimization.mem_argminOn_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hxS, hmin⟩
        rcases hxS with rfl | rfl
        · rfl
        · have := hmin 0 (by simp [S])
          simp only [Φ] at this
          linarith
      · rintro rfl
        refine ⟨by simp [S], fun y hy ↦ ?_⟩
        rcases hy with rfl | rfl <;> simp [Φ]
    rw [hargmin]
    have hset : ∀ n : ℕ,
        {ω : Unit | (1 / 2 : ℝ) < Metric.infDist (xHat n ω) {0}} = Set.univ := by
      intro n
      ext ω
      simp only [Set.mem_ofPred_eq, mem_univ, iff_true, xHat, Metric.infDist_singleton,
        Real.dist_eq, sub_zero, abs_one]
      norm_num
    simp only [hset, measure_univ]
    intro hlim
    exact one_ne_zero
      (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hlim)

end BaseAndWitnesses

end VariationalAnalysis
