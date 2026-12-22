module

public import PaperLib.Optimization.Convex.ParametricStability.Basic
public import PaperLib.Optimization.VariationalStability.StochasticEpiConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Guarded Setwise Lower Approximation in Probability and Epi-Convergence

This module develops a guarded setwise lower approximation in probability predicate
`PaperLib.EpiConvergence.TendstoLowerInProbOn` for stochastic variational analysis and
epi-convergence on topological and pseudometric spaces, avoiding unguarded totalized `sInf`
defaults when the limit objective `Φ` is not bounded below on compact subsets. All results are
proved under standard Lean axioms.

## Main definitions

- `PaperLib.EpiConvergence.TendstoLowerInProbOn`: guarded setwise lower approximation in
  probability on `S`, quantifying over compact nonempty `C ⊆ S` and all finite lower bounds
  `b` of `Φ` on `C`.

## Main results

- **Equivalent characterizations**: `PaperLib.EpiConvergence.tendstoLowerInProbOn_iff`,
  `PaperLib.EpiConvergence.tendstoLowerInProbOn_iff_bddBelow`,
  `PaperLib.EpiConvergence.tendstoLowerInProbOn_iff_strict_lt`, and
  `PaperLib.EpiConvergence.tendstoLowerInProbOn_iff_csInf`.
- **Structural properties and unconditional criteria**:
  `PaperLib.EpiConvergence.TendstoLowerInProbOn.mono_subset`,
  `PaperLib.EpiConvergence.TendstoLowerInProbOn.mono_ae`,
  `PaperLib.EpiConvergence.TendstoLowerInProbOn.anti_limit`,
  `PaperLib.EpiConvergence.tendstoLowerInProbOn_const`, and
  `PaperLib.EpiConvergence.tendstoLowerInProbOn_of_ae_le`.
- **Bridges to `VariationalAnalysis`**:
  `PaperLib.EpiConvergence.tendstoLowerInProbOn_of_legacy`,
  `PaperLib.EpiConvergence.tendstoLowerInProbOn_iff_legacy_of_bddBelow`,
  `PaperLib.EpiConvergence.tendstoLowerInProbOn_iff_legacy_of_lowerSemicontinuousOn`,
  `PaperLib.EpiConvergence.tendstoLowerInProbOn_of_forall_at`,
  `PaperLib.EpiConvergence.tendstoLowerInProb_sInf_of_tendstoLowerInProbOn`,
  `PaperLib.EpiConvergence.tendstoLowerInProbOn_of_uniform_tendstoLowerInProb`, and
  `PaperLib.EpiConvergence.tendstoLowerInProbOn_of_uniform_tendstoInMeasure`.
- **Argmin consistency and optimal-value convergence**:
  `PaperLib.EpiConvergence.tendsto_measure_infDist_argminOn_gt_zero_of_approx`,
  `PaperLib.EpiConvergence.tendsto_measure_infDist_argminOn_gt_zero`,
  `PaperLib.EpiConvergence.tendsto_measure_infDist_argminOn_gt_zero_of_tendstoInMeasure`,
  `PaperLib.EpiConvergence.tendsto_measureReal_infDist_argminOn_gt_zero`,
  `PaperLib.EpiConvergence.tendstoInMeasure_sInf_of_tendstoLowerInProbOn`, and
  `PaperLib.EpiConvergence.tendstoInMeasure_sInf_of_tendstoInMeasure`.

## References

- S. Vogel and P. Lachout (2003), "On continuous convergence and epi-convergence of random
  functions. Part I: Theory and relations", *Kybernetika* 39(1), 75–98.
- S. Vogel and P. Lachout (2003), "On continuous convergence and epi-convergence of random
  functions. Part II: Sufficient conditions and stability", *Kybernetika* 39(1), 99–118.
- R. T. Rockafellar and R. J.-B. Wets (2009), *Variational Analysis*, Chapter 7.
* Vrishabh Patil, Kara Hoppe, Yonatan Mintz, *Applications of 0-1 Neural Networks in
  Prescription and Prediction*, arXiv:2402.18851 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace PaperLib.EpiConvergence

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
    (hsub.mono fun _ h ↦
      (measure_mono_ae (h.mono fun _ hω ↦ hω)).trans (measure_union_le _ _))

private lemma tendsto_measure_upper_of_tendstoInMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ι → Ω → ℝ} {l : Filter ι} {c : ℝ}
    (h : TendstoInMeasure μ ξ l (fun _ ↦ c)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ μ {ω | c + δ ≤ ξ i ω}) l (𝓝 0) := by
  refine tendsto_measure_zero_of_ae_subset ?_ (tendstoInMeasure_iff_dist.mp h δ hδ)
  refine Eventually.of_forall fun i ↦ ae_of_all μ fun ω (hω : c + δ ≤ ξ i ω) ↦ ?_
  change δ ≤ dist (ξ i ω) c
  rw [Real.dist_eq]
  exact (le_abs_self _).trans' (by linarith)

/-! ### 1. Guarded Setwise Lower Approximation and Equivalent Forms -/

section DefinitionAndEquivalences

/-- Guarded setwise lower approximation in probability of `Φ` by `Φn` on `S`: for every compact
nonempty `C ⊆ S`, every finite lower bound `b` of `Φ` on `C`, and every `δ > 0`,
`μ {ω | ∃ u ∈ C, Φn i ω u < b - δ}` converges to `0` along `l`. Quantifying over explicit
lower bounds `b` avoids the unguarded totalized `sInf (Φ '' C)` default when `Φ` is not bounded
below on `C`. -/
def TendstoLowerInProbOn {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    (μ : Measure Ω) (Φn : ι → Ω → X → ℝ) (l : Filter ι) (Φ : X → ℝ) (S : Set X) : Prop :=
  ∀ C : Set X, C ⊆ S → IsCompact C → C.Nonempty → ∀ b : ℝ, (∀ u ∈ C, b ≤ Φ u) →
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i ↦ μ {ω | ∃ u ∈ C, Φn i ω u < b - δ}) l (𝓝 0)

/-- Logical characterization of `TendstoLowerInProbOn`. -/
theorem tendstoLowerInProbOn_iff {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ} {S : Set X} :
    TendstoLowerInProbOn μ Φn l Φ S ↔
      ∀ C : Set X, C ⊆ S → IsCompact C → C.Nonempty → ∀ b : ℝ, (∀ u ∈ C, b ≤ Φ u) →
        ∀ δ : ℝ, 0 < δ →
          Tendsto (fun i ↦ μ {ω | ∃ u ∈ C, Φn i ω u < b - δ}) l (𝓝 0) :=
  Iff.rfl

/-- Characterization of `TendstoLowerInProbOn` in terms of `sInf (Φ '' C)` guarded by
`BddBelow (Φ '' C)`. -/
theorem tendstoLowerInProbOn_iff_bddBelow {Ω ι X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ}
    {S : Set X} :
    TendstoLowerInProbOn μ Φn l Φ S ↔
      ∀ C : Set X, C ⊆ S → IsCompact C → C.Nonempty → BddBelow (Φ '' C) → ∀ δ : ℝ, 0 < δ →
        Tendsto (fun i ↦ μ {ω | ∃ u ∈ C, Φn i ω u < sInf (Φ '' C) - δ}) l (𝓝 0) := by
  refine ⟨fun h C hCS hC hne hbdd δ hδ ↦ ?_, fun h C hCS hC hne b hb δ hδ ↦ ?_⟩
  · exact h C hCS hC hne (sInf (Φ '' C)) (fun u hu ↦ csInf_le hbdd (mem_image_of_mem Φ hu)) δ hδ
  · have hbdd : BddBelow (Φ '' C) := ⟨b, by rintro _ ⟨u, hu, rfl⟩; exact hb u hu⟩
    have hbsInf : b ≤ sInf (Φ '' C) :=
      le_csInf (hne.image Φ) (by rintro _ ⟨u, hu, rfl⟩; exact hb u hu)
    refine tendsto_measure_zero_of_ae_subset ?_ (h C hCS hC hne hbdd δ hδ)
    exact Eventually.of_forall fun _ ↦ ae_of_all μ fun _ ⟨u, hu, hlt⟩ ↦
      ⟨u, hu, by linarith⟩

/-- Strict-threshold characterization of `TendstoLowerInProbOn`: `μ {ω | ∃ u ∈ C, Φn i ω u < r}`
converges to `0` whenever `r` is uniformly bounded below `Φ` on `C` by some `δ > 0`. -/
theorem tendstoLowerInProbOn_iff_strict_lt {Ω ι X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ}
    {S : Set X} :
    TendstoLowerInProbOn μ Φn l Φ S ↔
      ∀ C : Set X, C ⊆ S → IsCompact C → C.Nonempty →
        ∀ r : ℝ, (∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ C, r + δ ≤ Φ u) →
          Tendsto (fun i ↦ μ {ω | ∃ u ∈ C, Φn i ω u < r}) l (𝓝 0) := by
  refine ⟨fun h C hCS hC hne r ⟨δ, hδ, hle⟩ ↦ ?_, fun h C hCS hC hne b hb δ hδ ↦ ?_⟩
  · simpa only [add_sub_cancel_right] using h C hCS hC hne (r + δ) hle δ hδ
  · exact h C hCS hC hne (b - δ) ⟨δ, hδ, fun u hu ↦ by linarith [hb u hu]⟩

/-- Infimum-based characterization of `TendstoLowerInProbOn` when `Φn i ω '' C` is eventually
almost everywhere bounded below and `sInf (Φ '' C)` is guarded by `BddBelow (Φ '' C)`. -/
theorem tendstoLowerInProbOn_iff_csInf {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ} {S : Set X}
    (hbdd : ∀ C : Set X, C ⊆ S → IsCompact C → C.Nonempty →
      ∀ᶠ i in l, ∀ᵐ ω ∂μ, BddBelow (Φn i ω '' C)) :
    TendstoLowerInProbOn μ Φn l Φ S ↔
      ∀ C : Set X, C ⊆ S → IsCompact C → C.Nonempty → BddBelow (Φ '' C) → ∀ δ : ℝ, 0 < δ →
        Tendsto (fun i ↦ μ {ω | sInf (Φn i ω '' C) ≤ sInf (Φ '' C) - δ}) l (𝓝 0) := by
  rw [tendstoLowerInProbOn_iff_bddBelow]
  refine ⟨fun h C hCS hC hne hΦC δ hδ ↦ ?_, fun h C hCS hC hne hΦC δ hδ ↦ ?_⟩
  · refine tendsto_measure_zero_of_ae_subset ?_ (h C hCS hC hne hΦC (δ / 2) (half_pos hδ))
    filter_upwards [hbdd C hCS hC hne] with i hi
    filter_upwards [hi] with ω hω (hinf : sInf (Φn i ω '' C) ≤ sInf (Φ '' C) - δ)
    have hlt : sInf (Φn i ω '' C) < sInf (Φ '' C) - δ / 2 := by linarith
    obtain ⟨_, ⟨u, hu, rfl⟩, hult⟩ := (csInf_lt_iff hω (hne.image _)).mp hlt
    exact ⟨u, hu, hult⟩
  · refine tendsto_measure_zero_of_ae_subset ?_ (h C hCS hC hne hΦC δ hδ)
    filter_upwards [hbdd C hCS hC hne] with i hi
    filter_upwards [hi] with ω hω ⟨u, hu, hult⟩
    exact (csInf_le hω (mem_image_of_mem _ hu)).trans hult.le

end DefinitionAndEquivalences

/-! ### 2. Structural Properties and Unconditional Criteria -/

section StructuralProperties

/-- Setwise lower approximation in probability is monotone under passing to subsets of `S`. -/
theorem TendstoLowerInProbOn.mono_subset {Ω ι X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ}
    {S T : Set X} (hΦn : TendstoLowerInProbOn μ Φn l Φ S) (hTS : T ⊆ S) :
    TendstoLowerInProbOn μ Φn l Φ T :=
  fun C hCT hC hne b hb δ hδ ↦ hΦn C (hCT.trans hTS) hC hne b hb δ hδ

/-- Eventual almost-everywhere pointwise domination on `S` preserves `TendstoLowerInProbOn`. -/
theorem TendstoLowerInProbOn.mono_ae {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {μ : Measure Ω} {Φn Ψn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ} {S : Set X}
    (hΦn : TendstoLowerInProbOn μ Φn l Φ S)
    (h_le : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ∀ u ∈ S, Φn i ω u ≤ Ψn i ω u) :
    TendstoLowerInProbOn μ Ψn l Φ S := by
  intro C hCS hC hne b hb δ hδ
  refine tendsto_measure_zero_of_ae_subset ?_ (hΦn C hCS hC hne b hb δ hδ)
  filter_upwards [h_le] with i hi
  filter_upwards [hi] with ω hω ⟨u, hu, hlt⟩
  exact ⟨u, hu, (hω u (hCS hu)).trans_lt hlt⟩

/-- Setwise lower approximation in probability is antitone in the limit objective `Φ` on `S`. -/
theorem TendstoLowerInProbOn.anti_limit {Ω ι X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ Ψ : X → ℝ}
    {S : Set X} (hΦ : TendstoLowerInProbOn μ Φn l Φ S) (h_le : ∀ u ∈ S, Ψ u ≤ Φ u) :
    TendstoLowerInProbOn μ Φn l Ψ S :=
  fun C hCS hC hne b hb ↦ hΦ C hCS hC hne b fun u hu ↦ (hb u hu).trans (h_le u (hCS hu))

/-- Any constant deterministic family `fun _ _ ↦ Φ` satisfies `TendstoLowerInProbOn` toward
`Φ` unconditionally on any set `S`, even when `Φ` is not bounded below on compact subsets. -/
theorem tendstoLowerInProbOn_const {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    (μ : Measure Ω) (l : Filter ι) (Φ : X → ℝ) (S : Set X) :
    TendstoLowerInProbOn μ (fun _ _ ↦ Φ) l Φ S := by
  intro C _ _ _ b hb δ hδ
  have hempty : {_ω : Ω | ∃ u ∈ C, Φ u < b - δ} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨u, hu, hlt⟩ ↦ by linarith [hb u hu]
  have hconst : (fun _ : ι ↦ μ {_ω : Ω | ∃ u ∈ C, Φ u < b - δ}) = fun _ ↦ 0 := by
    funext _
    rw [hempty, measure_empty]
  exact hconst ▸ tendsto_const_nhds

/-- Eventual almost-everywhere dominance `Φ ≤ Φn i ω` on `S` implies `TendstoLowerInProbOn`
unconditionally for any objective `Φ : X → ℝ`. -/
theorem tendstoLowerInProbOn_of_ae_le {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ} {S : Set X}
    (h_le : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ∀ u ∈ S, Φ u ≤ Φn i ω u) :
    TendstoLowerInProbOn μ Φn l Φ S :=
  (tendstoLowerInProbOn_const μ l Φ S).mono_ae h_le

end StructuralProperties

/-! ### 3. Bridges to `VariationalAnalysis` and Uniform Approximation -/

section LegacyBridges

/-- The unguarded infimum condition `VariationalAnalysis.TendstoLowerInProbOn` unconditionally
implies the guarded condition `TendstoLowerInProbOn`. -/
theorem tendstoLowerInProbOn_of_legacy {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ} {S : Set X}
    (h : VariationalAnalysis.TendstoLowerInProbOn μ Φn l Φ S) :
    TendstoLowerInProbOn μ Φn l Φ S := by
  intro C hCS hC hne b hb δ hδ
  have hbsInf : b ≤ sInf (Φ '' C) :=
    le_csInf (hne.image Φ) (by rintro _ ⟨u, hu, rfl⟩; exact hb u hu)
  refine tendsto_measure_zero_of_ae_subset ?_
    ((VariationalAnalysis.tendstoLowerInProbOn_iff.mp h) C hCS hC hne δ hδ)
  exact Eventually.of_forall fun _ ↦ ae_of_all μ fun _ ⟨u, hu, hlt⟩ ↦
    ⟨u, hu, by linarith⟩

/-- When `Φ '' C` is bounded below for every nonempty compact `C ⊆ S`, `TendstoLowerInProbOn`
is equivalent to `VariationalAnalysis.TendstoLowerInProbOn`. -/
theorem tendstoLowerInProbOn_iff_legacy_of_bddBelow {Ω ι X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ}
    {S : Set X} (hbdd : ∀ C : Set X, C ⊆ S → IsCompact C → C.Nonempty → BddBelow (Φ '' C)) :
    TendstoLowerInProbOn μ Φn l Φ S ↔ VariationalAnalysis.TendstoLowerInProbOn μ Φn l Φ S := by
  refine ⟨fun h ↦ VariationalAnalysis.tendstoLowerInProbOn_iff.mpr fun C hCS hC hne δ hδ ↦ ?_,
    tendstoLowerInProbOn_of_legacy⟩
  exact (tendstoLowerInProbOn_iff_bddBelow.mp h) C hCS hC hne (hbdd C hCS hC hne) δ hδ

/-- For a lower semicontinuous objective `Φ` on `S`, `TendstoLowerInProbOn` is equivalent to
`VariationalAnalysis.TendstoLowerInProbOn`. -/
theorem tendstoLowerInProbOn_iff_legacy_of_lowerSemicontinuousOn {Ω ι X : Type*}
    [MeasurableSpace Ω] [TopologicalSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι}
    {Φ : X → ℝ} {S : Set X} (hΦ : LowerSemicontinuousOn Φ S) :
    TendstoLowerInProbOn μ Φn l Φ S ↔ VariationalAnalysis.TendstoLowerInProbOn μ Φn l Φ S :=
  tendstoLowerInProbOn_iff_legacy_of_bddBelow
    fun _ hCS hC _ ↦ VariationalAnalysis.bddBelow_image_of_lowerSemicontinuousOn hΦ hCS hC

/-- Pointwise lower approximation at every point of `S`, together with lower semicontinuity of
`Φ` on `S`, implies guarded setwise lower approximation on compact subsets (Vogel and Lachout,
Part I, Proposition 5.1). -/
theorem tendstoLowerInProbOn_of_forall_at {Ω ι X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ}
    {S : Set X} (hΦ : LowerSemicontinuousOn Φ S)
    (hat : ∀ x ∈ S, VariationalAnalysis.TendstoLowerInProbAt μ Φn l Φ S x) :
    TendstoLowerInProbOn μ Φn l Φ S :=
  tendstoLowerInProbOn_of_legacy (VariationalAnalysis.tendstoLowerInProbOn_of_forall_at hΦ hat)

/-- On any compact nonempty `C ⊆ S` with `BddBelow (Φ '' C)`, `TendstoLowerInProbOn` yields
scalar lower approximation in probability of `sInf (Φ '' C)` by `sInf (Φn i ω '' C)` whenever
`Φn i ω '' C` is eventually almost everywhere bounded below. -/
theorem tendstoLowerInProb_sInf_of_tendstoLowerInProbOn {Ω ι X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ}
    {S C : Set X} (hCS : C ⊆ S) (hC : IsCompact C) (hne : C.Nonempty)
    (hΦC : BddBelow (Φ '' C))
    (hbdd : ∀ᶠ i in l, ∀ᵐ ω ∂μ, BddBelow (Φn i ω '' C))
    (hlprob : TendstoLowerInProbOn μ Φn l Φ S) :
    VariationalAnalysis.TendstoLowerInProb μ (fun i ω ↦ sInf (Φn i ω '' C)) l
      (fun _ ↦ sInf (Φ '' C)) := by
  rw [VariationalAnalysis.tendstoLowerInProb_iff]
  intro δ hδ
  refine tendsto_measure_zero_of_ae_subset ?_
    ((tendstoLowerInProbOn_iff_bddBelow.mp hlprob) C hCS hC hne hΦC (δ / 2) (half_pos hδ))
  filter_upwards [hbdd] with i hi
  filter_upwards [hi] with ω hω (hinf : sInf (Φn i ω '' C) ≤ sInf (Φ '' C) - δ)
  have hlt : sInf (Φn i ω '' C) < sInf (Φ '' C) - δ / 2 := by linarith
  obtain ⟨_, ⟨u, hu, rfl⟩, hult⟩ := (csInf_lt_iff hω (hne.image _)).mp hlt
  exact ⟨u, hu, hult⟩

/-- Uniform lower-deviation control by a scalar process `ξ` satisfying
`VariationalAnalysis.TendstoLowerInProb μ ξ l (fun _ ↦ 0)` implies `TendstoLowerInProbOn` for
any objective `Φ : X → ℝ`. -/
theorem tendstoLowerInProbOn_of_uniform_tendstoLowerInProb {Ω ι X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ}
    {S : Set X} {ξ : ι → Ω → ℝ}
    (h_lb : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ∀ u ∈ S, ξ i ω ≤ Φn i ω u - Φ u)
    (hξ : VariationalAnalysis.TendstoLowerInProb μ ξ l (fun _ ↦ 0)) :
    TendstoLowerInProbOn μ Φn l Φ S := by
  intro C hCS _ _ b hb δ hδ
  refine tendsto_measure_zero_of_ae_subset ?_
    (VariationalAnalysis.tendstoLowerInProb_iff.mp hξ δ hδ)
  filter_upwards [h_lb] with i hi
  filter_upwards [hi] with ω hω ⟨u, huC, hult⟩
  have hle : ξ i ω ≤ Φn i ω u - Φ u := hω u (hCS huC)
  have hbu : b ≤ Φ u := hb u huC
  change ξ i ω ≤ 0 - δ
  linarith

/-- Uniform deviation convergence in probability to `0` implies `TendstoLowerInProbOn` for any
objective `Φ : X → ℝ`, without requiring lower semicontinuity of `Φ`. -/
theorem tendstoLowerInProbOn_of_uniform_tendstoInMeasure {Ω ι X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {μ : Measure Ω} {Φn : ι → Ω → X → ℝ} {l : Filter ι} {Φ : X → ℝ}
    {S : Set X} {supDev : ι → Ω → ℝ}
    (hdev : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ∀ u ∈ S, |Φn i ω u - Φ u| ≤ supDev i ω)
    (hlim : TendstoInMeasure μ supDev l (fun _ ↦ 0)) :
    TendstoLowerInProbOn μ Φn l Φ S := by
  refine tendstoLowerInProbOn_of_uniform_tendstoLowerInProb (ξ := fun i ω ↦ -supDev i ω) ?_ ?_
  · filter_upwards [hdev] with i hi
    filter_upwards [hi] with ω hω u hu
    have h1 : -(Φn i ω u - Φ u) ≤ |Φn i ω u - Φ u| := neg_le_abs _
    have h2 : |Φn i ω u - Φ u| ≤ supDev i ω := hω u hu
    linarith
  · refine VariationalAnalysis.tendstoLowerInProb_of_tendstoInMeasure ?_
    rw [tendstoInMeasure_iff_dist] at hlim ⊢
    intro ε hε
    simpa only [Real.dist_eq, sub_zero, abs_neg] using hlim ε hε

end LegacyBridges

/-! ### 4. Argmin Consistency and Optimal-Value Convergence -/

section ArgminAndOptimalValues

/-- Consistency of approximate minimizers under guarded setwise lower approximation in
probability and upper approximation at a minimizer `xStar ∈ Optimization.argminOn S Φ`
(generalizing Vogel and Lachout, Part I, Theorem 4.3 to `γ`-approximate minimizers with
`γ₊ → 0` in probability). -/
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
      (𝓝 0) :=
  VariationalAnalysis.tendsto_measure_infDist_argminOn_gt_zero_of_approx hS hΦ
    ((tendstoLowerInProbOn_iff_legacy_of_lowerSemicontinuousOn hΦ).mp hlprob)
    hxStar hup hγ hxHat hε

/-- Consistency of exact minimizers under guarded setwise lower approximation in probability and
upper approximation at a minimizer `xStar ∈ Optimization.argminOn S Φ` (Vogel and Lachout,
Part I, Theorem 4.3). -/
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
  VariationalAnalysis.tendsto_measure_infDist_argminOn_gt_zero hS hΦ
    ((tendstoLowerInProbOn_iff_legacy_of_lowerSemicontinuousOn hΦ).mp hlprob)
    hxStar hup hxHat hε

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
  VariationalAnalysis.tendsto_measure_infDist_argminOn_gt_zero_of_tendstoInMeasure hS hΦ
    ((tendstoLowerInProbOn_iff_legacy_of_lowerSemicontinuousOn hΦ).mp hlprob)
    hxStar hup hxHat hε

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
      (𝓝 0) :=
  VariationalAnalysis.tendsto_measureReal_infDist_argminOn_gt_zero hS hΦ
    ((tendstoLowerInProbOn_iff_legacy_of_lowerSemicontinuousOn hΦ).mp hlprob)
    hxStar hup hxHat hε

/-- Convergence in measure of optimal values `sInf (Φn i ω '' S)` to `sInf (Φ '' S)` under
guarded setwise lower approximation in probability, upper approximation at a minimizer, and
a.e. lower boundedness of `Φn i ω '' S` (Vogel and Lachout, Part I, Theorem 4.3). -/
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
  have hsInf : sInf (Φ '' S) = Φ xStar :=
    VariationalAnalysis.csInf_image_eq_of_mem_argminOn hxStar
  refine tendsto_measure_zero_of_ae_subset_union ?_
    (hlprob S Subset.rfl hS hne (Φ xStar) (fun _ hy ↦ hxStar.2 hy) (δ / 2) (half_pos hδ))
    (hup δ hδ)
  filter_upwards [hbdd] with i hi
  filter_upwards [hi] with ω hω (hdist : δ ≤ dist (sInf (Φn i ω '' S)) (sInf (Φ '' S)))
  rw [Real.dist_eq, le_abs'] at hdist
  rcases hdist with h_lo | h_hi
  · left
    have hlt : sInf (Φn i ω '' S) < sInf (Φ '' S) - δ / 2 := by linarith
    obtain ⟨_, ⟨u, hu, rfl⟩, hult⟩ := (csInf_lt_iff hω (hne.image _)).mp hlt
    exact ⟨u, hu, by linarith⟩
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

end ArgminAndOptimalValues

/-! ### 5. Separation and Convergence Examples -/

example :
    let S : Set ℝ := Icc 0 1
    let Φ : ℝ → ℝ := fun x ↦ if x = 0 then 0 else -1 / x
    TendstoLowerInProbOn (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) ↦ Φ) atTop Φ S ∧
      ¬ VariationalAnalysis.TendstoLowerInProbOn (Measure.dirac ())
        (fun (_ : ℕ) (_ : Unit) ↦ Φ) atTop Φ S := by
  intro S Φ
  refine ⟨tendstoLowerInProbOn_const (Measure.dirac ()) atTop Φ S, fun hleg ↦ ?_⟩
  have h_not_bdd : ¬ BddBelow (Φ '' S) := by
    rintro ⟨M, hM⟩
    set c : ℝ := max (-M) 0 + 2
    have hc_pos : 0 < c := by positivity
    have hc_gt1 : 1 < c := by
      have hmax : 0 ≤ max (-M) 0 := le_max_right _ _
      linarith
    have hx_pos : 0 < 1 / c := one_div_pos.mpr hc_pos
    have hx_le1 : 1 / c ≤ 1 := (one_div_le hc_pos zero_lt_one).mpr (by linarith)
    have hxS : 1 / c ∈ S := ⟨hx_pos.le, hx_le1⟩
    have hle : M ≤ Φ (1 / c) := hM (mem_image_of_mem Φ hxS)
    have hval : Φ (1 / c) = -c := by
      simp only [Φ, one_div, inv_eq_zero, hc_pos.ne', ↓reduceIte, div_inv_eq_mul, neg_mul,
        one_mul]
    have hM_ge : -c < M := by
      have hmax : -M ≤ max (-M) 0 := le_max_left _ _
      linarith
    linarith
  have hsInf0 : sInf (Φ '' S) = 0 := Real.sInf_of_not_bddBelow h_not_bdd
  have hlim := (VariationalAnalysis.tendstoLowerInProbOn_iff.mp hleg)
    S Subset.rfl isCompact_Icc ⟨0, ⟨le_rfl, zero_le_one⟩⟩ 1 one_pos
  have hset : ∀ _n : ℕ,
      {_ω : Unit | ∃ u ∈ S, Φ u < sInf (Φ '' S) - 1} = Set.univ := by
    intro _
    ext _
    refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
    have hhalf : Φ (1 / 2) = -2 := by
      simp only [Φ, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
      norm_num
    linarith [hsInf0]
  have hconst : (fun _ : ℕ ↦ Measure.dirac ()
      {_ω : Unit | ∃ u ∈ S, Φ u < sInf (Φ '' S) - 1}) = fun _ ↦ (1 : ℝ≥0∞) := by
    funext n
    rw [hset n, measure_univ]
  rw [hconst] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

example :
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
      Tendsto (fun n : ℕ ↦ Measure.dirac () {_ω : Unit | δ ≤ dist (1 / ((n : ℝ) + 1)) 0})
        atTop (𝓝 0) := by
    intro δ hδ
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim δ hδ)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hlt : dist (1 / ((n : ℝ) + 1)) 0 < δ := hN n hn
    have hset : {_ω : Unit | δ ≤ dist (1 / ((n : ℝ) + 1)) 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ not_le.mpr hlt h
    rw [hset, measure_empty]
  have h_sup : TendstoInMeasure (Measure.dirac ())
      (fun (n : ℕ) (_ : Unit) ↦ 1 / ((n : ℝ) + 1)) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_iff_dist.mpr h_unif
  have hlprob : TendstoLowerInProbOn (Measure.dirac ()) Φn atTop Φ S := by
    refine tendstoLowerInProbOn_of_uniform_tendstoInMeasure ?_ h_sup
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

end PaperLib.EpiConvergence
