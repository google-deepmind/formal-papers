/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.MetricSpace.Equivalence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Probability.Process.PathLaw.Basic

import PaperLib.MeasureTheory.Measure.PsiWeak
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Qualitative, Asymptotic, and Finite-Sample Robustness of Estimators

This module develops general criteria for qualitative, asymptotic, and finite-sample robustness of
sequences of estimators `T_hat : ℕ → Ω → Γ` (`1 ≤ n`) on a statistical model
`P : Θ → ProbabilityMeasure Ω`, built on `Metric.IsMetricFun`, `Metric.AreEquivalentMetrics`,
`Topology.MetrizesTopology`, and `MeasureTheory.metrizesTopology_levyProkhorovDist`:

1. **Qualitative, asymptotic, and finite-sample robustness**:
   `ProbabilityTheory.IsQualitativelyRobust`, `ProbabilityTheory.IsAsymptoticallyRobust`,
   `ProbabilityTheory.IsFiniteSampleRobust`, decomposition into asymptotic and finite-sample
   robustness, single-`n` characterization, equicontinuity in `levyProkhorovDist`, metric
   invariance, and monotonicity.
2. **Asymptotic continuity and generalized Hampel–Huber criterion**:
   `ProbabilityTheory.IsAsymptoticallyContinuousAt`, `ProbabilityTheory.IsAsymptoticallyContinuous`,
   `ProbabilityTheory.isAsymptoticallyRobust_of_comp` (requiring only `[PseudoMetricSpace Υ]`),
   `ProbabilityTheory.isAsymptoticallyRobust_of_id`, and expectation/variance criteria.
3. **Weak-consistency converse and finite-sample criteria**:
   `ProbabilityTheory.continuousOn_of_isAsymptoticallyRobust_of_tendstoInProbability` via bounded
   continuous cutoffs, continuous and a.e.-continuous finite-sample mapping criteria, and
   finite-horizon sup-metric product bridges via `TauCeti.Probability.prefixProj`.
4. **Non-vacuity and separation witnesses on `ℝ`**: the i.i.d. Gaussian sample mean and witnesses
   separating asymptotic and finite-sample robustness.

## References

* Henryk Zähle, *A definition of qualitative robustness for general point estimators, and
  examples*, arXiv:1406.7711 (2014) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Qualitative, asymptotic, and finite-sample robustness -/

section RobustnessDefs

variable {Θ Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

/-- A sequence of estimators `T_hat : ℕ → Ω → Γ` is *qualitatively `(dΘ, ρ)`-robust on `Θ₀`*
under `P` if `θ ↦ (P θ).map (T_hat n)` (`1 ≤ n`) is equicontinuous on `Θ₀`. -/
def IsQualitativelyRobust (dΘ : Θ → Θ → ℝ) (ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ)
    (P : Θ → ProbabilityMeasure Ω) (T_hat : ℕ → Ω → Γ) (Θ₀ : Set Θ) : Prop :=
  ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, 1 ≤ n →
    ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε

/-- A sequence of estimators `T_hat : ℕ → Ω → Γ` is *asymptotically `(dΘ, ρ)`-robust on `Θ₀`*
under `P` if local continuity holds uniformly for all sufficiently large `n ≥ n₀`. -/
def IsAsymptoticallyRobust (dΘ : Θ → Θ → ℝ) (ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ)
    (P : Θ → ProbabilityMeasure Ω) (T_hat : ℕ → Ω → Γ) (Θ₀ : Set Θ) : Prop :=
  ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n →
    ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε

/-- A sequence of estimators `T_hat : ℕ → Ω → Γ` is *finite-sample `(dΘ, ρ)`-robust on `Θ₀`*
under `P` if local continuity holds uniformly on every bounded window `1 ≤ n ≤ n₀`. -/
def IsFiniteSampleRobust (dΘ : Θ → Θ → ℝ) (ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ)
    (P : Θ → ProbabilityMeasure Ω) (T_hat : ℕ → Ω → Γ) (Θ₀ : Set Θ) : Prop :=
  ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∀ n₀ : ℕ, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, 1 ≤ n → n ≤ n₀ →
    ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε

/-- Definitional expansion of `ProbabilityTheory.IsQualitativelyRobust`. -/
lemma isQualitativelyRobust_def (dΘ : Θ → Θ → ℝ)
    (ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ) (P : Θ → ProbabilityMeasure Ω)
    (T_hat : ℕ → Ω → Γ) (Θ₀ : Set Θ) : IsQualitativelyRobust dΘ ρ P T_hat Θ₀ =
      (∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, 1 ≤ n →
        ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsQualitativelyRobust`. -/
lemma isQualitativelyRobust_iff {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ} {P : Θ → ProbabilityMeasure Ω}
    {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ} : IsQualitativelyRobust dΘ ρ P T_hat Θ₀ ↔
      ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, 1 ≤ n →
        ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε := by
  rfl

/-- Definitional expansion of `ProbabilityTheory.IsAsymptoticallyRobust`. -/
lemma isAsymptoticallyRobust_def (dΘ : Θ → Θ → ℝ)
    (ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ) (P : Θ → ProbabilityMeasure Ω)
    (T_hat : ℕ → Ω → Γ) (Θ₀ : Set Θ) : IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀ =
      (∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n →
          ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsAsymptoticallyRobust`. -/
lemma isAsymptoticallyRobust_iff {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ} {P : Θ → ProbabilityMeasure Ω}
    {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ} : IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀ ↔
      ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n →
          ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε := by
  rfl

/-- Definitional expansion of `ProbabilityTheory.IsFiniteSampleRobust`. -/
lemma isFiniteSampleRobust_def (dΘ : Θ → Θ → ℝ)
    (ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ) (P : Θ → ProbabilityMeasure Ω)
    (T_hat : ℕ → Ω → Γ) (Θ₀ : Set Θ) : IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ =
      (∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∀ n₀ : ℕ, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ →
        ∀ n, 1 ≤ n → n ≤ n₀ → ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsFiniteSampleRobust`. -/
lemma isFiniteSampleRobust_iff {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ} {P : Θ → ProbabilityMeasure Ω}
    {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ} : IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ ↔
      ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∀ n₀ : ℕ, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ →
        ∀ n, 1 ≤ n → n ≤ n₀ → ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε := by
  rfl

/-- Strict-inequality characterization of qualitative robustness. -/
theorem isQualitativelyRobust_iff_lt {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ} :
    IsQualitativelyRobust dΘ ρ P T_hat Θ₀ ↔ ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀,
      dΘ θ₁ θ₂ < δ → ∀ n, 1 ≤ n → ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) < ε :=
  ⟨fun h θ₁ hθ₁ ε hε ↦ let ⟨δ, hδ, hδr⟩ := h θ₁ hθ₁ (ε / 2) (half_pos hε)
    ⟨δ, hδ, fun θ₂ hθ₂ hlt n hn ↦ (hδr θ₂ hθ₂ hlt.le n hn).trans_lt (half_lt_self hε)⟩,
   fun h θ₁ hθ₁ ε hε ↦ let ⟨δ, hδ, hδr⟩ := h θ₁ hθ₁ ε hε
    ⟨δ / 2, half_pos hδ, fun θ₂ hθ₂ hle n hn ↦
      (hδr θ₂ hθ₂ (hle.trans_lt (half_lt_self hδ)) n hn).le⟩⟩

/-- Qualitative robustness holds iff both asymptotic and finite-sample robustness hold. -/
theorem isQualitativelyRobust_iff_isAsymptoticallyRobust_and_isFiniteSampleRobust
    {dΘ : Θ → Θ → ℝ} {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ} :
    IsQualitativelyRobust dΘ ρ P T_hat Θ₀ ↔
      IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀ ∧ IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ := by
  refine ⟨fun h ↦ ⟨fun θ₁ hθ₁ ε hε ↦ let ⟨δ, hδ, hδr⟩ := h θ₁ hθ₁ ε hε
      ⟨δ, hδ, 1, le_rfl, fun θ₂ hθ₂ hle n hn ↦ hδr θ₂ hθ₂ hle n hn⟩,
    fun θ₁ hθ₁ ε hε _ ↦ let ⟨δ, hδ, hδr⟩ := h θ₁ hθ₁ ε hε
      ⟨δ, hδ, fun θ₂ hθ₂ hle n hn _ ↦ hδr θ₂ hθ₂ hle n hn⟩⟩, ?_⟩
  rintro ⟨ha, hf⟩ θ₁ hθ₁ ε hε
  obtain ⟨δ₁, hδ₁, n₀, hn₀, h₁⟩ := ha θ₁ hθ₁ ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hf θ₁ hθ₁ ε hε n₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ₂ hθ₂ hle n hn ↦ ?_⟩
  rcases le_total n₀ n with hge | hle'
  · exact h₁ θ₂ hθ₂ (hle.trans (min_le_left _ _)) n hge
  · exact h₂ θ₂ hθ₂ (hle.trans (min_le_right _ _)) n hn hle'

/-- Finite-sample robustness is equivalent to `(dΘ, ρ)`-continuity at each sample size `n ≥ 1`. -/
theorem isFiniteSampleRobust_iff_forall_eq {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ} :
    IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ ↔ ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∀ n : ℕ, 1 ≤ n → ∃ δ > 0,
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε := by
  refine ⟨fun h θ₁ hθ₁ ε hε n hn ↦ let ⟨δ, hδ, hδr⟩ := h θ₁ hθ₁ ε hε n
      ⟨δ, hδ, fun θ₂ hθ₂ hle ↦ hδr θ₂ hθ₂ hle n hn le_rfl⟩,
    fun h θ₁ hθ₁ ε hε n₀ ↦ ?_⟩
  induction n₀ with
  | zero => exact ⟨1, one_pos, fun _ _ _ n hn₁ hn₀ ↦ absurd (hn₁.trans hn₀) (by decide)⟩
  | succ k ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih
    obtain ⟨δ₂, hδ₂, h₂⟩ := h θ₁ hθ₁ ε hε (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ₂ hθ₂ hle n hn₁ hn₂ ↦ ?_⟩
    rcases eq_or_lt_of_le hn₂ with rfl | hlt
    · exact h₂ θ₂ hθ₂ (hle.trans (min_le_right _ _))
    · exact h₁ θ₂ hθ₂ (hle.trans (min_le_left _ _)) n hn₁ (Nat.lt_succ_iff.mp hlt)

/-- Qualitative robustness for `(dΘ, levyProkhorovDist)` on `Θ₀` is equivalent to equicontinuity
of `n ↦ (fun θ : Θ₀ ↦ LevyProkhorov.ofMeasure ((P θ.1).map (T_hat n.1)))`. -/
theorem isQualitativelyRobust_iff_equicontinuous {dΘ : Θ → Θ → ℝ} [TopologicalSpace Θ]
    (hdΘ : Topology.MetrizesTopology dΘ) [PseudoMetricSpace Γ] [OpensMeasurableSpace Γ]
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ} :
    IsQualitativelyRobust dΘ (fun μ ν ↦ levyProkhorovDist (μ : Measure Γ) (ν : Measure Γ))
        P T_hat Θ₀ ↔ Equicontinuous (fun (n : {k : ℕ // 1 ≤ k}) (θ : Θ₀) ↦
      LevyProkhorov.ofMeasure ((P θ.val).map (T_hat n.val))) := by
  rw [isQualitativelyRobust_iff_lt, Equicontinuous]
  constructor
  · intro h ⟨θ₁, hθ₁⟩
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨δ, hδ, hδr⟩ := h θ₁ hθ₁ ε hε
    rw [nhds_subtype_eq_comap, Filter.eventually_comap, Filter.eventually_iff,
      hdΘ.mem_nhds_iff (s := _)]
    refine ⟨δ, hδ, fun θ₂ hθ₂_lt x hx ⟨n, hn⟩ ↦ ?_⟩
    subst hx
    simpa [LevyProkhorov.dist_probabilityMeasure_def] using hδr x.val x.property hθ₂_lt n hn
  · intro h θ₁ hθ₁ ε hε
    have h1 := (Metric.equicontinuousAt_iff_right.mp (h ⟨θ₁, hθ₁⟩)) ε hε
    rw [nhds_subtype_eq_comap, Filter.eventually_comap, Filter.eventually_iff,
      hdΘ.mem_nhds_iff (s := _)] at h1
    obtain ⟨δ, hδ, hδr⟩ := h1
    exact ⟨δ, hδ, fun θ₂ hθ₂ hlt n hn ↦ by
      simpa [LevyProkhorov.dist_probabilityMeasure_def] using hδr θ₂ hlt ⟨θ₂, hθ₂⟩ rfl ⟨n, hn⟩⟩

section InvarianceAndMonotonicity

variable {dΘ dΘ' dΘ₁ dΘ₂ : Θ → Θ → ℝ}
  {ρ ρ₁ ρ₂ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
  {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ}

/-- Replacing `dΘ` by a topologically equivalent metric preserves qualitative robustness. -/
theorem IsQualitativelyRobust.congr_metric (h : IsQualitativelyRobust dΘ ρ P T_hat Θ₀)
    (heq : Metric.AreEquivalentMetrics dΘ dΘ') : IsQualitativelyRobust dΘ' ρ P T_hat Θ₀ :=
  fun θ₁ hθ₁ ε hε ↦ let ⟨δ, hδ, hδr⟩ := h θ₁ hθ₁ ε hε
    let ⟨δ', hδ', hδ'₁⟩ := (Metric.areEquivalentMetrics_iff_le.mp heq θ₁).2 δ hδ
    ⟨δ', hδ', fun θ₂ hθ₂ hle n hn ↦ hδr θ₂ hθ₂ (hδ'₁ θ₂ hle) n hn⟩

/-- Topological equivalence of domain metrics preserves qualitative robustness. -/
theorem isQualitativelyRobust_iff_of_areEquivalentMetrics
    (heq : Metric.AreEquivalentMetrics dΘ dΘ') :
    IsQualitativelyRobust dΘ ρ P T_hat Θ₀ ↔ IsQualitativelyRobust dΘ' ρ P T_hat Θ₀ :=
  ⟨fun h ↦ h.congr_metric heq, fun h ↦ h.congr_metric heq.symm⟩

/-- Replacing `dΘ` by a topologically equivalent metric preserves asymptotic robustness. -/
theorem IsAsymptoticallyRobust.congr_metric (h : IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀)
    (heq : Metric.AreEquivalentMetrics dΘ dΘ') : IsAsymptoticallyRobust dΘ' ρ P T_hat Θ₀ :=
  fun θ₁ hθ₁ ε hε ↦ let ⟨δ, hδ, n₀, hn₀, hδr⟩ := h θ₁ hθ₁ ε hε
    let ⟨δ', hδ', hδ'₁⟩ := (Metric.areEquivalentMetrics_iff_le.mp heq θ₁).2 δ hδ
    ⟨δ', hδ', n₀, hn₀, fun θ₂ hθ₂ hle n hn ↦ hδr θ₂ hθ₂ (hδ'₁ θ₂ hle) n hn⟩

/-- Topological equivalence of domain metrics preserves asymptotic robustness. -/
theorem isAsymptoticallyRobust_iff_of_areEquivalentMetrics
    (heq : Metric.AreEquivalentMetrics dΘ dΘ') :
    IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀ ↔ IsAsymptoticallyRobust dΘ' ρ P T_hat Θ₀ :=
  ⟨fun h ↦ h.congr_metric heq, fun h ↦ h.congr_metric heq.symm⟩

/-- Replacing `dΘ` by a topologically equivalent metric preserves finite-sample robustness. -/
theorem IsFiniteSampleRobust.congr_metric (h : IsFiniteSampleRobust dΘ ρ P T_hat Θ₀)
    (heq : Metric.AreEquivalentMetrics dΘ dΘ') : IsFiniteSampleRobust dΘ' ρ P T_hat Θ₀ :=
  fun θ₁ hθ₁ ε hε n₀ ↦ let ⟨δ, hδ, hδr⟩ := h θ₁ hθ₁ ε hε n₀
    let ⟨δ', hδ', hδ'₁⟩ := (Metric.areEquivalentMetrics_iff_le.mp heq θ₁).2 δ hδ
    ⟨δ', hδ', fun θ₂ hθ₂ hle n hn₁ hn₂ ↦ hδr θ₂ hθ₂ (hδ'₁ θ₂ hle) n hn₁ hn₂⟩

/-- Topological equivalence of domain metrics preserves finite-sample robustness. -/
theorem isFiniteSampleRobust_iff_of_areEquivalentMetrics
    (heq : Metric.AreEquivalentMetrics dΘ dΘ') :
    IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ ↔ IsFiniteSampleRobust dΘ' ρ P T_hat Θ₀ :=
  ⟨fun h ↦ h.congr_metric heq, fun h ↦ h.congr_metric heq.symm⟩

/-- Qualitative robustness transfers to any pointwise larger domain distance `dΘ₂ ≥ dΘ₁`. -/
theorem IsQualitativelyRobust.mono_domain (h : IsQualitativelyRobust dΘ₁ ρ P T_hat Θ₀)
    (hle : ∀ θ₁ ∈ Θ₀, ∀ θ₂ ∈ Θ₀, dΘ₁ θ₁ θ₂ ≤ dΘ₂ θ₁ θ₂) :
    IsQualitativelyRobust dΘ₂ ρ P T_hat Θ₀ :=
  fun θ₁ hθ₁ ε hε ↦ let ⟨δ, hδ, hδr⟩ := h θ₁ hθ₁ ε hε
    ⟨δ, hδ, fun θ₂ hθ₂ h₂ n hn ↦ hδr θ₂ hθ₂ ((hle θ₁ hθ₁ θ₂ hθ₂).trans h₂) n hn⟩

/-- Asymptotic robustness transfers to any pointwise larger domain distance `dΘ₂ ≥ dΘ₁`. -/
theorem IsAsymptoticallyRobust.mono_domain (h : IsAsymptoticallyRobust dΘ₁ ρ P T_hat Θ₀)
    (hle : ∀ θ₁ ∈ Θ₀, ∀ θ₂ ∈ Θ₀, dΘ₁ θ₁ θ₂ ≤ dΘ₂ θ₁ θ₂) :
    IsAsymptoticallyRobust dΘ₂ ρ P T_hat Θ₀ :=
  fun θ₁ hθ₁ ε hε ↦ let ⟨δ, hδ, n₀, hn₀, hδr⟩ := h θ₁ hθ₁ ε hε
    ⟨δ, hδ, n₀, hn₀, fun θ₂ hθ₂ h₂ n hn ↦ hδr θ₂ hθ₂ ((hle θ₁ hθ₁ θ₂ hθ₂).trans h₂) n hn⟩

/-- Finite-sample robustness transfers to any pointwise larger domain distance `dΘ₂ ≥ dΘ₁`. -/
theorem IsFiniteSampleRobust.mono_domain (h : IsFiniteSampleRobust dΘ₁ ρ P T_hat Θ₀)
    (hle : ∀ θ₁ ∈ Θ₀, ∀ θ₂ ∈ Θ₀, dΘ₁ θ₁ θ₂ ≤ dΘ₂ θ₁ θ₂) :
    IsFiniteSampleRobust dΘ₂ ρ P T_hat Θ₀ :=
  fun θ₁ hθ₁ ε hε n₀ ↦ let ⟨δ, hδ, hδr⟩ := h θ₁ hθ₁ ε hε n₀
    ⟨δ, hδ, fun θ₂ hθ₂ h₂ n hn₁ hn₂ ↦ hδr θ₂ hθ₂ ((hle θ₁ hθ₁ θ₂ hθ₂).trans h₂) n hn₁ hn₂⟩

/-- Qualitative robustness transfers to any pointwise smaller codomain distance `ρ₂ ≤ ρ₁`. -/
theorem IsQualitativelyRobust.mono_codomain (h : IsQualitativelyRobust dΘ ρ₁ P T_hat Θ₀)
    (hle : ∀ μ ν, ρ₂ μ ν ≤ ρ₁ μ ν) : IsQualitativelyRobust dΘ ρ₂ P T_hat Θ₀ :=
  fun θ₁ hθ₁ ε hε ↦ let ⟨δ, hδ, hδr⟩ := h θ₁ hθ₁ ε hε
    ⟨δ, hδ, fun θ₂ hθ₂ hle' n hn ↦ (hle _ _).trans (hδr θ₂ hθ₂ hle' n hn)⟩

/-- Asymptotic robustness transfers to any pointwise smaller codomain distance `ρ₂ ≤ ρ₁`. -/
theorem IsAsymptoticallyRobust.mono_codomain (h : IsAsymptoticallyRobust dΘ ρ₁ P T_hat Θ₀)
    (hle : ∀ μ ν, ρ₂ μ ν ≤ ρ₁ μ ν) : IsAsymptoticallyRobust dΘ ρ₂ P T_hat Θ₀ :=
  fun θ₁ hθ₁ ε hε ↦ let ⟨δ, hδ, n₀, hn₀, hδr⟩ := h θ₁ hθ₁ ε hε
    ⟨δ, hδ, n₀, hn₀, fun θ₂ hθ₂ hle' n hn ↦ (hle _ _).trans (hδr θ₂ hθ₂ hle' n hn)⟩

/-- Finite-sample robustness transfers to any pointwise smaller codomain distance `ρ₂ ≤ ρ₁`. -/
theorem IsFiniteSampleRobust.mono_codomain (h : IsFiniteSampleRobust dΘ ρ₁ P T_hat Θ₀)
    (hle : ∀ μ ν, ρ₂ μ ν ≤ ρ₁ μ ν) : IsFiniteSampleRobust dΘ ρ₂ P T_hat Θ₀ :=
  fun θ₁ hθ₁ ε hε n₀ ↦ let ⟨δ, hδ, hδr⟩ := h θ₁ hθ₁ ε hε n₀
    ⟨δ, hδ, fun θ₂ hθ₂ hle' n hn₁ hn₂ ↦ (hle _ _).trans (hδr θ₂ hθ₂ hle' n hn₁ hn₂)⟩

end InvarianceAndMonotonicity

end RobustnessDefs

/-! ### Asymptotic continuity and generalized Hampel–Huber criterion -/

section AsymptoticCriterion

/-- A sequence `V : ℕ → Υ → Γ` is *asymptotically `(dΥ, dΓ)`-continuous at `u₁`* if local
continuity holds uniformly for all `n ≥ n₀`. -/
def IsAsymptoticallyContinuousAt {Υ Γ : Type*} (dΥ : Υ → Υ → ℝ) (dΓ : Γ → Γ → ℝ)
    (V : ℕ → Υ → Γ) (u₁ : Υ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ u₂ : Υ, dΥ u₁ u₂ ≤ δ → ∀ n, n₀ ≤ n → dΓ (V n u₁) (V n u₂) ≤ ε

/-- A sequence `V : ℕ → Υ → Γ` is *asymptotically `(dΥ, dΓ)`-continuous* if it is asymptotically
continuous at every `u₁ : Υ`. -/
def IsAsymptoticallyContinuous {Υ Γ : Type*} (dΥ : Υ → Υ → ℝ) (dΓ : Γ → Γ → ℝ)
    (V : ℕ → Υ → Γ) : Prop := ∀ u₁ : Υ, IsAsymptoticallyContinuousAt dΥ dΓ V u₁

/-- Definitional expansion of `ProbabilityTheory.IsAsymptoticallyContinuousAt`. -/
lemma isAsymptoticallyContinuousAt_def {Υ Γ : Type*} (dΥ : Υ → Υ → ℝ) (dΓ : Γ → Γ → ℝ)
    (V : ℕ → Υ → Γ) (u₁ : Υ) : IsAsymptoticallyContinuousAt dΥ dΓ V u₁ =
      (∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ u₂ : Υ, dΥ u₁ u₂ ≤ δ → ∀ n, n₀ ≤ n → dΓ (V n u₁) (V n u₂) ≤ ε) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsAsymptoticallyContinuousAt`. -/
lemma isAsymptoticallyContinuousAt_iff {Υ Γ : Type*} {dΥ : Υ → Υ → ℝ}
    {dΓ : Γ → Γ → ℝ} {V : ℕ → Υ → Γ} {u₁ : Υ} : IsAsymptoticallyContinuousAt dΥ dΓ V u₁ ↔
      ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ u₂ : Υ, dΥ u₁ u₂ ≤ δ → ∀ n, n₀ ≤ n → dΓ (V n u₁) (V n u₂) ≤ ε := by
  rfl

/-- Definitional expansion of `ProbabilityTheory.IsAsymptoticallyContinuous`. -/
lemma isAsymptoticallyContinuous_def {Υ Γ : Type*} (dΥ : Υ → Υ → ℝ) (dΓ : Γ → Γ → ℝ)
    (V : ℕ → Υ → Γ) : IsAsymptoticallyContinuous dΥ dΓ V =
      (∀ u₁ : Υ, IsAsymptoticallyContinuousAt dΥ dΓ V u₁) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsAsymptoticallyContinuous`. -/
lemma isAsymptoticallyContinuous_iff {Υ Γ : Type*} {dΥ : Υ → Υ → ℝ}
    {dΓ : Γ → Γ → ℝ} {V : ℕ → Υ → Γ} : IsAsymptoticallyContinuous dΥ dΓ V ↔
      ∀ u₁ : Υ, IsAsymptoticallyContinuousAt dΥ dΓ V u₁ := by
  rfl

/-- A map continuous at `u₁` defines a constant asymptotically continuous sequence at `u₁`. -/
theorem isAsymptoticallyContinuousAt_of_continuousAt {Υ Γ : Type*} [PseudoMetricSpace Υ]
    [PseudoMetricSpace Γ] {V : Υ → Γ} {u₁ : Υ} (hV : ContinuousAt V u₁) :
    IsAsymptoticallyContinuousAt dist dist (fun _ ↦ V) u₁ := fun ε hε ↦
  let ⟨δ, hδ, hδV⟩ := Metric.continuousAt_iff.mp hV ε hε
  ⟨δ / 2, half_pos hδ, 1, le_rfl, fun _ hu₂ _ _ ↦ by
    rw [dist_comm]
    exact (hδV (by rw [dist_comm]; exact hu₂.trans_lt (half_lt_self hδ))).le⟩

/-- A continuous map defines a constant asymptotically continuous sequence. -/
theorem isAsymptoticallyContinuous_of_continuous {Υ Γ : Type*} [PseudoMetricSpace Υ]
    [PseudoMetricSpace Γ] {V : Υ → Γ} (hV : Continuous V) :
    IsAsymptoticallyContinuous dist dist (fun _ ↦ V) :=
  fun _ ↦ isAsymptoticallyContinuousAt_of_continuousAt hV.continuousAt

/-- An equicontinuous family of maps is asymptotically continuous. -/
theorem isAsymptoticallyContinuous_of_equicontinuous {Υ Γ : Type*} [PseudoMetricSpace Υ]
    [PseudoMetricSpace Γ] {V : ℕ → Υ → Γ} (hV : Equicontinuous V) :
    IsAsymptoticallyContinuous dist dist V := fun u₁ ε hε ↦
  let ⟨δ, hδ, hδV⟩ := Metric.equicontinuousAt_iff.mp (hV u₁) ε hε
  ⟨δ / 2, half_pos hδ, 1, le_rfl, fun u₂ hu₂ n _ ↦
    (hδV u₂ (by rw [dist_comm]; exact hu₂.trans_lt (half_lt_self hδ)) n).le⟩

/-- Direct Dirac-case Strassen `(ii) → (i)` inequality. -/
theorem levyProkhorovDist_dirac_le_of_measure_gt_le {Γ : Type*} [PseudoMetricSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {ν : Measure Γ} [IsProbabilityMeasure ν]
    {s₀ : Γ} {r : ℝ} (hr : 0 ≤ r) (hν : ν {s | r < dist s s₀} ≤ ENNReal.ofReal r) :
    levyProkhorovDist (Measure.dirac s₀) ν ≤ r := by
  refine levyProkhorovDist_le_of_forall_le (Measure.dirac s₀) ν hr fun ε A hε hA ↦ ?_
  by_cases hs₀ : s₀ ∈ A
  · rw [Measure.dirac_apply' _ hA, Set.indicator_of_mem hs₀, Pi.one_apply]
    have hsub : {s : Γ | dist s s₀ ≤ r} ⊆ thickening ε A :=
      fun s hs ↦ ball_subset_thickening hs₀ ε (lt_of_le_of_lt hs hε)
    have hunion : (Set.univ : Set Γ) = {s | dist s s₀ ≤ r} ∪ {s | r < dist s s₀} := by
      ext s; simp [le_or_gt]
    have huniv : (1 : ℝ≥0∞) ≤ ν {s : Γ | dist s s₀ ≤ r} + ν {s | r < dist s s₀} :=
      (measure_univ.symm.trans (congrArg ν hunion)).trans_le (measure_union_le _ _)
    exact huniv.trans (add_le_add (measure_mono hsub) (hν.trans (ENNReal.ofReal_le_ofReal hε.le)))
  · rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem hs₀]
    exact bot_le

private lemma levyProkhorovDist_map_le_of_dirac_bound {Θ Ω Γ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    {dΘ : Θ → Θ → ℝ} {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ}
    {θ₁ θ₂ : Θ} {δ ε : ℝ} {n : ℕ} (hθ₁ : θ₁ ∈ Θ₀) (hθ₂ : θ₂ ∈ Θ₀) (hε : 0 < ε)
    (hdΘ : dΘ θ₁ θ₁ = 0) (hδ : 0 < δ) (hle : dΘ θ₁ θ₂ ≤ δ) (s₀ : Γ)
    (hT_hat_meas : ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hbound : ∀ θ' ∈ Θ₀, dΘ θ₁ θ' ≤ δ →
      (P θ' : Measure Ω) {ω | ε / 2 < dist (T_hat n ω) s₀} ≤ ENNReal.ofReal (ε / 2)) :
    levyProkhorovDist (((P θ₁).map (T_hat n) : ProbabilityMeasure Γ) : Measure Γ)
      (((P θ₂).map (T_hat n) : ProbabilityMeasure Γ) : Measure Γ) ≤ ε := by
  have hopen : IsOpen {s : Γ | ε / 2 < dist s s₀} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hdirac : ∀ θ' ∈ Θ₀, dΘ θ₁ θ' ≤ δ →
      levyProkhorovDist (Measure.dirac s₀) ((P θ' : Measure Ω).map (T_hat n)) ≤ ε / 2 :=
    fun θ' hθ' hle' ↦ levyProkhorovDist_dirac_le_of_measure_gt_le (half_pos hε).le <| by
      rw [Measure.map_apply_of_aemeasurable (hT_hat_meas θ' hθ') hopen.measurableSet]
      exact hbound θ' hθ' hle'
  have h1 : levyProkhorovDist (((P θ₁).map (T_hat n) : ProbabilityMeasure Γ) : Measure Γ)
      (Measure.dirac s₀) ≤ ε / 2 := by
    rw [levyProkhorovDist_comm]; exact hdirac θ₁ hθ₁ (hdΘ ▸ hδ.le)
  exact (levyProkhorovDist_triangle _ (Measure.dirac s₀) _).trans
    ((add_le_add h1 (hdirac θ₂ hθ₂ hle)).trans_eq (add_halves ε))

/-- **Generalized Hampel–Huber asymptotic robustness criterion**. -/
theorem isAsymptoticallyRobust_of_comp {Θ Ω Υ Γ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Υ] [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    {dΘ : Θ → Θ → ℝ} {P : Θ → ProbabilityMeasure Ω} {T : ℕ → Θ → Γ} {T_hat : ℕ → Ω → Γ}
    {U : Θ → Υ} {U_hat : ℕ → Ω → Υ} {V : ℕ → Υ → Γ} {Θ₀ : Set Θ} (hdΘ : ∀ θ ∈ Θ₀, dΘ θ θ = 0)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, T n θ = V n (U θ))
    (hT_hat : ∀ n, 1 ≤ n → ∀ ω, T_hat n ω = V n (U_hat n ω))
    (hU : ∀ θ₁ ∈ Θ₀, ∀ η > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dist (U θ₁) (U θ₂) ≤ η)
    (hV : ∀ θ₁ ∈ Θ₀, IsAsymptoticallyContinuousAt dist dist V (U θ₁))
    (hb : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n →
        (P θ₂ : Measure Ω) {ω | η ≤ dist (U_hat n ω) (U θ₂)} ≤ ENNReal.ofReal ε) :
    IsAsymptoticallyRobust dΘ
      (fun μ ν ↦ levyProkhorovDist (μ : Measure Γ) (ν : Measure Γ)) P T_hat Θ₀ := by
  intro θ₁ hθ₁ ε hε
  obtain ⟨two_eta, htwo_eta, n₀V, hn₀V, hVn⟩ := hV θ₁ hθ₁ (ε / 2) (half_pos hε)
  let η : ℝ := two_eta / 2
  have hη : 0 < η := half_pos htwo_eta
  have h2η : two_eta = η + η := (add_halves two_eta).symm
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := hU θ₁ hθ₁ η hη
  obtain ⟨δ₂, hδ₂, n₀b, hn₀b, hδ₂b⟩ := hb θ₁ hθ₁ (ε / 2) (half_pos hε) η hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max n₀V n₀b, le_trans hn₀V (le_max_left _ _), ?_⟩
  intro θ₂ hθ₂ hle n hn
  have hn1 : 1 ≤ n := le_trans hn₀V (le_trans (le_max_left _ _) hn)
  refine levyProkhorovDist_map_le_of_dirac_bound hθ₁ hθ₂ hε (hdΘ θ₁ hθ₁)
    (lt_min hδ₁ hδ₂) hle (T n θ₁) (hT_hat_meas n hn1) fun θ' hθ' hle' ↦ ?_
  have hsub : {ω : Ω | ε / 2 < dist (T_hat n ω) (T n θ₁)} ⊆
      {ω : Ω | η ≤ dist (U_hat n ω) (U θ')} := by
    intro ω hω; change ε / 2 < dist (T_hat n ω) (T n θ₁) at hω
    have hgt : two_eta < dist (U θ₁) (U_hat n ω) := by
      by_contra hle_u; push Not at hle_u
      have hbad := hVn (U_hat n ω) hle_u n (le_trans (le_max_left _ _) hn)
      rw [← hT n hn1 θ₁ hθ₁, ← hT_hat n hn1 ω, dist_comm] at hbad
      exact hω.not_ge hbad
    have hU_close := hδ₁U θ' hθ' (hle'.trans (min_le_left _ _))
    have htri := dist_triangle (U θ₁) (U θ') (U_hat n ω)
    rw [dist_comm (U θ') (U_hat n ω)] at htri
    change η ≤ dist (U_hat n ω) (U θ'); linarith [h2η]
  exact (measure_mono hsub).trans
    (hδ₂b θ' hθ' (hle'.trans (min_le_right _ _)) n (le_trans (le_max_right _ _) hn))

/-- Identity-map specialization of `isAsymptoticallyRobust_of_comp` needing only `η = ε / 2`. -/
theorem isAsymptoticallyRobust_of_id {Θ Ω Γ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {dΘ : Θ → Θ → ℝ} {P : Θ → ProbabilityMeasure Ω}
    {T : Θ → Γ} {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ} (hdΘ : ∀ θ ∈ Θ₀, dΘ θ θ = 0)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT : ∀ θ₁ ∈ Θ₀, ∀ η > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dist (T θ₁) (T θ₂) ≤ η)
    (hb : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n →
        (P θ₂ : Measure Ω) {ω | ε / 2 ≤ dist (T_hat n ω) (T θ₂)} ≤ ENNReal.ofReal ε) :
    IsAsymptoticallyRobust dΘ
      (fun μ ν ↦ levyProkhorovDist (μ : Measure Γ) (ν : Measure Γ)) P T_hat Θ₀ := by
  intro θ₁ hθ₁ ε hε
  obtain ⟨δ₁, hδ₁, hδ₁T⟩ := hT θ₁ hθ₁ (ε / 4) (by linarith)
  obtain ⟨δ₂, hδ₂, n₀, hn₀, hδ₂b⟩ := hb θ₁ hθ₁ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, n₀, hn₀, fun θ₂ hθ₂ hle n hn ↦ ?_⟩
  refine levyProkhorovDist_map_le_of_dirac_bound hθ₁ hθ₂ hε (hdΘ θ₁ hθ₁)
    (lt_min hδ₁ hδ₂) hle (T θ₁) (hT_hat_meas n (le_trans hn₀ hn)) fun θ' hθ' hle' ↦ ?_
  have hsub : {ω : Ω | ε / 2 < dist (T_hat n ω) (T θ₁)} ⊆
      {ω : Ω | (ε / 2) / 2 ≤ dist (T_hat n ω) (T θ')} := by
    intro ω hω; change ε / 2 < dist (T_hat n ω) (T θ₁) at hω
    have hT_close := hδ₁T θ' hθ' (hle'.trans (min_le_left _ _))
    have htri := dist_triangle (T_hat n ω) (T θ') (T θ₁)
    rw [dist_comm (T θ') (T θ₁)] at htri
    change (ε / 2) / 2 ≤ dist (T_hat n ω) (T θ'); linarith
  exact (measure_mono hsub).trans (hδ₂b θ' hθ' (hle'.trans (min_le_right _ _)) n hn)

/-- Markov-inequality sufficient condition for `isAsymptoticallyRobust_of_comp`. -/
theorem isAsymptoticallyRobust_of_integral_dist_le {Θ Ω Υ Γ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Υ] [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    {dΘ : Θ → Θ → ℝ} {P : Θ → ProbabilityMeasure Ω} {T : ℕ → Θ → Γ} {T_hat : ℕ → Ω → Γ}
    {U : Θ → Υ} {U_hat : ℕ → Ω → Υ} {V : ℕ → Υ → Γ} {Θ₀ : Set Θ} (hdΘ : ∀ θ ∈ Θ₀, dΘ θ θ = 0)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, T n θ = V n (U θ))
    (hT_hat : ∀ n, 1 ≤ n → ∀ ω, T_hat n ω = V n (U_hat n ω))
    (hU : ∀ θ₁ ∈ Θ₀, ∀ η > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dist (U θ₁) (U θ₂) ≤ η)
    (hV : ∀ θ₁ ∈ Θ₀, IsAsymptoticallyContinuousAt dist dist V (U θ₁))
    (hInt : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, Integrable (fun ω ↦ dist (U_hat n ω) (U θ)) (P θ))
    (hMean : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n → ∫ ω, dist (U_hat n ω) (U θ₂) ∂(P θ₂) ≤ ε) :
    IsAsymptoticallyRobust dΘ
      (fun μ ν ↦ levyProkhorovDist (μ : Measure Γ) (ν : Measure Γ)) P T_hat Θ₀ := by
  refine isAsymptoticallyRobust_of_comp hdΘ hT_hat_meas hT hT_hat hU hV fun θ₁ hθ₁ ε hε η hη ↦ ?_
  obtain ⟨δ, hδ, n₀, hn₀, hδM⟩ := hMean θ₁ hθ₁ (η * ε) (mul_pos hη hε)
  refine ⟨δ, hδ, n₀, hn₀, fun θ₂ hθ₂ hle n hn ↦ ?_⟩
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ ↦ dist_nonneg) (hInt n (le_trans hn₀ hn) θ₂ hθ₂) η
  have hreal : (P θ₂ : Measure Ω).real {ω | η ≤ dist (U_hat n ω) (U θ₂)} ≤ ε :=
    le_of_mul_le_mul_left (hmarkov.trans (hδM θ₂ hθ₂ hle n hn)) hη
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P θ₂ : Measure Ω) _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Unbiased-variance sufficient condition for `isAsymptoticallyRobust_of_comp` when `Υ = ℝ`. -/
theorem isAsymptoticallyRobust_of_variance_le {Θ Ω Γ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {dΘ : Θ → Θ → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T : ℕ → Θ → Γ} {T_hat : ℕ → Ω → Γ} {U : Θ → ℝ}
    {U_hat : ℕ → Ω → ℝ} {V : ℕ → ℝ → Γ} {Θ₀ : Set Θ} (hdΘ : ∀ θ ∈ Θ₀, dΘ θ θ = 0)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, T n θ = V n (U θ))
    (hT_hat : ∀ n, 1 ≤ n → ∀ ω, T_hat n ω = V n (U_hat n ω))
    (hU : ∀ θ₁ ∈ Θ₀, ∀ η > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dist (U θ₁) (U θ₂) ≤ η)
    (hV : ∀ θ₁ ∈ Θ₀, IsAsymptoticallyContinuousAt dist dist V (U θ₁))
    (hMem : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, MemLp (U_hat n) 2 (P θ))
    (hUnbiased : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, ∫ ω, U_hat n ω ∂(P θ) = U θ)
    (hVar : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n → variance (U_hat n) (P θ₂) ≤ ε) :
    IsAsymptoticallyRobust dΘ
      (fun μ ν ↦ levyProkhorovDist (μ : Measure Γ) (ν : Measure Γ)) P T_hat Θ₀ := by
  refine isAsymptoticallyRobust_of_comp hdΘ hT_hat_meas hT hT_hat hU hV fun θ₁ hθ₁ ε hε η hη ↦ ?_
  obtain ⟨δ, hδ, n₀, hn₀, hδV⟩ := hVar θ₁ hθ₁ (ε * η ^ 2) (mul_pos hε (sq_pos_of_pos hη))
  refine ⟨δ, hδ, n₀, hn₀, fun θ₂ hθ₂ hle n hn ↦ ?_⟩
  have hcheb := meas_ge_le_variance_div_sq (hMem n (le_trans hn₀ hn) θ₂ hθ₂) hη
  simp_rw [hUnbiased n (le_trans hn₀ hn) θ₂ hθ₂, ← Real.dist_eq] at hcheb
  exact hcheb.trans (ENNReal.ofReal_le_ofReal <|
    (div_le_div_of_nonneg_right (hδV θ₂ hθ₂ hle n hn) (sq_nonneg η)).trans_eq
      (mul_div_cancel_right₀ ε (sq_pos_of_pos hη).ne'))

/-- Direct `Γ = ℝ`, `V_n = id` specialization of `isAsymptoticallyRobust_of_variance_le`. -/
theorem isAsymptoticallyRobust_of_variance_le_id {Θ Ω : Type*} [MeasurableSpace Ω]
    {dΘ : Θ → Θ → ℝ} {P : Θ → ProbabilityMeasure Ω} {T : Θ → ℝ} {T_hat : ℕ → Ω → ℝ}
    {Θ₀ : Set Θ} (hdΘ : ∀ θ ∈ Θ₀, dΘ θ θ = 0)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT : ∀ θ₁ ∈ Θ₀, ∀ η > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dist (T θ₁) (T θ₂) ≤ η)
    (hMem : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, MemLp (T_hat n) 2 (P θ))
    (hUnbiased : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, ∫ ω, T_hat n ω ∂(P θ) = T θ)
    (hVar : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n → variance (T_hat n) (P θ₂) ≤ ε) :
    IsAsymptoticallyRobust dΘ
      (fun μ ν ↦ levyProkhorovDist (μ : Measure ℝ) (ν : Measure ℝ)) P T_hat Θ₀ :=
  isAsymptoticallyRobust_of_variance_le (V := fun _ ↦ id) (U := T) (U_hat := T_hat)
    hdΘ hT_hat_meas (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hT
    (fun _ _ ↦ isAsymptoticallyContinuous_of_continuous continuous_id _) hMem hUnbiased hVar

end AsymptoticCriterion

/-! ### Weak-consistency converse, finite-sample criteria, and finite-horizon products -/

section ConverseAndFiniteSample

/-- Convergence in probability to a constant `c` implies weak convergence to `Measure.dirac c`. -/
theorem tendsto_dirac_map_of_tendsto_measure_dist {Ω Γ : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    {P : ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {c : Γ}
    (hmeas : ∀ n, 1 ≤ n → AEMeasurable (T_hat n) P)
    (hprob : ∀ η > 0, Tendsto (fun n ↦ (P : Measure Ω) {ω | η ≤ dist (T_hat n ω) c})
      atTop (𝓝 0)) : Tendsto (fun n ↦ P.map (T_hat n)) atTop
      (𝓝 (⟨Measure.dirac c, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure Γ)) := by
  let μ₀ : ProbabilityMeasure Γ := ⟨Measure.dirac c, Measure.dirac.isProbabilityMeasure⟩
  change Tendsto (fun n ↦ P.map (T_hat n)) atTop (𝓝 μ₀)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [μ₀, ProbabilityMeasure.coe_mk]
  rw [integral_dirac' _ _ f.continuous.stronglyMeasurable, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hηf⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (ε / 2) (half_pos hε)
  have hreal : Tendsto (fun n ↦ (P : Measure Ω).real {ω | η ≤ dist (T_hat n ω) c}) atTop (𝓝 0) := by
    simpa [Measure.real, ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top _ _)] using
      hprob η hη
  have hev : ∀ᶠ n in atTop,
      (2 * ‖f‖ + 1) * (P : Measure Ω).real {ω | η ≤ dist (T_hat n ω) c} < ε / 2 :=
    (tendsto_const_nhds.mul hreal) (Iio_mem_nhds (by simpa only [mul_zero] using half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hN_bound, hn1⟩ := hN n hn
  have hclosed : MeasurableSet {y : Γ | η ≤ dist y c} :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  have hsub_map : ((P.map (T_hat n) : ProbabilityMeasure Γ) : Measure Γ).real
      {y : Γ | η ≤ dist y c} = (P : Measure Ω).real {ω | η ≤ dist (T_hat n ω) c} := by
    simp only [Measure.real, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply_of_aemeasurable (hmeas n hn1) hclosed]; rfl
  let g : Γ → ℝ := fun y ↦ ε / 2 +
    (2 * ‖f‖ + 1) * Set.indicator {y : Γ | η ≤ dist y c} (fun _ ↦ (1 : ℝ)) y
  have hpt : ∀ y, |f y - f c| ≤ g y := fun y ↦ by
    by_cases hy : η ≤ dist y c
    · have hfc : |f y - f c| ≤ 2 * ‖f‖ :=
        (abs_sub _ _).trans ((add_le_add (f.norm_coe_le_norm y) (f.norm_coe_le_norm c)).trans_eq
          (two_mul ‖f‖).symm)
      simpa [g, hy] using hfc.trans (by linarith [half_pos hε])
    · push Not at hy; simpa [g, hy] using (Real.dist_eq (f y) (f c) ▸ hηf hy).le
  have huniv : ((P.map (T_hat n) : ProbabilityMeasure Γ) : Measure Γ).real Set.univ = 1 := by
    simp [Measure.real]
  calc dist (∫ y, f y ∂((P.map (T_hat n) : ProbabilityMeasure Γ) : Measure Γ)) (f c)
      = |∫ y, (f y - f c) ∂((P.map (T_hat n) : ProbabilityMeasure Γ) : Measure Γ)| := by
        rw [Real.dist_eq, integral_sub (f.integrable _) (integrable_const _), integral_const,
          huniv, smul_eq_mul, one_mul]
    _ ≤ ∫ y, |f y - f c| ∂((P.map (T_hat n) : ProbabilityMeasure Γ) : Measure Γ) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ f y - f c)
    _ ≤ ∫ y, g y ∂((P.map (T_hat n) : ProbabilityMeasure Γ) : Measure Γ) :=
        integral_mono ((f.integrable _).sub (integrable_const _)).abs
          ((integrable_const _).add
            (((integrable_const (1 : ℝ)).indicator hclosed).const_mul _)) hpt
    _ = ε / 2 + (2 * ‖f‖ + 1) *
          ((P.map (T_hat n) : ProbabilityMeasure Γ) : Measure Γ).real {y : Γ | η ≤ dist y c} := by
        simp only [g]
        rw [integral_add (integrable_const _)
          (((integrable_const (1 : ℝ)).indicator hclosed).const_mul _),
          integral_const, huniv, smul_eq_mul, one_mul, integral_const_mul,
          integral_indicator hclosed, setIntegral_const, smul_eq_mul, mul_one]
    _ < ε / 2 + ε / 2 := by rw [hsub_map]; linarith
    _ = ε := add_halves ε

/-- **Weak-consistency converse of the Hampel–Huber criterion** (in `(dΘ, dist)` form) for any
weak-metrizing metric `ρ`. -/
theorem forall_dist_lt_of_isAsymptoticallyRobust_of_tendstoInProbability
    {Θ Ω Γ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    [OpensMeasurableSpace Γ] {dΘ : Θ → Θ → ℝ} {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {T₀ : Θ → Γ} {Θ₀ : Set Θ}
    (hρ : Topology.MetrizesTopology ρ)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hrob : IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀) (hconv : ∀ θ ∈ Θ₀, ∀ η > 0,
      Tendsto (fun n ↦ (P θ : Measure Ω) {ω | η ≤ dist (T_hat n ω) (T₀ θ)}) atTop (𝓝 0)) :
    ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dist (T₀ θ₁) (T₀ θ₂) < ε := by
  intro θ₁ hθ₁ ε hε
  let fFun : Γ → ℝ := fun y ↦ min 1 (dist y (T₀ θ₁) / ε)
  have hf_bdd : ∀ y z, dist (fFun y) (fFun z) ≤ 1 := fun y z ↦ by
    rw [Real.dist_eq, abs_le]
    have hy0 : 0 ≤ fFun y := le_min zero_le_one (div_nonneg dist_nonneg hε.le)
    have hz0 : 0 ≤ fFun z := le_min zero_le_one (div_nonneg dist_nonneg hε.le)
    constructor <;> linarith [min_le_left (1 : ℝ) (dist y (T₀ θ₁) / ε),
      min_le_left (1 : ℝ) (dist z (T₀ θ₁) / ε)]
  let f : BoundedContinuousFunction Γ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fFun, continuous_const.min ((continuous_id.dist continuous_const).div_const ε)⟩ 1 hf_bdd
  let μ₁ : ProbabilityMeasure Γ := ⟨Measure.dirac (T₀ θ₁), Measure.dirac.isProbabilityMeasure⟩
  have hW_open :
      IsOpen {ν : ProbabilityMeasure Γ | |∫ y, f y ∂(ν : Measure Γ)| < 1 / 3} :=
    isOpen_lt (ProbabilityMeasure.continuous_integral f).abs continuous_const
  have hμ₁_mem : |∫ y, f y ∂(μ₁ : Measure Γ)| < 1 / 3 := by
    rw [ProbabilityMeasure.coe_mk, integral_dirac' _ _ f.continuous.stronglyMeasurable]
    simp [f, fFun]
  obtain ⟨r, hr, hrW⟩ := hρ.mem_nhds_iff.mp (hW_open.mem_nhds hμ₁_mem)
  obtain ⟨δ, hδ, n₀, hn₀, hδr⟩ := hrob θ₁ hθ₁ (r / 4) (by positivity)
  refine ⟨δ, hδ, fun θ₂ hθ₂ hle ↦ ?_⟩
  let μ₂ : ProbabilityMeasure Γ := ⟨Measure.dirac (T₀ θ₂), Measure.dirac.isProbabilityMeasure⟩
  have hlim₁ := tendsto_dirac_map_of_tendsto_measure_dist
    (fun n hn ↦ hT_hat_meas n hn θ₁ hθ₁) (hconv θ₁ hθ₁)
  have hlim₂ := tendsto_dirac_map_of_tendsto_measure_dist
    (fun n hn ↦ hT_hat_meas n hn θ₂ hθ₂) (hconv θ₂ hθ₂)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hρ.tendsto_iff.mp hlim₁ (r / 3) (by positivity))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp (hρ.tendsto_iff.mp hlim₂ (r / 3) (by positivity))
  let n : ℕ := max n₀ (max n₁ n₂)
  have hρ_lt : ρ μ₁ μ₂ < r := by
    have ha := hn₁ n (le_trans (le_max_left _ _) (le_max_right _ _))
    have hb := hδr θ₂ hθ₂ hle n (le_max_left _ _)
    have hc : ρ ((P θ₂).map (T_hat n)) μ₂ < r / 3 := by
      rw [hρ.isMetricFun.comm]; exact hn₂ n (le_trans (le_max_right _ _) (le_max_right _ _))
    exact (hρ.isMetricFun.triangle _ _ _).trans_lt
      ((add_le_add_left (hρ.isMetricFun.triangle _ _ _) _).trans_lt (by linarith))
  have hf_lt : |∫ y, f y ∂(μ₂ : Measure Γ)| < 1 / 3 := hrW μ₂ hρ_lt
  rw [ProbabilityMeasure.coe_mk, integral_dirac' _ _ f.continuous.stronglyMeasurable] at hf_lt
  by_contra hge; push Not at hge; rw [dist_comm] at hge
  have hf1 : fFun (T₀ θ₂) = 1 := min_eq_left ((one_le_div hε).mpr hge)
  change |fFun (T₀ θ₂)| < 1 / 3 at hf_lt; rw [hf1, abs_one] at hf_lt; linarith

/-- **Weak-consistency converse of the Hampel–Huber criterion** in `ContinuousOn T₀ Θ₀` form. -/
theorem continuousOn_of_isAsymptoticallyRobust_of_tendstoInProbability
    {Θ Ω Γ : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] [PseudoMetricSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ} {P : Θ → ProbabilityMeasure Ω}
    {T_hat : ℕ → Ω → Γ} {T₀ : Θ → Γ} {Θ₀ : Set Θ} (hdΘ : Topology.MetrizesTopology dΘ)
    (hρ : Topology.MetrizesTopology ρ)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hrob : IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀) (hconv : ∀ θ ∈ Θ₀, ∀ η > 0,
      Tendsto (fun n ↦ (P θ : Measure Ω) {ω | η ≤ dist (T_hat n ω) (T₀ θ)}) atTop (𝓝 0)) :
    ContinuousOn T₀ Θ₀ := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro ⟨θ₁, hθ₁⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδr⟩ := forall_dist_lt_of_isAsymptoticallyRobust_of_tendstoInProbability
    hρ hT_hat_meas hrob hconv θ₁ hθ₁ ε hε
  rw [nhds_subtype_eq_comap, Filter.eventually_comap, Filter.eventually_iff,
    hdΘ.mem_nhds_iff (s := _)]
  exact ⟨δ, hδ, fun θ₂ hlt x hx ↦ by
    subst hx; change dist (T₀ x.val) (T₀ θ₁) < ε; rw [dist_comm]; exact hδr x.val x.property hlt.le⟩

private lemma isFiniteSampleRobust_of_map_tendsto {Θ Ω Γ : Type*} {Ωn : ℕ → Type*}
    [MeasurableSpace Ω] [TopologicalSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    [∀ n, TopologicalSpace (Ωn n)] [∀ n, MeasurableSpace (Ωn n)] [∀ n, OpensMeasurableSpace (Ωn n)]
    {dΘ : Θ → Θ → ℝ} {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {ρn : ∀ n, ProbabilityMeasure (Ωn n) → ProbabilityMeasure (Ωn n) → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {proj : ∀ n, Ω → Ωn n}
    {t_hat : ∀ n, Ωn n → Γ} {Θ₀ : Set Θ} (hρ : Topology.MetrizesTopology ρ)
    (hρn : ∀ n, 1 ≤ n → Topology.MetrizesTopology (ρn n))
    (ht_tend : ∀ n, 1 ≤ n → ∀ θ₁ ∈ Θ₀, ∀ θseq : ℕ → Θ, (∀ k, θseq k ∈ Θ₀) →
      Tendsto (fun k ↦ (P (θseq k)).map (proj n)) atTop (𝓝 ((P θ₁).map (proj n))) →
      Tendsto (fun k ↦ ((P (θseq k)).map (proj n)).map (t_hat n)) atTop
        (𝓝 (((P θ₁).map (proj n)).map (t_hat n))))
    (hmap_eq : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, ((P θ).map (proj n)).map (t_hat n) = (P θ).map (T_hat n))
    (hproj_cont : ∀ n, 1 ≤ n → ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0,
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ρn n ((P θ₁).map (proj n)) ((P θ₂).map (proj n)) ≤ ε) :
    IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ := by
  rw [isFiniteSampleRobust_iff_forall_eq]
  intro θ₁ hθ₁ ε hε n hn
  by_contra hnot; push Not at hnot
  choose θseq hθseq_mem hθseq_dist hθseq_far using
    fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  have htend_proj : Tendsto (fun k ↦ (P (θseq k)).map (proj n)) atTop
      (𝓝 ((P θ₁).map (proj n))) := by
    rw [(hρn n hn).tendsto_iff_le]; intro r hr
    obtain ⟨δ, hδ, hδproj⟩ := hproj_cont n hn θ₁ hθ₁ r hr
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
    exact eventually_atTop.mpr ⟨K, fun k hk ↦ hδproj (θseq k) (hθseq_mem k) <|
      (hθseq_dist k).trans <| (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hK.le⟩
  have htend_T : Tendsto (fun k ↦ (P (θseq k)).map (T_hat n)) atTop (𝓝 ((P θ₁).map (T_hat n))) :=
    (ht_tend n hn θ₁ hθ₁ θseq hθseq_mem htend_proj).congr'
      (.of_forall fun k ↦ hmap_eq n hn (θseq k) (hθseq_mem k)) |>
      fun h ↦ hmap_eq n hn θ₁ hθ₁ ▸ h
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hρ.tendsto_iff.mp htend_T ε hε)
  have hKlt := hK K le_rfl; exact hKlt.not_ge (hθseq_far K).le

/-- **Finite-sample robustness via almost-everywhere continuous mapping**. -/
theorem isFiniteSampleRobust_of_comp_ae_continuous {Θ Ω Γ : Type*} {Ωn : ℕ → Type*}
    [MeasurableSpace Ω] [TopologicalSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    [∀ n, TopologicalSpace (Ωn n)] [∀ n, MeasurableSpace (Ωn n)]
    [∀ n, OpensMeasurableSpace (Ωn n)] [∀ n, HasOuterApproxClosed (Ωn n)] {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {ρn : ∀ n, ProbabilityMeasure (Ωn n) → ProbabilityMeasure (Ωn n) → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {proj : ∀ n, Ω → Ωn n}
    {t_hat : ∀ n, Ωn n → Γ} {Θ₀ : Set Θ} (hρ : Topology.MetrizesTopology ρ)
    (hρn : ∀ n, 1 ≤ n → Topology.MetrizesTopology (ρn n))
    (hproj_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (proj n) (P θ))
    (ht_meas : ∀ n, 1 ≤ n → Measurable (t_hat n)) (ht_cont : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀,
      ∀ᵐ x ∂((P θ).map (proj n) : Measure (Ωn n)), ContinuousAt (t_hat n) x)
    (hT_hat : ∀ n, 1 ≤ n → ∀ ω, T_hat n ω = t_hat n (proj n ω))
    (hproj_cont : ∀ n, 1 ≤ n → ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0,
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ρn n ((P θ₁).map (proj n)) ((P θ₂).map (proj n)) ≤ ε) :
    IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ :=
  isFiniteSampleRobust_of_map_tendsto hρ hρn
    (fun n hn θ₁ hθ₁ _ _ htend ↦
      ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt
        htend (ht_meas n hn) (ht_cont n hn θ₁ hθ₁))
    (fun n hn θ hθ ↦ ProbabilityMeasure.toMeasure_injective <| by
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [AEMeasurable.map_map_of_aemeasurable (ht_meas n hn).aemeasurable (hproj_meas n hn θ hθ)]
      exact congrArg (fun f ↦ (P θ : Measure Ω).map f) (funext fun ω ↦ (hT_hat n hn ω).symm))
    hproj_cont

/-- **Finite-sample robustness via continuous mapping**. -/
theorem isFiniteSampleRobust_of_comp_continuous {Θ Ω Γ : Type*} {Ωn : ℕ → Type*}
    [MeasurableSpace Ω] [TopologicalSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    [∀ n, TopologicalSpace (Ωn n)] [∀ n, MeasurableSpace (Ωn n)] [∀ n, OpensMeasurableSpace (Ωn n)]
    {dΘ : Θ → Θ → ℝ} {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {ρn : ∀ n, ProbabilityMeasure (Ωn n) → ProbabilityMeasure (Ωn n) → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {proj : ∀ n, Ω → Ωn n}
    {t_hat : ∀ n, Ωn n → Γ} {Θ₀ : Set Θ} (hρ : Topology.MetrizesTopology ρ)
    (hρn : ∀ n, 1 ≤ n → Topology.MetrizesTopology (ρn n))
    (hproj_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (proj n) (P θ))
    (ht_cont : ∀ n, 1 ≤ n → Continuous (t_hat n))
    (hT_hat : ∀ n, 1 ≤ n → ∀ ω, T_hat n ω = t_hat n (proj n ω))
    (hproj_cont : ∀ n, 1 ≤ n → ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0,
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ρn n ((P θ₁).map (proj n)) ((P θ₂).map (proj n)) ≤ ε) :
    IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ :=
  isFiniteSampleRobust_of_map_tendsto hρ hρn
    (fun n hn _ _ _ _ htend ↦
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ htend (ht_cont n hn))
    (fun n hn θ hθ ↦ ProbabilityMeasure.toMeasure_injective <| by
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [AEMeasurable.map_map_of_aemeasurable (ht_cont n hn).measurable.aemeasurable
        (hproj_meas n hn θ hθ)]
      exact congrArg (fun f ↦ (P θ : Measure Ω).map f) (funext fun ω ↦ (hT_hat n hn ω).symm))
    hproj_cont

section FiniteHorizonProduct

variable {E : Type*}

/-- On a nonempty finite product `Fin n → E` (`1 ≤ n`), the product distance equals the supremum
of coordinatewise distances. -/
theorem dist_fin_pi_eq_sup' [PseudoMetricSpace E] {n : ℕ} (hn : 1 ≤ n) (x y : Fin n → E) :
    dist x y = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩ : Fin n)⟩)
      fun i : Fin n ↦ dist (x i) (y i) := by
  have h0 : 0 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩ : Fin n)⟩)
      fun i : Fin n ↦ dist (x i) (y i) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)) dist_nonneg
  refine le_antisymm ((dist_pi_le_iff h0).mpr fun i ↦
      Finset.le_sup' (fun j : Fin n ↦ dist (x j) (y j)) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦ ?_)
  rw [dist_nnDist, dist_pi_def]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin n ↦ nnDist (x j) (y j))
    (Finset.mem_univ i))

/-- Finite-sample robustness criterion on `ℕ → E` via continuous finite-horizon reductions. -/
theorem isFiniteSampleRobust_of_prefixProj_continuous {Θ E Γ : Type*} [PseudoMetricSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace Γ] [MeasurableSpace Γ]
    [BorelSpace Γ] {dΘ : Θ → Θ → ℝ} {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure (ℕ → E)} {T_hat : ℕ → (ℕ → E) → Γ}
    {t_hat : ∀ n, (Fin n → E) → Γ} {Θ₀ : Set Θ} (hρ : Topology.MetrizesTopology ρ)
    (ht_cont : ∀ n, 1 ≤ n → Continuous (t_hat n))
    (hT_hat : ∀ n, 1 ≤ n → ∀ x, T_hat n x = t_hat n (TauCeti.Probability.prefixProj E n x))
    (hproj_cont : ∀ n, 1 ≤ n → ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ →
      levyProkhorovDist (((P θ₁).map (TauCeti.Probability.prefixProj E n) :
          ProbabilityMeasure (Fin n → E)) : Measure (Fin n → E))
        (((P θ₂).map (TauCeti.Probability.prefixProj E n) :
          ProbabilityMeasure (Fin n → E)) : Measure (Fin n → E)) ≤ ε) :
    IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ :=
  isFiniteSampleRobust_of_comp_continuous (Ωn := fun n ↦ Fin n → E)
    (proj := TauCeti.Probability.prefixProj E) hρ
    (fun _ _ ↦ MeasureTheory.metrizesTopology_levyProkhorovDist)
    (fun n _ _ _ ↦ (TauCeti.Probability.measurable_prefixProj n).aemeasurable)
    ht_cont hT_hat hproj_cont

/-- Finite-sample robustness criterion on `ℕ → E` via a.e.-continuous finite-horizon reductions. -/
theorem isFiniteSampleRobust_of_prefixProj_ae_continuous {Θ E Γ : Type*} [PseudoMetricSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace Γ] [MeasurableSpace Γ]
    [OpensMeasurableSpace Γ] {dΘ : Θ → Θ → ℝ} {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure (ℕ → E)} {T_hat : ℕ → (ℕ → E) → Γ}
    {t_hat : ∀ n, (Fin n → E) → Γ} {Θ₀ : Set Θ} (hρ : Topology.MetrizesTopology ρ)
    (ht_meas : ∀ n, 1 ≤ n → Measurable (t_hat n)) (ht_cont : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀,
      ∀ᵐ v ∂((P θ).map (TauCeti.Probability.prefixProj E n) : Measure (Fin n → E)),
        ContinuousAt (t_hat n) v)
    (hT_hat : ∀ n, 1 ≤ n → ∀ x, T_hat n x = t_hat n (TauCeti.Probability.prefixProj E n x))
    (hproj_cont : ∀ n, 1 ≤ n → ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ →
      levyProkhorovDist (((P θ₁).map (TauCeti.Probability.prefixProj E n) :
          ProbabilityMeasure (Fin n → E)) : Measure (Fin n → E))
        (((P θ₂).map (TauCeti.Probability.prefixProj E n) :
          ProbabilityMeasure (Fin n → E)) : Measure (Fin n → E)) ≤ ε) :
    IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ :=
  isFiniteSampleRobust_of_comp_ae_continuous (Ωn := fun n ↦ Fin n → E)
    (proj := TauCeti.Probability.prefixProj E) hρ
    (fun _ _ ↦ MeasureTheory.metrizesTopology_levyProkhorovDist)
    (fun n _ _ _ ↦ (TauCeti.Probability.measurable_prefixProj n).aemeasurable)
    ht_meas ht_cont hT_hat hproj_cont

end FiniteHorizonProduct

end ConverseAndFiniteSample

/-! ### Non-vacuity and separation witnesses on `ℝ` -/

section Witnesses

private lemma levyProkhorovDist_dirac_dirac_le {Γ : Type*} [PseudoMetricSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] (a b : Γ) :
    levyProkhorovDist (Measure.dirac a) (Measure.dirac b) ≤ dist a b := by
  refine levyProkhorovDist_dirac_le_of_measure_gt_le dist_nonneg ?_
  have hopen : IsOpen {s : Γ | dist a b < dist s a} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  rw [Measure.dirac_apply' b hopen.measurableSet, Set.indicator_of_notMem (by simp [dist_comm])]
  exact bot_le

private lemma half_lt_levyProkhorovDist_dirac_dirac {Γ : Type*} [MetricSpace Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] {a b : Γ} (h : 1 ≤ dist a b) :
    (1 / 2 : ℝ) < levyProkhorovDist (Measure.dirac a) (Measure.dirac b) := by
  by_contra hle; push Not at hle
  have hlt : levyProkhorovEDist (Measure.dirac a) (Measure.dirac b) < ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)]
    exact hle.trans_lt (by norm_num)
  have hm := left_measure_le_of_levyProkhorovEDist_lt hlt (B := {a}) (measurableSet_singleton a)
  rw [Measure.dirac_apply' _ (measurableSet_singleton a),
    Set.indicator_of_mem (Set.mem_singleton a), Pi.one_apply] at hm
  have hb_not : b ∉ thickening (ENNReal.ofReal (3 / 4)).toReal {a} := by
    rw [ENNReal.toReal_ofReal (by norm_num), Metric.thickening_singleton, Metric.mem_ball]
    linarith [show dist b a = dist a b from dist_comm b a]
  rw [Measure.dirac_apply' _ isOpen_thickening.measurableSet, Set.indicator_of_notMem hb_not,
    zero_add] at hm
  have h1 : (1 : ℝ) ≤ 3 / 4 := ENNReal.one_le_ofReal.mp hm; linarith

/-- The i.i.d. unit-variance Gaussian location model `θ ↦ N(θ, 1)^{⊗ ℕ}` on `ℕ → ℝ`. -/
def gaussianLocationPathModel (θ : ℝ) : ProbabilityMeasure (ℕ → ℝ) :=
  ⟨Measure.infinitePi (fun _ : ℕ ↦ gaussianReal θ 1), inferInstance⟩

/-- Definitional expansion of `ProbabilityTheory.gaussianLocationPathModel`. -/
lemma gaussianLocationPathModel_def :
    gaussianLocationPathModel = fun θ : ℝ ↦
      (⟨Measure.infinitePi (fun _ : ℕ ↦ gaussianReal θ 1), inferInstance⟩ :
        ProbabilityMeasure (ℕ → ℝ)) := by
  rfl

/-- Underlying measure identity for `ProbabilityTheory.gaussianLocationPathModel`. -/
@[simp]
lemma gaussianLocationPathModel_toMeasure (θ : ℝ) :
    (gaussianLocationPathModel θ : Measure (ℕ → ℝ)) =
      Measure.infinitePi (fun _ : ℕ ↦ gaussianReal θ 1) := by
  rfl

/-- The sample mean of the first `n` coordinates on `ℕ → ℝ`. -/
def realPathSampleMean (n : ℕ) (x : ℕ → ℝ) : ℝ := (∑ i : Fin n, x i) / (n : ℝ)

/-- Definitional expansion of `ProbabilityTheory.realPathSampleMean`. -/
lemma realPathSampleMean_def :
    realPathSampleMean = fun (n : ℕ) (x : ℕ → ℝ) ↦ (∑ i : Fin n, x i) / (n : ℝ) := by
  rfl

/-- Evaluation lemma for `ProbabilityTheory.realPathSampleMean`. -/
@[simp]
lemma realPathSampleMean_apply (n : ℕ) (x : ℕ → ℝ) :
    realPathSampleMean n x = (∑ i : Fin n, x i) / (n : ℝ) := by
  rfl

private lemma hasLaw_coord_gaussian (θ : ℝ) (i : ℕ) :
    HasLaw (fun x : ℕ → ℝ ↦ x i) (gaussianReal θ 1) (gaussianLocationPathModel θ) where
  aemeasurable := (measurable_pi_apply i).aemeasurable
  map_eq := by simpa [gaussianLocationPathModel_toMeasure] using
    (Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gaussianReal θ 1) i)

private lemma memLp_coord_gaussian (θ : ℝ) (i : ℕ) :
    MemLp (fun x : ℕ → ℝ ↦ x i) 2 (gaussianLocationPathModel θ) :=
  (hasLaw_coord_gaussian θ i).memLp (memLp_id_gaussianReal 2)

/-- The sample mean on the unit-variance Gaussian location model is asymptotically robust. -/
theorem isAsymptoticallyRobust_realPathSampleMean_gaussianReal :
    IsAsymptoticallyRobust (dist : ℝ → ℝ → ℝ)
      (fun μ ν ↦ levyProkhorovDist (μ : Measure ℝ) (ν : Measure ℝ))
      gaussianLocationPathModel realPathSampleMean Set.univ := by
  refine isAsymptoticallyRobust_of_variance_le_id (T := id) (fun _ _ ↦ dist_self _) ?_
    (fun θ₁ _ η hη ↦ ⟨η, hη, fun θ₂ _ hle ↦ hle⟩) ?_ ?_ ?_
  · intro n _ _ _; exact ((Finset.measurable_sum Finset.univ fun i : Fin n ↦ fun _ ↦
      measurable_pi_apply (i : ℕ)).div_const (n : ℝ)).aemeasurable
  · intro n _ θ _
    simp only [realPathSampleMean_def]
    have hsum : MemLp (fun x : ℕ → ℝ ↦ ∑ i : Fin n, x i) 2 (gaussianLocationPathModel θ) :=
      memLp_finsetSum Finset.univ fun i _ ↦ memLp_coord_gaussian θ i
    simpa [div_eq_inv_mul] using hsum.const_mul ((n : ℝ)⁻¹)
  · intro n hn θ _
    simp only [realPathSampleMean_apply]
    rw [integral_div, integral_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦
      (memLp_coord_gaussian θ i).integrable one_le_two]
    simp_rw [fun i : Fin n ↦ show ∫ x, x i ∂(gaussianLocationPathModel θ : Measure (ℕ → ℝ)) = θ
      by rw [(hasLaw_coord_gaussian θ i).integral_eq, integral_id_gaussianReal],
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ θ (Nat.cast_ne_zero.mpr (by omega))
  · intro θ₁ _ ε hε; obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε
    refine ⟨1, one_pos, n₀ + 1, Nat.le_add_left 1 n₀, fun θ₂ _ _ n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hindep : Pairwise fun i j : Fin n ↦
        IndepFun (fun x : ℕ → ℝ ↦ x i) (fun x : ℕ → ℝ ↦ x j) (gaussianLocationPathModel θ₂) :=
      fun i j hij ↦ (iIndepFun_infinitePi (X := fun _ (r : ℝ) ↦ r)
        (P := fun _ : ℕ ↦ gaussianReal θ₂ 1) (fun _ ↦ measurable_id)).indepFun
          (Fin.val_ne_of_ne hij)
    have hvar_sum : variance (fun x : ℕ → ℝ ↦ ∑ i : Fin n, x i) (gaussianLocationPathModel θ₂) =
        n := by
      have hvs := IndepFun.variance_sum (s := Finset.univ)
        (X := fun (i : Fin n) (x : ℕ → ℝ) ↦ x i) (fun i _ ↦ memLp_coord_gaussian θ₂ i)
        (fun i _ j _ hij ↦ hindep hij)
      have hsum_fn : (∑ i : Fin n, fun x : ℕ → ℝ ↦ x i) = fun x ↦ ∑ i : Fin n, x i := by
        ext x; simp
      rw [← hsum_fn, hvs]
      have hvar_i : ∀ i : Fin n,
          variance (fun x : ℕ → ℝ ↦ x i) (gaussianLocationPathModel θ₂) = 1 := fun i ↦ by
        rw [(hasLaw_coord_gaussian θ₂ i).variance_eq]; simp
      simp_rw [hvar_i]
      simp
    have hsm : realPathSampleMean n = (n : ℝ)⁻¹ • fun x : ℕ → ℝ ↦ ∑ i : Fin n, x i := by
      ext x; simp [realPathSampleMean_apply, div_eq_inv_mul]
    rw [hsm, variance_smul, hvar_sum]
    calc ((n : ℝ)⁻¹) ^ 2 * (n : ℝ) = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ 1 / ((n₀ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
      _ ≤ ε := hn₀.le

/-- The sample mean on the unit-variance Gaussian location model is finite-sample robust. -/
theorem isFiniteSampleRobust_realPathSampleMean_gaussianReal :
    IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ)
      (fun μ ν ↦ levyProkhorovDist (μ : Measure ℝ) (ν : Measure ℝ))
      gaussianLocationPathModel realPathSampleMean Set.univ := by
  refine isFiniteSampleRobust_of_prefixProj_continuous (E := ℝ)
    (t_hat := fun n v ↦ (∑ i : Fin n, v i) / (n : ℝ))
    MeasureTheory.metrizesTopology_levyProkhorovDist
    (fun n _ ↦ by fun_prop) (fun _ _ x ↦ by simp [TauCeti.Probability.prefixProj_apply]) ?_
  intro n _ θ₁ _ ε hε
  let gaussProb : ℝ → ProbabilityMeasure ℝ := fun θ ↦ ⟨gaussianReal θ 1, inferInstance⟩
  have hmap_eq : ∀ θ : ℝ, (gaussianLocationPathModel θ).map (TauCeti.Probability.prefixProj ℝ n) =
      ProbabilityMeasure.pi (fun _ : Fin n ↦ gaussProb θ) := fun θ ↦
    ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi,
        gaussianLocationPathModel_toMeasure]
      exact TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (gaussProb θ) n
  have hgauss_add : ∀ θ : ℝ,
      (gaussProb 0).map (· + θ) = gaussProb θ := fun θ ↦
    ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map]
      simpa [gaussProb, zero_add] using gaussianReal_map_add_const (μ := 0) (v := 1) θ
  have hgauss_cont : Continuous gaussProb :=
    (ProbabilityMeasure.continuous_map_of_ae_continuous (gaussProb 0)
      (fun θ ↦ (measurable_id.add_const θ).aemeasurable)
      (.of_forall fun _ ↦ continuous_const.add continuous_id)).congr hgauss_add
  have hpi_cont : Continuous (fun θ : ℝ ↦
      (gaussianLocationPathModel θ).map (TauCeti.Probability.prefixProj ℝ n)) := by
    simp_rw [hmap_eq]
    exact ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ ↦ hgauss_cont)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp <|
    (MeasureTheory.metrizesTopology_levyProkhorovDist (E := Fin n → ℝ)).tendsto_iff_le.mp
      (hpi_cont.continuousAt.tendsto) ε hε
  exact ⟨δ / 2, half_pos hδ, fun θ₂ _ hle ↦ hδ_ball (by
    rw [Metric.mem_ball, dist_comm]; exact hle.trans_lt (half_lt_self hδ))⟩

/-- The sample mean on the unit-variance Gaussian location model is qualitatively robust. -/
theorem isQualitativelyRobust_realPathSampleMean_gaussianReal :
    IsQualitativelyRobust (dist : ℝ → ℝ → ℝ)
      (fun μ ν ↦ levyProkhorovDist (μ : Measure ℝ) (ν : Measure ℝ))
      gaussianLocationPathModel realPathSampleMean Set.univ :=
  isQualitativelyRobust_iff_isAsymptoticallyRobust_and_isFiniteSampleRobust.mpr
    ⟨isAsymptoticallyRobust_realPathSampleMean_gaussianReal,
      isFiniteSampleRobust_realPathSampleMean_gaussianReal⟩

/-- Dirac path model `θ ↦ δ_{(θ, θ, …)}` on `ℕ → ℝ`. -/
def diracConstPathModel (θ : ℝ) : ProbabilityMeasure (ℕ → ℝ) :=
  ⟨Measure.dirac (fun _ : ℕ ↦ θ), Measure.dirac.isProbabilityMeasure⟩

/-- Definitional expansion of `ProbabilityTheory.diracConstPathModel`. -/
lemma diracConstPathModel_def :
    diracConstPathModel = fun θ : ℝ ↦
      (⟨Measure.dirac (fun _ : ℕ ↦ θ), Measure.dirac.isProbabilityMeasure⟩ :
        ProbabilityMeasure (ℕ → ℝ)) := by
  rfl

/-- Underlying measure identity for `ProbabilityTheory.diracConstPathModel`. -/
@[simp]
lemma diracConstPathModel_toMeasure (θ : ℝ) :
    (diracConstPathModel θ : Measure (ℕ → ℝ)) = Measure.dirac (fun _ : ℕ ↦ θ) := by
  rfl

private lemma map_diracConstPathModel {f : (ℕ → ℝ) → ℝ} (hf : Measurable f) (θ : ℝ) :
    ((diracConstPathModel θ).map f : Measure ℝ) = Measure.dirac (f fun _ ↦ θ) := by
  rw [ProbabilityMeasure.toMeasure_map, diracConstPathModel_toMeasure, Measure.map_dirac' hf]

/-- `n * x 0` on the Dirac constant path model is finite-sample robust. -/
theorem isFiniteSampleRobust_scaledFirstCoord_dirac :
    IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ)
      (fun μ ν ↦ levyProkhorovDist (μ : Measure ℝ) (ν : Measure ℝ))
      diracConstPathModel (fun n x ↦ (n : ℝ) * x 0) Set.univ := by
  rw [isFiniteSampleRobust_iff_forall_eq]
  intro θ₁ _ ε hε n hn; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨ε / (n : ℝ), div_pos hε hn_pos, fun θ₂ _ hle ↦ ?_⟩
  rw [map_diracConstPathModel (by fun_prop) θ₁, map_diracConstPathModel (by fun_prop) θ₂]
  refine (levyProkhorovDist_dirac_dirac_le _ _).trans ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hn_pos]
  exact (mul_le_mul_of_nonneg_left hle hn_pos.le).trans_eq (mul_div_cancel₀ ε hn_pos.ne')

/-- `n * x 0` on the Dirac constant path model fails to be asymptotically robust. -/
theorem not_isAsymptoticallyRobust_scaledFirstCoord_dirac :
    ¬ IsAsymptoticallyRobust (dist : ℝ → ℝ → ℝ)
      (fun μ ν ↦ levyProkhorovDist (μ : Measure ℝ) (ν : Measure ℝ))
      diracConstPathModel (fun n x ↦ (n : ℝ) * x 0) Set.univ := by
  intro h; obtain ⟨δ, hδ, n₀, _, hδr⟩ := h 0 (Set.mem_univ 0) (1 / 2) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ); let n : ℕ := max n₀ K
  have hle := hδr δ (Set.mem_univ δ) (by simp [Real.dist_eq, abs_of_pos hδ]) n (le_max_left _ _)
  dsimp only at hle
  rw [map_diracConstPathModel (by fun_prop) 0, map_diracConstPathModel (by fun_prop) δ] at hle
  have hn_gt : 1 / δ < (n : ℝ) := hK.trans_le (by exact_mod_cast le_max_right n₀ K)
  have h1 : (1 : ℝ) ≤ dist ((n : ℝ) * 0) ((n : ℝ) * δ) := by
    rw [mul_zero, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    exact ((div_lt_iff₀ hδ).mp hn_gt).le
  linarith [half_lt_levyProkhorovDist_dirac_dirac h1]

/-- `n * x 0` on the Dirac constant path model fails to be qualitatively robust. -/
theorem not_isQualitativelyRobust_scaledFirstCoord_dirac :
    ¬ IsQualitativelyRobust (dist : ℝ → ℝ → ℝ)
      (fun μ ν ↦ levyProkhorovDist (μ : Measure ℝ) (ν : Measure ℝ))
      diracConstPathModel (fun n x ↦ (n : ℝ) * x 0) Set.univ := fun h ↦
  not_isAsymptoticallyRobust_scaledFirstCoord_dirac
    (isQualitativelyRobust_iff_isAsymptoticallyRobust_and_isFiniteSampleRobust.mp h).1

/-- Estimator equal to `1_{(0, ∞)}(x 0)` at `n = 1` and `x 0` for `n ≥ 2`. -/
def initialJumpCoord (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  if n = 1 then (if x 0 ≤ 0 then 0 else 1) else x 0

/-- Definitional expansion of `ProbabilityTheory.initialJumpCoord`. -/
lemma initialJumpCoord_def :
    initialJumpCoord = fun (n : ℕ) (x : ℕ → ℝ) ↦
      if n = 1 then (if x 0 ≤ 0 then 0 else 1) else x 0 := by
  rfl

/-- Evaluation lemma for `ProbabilityTheory.initialJumpCoord`. -/
@[simp]
lemma initialJumpCoord_apply (n : ℕ) (x : ℕ → ℝ) :
    initialJumpCoord n x = if n = 1 then (if x 0 ≤ 0 then 0 else 1) else x 0 := by
  rfl

/-- `initialJumpCoord` on the Dirac constant path model is asymptotically robust. -/
theorem isAsymptoticallyRobust_initialJumpCoord_dirac :
    IsAsymptoticallyRobust (dist : ℝ → ℝ → ℝ)
      (fun μ ν ↦ levyProkhorovDist (μ : Measure ℝ) (ν : Measure ℝ))
      diracConstPathModel initialJumpCoord Set.univ := by
  intro θ₁ _ ε hε; refine ⟨ε, hε, 2, by decide, fun θ₂ _ hle n hn ↦ ?_⟩
  have hne : n ≠ 1 := by omega
  have hfn : initialJumpCoord n = fun x : ℕ → ℝ ↦ x 0 := by
    ext x; simp [initialJumpCoord_apply, hne]
  dsimp only; rw [hfn, map_diracConstPathModel (measurable_pi_apply 0) θ₁,
    map_diracConstPathModel (measurable_pi_apply 0) θ₂]
  exact (levyProkhorovDist_dirac_dirac_le θ₁ θ₂).trans hle

/-- `initialJumpCoord` on the Dirac constant path model fails to be finite-sample robust. -/
theorem not_isFiniteSampleRobust_initialJumpCoord_dirac :
    ¬ IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ)
      (fun μ ν ↦ levyProkhorovDist (μ : Measure ℝ) (ν : Measure ℝ))
      diracConstPathModel initialJumpCoord Set.univ := by
  intro h; obtain ⟨δ, hδ, hδr⟩ := h 0 (Set.mem_univ 0) (1 / 2) (by norm_num) 1
  have hfn : initialJumpCoord 1 = fun x : ℕ → ℝ ↦ if x 0 ≤ 0 then (0 : ℝ) else 1 := by
    ext x; simp [initialJumpCoord_apply]
  have hmeas : Measurable (initialJumpCoord 1) := by
    rw [hfn]; exact Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const)
      measurable_const measurable_const
  have hle := hδr δ (Set.mem_univ δ) (by simp [Real.dist_eq, abs_of_pos hδ]) 1 le_rfl le_rfl
  dsimp only at hle
  rw [map_diracConstPathModel hmeas 0, map_diracConstPathModel hmeas δ, hfn] at hle
  simp only [le_refl, ↓reduceIte, not_le.mpr hδ] at hle
  linarith [half_lt_levyProkhorovDist_dirac_dirac (show (1 : ℝ) ≤ dist (0 : ℝ) 1 by
    simp [Real.dist_eq])]

/-- `initialJumpCoord` on the Dirac constant path model fails to be qualitatively robust. -/
theorem not_isQualitativelyRobust_initialJumpCoord_dirac :
    ¬ IsQualitativelyRobust (dist : ℝ → ℝ → ℝ)
      (fun μ ν ↦ levyProkhorovDist (μ : Measure ℝ) (ν : Measure ℝ))
      diracConstPathModel initialJumpCoord Set.univ := fun h ↦
  not_isFiniteSampleRobust_initialJumpCoord_dirac
    (isQualitativelyRobust_iff_isAsymptoticallyRobust_and_isFiniteSampleRobust.mp h).2

end Witnesses

end ProbabilityTheory
