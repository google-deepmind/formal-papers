/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.NhdsSet
public import Mathlib.Topology.Sequences

import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Metric Functions, Topological Equivalence of Metrics, and Metrization Predicates

This module provides lightweight predicates for metric functions `Metric.IsMetricFun`,
topological equivalence of distance functions `Metric.AreEquivalentMetrics`, and topology
metrization `Topology.MetrizesTopology` relative to an already-given `[TopologicalSpace X]`,
avoiding typeclass diamonds when equipping an existing topological space (such as weak or
$\psi$-weak topologies on probability measures) with multiple equivalent metrics.

## Main declarations

- `Metric.IsMetricFun`, `Metric.isMetricFun_iff_eq_zero`, `Metric.isMetricFun_dist`,
  `Metric.IsMetricFun.restrict`: metric axioms for a distance function `d : X → X → ℝ`.
- `Metric.AreEquivalentMetrics`, `Metric.areEquivalentMetrics_iff_le`: topological equivalence
  of two distance functions (`open` and `closed` ball characterizations, reflexivity, symmetry,
  transitivity, and subtype restriction).
- `Topology.MetrizesTopology`, `Topology.MetrizesTopology.tendsto_iff`,
  `Topology.MetrizesTopology.tendsto_iff_le`, `Topology.MetrizesTopology.continuousOn_iff`,
  `Topology.MetrizesTopology.restrict`, `Topology.MetrizesTopology.firstCountableTopology`,
  `Topology.MetrizesTopology.areEquivalentMetrics`,
  `Topology.MetrizesTopology.of_areEquivalentMetrics`, `Topology.metrizesTopology_dist`:
  compatibility of a distance function `d` with a background topology, filter convergence,
  continuity, first countability, and equivalence invariance.

## References

* Henryk Zähle, *A definition of qualitative robustness for general point estimators, and
  examples*, arXiv:1406.7711 (2014) (source licensed under CC BY 3.0).
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace Metric

variable {X : Type*}

/-- A binary function `d : X → X → ℝ` is a *metric function* if it satisfies the metric axioms. -/
def IsMetricFun (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = 0 → x = y) ∧
    (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z)

/-- Definitional expansion of `Metric.IsMetricFun`. -/
lemma isMetricFun_def (d : X → X → ℝ) : IsMetricFun d = ((∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧
    (∀ x y, d x y = 0 → x = y) ∧ (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z)) := by
  rfl

/-- Characterization of `Metric.IsMetricFun`. -/
@[simp, grind =] lemma isMetricFun_iff {d : X → X → ℝ} : IsMetricFun d ↔
    (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = 0 → x = y) ∧
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) := by
  rfl

/-- Equivalent formulation of `Metric.IsMetricFun` bundling `d x y = 0 ↔ x = y`. -/
theorem isMetricFun_iff_eq_zero {d : X → X → ℝ} : IsMetricFun d ↔
    (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) := by
  exact ⟨fun h ↦ ⟨h.1, fun x y ↦ ⟨h.2.2.1 x y, fun hxy ↦ hxy ▸ h.2.1 x⟩, h.2.2.2.1, h.2.2.2.2⟩,
    fun h ↦ ⟨h.1, fun x ↦ (h.2.1 x x).2 rfl, fun x y h0 ↦ (h.2.1 x y).1 h0, h.2.2.1, h.2.2.2⟩⟩

lemma IsMetricFun.nonneg {d : X → X → ℝ} (hd : IsMetricFun d) (x y : X) : 0 ≤ d x y := by
  exact hd.1 x y

lemma IsMetricFun.self {d : X → X → ℝ} (hd : IsMetricFun d) (x : X) : d x x = 0 := by
  exact hd.2.1 x

lemma IsMetricFun.eq_of_eq_zero {d : X → X → ℝ} (hd : IsMetricFun d) {x y : X}
    (h : d x y = 0) : x = y := by
  exact hd.2.2.1 x y h

lemma IsMetricFun.eq_zero_iff {d : X → X → ℝ} (hd : IsMetricFun d) {x y : X} :
    d x y = 0 ↔ x = y := by
  exact ⟨hd.eq_of_eq_zero, fun h ↦ h ▸ hd.self x⟩

lemma IsMetricFun.comm {d : X → X → ℝ} (hd : IsMetricFun d) (x y : X) :
    d x y = d y x := by
  exact hd.2.2.2.1 x y

lemma IsMetricFun.triangle {d : X → X → ℝ} (hd : IsMetricFun d) (x y z : X) :
    d x z ≤ d x y + d y z := by
  exact hd.2.2.2.2 x y z

/-- Restriction of a metric function to a subtype is a metric function. -/
theorem IsMetricFun.restrict {d : X → X → ℝ} (hd : IsMetricFun d) (S : Set X) :
    IsMetricFun (fun x y : S ↦ d x.val y.val) := by
  exact ⟨fun x y ↦ hd.nonneg x.val y.val, fun x ↦ hd.self x.val,
    fun _ _ h ↦ Subtype.ext (hd.eq_of_eq_zero h),
    fun x y ↦ hd.comm x.val y.val, fun x y z ↦ hd.triangle x.val y.val z.val⟩

/-- The canonical `dist` of a `MetricSpace` satisfies `Metric.IsMetricFun`. -/
theorem isMetricFun_dist [MetricSpace X] : IsMetricFun (dist : X → X → ℝ) := by
  exact ⟨fun _ _ ↦ dist_nonneg, dist_self, fun _ _ h ↦ eq_of_dist_eq_zero h,
    dist_comm, dist_triangle⟩

/-- Two distance functions `d₁` and `d₂` on `X` are *topologically equivalent* if each open
ball around any `x : X` for one contains a positive-radius open ball around `x` for the other. -/
def AreEquivalentMetrics (d₁ d₂ : X → X → ℝ) : Prop :=
  ∀ x, (∀ ε > 0, ∃ δ > 0, ∀ y, d₁ x y < δ → d₂ x y < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ y, d₂ x y < δ → d₁ x y < ε)

/-- Definitional expansion of `Metric.AreEquivalentMetrics`. -/
lemma areEquivalentMetrics_def (d₁ d₂ : X → X → ℝ) : AreEquivalentMetrics d₁ d₂ =
    (∀ x, (∀ ε > 0, ∃ δ > 0, ∀ y, d₁ x y < δ → d₂ x y < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y, d₂ x y < δ → d₁ x y < ε)) := by
  rfl

/-- Characterization of `Metric.AreEquivalentMetrics`. -/
@[simp, grind =] lemma areEquivalentMetrics_iff {d₁ d₂ : X → X → ℝ} : AreEquivalentMetrics d₁ d₂ ↔
    ∀ x, (∀ ε > 0, ∃ δ > 0, ∀ y, d₁ x y < δ → d₂ x y < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y, d₂ x y < δ → d₁ x y < ε) := by
  rfl

/-- Closed-ball characterization of `Metric.AreEquivalentMetrics`. -/
theorem areEquivalentMetrics_iff_le {d₁ d₂ : X → X → ℝ} :
    AreEquivalentMetrics d₁ d₂ ↔ ∀ x, (∀ ε > 0, ∃ δ > 0, ∀ y, d₁ x y ≤ δ → d₂ x y ≤ ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y, d₂ x y ≤ δ → d₁ x y ≤ ε) := by
  have step (a b : X → X → ℝ) (x : X) : (∀ ε > 0, ∃ δ > 0, ∀ y, a x y < δ → b x y < ε) ↔
      (∀ ε > 0, ∃ δ > 0, ∀ y, a x y ≤ δ → b x y ≤ ε) :=
    ⟨fun h ε hε ↦ let ⟨δ, hδ, hδb⟩ := h ε hε
      ⟨δ / 2, half_pos hδ, fun y hy ↦ (hδb y (hy.trans_lt (half_lt_self hδ))).le⟩,
     fun h ε hε ↦ let ⟨δ, hδ, hδb⟩ := h (ε / 2) (half_pos hε)
      ⟨δ, hδ, fun y hy ↦ (hδb y hy.le).trans_lt (half_lt_self hε)⟩⟩
  exact ⟨fun h x ↦ ⟨(step d₁ d₂ x).mp (h x).1, (step d₂ d₁ x).mp (h x).2⟩,
    fun h x ↦ ⟨(step d₁ d₂ x).mpr (h x).1, (step d₂ d₁ x).mpr (h x).2⟩⟩

lemma AreEquivalentMetrics.refl (d : X → X → ℝ) : AreEquivalentMetrics d d := by
  exact fun _ ↦ ⟨fun ε hε ↦ ⟨ε, hε, fun _ h ↦ h⟩, fun ε hε ↦ ⟨ε, hε, fun _ h ↦ h⟩⟩

lemma AreEquivalentMetrics.symm {d₁ d₂ : X → X → ℝ} (h : AreEquivalentMetrics d₁ d₂) :
    AreEquivalentMetrics d₂ d₁ := by
  exact fun x ↦ ⟨(h x).2, (h x).1⟩

lemma AreEquivalentMetrics.trans {d₁ d₂ d₃ : X → X → ℝ}
    (h₁₂ : AreEquivalentMetrics d₁ d₂) (h₂₃ : AreEquivalentMetrics d₂ d₃) :
    AreEquivalentMetrics d₁ d₃ := by
  exact fun x ↦
    ⟨fun ε hε ↦ let ⟨δ₂, hδ₂, h₂⟩ := (h₂₃ x).1 ε hε; let ⟨δ₁, hδ₁, h₁⟩ := (h₁₂ x).1 δ₂ hδ₂
      ⟨δ₁, hδ₁, fun y hy ↦ h₂ y (h₁ y hy)⟩,
     fun ε hε ↦ let ⟨δ₂, hδ₂, h₂⟩ := (h₁₂ x).2 ε hε; let ⟨δ₁, hδ₁, h₁⟩ := (h₂₃ x).2 δ₂ hδ₂
      ⟨δ₁, hδ₁, fun y hy ↦ h₂ y (h₁ y hy)⟩⟩

/-- Restriction of topologically equivalent metrics to a subset remains equivalent. -/
theorem AreEquivalentMetrics.restrict {d₁ d₂ : X → X → ℝ} (h : AreEquivalentMetrics d₁ d₂)
    (S : Set X) : AreEquivalentMetrics (fun x y : S ↦ d₁ x.val y.val) (fun x y : S ↦ d₂ x.val y.val)
      := by
  exact fun x ↦ ⟨fun ε hε ↦ let ⟨δ, hδ, hδr⟩ := (h x.val).1 ε hε; ⟨δ, hδ, fun y hy ↦ hδr y.val hy⟩,
    fun ε hε ↦ let ⟨δ, hδ, hδr⟩ := (h x.val).2 ε hε; ⟨δ, hδ, fun y hy ↦ hδr y.val hy⟩⟩

end Metric

namespace Topology

variable {X : Type*}

/-- A distance function `d : X → X → ℝ` *metrizes* the topology on `X`. -/
def MetrizesTopology [TopologicalSpace X] (d : X → X → ℝ) : Prop :=
  Metric.IsMetricFun d ∧ ∀ (x : X) (s : Set X), s ∈ 𝓝 x ↔ ∃ ε > 0, ∀ y, d x y < ε → y ∈ s

/-- Definitional expansion of `Topology.MetrizesTopology`. -/
lemma metrizesTopology_def [TopologicalSpace X] (d : X → X → ℝ) : MetrizesTopology d =
    (Metric.IsMetricFun d ∧
      ∀ (x : X) (s : Set X), s ∈ 𝓝 x ↔ ∃ ε > 0, ∀ y, d x y < ε → y ∈ s) := by
  rfl

/-- Characterization of `Topology.MetrizesTopology`. -/
@[simp, grind =] lemma metrizesTopology_iff [TopologicalSpace X] {d : X → X → ℝ} :
    MetrizesTopology d ↔ Metric.IsMetricFun d ∧
      ∀ (x : X) (s : Set X), s ∈ 𝓝 x ↔ ∃ ε > 0, ∀ y, d x y < ε → y ∈ s := by
  rfl

lemma MetrizesTopology.isMetricFun [TopologicalSpace X] {d : X → X → ℝ}
    (hd : MetrizesTopology d) : Metric.IsMetricFun d := by
  exact hd.1

lemma MetrizesTopology.mem_nhds_iff [TopologicalSpace X] {d : X → X → ℝ}
    (hd : MetrizesTopology d) {x : X} {s : Set X} :
    s ∈ 𝓝 x ↔ ∃ ε > 0, ∀ y, d x y < ε → y ∈ s := by
  exact hd.2 x s

/-- Filter convergence characterized by a metrizing distance function (strict inequality). -/
theorem MetrizesTopology.tendsto_iff [TopologicalSpace X] {d : X → X → ℝ}
    (hd : MetrizesTopology d) {ι : Type*} {f : ι → X} {F : Filter ι} {x : X} :
    Tendsto f F (𝓝 x) ↔ ∀ ε > 0, ∀ᶠ a in F, d x (f a) < ε := by
  rw [Filter.tendsto_def]
  refine ⟨fun h ε hε ↦ h {y | d x y < ε} (hd.mem_nhds_iff.mpr ⟨ε, hε, fun _ hy ↦ hy⟩),
    fun h s hs ↦ ?_⟩
  obtain ⟨ε, hε, hsε⟩ := hd.mem_nhds_iff.mp hs
  exact (h ε hε).mono fun a ha ↦ hsε (f a) ha

/-- Filter convergence characterized by a metrizing distance function (weak inequality). -/
theorem MetrizesTopology.tendsto_iff_le [TopologicalSpace X] {d : X → X → ℝ}
    (hd : MetrizesTopology d) {ι : Type*} {f : ι → X} {F : Filter ι} {x : X} :
    Tendsto f F (𝓝 x) ↔ ∀ ε > 0, ∀ᶠ a in F, d x (f a) ≤ ε :=
  (hd.tendsto_iff).trans ⟨fun h ε hε ↦ (h ε hε).mono fun _ ha ↦ ha.le,
    fun h ε hε ↦ (h (ε / 2) (half_pos hε)).mono fun _ ha ↦ ha.trans_lt (half_lt_self hε)⟩

/-- Subset continuity characterized via metrizing distance functions. -/
theorem MetrizesTopology.continuousOn_iff {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} (hdX : MetrizesTopology dX) (hdY : MetrizesTopology dY)
    {f : X → Y} {S : Set X} : ContinuousOn f S ↔
      ∀ x ∈ S, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ S, dX x y < δ → dY (f x) (f y) < ε := by
  simp only [ContinuousOn, ContinuousWithinAt, hdY.tendsto_iff]
  simp_rw [eventually_nhdsWithin_iff, Filter.eventually_iff, hdX.mem_nhds_iff]
  exact ⟨fun h x hx ε hε ↦ let ⟨δ, hδ, hδy⟩ := h x hx ε hε; ⟨δ, hδ, fun y hy hxy ↦ hδy y hxy hy⟩,
    fun h x hx ε hε ↦ let ⟨δ, hδ, hδy⟩ := h x hx ε hε; ⟨δ, hδ, fun y hxy hy ↦ hδy y hy hxy⟩⟩

/-- Continuity at a point characterized via metrizing distance functions. -/
theorem MetrizesTopology.continuousAt_iff {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} (hdX : MetrizesTopology dX) (hdY : MetrizesTopology dY)
    {f : X → Y} {x : X} : ContinuousAt f x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y, dX x y < δ → dY (f x) (f y) < ε := by
  simp only [ContinuousAt, hdY.tendsto_iff, Filter.eventually_iff, hdX.mem_nhds_iff,
    Set.mem_ofPred_eq]

/-- Continuity characterized via metrizing distance functions. -/
theorem MetrizesTopology.continuous_iff {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} (hdX : MetrizesTopology dX) (hdY : MetrizesTopology dY)
    {f : X → Y} : Continuous f ↔
      ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, dX x y < δ → dY (f x) (f y) < ε := by
  simp_rw [continuous_iff_continuousAt, hdX.continuousAt_iff hdY]

/-- Restriction of a metrizing distance function metrizes the subspace topology. -/
theorem MetrizesTopology.restrict [TopologicalSpace X] {d : X → X → ℝ}
    (hd : MetrizesTopology d) (S : Set X) :
    MetrizesTopology (fun x y : S ↦ d x.val y.val) := by
  refine ⟨hd.isMetricFun.restrict S, fun x s ↦ ?_⟩
  rw [mem_nhds_subtype]
  refine ⟨fun ⟨t, ht, hsub⟩ ↦ ?_, fun ⟨ε, hε, hsub⟩ ↦
    ⟨{z | d x.val z < ε}, (hd.mem_nhds_iff).2 ⟨ε, hε, fun _ hz ↦ hz⟩, fun _ hy ↦ hsub _ hy⟩⟩
  obtain ⟨ε, hε, hball⟩ := (hd.mem_nhds_iff).1 ht
  exact ⟨ε, hε, fun y hy ↦ hsub (hball y.val hy)⟩

/-- Any topological space admitting a metrizing distance function is first-countable. -/
theorem MetrizesTopology.firstCountableTopology [TopologicalSpace X] {d : X → X → ℝ}
    (hd : MetrizesTopology d) : FirstCountableTopology X := by
  refine ⟨fun x ↦ ?_⟩
  have hbasis : (𝓝 x).HasBasis (fun _ : ℕ ↦ True) (fun n : ℕ ↦ {y | d x y < (n + 1 : ℝ)⁻¹}) := by
    refine ⟨fun s ↦ hd.mem_nhds_iff.trans ⟨fun ⟨ε, hε, hsub⟩ ↦ ?_,
      fun ⟨n, _, hsub⟩ ↦ ⟨(n + 1 : ℝ)⁻¹, by positivity, hsub⟩⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨n, trivial, fun y hy ↦ hsub y (hy.trans (by simpa [one_div] using hn))⟩
  exact hbasis.isCountablyGenerated

/-- The canonical distance of a `MetricSpace` metrizes its topology. -/
theorem metrizesTopology_dist [MetricSpace X] : MetrizesTopology (dist : X → X → ℝ) := by
  refine ⟨Metric.isMetricFun_dist, fun x s ↦ ?_⟩
  rw [Metric.mem_nhds_iff]
  simp only [Metric.ball, Set.subset_def, Set.mem_ofPred_eq, dist_comm]

/-- Any two distance functions metrizing the same topology are topologically equivalent. -/
theorem MetrizesTopology.areEquivalentMetrics [TopologicalSpace X] {d₁ d₂ : X → X → ℝ}
    (hd₁ : MetrizesTopology d₁) (hd₂ : MetrizesTopology d₂) :
    Metric.AreEquivalentMetrics d₁ d₂ := by
  exact fun x ↦
    ⟨fun ε hε ↦ hd₁.mem_nhds_iff.mp
        (hd₂.mem_nhds_iff (s := {y | d₂ x y < ε}).mpr ⟨ε, hε, fun _ h ↦ h⟩),
     fun ε hε ↦ hd₂.mem_nhds_iff.mp
        (hd₁.mem_nhds_iff (s := {y | d₁ x y < ε}).mpr ⟨ε, hε, fun _ h ↦ h⟩)⟩

/-- A metric function topologically equivalent to a metrizing metric also metrizes the topology. -/
theorem MetrizesTopology.of_areEquivalentMetrics [TopologicalSpace X] {d₁ d₂ : X → X → ℝ}
    (hd₁ : MetrizesTopology d₁) (hd₂_fun : Metric.IsMetricFun d₂)
    (heq : Metric.AreEquivalentMetrics d₁ d₂) : MetrizesTopology d₂ := by
  refine ⟨hd₂_fun, fun x s ↦ ?_⟩
  rw [hd₁.mem_nhds_iff]
  exact ⟨fun ⟨ε, hε, hεs⟩ ↦
      let ⟨δ, hδ, hδ₁⟩ := (heq x).2 ε hε; ⟨δ, hδ, fun y hy ↦ hεs y (hδ₁ y hy)⟩,
    fun ⟨ε, hε, hεs⟩ ↦
      let ⟨δ, hδ, hδ₂⟩ := (heq x).1 ε hε; ⟨δ, hδ, fun y hy ↦ hεs y (hδ₂ y hy)⟩⟩

end Topology
