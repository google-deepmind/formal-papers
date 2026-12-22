/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.AlexandrovDirichlet.ConvexEnvelope
public import PaperLib.Analysis.PDE.AlexandrovDirichlet.VagueContinuity

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.Convex.Exhaustion
import TauCeti.Analysis.Convex.Extrema
import TauCeti.Analysis.Convex.MongeAmpere.Affine
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Alexandrov Dirichlet Predicates and Open-Domain Approximation Helpers

Let `E` be a finite-dimensional real inner product space equipped with its Borel σ-algebra and
Lebesgue measure `volume`, and let `Ω ⊆ E` be an open domain. This module defines the unweighted
and gradient-weighted Alexandrov Dirichlet solution predicates and provides the core measure,
compactness, and finite-atomic approximation tools used in the Perron existence and stability
theory for the Monge–Ampère Dirichlet problem:

1. **Alexandrov Dirichlet predicates**: `IsAlexandrovDirichletSolution Ω ν φ u` and
   `IsWeightedAlexandrovDirichletSolution ϑ Ω ν φ u` express convexity and continuity on
   `closure Ω`, boundary attainment `EqOn u φ (frontier Ω)`, and equality of the (unweighted or
   `ϑ`-weighted) Aleksandrov Monge–Ampère measure with `ν.restrict Ω`.
2. **Open-domain measure identification and maxima**: `measure_le_of_forall_integral_nonneg_le_on`
   and `measure_eq_of_forall_integral_eq_on` identify Borel measures concentrated on `Ω` from
   compactly supported test integrals, and `le_mongeAmpereMeasure_ite_sup` shows that pointwise
   maxima preserve Monge–Ampère lower bounds.
3. **Local uniform compactness and atomic vague approximation**: Arzelà–Ascoli local uniform
   compactness for uniformly bounded convex sequences on `Ω` and finite atomic vague approximation
   inside `Ω` with nonincreasing total mass.

## Main declarations

* `TauCeti.IsAlexandrovDirichletSolution`, `TauCeti.isAlexandrovDirichletSolution_def`,
  `TauCeti.isAlexandrovDirichletSolution_iff`, `TauCeti.IsAlexandrovDirichletSolution.congr`,
  `TauCeti.IsAlexandrovDirichletSolution.add_const`,
  `TauCeti.IsAlexandrovDirichletSolution.add_affine`: unweighted Alexandrov Dirichlet solution
  predicate and invariance lemmas.
* `TauCeti.IsWeightedAlexandrovDirichletSolution`,
  `TauCeti.isWeightedAlexandrovDirichletSolution_def`,
  `TauCeti.isWeightedAlexandrovDirichletSolution_iff`,
  `TauCeti.isWeightedAlexandrovDirichletSolution_one_iff`,
  `TauCeti.IsWeightedAlexandrovDirichletSolution.congr`: gradient-weighted Alexandrov Dirichlet
  solution predicate and unit-weight reduction.
* `TauCeti.le_mongeAmpereMeasure_ite_sup`: pointwise maxima preserve Monge–Ampère lower bounds.
* `TauCeti.measure_le_of_forall_integral_nonneg_le_on`,
  `TauCeti.measure_eq_of_forall_integral_eq_on`: order and uniqueness of Borel measures
  concentrated on an open domain `Ω` from compactly supported test integrals.
* `TauCeti.exists_subseq_tendstoLocallyUniformlyOn_of_convexOn_bdd`: Arzelà–Ascoli local uniform
  compactness for uniformly bounded convex sequences on an open set `Ω`.
* `TauCeti.exists_atomic_vague_approx_on`: finite atomic vague approximation on an open set `Ω`.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Metric Module Bornology
open scoped Topology ENNReal NNReal CompactlySupported InnerProductSpace Pointwise

namespace TauCeti

/-! ### 1. Alexandrov Dirichlet Solution Predicates -/

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A real-valued function `u : E → ℝ` is an **unweighted Alexandrov Dirichlet solution** for
source measure `ν` and boundary datum `φ` on `Ω` if `u` is convex and continuous on `closure Ω`,
agrees with `φ` on `frontier Ω`, and satisfies `MA_u = ν.restrict Ω`. -/
def IsAlexandrovDirichletSolution (Ω : Set E) [DecidablePred (· ∈ Ω)]
    (ν : Measure E) (φ u : E → ℝ) : Prop :=
  ConvexOn ℝ (closure Ω) u ∧ ContinuousOn u (closure Ω) ∧ EqOn u φ (frontier Ω) ∧
    mongeAmpereMeasure (volume : Measure E) (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) =
      ν.restrict Ω

lemma isAlexandrovDirichletSolution_def (Ω : Set E) [DecidablePred (· ∈ Ω)]
    (ν : Measure E) (φ u : E → ℝ) :
    IsAlexandrovDirichletSolution Ω ν φ u =
      (ConvexOn ℝ (closure Ω) u ∧ ContinuousOn u (closure Ω) ∧ EqOn u φ (frontier Ω) ∧
        mongeAmpereMeasure (volume : Measure E) (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) =
          ν.restrict Ω) := by
  rw [IsAlexandrovDirichletSolution]

@[simp, grind =]
lemma isAlexandrovDirichletSolution_iff {Ω : Set E} [DecidablePred (· ∈ Ω)]
    {ν : Measure E} {φ u : E → ℝ} :
    IsAlexandrovDirichletSolution Ω ν φ u ↔
      ConvexOn ℝ (closure Ω) u ∧ ContinuousOn u (closure Ω) ∧ EqOn u φ (frontier Ω) ∧
        mongeAmpereMeasure (volume : Measure E) (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) =
          ν.restrict Ω := by
  rw [IsAlexandrovDirichletSolution]

/-- A real-valued function `u : E → ℝ` is a **gradient-weighted Alexandrov Dirichlet solution**
for slope weight `ϑ : E → ℝ`, source measure `ν`, and boundary datum `φ` on `Ω` if `u` is convex
and continuous on `closure Ω`, agrees with `φ` on `frontier Ω`, and satisfies
`weightedMongeAmpereMeasure ϑ Ω u = ν.restrict Ω`. -/
def IsWeightedAlexandrovDirichletSolution (ϑ : E → ℝ) (Ω : Set E) [DecidablePred (· ∈ Ω)]
    (ν : Measure E) (φ u : E → ℝ) : Prop :=
  ConvexOn ℝ (closure Ω) u ∧ ContinuousOn u (closure Ω) ∧ EqOn u φ (frontier Ω) ∧
    weightedMongeAmpereMeasure ϑ Ω u = ν.restrict Ω

lemma isWeightedAlexandrovDirichletSolution_def (ϑ : E → ℝ) (Ω : Set E) [DecidablePred (· ∈ Ω)]
    (ν : Measure E) (φ u : E → ℝ) :
    IsWeightedAlexandrovDirichletSolution ϑ Ω ν φ u =
      (ConvexOn ℝ (closure Ω) u ∧ ContinuousOn u (closure Ω) ∧ EqOn u φ (frontier Ω) ∧
        weightedMongeAmpereMeasure ϑ Ω u = ν.restrict Ω) := by
  rw [IsWeightedAlexandrovDirichletSolution]

@[simp, grind =]
lemma isWeightedAlexandrovDirichletSolution_iff {ϑ : E → ℝ} {Ω : Set E} [DecidablePred (· ∈ Ω)]
    {ν : Measure E} {φ u : E → ℝ} :
    IsWeightedAlexandrovDirichletSolution ϑ Ω ν φ u ↔
      ConvexOn ℝ (closure Ω) u ∧ ContinuousOn u (closure Ω) ∧ EqOn u φ (frontier Ω) ∧
        weightedMongeAmpereMeasure ϑ Ω u = ν.restrict Ω := by
  rw [IsWeightedAlexandrovDirichletSolution]

/-- At unit weight `ϑ = 1`, `IsWeightedAlexandrovDirichletSolution` is equivalent to
`IsAlexandrovDirichletSolution`. -/
@[grind =]
theorem isWeightedAlexandrovDirichletSolution_one_iff {Ω : Set E} [DecidablePred (· ∈ Ω)]
    {ν : Measure E} {φ u : E → ℝ} :
    IsWeightedAlexandrovDirichletSolution (fun _ ↦ (1 : ℝ)) Ω ν φ u ↔
      IsAlexandrovDirichletSolution Ω ν φ u := by
  simp [isWeightedAlexandrovDirichletSolution_iff, isAlexandrovDirichletSolution_iff]

/-- Congruence of `IsAlexandrovDirichletSolution` when changing boundary data by a function equal
on `frontier Ω` or source measure by one with the same restriction to `Ω`. -/
theorem IsAlexandrovDirichletSolution.congr {Ω : Set E} [DecidablePred (· ∈ Ω)]
    {ν₁ ν₂ : Measure E} {φ₁ φ₂ u : E → ℝ}
    (hu : IsAlexandrovDirichletSolution Ω ν₁ φ₁ u)
    (hν : ν₁.restrict Ω = ν₂.restrict Ω) (hφ : EqOn φ₁ φ₂ (frontier Ω)) :
    IsAlexandrovDirichletSolution Ω ν₂ φ₂ u := by
  obtain ⟨hconv, hcont, hfr, hMA⟩ := isAlexandrovDirichletSolution_iff.1 hu
  exact isAlexandrovDirichletSolution_iff.2 ⟨hconv, hcont, hfr.trans hφ, hMA.trans hν⟩

/-- Congruence of `IsWeightedAlexandrovDirichletSolution` when changing boundary data by a function
equal on `frontier Ω` or source measure by one with the same restriction to `Ω`. -/
theorem IsWeightedAlexandrovDirichletSolution.congr {ϑ : E → ℝ} {Ω : Set E} [DecidablePred (· ∈ Ω)]
    {ν₁ ν₂ : Measure E} {φ₁ φ₂ u : E → ℝ}
    (hu : IsWeightedAlexandrovDirichletSolution ϑ Ω ν₁ φ₁ u)
    (hν : ν₁.restrict Ω = ν₂.restrict Ω) (hφ : EqOn φ₁ φ₂ (frontier Ω)) :
    IsWeightedAlexandrovDirichletSolution ϑ Ω ν₂ φ₂ u := by
  obtain ⟨hconv, hcont, hfr, hMA⟩ := isWeightedAlexandrovDirichletSolution_iff.1 hu
  exact isWeightedAlexandrovDirichletSolution_iff.2 ⟨hconv, hcont, hfr.trans hφ, hMA.trans hν⟩

/-- Adding a constant `c` shifts an unweighted Alexandrov Dirichlet solution's boundary datum by
`c` while preserving its Monge–Ampère measure. -/
theorem IsAlexandrovDirichletSolution.add_const {Ω : Set E} [DecidablePred (· ∈ Ω)]
    {ν : Measure E} {φ u : E → ℝ} (hu : IsAlexandrovDirichletSolution Ω ν φ u) (c : ℝ) :
    IsAlexandrovDirichletSolution Ω ν (fun x ↦ φ x + c) (fun x ↦ u x + c) := by
  obtain ⟨hconv, hcont, hfr, hMA⟩ := isAlexandrovDirichletSolution_iff.1 hu
  refine isAlexandrovDirichletSolution_iff.2
    ⟨hconv.add_const c, hcont.add continuousOn_const, fun x hx ↦ by simp [hfr hx], ?_⟩
  have hshift := mongeAmpereMeasure_ite_add_linearMap (volume : Measure E) (U := Ω) u 0 c
  simp only [LinearMap.zero_apply, add_zero] at hshift
  rw [hshift, hMA]

/-- Adding an affine function `x ↦ ⟪p, x⟫_ℝ + c` shifts an unweighted Alexandrov Dirichlet
solution's boundary datum by the same affine function while preserving its Monge–Ampère measure. -/
theorem IsAlexandrovDirichletSolution.add_affine {Ω : Set E} [DecidablePred (· ∈ Ω)]
    {ν : Measure E} {φ u : E → ℝ} (hu : IsAlexandrovDirichletSolution Ω ν φ u) (p : E) (c : ℝ) :
    IsAlexandrovDirichletSolution Ω ν
      (fun x ↦ φ x + ⟪p, x⟫_ℝ + c) (fun x ↦ u x + ⟪p, x⟫_ℝ + c) := by
  obtain ⟨hconv, hcont, hfr, hMA⟩ := isAlexandrovDirichletSolution_iff.1 hu
  have hlin : ConvexOn ℝ (closure Ω) (fun x ↦ ⟪p, x⟫_ℝ) :=
    (innerSL ℝ p).toLinearMap.convexOn hconv.1
  refine isAlexandrovDirichletSolution_iff.2 ⟨(hconv.add hlin).add_const c,
    (hcont.add (innerSL ℝ p).continuous.continuousOn).add continuousOn_const,
    fun x hx ↦ by simp [hfr hx], ?_⟩
  have hshift := mongeAmpereMeasure_ite_add_linearMap (volume : Measure E) (U := Ω) u
    (innerSL ℝ p).toLinearMap c
  simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] using hshift.trans hMA

end Predicates

/-! ### 2. Monge–Ampère Maxima and Open-Domain Measure Identification -/

section MeasureAndMaxima

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Maximum of two convex functions preserves a lower bound on the Monge–Ampère measure with
respect to any measure `μ ≪ volume`. -/
theorem le_mongeAmpereMeasure_ite_sup {μ ν : Measure E} (hμ : μ ≪ volume)
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω)
    {v₁ v₂ : E → ℝ} (hv₁ : ConvexOn ℝ Ω v₁) (hv₂ : ConvexOn ℝ Ω v₂)
    (hν₁ : ν ≤ mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (v₁ x : EReal) else ⊤))
    (hν₂ : ν ≤ mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (v₂ x : EReal) else ⊤)) :
    ν ≤ mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (max (v₁ x) (v₂ x) : EReal) else ⊤) := by
  set w : E → ℝ := fun x ↦ max (v₁ x) (v₂ x)
  have hw : ConvexOn ℝ Ω w := hv₁.sup hv₂
  have hcont₁ : ContinuousOn v₁ Ω := hv₁.continuousOn hΩo
  have hcont₂ : ContinuousOn v₂ Ω := hv₂.continuousOn hΩo
  have hmeas_lt : MeasurableSet {x ∈ Ω | v₂ x < v₁ x} := by
    have hopen : IsOpen {x ∈ Ω | v₂ x < v₁ x} := by
      rw [show {x ∈ Ω | v₂ x < v₁ x} = Ω ∩ (fun x ↦ v₁ x - v₂ x) ⁻¹' Ioi 0 by
        ext x; simp [sub_pos]]
      exact (hcont₁.sub hcont₂).isOpen_inter_preimage hΩo isOpen_Ioi
    exact hopen.measurableSet
  have hmeas_gt : MeasurableSet {x ∈ Ω | v₁ x < v₂ x} := by
    have hopen : IsOpen {x ∈ Ω | v₁ x < v₂ x} := by
      rw [show {x ∈ Ω | v₁ x < v₂ x} = Ω ∩ (fun x ↦ v₂ x - v₁ x) ⁻¹' Ioi 0 by
        ext x; simp [sub_pos]]
      exact (hcont₂.sub hcont₁).isOpen_inter_preimage hΩo isOpen_Ioi
    exact hopen.measurableSet
  have hmeas_eq : MeasurableSet {x ∈ Ω | v₁ x = v₂ x} := by
    have hsub : {x ∈ Ω | v₁ x = v₂ x} = (Ω \ {x ∈ Ω | v₂ x < v₁ x}) \ {x ∈ Ω | v₁ x < v₂ x} := by
      ext x
      simp only [mem_ofPred_eq, Set.mem_sdiff, not_and, not_lt]
      constructor
      · rintro ⟨hx, heq⟩; exact ⟨⟨hx, fun _ ↦ heq.le⟩, fun _ ↦ heq.ge⟩
      · rintro ⟨⟨hx, h1⟩, h2⟩; exact ⟨hx, le_antisymm (h1 hx) (h2 hx)⟩
    rw [hsub]
    exact (hΩo.measurableSet.diff hmeas_lt).diff hmeas_gt
  have hsub_ge (s : Set E) (hs : s ⊆ {x ∈ Ω | v₂ x ≤ v₁ x}) :
      (⋃ x ∈ s ∩ Ω, {p | ∀ x' ∈ Ω, v₁ x + ⟪x' - x, p⟫_ℝ ≤ v₁ x'}) ⊆
        (⋃ x ∈ s ∩ Ω, {p | ∀ x' ∈ Ω, w x + ⟪x' - x, p⟫_ℝ ≤ w x'}) := by
    intro p hp
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
    refine mem_iUnion₂.2 ⟨x, hx, fun x' hx' ↦ ?_⟩
    rw [show w x = v₁ x from max_eq_left (hs hx.1).2]
    exact (hpx x' hx').trans (le_max_left _ _)
  have hsub_le (s : Set E) (hs : s ⊆ {x ∈ Ω | v₁ x ≤ v₂ x}) :
      (⋃ x ∈ s ∩ Ω, {p | ∀ x' ∈ Ω, v₂ x + ⟪x' - x, p⟫_ℝ ≤ v₂ x'}) ⊆
        (⋃ x ∈ s ∩ Ω, {p | ∀ x' ∈ Ω, w x + ⟪x' - x, p⟫_ℝ ≤ w x'}) := by
    intro p hp
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
    refine mem_iUnion₂.2 ⟨x, hx, fun x' hx' ↦ ?_⟩
    rw [show w x = v₂ x from max_eq_right (hs hx.1).2]
    exact (hpx x' hx').trans (le_max_right _ _)
  have hMA_w (s : Set E) (hs : MeasurableSet s) := mongeAmpereMeasure_ite_apply μ hΩo hw hμ hs
  have hMA_1 (s : Set E) (hs : MeasurableSet s) := mongeAmpereMeasure_ite_apply μ hΩo hv₁ hμ hs
  have hMA_2 (s : Set E) (hs : MeasurableSet s) := mongeAmpereMeasure_ite_apply μ hΩo hv₂ hμ hs
  have hν_compl : ν Ωᶜ = 0 := by
    have h0 : mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (v₁ x : EReal) else ⊤) Ωᶜ = 0 := by
      have hD : interior {x | (if x ∈ Ω then (v₁ x : EReal) else ⊤) ≠ ⊤} = Ω := by
        rw [setOf_ite_ne_top, hΩo.interior_eq]
      simpa only [hD] using mongeAmpereMeasure_compl_interior μ
        (f := fun x ↦ if x ∈ Ω then (v₁ x : EReal) else ⊤)
    exact nonpos_iff_eq_zero.1 ((hν₁ Ωᶜ).trans_eq h0)
  rw [Measure.le_iff]
  intro s hs
  set s₁ := s ∩ {x ∈ Ω | v₂ x < v₁ x}
  set s₂ := s ∩ {x ∈ Ω | v₁ x < v₂ x}
  set s₀ := s ∩ {x ∈ Ω | v₁ x = v₂ x}
  have hs₁m : MeasurableSet s₁ := hs.inter hmeas_lt
  have hs₂m : MeasurableSet s₂ := hs.inter hmeas_gt
  have hs₀m : MeasurableSet s₀ := hs.inter hmeas_eq
  have hdisj₁₂ : Disjoint s₁ s₂ := disjoint_left.2 fun _ hx₁ hx₂ ↦ (hx₁.2.2.trans hx₂.2.2).false
  have hdisj₁₀ : Disjoint s₁ s₀ := disjoint_left.2 fun _ hx₁ hx₀ ↦ hx₁.2.2.ne hx₀.2.2.symm
  have hdisj₂₀ : Disjoint s₂ s₀ := disjoint_left.2 fun _ hx₂ hx₀ ↦ hx₂.2.2.ne hx₀.2.2
  have hunion : s ∩ Ω = s₁ ∪ s₂ ∪ s₀ := by
    ext x
    simp only [s₁, s₂, s₀, mem_inter_iff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨hxs, hxΩ⟩
      rcases lt_trichotomy (v₁ x) (v₂ x) with h | h | h
      · exact Or.inl (Or.inr ⟨hxs, hxΩ, h⟩)
      · exact Or.inr ⟨hxs, hxΩ, h⟩
      · exact Or.inl (Or.inl ⟨hxs, hxΩ, h⟩)
    · rintro ((⟨hxs, hxΩ, _⟩ | ⟨hxs, hxΩ, _⟩) | ⟨hxs, hxΩ, _⟩) <;> exact ⟨hxs, hxΩ⟩
  have hν_s : ν s = ν s₁ + ν s₂ + ν s₀ := by
    have hdiff : ν (s \ Ω) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hν_compl
    rw [← measure_inter_add_sdiff s hΩo.measurableSet, hdiff, add_zero, hunion,
      measure_union (hdisj₁₀.union_left hdisj₂₀) hs₀m, measure_union hdisj₁₂ hs₂m]
  have hMA_s : mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (w x : EReal) else ⊤) s ≥
      mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (w x : EReal) else ⊤) s₁ +
      mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (w x : EReal) else ⊤) s₂ +
      mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (w x : EReal) else ⊤) s₀ := by
    rw [← measure_union hdisj₁₂ hs₂m, ← measure_union (hdisj₁₀.union_left hdisj₂₀) hs₀m, ← hunion]
    exact measure_mono inter_subset_left
  have h1 : ν s₁ ≤ mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (w x : EReal) else ⊤) s₁ := by
    refine (hν₁ s₁).trans ?_
    rw [hMA_1 s₁ hs₁m, hMA_w s₁ hs₁m]
    exact measure_mono (hsub_ge s₁ fun _ hx ↦ ⟨hx.2.1, hx.2.2.le⟩)
  have h2 : ν s₂ ≤ mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (w x : EReal) else ⊤) s₂ := by
    refine (hν₂ s₂).trans ?_
    rw [hMA_2 s₂ hs₂m, hMA_w s₂ hs₂m]
    exact measure_mono (hsub_le s₂ fun _ hx ↦ ⟨hx.2.1, hx.2.2.le⟩)
  have h0 : ν s₀ ≤ mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (w x : EReal) else ⊤) s₀ := by
    refine (hν₁ s₀).trans ?_
    rw [hMA_1 s₀ hs₀m, hMA_w s₀ hs₀m]
    exact measure_mono (hsub_ge s₀ fun _ hx ↦ ⟨hx.2.1, hx.2.2.ge⟩)
  rw [hν_s]
  exact (add_le_add (add_le_add h1 h2) h0).trans hMA_s

/-- Two Borel measures on `E` concentrated on an open set `Ω` and finite on compact subsets of `Ω`
satisfy `ν ≤ μ` whenever `∫ φ dν ≤ ∫ φ dμ` for every nonnegative `φ : C_c(E, ℝ)` with
`tsupport φ ⊆ Ω`. -/
theorem measure_le_of_forall_integral_nonneg_le_on {Ω : Set E} (hΩ : IsOpen Ω)
    {ν μ : Measure E}
    (hνK : ∀ K, IsCompact K → K ⊆ Ω → ν K < ⊤)
    (hμK : ∀ K, IsCompact K → K ⊆ Ω → μ K < ⊤)
    (hνc : ν Ωᶜ = 0)
    (hle : ∀ φ : C_c(E, ℝ), (∀ x, 0 ≤ φ x) → tsupport φ ⊆ Ω → ∫ x, φ x ∂ν ≤ ∫ x, φ x ∂μ) :
    ν ≤ μ := by
  have hint_of (ρ : Measure E) (hρK : ∀ K, IsCompact K → K ⊆ Ω → ρ K < ⊤)
      (φ : C_c(E, ℝ)) (hφΩ : tsupport φ ⊆ Ω) : Integrable φ ρ :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport φ)).mp <|
      φ.continuous.continuousOn.integrableOn_of_subset_isCompact φ.hasCompactSupport
        (isClosed_tsupport φ).measurableSet Subset.rfl (hρK _ φ.hasCompactSupport hφΩ).ne
  have hK_le : ∀ K, IsCompact K → K ⊆ Ω → ν K ≤ μ K := by
    intro K hKc hKΩ
    obtain ⟨δ, hδ, hct⟩ := hKc.exists_cthickening_subset_open hΩ hKΩ
    set W : Set E := thickening δ K
    have hWo : IsOpen W := isOpen_thickening
    have hWc : IsCompact (closure W) :=
      (isCompact_of_isClosed_isBounded isClosed_cthickening
        hKc.isBounded.cthickening).of_isClosed_subset
        isClosed_closure (closure_thickening_subset_cthickening δ K)
    have hWΩ : closure W ⊆ Ω := (closure_thickening_subset_cthickening δ K).trans hct
    have hμW_fin : μ W < ⊤ := (measure_mono subset_closure).trans_lt (hμK _ hWc hWΩ)
    have hKW : K ⊆ W := self_subset_thickening hδ K
    have : IsFiniteMeasure (μ.restrict W) := ⟨by rw [restrict_apply_univ]; exact hμW_fin⟩
    have hμK_eq : μ K = (μ.restrict W) K := by
      rw [Measure.restrict_apply hKc.measurableSet, inter_eq_left.2 hKW]
    rw [hμK_eq, Set.measure_eq_iInf_isOpen K (μ.restrict W)]
    refine le_iInf₂ fun U hKU ↦ le_iInf fun hUo ↦ ?_
    obtain ⟨χ, hχ1, hχc, hχsupp, hχr⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hKc (hUo.inter hWo) (subset_inter hKU hKW)
    let φ : C_c(E, ℝ) := ⟨χ, hχc⟩
    have hφΩ : tsupport φ ⊆ Ω := hχsupp.trans (inter_subset_right.trans (subset_closure.trans hWΩ))
    have h1 : (ν K).toReal ≤ ∫ x, φ x ∂ν := by
      have hint := hint_of ν hνK φ hφΩ
      calc (ν K).toReal = ∫ _ in K, (1 : ℝ) ∂ν := by simp [measureReal_def]
        _ ≤ ∫ x in K, φ x ∂ν := setIntegral_mono_on (integrableOn_const (hνK K hKc hKΩ).ne)
            hint.integrableOn hKc.measurableSet fun x hx ↦ (hχ1 hx).ge
        _ ≤ ∫ x, φ x ∂ν := setIntegral_le_integral hint (Eventually.of_forall fun x ↦ (hχr x).1)
    have hUW_fin : μ (U ∩ W) < ⊤ := (measure_mono inter_subset_right).trans_lt hμW_fin
    have h2 : ∫ x, φ x ∂μ ≤ (μ (U ∩ W)).toReal := by
      have hint := hint_of μ hμK φ hφΩ
      have hsupp : Function.support φ ⊆ U ∩ W := (subset_tsupport φ).trans hχsupp
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        by_contra fun h0 ↦ hx (hsupp h0)]
      calc ∫ x in U ∩ W, φ x ∂μ ≤ ∫ _ in U ∩ W, (1 : ℝ) ∂μ :=
            setIntegral_mono_on hint.integrableOn (integrableOn_const hUW_fin.ne)
              (hUo.inter hWo).measurableSet fun x _ ↦ (hχr x).2
        _ = (μ (U ∩ W)).toReal := by simp [measureReal_def]
    rw [Measure.restrict_apply hUo.measurableSet, ← ENNReal.ofReal_toReal (hνK K hKc hKΩ).ne,
      ← ENNReal.ofReal_toReal hUW_fin.ne]
    exact ENNReal.ofReal_le_ofReal (h1.trans ((hle φ (fun x ↦ (hχr x).1) hφΩ).trans h2))
  set V : ℕ → Set E := fun n ↦ ball 0 n ∩ (fun x ↦ infEDist x Ωᶜ) ⁻¹' Ioi ((n : ℝ≥0∞) + 1)⁻¹
  have hVo : ∀ n, IsOpen (V n) := fun n ↦
    isOpen_ball.inter (isOpen_Ioi.preimage continuous_infEDist)
  have hVc : ∀ n, IsCompact (closure (V n)) := fun n ↦
    (isBounded_ball.subset inter_subset_left).isCompact_closure
  have hVΩ : ∀ n, closure (V n) ⊆ Ω := fun n x hx ↦ by
    by_contra hxΩ
    have := closure_lt_subset_le continuous_const continuous_infEDist
      (closure_mono inter_subset_right hx)
    rw [mem_ofPred_eq, infEDist_zero_of_mem hxΩ] at this
    simp at this
  have hΩV : ⋃ n, V n = Ω := by
    refine Subset.antisymm (iUnion_subset fun n ↦ subset_closure.trans (hVΩ n)) fun x hx ↦ ?_
    have hd : infEDist x Ωᶜ ≠ 0 := by
      rw [← pos_iff_ne_zero, infEDist_pos_iff_notMem_closure, hΩ.isClosed_compl.closure_eq]
      exact not_not.2 hx
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hd
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
    refine mem_iUnion.2 ⟨max N M, mem_ball_zero_iff.2 (hM.trans_le ?_), lt_of_le_of_lt ?_ hN⟩
    · exact_mod_cast le_max_right N M
    · gcongr; exact_mod_cast (le_max_left N M).trans (Nat.le_succ _)
  have hV_le (n : ℕ) : ν.restrict (V n) ≤ μ.restrict (V n) := by
    have hνV_fin : ν (V n) < ⊤ := (measure_mono subset_closure).trans_lt (hνK _ (hVc n) (hVΩ n))
    have hμV_fin : μ (V n) < ⊤ := (measure_mono subset_closure).trans_lt (hμK _ (hVc n) (hVΩ n))
    have : IsFiniteMeasure (ν.restrict (V n)) := ⟨by rw [restrict_apply_univ]; exact hνV_fin⟩
    have : IsFiniteMeasure (μ.restrict (V n)) := ⟨by rw [restrict_apply_univ]; exact hμV_fin⟩
    have hopen_le : ∀ U, IsOpen U → U ⊆ V n → ν U ≤ μ U := fun U hUo hUV ↦ by
      have hνU_eq : ν U = (ν.restrict (V n)) U := by
        rw [Measure.restrict_apply hUo.measurableSet, inter_eq_left.2 hUV]
      have hνU_fin : (ν.restrict (V n)) U ≠ ⊤ := by
        rw [← hνU_eq]; exact ((measure_mono hUV).trans_lt hνV_fin).ne
      rw [hνU_eq, hUo.measurableSet.measure_eq_iSup_isCompact_of_ne_top hνU_fin]
      refine iSup₂_le fun K hKU ↦ iSup_le fun hKc ↦ ?_
      rw [Measure.restrict_apply hKc.measurableSet, inter_eq_left.2 (hKU.trans hUV)]
      exact (hK_le K hKc (hKU.trans (hUV.trans (subset_closure.trans (hVΩ n))))).trans
        (measure_mono hKU)
    rw [Measure.le_iff]
    intro s hs
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    have hsub_V : s ∩ V n ⊆ V n := inter_subset_right
    have hμs_eq : μ (s ∩ V n) = (μ.restrict (V n)) (s ∩ V n) := by
      rw [Measure.restrict_apply (hs.inter (hVo n).measurableSet), inter_eq_left.2 hsub_V]
    rw [hμs_eq, Set.measure_eq_iInf_isOpen (s ∩ V n) (μ.restrict (V n))]
    refine le_iInf₂ fun U hsU ↦ le_iInf fun hUo ↦ ?_
    rw [Measure.restrict_apply hUo.measurableSet]
    exact (measure_mono (subset_inter hsU hsub_V)).trans
      (hopen_le (U ∩ V n) (hUo.inter (hVo n)) inter_subset_right)
  rw [Measure.le_iff]
  intro s hs
  have hdiff : ν (s \ Ω) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hνc
  have hs_eq : s ∩ Ω = ⋃ n, s ∩ disjointed V n := by
    rw [← inter_iUnion, iUnion_disjointed, hΩV]
  have hdm : ∀ n, MeasurableSet (disjointed V n) :=
    MeasurableSet.disjointed fun n ↦ (hVo n).measurableSet
  have hds : Pairwise (Function.onFun Disjoint fun n ↦ s ∩ disjointed V n) :=
    fun _ _ hij ↦ (disjoint_disjointed V hij).mono inter_subset_right inter_subset_right
  have h1 : ν s = ∑' n, ν (s ∩ disjointed V n) := by
    rw [← measure_inter_add_sdiff s hΩ.measurableSet, hdiff, add_zero, hs_eq,
      measure_iUnion hds fun n ↦ hs.inter (hdm n)]
  have h2 : ∑' n, ν (s ∩ disjointed V n) ≤ ∑' n, μ (s ∩ disjointed V n) := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_) CompleteLattice.summable CompleteLattice.summable
    have hsub : s ∩ disjointed V n ⊆ V n := inter_subset_right.trans (disjointed_subset V n)
    have hν' : ν (s ∩ disjointed V n) = (ν.restrict (V n)) (s ∩ disjointed V n) := by
      rw [Measure.restrict_apply (hs.inter (hdm n)), inter_eq_left.2 hsub]
    have hμ' : μ (s ∩ disjointed V n) = (μ.restrict (V n)) (s ∩ disjointed V n) := by
      rw [Measure.restrict_apply (hs.inter (hdm n)), inter_eq_left.2 hsub]
    rw [hν', hμ']
    exact hV_le n (s ∩ disjointed V n)
  have h3 : ∑' n, μ (s ∩ disjointed V n) = μ (s ∩ Ω) := by
    rw [← measure_iUnion hds fun n ↦ hs.inter (hdm n), ← hs_eq]
  exact (h1.trans_le (h2.trans_eq h3)).trans (measure_mono inter_subset_left)

/-- Two Borel measures concentrated on an open set `Ω` and finite on compact subsets of `Ω` are
equal if their integrals agree on all `φ : C_c(E, ℝ)` with `tsupport φ ⊆ Ω`. -/
theorem measure_eq_of_forall_integral_eq_on {Ω : Set E} (hΩ : IsOpen Ω)
    {ν μ : Measure E}
    (hνK : ∀ K, IsCompact K → K ⊆ Ω → ν K < ⊤)
    (hμK : ∀ K, IsCompact K → K ⊆ Ω → μ K < ⊤)
    (hνc : ν Ωᶜ = 0) (hμc : μ Ωᶜ = 0)
    (heq : ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Ω → ∫ x, φ x ∂ν = ∫ x, φ x ∂μ) :
    ν = μ :=
  le_antisymm
    (measure_le_of_forall_integral_nonneg_le_on hΩ hνK hμK hνc fun φ _ hφΩ ↦ (heq φ hφΩ).le)
    (measure_le_of_forall_integral_nonneg_le_on hΩ hμK hνK hμc fun φ _ hφΩ ↦ (heq φ hφΩ).ge)

end MeasureAndMaxima

/-! ### 3. Local Uniform Compactness and Finite Atomic Vague Approximation -/

section CompactnessAndAtomicApprox

variable {E : Type*} [NormedAddCommGroup E]

/-- Local uniform compactness (Arzelà–Ascoli) for a uniformly bounded sequence of convex functions
on an open set `Ω`: there is a strictly increasing subsequence converging locally uniformly on `Ω`
to a convex function `u`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_of_convexOn_bdd
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {us : ℕ → E → ℝ} (hus : ∀ k, ConvexOn ℝ Ω (us k))
    {M : ℝ} (hM : ∀ k, ∀ x ∈ Ω, |us k x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (u : E → ℝ), StrictMono φ ∧ ConvexOn ℝ Ω u ∧
      TendstoLocallyUniformlyOn (fun n ↦ us (φ n)) u atTop Ω := by
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let f : ℕ → C(Ω, ℝ) := fun k ↦ ⟨Ω.domRestrict (us k), ((hus k).continuousOn hΩ).domRestrict⟩
  have hequi : Equicontinuous fun k ↦ ⇑(f k) := by
    intro ⟨x₀, hx₀⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
    have hr2 : 0 < r / 2 := half_pos hr
    set L : ℝ≥0 := (2 * M / (r / 2)).toNNReal
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨min (r / 2) (ε / ((L : ℝ) + 1)), lt_min hr2 (by positivity), fun ⟨y, hy⟩ hdist k ↦ ?_⟩
    have hLip : LipschitzOnWith L (us k) (ball x₀ (r - r / 2)) :=
      ((hus k).subset hball (convex_ball x₀ r)).lipschitzOnWith_of_abs_le hr2 fun a ha ↦
        hM k a (hball ha)
    rw [show r - r / 2 = r / 2 by ring] at hLip
    have hdist_E : dist y x₀ < min (r / 2) (ε / ((L : ℝ) + 1)) := by
      simpa only [Subtype.dist_eq] using hdist
    have hyb : y ∈ ball x₀ (r / 2) := mem_ball.2 (hdist_E.trans_le (min_le_left _ _))
    have hd := hLip.dist_le_mul y hyb x₀ (mem_ball_self hr2)
    have hdist_lt : dist y x₀ < ε / ((L : ℝ) + 1) := hdist_E.trans_le (min_le_right _ _)
    have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    rw [dist_comm]
    calc dist (f k ⟨y, hy⟩) (f k ⟨x₀, hx₀⟩) = dist (us k y) (us k x₀) := rfl
      _ ≤ (L : ℝ) * dist y x₀ := by simpa using hd
      _ ≤ ((L : ℝ) + 1) * dist y x₀ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) := mul_lt_mul_of_pos_left hdist_lt hL1
      _ = ε := mul_div_cancel₀ ε hL1.ne'
  have hcomp : IsCompact (closure (range f)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun ⟨x, hx⟩ ↦
      ⟨Icc (-M) M, isCompact_Icc, fun k ↦ abs_le.1 (hM k x hx)⟩
  obtain ⟨g, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  have hloc : TendstoLocallyUniformly (fun n ↦ ⇑(f (φ n))) ⇑g atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hlim
  classical
  let u : E → ℝ := fun x ↦ if hx : x ∈ Ω then g ⟨x, hx⟩ else 0
  have hlimOn : TendstoLocallyUniformlyOn (fun n ↦ us (φ n)) u atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    refine hloc.congr_right fun ⟨x, hx⟩ ↦ ?_
    simp [u, hx]
  have hu : ConvexOn ℝ Ω u :=
    convexOn_of_tendsto (Eventually.of_forall fun n ↦ hus (φ n)) fun x hx ↦ hlimOn.tendsto_at hx
  exact ⟨φ, u, hφ, hu, hlimOn⟩

/-- Finite atomic vague approximation of a finite Borel measure on an open set `Ω`: there exists
a sequence of finite sums of positive Dirac masses supported in `Ω`, with total mass at most `ν Ω`,
converging vaguely to `ν` on `Ω`. -/
theorem exists_atomic_vague_approx_on [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ν : Measure E} (hνfin : ν Ω < ⊤) :
    ∃ (N : ℕ → ℕ) (x : ∀ k, Fin (N k) → E) (α : ∀ k, Fin (N k) → ℝ),
      (∀ k i, x k i ∈ Ω) ∧
      (∀ k i, 0 < α k i) ∧
      (∀ k, (∑ i : Fin (N k), ENNReal.ofReal (α k i) • Measure.dirac (x k i)) Ω ≤ ν Ω) ∧
      ∀ ψ : C_c(E, ℝ), tsupport ψ ⊆ Ω →
        Tendsto (fun k ↦ ∫ z, ψ z ∂(∑ i : Fin (N k),
            ENNReal.ofReal (α k i) • Measure.dirac (x k i)))
          atTop (𝓝 (∫ z, ψ z ∂ν)) := by
  classical
  set K : ℕ → Set E := fun k ↦
    closedBall (0 : E) (k + 1) ∩ (fun z ↦ infEDist z Ωᶜ) ⁻¹' Ici ((k : ℝ≥0∞) + 1)⁻¹
  have hKc : ∀ k, IsCompact (K k) := fun k ↦
    (isCompact_closedBall 0 _).of_isClosed_subset
      (isClosed_closedBall.inter (isClosed_Ici.preimage continuous_infEDist)) inter_subset_left
  have hKΩ : ∀ k, K k ⊆ Ω := fun k z hz ↦ by
    by_contra hzΩ
    have h := hz.2
    rw [mem_preimage, mem_Ici, infEDist_zero_of_mem hzΩ] at h
    simp at h
  have hKmono : Monotone K := fun m n hmn z hz ↦
    ⟨closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hmn 1) hz.1,
      le_trans (by gcongr) (show ((m : ℝ≥0∞) + 1)⁻¹ ≤ infEDist z Ωᶜ from hz.2)⟩
  have hstep : ∀ k : ℕ, ∃ (n : ℕ) (x : Fin n → E) (α : Fin n → ℝ) (P : Fin n → Set E),
      (∀ i, x i ∈ P i) ∧ (∀ i, P i ⊆ Ω) ∧ (∀ i, MeasurableSet (P i)) ∧
      Pairwise (Function.onFun Disjoint P) ∧ (∀ i, P i ⊆ ball (x i) (2 / ((k : ℝ) + 1))) ∧
      (∀ i, 0 < α i) ∧ (∀ i, ENNReal.ofReal (α i) = ν (P i)) ∧
      ν (K k \ ⋃ i, P i) = 0 := by
    intro k
    set r : ℝ := 1 / ((k : ℝ) + 1)
    have hr : 0 < r := by positivity
    obtain ⟨t, -, ht_fin, ht_cov⟩ := (hKc k).elim_finite_subcover_image
      (c := fun c ↦ ball c r) (fun _ _ ↦ isOpen_ball) fun z hz ↦
        mem_biUnion hz (mem_ball_self hr)
    let tf : Finset E := ht_fin.toFinset
    let m := tf.card
    let e : Fin m ≃ tf := (Fintype.equivFinOfCardEq (Fintype.card_coe tf)).symm
    let B : Fin m → Set E := fun j ↦ disjointed (fun j' : Fin m ↦ K k ∩ ball (e j' : E) r) j
    have hBm : ∀ j, MeasurableSet (B j) := fun j ↦
      disjointedRec (fun _ _ h ↦ h.diff ((hKc k).measurableSet.inter measurableSet_ball))
        ((hKc k).measurableSet.inter measurableSet_ball)
    have hBdisj : Pairwise (Function.onFun Disjoint B) := disjoint_disjointed _
    have hBsubK : ∀ j, B j ⊆ K k := fun j ↦ (disjointed_subset _ j).trans inter_subset_left
    have hBsubBall : ∀ j, B j ⊆ ball (e j : E) r := fun j ↦
      (disjointed_subset _ j).trans inter_subset_right
    have hBunion : ⋃ j, B j = K k := by
      rw [iUnion_disjointed]
      refine Subset.antisymm (iUnion_subset fun j ↦ inter_subset_left) fun z hz ↦ ?_
      obtain ⟨c, hct, hzc⟩ := mem_iUnion₂.1 (ht_cov hz)
      have hctf : c ∈ tf := ht_fin.mem_toFinset.2 hct
      exact mem_iUnion.2 ⟨e.symm ⟨c, hctf⟩, hz, by simpa using hzc⟩
    let posFin : Finset (Fin m) := Finset.univ.filter fun j ↦ 0 < ν (B j)
    let n := posFin.card
    let e' : Fin n ≃ posFin := (Fintype.equivFinOfCardEq (Fintype.card_coe posFin)).symm
    let P : Fin n → Set E := fun i ↦ B (e' i : Fin m)
    have hPpos : ∀ i, 0 < ν (P i) := fun i ↦ (Finset.mem_filter.1 (e' i).property).2
    have hPne : ∀ i, (P i).Nonempty := fun i ↦ by
      by_contra h
      have hpos := hPpos i
      rw [Set.not_nonempty_iff_eq_empty.1 h, measure_empty] at hpos
      exact (lt_irrefl 0) hpos
    choose x hxP using hPne
    have hPfin : ∀ i, ν (P i) < ⊤ := fun i ↦
      (measure_mono ((hBsubK _).trans (hKΩ k))).trans_lt hνfin
    let α : Fin n → ℝ := fun i ↦ (ν (P i)).toReal
    refine ⟨n, x, α, P, hxP, fun i ↦ (hBsubK _).trans (hKΩ k), fun i ↦ hBm _,
      fun i j hij ↦ hBdisj fun h ↦ hij (e'.injective (Subtype.ext h)), fun i z hz ↦ ?_,
      fun i ↦ ENNReal.toReal_pos (hPpos i).ne' (hPfin i).ne,
      fun i ↦ ENNReal.ofReal_toReal (hPfin i).ne, ?_⟩
    · have hz' : dist z (e (e' i : Fin m) : E) < r := hBsubBall _ hz
      have hx' : dist (x i) (e (e' i : Fin m) : E) < r := hBsubBall _ (hxP i)
      rw [mem_ball]
      calc dist z (x i) ≤ dist z (e (e' i : Fin m) : E) + dist (e (e' i : Fin m) : E) (x i) :=
            dist_triangle _ _ _
        _ < r + r := by rw [dist_comm (e _ : E) (x i)]; linarith
        _ = 2 / ((k : ℝ) + 1) := by dsimp only [r]; ring
    · have hsub_null : K k \ ⋃ i, P i ⊆
          ⋃ j ∈ Finset.univ.filter (fun j : Fin m ↦ ν (B j) = 0), B j := by
        rintro z ⟨hzK, hzn⟩
        rw [← hBunion] at hzK
        obtain ⟨j, hzj⟩ := mem_iUnion.1 hzK
        refine mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hzj⟩
        by_contra hne0
        have hjmem : j ∈ posFin :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, pos_iff_ne_zero.2 hne0⟩
        exact hzn (mem_iUnion.2 ⟨e'.symm ⟨j, hjmem⟩, by simpa [P] using hzj⟩)
      refine measure_mono_null hsub_null (nonpos_iff_eq_zero.1 ?_)
      exact (measure_biUnion_finset_le _ _).trans_eq
        (Finset.sum_eq_zero fun j hj ↦ (Finset.mem_filter.1 hj).2)
  choose N x α P hxP hPΩ hPm hPdisj hPball hαpos hαeq hKdiff using hstep
  have hsum_P_le (k : ℕ) : ∑ i : Fin (N k), ν (P k i) ≤ ν Ω := by
    rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hPdisj k hij) (fun i _ ↦ hPm k i)]
    exact measure_mono (iUnion₂_subset fun i _ ↦ hPΩ k i)
  refine ⟨N, x, α, fun k i ↦ hPΩ k i (hxP k i), hαpos, fun k ↦ ?_, fun ψ hψΩ ↦ ?_⟩
  · have hsum_eq : (∑ i : Fin (N k), ENNReal.ofReal (α k i) • Measure.dirac (x k i)) Ω =
        ∑ i : Fin (N k), ν (P k i) := by
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [_root_.smul_apply, Measure.dirac_apply' _ hΩ.measurableSet,
        indicator_of_mem (hPΩ k i (hxP k i)), Pi.one_apply, smul_eq_mul, mul_one, hαeq k i]
    exact hsum_eq.trans_le (hsum_P_le k)
  · set L := tsupport ψ
    have hLc : IsCompact L := ψ.hasCompactSupport
    have hL_fin : ν L < ⊤ := (measure_mono hψΩ).trans_lt hνfin
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, L ⊆ K k₀ := by
      rcases L.eq_empty_or_nonempty with hLe | hLne
      · exact ⟨0, by simp [hLe]⟩
      obtain ⟨z₀, hz₀, hmin⟩ := hLc.exists_isMinOn hLne continuous_infEDist.continuousOn
      have hpos_d : 0 < infEDist z₀ Ωᶜ := by
        rw [infEDist_pos_iff_notMem_closure, hΩ.isClosed_compl.closure_eq]
        exact not_not.2 (hψΩ hz₀)
      obtain ⟨n₁, hn₁⟩ := ENNReal.exists_inv_nat_lt hpos_d.ne'
      obtain ⟨R, hR⟩ := hLc.isBounded.exists_norm_le
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt R
      refine ⟨max n₁ n₂, fun z hz ↦ ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩⟩
      · have h1 : ‖z‖ ≤ R := hR z hz
        have h2 : (n₂ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) + 1 := by
          exact_mod_cast (le_max_right n₁ n₂).trans (Nat.le_succ _)
        linarith
      · have hle : infEDist z₀ Ωᶜ ≤ infEDist z Ωᶜ := isMinOn_iff.1 hmin z hz
        have hinv : (((max n₁ n₂ : ℕ) : ℝ≥0∞) + 1)⁻¹ ≤ (n₁ : ℝ≥0∞)⁻¹ := by
          gcongr; exact_mod_cast (le_max_left n₁ n₂).trans (Nat.le_succ _)
        exact hinv.trans (hn₁.le.trans hle)
    have hψ_unif : UniformContinuous ψ :=
      ψ.hasCompactSupport.uniformContinuous_of_continuous ψ.continuous
    rw [Metric.tendsto_atTop]
    intro ε hε
    set Mν : ℝ := (ν Ω).toReal + 1
    have hMν_pos : 0 < Mν := by positivity
    obtain ⟨δ, hδ, hδψ⟩ := Metric.uniformContinuous_iff.1 hψ_unif (ε / Mν) (div_pos hε hMν_pos)
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt (2 / δ)
    refine ⟨max k₀ k₁, fun k hk ↦ ?_⟩
    have hLk : L ⊆ K k := hk₀.trans (hKmono (le_of_max_le_left hk))
    have hmesh : 2 / ((k : ℝ) + 1) < δ := by
      have hk1 : 2 / δ < (k : ℝ) + 1 := by
        have hle : (k₁ : ℝ) ≤ k := by exact_mod_cast le_of_max_le_right hk
        linarith
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at hk1
      linarith
    set μk : Measure E := ∑ i : Fin (N k), ENNReal.ofReal (α k i) • Measure.dirac (x k i)
    have hμk_int : ∫ z, ψ z ∂μk = ∑ i : Fin (N k), α k i * ψ (x k i) := by
      have hint_i (i : Fin (N k)) :
          Integrable ψ (ENNReal.ofReal (α k i) • Measure.dirac (x k i)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hsum_int : ∀ (s : Finset (Fin (N k))),
          Integrable ψ (∑ i ∈ s, ENNReal.ofReal (α k i) • Measure.dirac (x k i)) ∧
          ∫ z, ψ z ∂(∑ i ∈ s, ENNReal.ofReal (α k i) • Measure.dirac (x k i)) =
            ∑ i ∈ s, α k i * ψ (x k i) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => exact ⟨by simp, by simp⟩
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          refine ⟨(hint_i a).add_measure ih.1, ?_⟩
          rw [integral_add_measure (hint_i a) ih.1, ih.2, integral_smul_measure,
            ENNReal.toReal_ofReal (hαpos k a).le, integral_dirac, smul_eq_mul]
      exact (hsum_int Finset.univ).2
    have hint_global : Integrable ψ ν :=
      (integrableOn_iff_integrable_of_support_subset (subset_tsupport ψ)).mp <|
        ψ.continuous.continuousOn.integrableOn_of_subset_isCompact hLc
          (isClosed_tsupport ψ).measurableSet Subset.rfl hL_fin.ne
    have hν_int_eq : ∫ z, ψ z ∂ν = ∑ i : Fin (N k), ∫ z in P k i, ψ z ∂ν := by
      have hsupp_U : ∀ᵐ z ∂ν, z ∉ ⋃ i, P k i → ψ z = 0 := by
        have hnull : ν (L \ ⋃ i, P k i) = 0 :=
          measure_mono_null (sdiff_subset_sdiff_left hLk) (hKdiff k)
        filter_upwards [compl_mem_ae_iff.2 hnull] with z hz hzn
        by_contra hψz
        exact hz ⟨subset_tsupport ψ hψz, hzn⟩
      have hset_eq : ∫ z, ψ z ∂ν = ∫ z in ⋃ i, P k i, ψ z ∂ν := by
        rw [← integral_indicator (MeasurableSet.iUnion (hPm k))]
        refine integral_congr_ae ?_
        filter_upwards [hsupp_U] with z hz
        by_cases hzm : z ∈ ⋃ i, P k i
        · simp [hzm]
        · simp [hzm, hz hzm]
      rw [hset_eq, integral_iUnion_fintype (hPm k) (hPdisj k) fun i ↦ hint_global.integrableOn]
    rw [Real.dist_eq, hμk_int, hν_int_eq, ← Finset.sum_sub_distrib]
    have hterm (i : Fin (N k)) :
        |α k i * ψ (x k i) - ∫ z in P k i, ψ z ∂ν| ≤ (ε / Mν) * α k i := by
      have hPi_fin : ν (P k i) ≠ ⊤ := ((measure_mono (hPΩ k i)).trans_lt hνfin).ne
      have hα_toReal : α k i = (ν (P k i)).toReal := by
        rw [← hαeq k i, ENNReal.toReal_ofReal (hαpos k i).le]
      have hconst : α k i * ψ (x k i) = ∫ _ in P k i, ψ (x k i) ∂ν := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, hα_toReal]
      rw [hconst, ← integral_sub (integrableOn_const hPi_fin) hint_global.integrableOn]
      calc |∫ z in P k i, (ψ (x k i) - ψ z) ∂ν|
          ≤ ∫ z in P k i, |ψ (x k i) - ψ z| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _ in P k i, (ε / Mν) ∂ν := by
            refine setIntegral_mono_on
              ((integrableOn_const hPi_fin).sub hint_global.integrableOn).abs
              (integrableOn_const hPi_fin) (hPm k i) fun z hz ↦ ?_
            have hzx : dist (x k i) z < δ := by
              rw [dist_comm]
              exact (mem_ball.1 (hPball k i hz)).trans hmesh
            simpa [Real.dist_eq] using (hδψ hzx).le
        _ = (ε / Mν) * α k i := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, hα_toReal, mul_comm]
    have hsum_α : ∑ i : Fin (N k), α k i ≤ (ν Ω).toReal := by
      have hof : ENNReal.ofReal (∑ i : Fin (N k), α k i) ≤ ν Ω := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hαpos k i).le]
        simp_rw [hαeq k]
        exact hsum_P_le k
      exact (ENNReal.ofReal_le_iff_le_toReal hνfin.ne).1 hof
    calc |∑ i : Fin (N k), (α k i * ψ (x k i) - ∫ z in P k i, ψ z ∂ν)|
        ≤ ∑ i : Fin (N k), |α k i * ψ (x k i) - ∫ z in P k i, ψ z ∂ν| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (N k), (ε / Mν) * α k i := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (ε / Mν) * ∑ i : Fin (N k), α k i := (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / Mν) * (ν Ω).toReal := mul_le_mul_of_nonneg_left hsum_α (by positivity)
      _ < (ε / Mν) * Mν := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hMν_pos)
      _ = ε := div_mul_cancel₀ ε hMν_pos.ne'

end CompactnessAndAtomicApprox

end TauCeti

end
