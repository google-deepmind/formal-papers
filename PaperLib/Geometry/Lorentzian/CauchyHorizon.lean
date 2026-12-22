/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.AcausalSurface
public import PaperLib.Geometry.Lorentzian.HalfInextendibleCurve
public import PaperLib.Geometry.Lorentzian.NullCausalityEncoding
public import PaperLib.Geometry.Lorentzian.TimelikeFlow

import PaperLib.Geometry.Lorentzian.ChronologyPushUp
import PaperLib.Geometry.Lorentzian.LimitCurve
import PaperLib.Geometry.Lorentzian.NullDistanceTopology
import PaperLib.Geometry.Lorentzian.ProductSpacetime
import PaperLib.Geometry.Lorentzian.ProperTimeFunction
import PaperLib.Geometry.Lorentzian.UnitSpeedCurve
import PaperLib.Geometry.Lorentzian.WickMetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Domains of Dependence, Cauchy Horizons, and Past-Causal Sequence Limits

Develops future, past, and two-sided domains of dependence (`futureCauchyDev`, `pastCauchyDev`,
`cauchyDev`), their closure-operator properties, two-sided single-curve characterization, and
piecewise-smooth versus locally Lipschitz comparison lemmas, future and past Cauchy horizons
(`futureCauchyHorizon`, `pastCauchyHorizon`), future and past Cauchy hypersurfaces
(`IsFutureCauchy`, `IsPastCauchy`), concatenation and time-reversal symmetries, closure and
closedness properties away from horizons, and diagonal Arzelà--Ascoli and Lorentzian limit curve
extraction for unit-speed past-causal sequences, under standard Lean axioms.

## Main declarations

* `Manifold.futureCauchyDev`, `Manifold.pastCauchyDev`, `Manifold.cauchyDev`: future, past, and
  two-sided domains of dependence `D⁺(S)`, `D⁻(S)`, and `D(S)`.
* `Manifold.futureCauchyDev_idem`, `Manifold.pastCauchyDev_idem`, `Manifold.cauchyDev_idem`,
  `Manifold.mem_cauchyDev_iff_exists_inextendibleLip`,
  `Manifold.cauchyDev_eq_univ_of_isLipCauchySurface`,
  `Manifold.futureCauchyDev_inter_pastCauchyDev_of_isLipCauchySurface`: idempotence, two-sided
  single-curve characterization, and Lipschitz Cauchy surface properties.
* `Manifold.futureCauchyDev_subset_piecewiseSmooth`,
  `Manifold.pastCauchyDev_subset_piecewiseSmooth`,
  `Manifold.cauchyDev_subset_piecewiseSmooth`: piecewise-smooth versus locally Lipschitz comparison
  inclusions for domains of dependence.
* `Manifold.futureCauchyHorizon`, `Manifold.pastCauchyHorizon`: future and past Cauchy horizons
  `H⁺(S)` and `H⁻(S)`.
* `Manifold.IsFutureCauchy`, `Manifold.IsPastCauchy`: future and past Cauchy hypersurfaces.
* `Manifold.timelikeFlow_reverseTimeOrientation`, `Manifold.isPastInextendible_timelikeFlow`:
  time-reversal symmetry and past inextendibility of `timelikeFlow`.
* `Manifold.chronoPastSet_closure_futureCauchyDev`,
  `Manifold.closure_futureCauchyDev_inter_closure_chronoPastSet_subset`,
  `Manifold.isClosed_of_futureCauchyHorizon_eq_empty`,
  `Manifold.isEdgelessAcausal_of_isFutureCauchy`,
  `Manifold.exists_timelikeFlow_mem_of_mem_closure_futureCauchyDev`,
  `Manifold.mem_futureCauchyDev_of_lipCausalLe_not_mem_chronoPastSet`: closure, closedness, and
  push-in membership properties for domains of dependence.
* `Manifold.exists_pastCausal_seq_limit_of_unitSpeed`,
  `Manifold.exists_unitSpeed_pastCausal_seq_limit`: diagonal Arzelà--Ascoli and Lorentzian limit
  curve extraction for causal sequences with convergent initial points.

## References

* Gregory J. Galloway, *A note on null distance and causality encoding*, arXiv:2306.17128 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

open PaperLib.Geometry.Lorentzian TauCeti TauCeti.Manifold

section DefsAndBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-! ### 1. Domains of Dependence, Cauchy Horizons, and Future/Past Cauchy Hypersurfaces -/

/-- The **future domain of dependence** (future Cauchy development) `D⁺(S)` of `S ⊆ X` consists
of all points `p : X` such that every past-inextendible locally Lipschitz causal curve starting at
`p` meets `S`. -/
def futureCauchyDev (τ_or : TimeOrientation g) (S : Set X) : Set X :=
  {p : X | ∀ η : ℝ → X, IsPastInextendibleLipCausalFrom τ_or p η → ∃ s ≥ 0, η s ∈ S}

/-- The **past domain of dependence** (past Cauchy development) `D⁻(S)` of `S ⊆ X` consists of all
points `p : X` such that every future-inextendible locally Lipschitz causal curve starting at `p`
meets `S`. -/
def pastCauchyDev (τ_or : TimeOrientation g) (S : Set X) : Set X :=
  {p : X | ∀ γ : ℝ → X, IsFutureInextendibleLipCausalFrom τ_or p γ → ∃ s ≥ 0, γ s ∈ S}

/-- The **(two-sided) domain of dependence** `D(S) = D⁺(S) ∪ D⁻(S)`. -/
def cauchyDev (τ_or : TimeOrientation g) (S : Set X) : Set X :=
  futureCauchyDev τ_or S ∪ pastCauchyDev τ_or S

/-- The **future Cauchy horizon** `H⁺(S) = closure (D⁺(S)) \ I⁻(D⁺(S))`. -/
def futureCauchyHorizon (τ_or : TimeOrientation g) (S : Set X) : Set X :=
  closure (futureCauchyDev τ_or S) \ Lorentzian.chronoPastSet τ_or (futureCauchyDev τ_or S)

/-- The **past Cauchy horizon** `H⁻(S) = closure (D⁻(S)) \ I⁺(D⁻(S))`. -/
def pastCauchyHorizon (τ_or : TimeOrientation g) (S : Set X) : Set X :=
  closure (pastCauchyDev τ_or S) \ Lorentzian.chronoFutureSet τ_or (pastCauchyDev τ_or S)

/-- A subset `S ⊆ X` is a **future Cauchy hypersurface** if it is an acausal hypersurface with
empty future Cauchy horizon (`futureCauchyHorizon τ_or S = ∅`). -/
def IsFutureCauchy (τ_or : TimeOrientation g) (S : Set X) : Prop :=
  IsAcausalHypersurface τ_or S ∧ futureCauchyHorizon τ_or S = ∅

/-- A subset `S ⊆ X` is a **past Cauchy hypersurface** if it is an acausal hypersurface with
empty past Cauchy horizon (`pastCauchyHorizon τ_or S = ∅`). -/
def IsPastCauchy (τ_or : TimeOrientation g) (S : Set X) : Prop :=
  IsAcausalHypersurface τ_or S ∧ pastCauchyHorizon τ_or S = ∅

theorem futureCauchyDev_def (τ_or : TimeOrientation g) (S : Set X) :
    futureCauchyDev τ_or S =
      {p : X | ∀ η : ℝ → X, IsPastInextendibleLipCausalFrom τ_or p η → ∃ s ≥ 0, η s ∈ S} := by
  rfl

theorem pastCauchyDev_def (τ_or : TimeOrientation g) (S : Set X) :
    pastCauchyDev τ_or S =
      {p : X | ∀ γ : ℝ → X, IsFutureInextendibleLipCausalFrom τ_or p γ → ∃ s ≥ 0, γ s ∈ S} := by
  rfl

theorem cauchyDev_def (τ_or : TimeOrientation g) (S : Set X) :
    cauchyDev τ_or S = futureCauchyDev τ_or S ∪ pastCauchyDev τ_or S := by rfl

theorem futureCauchyHorizon_def (τ_or : TimeOrientation g) (S : Set X) :
    futureCauchyHorizon τ_or S =
      closure (futureCauchyDev τ_or S) \
        Lorentzian.chronoPastSet τ_or (futureCauchyDev τ_or S) := by rfl

theorem pastCauchyHorizon_def (τ_or : TimeOrientation g) (S : Set X) :
    pastCauchyHorizon τ_or S =
      closure (pastCauchyDev τ_or S) \
        Lorentzian.chronoFutureSet τ_or (pastCauchyDev τ_or S) := by rfl

theorem isFutureCauchy_def (τ_or : TimeOrientation g) (S : Set X) :
    IsFutureCauchy τ_or S ↔ IsAcausalHypersurface τ_or S ∧ futureCauchyHorizon τ_or S = ∅ :=
  Iff.rfl

theorem isPastCauchy_def (τ_or : TimeOrientation g) (S : Set X) :
    IsPastCauchy τ_or S ↔ IsAcausalHypersurface τ_or S ∧ pastCauchyHorizon τ_or S = ∅ :=
  Iff.rfl

@[grind =]
theorem mem_futureCauchyDev_iff (τ_or : TimeOrientation g) (S : Set X) (p : X) :
    p ∈ futureCauchyDev τ_or S ↔
      ∀ η : ℝ → X, IsPastInextendibleLipCausalFrom τ_or p η → ∃ s ≥ 0, η s ∈ S := Iff.rfl

@[grind =]
theorem mem_pastCauchyDev_iff (τ_or : TimeOrientation g) (S : Set X) (p : X) :
    p ∈ pastCauchyDev τ_or S ↔
      ∀ γ : ℝ → X, IsFutureInextendibleLipCausalFrom τ_or p γ → ∃ s ≥ 0, γ s ∈ S := Iff.rfl

@[simp, grind =]
theorem mem_cauchyDev_iff (τ_or : TimeOrientation g) (S : Set X) (p : X) :
    p ∈ cauchyDev τ_or S ↔ p ∈ futureCauchyDev τ_or S ∨ p ∈ pastCauchyDev τ_or S := Iff.rfl

@[simp, grind =]
theorem mem_futureCauchyHorizon_iff (τ_or : TimeOrientation g) (S : Set X) (p : X) :
    p ∈ futureCauchyHorizon τ_or S ↔
      p ∈ closure (futureCauchyDev τ_or S) ∧
        p ∉ Lorentzian.chronoPastSet τ_or (futureCauchyDev τ_or S) :=
  Iff.rfl

@[simp, grind =]
theorem mem_pastCauchyHorizon_iff (τ_or : TimeOrientation g) (S : Set X) (p : X) :
    p ∈ pastCauchyHorizon τ_or S ↔
      p ∈ closure (pastCauchyDev τ_or S) ∧
        p ∉ Lorentzian.chronoFutureSet τ_or (pastCauchyDev τ_or S) :=
  Iff.rfl

@[simp, grind =]
theorem isFutureCauchy_iff (τ_or : TimeOrientation g) (S : Set X) :
    IsFutureCauchy τ_or S ↔ IsAcausalHypersurface τ_or S ∧ futureCauchyHorizon τ_or S = ∅ :=
  Iff.rfl

@[simp, grind =]
theorem isPastCauchy_iff (τ_or : TimeOrientation g) (S : Set X) :
    IsPastCauchy τ_or S ↔ IsAcausalHypersurface τ_or S ∧ pastCauchyHorizon τ_or S = ∅ :=
  Iff.rfl

theorem IsFutureCauchy.isAcausalHypersurface {τ_or : TimeOrientation g} {S : Set X}
    (h : IsFutureCauchy τ_or S) : IsAcausalHypersurface τ_or S := h.1

theorem IsFutureCauchy.futureCauchyHorizon_eq_empty {τ_or : TimeOrientation g} {S : Set X}
    (h : IsFutureCauchy τ_or S) : futureCauchyHorizon τ_or S = ∅ := h.2

theorem IsPastCauchy.isAcausalHypersurface {τ_or : TimeOrientation g} {S : Set X}
    (h : IsPastCauchy τ_or S) : IsAcausalHypersurface τ_or S := h.1

theorem IsPastCauchy.pastCauchyHorizon_eq_empty {τ_or : TimeOrientation g} {S : Set X}
    (h : IsPastCauchy τ_or S) : pastCauchyHorizon τ_or S = ∅ := h.2

theorem subset_futureCauchyDev (τ_or : TimeOrientation g) (S : Set X) :
    S ⊆ futureCauchyDev τ_or S := fun _ hp _ hη ↦ ⟨0, le_rfl, hη.zero_eq ▸ hp⟩

theorem subset_pastCauchyDev (τ_or : TimeOrientation g) (S : Set X) :
    S ⊆ pastCauchyDev τ_or S := fun _ hp _ hγ ↦ ⟨0, le_rfl, hγ.zero_eq ▸ hp⟩

theorem subset_cauchyDev (τ_or : TimeOrientation g) (S : Set X) :
    S ⊆ cauchyDev τ_or S :=
  (subset_futureCauchyDev τ_or S).trans subset_union_left

theorem futureCauchyDev_subset_cauchyDev (τ_or : TimeOrientation g) (S : Set X) :
    futureCauchyDev τ_or S ⊆ cauchyDev τ_or S := subset_union_left

theorem pastCauchyDev_subset_cauchyDev (τ_or : TimeOrientation g) (S : Set X) :
    pastCauchyDev τ_or S ⊆ cauchyDev τ_or S := subset_union_right

@[simp]
theorem futureCauchyDev_univ (τ_or : TimeOrientation g) :
    futureCauchyDev τ_or univ = univ :=
  eq_univ_of_univ_subset (subset_futureCauchyDev τ_or univ)

@[simp]
theorem pastCauchyDev_univ (τ_or : TimeOrientation g) :
    pastCauchyDev τ_or univ = univ :=
  eq_univ_of_univ_subset (subset_pastCauchyDev τ_or univ)

@[simp]
theorem cauchyDev_univ (τ_or : TimeOrientation g) : cauchyDev τ_or univ = univ :=
  eq_univ_of_univ_subset (subset_cauchyDev τ_or univ)

theorem futureCauchyDev_mono (τ_or : TimeOrientation g) {S T : Set X} (hST : S ⊆ T) :
    futureCauchyDev τ_or S ⊆ futureCauchyDev τ_or T := fun _ hp η hη ↦
  let ⟨s, hs, hsS⟩ := hp η hη; ⟨s, hs, hST hsS⟩

theorem pastCauchyDev_mono (τ_or : TimeOrientation g) {S T : Set X} (hST : S ⊆ T) :
    pastCauchyDev τ_or S ⊆ pastCauchyDev τ_or T := fun _ hp γ hγ ↦
  let ⟨s, hs, hsS⟩ := hp γ hγ; ⟨s, hs, hST hsS⟩

theorem cauchyDev_mono (τ_or : TimeOrientation g) {S T : Set X} (hST : S ⊆ T) :
    cauchyDev τ_or S ⊆ cauchyDev τ_or T :=
  union_subset_union (futureCauchyDev_mono τ_or hST) (pastCauchyDev_mono τ_or hST)

/-- Idempotence of the future domain of dependence: `D⁺(D⁺(S)) = D⁺(S)`. -/
@[simp]
theorem futureCauchyDev_idem (τ_or : TimeOrientation g) (S : Set X) :
    futureCauchyDev τ_or (futureCauchyDev τ_or S) = futureCauchyDev τ_or S := by
  refine Subset.antisymm (fun _ hp η hη ↦ ?_)
    (futureCauchyDev_mono τ_or (subset_futureCauchyDev τ_or S))
  obtain ⟨s₁, hs₁, hmem⟩ := hp η hη
  obtain ⟨s₂, hs₂, hsS⟩ := hmem _ (hη.shift hs₁)
  exact ⟨s₁ + s₂, add_nonneg hs₁ hs₂, hsS⟩

/-- Idempotence of the past domain of dependence: `D⁻(D⁻(S)) = D⁻(S)`. -/
@[simp]
theorem pastCauchyDev_idem (τ_or : TimeOrientation g) (S : Set X) :
    pastCauchyDev τ_or (pastCauchyDev τ_or S) = pastCauchyDev τ_or S := by
  refine Subset.antisymm (fun _ hp γ hγ ↦ ?_)
    (pastCauchyDev_mono τ_or (subset_pastCauchyDev τ_or S))
  obtain ⟨s₁, hs₁, hmem⟩ := hp γ hγ
  obtain ⟨s₂, hs₂, hsS⟩ := hmem _ (hγ.shift hs₁)
  exact ⟨s₁ + s₂, add_nonneg hs₁ hs₂, hsS⟩

/-- Reversing the past half of a two-sided inextendible locally Lipschitz future-pointing causal
curve at `t₀` gives a past-inextendible locally Lipschitz causal curve starting at `γ t₀`. -/
theorem isPastInextendibleLipCausalFrom_sub_of_isInextendibleLip
    {τ_or : TimeOrientation g} {γ : ℝ → X} (hγ : IsInextendibleLipFutureCausalCurve τ_or γ)
    (t₀ : ℝ) :
    IsPastInextendibleLipCausalFrom τ_or (γ t₀) (fun s ↦ γ (t₀ - s)) := by
  rw [isInextendibleLipFutureCausalCurve_iff] at hγ
  refine (isPastInextendibleLipCausalFrom_iff τ_or (γ t₀) _).mpr ⟨by simp, fun a b _ hab ↦ ?_, ?_⟩
  · have h := (hγ.1 (t₀ - b) (t₀ - a) (by linarith)).comp_sub_left t₀
    rwa [sub_sub_cancel, sub_sub_cancel] at h
  · rintro ⟨q, hq⟩
    have hlim : Tendsto (fun s : ℝ ↦ t₀ + (-s)) atBot atTop :=
      tendsto_atTop_add_const_left atBot t₀ tendsto_neg_atBot_atTop
    refine hγ.2.2 ⟨q, (hq.comp hlim).congr fun s ↦ ?_⟩
    dsimp only [Function.comp_apply]; ring_nf

/-- Restricting the future half of a two-sided inextendible locally Lipschitz future-pointing causal
curve at `t₀` gives a future-inextendible locally Lipschitz causal curve starting at `γ t₀`. -/
theorem isFutureInextendibleLipCausalFrom_add_of_isInextendibleLip
    {τ_or : TimeOrientation g} {γ : ℝ → X} (hγ : IsInextendibleLipFutureCausalCurve τ_or γ)
    (t₀ : ℝ) :
    IsFutureInextendibleLipCausalFrom τ_or (γ t₀) (fun s ↦ γ (t₀ + s)) := by
  rw [isInextendibleLipFutureCausalCurve_iff] at hγ
  refine (isFutureInextendibleLipCausalFrom_iff τ_or (γ t₀) _).mpr ⟨by simp, fun a b _ hab ↦ ?_, ?_⟩
  · have h := (hγ.1 (t₀ + a) (t₀ + b) (by linarith)).comp_add_const (c := t₀)
    rw [add_sub_cancel_left, add_sub_cancel_left] at h
    exact h.congr fun t _ ↦ by dsimp only; rw [add_comm]
  · rintro ⟨q, hq⟩
    refine hγ.2.1 ⟨q, (hq.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)).congr
      fun s ↦ ?_⟩
    dsimp only [Function.comp_apply, id_eq]; ring_nf

/-- **Single-curve characterization of the two-sided domain of dependence.** A point `p` belongs to
`cauchyDev τ_or S` if and only if every two-sided inextendible locally Lipschitz future-pointing
causal curve through `p` meets `S` at some parameter value. -/
theorem mem_cauchyDev_iff_exists_inextendibleLip (τ_or : TimeOrientation g) (S : Set X) (p : X) :
    p ∈ cauchyDev τ_or S ↔ ∀ γ : ℝ → X, IsInextendibleLipFutureCausalCurve τ_or γ →
      ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, γ t ∈ S := by
  constructor
  · rintro (hp | hp) γ hγ t₀ ht₀
    · obtain ⟨s, -, hsS⟩ :=
        hp _ (ht₀ ▸ isPastInextendibleLipCausalFrom_sub_of_isInextendibleLip hγ t₀)
      exact ⟨t₀ - s, hsS⟩
    · obtain ⟨s, -, hsS⟩ :=
        hp _ (ht₀ ▸ isFutureInextendibleLipCausalFrom_add_of_isInextendibleLip hγ t₀)
      exact ⟨t₀ + s, hsS⟩
  · intro hall
    classical
    by_contra hnot
    rw [mem_cauchyDev_iff, not_or, mem_futureCauchyDev_iff, mem_pastCauchyDev_iff] at hnot
    rcases hnot with ⟨hnot_fut, hnot_past⟩
    push Not at hnot_fut hnot_past
    obtain ⟨η, hη, hmissη⟩ := hnot_fut
    obtain ⟨ζ, hζ, hmissζ⟩ := hnot_past
    let δ : ℝ → X := fun t ↦ if 0 ≤ t then ζ t else η (-t)
    have hδ : IsInextendibleLipFutureCausalCurve τ_or δ :=
      isInextendibleLipFutureCausalCurve_of_past_and_future hη hζ
    obtain ⟨t, htS⟩ := hall δ hδ 0 (by simp [δ, hζ.zero_eq])
    by_cases h0 : 0 ≤ t
    · simp only [δ, h0, ↓reduceIte] at htS; exact hmissζ t h0 htS
    · simp only [δ, h0, ↓reduceIte] at htS
      exact hmissη (-t) (neg_nonneg.mpr (le_of_not_ge h0)) htS

/-- Idempotence of the two-sided domain of dependence: `D(D(S)) = D(S)`. -/
@[simp]
theorem cauchyDev_idem (τ_or : TimeOrientation g) (S : Set X) :
    cauchyDev τ_or (cauchyDev τ_or S) = cauchyDev τ_or S := by
  refine Subset.antisymm (fun p hp ↦ ?_) (cauchyDev_mono τ_or (subset_cauchyDev τ_or S))
  rw [mem_cauchyDev_iff_exists_inextendibleLip] at hp ⊢
  intro γ hγ t₀ ht₀
  obtain ⟨t₁, ht₁⟩ := hp γ hγ t₀ ht₀
  exact (mem_cauchyDev_iff_exists_inextendibleLip τ_or S (γ t₁)).mp ht₁ γ hγ t₁ rfl

theorem futureCauchyDev_empty_of_exists_pastInextendible {τ_or : TimeOrientation g}
    (hex : ∀ p : X, ∃ η : ℝ → X, IsPastInextendibleLipCausalFrom τ_or p η) :
    futureCauchyDev τ_or ∅ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨η, hη⟩ := hex p; obtain ⟨_, -, ht⟩ := hp η hη; exact ht

theorem pastCauchyDev_empty_of_exists_futureInextendible {τ_or : TimeOrientation g}
    (hex : ∀ p : X, ∃ γ : ℝ → X, IsFutureInextendibleLipCausalFrom τ_or p γ) :
    pastCauchyDev τ_or ∅ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨γ, hγ⟩ := hex p; obtain ⟨_, -, ht⟩ := hp γ hγ; exact ht

theorem cauchyDev_empty_of_exists_inextendibleLip {τ_or : TimeOrientation g}
    (hex : ∀ p : X, ∃ γ : ℝ → X, IsInextendibleLipFutureCausalCurve τ_or γ ∧ p ∈ range γ) :
    cauchyDev τ_or ∅ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨γ, hγ, t₀, rfl⟩ := hex p
  obtain ⟨_, ht⟩ := (mem_cauchyDev_iff_exists_inextendibleLip τ_or ∅ (γ t₀)).mp hp γ hγ t₀ rfl
  exact ht

/-- The two-sided domain of dependence of any Lipschitz Cauchy surface is the entire manifold. -/
theorem cauchyDev_eq_univ_of_isLipCauchySurface {τ_or : TimeOrientation g} {S : Set X}
    (hS : IsLipCauchySurface τ_or S) : cauchyDev τ_or S = univ := by
  rw [isLipCauchySurface_iff] at hS
  exact eq_univ_iff_forall.mpr fun p ↦
    (mem_cauchyDev_iff_exists_inextendibleLip τ_or S p).mpr fun γ hγ _ _ ↦ (hS γ hγ).exists

/-- For a Lipschitz Cauchy surface `S` in a spacetime where every point lies on an inextendible
locally Lipschitz future-pointing causal curve, `D⁺(S) ∩ D⁻(S) = S`. -/
theorem futureCauchyDev_inter_pastCauchyDev_of_isLipCauchySurface {τ_or : TimeOrientation g}
    {S : Set X} (hS : IsLipCauchySurface τ_or S)
    (hex : ∀ p : X, ∃ γ : ℝ → X, IsInextendibleLipFutureCausalCurve τ_or γ ∧ p ∈ range γ) :
    futureCauchyDev τ_or S ∩ pastCauchyDev τ_or S = S := by
  rw [isLipCauchySurface_iff] at hS
  refine Subset.antisymm (fun p ⟨hfut, hpast⟩ ↦ ?_)
    (subset_inter (subset_futureCauchyDev τ_or S) (subset_pastCauchyDev τ_or S))
  obtain ⟨γ, hγ, t₀, rfl⟩ := hex p
  obtain ⟨s₁, hs₁, ht₁S⟩ := hfut _ (isPastInextendibleLipCausalFrom_sub_of_isInextendibleLip hγ t₀)
  obtain ⟨s₂, hs₂, ht₂S⟩ :=
    hpast _ (isFutureInextendibleLipCausalFrom_add_of_isInextendibleLip hγ t₀)
  obtain ⟨_, -, huniq⟩ := hS γ hγ
  have heq : t₀ - s₁ = t₀ + s₂ := (huniq (t₀ - s₁) ht₁S).trans (huniq (t₀ + s₂) ht₂S).symm
  have hs₁0 : s₁ = 0 := by linarith
  simpa only [hs₁0, sub_zero] using ht₁S

/-- Every two-sided inextendible piecewise-smooth future-pointing causal curve restricts at `t₀`
(after parameter reversal) to a past-inextendible locally Lipschitz causal curve from `γ t₀`. -/
theorem isPastInextendibleLipCausalFrom_sub_of_isInextendible
    {τ_or : TimeOrientation g} {γ : ℝ → X} (hγ : IsInextendibleFutureCausalCurve τ_or γ)
    (t₀ : ℝ) :
    IsPastInextendibleLipCausalFrom τ_or (γ t₀) (fun s ↦ γ (t₀ - s)) :=
  isPastInextendibleLipCausalFrom_sub_of_isInextendibleLip hγ.isInextendibleLipFutureCausalCurve t₀

/-- Every two-sided inextendible piecewise-smooth future-pointing causal curve restricts at `t₀` to
a future-inextendible locally Lipschitz causal curve from `γ t₀`. -/
theorem isFutureInextendibleLipCausalFrom_add_of_isInextendible
    {τ_or : TimeOrientation g} {γ : ℝ → X} (hγ : IsInextendibleFutureCausalCurve τ_or γ)
    (t₀ : ℝ) :
    IsFutureInextendibleLipCausalFrom τ_or (γ t₀) (fun s ↦ γ (t₀ + s)) :=
  isFutureInextendibleLipCausalFrom_add_of_isInextendibleLip
    hγ.isInextendibleLipFutureCausalCurve t₀

/-- **Piecewise-smooth vs locally Lipschitz comparison (future domain of dependence).**
Every point of `futureCauchyDev τ_or S` has the property that every inextendible piecewise-smooth
future-pointing causal curve through `p` meets `S` at or before `p`. -/
theorem mem_futureCauchyDev_meets_inextendibleFutureCausalCurve {τ_or : TimeOrientation g}
    {S : Set X} {p : X} (hp : p ∈ futureCauchyDev τ_or S) {γ : ℝ → X}
    (hγ : IsInextendibleFutureCausalCurve τ_or γ) {t₀ : ℝ} (ht₀ : γ t₀ = p) :
    ∃ t ≤ t₀, γ t ∈ S := by
  obtain ⟨s, hs, hsS⟩ := hp _ (ht₀ ▸ isPastInextendibleLipCausalFrom_sub_of_isInextendible hγ t₀)
  exact ⟨t₀ - s, by linarith, hsS⟩

/-- **Piecewise-smooth vs locally Lipschitz comparison (past domain of dependence).**
Every point of `pastCauchyDev τ_or S` has the property that every inextendible piecewise-smooth
future-pointing causal curve through `p` meets `S` at or after `p`. -/
theorem mem_pastCauchyDev_meets_inextendibleFutureCausalCurve {τ_or : TimeOrientation g}
    {S : Set X} {p : X} (hp : p ∈ pastCauchyDev τ_or S) {γ : ℝ → X}
    (hγ : IsInextendibleFutureCausalCurve τ_or γ) {t₀ : ℝ} (ht₀ : γ t₀ = p) :
    ∃ t ≥ t₀, γ t ∈ S := by
  obtain ⟨s, hs, hsS⟩ := hp _ (ht₀ ▸ isFutureInextendibleLipCausalFrom_add_of_isInextendible hγ t₀)
  exact ⟨t₀ + s, by linarith, hsS⟩

/-- **Piecewise-smooth vs locally Lipschitz comparison (two-sided domain of dependence).**
Every point of `cauchyDev τ_or S` has the property that every inextendible piecewise-smooth
future-pointing causal curve through `p` meets `S` at some parameter. -/
theorem mem_cauchyDev_meets_inextendibleFutureCausalCurve {τ_or : TimeOrientation g}
    {S : Set X} {p : X} (hp : p ∈ cauchyDev τ_or S) {γ : ℝ → X}
    (hγ : IsInextendibleFutureCausalCurve τ_or γ) {t₀ : ℝ} (ht₀ : γ t₀ = p) :
    ∃ t : ℝ, γ t ∈ S :=
  (mem_cauchyDev_iff_exists_inextendibleLip τ_or S p).mp hp γ
    hγ.isInextendibleLipFutureCausalCurve t₀ ht₀

/-- Set-inclusion form of the piecewise-smooth versus locally Lipschitz comparison for future
domains of dependence. -/
theorem futureCauchyDev_subset_piecewiseSmooth (τ_or : TimeOrientation g) (S : Set X) :
    futureCauchyDev τ_or S ⊆ {p : X | ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ_or γ →
      ∀ t₀ : ℝ, γ t₀ = p → ∃ t ≤ t₀, γ t ∈ S} :=
  fun _ hp _ hγ _ ht₀ ↦ mem_futureCauchyDev_meets_inextendibleFutureCausalCurve hp hγ ht₀

/-- Set-inclusion form of the piecewise-smooth versus locally Lipschitz comparison for past
domains of dependence. -/
theorem pastCauchyDev_subset_piecewiseSmooth (τ_or : TimeOrientation g) (S : Set X) :
    pastCauchyDev τ_or S ⊆ {p : X | ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ_or γ →
      ∀ t₀ : ℝ, γ t₀ = p → ∃ t ≥ t₀, γ t ∈ S} :=
  fun _ hp _ hγ _ ht₀ ↦ mem_pastCauchyDev_meets_inextendibleFutureCausalCurve hp hγ ht₀

/-- Set-inclusion form of the piecewise-smooth versus locally Lipschitz comparison for two-sided
domains of dependence. -/
theorem cauchyDev_subset_piecewiseSmooth (τ_or : TimeOrientation g) (S : Set X) :
    cauchyDev τ_or S ⊆ {p : X | ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ_or γ →
      ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, γ t ∈ S} :=
  fun _ hp _ hγ _ ht₀ ↦ mem_cauchyDev_meets_inextendibleFutureCausalCurve hp hγ ht₀

@[simp]
theorem futureCauchyDev_reverseTimeOrientation (τ_or : TimeOrientation g) (S : Set X) :
    futureCauchyDev (Lorentzian.reverseTimeOrientation τ_or) S = pastCauchyDev τ_or S := by
  ext p
  simp only [mem_futureCauchyDev_iff, mem_pastCauchyDev_iff,
    isPastInextendibleLipCausalFrom_iff_reverseTimeOrientation,
    Lorentzian.reverseTimeOrientation_involutive]

@[simp]
theorem pastCauchyDev_reverseTimeOrientation (τ_or : TimeOrientation g) (S : Set X) :
    pastCauchyDev (Lorentzian.reverseTimeOrientation τ_or) S = futureCauchyDev τ_or S := by
  have h := futureCauchyDev_reverseTimeOrientation (Lorentzian.reverseTimeOrientation τ_or) S
  rw [Lorentzian.reverseTimeOrientation_involutive] at h
  exact h.symm

@[simp]
theorem cauchyDev_reverseTimeOrientation (τ_or : TimeOrientation g) (S : Set X) :
    cauchyDev (Lorentzian.reverseTimeOrientation τ_or) S = cauchyDev τ_or S := by
  simp only [cauchyDev_def, futureCauchyDev_reverseTimeOrientation,
    pastCauchyDev_reverseTimeOrientation, union_comm]

@[simp]
theorem futureCauchyHorizon_reverseTimeOrientation (τ_or : TimeOrientation g) (S : Set X) :
    futureCauchyHorizon (Lorentzian.reverseTimeOrientation τ_or) S = pastCauchyHorizon τ_or S := by
  simp only [futureCauchyHorizon_def, pastCauchyHorizon_def,
    futureCauchyDev_reverseTimeOrientation, Lorentzian.chronoPastSet_reverse_eq_chronoFutureSet]

@[simp]
theorem pastCauchyHorizon_reverseTimeOrientation (τ_or : TimeOrientation g) (S : Set X) :
    pastCauchyHorizon (Lorentzian.reverseTimeOrientation τ_or) S = futureCauchyHorizon τ_or S := by
  simp only [pastCauchyHorizon_def, futureCauchyHorizon_def,
    pastCauchyDev_reverseTimeOrientation, Lorentzian.chronoFutureSet_reverse_eq_chronoPastSet]

theorem isFutureCauchy_reverseTimeOrientation_iff (τ_or : TimeOrientation g) (S : Set X) :
    IsFutureCauchy (Lorentzian.reverseTimeOrientation τ_or) S ↔ IsPastCauchy τ_or S := by
  simp only [isFutureCauchy_iff, isPastCauchy_iff, isAcausalHypersurface_iff,
    isAcausal_reverseTimeOrientation_iff, edgeSet_reverseTimeOrientation,
    futureCauchyHorizon_reverseTimeOrientation]

theorem isPastCauchy_reverseTimeOrientation_iff (τ_or : TimeOrientation g) (S : Set X) :
    IsPastCauchy (Lorentzian.reverseTimeOrientation τ_or) S ↔ IsFutureCauchy τ_or S := by
  have h := isFutureCauchy_reverseTimeOrientation_iff (Lorentzian.reverseTimeOrientation τ_or) S
  rw [Lorentzian.reverseTimeOrientation_involutive] at h
  exact h.symm

theorem isClosed_futureCauchyHorizon [FiniteDimensional ℝ E] [I.Boundaryless]
    (τ_or : TimeOrientation g) (S : Set X) : IsClosed (futureCauchyHorizon τ_or S) :=
  isClosed_closure.sdiff (isOpen_chronoPastSet τ_or _)

theorem isClosed_pastCauchyHorizon [FiniteDimensional ℝ E] [I.Boundaryless]
    (τ_or : TimeOrientation g) (S : Set X) : IsClosed (pastCauchyHorizon τ_or S) :=
  isClosed_closure.sdiff (isOpen_chronoFutureSet τ_or _)

/-- Concatenating a past-inextendible causal curve from `p` with the reverse of a future causal
curve `γ : [a, b] → X` from `p` to `y` produces a past-inextendible causal curve from `y`. -/
theorem isPastInextendible_concat_of_isLipFutureCausalCurveOn {τ_or : TimeOrientation g}
    {y p : X} {γ : ℝ → X} {a b : ℝ} (hγ : IsLipFutureCausalCurveOn τ_or γ a b)
    (ha : γ a = p) (hb : γ b = y) {η : ℝ → X} (hη : IsPastInextendibleLipCausalFrom τ_or p η) :
    IsPastInextendibleLipCausalFrom τ_or y
      (fun t ↦ if t ≤ b - a then γ (b - t) else η (t - (b - a))) := by
  let L : ℝ := b - a
  let δ : ℝ → X := fun t ↦ if t ≤ L then γ (b - t) else η (t - L)
  have hL : 0 < L := sub_pos.mpr hγ.lt
  have hseg1 : IsLipPastCausalCurveOn τ_or δ 0 L := by
    have hp := hγ.comp_sub_left b
    rw [sub_self] at hp
    exact hp.congr fun t ht ↦ by dsimp only [δ, L]; simp only [ht.2, ↓reduceIte]
  have hseg2 : ∀ {c d : ℝ}, L ≤ c → c < d → IsLipPastCausalCurveOn τ_or δ c d := by
    intro c d hc hcd
    have hp :=
      (hη.isLipPastCausalCurveOn (sub_nonneg.mpr hc) (sub_lt_sub_right hcd L)).comp_add_const
        (c := -L)
    rw [sub_neg_eq_add, sub_add_cancel, sub_neg_eq_add, sub_add_cancel] at hp
    refine hp.congr fun t ht ↦ ?_
    rcases (hc.trans ht.1).eq_or_lt with heq | hlt
    · rw [← heq]
      dsimp only [δ, L]
      simp only [le_rfl, ↓reduceIte, sub_sub_cancel, add_neg_cancel, hη.zero_eq, ha]
    · simp only [δ, hlt.not_ge, ↓reduceIte, sub_eq_add_neg]
  refine (isPastInextendibleLipCausalFrom_iff τ_or y δ).mpr ⟨by
      simp only [δ, L, (sub_pos.mpr hγ.lt).le, ↓reduceIte, sub_zero, hb],
    fun u v hu huv ↦ ?_, fun ⟨q, hq⟩ ↦ hη.not_tendsto ⟨q, ?_⟩⟩
  · rcases le_or_gt v L with hvL | hLv
    · exact hseg1.mono hu huv hvL
    · rcases le_or_gt L u with hLu | huL
      · exact hseg2 hLu huv
      · exact (hseg1.mono hu huL le_rfl).trans (hseg2 le_rfl hLv)
  · have hev : (fun s ↦ δ (s + L)) =ᶠ[atTop] η := eventually_atTop.mpr ⟨1, fun s hs ↦ by
      simp only [δ, show ¬ s + L ≤ L by linarith, ↓reduceIte, add_sub_cancel_right]⟩
    exact (hq.comp (tendsto_atTop_add_const_right atTop L tendsto_id)).congr' hev

/-- Concatenating a past-inextendible causal curve from `p` with a causal path `p ≤ y` produces
a past-inextendible causal curve from `y`. -/
theorem isPastInextendible_concat_of_lipCausalLe {τ_or : TimeOrientation g}
    {y p : X} (hpy : LipCausalLe τ_or p y) {η : ℝ → X}
    (hη : IsPastInextendibleLipCausalFrom τ_or p η) :
    ∃ (L : ℝ) (δ : ℝ → X), 0 ≤ L ∧ IsPastInextendibleLipCausalFrom τ_or y δ ∧
      (∀ t ∈ Icc 0 L, LipCausalLe τ_or p (δ t) ∧ LipCausalLe τ_or (δ t) y) ∧
      (∀ t ≥ L, δ t = η (t - L)) := by
  rcases (lipCausalLe_iff τ_or p y).mp hpy with rfl | ⟨γ, a, b, hγ, ha, hb⟩
  · refine ⟨0, η, le_rfl, hη, fun t ht ↦ ?_, fun t _ ↦ by simp⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0; rw [hη.zero_eq]; exact ⟨.refl _ _, .refl _ _⟩
  · refine ⟨b - a, fun t ↦ if t ≤ b - a then γ (b - t) else η (t - (b - a)),
      (sub_pos.mpr hγ.lt).le,
      isPastInextendible_concat_of_isLipFutureCausalCurveOn hγ ha hb hη, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩
    · simp only [ht.2, ↓reduceIte]
      have ha_le : a ≤ b - t := by linarith [ht.2]
      have hle_b : b - t ≤ b := by linarith [ht.1]
      refine ⟨ha_le.eq_or_lt.elim (fun h ↦ by rw [← h, ha]; exact .refl _ _) fun hlt ↦
          (lipCausalLe_iff _ _ _).mpr (Or.inr ⟨γ, a, b - t, hγ.mono le_rfl hlt hle_b, ha, rfl⟩),
        hle_b.eq_or_lt.elim (fun h ↦ by rw [h, hb]; exact .refl _ _) fun hlt ↦
          (lipCausalLe_iff _ _ _).mpr (Or.inr ⟨γ, b - t, b, hγ.mono ha_le hlt le_rfl, rfl, hb⟩)⟩
    · rcases ht.eq_or_lt with heq | hlt
      · rw [← heq]; simp [sub_self, sub_sub_cancel, hη.zero_eq, ha]
      · simp [hlt.not_ge]

/-- Concatenating a past-inextendible causal curve from `p` with the reverse of a piecewise-smooth
future-timelike curve `γ : [a, b] → X` from `p` to `y`. -/
theorem isPastInextendible_concat_of_isFutureTimelikeCurveOn {τ_or : TimeOrientation g}
    {y p : X} {γ : ℝ → X} {a b : ℝ} (hγ : Lorentzian.IsPiecewiseFutureTimelikeOn τ_or γ a b)
    (ha : γ a = p) (hb : γ b = y) {η : ℝ → X} (hη : IsPastInextendibleLipCausalFrom τ_or p η) :
    IsPastInextendibleLipCausalFrom τ_or y
        (fun t ↦ if t ≤ b - a then γ (b - t) else η (t - (b - a))) ∧
      ∀ t ∈ Ico 0 (b - a),
        Lorentzian.ChronoLt τ_or p (if t ≤ b - a then γ (b - t) else η (t - (b - a))) := by
  refine ⟨isPastInextendible_concat_of_isLipFutureCausalCurveOn
      hγ.isLipFutureCausalCurveOn ha hb hη, fun t ht ↦ ?_⟩
  simp only [ht.2.le, ↓reduceIte]
  exact (Lorentzian.chronoLt_iff _ _ _).mpr ⟨γ, a, b - t,
    hγ.mono le_rfl (by linarith [ht.2]) (by linarith [ht.1]), ha, rfl⟩

theorem disjoint_chronoFutureSet_chronoPastSet_of_isAcausal {τ_or : TimeOrientation g}
    {S : Set X} (hS : IsAcausal τ_or S) :
    Disjoint (Lorentzian.chronoFutureSet τ_or S) (Lorentzian.chronoPastSet τ_or S) :=
  disjoint_left.mpr fun z hzf hzp ↦ by
    obtain ⟨s₁, hs₁, h1⟩ := (Lorentzian.mem_chronoFutureSet_iff τ_or S z).mp hzf
    obtain ⟨s₂, hs₂, h2⟩ := (Lorentzian.mem_chronoPastSet_iff τ_or S z).mp hzp
    obtain ⟨γ, a, b, hγ, ha, hb⟩ := (Lorentzian.chronoLt_iff _ _ _).mp (h1.trans h2)
    exact (isAcausal_iff _ _).mp hS γ a b hγ.isLipFutureCausalCurveOn (ha ▸ hs₁) (hb ▸ hs₂)

theorem disjoint_self_chronoPastSet_of_isAcausal {τ_or : TimeOrientation g} {S : Set X}
    (hS : IsAcausal τ_or S) : Disjoint S (Lorentzian.chronoPastSet τ_or S) :=
  disjoint_left.mpr fun p hp hp_past ↦ by
    obtain ⟨q, hq, hpq⟩ := (Lorentzian.mem_chronoPastSet_iff τ_or S p).mp hp_past
    obtain ⟨γ, a, b, hγ, ha, hb⟩ := (Lorentzian.chronoLt_iff _ _ _).mp hpq
    exact (isAcausal_iff _ _).mp hS γ a b hγ.isLipFutureCausalCurveOn (ha ▸ hp) (hb ▸ hq)

theorem disjoint_self_chronoFutureSet_of_isAcausal {τ_or : TimeOrientation g} {S : Set X}
    (hS : IsAcausal τ_or S) : Disjoint S (Lorentzian.chronoFutureSet τ_or S) :=
  disjoint_left.mpr fun p hp hp_fut ↦ by
    obtain ⟨q, hq, hqp⟩ := (Lorentzian.mem_chronoFutureSet_iff τ_or S p).mp hp_fut
    obtain ⟨γ, a, b, hγ, ha, hb⟩ := (Lorentzian.chronoLt_iff _ _ _).mp hqp
    exact (isAcausal_iff _ _).mp hS γ a b hγ.isLipFutureCausalCurveOn (ha ▸ hq) (hb ▸ hp)

end DefsAndBasic

/-! ### 2. Flow Reversal and Closure Properties of Domains of Dependence -/

section FlowAndClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X]
  {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

omit [SecondCountableTopology X] in
/-- Reversing the time orientation negates the time parameter of `timelikeFlow`. -/
theorem timelikeFlow_reverseTimeOrientation (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (t : ℝ) (x : X) :
    timelikeFlow (Lorentzian.reverseTimeOrientation τ_or) g_R t x =
      timelikeFlow τ_or g_R (-t) x := by
  let V₁ : (y : X) → TangentSpace I y := fun y ↦
    (-(Real.sqrt (g_R.inner y (τ_or.timeField y) (τ_or.timeField y)))⁻¹) • τ_or.timeField y
  let V₂ : (y : X) → TangentSpace I y := fun y ↦
    (-(Real.sqrt (g_R.inner y ((Lorentzian.reverseTimeOrientation τ_or).timeField y)
      ((Lorentzian.reverseTimeOrientation τ_or).timeField y)))⁻¹) •
      (Lorentzian.reverseTimeOrientation τ_or).timeField y
  have hrev (y : X) : (Lorentzian.reverseTimeOrientation τ_or).timeField y = -τ_or.timeField y :=
    Lorentzian.reverseTimeOrientation_apply τ_or y
  have hV₂_eq : ∀ y, V₂ y = -V₁ y := fun y ↦ by
    simp only [V₁, V₂, hrev, map_neg, neg_apply, neg_neg, smul_neg]
  have hV₁_sm : ContMDiff I I.tangent ∞ (fun y : X ↦ TotalSpace.mk' E y (V₁ y)) := by
    have hsq : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : X ↦ g_R.inner y (τ_or y) (τ_or y)) :=
      fun y ↦ (contMDiffAt_totalSpace_iff.mp
        ((g_R.contMDiff.clm_bundle_apply₂ τ_or.contMDiff τ_or.contMDiff) y)).2
    have hpos : ∀ y : X, 0 < g_R.inner y (τ_or y) (τ_or y) :=
      fun y ↦ g_R.pos y _ (τ_or.apply_ne_zero y)
    have hnorm : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun y : X ↦ Real.sqrt (g_R.inner y (τ_or y) (τ_or y))) :=
      fun y ↦ (Real.contDiffAt_sqrt (hpos y).ne').contMDiffAt.comp y (hsq y)
    exact (hnorm.inv₀ fun y ↦ (Real.sqrt_pos.mpr (hpos y)).ne').neg.smul_section τ_or.contMDiff
  have hV₂_sm : ContMDiff I I.tangent ∞ (fun y : X ↦ TotalSpace.mk' E y (V₂ y)) := by
    have hsq : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun y : X ↦ g_R.inner y ((Lorentzian.reverseTimeOrientation τ_or) y)
          ((Lorentzian.reverseTimeOrientation τ_or) y)) :=
      fun y ↦ (contMDiffAt_totalSpace_iff.mp ((g_R.contMDiff.clm_bundle_apply₂
        (Lorentzian.reverseTimeOrientation τ_or).contMDiff
        (Lorentzian.reverseTimeOrientation τ_or).contMDiff) y)).2
    have hpos : ∀ y : X, 0 < g_R.inner y ((Lorentzian.reverseTimeOrientation τ_or) y)
        ((Lorentzian.reverseTimeOrientation τ_or) y) :=
      fun y ↦ g_R.pos y _ ((Lorentzian.reverseTimeOrientation τ_or).apply_ne_zero y)
    have hnorm : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun y : X ↦ Real.sqrt (g_R.inner y ((Lorentzian.reverseTimeOrientation τ_or) y)
          ((Lorentzian.reverseTimeOrientation τ_or) y))) :=
      fun y ↦ (Real.contDiffAt_sqrt (hpos y).ne').contMDiffAt.comp y (hsq y)
    exact (hnorm.inv₀ fun y ↦ (Real.sqrt_pos.mpr (hpos y)).ne').neg.smul_section
      (Lorentzian.reverseTimeOrientation τ_or).contMDiff
  have hJ : maximalIntegralCurveInterval V₁ x = univ := by
    by_contra hne
    obtain ⟨s, hs⟩ := ne_univ_iff_exists_notMem _ |>.mp hne
    have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval V₁ x :=
      zero_mem_maximalIntegralCurveInterval (hV₁_sm.of_le (by simp)).contMDiffAt
    rcases lt_or_gt_of_ne (fun h0s : s = 0 ↦ hs (h0s.symm ▸ h0)) with hs_neg | hs_pos
    · have hconst : Tendsto (fun r ↦ timelikeFlow τ_or g_R (-r) x) atTop (𝓝 x) :=
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨-s, fun r hr ↦ by
          have hnot : -r ∉ maximalIntegralCurveInterval V₁ x := fun hm ↦ hs <|
            ordConnected_maximalIntegralCurveInterval.out hm h0 ⟨by linarith, hs_neg.le⟩
          dsimp only; rw [timelikeFlow_def]
          exact (maximalIntegralCurve_eq_of_not_mem hnot).symm⟩)
      exact not_exists_tendsto_timelikeFlow_neg_atTop τ_or g_R hcomp x ⟨x, hconst⟩
    · have hconst : Tendsto (fun r ↦ timelikeFlow τ_or g_R r x) atTop (𝓝 x) :=
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨s, fun r hr ↦ by
          have hnot : r ∉ maximalIntegralCurveInterval V₁ x := fun hm ↦ hs <|
            ordConnected_maximalIntegralCurveInterval.out h0 hm ⟨hs_pos.le, hr⟩
          dsimp only; rw [timelikeFlow_def]
          exact (maximalIntegralCurve_eq_of_not_mem hnot).symm⟩)
      exact not_exists_tendsto_timelikeFlow_atTop τ_or g_R hcomp x ⟨x, hconst⟩
  have hm₁ : IsMIntegralCurve (fun r ↦ timelikeFlow τ_or g_R r x) V₁ := by
    have hmc := isMIntegralCurve_maximalIntegralCurve_of_eq_univ (hV₁_sm.of_le (by simp)) hJ
    have hdef : (fun r ↦ timelikeFlow τ_or g_R r x) = maximalIntegralCurve V₁ x :=
      funext fun s ↦ timelikeFlow_def τ_or g_R s x
    rw [hdef]; exact hmc
  have hm₂ : IsMIntegralCurve (fun r ↦ timelikeFlow τ_or g_R (-r) x) V₂ := fun r ↦ by
    rw [hV₂_eq]
    have hc := (hm₁ (-r)).comp r (hasDerivAt_neg r).hasFDerivAt.hasMFDerivAt
    refine hc.congr_mfderiv (ContinuousLinearMap.ext fun (v : ℝ) ↦ ?_)
    change (v • (-1 : ℝ)) • V₁ (timelikeFlow τ_or g_R (-r) x) =
      v • (-V₁ (timelikeFlow τ_or g_R (-r) x))
    simp [smul_neg]
  rw [timelikeFlow_def]
  have heq := hm₂.maximalIntegralCurve_eq (hV₂_sm.of_le (by simp)) t
  dsimp only [V₂] at heq
  simpa only [neg_zero, timelikeFlow_zero] using heq

omit [SecondCountableTopology X] in
/-- Every past-directed `timelikeFlow` trajectory is past-inextendible. -/
theorem isPastInextendible_timelikeFlow (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (x : X) :
    IsPastInextendibleLipCausalFrom τ_or x (fun t ↦ timelikeFlow τ_or g_R t x) := by
  rw [isPastInextendibleLipCausalFrom_iff]
  refine ⟨timelikeFlow_zero _ _ _, fun a b _ hab ↦ ?_,
    not_exists_tendsto_timelikeFlow_atTop τ_or g_R hcomp x⟩
  have h1 := (Lorentzian.IsFutureTimelikeCurve.isPiecewiseFutureTimelikeOn
    (isFutureTimelikeCurve_timelikeFlow_neg τ_or g_R hcomp x)
    (neg_lt_neg hab)).isLipFutureCausalCurveOn
  have h2 := h1.comp_sub_left 0
  rw [sub_neg_eq_add, zero_add, sub_neg_eq_add, zero_add] at h2
  exact h2.congr fun t _ ↦ by dsimp only; rw [zero_sub, neg_neg]

omit [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X] in
/-- The chronological past of `closure (D⁺(S))` coincides with `I⁻(D⁺(S))`. -/
@[simp]
theorem chronoPastSet_closure_futureCauchyDev (τ_or : TimeOrientation g) (S : Set X) :
    Lorentzian.chronoPastSet τ_or (closure (futureCauchyDev τ_or S)) =
      Lorentzian.chronoPastSet τ_or (futureCauchyDev τ_or S) := by
  refine Subset.antisymm (fun q hq ↦ ?_) (Lorentzian.chronoPastSet_mono τ_or subset_closure)
  obtain ⟨x, hx_cl, hqx⟩ := (Lorentzian.mem_chronoPastSet_iff τ_or _ q).mp hq
  have hmem : x ∈ Lorentzian.chronoFuture τ_or q :=
    (Lorentzian.mem_chronoFuture_iff τ_or q x).mpr hqx
  obtain ⟨y, hqy, hy_dev⟩ := _root_.mem_closure_iff.mp hx_cl (Lorentzian.chronoFuture τ_or q)
    (isOpen_chronoFuture τ_or q) hmem
  exact (Lorentzian.mem_chronoPastSet_iff τ_or _ q).mpr
    ⟨y, hy_dev, (Lorentzian.mem_chronoFuture_iff τ_or q y).mp hqy⟩

/-- For any acausal subset `S`, `closure (D⁺(S)) ∩ closure (I⁻(S)) ⊆ closure S`. -/
theorem closure_futureCauchyDev_inter_closure_chronoPastSet_subset {τ_or : TimeOrientation g}
    {S : Set X} (hS : IsAcausal τ_or S) :
    closure (futureCauchyDev τ_or S) ∩ closure (Lorentzian.chronoPastSet τ_or S) ⊆ closure S := by
  intro q ⟨hq_dev, hq_past⟩
  have hdisj_fp :
      Disjoint (Lorentzian.chronoFutureSet τ_or S) (closure (Lorentzian.chronoPastSet τ_or S)) :=
    (disjoint_chronoFutureSet_chronoPastSet_of_isAcausal hS).closure_right
      (Lorentzian.isOpen_chronoFutureSet τ_or S)
  have hq_not_fut : q ∉ Lorentzian.chronoFutureSet τ_or S := hdisj_fp.notMem_of_mem_right hq_past
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  rw [_root_.mem_closure_iff]
  intro U hU hqU
  have hcont_flow : Continuous (fun s : ℝ ↦ timelikeFlow τ_or g_R s q) :=
    (contMDiff_timelikeFlow_left τ_or g_R hcomp q).continuous
  have hU' : U ∈ 𝓝 (timelikeFlow τ_or g_R 0 q) := by
    simpa only [timelikeFlow_zero] using hU.mem_nhds hqU
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhds_iff.mp (hcont_flow.continuousAt.preimage_mem_nhds hU')
  set d : ℝ := δ / 2
  have hd_eq : d = δ / 2 := rfl
  have hd_pos : 0 < d := half_pos hδ_pos
  have hmaps : MapsTo (fun s ↦ timelikeFlow τ_or g_R s q) (Icc 0 d) U := fun s hs ↦
    hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2, hd_eq])
  set p : X := timelikeFlow τ_or g_R d q
  have hqp : q ∈ chronoFutureIn τ_or U p :=
    (mem_chronoFutureIn_iff τ_or U p q).mpr <| by
      simpa only [timelikeFlow_zero] using
        chronoLtIn_timelikeFlow_of_mapsTo τ_or g_R hcomp hd_pos hmaps
  obtain ⟨y, hy_fut, hy_dev⟩ := _root_.mem_closure_iff.mp hq_dev (chronoFutureIn τ_or U p)
    (isOpen_chronoFutureIn τ_or hU p) hqp
  obtain ⟨γ, a, b, hγ, ha, hb⟩ :=
    (chronoLtIn_iff τ_or U p y).mp ((mem_chronoFutureIn_iff τ_or U p y).mp hy_fut)
  let ηp : ℝ → X := fun s ↦ timelikeFlow τ_or g_R (d + s) q
  have hηp : IsPastInextendibleLipCausalFrom τ_or p ηp := by
    simpa only [ηp, p] using (isPastInextendible_timelikeFlow τ_or g_R hcomp q).shift hd_pos.le
  let δc : ℝ → X := fun t ↦ if t ≤ b - a then γ (b - t) else ηp (t - (b - a))
  obtain ⟨hδc_inext, -⟩ := isPastInextendible_concat_of_isFutureTimelikeCurveOn
    hγ.isFutureTimelikeCurveOn ha hb hηp
  obtain ⟨s, hs_nn, hs_S⟩ := hy_dev δc hδc_inext
  rcases le_or_gt s (b - a) with hs_le | hs_gt
  · refine ⟨δc s, ?_, hs_S⟩
    simp only [δc, hs_le, ↓reduceIte]
    exact hγ.mapsTo ⟨by linarith [hs_le], by linarith [hs_nn]⟩
  · have hflow_eq : δc s = timelikeFlow τ_or g_R (d + (s - (b - a))) q := by
      simp only [δc, hs_gt.not_ge, ↓reduceIte, ηp]
    have hlt : Lorentzian.ChronoLt τ_or (δc s) q := by
      rw [hflow_eq]
      simpa only [timelikeFlow_zero] using
        chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (by linarith : 0 < d + (s - (b - a))) q
    exact (hq_not_fut ((Lorentzian.mem_chronoFutureSet_iff τ_or S q).mpr ⟨δc s, hs_S, hlt⟩)).elim

/-- Any acausal subset with empty future Cauchy horizon is closed. -/
theorem isClosed_of_futureCauchyHorizon_eq_empty {τ_or : TimeOrientation g} {S : Set X}
    (hS : IsAcausal τ_or S) (hH : futureCauchyHorizon τ_or S = ∅) : IsClosed S := by
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  rw [← closure_subset_iff_isClosed]
  intro p hp_cl
  have h_not_past : ∀ s ∈ S, ¬ Lorentzian.ChronoLt τ_or p s := fun s hs hps ↦ by
    obtain ⟨s', hs'_past, hs'_S⟩ := _root_.mem_closure_iff.mp hp_cl (Lorentzian.chronoPast τ_or s)
      (Lorentzian.isOpen_chronoPast_of_boundaryless τ_or s)
      ((Lorentzian.mem_chronoPast_iff τ_or s p).mpr hps)
    obtain ⟨γ, a, b, hγ, ha, hb⟩ :=
      (Lorentzian.chronoLt_iff _ _ _).mp ((Lorentzian.mem_chronoPast_iff _ _ _).mp hs'_past)
    exact (isAcausal_iff _ _).mp hS γ a b hγ.isLipFutureCausalCurveOn (ha ▸ hs'_S) (hb ▸ hs)
  have h_not_fut : ∀ s ∈ S, ¬ Lorentzian.ChronoLt τ_or s p := fun s hs hsp ↦ by
    obtain ⟨s', hs'_fut, hs'_S⟩ := _root_.mem_closure_iff.mp hp_cl (Lorentzian.chronoFuture τ_or s)
      (Lorentzian.isOpen_chronoFuture_of_boundaryless τ_or s)
      ((Lorentzian.mem_chronoFuture_iff τ_or s p).mpr hsp)
    obtain ⟨γ, a, b, hγ, ha, hb⟩ :=
      (Lorentzian.chronoLt_iff _ _ _).mp ((Lorentzian.mem_chronoFuture_iff _ _ _).mp hs'_fut)
    exact (isAcausal_iff _ _).mp hS γ a b hγ.isLipFutureCausalCurveOn (ha ▸ hs) (hb ▸ hs'_S)
  have hp_dev_cl : p ∈ closure (futureCauchyDev τ_or S) :=
    closure_mono (subset_futureCauchyDev τ_or S) hp_cl
  have hp_I : p ∈ Lorentzian.chronoPastSet τ_or (futureCauchyDev τ_or S) := by
    by_contra hnot
    have hmem : p ∈ futureCauchyHorizon τ_or S := ⟨hp_dev_cl, hnot⟩
    rw [hH] at hmem; exact hmem
  obtain ⟨y, hy_dev, hpy⟩ := (Lorentzian.mem_chronoPastSet_iff τ_or _ p).mp hp_I
  obtain ⟨γ, a, b, hγ, ha, hb⟩ := (Lorentzian.chronoLt_iff _ _ _).mp hpy
  let δc : ℝ → X :=
    fun t ↦ if t ≤ b - a then γ (b - t) else timelikeFlow τ_or g_R (t - (b - a)) p
  obtain ⟨hδc_inext, hδc_lt⟩ := isPastInextendible_concat_of_isFutureTimelikeCurveOn
    hγ ha hb (isPastInextendible_timelikeFlow τ_or g_R hcomp p)
  obtain ⟨s, hs_nn, hs_S⟩ := hy_dev δc hδc_inext
  rcases lt_trichotomy s (b - a) with hlt | heq | hgt
  · exact (h_not_past (δc s) hs_S (hδc_lt s ⟨hs_nn, hlt⟩)).elim
  · have hp_eq : δc s = p := by
      rw [heq]; simp only [δc, le_rfl, ↓reduceIte, sub_sub_cancel, ha]
    rwa [← hp_eq]
  · have hflow_eq : δc s = timelikeFlow τ_or g_R (s - (b - a)) p := by
      simp only [δc, hgt.not_ge, ↓reduceIte]
    have hlt_p : Lorentzian.ChronoLt τ_or (δc s) p := by
      rw [hflow_eq]
      simpa only [timelikeFlow_zero] using
        chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (sub_pos.mpr hgt) p
    exact (h_not_fut (δc s) hs_S hlt_p).elim

/-- Every future Cauchy hypersurface is closed and edgeless acausal. -/
theorem isEdgelessAcausal_of_isFutureCauchy {τ_or : TimeOrientation g} {S : Set X}
    (hS : IsFutureCauchy τ_or S) : IsEdgelessAcausal τ_or S :=
  (isAcausalHypersurface_iff_isEdgelessAcausal_of_isClosed
    (isClosed_of_futureCauchyHorizon_eq_empty
      hS.isAcausalHypersurface.isAcausal hS.futureCauchyHorizon_eq_empty)).mp
      hS.isAcausalHypersurface

/-- Along any past-inextendible timelike flow starting at a point `q ∈ closure (D⁺(S))` for a
closed acausal subset `S`, the trajectory meets `S` at a nonnegative time (strictly positive if
`q ∉ S`). -/
theorem exists_timelikeFlow_mem_of_mem_closure_futureCauchyDev {τ_or : TimeOrientation g}
    {S : Set X} (hS_cl : IsClosed S) (hS_ac : IsAcausal τ_or S)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    {q : X} (hq : q ∈ closure (futureCauchyDev τ_or S)) :
    ∃ t ≥ 0, timelikeFlow τ_or g_R t q ∈ S := by
  by_cases hqS : q ∈ S
  · exact ⟨0, le_rfl, by simpa only [timelikeFlow_zero] using hqS⟩
  by_contra hnone
  push Not at hnone
  have hcl_past : q ∈ closure (Lorentzian.chronoPastSet τ_or S) := by
    refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
    have hcont : Continuous (fun t : ℝ ↦ timelikeFlow τ_or g_R t q) :=
      (contMDiff_timelikeFlow_left τ_or g_R hcomp q).continuous
    have hU' : U ∈ 𝓝 (timelikeFlow τ_or g_R 0 q) := by
      simpa only [timelikeFlow_zero] using hU
    obtain ⟨t₁, ht₁_pos, ht₁_U⟩ :=
      Metric.mem_nhds_iff.mp (hcont.continuousAt.preimage_mem_nhds hU')
    set t : ℝ := t₁ / 2
    have ht_pos : 0 < t := half_pos ht₁_pos
    have ht_mem : timelikeFlow τ_or g_R t q ∈ U := ht₁_U <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact half_lt_self ht₁_pos
    refine ⟨timelikeFlow τ_or g_R t q, ht_mem, ?_⟩
    have hlt_q : Lorentzian.ChronoLt τ_or (timelikeFlow τ_or g_R t q) q := by
      simpa only [timelikeFlow_zero] using chronoLt_timelikeFlow_of_lt τ_or g_R hcomp ht_pos q
    obtain ⟨y, hy_fut, hy_dev⟩ := _root_.mem_closure_iff.mp hq
      (Lorentzian.chronoFuture τ_or (timelikeFlow τ_or g_R t q))
      (Lorentzian.isOpen_chronoFuture_of_boundaryless τ_or _)
      ((Lorentzian.mem_chronoFuture_iff τ_or _ q).mpr hlt_q)
    obtain ⟨γ, a, b, hγ, ha, hb⟩ :=
      (Lorentzian.chronoLt_iff _ _ _).mp ((Lorentzian.mem_chronoFuture_iff _ _ _).mp hy_fut)
    let ηt : ℝ → X := fun s ↦ timelikeFlow τ_or g_R (t + s) q
    have hηt : IsPastInextendibleLipCausalFrom τ_or (timelikeFlow τ_or g_R t q) ηt := by
      simpa only [ηt] using (isPastInextendible_timelikeFlow τ_or g_R hcomp q).shift ht_pos.le
    let δc : ℝ → X := fun s ↦ if s ≤ b - a then γ (b - s) else ηt (s - (b - a))
    obtain ⟨hδc_inext, hδc_lt⟩ := isPastInextendible_concat_of_isFutureTimelikeCurveOn
      hγ ha hb hηt
    obtain ⟨s, hs_nn, hs_S⟩ := hy_dev δc hδc_inext
    rcases lt_or_ge s (b - a) with hlt | hge
    · exact (Lorentzian.mem_chronoPastSet_iff τ_or S _).mpr
        ⟨δc s, hs_S, hδc_lt s ⟨hs_nn, hlt⟩⟩
    · have hflow_eq : δc s = timelikeFlow τ_or g_R (t + (s - (b - a))) q := by
        rcases hge.eq_or_lt with heq | hgt
        · rw [← heq]
          simp only [δc, le_rfl, ↓reduceIte, sub_self, sub_sub_cancel, add_zero, ha]
        · simp only [δc, hgt.not_ge, ↓reduceIte, ηt]
      exact (hnone (t + (s - (b - a))) (by linarith) (hflow_eq ▸ hs_S)).elim
  have hq_cl_S : q ∈ closure S :=
    closure_futureCauchyDev_inter_closure_chronoPastSet_subset hS_ac ⟨hq, hcl_past⟩
  exact hqS (hS_cl.closure_eq ▸ hq_cl_S)

/-- If `p ∈ D⁺(S)`, `q ≤ p`, and `q ∉ I⁻(S)` for an acausal hypersurface `S`, then `q ∈ D⁺(S)`. -/
theorem mem_futureCauchyDev_of_lipCausalLe_not_mem_chronoPastSet (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS : IsAcausalHypersurface τ_or S) {p q : X}
    (hp : p ∈ futureCauchyDev τ_or S) (hqp : LipCausalLe τ_or q p)
    (hq_not : q ∉ Lorentzian.chronoPastSet τ_or S) : q ∈ futureCauchyDev τ_or S := by
  intro η hη
  obtain ⟨L, δ, hL_nn, hδ_inext, hδ_bet, hδ_tail⟩ := isPastInextendible_concat_of_lipCausalLe hqp hη
  obtain ⟨s, hs_nn, hs_S⟩ := hp δ hδ_inext
  rcases le_or_gt L s with hLs | hsL
  · exact ⟨s - L, sub_nonneg.mpr hLs, hδ_tail s hLs ▸ hs_S⟩
  · have hq_le : LipCausalLe τ_or q (δ s) := (hδ_bet s ⟨hs_nn, hsL.le⟩).1
    by_cases hqS : q ∈ S
    · exact ⟨0, le_rfl, hη.zero_eq ▸ hqS⟩
    · have hmem : q ∈ lipCausalPastSet τ_or S \ S :=
        ⟨(mem_lipCausalPastSet_iff τ_or S q).mpr ⟨δ s, hs_S, hq_le⟩, hqS⟩
      exact (hq_not (lipCausalPastSet_diff_subset_chronoPastSet hg hS hmem)).elim

end FlowAndClosure

/-! ### 3. Diagonal Sequence Extraction for Unit-Speed Past-Causal Curves -/

section SequenceLimits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X]
  {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

private lemma lipschitzOnWith_one_union_Icc {Y : Type*} [PseudoMetricSpace Y]
    {f : ℝ → Y} {s₁ s₂ : Set ℝ} {b : ℝ} (hb₁ : b ∈ s₁) (hb₂ : b ∈ s₂)
    (hs₁ : ∀ x ∈ s₁, x ≤ b) (hs₂ : ∀ y ∈ s₂, b ≤ y)
    (h₁ : LipschitzOnWith 1 f s₁) (h₂ : LipschitzOnWith 1 f s₂) :
    LipschitzOnWith 1 f (s₁ ∪ s₂) := by
  have hcross : ∀ {u v : ℝ}, u ∈ s₁ → v ∈ s₂ → edist (f u) (f v) ≤ 1 * edist u v :=
    fun {u v} hu hv ↦ by
      have htri := (edist_triangle (f u) (f b) (f v)).trans (add_le_add (h₁ hu hb₁) (h₂ hb₂ hv))
      simp only [ENNReal.coe_one, one_mul, edist_dist] at htri ⊢
      rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg] at htri
      refine htri.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (hs₁ u hu)), abs_of_nonpos (sub_nonpos.mpr (hs₂ v hv)),
        abs_of_nonpos (sub_nonpos.mpr ((hs₁ u hu).trans (hs₂ v hv)))]
      ring
  rintro x (hx | hx) y (hy | hy)
  · exact h₁ hx hy
  · exact hcross hx hy
  · rw [edist_comm (f x) (f y), edist_comm x y]; exact hcross hy hx
  · exact h₂ hx hy

omit [I.Boundaryless] [SecondCountableTopology X] in
private lemma norm_curveVelocity_le_one_of_lip
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ_w : ℝ → WithMetric g_R} {a b t : ℝ}
    (hlip :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 γ_w (Icc a b))
    (ht : t ∈ Ioo a b) (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t) :
    ‖curveVelocity I γ_w t‖ ≤ 1 := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hev := TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le (I := I) (γ_w t) hr
    (F := TangentSpace I (γ_w t))
  have hcomp : Tendsto (fun h : ℝ ↦ γ_w (t + h)) (𝓝[>] (0 : ℝ)) (𝓝 (γ_w t)) :=
    (hmd.continuousAt.tendsto.comp ((continuous_const_add t).tendsto' 0 t (add_zero t))).mono_left
      nhdsWithin_le_nhds
  have hmem : ∀ᶠ h : ℝ in 𝓝[>] 0, t + h ∈ Icc a b := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
    exact ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
  have hchart := hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hmd)
  let L : E →L[ℝ] TangentSpace I (γ_w t) :=
    (LinearMap.id : E →ₗ[ℝ] TangentSpace I (γ_w t)).toContinuousLinearMap
  have hslope : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • L (extChartAt I (γ_w t) (γ_w (t + h)) -
      extChartAt I (γ_w t) (γ_w t))‖) (𝓝[>] 0) (𝓝 ‖curveVelocity I γ_w t‖) := by
    have htr : Tendsto (fun h : ℝ ↦ slope (extChartAt I (γ_w t) ∘ γ_w) t (t + h))
        (𝓝[>] 0) (𝓝 (curveVelocity I γ_w t)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hchart).comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const_add t).tendsto' 0 t (add_zero t) |>.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
      simp only [mem_compl_iff, mem_singleton_iff]; linarith
    have htr_L := (L.continuous.continuousAt.tendsto.comp htr).norm
    change Tendsto (fun h : ℝ ↦ ‖L (slope (extChartAt I (γ_w t) ∘ γ_w) t (t + h))‖)
      (𝓝[>] 0) (𝓝 ‖curveVelocity I γ_w t‖) at htr_L
    simpa only [Function.comp_apply, slope_def_module, add_sub_cancel_left, L.map_smul] using htr_L
  refine le_of_tendsto hslope ?_
  filter_upwards [hcomp.eventually hev, hmem, self_mem_nhdsWithin] with h hh hth (hpos : 0 < h)
  have hbound := hh (ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t)))
  have hdist : edist (γ_w t) (γ_w (t + h)) ≤ ENNReal.ofReal h :=
    (hlip ⟨ht.1.le, ht.2.le⟩ hth).trans_eq <| by
      rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, show t - (t + h) = -h by ring,
        abs_neg, abs_of_pos hpos]
  have hid_le : ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.norm_id_le
  have hle : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖ₑ ≤
      ENNReal.ofReal (r * h) := calc
    ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖ₑ
        ≤ ENNReal.ofReal r * ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ *
            edist (γ_w t) (γ_w (t + h)) := hbound
    _ ≤ ENNReal.ofReal r * 1 * ENNReal.ofReal h := by gcongr
    _ = ENNReal.ofReal (r * h) := by rw [mul_one, ENNReal.ofReal_mul hrpos.le]
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_pos hrpos hpos).le] at hle
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)).trans_eq (by field_simp [hpos.ne'])

omit [SecondCountableTopology X] in
private lemma ae_one_le_norm_curveVelocity_of_pathELength
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) {γ : ℝ → X} {a b : ℝ}
    (hlip :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc a b))
    (hlen : pathELength I (WithMetric.toWithMetric g_R ∘ γ) a b = ENNReal.ofReal (b - a)) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  set γ_w : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ γ
  have hloc := IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R hlip
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hnorm_mf : ∀ t, ‖mfderiv 𝓘(ℝ, ℝ) I γ_w t 1‖ = ‖curveVelocity I γ_w t‖ :=
    fun _ ↦ by simp only [curveVelocity_apply]; rfl
  have hf_le : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      ‖mfderiv 𝓘(ℝ, ℝ) I γ_w t 1‖ₑ ≤ (1 : ℝ≥0∞) := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
        hloc.ae_mdifferentiableAt_Icc, ae_restrict_mem measurableSet_Ioo] with t hmd ht
    have hmd_w : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t :=
      (WithMetric.hasMFDerivAt_toWithMetric (g := g_R) (γ t)).mdifferentiableAt.comp t hmd
    rw [← ofReal_norm, hnorm_mf]
    exact ENNReal.ofReal_le_one.mpr (norm_curveVelocity_le_one_of_lip g_R hlip ht hmd_w)
  have hint_eq : ∫⁻ t in Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) I γ_w t 1‖ₑ = ENNReal.ofReal (b - a) := by
    rwa [← pathELength_eq_lintegral_mfderiv_Ioo]
  have hint_one : ∫⁻ _ in Ioo a b, (1 : ℝ≥0∞) = ENNReal.ofReal (b - a) := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, one_mul]
  have hae_eq := ae_eq_of_ae_le_of_lintegral_le hf_le
    (by rw [hint_eq]; exact ENNReal.ofReal_ne_top) aemeasurable_const (by rw [hint_eq, hint_one])
  filter_upwards [hae_eq] with t ht
  rw [← ofReal_norm, hnorm_mf] at ht
  have h1 := ht.ge
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at h1

omit [I.Boundaryless] [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X] in
private lemma ae_one_le_norm_curveVelocity_congr
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ₁ γ₂ : ℝ → WithMetric g_R} {a b : ℝ}
    (heq : EqOn γ₁ γ₂ (Icc a b))
    (h : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ ‖curveVelocity I γ₂ t‖) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ ‖curveVelocity I γ₁ t‖ := by
  have hnorm : ∀ {x y : WithMetric g_R} (_ : x = y) {u : TangentSpace I x} {w : TangentSpace I y},
      HEq u w → ‖u‖ = ‖w‖ := by rintro _ _ rfl _ _ rfl; rfl
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm] at h ⊢
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht hoo
  have hev : γ₁ =ᶠ[𝓝 t] γ₂ := eventuallyEq_of_mem (Icc_mem_nhds hoo.1 hoo.2) heq
  rwa [hnorm (heq (Ioo_subset_Icc_self hoo)) (heq_of_eq hev.curveVelocity_eq)]

omit [SecondCountableTopology X] in
private lemma ae_one_le_norm_curveVelocity_shift_of_pathELength
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) {γ : ℝ → X} {c L : ℝ}
    (hlip :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc 0 L))
    (hlen : pathELength I (WithMetric.toWithMetric g_R ∘ γ) 0 L = ENNReal.ofReal L) :
    ∀ᵐ t ∂(volume.restrict (Icc c (c + L))),
      1 ≤ ‖curveVelocity I (fun s ↦ WithMetric.toWithMetric g_R (γ (s - c))) t‖ := by
  have h := ae_one_le_norm_curveVelocity_of_pathELength g_R hlip
    (by simpa only [sub_zero] using hlen)
  have hmp : MeasurePreserving (fun t : ℝ ↦ t - c) volume volume :=
    measurePreserving_sub_right volume c
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Icc).mp h)] with
    t ht hmem
  have hsub_mem : t - c ∈ Icc 0 L := ⟨sub_nonneg.mpr hmem.1.le, by linarith [hmem.2]⟩
  have hderiv : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id t).sub_const c
  by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) (t - c)
  · have heq := curveVelocity_comp hderiv hmd
    change curveVelocity I (fun s ↦ WithMetric.toWithMetric g_R (γ (s - c))) t =
      (1 : ℝ) • curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) (t - c) at heq
    rw [heq, one_smul]; exact ht hsub_mem
  · have hzero := ht hsub_mem
    rw [curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd] at hzero
    change 1 ≤ ‖(0 : TangentSpace I _)‖ at hzero; rw [norm_zero] at hzero; linarith

omit [SecondCountableTopology X] in
/-- Diagonal Arzelà--Ascoli and Lorentzian limit curve extraction for a sequence of `1`-Lipschitz
unit-speed past-causal curves whose starting points converge to `q`. -/
theorem exists_pastCausal_seq_limit_of_unitSpeed (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    (q : X) {β_seq : ℕ → ℝ → X} (h0 : Tendsto (fun k ↦ β_seq k 0) atTop (𝓝 q))
    (hpast : ∀ k (T : ℝ), 0 < T → IsLipPastCausalCurveOn τ_or (β_seq k) 0 T)
    (hlip : ∀ k,
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_seq k) (Ici 0))
    (hspeed : ∀ k (T : ℝ), 0 < T → ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq k) t‖) :
    ∃ (β : ℝ → X) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsPastInextendibleLipCausalFrom τ_or q β ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Ici 0) ∧
        ∀ T > 0, TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
          (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 T)) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have _ : ProperSpace (WithMetric g_R) := properSpace_of_completeSpace I
  let q_w : WithMetric g_R := WithMetric.toWithMetric g_R q
  have h0_w : Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β_seq k 0)) atTop (𝓝 q_w) :=
    (WithMetric.continuous_toWithMetric.tendsto q).comp h0
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp h0_w 1 one_pos
  let R₀ : ℝ := 1 + (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
    (fun k ↦ dist (WithMetric.toWithMetric g_R (β_seq k 0)) q_w)
  have hR₀_bd : ∀ k, dist (WithMetric.toWithMetric g_R (β_seq k 0)) q_w ≤ R₀ := fun k ↦ by
    by_cases hk : k < N₀ + 1
    · have hle := Finset.le_sup' (fun j ↦ dist (WithMetric.toWithMetric g_R (β_seq j 0)) q_w)
        (Finset.mem_range.mpr hk)
      dsimp only [R₀]; linarith
    · have hlt := hN₀ k (by omega)
      have hsup_nn : 0 ≤ (Finset.range (N₀ + 1)).sup'
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
          (fun j ↦ dist (WithMetric.toWithMetric g_R (β_seq j 0)) q_w) :=
        Finset.le_sup'_of_le _ (Finset.mem_range.mpr (Nat.succ_pos N₀)) dist_nonneg
      dsimp only [R₀]; linarith
  have hextract_m : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (u : ℝ → X) (ψ' : ℕ → ℕ), StrictMono ψ' ∧
        TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (ψ (ψ' k)))
          (WithMetric.toWithMetric g_R ∘ u) atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ψ _ ↦ by
    let K : Set X := WithMetric.ofWithMetric '' closedBall q_w (R₀ + ((m + 1 : ℕ) : ℝ))
    have hK : IsCompact K := (isCompact_closedBall _ _).image WithMetric.continuous_ofWithMetric
    have hmaps : ∀ k, MapsTo (β_seq (ψ k)) (Icc 0 ((m + 1 : ℕ) : ℝ)) K := fun k t ht ↦ by
      refine ⟨WithMetric.toWithMetric g_R (β_seq (ψ k) t), ?_, rfl⟩
      rw [mem_closedBall]
      have hd := hlip (ψ k) self_mem_Ici ht.1
      rw [Function.comp_apply, Function.comp_apply, edist_dist, edist_dist, ENNReal.coe_one,
        one_mul, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1,
        ENNReal.ofReal_le_ofReal_iff ht.1, dist_comm] at hd
      exact (dist_triangle _ (WithMetric.toWithMetric g_R (β_seq (ψ k) 0)) _).trans
        (add_le_add (hd.trans ht.2) (hR₀_bd (ψ k)) |>.trans_eq (add_comm _ _))
    obtain ⟨u, ψ', hψ', -, -, hunif⟩ :=
      exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith_withMetric g_R hK hmaps
        fun k ↦ (hlip (ψ k)).mono Icc_subset_Ici_self
    exact ⟨u, ψ', hψ', hunif⟩
  choose u_step ψ_step hψ_step hu_step using hextract_m
  let θ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun m ↦ Nat.rec
    ⟨ψ_step 0 id strictMono_id, hψ_step 0 id strictMono_id⟩
    (fun m θm ↦ ⟨θm.val ∘ ψ_step (m + 1) θm.val θm.property, θm.property.comp (hψ_step (m +
        1) θm.val θm.property)⟩) m
  have hθ_unif : ∀ m, ∃ u : ℝ → X,
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq ((θ m).val k))
        (WithMetric.toWithMetric g_R ∘ u) atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ↦ match m with
    | 0 => ⟨u_step 0 id strictMono_id, hu_step 0 id strictMono_id⟩
    | m + 1 => ⟨u_step (m + 1) (θ m).val (θ m).property, hu_step (m + 1) (θ m).val (θ m).property⟩
  have hsub : ∀ m n, m ≤ n → ∀ a, ∃ b, a ≤ b ∧ (θ n).val a = (θ m).val b := fun m n hmn a ↦ by
    induction n, hmn using Nat.le_induction generalizing a with
    | base => exact ⟨a, le_rfl, rfl⟩
    | succ n _ ih =>
      obtain ⟨b, hab, hb⟩ := ih (ψ_step (n + 1) (θ n).val (θ n).property a)
      exact ⟨b, ((hψ_step _ _ _).id_le a).trans hab, hb⟩
  let φ : ℕ → ℕ := fun k ↦ (θ k).val k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (θ k).property (((hψ_step (k + 1) (θ k).val (θ k).property).id_le (k +
        1)).trans_lt' k.lt_succ_self)
  have hconv_Icc : ∀ m : ℕ, ∃ u : ℝ → X,
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
        (WithMetric.toWithMetric g_R ∘ u) atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ↦ by
    obtain ⟨u, hu⟩ := hθ_unif m
    refine ⟨u, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N', hN'⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu ε hε)
    refine eventually_atTop.mpr ⟨max m N', fun k hk t ht ↦ ?_⟩
    obtain ⟨b, hkb, hbk⟩ := hsub m k (le_trans (le_max_left m N') hk) k
    simpa only [φ, hbk] using hN' b ((le_max_right m N').trans (hk.trans hkb)) t ht
  choose u_m hu_m using hconv_Icc
  have hpt : ∀ t ∈ Ici (0 : ℝ), ∃ z : WithMetric g_R,
      Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β_seq (φ k) t)) atTop (𝓝 z) := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt t
    exact ⟨WithMetric.toWithMetric g_R (u_m m t),
      (hu_m m).tendsto_at ⟨ht, hm.le.trans (by exact_mod_cast Nat.le_succ m)⟩⟩
  choose u_w hu_w using fun t : ↥(Ici (0 : ℝ)) ↦ hpt t.val t.property
  let β : ℝ → X := fun t ↦ if ht : 0 ≤ t then WithMetric.ofWithMetric (u_w ⟨t, ht⟩) else q
  have hβ_tend : ∀ t ∈ Ici (0 : ℝ),
      Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β_seq (φ k) t)) atTop
        (𝓝 (WithMetric.toWithMetric g_R (β t))) := fun t ht ↦ by
    have hite : β t = WithMetric.ofWithMetric (u_w ⟨t, ht⟩) := by
      dsimp only [β]; split_ifs with h; exacts [rfl, (h ht).elim]
    rw [congrArg (WithMetric.toWithMetric g_R) hite]; exact hu_w ⟨t, ht⟩
  have hβ0 : β 0 = q := WithMetric.toWithMetric_injective g_R <|
    tendsto_nhds_unique (hβ_tend 0 self_mem_Ici) (h0_w.comp hφ_mono.tendsto_atTop)
  have hβ_lip : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Ici 0) :=
    fun t₁ ht₁ t₂ ht₂ ↦ by
      rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
        ENNReal.ofReal_le_ofReal_iff dist_nonneg]
      refine le_of_tendsto (Filter.Tendsto.dist (hβ_tend t₁ ht₁) (hβ_tend t₂ ht₂))
        (Eventually.of_forall fun k ↦ ?_)
      have hk := hlip (φ k) ht₁ ht₂
      rwa [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
        ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hk
  have hunif : ∀ T > 0, TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
      (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 T) := fun T _ ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt T
    have hT_sub : Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) :=
      Icc_subset_Icc_right (hm.le.trans (by exact_mod_cast Nat.le_succ m))
    exact ((hu_m m).mono hT_sub).congr_right fun t ht ↦
      tendsto_nhds_unique ((hu_m m).tendsto_at (hT_sub ht)) (hβ_tend t ht.1)
  obtain ⟨hrev_fc, hrev_not⟩ := isLipFutureCausalCurveOn_and_not_tendsto_of_tendstoUniformlyOn
    hg (Lorentzian.reverseTimeOrientation τ_or) g_R
    (fun k T hT ↦
      (isLipPastCausalCurveOn_iff_reverseTimeOrientation τ_or _ 0 T).mp (hpast (φ k) T hT))
    (fun T _ ↦ IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R
      (hβ_lip.mono Icc_subset_Ici_self))
    one_pos (fun k T hT ↦ hspeed (φ k) T hT) hunif
  refine ⟨β, φ, hφ_mono, (isPastInextendibleLipCausalFrom_iff _ _ _).mpr ⟨hβ0, fun a b ha hab ↦
    (isLipPastCausalCurveOn_iff_reverseTimeOrientation τ_or β a b).mpr (hrev_fc a b ha hab),
    hrev_not⟩, hβ_lip, hunif⟩

omit [SecondCountableTopology X] in
/-- From a sequence `w k ≤ x k` with `x k → q`, builds `1`-Lipschitz unit-speed past-causal curves
`β_seq k` starting at `x k`, passing through `w k = β_seq k (L_seq k)`, and extracts a subsequence
converging uniformly on compact intervals to a past-inextendible curve `β` from `q`. -/
theorem exists_unitSpeed_pastCausal_seq_limit (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    (q : X) {x w : ℕ → X} (hx : Tendsto x atTop (𝓝 q)) (hw : ∀ k, LipCausalLe τ_or (w k) (x k)) :
    ∃ (β_seq : ℕ → ℝ → X) (L_seq : ℕ → ℝ) (β : ℝ → X) (φ : ℕ → ℕ),
      (∀ k, 0 ≤ L_seq k) ∧ (∀ k, β_seq k 0 = x k) ∧ (∀ k, β_seq k (L_seq k) = w k) ∧
      (∀ k s, 0 ≤ s → s ≤ L_seq k → LipCausalLe τ_or (w k) (β_seq k s)) ∧
      (∀ k (T : ℝ), 0 < T → IsLipPastCausalCurveOn τ_or (β_seq k) 0 T) ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        ∀ k, LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_seq k) (Ici 0)) ∧
      StrictMono φ ∧ IsPastInextendibleLipCausalFrom τ_or q β ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Ici 0) ∧
        ∀ T > 0, TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
          (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 T)) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have happrox : ∀ k : ℕ, ∃ (βk : ℝ → X) (Lk : ℝ),
      0 ≤ Lk ∧ βk 0 = x k ∧ βk Lk = w k ∧
      (∀ s, 0 ≤ s → s ≤ Lk → LipCausalLe τ_or (w k) (βk s)) ∧
      (∀ T > 0, IsLipPastCausalCurveOn τ_or βk 0 T) ∧
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ βk) (Ici 0) ∧
      (∀ T > 0, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ βk) t‖) := fun k ↦ by
    by_cases hwx : w k = x k
    · refine ⟨fun t ↦ timelikeFlow τ_or g_R t (x k), 0, le_rfl, timelikeFlow_zero _ _ _,
        by simp [hwx], fun s hs0 hsL ↦ ?_, fun T hT ↦ ?_,
        lipschitzOnWith_timelikeFlow_Ici τ_or g_R hcomp (x k), fun T _ ↦ ?_⟩
      · have hs0' : s = 0 := le_antisymm hsL hs0
        subst hs0'; dsimp only; rw [timelikeFlow_zero, hwx]; exact .refl _ _
      · exact (isPastInextendible_timelikeFlow τ_or g_R hcomp (x k)).isLipPastCausalCurveOn
          le_rfl hT
      · exact ae_one_le_norm_curveVelocity_of_pathELength g_R
          ((lipschitzOnWith_timelikeFlow_Ici τ_or g_R hcomp (x k)).mono Icc_subset_Ici_self)
          (by simpa only [sub_zero] using pathELength_timelikeFlow τ_or g_R hcomp (x k) 0 T)
    · obtain ⟨γ, a, b, hγ, ha, hb⟩ := ((lipCausalLe_iff _ _ _).mp (hw k)).resolve_left hwx
      have hrev_fut : IsLipFutureCausalCurveOn (Lorentzian.reverseTimeOrientation τ_or)
          (fun t ↦ γ (a + b - t)) a b :=
        isLipFutureCausalCurveOn_reverse_reverseTimeOrientation hγ
      obtain ⟨α, Lk, _, hLk_pos, _, _, _, _, hα0, hαL, hα_fut, hα_lip, hα_path⟩ :=
        exists_unitSpeed_reparam_isLipFutureCausalCurveOn
          (Lorentzian.reverseTimeOrientation τ_or) g_R hrev_fut
      have hα_past : IsLipPastCausalCurveOn τ_or α 0 Lk :=
        (isLipPastCausalCurveOn_iff_reverseTimeOrientation τ_or α 0 Lk).mpr hα_fut
      have hα0_eq : α 0 = x k := by rw [hα0, add_sub_cancel_left, hb]
      have hαL_eq : α Lk = w k := by rw [hαL, add_sub_cancel_right, ha]
      let tail : ℝ → X := fun t ↦ timelikeFlow τ_or g_R t (w k)
      let βk : ℝ → X := fun t ↦ if t ≤ Lk then α t else tail (t - Lk)
      have hβ_eq1 : EqOn βk α (Icc 0 Lk) := fun t ht ↦ by simp only [βk, ht.2, ↓reduceIte]
      have hβ_eq2 : ∀ {T : ℝ}, Lk < T → EqOn βk (fun t ↦ tail (t - Lk)) (Icc Lk T) :=
        fun _ t ht ↦ ht.1.eq_or_lt.elim
          (fun heq ↦ by
            subst heq
            simp only [βk, le_rfl, ↓reduceIte, sub_self, tail, timelikeFlow_zero, hαL_eq])
          (fun hlt ↦ by simp only [βk, hlt.not_ge, ↓reduceIte])
      have hβ_past : ∀ T > 0, IsLipPastCausalCurveOn τ_or βk 0 T := fun T hT ↦ by
        rcases le_or_gt T Lk with hTL | hLT
        · exact (hα_past.congr hβ_eq1).mono le_rfl hT hTL
        · have h2 : IsLipPastCausalCurveOn τ_or βk Lk T := by
            have htf :=
              ((isPastInextendible_timelikeFlow τ_or g_R hcomp (w k)).isLipPastCausalCurveOn
                le_rfl (sub_pos.mpr hLT)).comp_add_const (c := -Lk)
            rw [sub_neg_eq_add, zero_add, sub_neg_eq_add, sub_add_cancel] at htf
            exact htf.congr fun t ht ↦ by simpa only [sub_eq_add_neg] using hβ_eq2 hLT ht
          exact ((hα_past.congr hβ_eq1)).trans h2
      have hβ_lip : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ βk) (Ici 0) := by
        have h1 : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ βk) (Icc 0 Lk) :=
          fun s hs t ht ↦ by
            simpa only [Function.comp_apply, hβ_eq1 hs, hβ_eq1 ht] using hα_lip hs ht
        have h2 : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ βk) (Ici Lk) := by
          have heq_ici : EqOn βk (fun t ↦ tail (t - Lk)) (Ici Lk) := fun r hr ↦
            hr.eq_or_lt.elim
              (fun heq ↦ by
                subst heq
                simp only [βk, le_rfl, ↓reduceIte, sub_self, tail, timelikeFlow_zero, hαL_eq])
              (fun hlt ↦ by simp only [βk, hlt.not_ge, ↓reduceIte])
          intro s hs t ht
          have hl := lipschitzOnWith_timelikeFlow_Ici τ_or g_R hcomp (w k)
            (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)
          simpa only [Function.comp_apply, heq_ici hs, heq_ici ht, edist_dist, Real.dist_eq,
            sub_sub_sub_cancel_right] using hl
        have hunion : Icc 0 Lk ∪ Ici Lk = Ici 0 := by
          ext t; simp only [mem_union, mem_Icc, mem_Ici]
          exact ⟨fun h ↦ h.elim (·.1) (fun ht ↦ hLk_pos.le.trans ht),
            fun ht ↦ (le_or_gt t Lk).imp (fun h ↦ ⟨ht, h⟩) (fun h ↦ h.le)⟩
        rw [← hunion]
        exact lipschitzOnWith_one_union_Icc (right_mem_Icc.mpr hLk_pos.le) self_mem_Ici
          (fun _ h ↦ h.2) (fun _ h ↦ h) h1 h2
      have hβ_speed : ∀ T > 0, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
          1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ βk) t‖ := fun T _ ↦ by
        have hsp1 : ∀ᵐ t ∂(volume.restrict (Icc 0 Lk)),
            1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ βk) t‖ :=
          ae_one_le_norm_curveVelocity_congr g_R
            (fun _ ht ↦ congrArg (WithMetric.toWithMetric g_R) (hβ_eq1 ht))
            (ae_one_le_norm_curveVelocity_of_pathELength g_R hα_lip
              (by simpa only [sub_zero] using hα_path 0 Lk le_rfl hLk_pos.le le_rfl))
        rcases le_or_gt T Lk with hTL | hLT
        · exact ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hTL) le_rfl) hsp1
        · have hsh := ae_one_le_norm_curveVelocity_shift_of_pathELength g_R (γ := tail) (c := Lk)
            (L := T - Lk)
            ((lipschitzOnWith_timelikeFlow_Ici τ_or g_R hcomp (w k)).mono Icc_subset_Ici_self)
            (by simpa only [sub_zero] using
              pathELength_timelikeFlow τ_or g_R hcomp (w k) 0 (T - Lk))
          rw [show Lk + (T - Lk) = T by ring] at hsh
          have hsp2 : ∀ᵐ t ∂(volume.restrict (Icc Lk T)),
              1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ βk) t‖ :=
            ae_one_le_norm_curveVelocity_congr g_R
              (fun _ ht ↦ congrArg (WithMetric.toWithMetric g_R) (hβ_eq2 hLT ht)) hsh
          rw [← Icc_union_Icc_eq_Icc hLk_pos.le hLT.le, ae_restrict_union_iff]
          exact ⟨hsp1, hsp2⟩
      refine ⟨βk, Lk, hLk_pos.le, by simp [βk, hLk_pos.le, hα0_eq], by simp [βk, hαL_eq],
        fun s hs0 hsL ↦ ?_, hβ_past, hβ_lip, hβ_speed⟩
      rcases hsL.eq_or_lt with rfl | hlt
      · simp only [βk, le_rfl, ↓reduceIte, hαL_eq]; exact .refl _ _
      · rw [hβ_eq1 ⟨hs0, hlt.le⟩, ← hαL_eq]
        exact (lipCausalLe_iff _ _ _).mpr
          (Or.inr ⟨fun t ↦ α (s + Lk - t), s, Lk, (hα_past.mono hs0 hlt le_rfl).reverse,
            by simp, by simp⟩)
  choose β_seq L_seq hL_nn hβ0 hβL hβ_le hβ_past hβ_lip hβ_speed using happrox
  obtain ⟨β, φ, hφ, hβ_inext, hβ_lim_lip, hunif⟩ :=
    exists_pastCausal_seq_limit_of_unitSpeed hg τ_or g_R hcomp q
      (hx.congr fun k ↦ (hβ0 k).symm) hβ_past hβ_lip hβ_speed
  exact ⟨β_seq, L_seq, β, φ, hL_nn, hβ0, hβL, hβ_le, hβ_past, hβ_lip, hφ, hβ_inext,
    hβ_lim_lip, hunif⟩

end SequenceLimits

end Manifold

end
