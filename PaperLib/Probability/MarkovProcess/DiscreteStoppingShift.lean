/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Renewal.DiscreteHittingBlocks
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Linarith

/-!
# Discrete-Time Stopping-Time Shifts on Countable I.I.D. Product Spaces

This module develops discrete-time stopping times and post-stopping-time shift operators on
countable-state infinite product probability spaces `Measure.infinitePi (fun _ : ℕ ↦ μ)`, together
with applications to successive hitting times and first-hit renewal decompositions.

## Main declarations

* `ProbabilityTheory.shiftAfter`: post-stopping-time shifted sequence `m ↦ ω (T ω + 1 + m)`.
* `ProbabilityTheory.IsDiscreteStoppingTime`: exact prefix-measurability stopping-time predicate.
* `ProbabilityTheory.IsAEDiscreteStoppingTime`: almost-everywhere prefix-measurability stopping-time
  predicate on `(ℕ → E, P)`.
* `ProbabilityTheory.measurable_eval_at`: measurability of random-index evaluation `ω ↦ f (T ω) ω`.
* `ProbabilityTheory.measurable_shiftAfter`: measurability of `shiftAfter T` for measurable `T`.
* `ProbabilityTheory.measure_stopping_inter_shiftAfter`: product factorization of joint events
  involving `(T ω, ω (T ω))` and `shiftAfter T ω`.
* `ProbabilityTheory.map_shiftAfter_eq`: strong Markov stationarity of `shiftAfter T` under
  `Measure.infinitePi (fun _ : ℕ ↦ μ)`.
* `ProbabilityTheory.indepFun_stopping_shiftAfter`: strong Markov independence between
  `(T ω, ω (T ω))` and `shiftAfter T ω`.
* `ProbabilityTheory.shiftAfter_mem_infinitelyOften`: invariance of `infinitelyOften A` under
  `shiftAfter T`.
* `ProbabilityTheory.firstHitFrom_shiftAfter_zero`: shift identity relating the first hit of
  `shiftAfter T ω` from `0` to `firstHitFrom A ω (T ω + 1)`.
* `ProbabilityTheory.isAEDiscreteStoppingTime_hitTime`: every `i`-th hitting time `hitTime A · i`
  is an a.e. discrete stopping time under `Measure.infinitePi (fun _ : ℕ ↦ μ)`.
* `ProbabilityTheory.isAEDiscreteStoppingTime_firstHitFrom_zero`: `firstHitFrom A · 0` is an a.e.
  discrete stopping time under `Measure.infinitePi (fun _ : ℕ ↦ μ)`.
* `ProbabilityTheory.indepFun_firstHit_and_state_shift`: independence of the first hitting time
  `firstHitFrom A ω 0` from the pair `(ω (firstHitFrom A ω 0), shiftAfter _ ω)`.

## References

* Qian Wang, He Chen, *Age of Information in Reservation Multi-Access Networks with Stochastic
  Arrivals*, arXiv:2206.00874 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function ProbabilityTheory

namespace ProbabilityTheory

section StoppingShift

variable {E : Type*}

/-- Post-stopping-time shifted sequence `m ↦ ω (T ω + 1 + m)`. -/
def shiftAfter (T : (ℕ → E) → ℕ) (ω : ℕ → E) : ℕ → E := fun m ↦ ω (T ω + 1 + m)

/-- Definitional unfolding of `shiftAfter`. -/
@[simp]
theorem shiftAfter_apply (T : (ℕ → E) → ℕ) (ω : ℕ → E) (m : ℕ) :
    shiftAfter T ω m = ω (T ω + 1 + m) := by rfl

/-- Exact discrete-time stopping-time condition: for each `n : ℕ`, the event `{ω | T ω = n}`
depends only on the finite prefix coordinates `0, …, n`. -/
def IsDiscreteStoppingTime (T : (ℕ → E) → ℕ) : Prop :=
  ∀ n : ℕ, ∃ B : Set (Fin (n + 1) → E),
    {ω : ℕ → E | T ω = n} = (fun ω (j : Fin (n + 1)) ↦ ω j.val) ⁻¹' B

/-- Unfolding characterization of `IsDiscreteStoppingTime`. -/
theorem isDiscreteStoppingTime_iff (T : (ℕ → E) → ℕ) :
    IsDiscreteStoppingTime T ↔
      ∀ n : ℕ, ∃ B : Set (Fin (n + 1) → E),
        {ω : ℕ → E | T ω = n} = (fun ω (j : Fin (n + 1)) ↦ ω j.val) ⁻¹' B := by
  rfl

/-- Every deterministic constant time `k : ℕ` is a discrete-time stopping time. -/
theorem isDiscreteStoppingTime_const (k : ℕ) :
    IsDiscreteStoppingTime (fun _ : ℕ → E ↦ k) := fun n ↦ by
  refine ⟨if k = n then Set.univ else ∅, ?_⟩
  ext ω
  by_cases h : k = n <;> simp [h]

variable [MeasurableSpace E]

/-- Almost-everywhere discrete-time stopping-time condition: `T` is measurable and each event
`{ω | T ω = n}` agrees `P`-a.e. with a prefix event on coordinates `0, …, n`. -/
def IsAEDiscreteStoppingTime (P : Measure (ℕ → E)) (T : (ℕ → E) → ℕ) : Prop :=
  Measurable T ∧ ∀ n : ℕ, ∃ B : Set (Fin (n + 1) → E),
    {ω : ℕ → E | T ω = n} =ᵐ[P] (fun ω (j : Fin (n + 1)) ↦ ω j.val) ⁻¹' B

/-- Unfolding characterization of `IsAEDiscreteStoppingTime`. -/
theorem isAEDiscreteStoppingTime_iff (P : Measure (ℕ → E)) (T : (ℕ → E) → ℕ) :
    IsAEDiscreteStoppingTime P T ↔
      Measurable T ∧ ∀ n : ℕ, ∃ B : Set (Fin (n + 1) → E),
        {ω : ℕ → E | T ω = n} =ᵐ[P] (fun ω (j : Fin (n + 1)) ↦ ω j.val) ⁻¹' B := by
  rfl

/-- Every almost-everywhere discrete stopping time is measurable. -/
theorem IsAEDiscreteStoppingTime.measurable {P : Measure (ℕ → E)} {T : (ℕ → E) → ℕ}
    (hT : IsAEDiscreteStoppingTime P T) : Measurable T := by
  exact hT.1

private lemma measurable_prefix (n : ℕ) :
    Measurable (fun (ω : ℕ → E) (j : Fin (n + 1)) ↦ ω j.val) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val

private lemma measurable_shiftConst (n : ℕ) :
    Measurable (fun (ω : ℕ → E) (m : ℕ) ↦ ω (n + 1 + m)) :=
  measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (n + 1 + m)

/-- Random-index evaluation `ω ↦ f (T ω) ω` is measurable whenever each `f n` and `T` are
measurable. -/
theorem measurable_eval_at {α : Type*} [MeasurableSpace α]
    {f : ℕ → (ℕ → E) → α} (hf : ∀ n, Measurable (f n)) {T : (ℕ → E) → ℕ} (hT : Measurable T) :
    Measurable (fun ω ↦ f (T ω) ω) := fun s hs ↦ by
  have hpre : (fun ω ↦ f (T ω) ω) ⁻¹' s = ⋃ n : ℕ, (T ⁻¹' {n} ∩ f n ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hω ↦ ⟨T ω, rfl, hω⟩, fun ⟨_, h, hω⟩ ↦ h ▸ hω⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hT (MeasurableSet.singleton n)).inter (hf n hs)

/-- The post-stopping-time shift `shiftAfter T` is measurable whenever `T` is measurable. -/
theorem measurable_shiftAfter {T : (ℕ → E) → ℕ} (hT : Measurable T) :
    Measurable (shiftAfter T) :=
  measurable_pi_iff.mpr fun m ↦ by
    have hm : Measurable (fun ω : ℕ → E ↦ ω (T ω + 1 + m)) :=
      measurable_eval_at (f := fun n (ω : ℕ → E) ↦ ω (n + 1 + m))
        (fun n ↦ measurable_pi_apply (n + 1 + m)) hT
    simpa only [shiftAfter_apply] using hm

variable [DiscreteMeasurableSpace E] [Countable E]

private lemma measurableSet_finPi (n : ℕ) (B : Set (Fin (n + 1) → E)) : MeasurableSet B := by
  have hsing : ∀ f : Fin (n + 1) → E, MeasurableSet ({f} : Set (Fin (n + 1) → E)) := fun f ↦ by
    rw [show ({f} : Set (Fin (n + 1) → E)) = Set.univ.pi fun j ↦ {f j} by ext g; simp [funext_iff]]
    exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
  rw [show B = ⋃ f : B, ({f.val} : Set (Fin (n + 1) → E)) by ext f; simp]
  exact MeasurableSet.iUnion fun f ↦ hsing f.val

private lemma measure_preimage_inter_of_singleton {Ω α : Type*} [MeasurableSpace Ω]
    [Countable α] {P : Measure Ω} {X : Ω → α}
    (hXsing : ∀ a : α, MeasurableSet (X ⁻¹' {a})) {B : Set Ω} (hB : MeasurableSet B)
    (c : ℝ≥0∞) (hsing : ∀ a : α, P (X ⁻¹' {a} ∩ B) = P (X ⁻¹' {a}) * c) (S : Set α) :
    P (X ⁻¹' S ∩ B) = P (X ⁻¹' S) * c := by
  have hS : X ⁻¹' S = ⋃ a : S, X ⁻¹' {a.val} := by ext ω; simp
  have hSB : X ⁻¹' S ∩ B = ⋃ a : S, (X ⁻¹' {a.val} ∩ B) := by rw [hS, Set.iUnion_inter]
  have hdisj : Pairwise (Disjoint on fun a : S ↦ X ⁻¹' {a.val}) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Subtype.ext (h1.symm.trans h2))
  rw [hSB, hS,
    measure_iUnion (fun _ _ hne ↦ (hdisj hne).mono inter_subset_left inter_subset_left)
      (fun a ↦ (hXsing a.val).inter hB),
    measure_iUnion hdisj (fun a ↦ hXsing a.val), ← ENNReal.tsum_mul_right]
  exact tsum_congr fun a ↦ hsing a.val

/-- Every exact discrete stopping time is measurable and an a.e. stopping time for any measure
`P`. -/
theorem IsDiscreteStoppingTime.isAEDiscreteStoppingTime {P : Measure (ℕ → E)} {T : (ℕ → E) → ℕ}
    (hT : IsDiscreteStoppingTime T) : IsAEDiscreteStoppingTime P T := by
  refine ⟨measurable_to_countable' fun n ↦ ?_, fun n ↦ let ⟨B, hB⟩ := hT n; ⟨B, .of_eq hB⟩⟩
  obtain ⟨B, hB⟩ := hT n
  change MeasurableSet {ω : ℕ → E | T ω = n}
  rw [hB]
  exact measurable_prefix n (measurableSet_finPi n B)

private lemma measure_prefix_inter_shiftConst {μ : Measure E} [IsProbabilityMeasure μ]
    (n : ℕ) (D : Set (Fin (n + 1) → E)) {C : Set (ℕ → E)} (hC : MeasurableSet C) :
    Measure.infinitePi (fun _ : ℕ ↦ μ)
      (((fun ω (j : Fin (n + 1)) ↦ ω j.val) ⁻¹' D) ∩ ((fun ω m ↦ ω (n + 1 + m)) ⁻¹' C)) =
      Measure.infinitePi (fun _ : ℕ ↦ μ) ((fun ω (j : Fin (n + 1)) ↦ ω j.val) ⁻¹' D) *
        Measure.infinitePi (fun _ : ℕ ↦ μ) C := by
  classical
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let π₁ : (ℕ → E) → (Fin (n + 1) → E) := fun ω j ↦ ω j.val
  let π₂ : (ℕ → E) → (ℕ → E) := fun ω m ↦ ω (n + 1 + m)
  have hcyl : ∀ (s : Finset ℕ) (t : ℕ → Set E),
      P (π₁ ⁻¹' D ∩ π₂ ⁻¹' ((s : Set ℕ).pi t)) = P (π₁ ⁻¹' D) * ∏ m ∈ s, μ (t m) := fun s t ↦ by
    refine measure_preimage_inter_of_singleton
      (fun f ↦ measurable_prefix n (measurableSet_finPi n {f}))
      (measurable_shiftConst n (MeasurableSet.pi (Finset.countable_toSet _)
        fun _ _ ↦ MeasurableSet.of_discrete)) _ (fun f ↦ ?_) D
    let emb : ℕ ↪ ℕ := ⟨(n + 1 + ·), fun a b h ↦ by dsimp at h; omega⟩
    have hemb : ∀ m, emb m = n + 1 + m := fun _ ↦ rfl
    let s' : Finset ℕ := s.map emb
    have hdisj : Disjoint (Finset.range (n + 1)) s' :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        rw [Finset.mem_range] at hk1
        rcases Finset.mem_map.mp hk2 with ⟨m, _, rfl⟩
        rw [hemb] at hk1
        omega
    let u : ℕ → Set E := fun k ↦ if h : k < n + 1 then {f ⟨k, h⟩} else Set.univ
    let v : ℕ → Set E := fun k ↦ if h : k < n + 1 then {f ⟨k, h⟩} else t (k - (n + 1))
    have hpref : π₁ ⁻¹' {f} = ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).pi u := by
      ext ω
      simp only [π₁, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
        Finset.mem_range, u]
      refine ⟨fun h k hk ↦ by simp [hk, congrFun h ⟨k, hk⟩], fun h ↦ funext fun j ↦ ?_⟩
      simpa [j.isLt] using h j.val j.isLt
    have hinter : π₁ ⁻¹' {f} ∩ π₂ ⁻¹' ((s : Set ℕ).pi t) =
        (((Finset.range (n + 1) ∪ s' : Finset ℕ) : Set ℕ)).pi v := by
      ext ω
      simp only [Set.mem_inter_iff, hpref, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
        Finset.mem_union, Finset.mem_range, u, v, s', Finset.mem_map, π₂]
      refine ⟨fun ⟨h1, h2⟩ k hk ↦ ?_, fun h ↦ ⟨fun k hk ↦ ?_, fun m hm ↦ ?_⟩⟩
      · rcases hk with hk | ⟨m, hm, rfl⟩
        · simpa [hk] using h1 k hk
        · rw [hemb]
          have hnot : ¬ n + 1 + m < n + 1 := by omega
          simpa [hnot] using h2 m hm
      · simpa [hk] using h k (Or.inl hk)
      · have hnot : ¬ n + 1 + m < n + 1 := by omega
        simpa [hnot] using h (n + 1 + m) (Or.inr ⟨m, hm, hemb m⟩)
    rw [hinter, hpref, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
      Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk' : k < n + 1 := Finset.mem_range.mp hk
      dsimp only [u, v]
      simp [hk']
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [hemb]
      dsimp only [v]
      split_ifs with h
      · omega
      · simp
  let A : Set (ℕ → E) := π₁ ⁻¹' D
  have hA_meas : MeasurableSet A := measurable_prefix n (measurableSet_finPi n D)
  by_cases hA0 : P A = 0
  · change P (A ∩ π₂ ⁻¹' C) = P A * P C
    rw [hA0, zero_mul]
    exact measure_mono_null Set.inter_subset_left hA0
  · have hmap : (P[|A]).map π₂ = P := Measure.eq_infinitePi _ fun s t _ ↦ by
      rw [Measure.map_apply (measurable_shiftConst n) (MeasurableSet.pi (Finset.countable_toSet _)
        fun _ _ ↦ MeasurableSet.of_discrete), ProbabilityTheory.cond_apply hA_meas, hcyl s t,
        ← mul_assoc, ENNReal.inv_mul_cancel hA0 (measure_ne_top P A), one_mul]
    have hPC : P C = (P A)⁻¹ * P (A ∩ π₂ ⁻¹' C) := by
      have h1 := congrArg (fun ν : Measure (ℕ → E) ↦ ν C) hmap.symm
      rw [Measure.map_apply (measurable_shiftConst n) hC,
        ProbabilityTheory.cond_apply hA_meas] at h1
      exact h1
    change P (A ∩ π₂ ⁻¹' C) = P A * P C
    rw [hPC, ← mul_assoc, ENNReal.mul_inv_cancel hA0 (measure_ne_top P A), one_mul]

/-- Product factorization of the joint law of `(T ω, ω (T ω))` and `shiftAfter T ω` for any
almost-everywhere discrete stopping time `T` under `Measure.infinitePi (fun _ : ℕ ↦ μ)`. -/
theorem measure_stopping_inter_shiftAfter {μ : Measure E} [IsProbabilityMeasure μ]
    {T : (ℕ → E) → ℕ} (hT : IsAEDiscreteStoppingTime (Measure.infinitePi (fun _ : ℕ ↦ μ)) T)
    (S : Set (ℕ × E)) {C : Set (ℕ → E)} (hC : MeasurableSet C) :
    Measure.infinitePi (fun _ : ℕ ↦ μ)
      ((fun ω ↦ (T ω, ω (T ω))) ⁻¹' S ∩ shiftAfter T ⁻¹' C) =
      Measure.infinitePi (fun _ : ℕ ↦ μ) ((fun ω ↦ (T ω, ω (T ω))) ⁻¹' S) *
        Measure.infinitePi (fun _ : ℕ ↦ μ) C := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let X : (ℕ → E) → ℕ × E := fun ω ↦ (T ω, ω (T ω))
  have hX_meas : Measurable X :=
    hT.1.prodMk (measurable_eval_at (fun n ↦ measurable_pi_apply n) hT.1)
  refine measure_preimage_inter_of_singleton (fun p ↦ hX_meas (MeasurableSet.singleton p))
    (measurable_shiftAfter hT.1 hC) (P C) (fun ⟨n, x⟩ ↦ ?_) S
  obtain ⟨B, hB⟩ := hT.2 n
  let D : Set (Fin (n + 1) → E) := {f ∈ B | f (Fin.last n) = x}
  have hA_ae : X ⁻¹' {(n, x)} =ᵐ[P] (fun ω (j : Fin (n + 1)) ↦ ω j.val) ⁻¹' D := by
    filter_upwards [hB] with ω hω
    have hiff : T ω = n ↔ (fun j : Fin (n + 1) ↦ ω j.val) ∈ B := by
      simpa only [Set.mem_ofPred_eq, Set.mem_preimage] using hω
    simp only [X, D, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq,
      Fin.val_last]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hiff.mp h1, h1 ▸ h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hiff.mpr h1, (hiff.mpr h1).symm ▸ h2⟩⟩
  have hshift_eq : X ⁻¹' {(n, x)} ∩ shiftAfter T ⁻¹' C =
      X ⁻¹' {(n, x)} ∩ (fun ω m ↦ ω (n + 1 + m)) ⁻¹' C := by
    ext ω
    simp only [X, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, ?_⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, ?_⟩⟩
    · have hsh : shiftAfter T ω = fun m ↦ ω (n + 1 + m) := by ext m; simp [shiftAfter_apply, h1]
      rwa [← hsh]
    · have hsh : shiftAfter T ω = fun m ↦ ω (n + 1 + m) := by ext m; simp [shiftAfter_apply, h1]
      rwa [hsh]
  rw [hshift_eq, measure_congr (hA_ae.inter .rfl), measure_congr hA_ae]
  exact measure_prefix_inter_shiftConst n D hC

/-- Strong Markov stationarity: shifting an i.i.d. sequence after any a.e. discrete stopping time
`T` preserves `Measure.infinitePi (fun _ : ℕ ↦ μ)`. -/
theorem map_shiftAfter_eq {μ : Measure E} [IsProbabilityMeasure μ]
    {T : (ℕ → E) → ℕ} (hT : IsAEDiscreteStoppingTime (Measure.infinitePi (fun _ : ℕ ↦ μ)) T) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (shiftAfter T) =
      Measure.infinitePi (fun _ : ℕ ↦ μ) := by
  ext C hC
  rw [Measure.map_apply (measurable_shiftAfter hT.1) hC]
  simpa using measure_stopping_inter_shiftAfter hT Set.univ hC

/-- Strong Markov independence: for any a.e. discrete stopping time `T`, `shiftAfter T` is
independent of `(T, ω (T ω))`. -/
theorem indepFun_stopping_shiftAfter {μ : Measure E} [IsProbabilityMeasure μ]
    {T : (ℕ → E) → ℕ} (hT : IsAEDiscreteStoppingTime (Measure.infinitePi (fun _ : ℕ ↦ μ)) T) :
    IndepFun (fun ω ↦ (T ω, ω (T ω))) (shiftAfter T) (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro S C _ hC
  rw [measure_stopping_inter_shiftAfter hT S hC]
  have hmap := congrArg (fun ν : Measure (ℕ → E) ↦ ν C) (map_shiftAfter_eq hT)
  rw [Measure.map_apply (measurable_shiftAfter hT.1) hC] at hmap
  rw [hmap]

end StoppingShift

section HittingTimeStopping

variable {E : Type*}

/-- Shifting a sample path after any time `T` preserves membership in `infinitelyOften A`. -/
theorem shiftAfter_mem_infinitelyOften {A : Set E} (T : (ℕ → E) → ℕ) {ω : ℕ → E}
    (hω : ω ∈ infinitelyOften A) : shiftAfter T ω ∈ infinitelyOften A := by
  rw [mem_infinitelyOften_iff] at hω ⊢
  intro n
  obtain ⟨k, hk, hmem⟩ := hω (T ω + 1 + n)
  exact ⟨k - (T ω + 1), by omega, by
    rw [shiftAfter_apply, Nat.add_sub_of_le (by omega)]
    exact hmem⟩

/-- The first waiting time to hit `A` along `shiftAfter T ω` starting from `0` equals the waiting
time along `ω` starting from `T ω + 1`. -/
theorem firstHitFrom_shiftAfter_zero (A : Set E) (T : (ℕ → E) → ℕ) (ω : ℕ → E) :
    firstHitFrom A (shiftAfter T ω) 0 = firstHitFrom A ω (T ω + 1) := by
  classical
  by_cases h : ∃ d : ℕ, ω (T ω + 1 + d) ∈ A
  · have h' : ∃ d : ℕ, shiftAfter T ω (0 + d) ∈ A := by simpa [shiftAfter_apply] using h
    rw [firstHitFrom_eq_find h', firstHitFrom_eq_find h]
    exact (Nat.find_eq_iff h').mpr ⟨by simpa [shiftAfter_apply] using Nat.find_spec h,
      fun m hm ↦ by simpa [shiftAfter_apply] using Nat.find_min h hm⟩
  · have h' : ¬ ∃ d : ℕ, shiftAfter T ω (0 + d) ∈ A := by simpa [shiftAfter_apply] using h
    rw [firstHitFrom_eq_zero_of_not_exists h', firstHitFrom_eq_zero_of_not_exists h]

private lemma hitTime_eq_iff_count {A : Set E} {ω : ℕ → E} [DecidablePred (· ∈ A)]
    (hω : ω ∈ infinitelyOften A) (i n : ℕ) :
    hitTime A ω i = n ↔
      ω n ∈ A ∧ (Finset.univ.filter fun j : Fin (n + 1) ↦ ω j.val ∈ A).card = i + 1 := by
  classical
  have hex_hit : ∀ t : ℕ, ω t ∈ A → ∃ j : ℕ, hitTime A ω j = t := fun t ht ↦ by
    have hex : ∃ m : ℕ, t ≤ hitTime A ω m := ⟨t, (hitTime_strictMono A ω).id_le t⟩
    rcases eq_or_lt_of_le (Nat.find_spec hex) with heq | hlt
    · exact ⟨Nat.find hex, heq.symm⟩
    · cases hm : Nat.find hex with
      | zero =>
        rw [hm] at hlt
        exact absurd ht (no_hit_before_zero_of_infinitelyOften hω t hlt)
      | succ j =>
        rw [hm] at hlt
        have hmin : ¬ t ≤ hitTime A ω j := Nat.find_min hex (by omega)
        exact absurd ht (no_hit_between_of_infinitelyOften hω j t (lt_of_not_ge hmin) hlt)
  have hcard : ∀ k : ℕ,
      (Finset.univ.filter fun j : Fin (hitTime A ω k + 1) ↦ ω j.val ∈ A).card = k + 1 := fun k ↦ by
    rw [← Fintype.card_fin (k + 1)]
    symm
    refine Finset.card_bij
      (fun (m : Fin (k + 1)) _ ↦ (⟨hitTime A ω m.val, Nat.lt_succ_of_le
        ((hitTime_strictMono A ω).monotone (Nat.le_of_lt_succ m.isLt))⟩ :
          Fin (hitTime A ω k + 1)))
      (fun m _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hitTime_mem_of_infinitelyOften hω m.val⟩)
      (fun _ _ _ _ h ↦ Fin.ext ((hitTime_strictMono A ω).injective (congrArg Fin.val h)))
      (fun j hj ↦ ?_)
    obtain ⟨m, hm⟩ := hex_hit j.val (Finset.mem_filter.mp hj).2
    have hm_le : m ≤ k := by
      by_contra hgt
      have hlt : hitTime A ω k < hitTime A ω m := (hitTime_strictMono A ω) (by omega)
      have := j.isLt
      omega
    exact ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, Finset.mem_univ _, Fin.ext hm⟩
  refine ⟨fun h ↦ h ▸ ⟨hitTime_mem_of_infinitelyOften hω i, hcard i⟩, fun ⟨hnA, hc⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := hex_hit n hnA
  have hcm := hcard m
  rw [hm] at hcm
  have : m = i := by omega
  rwa [this] at hm

variable [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- Every `i`-th hitting time `hitTime A · i` is an a.e. discrete stopping time under
`Measure.infinitePi (fun _ : ℕ ↦ μ)`. -/
theorem isAEDiscreteStoppingTime_hitTime {μ : Measure E} [IsProbabilityMeasure μ]
    (A : Set E) (i : ℕ) :
    IsAEDiscreteStoppingTime (Measure.infinitePi (fun _ : ℕ ↦ μ)) (fun ω ↦ hitTime A ω i) := by
  classical
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  refine ⟨measurable_hitTime A i, fun n ↦ ?_⟩
  by_cases hA : 0 < μ.real A
  · refine ⟨{f : Fin (n + 1) → E |
        f (Fin.last n) ∈ A ∧ (Finset.univ.filter fun j : Fin (n + 1) ↦ f j ∈ A).card = i + 1},
      ?_⟩
    filter_upwards [ae_infinitelyOften (μ := μ) hA] with ω hω
    exact hitTime_eq_iff_count hω i n
  · have hμ0 : μ A = 0 := (measureReal_eq_zero_iff (μ := μ) (s := A)).mp
      (le_antisymm (not_lt.mp hA) measureReal_nonneg)
    have hnever : ∀ᵐ ω ∂P, ∀ k : ℕ, ω k ∉ A := ae_all_iff.mpr fun k ↦ by
      have hk : P ((fun ω : ℕ → E ↦ ω k) ⁻¹' A) = 0 := by
        rw [show (fun ω : ℕ → E ↦ ω k) ⁻¹' A = (({k} : Finset ℕ) : Set ℕ).pi (fun _ ↦ A) by
          ext ω; simp, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
        simpa using hμ0
      exact ae_iff.mpr (by simpa [Set.preimage] using hk)
    have hconst : ∀ {ω : ℕ → E}, (∀ k : ℕ, ω k ∉ A) → ∀ m : ℕ, hitTime A ω m = m := by
      intro ω hω m
      have hfh : ∀ start : ℕ, firstHitFrom A ω start = 0 := fun start ↦
        firstHitFrom_eq_zero_of_not_exists fun ⟨_, hd⟩ ↦ hω _ hd
      induction m with
      | zero => rw [hitTime_zero]; exact hfh 0
      | succ m ih => rw [hitTime_succ, hfh, ih]
    refine ⟨if n = i then Set.univ else ∅, ?_⟩
    filter_upwards [hnever] with ω hω
    simp only [Set.mem_preimage, hconst hω i]
    by_cases hni : n = i
    · subst hni; simp
    · simp [hni, Ne.symm hni]

/-- The first hitting time `firstHitFrom A · 0` is an a.e. discrete stopping time under
`Measure.infinitePi (fun _ : ℕ ↦ μ)`. -/
theorem isAEDiscreteStoppingTime_firstHitFrom_zero {μ : Measure E} [IsProbabilityMeasure μ]
    (A : Set E) :
    IsAEDiscreteStoppingTime (Measure.infinitePi (fun _ : ℕ ↦ μ)) (fun ω ↦ firstHitFrom A ω 0) := by
  have heq : (fun ω : ℕ → E ↦ firstHitFrom A ω 0) = fun ω ↦ hitTime A ω 0 := by
    funext ω
    exact (hitTime_zero A ω).symm
  rw [heq]
  exact isAEDiscreteStoppingTime_hitTime A 0

variable [Countable E]

/-- Under `Measure.infinitePi (fun _ : ℕ ↦ μ)` with `μ.real A > 0`, the first hitting time
`firstHitFrom A ω 0` is independent of the pair consisting of the landing state
`ω (firstHitFrom A ω 0)` and the post-hit shifted path. -/
theorem indepFun_firstHit_and_state_shift {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : 0 < μ.real A) :
    IndepFun (fun ω : ℕ → E ↦ firstHitFrom A ω 0)
      (fun ω : ℕ → E ↦ (ω (firstHitFrom A ω 0), shiftAfter (fun ω' ↦ firstHitFrom A ω' 0) ω))
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let T : (ℕ → E) → ℕ := fun ω ↦ firstHitFrom A ω 0
  let p : unitInterval := ⟨μ.real A, measureReal_nonneg, measureReal_le_one⟩
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ A) :=
    ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
      have : μ.real A = 0 := by simp [measureReal_def, h0]
      linarith
  have hT_stop := isAEDiscreteStoppingTime_firstHitFrom_zero (μ := μ) A
  have hlaw0 := hasLaw_renewalBlock (μ := μ) hA 0
  have hblk : (fun ω : ℕ → E ↦ (T ω, ω (T ω))) = fun ω ↦ renewalBlock A ω 0 := by
    funext ω
    rw [renewalBlock_def, renewalGap_zero, hitTime_zero]
  have hrect : ∀ (S₁ : Set ℕ) (S₂ : Set (E × (ℕ → E))), MeasurableSet S₂ →
      P (T ⁻¹' S₁ ∩ (fun ω ↦ (ω (T ω), shiftAfter T ω)) ⁻¹' S₂) =
        ProbabilityTheory.geometricMeasure p S₁ *
          ∑' x : E, (ProbabilityTheory.cond μ A) {x} * P {y | (x, y) ∈ S₂} := by
    intro S₁ S₂ hS₂
    have hsec : ∀ x : E, MeasurableSet {y : ℕ → E | (x, y) ∈ S₂} := fun _ ↦
      measurable_prodMk_left hS₂
    have hunion : T ⁻¹' S₁ ∩ (fun ω ↦ (ω (T ω), shiftAfter T ω)) ⁻¹' S₂ =
        ⋃ x : E, ((fun ω ↦ (T ω, ω (T ω))) ⁻¹' (S₁ ×ˢ {x}) ∩
          shiftAfter T ⁻¹' {y | (x, y) ∈ S₂}) := by ext ω; simp [Set.mem_prod]
    have hdisj : Pairwise (Disjoint on fun x : E ↦
        (fun ω ↦ (T ω, ω (T ω))) ⁻¹' (S₁ ×ˢ {x}) ∩ shiftAfter T ⁻¹' {y | (x, y) ∈ S₂}) :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.2.symm.trans h2.1.2)
    have hmeas : ∀ x : E, MeasurableSet
        ((fun ω ↦ (T ω, ω (T ω))) ⁻¹' (S₁ ×ˢ {x}) ∩ shiftAfter T ⁻¹' {y | (x, y) ∈ S₂}) :=
      fun x ↦ ((hT_stop.1.prodMk (measurable_eval_at (fun n ↦ measurable_pi_apply n) hT_stop.1))
        (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete)).inter
        (measurable_shiftAfter hT_stop.1 (hsec x))
    rw [hunion, measure_iUnion hdisj hmeas, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    rw [measure_stopping_inter_shiftAfter hT_stop (S₁ ×ˢ {x}) (hsec x)]
    have hmap := congrArg (fun ν : Measure (ℕ × E) ↦ ν (S₁ ×ˢ {x})) hlaw0.map_eq
    rw [Measure.map_apply (measurable_renewalBlock A 0)
      (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete),
      cycleMeasure_def, Measure.prod_prod] at hmap
    rw [hblk, hmap, mul_assoc]
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro S₁ S₂ _ hS₂
  rw [hrect S₁ S₂ hS₂]
  have hsum : ∑' x : E, (ProbabilityTheory.cond μ A) {x} = 1 := by
    rw [← measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ ↦ MeasurableSet.singleton _), show (⋃ x : E, ({x} : Set E)) = Set.univ by
      ext x; simp, measure_univ]
  rw [show P (T ⁻¹' S₁) = ProbabilityTheory.geometricMeasure p S₁ by
      simpa [hsum] using hrect S₁ Set.univ MeasurableSet.univ,
    show P ((fun ω ↦ (ω (T ω), shiftAfter T ω)) ⁻¹' S₂) =
      ∑' x : E, (ProbabilityTheory.cond μ A) {x} * P {y | (x, y) ∈ S₂} by
      simpa using hrect Set.univ S₂ hS₂]

end HittingTimeStopping

end ProbabilityTheory
