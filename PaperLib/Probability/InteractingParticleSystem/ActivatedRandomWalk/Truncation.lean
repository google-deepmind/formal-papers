/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.Stabilization

/-!
# Initial-Configuration Truncation for Finite-Volume ARW

This module proves the greedy block-prefix truncation theorem for finite-volume activated random
walk (ARW), allowing arbitrary-set and upper-tail bounds for `totalSleepingCount` under arbitrary
initial configurations `η₀ : V → ℕ` (with no total mass bound) to be deduced from configurations
with at most one particle per site (hence total mass `≤ Λ.card`).

## Main declarations

- **Arbitrary initial-configuration truncation**:
  `measure_totalSleepingCount_mem_le_of_unit_bound`,
  `measure_totalSleepingCount_ge_le_of_card_bound`,
  `measureReal_totalSleepingCount_mem_le_of_card_bound`,
  `measureReal_totalSleepingCount_ge_le_of_card_bound`.
- **Non-vacuity witness**: `exists_nontrivial_arw_truncation_witness` on `latticeBox 2 0` at
  `lam = 1`, `η₀ ≡ 5`, `B = 1 / 2`.

## References

* Yiping Hu, *Active Phase for Activated Random Walk on $\mathbb Z^2$*, arXiv:2203.14406 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Arbitrary initial-configuration truncation via greedy block prefixes -/

section Truncation

section GreedyCore

variable {V : Type*}

private def firstExcessSite (Λ : Finset V) (e : Fin Λ.card ≃ ↥Λ) (η : V → ℕ) : Option V :=
  (List.finRange Λ.card).findSome? fun i ↦ if 2 ≤ η (e i).val then some (e i).val else none

private lemma firstExcessSite_eq_some {Λ : Finset V} {e : Fin Λ.card ≃ ↥Λ} {η : V → ℕ} {x : V}
    (h : firstExcessSite Λ e η = some x) : x ∈ Λ ∧ 2 ≤ η x := by
  unfold firstExcessSite at h; rw [List.findSome?_eq_some_iff] at h
  rcases h with ⟨_, i, _, _, hi, _⟩
  by_cases h2 : 2 ≤ η (e i).val
  · simp only [ite_eq_left h2, Option.some.injEq] at hi; subst hi; exact ⟨(e i).property, h2⟩
  · simp [h2] at hi

private lemma firstExcessSite_eq_none {Λ : Finset V} {e : Fin Λ.card ≃ ↥Λ} {η : V → ℕ}
    (h : firstExcessSite Λ e η = none) : ∀ x ∈ Λ, η x ≤ 1 := fun x hx ↦ by
  unfold firstExcessSite at h; rw [List.findSome?_eq_none_iff] at h
  have hmem := h (e.symm ⟨x, hx⟩) (List.mem_finRange _)
  simp only [Equiv.apply_symm_apply] at hmem
  by_contra hgt
  have h2 : 2 ≤ η x := by omega
  rw [ite_eq_left h2] at hmem
  cases hmem

variable [DecidableEq V]

private def greedyStepConfig (Λ : Finset V) (x y : V) (η : V → ℕ) : V → ℕ :=
  fun z ↦ if z = x then (if y = x then η x else η x - 1)
    else if z = y then (if y ∈ Λ then η y + 1 else η y) else η z

private def greedyReplay (Λ : Finset V) (e : Fin Λ.card ≃ ↥Λ) :
    (V → ℕ) → (V → ℕ) → List V → Option ((V → ℕ) × (V → ℕ))
  | η, m, [] => match firstExcessSite Λ e η with | none => some (η, m) | some _ => none
  | η, m, y :: w => match firstExcessSite Λ e η with
      | none => none
      | some x => greedyReplay Λ e (greedyStepConfig Λ x y η) (Function.update m x (m x + 1)) w

private def greedyTraceEvent (Λ : Finset V) (e : Fin Λ.card ≃ ↥Λ) :
    (V → ℕ) → (V → ℕ) → List V → Set (ARWStack V)
  | _, _, [] => Set.univ
  | η, m, y :: w => match firstExcessSite Λ e η with
      | none => ∅
      | some x => {ω : ARWStack V | ω.move x (m x) = y} ∩
          greedyTraceEvent Λ e (greedyStepConfig Λ x y η) (Function.update m x (m x + 1)) w

private lemma greedyTraceEvent_disjoint {Λ : Finset V} {e : Fin Λ.card ≃ ↥Λ} :
    ∀ (w₁ w₂ : List V) (η m η₁ m₁ η₂ m₂ : V → ℕ),
      greedyReplay Λ e η m w₁ = some (η₁, m₁) → greedyReplay Λ e η m w₂ = some (η₂, m₂) →
      w₁ ≠ w₂ → Disjoint (greedyTraceEvent Λ e η m w₁) (greedyTraceEvent Λ e η m w₂) := by
  intro w₁; induction w₁ with
  | nil =>
    intro w₂ η m η₁ m₁ η₂ m₂ hr₁ hr₂ hne
    cases w₂ with
    | nil => exact absurd rfl hne
    | cons _ _ =>
      simp only [greedyReplay] at hr₁ hr₂
      cases hf : firstExcessSite Λ e η with
      | none => rw [hf] at hr₂; simp at hr₂
      | some _ => rw [hf] at hr₁; simp at hr₁
  | cons y₁ w₁ ih =>
    intro w₂ η m η₁ m₁ η₂ m₂ hr₁ hr₂ hne
    cases w₂ with
    | nil =>
      simp only [greedyReplay] at hr₁ hr₂
      cases hf : firstExcessSite Λ e η with
      | none => rw [hf] at hr₁; simp at hr₁
      | some _ => rw [hf] at hr₂; simp at hr₂
    | cons y₂ w₂ =>
      simp only [greedyReplay, greedyTraceEvent] at hr₁ hr₂ ⊢
      cases hf : firstExcessSite Λ e η with
      | none => rw [hf] at hr₁; simp at hr₁
      | some x =>
        rw [hf] at hr₁ hr₂
        by_cases hy : y₁ = y₂
        · subst hy
          exact (ih w₂ _ _ _ _ _ _ hr₁ hr₂ (fun h ↦ hne (h ▸ rfl))).mono
            Set.inter_subset_right Set.inter_subset_right
        · rw [Set.disjoint_left]; intro _ hω₁ hω₂; exact hy (hω₁.1.symm.trans hω₂.1)

private lemma greedyReplay_unit_and_le {Λ : Finset V} {e : Fin Λ.card ≃ ↥Λ} :
    ∀ (w : List V) (η m ηf mf : V → ℕ), greedyReplay Λ e η m w = some (ηf, mf) →
      (∀ x ∈ Λ, ηf x ≤ 1) ∧ (∀ z, m z ≤ mf z) ∧ (∀ z ∉ Λ, mf z = m z) := by
  intro w; induction w with
  | nil =>
    intro η m ηf mf h; simp only [greedyReplay] at h
    cases hf : firstExcessSite Λ e η with
    | none =>
      rw [hf] at h; cases h
      exact ⟨firstExcessSite_eq_none hf, fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩
    | some _ => rw [hf] at h; simp at h
  | cons y w ih =>
    intro η m ηf mf h; simp only [greedyReplay] at h
    cases hf : firstExcessSite Λ e η with
    | none => rw [hf] at h; simp at h
    | some x =>
      rw [hf] at h; have hxΛ : x ∈ Λ := (firstExcessSite_eq_some hf).1
      rcases ih _ _ _ _ h with ⟨hunit, hle, hnot⟩
      refine ⟨hunit, fun z ↦ ?_, fun z hz ↦ ?_⟩
      · by_cases hzx : z = x
        · subst hzx; have := hle z; simp only [Function.update_self] at this; omega
        · have := hle z; rwa [Function.update_of_ne hzx] at this
      · rw [hnot z hz, Function.update_of_ne (fun (hzx : z = x) ↦ hz (hzx ▸ hxΛ))]

private lemma greedyTraceEvent_comap_movePrefix {Λ : Finset V} {e : Fin Λ.card ≃ ↥Λ}
    [MeasurableSpace V] [MeasurableSingletonClass V] :
    ∀ (w : List V) (η m ηf mf : V → ℕ), greedyReplay Λ e η m w = some (ηf, mf) →
      MeasurableSet[MeasurableSpace.comap (movePrefix Λ mf) inferInstance]
        (greedyTraceEvent Λ e η m w) := by
  intro w; induction w with
  | nil => intro _ _ _ _ _; simp only [greedyTraceEvent]; exact MeasurableSet.univ
  | cons y w ih =>
    intro η m ηf mf h; simp only [greedyReplay, greedyTraceEvent] at h ⊢
    cases hf : firstExcessSite Λ e η with
    | none => rw [hf] at h; simp at h
    | some x =>
      rw [hf] at h; have hxΛ : x ∈ Λ := (firstExcessSite_eq_some hf).1
      rcases greedyReplay_unit_and_le w (greedyStepConfig Λ x y η)
        (Function.update m x (m x + 1)) ηf mf h with ⟨_, hle, _⟩
      have hmx_lt : m x < mf x := by have := hle x; simp only [Function.update_self] at this; omega
      have hmeas_head : MeasurableSet[MeasurableSpace.comap (movePrefix Λ mf) inferInstance]
          {ω : ARWStack V | ω.move x (m x) = y} :=
        ⟨(fun f : (z : Λ) → Fin (mf z) → V ↦ f ⟨x, hxΛ⟩ ⟨m x, hmx_lt⟩) ⁻¹' {y},
          ((measurable_pi_apply _).comp (measurable_pi_apply _)) (measurableSet_singleton y), rfl⟩
      exact hmeas_head.inter (ih _ _ _ _ h)

private lemma restrictConfig_idemp (Λ : Finset V) (η : V → ARWState) :
    restrictConfig Λ (restrictConfig Λ η) = restrictConfig Λ η := by
  ext z; by_cases hz : z ∈ Λ <;> simp [restrictConfig_apply, hz]

private lemma wordOdom_replicate (n : ℕ) (x z : V) :
    wordOdom (List.replicate n x) z = if z = x then n else 0 := by
  induction n with
  | zero => simp [wordOdom_nil]
  | succ n ih =>
    rw [List.replicate_succ, wordOdom_cons, ih]
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx, Ne.symm hzx]

private lemma greedyStepConfig_initConfig {Λ : Finset V} {ω : ARWStack V} {x y : V}
    (hxΛ : x ∈ Λ) {η : V → ℕ} (hx2 : 2 ≤ η x) {u₀ m : V → ℕ}
    (hu₀ : ∀ z, u₀ z = blockStart (ω.sleep z) (m z)) (hmove : ω.move x (m x) = y) :
    let β : List V := List.replicate (ω.sleep x (m x) + 1) x
    IsLegalSeqFrom Λ ω u₀ (initConfig η) β ∧
      toppleOnFrom Λ ω u₀ (initConfig η) β =
        restrictConfig Λ (initConfig (greedyStepConfig Λ x y η)) ∧
      (∀ z, u₀ z + wordOdom β z =
        blockStart (ω.sleep z) (Function.update m x (m x + 1) z)) := by
  intro β
  have hsleep_run : ∀ r : ℕ, r ≤ ω.sleep x (m x) →
      IsLegalSeqFrom Λ ω u₀ (initConfig η) (List.replicate r x) ∧
      toppleOnFrom Λ ω u₀ (initConfig η) (List.replicate r x) =
        restrictConfig Λ (initConfig η) := by
    intro r; induction r with
    | zero => intro _; exact ⟨trivial, rfl⟩
    | succ r ih =>
      intro hr; rcases ih (Nat.le_of_succ_le hr) with ⟨hleg, htop⟩
      have hflat : flatInstr (ω.move x) (ω.sleep x) (u₀ x + wordOdom (List.replicate r x) x) =
          .sleep := by
        rw [hu₀ x, wordOdom_replicate, ite_eq_left rfl]
        exact flatInstr_blockStart_add_eq_sleep (ω.move x) (ω.sleep x) (Nat.lt_of_succ_le hr)
      have hact : (toppleOnFrom Λ ω u₀ (initConfig η) (List.replicate r x) x).IsActive := by
        rw [htop, restrictConfig_apply, ite_eq_left hxΛ, initConfig_isActive_iff]; omega
      have hstep : toppleOnFrom Λ ω u₀ (initConfig η) (x :: List.replicate r x) =
          restrictConfig Λ (initConfig η) := by
        rw [toppleOnFrom_cons, hflat, htop, restrictConfig_applyInstr_restrictConfig hxΛ,
          applyInstr_sleep, sleepTrans_of_two_le (by simpa [particleCount_initConfig] using hx2)]
      exact ⟨⟨hleg, hxΛ, hact⟩, hstep⟩
  rcases hsleep_run (ω.sleep x (m x)) le_rfl with ⟨hleg0, htop0⟩
  have hβ : β = x :: List.replicate (ω.sleep x (m x)) x := List.replicate_succ
  have hflat_m : flatInstr (ω.move x) (ω.sleep x)
      (u₀ x + wordOdom (List.replicate (ω.sleep x (m x)) x) x) = .move y := by
    rw [hu₀ x, wordOdom_replicate, ite_eq_left rfl, ← hmove]
    exact flatInstr_blockStart_add_eq_move (ω.move x) (ω.sleep x) (m x)
  have hact0 :
      (toppleOnFrom Λ ω u₀ (initConfig η) (List.replicate (ω.sleep x (m x)) x) x).IsActive := by
    rw [htop0, restrictConfig_apply, ite_eq_left hxΛ, initConfig_isActive_iff]; omega
  have htop_final : toppleOnFrom Λ ω u₀ (initConfig η) β =
      restrictConfig Λ (initConfig (greedyStepConfig Λ x y η)) := by
    rw [hβ, toppleOnFrom_cons, hflat_m, htop0, restrictConfig_applyInstr_restrictConfig hxΛ,
      applyInstr_move]
    ext z; by_cases hzΛ : z ∈ Λ
    · rw [restrictConfig_apply, ite_eq_left hzΛ, restrictConfig_apply, ite_eq_left hzΛ]
      by_cases hzx : z = x
      · subst hzx; by_cases hyx : y = z
        · subst hyx; rw [moveTrans_self_of_isActive (by rw [initConfig_isActive_iff]; omega)]
          simp [greedyStepConfig]
        · rw [moveTrans_apply_self (Ne.symm hyx)]
          simp only [initConfig_apply, greedyStepConfig, ↓reduceIte, hyx]
          cases hηz : η z with
          | zero => omega
          | succ n => cases n with | zero => omega | succ _ => simp
      · by_cases hzy : z = y
        · subst hzy; rw [moveTrans_apply_target (Ne.symm hzx)]
          simp only [initConfig_apply, greedyStepConfig, hzx, ↓reduceIte, hzΛ]; cases η z <;> rfl
        · rw [moveTrans_apply_of_ne hzx hzy]; simp [greedyStepConfig, hzx, hzy]
    · simp [restrictConfig_apply, hzΛ]
  refine ⟨by rw [hβ]; exact ⟨hleg0, hxΛ, hact0⟩, htop_final, fun z ↦ ?_⟩
  rw [wordOdom_replicate]
  by_cases hzx : z = x
  · subst hzx; rw [ite_eq_left rfl, Function.update_self, blockStart_succ, hu₀ z]
  · rw [ite_eq_right hzx, Function.update_of_ne hzx, hu₀ z, add_zero]

private lemma toppleOnFrom_restrict_eq {Λ : Finset V} {ω : ARWStack V} {u₀ : V → ℕ}
    {η : V → ARWState} (α : List V) :
    toppleOnFrom Λ ω u₀ (restrictConfig Λ η) α = toppleOnFrom Λ ω u₀ η α := by
  induction α with
  | nil => exact restrictConfig_idemp Λ η
  | cons _ _ ih => simp [ih]

private lemma isLegalSeqFrom_restrict_iff {Λ : Finset V} {ω : ARWStack V} {u₀ : V → ℕ}
    {η : V → ARWState} (α : List V) :
    IsLegalSeqFrom Λ ω u₀ (restrictConfig Λ η) α ↔ IsLegalSeqFrom Λ ω u₀ η α := by
  induction α with
  | nil => simp
  | cons _ _ ih => simp [ih, toppleOnFrom_restrict_eq]

private lemma greedyTraceEvent_sound {Λ : Finset V} {e : Fin Λ.card ≃ ↥Λ} :
    ∀ (w : List V) (η m ηf mf : V → ℕ) (ω : ARWStack V),
      greedyReplay Λ e η m w = some (ηf, mf) → ω ∈ greedyTraceEvent Λ e η m w →
      ∃ β : List V,
        IsLegalSeqFrom Λ ω (fun z ↦ blockStart (ω.sleep z) (m z)) (initConfig η) β ∧
        toppleOnFrom Λ ω (fun z ↦ blockStart (ω.sleep z) (m z)) (initConfig η) β =
          restrictConfig Λ (initConfig ηf) ∧
        ∀ z, blockStart (ω.sleep z) (m z) + wordOdom β z = blockStart (ω.sleep z) (mf z) := by
  intro w; induction w with
  | nil =>
    intro η m ηf mf ω hr _; simp only [greedyReplay] at hr
    cases hf : firstExcessSite Λ e η with
    | none => rw [hf] at hr; cases hr; exact ⟨[], trivial, rfl, fun z ↦ by simp [wordOdom_nil]⟩
    | some _ => rw [hf] at hr; simp at hr
  | cons y w ih =>
    intro η m ηf mf ω hr hω; simp only [greedyReplay, greedyTraceEvent] at hr hω
    cases hf : firstExcessSite Λ e η with
    | none => rw [hf] at hr; simp at hr
    | some x =>
      rw [hf] at hr hω
      rcases firstExcessSite_eq_some hf with ⟨hxΛ, hx2⟩
      rcases hω with ⟨hmove, hωw⟩
      rcases ih _ _ _ _ ω hr hωw with ⟨β₂, hleg₂, htop₂, hod₂⟩
      have hstep := greedyStepConfig_initConfig (Λ := Λ) hxΛ hx2
        (u₀ := fun z ↦ blockStart (ω.sleep z) (m z)) (fun _ ↦ rfl) hmove
      set β₁ := List.replicate (ω.sleep x (m x) + 1) x
      have hfun : (fun z ↦ blockStart (ω.sleep z) (m z) + wordOdom β₁ z) =
          fun z ↦ blockStart (ω.sleep z) (Function.update m x (m x + 1) z) :=
        funext hstep.2.2
      refine ⟨β₂ ++ β₁, ?_, ?_, fun z ↦ ?_⟩
      · rw [isLegalSeqFrom_append, hfun, hstep.2.1, isLegalSeqFrom_restrict_iff]
        exact ⟨hstep.1, hleg₂⟩
      · rw [toppleOnFrom_append, hfun, hstep.2.1, toppleOnFrom_restrict_eq]; exact htop₂
      · have h1 := hstep.2.2 z; have h2 := hod₂ z; rw [wordOdom_append]; omega

private lemma sum_update_succ {Λ : Finset V} {m : V → ℕ} {x : V} (hx : x ∈ Λ) :
    ∑ z ∈ Λ, Function.update m x (m x + 1) z = (∑ z ∈ Λ, m z) + 1 := by
  have h1 := Finset.add_sum_erase Λ (Function.update m x (m x + 1)) hx
  have h2 := Finset.add_sum_erase Λ m hx
  have h3 : ∑ z ∈ Λ.erase x, Function.update m x (m x + 1) z = ∑ z ∈ Λ.erase x, m z :=
    Finset.sum_congr rfl fun z hz ↦ Function.update_of_ne (Finset.ne_of_mem_erase hz) _ _
  rw [Function.update_self, h3] at h1; omega

private lemma exists_greedyReplay_of_stabilizesOn {Λ : Finset V} (e : Fin Λ.card ≃ ↥Λ)
    {ω : ARWStack V} {η₀ : V → ℕ} (hstab : StabilizesOn Λ ω (initConfig η₀)) :
    ∃ (w : List V) (ηf mf : V → ℕ),
      greedyReplay Λ e η₀ 0 w = some (ηf, mf) ∧ ω ∈ greedyTraceEvent Λ e η₀ 0 w := by
  let M : ℕ := ∑ z ∈ Λ, moveOdometer Λ η₀ ω z
  suffices ∀ (k : ℕ) (η m : V → ℕ) (α : List V),
      IsLegalSeq Λ ω (initConfig η₀) α →
      (∀ z, wordOdom α z = blockStart (ω.sleep z) (m z)) →
      toppleOn Λ ω (initConfig η₀) α = restrictConfig Λ (initConfig η) →
      (∀ z, m z ≤ moveOdometer Λ η₀ ω z) →
      M - (∑ z ∈ Λ, m z) ≤ k →
      ∃ (w : List V) (ηf mf : V → ℕ),
        greedyReplay Λ e η m w = some (ηf, mf) ∧ ω ∈ greedyTraceEvent Λ e η m w from
    this M η₀ 0 [] trivial (fun _ ↦ by simp [wordOdom_nil]) (by simp [toppleOn_nil])
      (fun _ ↦ Nat.zero_le _) (by simp)
  intro k; induction k with
  | zero =>
    intro η m α hα hm htop hm_le hk
    cases hf : firstExcessSite Λ e η with
    | none => exact ⟨[], η, m, by simp [greedyReplay, hf], by simp [greedyTraceEvent]⟩
    | some x =>
      rcases firstExcessSite_eq_some hf with ⟨hxΛ, hx2⟩
      have hstep := greedyStepConfig_initConfig (Λ := Λ) hxΛ hx2
        (u₀ := fun z ↦ blockStart (ω.sleep z) (m z)) (fun _ ↦ rfl) rfl
      set β₁ := List.replicate (ω.sleep x (m x) + 1) x
      have hleg_app : IsLegalSeq Λ ω (initConfig η₀) (β₁ ++ α) := by
        rw [isLegalSeq_append, funext hm, htop, isLegalSeqFrom_restrict_iff]
        exact ⟨hα, hstep.1⟩
      rcases hstab with ⟨γ, hγ⟩
      have hbi_le : blockIndex (ω.sleep x) (wordOdom (β₁ ++ α) x) ≤ moveOdometer Λ η₀ ω x := by
        rw [moveOdometer_eq_of_isStabilizingSeq hγ x]
        exact blockIndex_mono (ω.sleep x)
          (wordOdom_le_of_isLegalSeq_of_isStabilizingSeq Finset.Subset.rfl ω le_rfl hleg_app hγ x)
      have hmx_succ : m x + 1 ≤ moveOdometer Λ η₀ ω x := by
        have h1 : wordOdom (β₁ ++ α) x = blockStart (ω.sleep x) (m x + 1) := by
          rw [wordOdom_append, hm x, Nat.add_comm (wordOdom β₁ x)]; simpa using hstep.2.2 x
        rwa [h1, blockIndex_blockStart] at hbi_le
      have hsum_le : ∑ z ∈ Λ, Function.update m x (m x + 1) z ≤ M :=
        Finset.sum_le_sum fun z _ ↦ by
          by_cases hzx : z = x
          · subst hzx; rw [Function.update_self]; exact hmx_succ
          · rw [Function.update_of_ne hzx]; exact hm_le z
      have hsum_eq := sum_update_succ (m := m) hxΛ
      omega
  | succ k ih =>
    intro η m α hα hm htop hm_le hk
    cases hf : firstExcessSite Λ e η with
    | none => exact ⟨[], η, m, by simp [greedyReplay, hf], by simp [greedyTraceEvent]⟩
    | some x =>
      rcases firstExcessSite_eq_some hf with ⟨hxΛ, hx2⟩
      let y := ω.move x (m x)
      have hstep := greedyStepConfig_initConfig (Λ := Λ) hxΛ hx2
        (u₀ := fun z ↦ blockStart (ω.sleep z) (m z)) (fun _ ↦ rfl) (rfl : ω.move x (m x) = y)
      set β₁ := List.replicate (ω.sleep x (m x) + 1) x
      have hleg_app : IsLegalSeq Λ ω (initConfig η₀) (β₁ ++ α) := by
        rw [isLegalSeq_append, funext hm, htop, isLegalSeqFrom_restrict_iff]; exact ⟨hα, hstep.1⟩
      have htop_app : toppleOn Λ ω (initConfig η₀) (β₁ ++ α) =
          restrictConfig Λ (initConfig (greedyStepConfig Λ x y η)) := by
        rw [toppleOn_append, funext hm, htop, toppleOnFrom_restrict_eq]; exact hstep.2.1
      have hm_app : ∀ z, wordOdom (β₁ ++ α) z =
          blockStart (ω.sleep z) (Function.update m x (m x + 1) z) := fun z ↦ by
        rw [wordOdom_append, hm z, Nat.add_comm (wordOdom β₁ z)]; exact hstep.2.2 z
      rcases hstab with ⟨γ, hγ⟩
      have hm_le' : ∀ z, Function.update m x (m x + 1) z ≤ moveOdometer Λ η₀ ω z := fun z ↦ by
        by_cases hzx : z = x
        · subst hzx; rw [Function.update_self, moveOdometer_eq_of_isStabilizingSeq hγ z]
          have h2 := blockIndex_mono (ω.sleep z)
            (wordOdom_le_of_isLegalSeq_of_isStabilizingSeq Finset.Subset.rfl ω le_rfl hleg_app hγ z)
          rwa [hm_app z, Function.update_self, blockIndex_blockStart] at h2
        · rw [Function.update_of_ne hzx]; exact hm_le z
      have hsum_eq := sum_update_succ (m := m) hxΛ
      rcases ih (greedyStepConfig Λ x y η) (Function.update m x (m x + 1)) (β₁ ++ α)
          hleg_app hm_app htop_app hm_le' (by omega) with ⟨w, ηf, mf, hr, hωw⟩
      exact ⟨y :: w, ηf, mf, by simp [greedyReplay, hf, hr], by simp [greedyTraceEvent, hf, hωw, y]⟩

private lemma exists_greedyReplay_support_of_stabilizesOn {adj : V → Finset V} {Λ : Finset V}
    (e : Fin Λ.card ≃ ↥Λ) {ω : ARWStack V} {η₀ : V → ℕ}
    (hadj : ∀ x ∈ Λ, ∀ k : ℕ, ω.move x k ∈ adj x) (hstab : StabilizesOn Λ ω (initConfig η₀)) :
    let S : Finset V := Λ ∪ Λ.biUnion adj
    ∃ (ws : List ↥S) (ηf mf : V → ℕ),
      greedyReplay Λ e η₀ 0 (ws.map Subtype.val) = some (ηf, mf) ∧
        ω ∈ greedyTraceEvent Λ e η₀ 0 (ws.map Subtype.val) := by
  intro S
  rcases exists_greedyReplay_of_stabilizesOn e hstab with ⟨w, ηf, mf, hr, hω⟩
  have hwS : ∀ z ∈ w, z ∈ S := by
    suffices ∀ (u : List V) (η m : V → ℕ), greedyReplay Λ e η m u = some (ηf, mf) →
        ω ∈ greedyTraceEvent Λ e η m u → ∀ z ∈ u, z ∈ S from this w η₀ 0 hr hω
    intro u; induction u with
    | nil => intro _ _ _ _ _ hz; nomatch hz
    | cons y u ih =>
      intro η m hru hωu z hz; simp only [greedyReplay, greedyTraceEvent] at hru hωu
      cases hf : firstExcessSite Λ e η with
      | none => rw [hf] at hru; simp at hru
      | some x =>
        rw [hf] at hru hωu; have hxΛ : x ∈ Λ := (firstExcessSite_eq_some hf).1
        rcases List.mem_cons.mp hz with rfl | hzu
        · rw [← hωu.1]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hxΛ, hadj x hxΛ (m x)⟩)
        · exact ih _ _ hru hωu.2 z hzu
  rcases exists_list_subtype_map hwS with ⟨ws, rfl⟩
  exact ⟨ws, ηf, mf, hr, hω⟩

end GreedyCore

section TruncationTheorems

variable {V : Type*} [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **ENNReal arbitrary-set truncation theorem**: if `Λ` has escape paths under `adj`, every `adj x`
is nonempty, and `(arwStackMeasure adj lam) {ω | totalSleepingCount Λ ζ₀ ω ∈ A} ≤ B` for every
unit-bounded configuration `ζ₀` (`∀ x ∈ Λ, ζ₀ x ≤ 1`), then the same bound `B` holds for EVERY
initial configuration `η₀ : V → ℕ`. -/
theorem measure_totalSleepingCount_mem_le_of_unit_bound {adj : V → Finset V} {Λ : Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam : ℝ)
    (A : Set ℕ) (B : ℝ≥0∞)
    (hB : ∀ ζ₀ : V → ℕ, (∀ x ∈ Λ, ζ₀ x ≤ 1) →
      arwStackMeasure adj lam {ω | totalSleepingCount Λ ζ₀ ω ∈ A} ≤ B)
    (η₀ : V → ℕ) :
    arwStackMeasure adj lam {ω | totalSleepingCount Λ η₀ ω ∈ A} ≤ B := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  let μ : Measure (ARWStack V) := arwStackMeasure adj lam
  let e : Fin Λ.card ≃ ↥Λ := (Λ.equivFin).symm
  let S : Finset V := Λ ∪ Λ.biUnion adj
  let good (ws : List ↥S) : Prop := (greedyReplay Λ e η₀ 0 (ws.map Subtype.val)).isSome
  have hgood_extract : ∀ ws : {ws : List ↥S // good ws},
      ∃ p : (V → ℕ) × (V → ℕ), greedyReplay Λ e η₀ 0 (ws.val.map Subtype.val) = some p :=
    fun ws ↦ Option.isSome_iff_exists.mp ws.property
  choose p hp using hgood_extract
  let E : {ws : List ↥S // good ws} → Set (ARWStack V) := fun ws ↦
    greedyTraceEvent Λ e η₀ 0 (ws.val.map Subtype.val)
  have hE_meas : ∀ ws, MeasurableSet (E ws) := fun ws ↦
    (measurable_movePrefix Λ (p ws).2).comap_le _
      (greedyTraceEvent_comap_movePrefix (ws.val.map Subtype.val) η₀ 0 (p ws).1 (p ws).2 (hp ws))
  have hE_disj : Pairwise (fun i j ↦ Disjoint (E i) (E j)) := fun ws₁ ws₂ hne ↦
    greedyTraceEvent_disjoint _ _ η₀ 0 _ _ _ _ (hp ws₁) (hp ws₂) fun heq ↦
      hne (Subtype.ext (List.map_injective_iff.mpr Subtype.val_injective heq))
  have hE_ae : ∀ᵐ ω ∂μ, ω ∈ ⋃ ws, E ws := by
    filter_upwards [ae_forall_move_mem_adj_finset hadj lam Λ,
      ae_stabilizesOn_arwStackMeasure hadj hEsc lam η₀] with ω hmem hstab
    rcases exists_greedyReplay_support_of_stabilizesOn e hmem hstab with ⟨ws, ηf, mf, hr, hω⟩
    exact Set.mem_iUnion.mpr ⟨⟨ws, Option.isSome_iff_exists.mpr ⟨(ηf, mf), hr⟩⟩, hω⟩
  have hE_univ : μ (⋃ ws, E ws) = 1 := by
    have hcompl : μ (⋃ ws, E ws)ᶜ = 0 := ae_iff.mp hE_ae
    have h1 := measure_compl (MeasurableSet.iUnion hE_meas) (measure_ne_top μ _)
    rw [measure_univ, hcompl] at h1
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h1.symm)
  let Target : Set (ARWStack V) := {ω | totalSleepingCount Λ η₀ ω ∈ A}
  have hTarget_meas : MeasurableSet Target :=
    (measurable_totalSleepingCount Λ η₀) MeasurableSet.of_discrete
  have hTarget_le : μ Target ≤ μ (Target ∩ ⋃ ws, E ws) := measure_mono_ae <| by
    filter_upwards [hE_ae] with ω hω hT; exact ⟨hT, hω⟩
  have hterm : ∀ ws : {ws : List ↥S // good ws}, μ (Target ∩ E ws) ≤ μ (E ws) * B := by
    intro ws
    let ηf := (p ws).1; let mf := (p ws).2
    let Target' : Set (ARWStack V) := {ω | totalSleepingCount Λ ηf ω ∈ A}
    have hTarget'_meas : MeasurableSet Target' :=
      (measurable_totalSleepingCount Λ ηf) MeasurableSet.of_discrete
    have hunit : ∀ x ∈ Λ, ηf x ≤ 1 := (greedyReplay_unit_and_le _ η₀ 0 ηf mf (hp ws)).1
    have hEq_inter : Target ∩ E ws = E ws ∩ shiftStack mf ⁻¹' Target' := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Target, Target']
      have hbridge : ∀ hωE : ω ∈ E ws,
          totalSleepingCount Λ η₀ ω = totalSleepingCount Λ ηf (shiftStack mf ω) := fun hωE ↦ by
        rcases greedyTraceEvent_sound _ η₀ 0 ηf mf ω (hp ws) hωE with ⟨β, hleg, htop, hod⟩
        have hzero : (fun z : V ↦ blockStart (ω.sleep z) ((0 : V → ℕ) z)) = (0 : V → ℕ) :=
          funext fun _ ↦ blockStart_zero _
        rw [hzero] at hleg htop
        exact totalSleepingCount_shiftStack_eq
          ((isLegalSeqFrom_zero Λ ω (initConfig η₀) β).mp hleg)
          (fun z ↦ by simpa using hod z)
          (by simpa only [toppleOnFrom_zero] using htop)
      exact ⟨fun ⟨hT, hωE⟩ ↦ ⟨hωE, by rwa [← hbridge hωE]⟩,
        fun ⟨hωE, hT'⟩ ↦ ⟨by rwa [hbridge hωE], hωE⟩⟩
    have hind : IndepFun (movePrefix Λ mf) (shiftStack mf) μ :=
      indepFun_movePrefix_shiftStack hadj lam Λ mf
    rcases greedyTraceEvent_comap_movePrefix _ η₀ 0 ηf mf (hp ws) with ⟨U, hU, hEU⟩
    have hEU' : movePrefix Λ mf ⁻¹' U = E ws := hEU
    have hprod := hind.measure_inter_preimage_eq_mul U Target' hU hTarget'_meas
    have hmp : μ (shiftStack mf ⁻¹' Target') = μ Target' :=
      (measurePreserving_shiftStack hadj lam mf).measure_preimage hTarget'_meas.nullMeasurableSet
    rw [hEq_inter, ← hEU', hprod, hEU', hmp]
    exact mul_le_mul_right (hB ηf hunit) _
  calc μ Target ≤ μ (Target ∩ ⋃ ws, E ws) := hTarget_le
    _ = μ (⋃ ws, Target ∩ E ws) := by rw [Set.inter_iUnion]
    _ = ∑' ws, μ (Target ∩ E ws) := measure_iUnion
          (fun _ _ hij ↦ (hE_disj hij).mono Set.inter_subset_right Set.inter_subset_right)
          fun ws ↦ hTarget_meas.inter (hE_meas ws)
    _ ≤ ∑' ws, μ (E ws) * B := tsum_le_tsum hterm
    _ = (∑' ws, μ (E ws)) * B := ENNReal.tsum_mul_right
    _ = μ (⋃ ws, E ws) * B := by rw [← measure_iUnion hE_disj hE_meas]
    _ = 1 * B := by rw [hE_univ]
    _ = B := one_mul B

/-- **ENNReal upper-tail truncation theorem**: if `Λ` has escape paths under `adj`, every `adj x`
is nonempty, and `(arwStackMeasure adj lam) {ω | t ≤ (totalSleepingCount Λ ζ₀ ω : ℝ)} ≤ B` for
every initial configuration `ζ₀` with `∑ x ∈ Λ, ζ₀ x ≤ Λ.card`, then the same bound `B` holds for
EVERY initial configuration `η₀ : V → ℕ`. -/
theorem measure_totalSleepingCount_ge_le_of_card_bound {adj : V → Finset V} {Λ : Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam t : ℝ) (B : ℝ≥0∞)
    (hB : ∀ ζ₀ : V → ℕ, ∑ x ∈ Λ, ζ₀ x ≤ Λ.card →
      arwStackMeasure adj lam {ω | t ≤ (totalSleepingCount Λ ζ₀ ω : ℝ)} ≤ B)
    (η₀ : V → ℕ) :
    arwStackMeasure adj lam {ω | t ≤ (totalSleepingCount Λ η₀ ω : ℝ)} ≤ B :=
  measure_totalSleepingCount_mem_le_of_unit_bound hadj hEsc lam {n : ℕ | t ≤ (n : ℝ)} B
    (fun ζ₀ hζ₀ ↦ hB ζ₀ ((Finset.sum_le_sum fun x hx ↦ hζ₀ x hx).trans (by simp))) η₀

/-- **Real-valued arbitrary-set truncation theorem**: if `Λ` has escape paths under `adj`, every
`adj x` is nonempty, and `(arwStackMeasure adj lam).real {ω | totalSleepingCount Λ ζ₀ ω ∈ A} ≤ B`
for every initial configuration `ζ₀` with `∑ x ∈ Λ, ζ₀ x ≤ Λ.card`, then the same bound `B` holds
for EVERY initial configuration `η₀ : V → ℕ`. -/
theorem measureReal_totalSleepingCount_mem_le_of_card_bound {adj : V → Finset V} {Λ : Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam : ℝ) (A : Set ℕ) (B : ℝ)
    (hB : ∀ ζ₀ : V → ℕ, ∑ x ∈ Λ, ζ₀ x ≤ Λ.card →
      (arwStackMeasure adj lam).real {ω | totalSleepingCount Λ ζ₀ ω ∈ A} ≤ B)
    (η₀ : V → ℕ) :
    (arwStackMeasure adj lam).real {ω | totalSleepingCount Λ η₀ ω ∈ A} ≤ B := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  have hB0 : 0 ≤ B := measureReal_nonneg.trans (hB (fun _ ↦ 0) (by simp))
  have hENN : arwStackMeasure adj lam {ω | totalSleepingCount Λ η₀ ω ∈ A} ≤ ENNReal.ofReal B := by
    refine measure_totalSleepingCount_mem_le_of_unit_bound hadj hEsc lam A (ENNReal.ofReal B)
      (fun ζ₀ hζ₀ ↦ ?_) η₀
    have hle := hB ζ₀ ((Finset.sum_le_sum fun x hx ↦ hζ₀ x hx).trans (by simp))
    rw [measureReal_def] at hle
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal hle)
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN).trans_eq (ENNReal.toReal_ofReal hB0)

/-- **Real-valued upper-tail truncation theorem**: if `Λ` has escape paths under `adj`, every
`adj x` is nonempty, and
`(arwStackMeasure adj lam).real {ω | t ≤ (totalSleepingCount Λ ζ₀ ω : ℝ)} ≤ B` for every initial
configuration `ζ₀` with `∑ x ∈ Λ, ζ₀ x ≤ Λ.card`, then the same bound `B` holds for EVERY initial
configuration `η₀ : V → ℕ`. -/
theorem measureReal_totalSleepingCount_ge_le_of_card_bound {adj : V → Finset V} {Λ : Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam t B : ℝ)
    (hB : ∀ ζ₀ : V → ℕ, ∑ x ∈ Λ, ζ₀ x ≤ Λ.card →
      (arwStackMeasure adj lam).real {ω | t ≤ (totalSleepingCount Λ ζ₀ ω : ℝ)} ≤ B)
    (η₀ : V → ℕ) :
    (arwStackMeasure adj lam).real {ω | t ≤ (totalSleepingCount Λ η₀ ω : ℝ)} ≤ B :=
  measureReal_totalSleepingCount_mem_le_of_card_bound hadj hEsc lam {n : ℕ | t ≤ (n : ℝ)} B hB η₀

end TruncationTheorems

end Truncation

/-! ### 2. Non-vacuity witness on `latticeBox 2 0` -/

section Witness

/-- Non-vacuity witness on the single-site `2`-dimensional box `latticeBox 2 0 = {0}` at sleep
rate `lam = 1`: `(arwStackMeasure (latticeNeighbors 2) 1)` stabilizes a.s. from any configuration,
every configuration with `≤ 1` particle sleeps at `0` with probability `1 / 2`, and truncation
transfers the tail bound `≤ 1 / 2` to `η₀ ≡ 5` (total mass `5 > 1 = (latticeBox 2 0).card`). -/
theorem exists_nontrivial_arw_truncation_witness :
    HasEscapePaths (latticeNeighbors 2) (latticeBox 2 0) ∧
      (∀ᵐ ω ∂arwStackMeasure (latticeNeighbors 2) 1,
        StabilizesOn (latticeBox 2 0) ω (initConfig fun _ ↦ 5)) ∧
      (arwStackMeasure (latticeNeighbors 2) 1).real
        {ω | (1 : ℝ) ≤ (totalSleepingCount (latticeBox 2 0) (fun _ ↦ 5) ω : ℝ)} ≤ 1 / 2 := by
  have hadj := latticeNeighbors_nonempty 2
  have _ := isProbabilityMeasure_arwStackMeasure hadj 1
  have hEsc := hasEscapePaths_latticeBox 2 0
  have hbox : latticeBox 2 0 = ({0} : Finset (Fin 2 → ℤ)) := by ext x; simp [mem_latticeBox_iff]
  refine ⟨hEsc, ae_stabilizesOn_latticeBox 2 0 1 _, ?_⟩
  refine measureReal_totalSleepingCount_ge_le_of_card_bound hadj hEsc 1 1 (1 / 2)
    (fun ζ₀ hζ₀ ↦ ?_) _
  rw [hbox, Finset.sum_singleton, Finset.card_singleton] at hζ₀
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hζ₀ with h0 | h1
  · have hzero : ∀ ω : ARWStack (Fin 2 → ℤ), totalSleepingCount (latticeBox 2 0) ζ₀ ω = 0 := by
      intro ω
      have hstab : IsStabilizingSeq (latticeBox 2 0) ω (initConfig ζ₀) [] :=
        ⟨trivial, fun x hx ↦ by
          rw [hbox, Finset.mem_singleton] at hx; subst hx
          simp [toppleOn_nil, restrictConfig_apply, h0]⟩
      rw [totalSleepingCount_def, hbox, Finset.sum_singleton, ← hbox,
        sleepField_eq_of_isStabilizingSeq hstab 0,
        toppleOn_nil, restrictConfig_apply, ite_eq_left (zero_mem_latticeBox 2 0),
        initConfig_apply, h0]; rfl
    have hempty : {ω : ARWStack (Fin 2 → ℤ) |
        (1 : ℝ) ≤ (totalSleepingCount (latticeBox 2 0) ζ₀ ω : ℝ)} = ∅ := by
      ext ω; simp [hzero ω]
    rw [hempty, measureReal_empty]; norm_num
  · have hsub_ae : {ω : ARWStack (Fin 2 → ℤ) |
        (1 : ℝ) ≤ (totalSleepingCount (latticeBox 2 0) ζ₀ ω : ℝ)} ≤ᵐ[
          arwStackMeasure (latticeNeighbors 2) 1]
        {ω : ARWStack (Fin 2 → ℤ) | sleepInd ω.sleep 0 0 = 1} := by
      filter_upwards [ae_forall_move_mem_adj_finset hadj 1 (latticeBox 2 0)] with ω hmem hω
      have hge1 : 1 ≤ totalSleepingCount (latticeBox 2 0) ζ₀ ω := by exact_mod_cast hω
      have hsf1 : 1 ≤ sleepField (latticeBox 2 0) ζ₀ ω 0 := by
        simpa [totalSleepingCount_def, hbox] using hge1
      have hle_ind := sleepField_le_sleepInd (latticeBox 2 0) ζ₀ ω 0
      have hmo : moveOdometer (latticeBox 2 0) ζ₀ ω 0 = 0 := by
        by_cases hstab : StabilizesOn (latticeBox 2 0) ω (initConfig ζ₀)
        · have hmb := mass_balance_interior_unfiltered hstab (zero_mem_latticeBox 2 0)
          have hsum : ∑ y ∈ latticeBox 2 0,
              stepCount ω.move y 0 (moveOdometer (latticeBox 2 0) ζ₀ ω y) =
              stepCount ω.move 0 0 (moveOdometer (latticeBox 2 0) ζ₀ ω 0) := by
            rw [hbox, Finset.sum_singleton, ← hbox]
          have hne0 : ∀ k : ℕ, ω.move 0 k ≠ 0 := fun k hk ↦ by
            have hm := hmem 0 (zero_mem_latticeBox 2 0) k
            rw [hk] at hm
            exact self_not_mem_latticeNeighbors (0 : Fin 2 → ℤ) hm
          have hstep0 : stepCount ω.move 0 0 (moveOdometer (latticeBox 2 0) ζ₀ ω 0) = 0 :=
            stepCount_eq_zero_of_forall_ne ω.move fun k _ ↦ hne0 k
          rw [hsum, hstep0, h1] at hmb
          omega
        · rw [sleepField_of_not_stabilizesOn hstab 0] at hsf1; omega
      rw [hmo] at hle_ind
      exact le_antisymm (sleepInd_le_one _ _ _) (hsf1.trans hle_ind)
    have hle_m : (arwStackMeasure (latticeNeighbors 2) 1).real
        {ω : ARWStack (Fin 2 → ℤ) |
          (1 : ℝ) ≤ (totalSleepingCount (latticeBox 2 0) ζ₀ ω : ℝ)} ≤
        (arwStackMeasure (latticeNeighbors 2) 1).real
          {ω : ARWStack (Fin 2 → ℤ) | sleepInd ω.sleep 0 0 = 1} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
    rw [measureReal_sleepInd_eq_one hadj zero_le_one (x := (0 : Fin 2 → ℤ)) 0] at hle_m
    exact hle_m.trans_eq (by norm_num)

end Witness

end ProbabilityTheory
