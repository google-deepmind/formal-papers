/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.Abelian
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.StackMeasure
public import PaperLib.Probability.RandomWalk.DirectionHitCount
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

import Mathlib.Data.List.Chain

/-!
# Measurability and Almost-Sure Stabilization for Finite-Volume ARW

This module establishes measurability of finite-volume activated random walk (ARW) observables on
an arbitrary vertex type `V` (without `[Countable V]`) and proves almost-sure stabilization under
`arwStackMeasure` whenever every site in `Λ` admits a directed escape path to `V \ Λ`.

## Main declarations

- **Measurability on finite `Λ : Finset V`**: `measurable_blockStart`, `measurable_blockIndex`,
  `measurable_stepCount`, `measurable_toppleOn_apply`, `measurable_toppleOn`,
  `measurableSet_isLegalSeq`, `measurableSet_isStabilizingSeq`, `measurableSet_stabilizesOn`,
  `measurable_leastActionFlatOdometer`, `measurable_leastActionMoveOdometer`,
  `measurable_flatOdometer`, `measurable_moveOdometer`, `measurable_terminalConfig_apply`,
  `measurable_terminalConfig`, `measurable_sleepField`, `measurable_totalSleepingCount`,
  `measurable_exitCount`.
- **Escape paths and almost-sure stabilization**: `HasEscapePaths`, `hasEscapePaths_def`,
  `hasEscapePaths_empty`, `hasEscapePaths_iff_exists_dist`, `exists_escape_dist_dir`,
  `hasEscapePaths_latticeBox`, `tendsto_stepCount_iff_forall_exists`,
  `stabilizesOn_of_forall_exists_stepCount`, `stabilizesOn_of_tendsto_stepCount`,
  `ae_stabilizesOn_arwStackMeasure`, `ae_stabilizesOn_latticeBox`.
- **Non-vacuity witness**: `exists_nontrivial_arw_stabilization_witness` on `latticeBox 2 0`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Measurability of finite-volume ARW observables -/

section Measurability

/-- Lift a list whose elements lie in a finset `Λ` to a list over `↥Λ`. -/
theorem exists_list_subtype_map {V : Type*} {Λ : Finset V} {α : List V}
    (h : ∀ x ∈ α, x ∈ Λ) : ∃ γ : List ↥Λ, γ.map Subtype.val = α := by
  induction α with
  | nil => exact ⟨[], rfl⟩
  | cons x _ ih =>
    rcases ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy)) with ⟨γ, rfl⟩
    exact ⟨⟨x, h x List.mem_cons_self⟩ :: γ, rfl⟩

private lemma flatInstr_eq_move_of_not_sleep {V : Type*} (ξ₀ : ℕ → V) (g₀ : ℕ → ℕ) (t : ℕ)
    (h : flatInstr ξ₀ g₀ t ≠ .sleep) :
    flatInstr ξ₀ g₀ t = .move (ξ₀ (blockIndex g₀ t)) := by
  have hlt := lt_blockStart_blockIndex_succ g₀ t; rw [blockStart_succ] at hlt
  have hge : ¬ t < blockStart g₀ (blockIndex g₀ t) + g₀ (blockIndex g₀ t) :=
    fun h' ↦ h ((flatInstr_eq_sleep_iff ξ₀ g₀ t).mpr h')
  exact (flatInstr_eq_move_iff ξ₀ g₀ t _).mpr ⟨by omega, rfl⟩

private lemma natCast_le_leastActionFlatOdometer_iff {V : Type*} [DecidableEq V] (Λ : Finset V)
    (η₀ : V → ARWState) (ω : ARWStack V) (x : V) (k : ℕ) :
    (k : ℕ∞) ≤ leastActionFlatOdometer Λ η₀ ω x ↔
      k = 0 ∨ ∃ γ : List ↥Λ, IsLegalSeq Λ ω η₀ (γ.map Subtype.val) ∧
        k ≤ wordOdom (γ.map Subtype.val) x := by
  constructor
  · intro hk; cases k with
    | zero => exact Or.inl rfl
    | succ n =>
      right; by_contra hno; push Not at hno
      have hle : leastActionFlatOdometer Λ η₀ ω x ≤ (n : ℕ∞) := iSup₂_le fun α hα ↦ by
        rcases exists_list_subtype_map (fun _ hz ↦ mem_of_isLegalSeq hα hz) with ⟨γ, rfl⟩
        exact ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp (hno γ hα))
      exact absurd (ENat.natCast_le_natCast.mp (hk.trans hle)) (by omega)
  · rintro (rfl | ⟨γ, hγ, hk⟩)
    · exact bot_le
    · exact (ENat.natCast_le_natCast.mpr hk).trans
        (le_iSup₂ (f := fun α _ ↦ (wordOdom α x : ℕ∞)) (γ.map Subtype.val) hγ)

private lemma natCast_le_leastActionMoveOdometer_iff {V : Type*} [DecidableEq V] (Λ : Finset V)
    (η₀ : V → ARWState) (ω : ARWStack V) (x : V) (k : ℕ) :
    (k : ℕ∞) ≤ leastActionMoveOdometer Λ η₀ ω x ↔
      k = 0 ∨ ∃ γ : List ↥Λ, IsLegalSeq Λ ω η₀ (γ.map Subtype.val) ∧
        k ≤ blockIndex (ω.sleep x) (wordOdom (γ.map Subtype.val) x) := by
  constructor
  · intro hk; cases k with
    | zero => exact Or.inl rfl
    | succ n =>
      right; by_contra hno; push Not at hno
      have hle : leastActionMoveOdometer Λ η₀ ω x ≤ (n : ℕ∞) := iSup₂_le fun α hα ↦ by
        rcases exists_list_subtype_map (fun _ hz ↦ mem_of_isLegalSeq hα hz) with ⟨γ, rfl⟩
        exact ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp (hno γ hα))
      exact absurd (ENat.natCast_le_natCast.mp (hk.trans hle)) (by omega)
  · rintro (rfl | ⟨γ, hγ, hk⟩)
    · exact bot_le
    · exact (ENat.natCast_le_natCast.mpr hk).trans
        (le_iSup₂ (f := fun α _ ↦ (blockIndex (ω.sleep x) (wordOdom α x) : ℕ∞))
          (γ.map Subtype.val) hγ)

section PureMeasurable

variable {V : Type*} [MeasurableSpace V]

private lemma measurable_move_eval (x : V) (k : ℕ) :
    Measurable (fun ω : ARWStack V ↦ ω.move x k) :=
  (measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_move)

private lemma measurable_sleep_eval (x : V) (k : ℕ) :
    Measurable (fun ω : ARWStack V ↦ ω.sleep x k) :=
  (measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_sleep)

private lemma measurable_of_discrete_countable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable α] {f : Ω → α}
    (hf : ∀ a : α, MeasurableSet {ω | f ω = a}) : Measurable f := fun s _ ↦ by
  rw [show f ⁻¹' s = ⋃ a : {a // a ∈ s}, {ω | f ω = a.val} by ext ω; simp]
  exact MeasurableSet.iUnion fun a ↦ hf a.val

private lemma measurable_eval_nat {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α] {f : Ω → ℕ → α} {M : Ω → ℕ}
    (hf : ∀ n, Measurable (fun ω ↦ f ω n)) (hM : Measurable M) :
    Measurable (fun ω ↦ f ω (M ω)) :=
  measurable_of_discrete_countable fun a ↦ by
    rw [show {ω | f ω (M ω) = a} = ⋃ n : ℕ, {ω | M ω = n} ∩ {ω | f ω n = a} by ext ω; simp]
    exact MeasurableSet.iUnion fun n ↦
      (hM (measurableSet_singleton n)).inter ((hf n) (measurableSet_singleton a))

private lemma measurableSet_eval_eq [MeasurableSingletonClass V] {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℕ → V} {M : Ω → ℕ} (hf : ∀ n, Measurable (fun ω ↦ f ω n)) (hM : Measurable M)
    (y : V) : MeasurableSet {ω | f ω (M ω) = y} := by
  rw [show {ω | f ω (M ω) = y} = ⋃ n : ℕ, {ω | M ω = n} ∩ {ω | f ω n = y} by ext ω; simp]
  exact MeasurableSet.iUnion fun n ↦
    (hM (measurableSet_singleton n)).inter ((hf n) (measurableSet_singleton y))

private lemma measurable_enat_of_le {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℕ∞}
    (hf : ∀ k : ℕ, MeasurableSet {ω | (k : ℕ∞) ≤ f ω}) : Measurable f :=
  measurable_of_discrete_countable fun a ↦ match a with
    | ⊤ => by
      have h : {ω | f ω = ⊤} = ⋂ k : ℕ, {ω | (k : ℕ∞) ≤ f ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun htop k ↦ htop ▸ le_top, fun hall ↦ by
          cases hv : f ω with
          | top => rfl
          | coe n =>
            have := hall (n + 1); rw [hv] at this
            exact absurd (ENat.natCast_le_natCast.mp this) (by omega)⟩
      rw [h]; exact MeasurableSet.iInter hf
    | (n : ℕ) => by
      have h : {ω | f ω = (n : ℕ∞)} =
          {ω | (n : ℕ∞) ≤ f ω} \ {ω | ((n + 1 : ℕ) : ℕ∞) ≤ f ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
        cases hv : f ω with
        | top => simp
        | coe m => simp only [ENat.natCast_inj, ENat.natCast_le_natCast]; omega
      rw [h]; exact (hf n).diff (hf (n + 1))

/-- The `m`-th block start index `blockStart (ω.sleep x) m` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_blockStart (x : V) (m : ℕ) :
    Measurable (fun ω : ARWStack V ↦ blockStart (ω.sleep x) m) := by
  induction m with
  | zero => simpa only [blockStart_zero] using measurable_const
  | succ m ih =>
    rw [show (fun ω : ARWStack V ↦ blockStart (ω.sleep x) (m + 1)) =
        fun ω ↦ blockStart (ω.sleep x) m + (ω.sleep x m + 1) from
      funext fun ω ↦ blockStart_succ (ω.sleep x) m]
    exact ih.add ((measurable_sleep_eval x m).add measurable_const)

/-- The block index `blockIndex (ω.sleep x) t` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_blockIndex (x : V) (t : ℕ) :
    Measurable (fun ω : ARWStack V ↦ blockIndex (ω.sleep x) t) :=
  measurable_of_discrete_countable fun m ↦ by
    rw [show {ω : ARWStack V | blockIndex (ω.sleep x) t = m} =
        ((fun ω ↦ blockStart (ω.sleep x) m) ⁻¹' Set.Iic t) ∩
          ((fun ω ↦ blockStart (ω.sleep x) (m + 1)) ⁻¹' Set.Ioi t) by
      ext ω; simp [blockIndex_eq_iff]]
    exact ((measurable_blockStart x m) MeasurableSet.of_discrete).inter
      ((measurable_blockStart x (m + 1)) MeasurableSet.of_discrete)

end PureMeasurable

variable {V : Type*} [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The step count `stepCount ω.move x y m` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_stepCount (x y : V) (m : ℕ) :
    Measurable (fun ω : ARWStack V ↦ stepCount ω.move x y m) := by
  induction m with
  | zero => simpa only [stepCount_zero] using measurable_const
  | succ m ih =>
    rw [show (fun ω : ARWStack V ↦ stepCount ω.move x y (m + 1)) =
        fun ω ↦ stepCount ω.move x y m + if ω.move x m = y then 1 else 0 from
      funext fun ω ↦ stepCount_succ ω.move x y m]
    exact ih.add (measurable_const.ite
      ((measurableSet_singleton y).preimage (measurable_move_eval x m)) measurable_const)

/-- Single-site evaluation of `toppleOn Λ · η₀ α` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_toppleOn_apply (Λ : Finset V) (η₀ : V → ARWState) (α : List V) (z : V) :
    Measurable (fun ω : ARWStack V ↦ toppleOn Λ ω η₀ α z) := by
  induction α generalizing z with
  | nil => simpa only [toppleOn_nil] using measurable_const
  | cons x β ih =>
    by_cases hz : z ∈ Λ
    · let t : ℕ := wordOdom β x
      let b : ARWStack V → ℕ := fun ω ↦ blockIndex (ω.sleep x) t
      have hb : Measurable b := measurable_blockIndex x t
      have hS : MeasurableSet {ω : ARWStack V | flatInstr (ω.move x) (ω.sleep x) t = .sleep} := by
        rw [show {ω : ARWStack V | flatInstr (ω.move x) (ω.sleep x) t = .sleep} =
            (fun ω ↦ blockStart (ω.sleep x) (b ω) + ω.sleep x (b ω)) ⁻¹' Set.Ioi t by
          ext ω; exact flatInstr_eq_sleep_iff (ω.move x) (ω.sleep x) t]
        exact ((measurable_eval_nat (measurable_blockStart x) hb).add
          (measurable_eval_nat (measurable_sleep_eval x) hb)) MeasurableSet.of_discrete
      have hH : MeasurableSet {ω : ARWStack V | ω.move x (b ω) = z} :=
        measurableSet_eval_eq (measurable_move_eval x) hb z
      have hpair : Measurable (fun ω : ARWStack V ↦
          (toppleOn Λ ω η₀ β x, toppleOn Λ ω η₀ β z)) :=
        (ih x).prodMk (ih z)
      let fSleep : ARWState × ARWState → ARWState := fun p ↦
        if z = x ∧ p.1 = .active 0 then .sleepy else p.2
      let fHit : ARWState × ARWState → ARWState := fun p ↦
        (if z = x then p.1.subActive else p.2).addActive
      let fMiss : ARWState × ARWState → ARWState := fun p ↦
        if z = x then p.1.subActive else p.2
      have hEq : (fun ω : ARWStack V ↦ toppleOn Λ ω η₀ (x :: β) z) =
          fun ω ↦
            if flatInstr (ω.move x) (ω.sleep x) t = .sleep then
              fSleep (toppleOn Λ ω η₀ β x, toppleOn Λ ω η₀ β z)
            else if ω.move x (b ω) = z then
              fHit (toppleOn Λ ω η₀ β x, toppleOn Λ ω η₀ β z)
            else fMiss (toppleOn Λ ω η₀ β x, toppleOn Λ ω η₀ β z) := by
        funext ω; rw [toppleOn_cons, restrictConfig_apply, ite_eq_left hz]
        by_cases hs : flatInstr (ω.move x) (ω.sleep x) t = .sleep
        · simp [t, hs, fSleep, sleepTrans_apply]
        · have hm := flatInstr_eq_move_of_not_sleep (ω.move x) (ω.sleep x) t hs
          rw [ite_eq_right hs, hm, applyInstr_move, moveTrans_apply]
          by_cases hh : ω.move x (b ω) = z
          · simp [b, t, hh, fHit]
          · simp [b, t, hh, Ne.symm hh, fMiss]
      rw [hEq]
      exact ((Measurable.of_discrete (f := fSleep)).comp hpair).ite hS
        (((Measurable.of_discrete (f := fHit)).comp hpair).ite hH
          ((Measurable.of_discrete (f := fMiss)).comp hpair))
    · rw [show (fun ω : ARWStack V ↦ toppleOn Λ ω η₀ (x :: β) z) = fun _ ↦ .zero from
        funext fun ω ↦ toppleOn_apply_of_notMem Λ ω η₀ (x :: β) hz]
      exact measurable_const

/-- The full killed toppling configuration `toppleOn Λ · η₀ α` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_toppleOn (Λ : Finset V) (η₀ : V → ARWState) (α : List V) :
    Measurable (fun ω : ARWStack V ↦ toppleOn Λ ω η₀ α) :=
  Measurable.of_eval fun z ↦ measurable_toppleOn_apply Λ η₀ α z

/-- The legality event `{ω | IsLegalSeq Λ ω η₀ α}` is measurable for every fixed word `α`. -/
theorem measurableSet_isLegalSeq (Λ : Finset V) (η₀ : V → ARWState) (α : List V) :
    MeasurableSet {ω : ARWStack V | IsLegalSeq Λ ω η₀ α} := by
  induction α with
  | nil => rw [show {ω : ARWStack V | IsLegalSeq Λ ω η₀ []} = Set.univ by ext; simp]; exact .univ
  | cons x β ih =>
    rw [show {ω : ARWStack V | IsLegalSeq Λ ω η₀ (x :: β)} =
        {ω | IsLegalSeq Λ ω η₀ β} ∩ {ω | x ∈ Λ} ∩
          ((fun ω ↦ toppleOn Λ ω η₀ β x) ⁻¹' {s : ARWState | s.IsActive}) by
      ext ω; simp [isLegalSeq_cons, and_assoc]]
    exact (ih.inter (MeasurableSet.const (x ∈ Λ))).inter
      (measurable_toppleOn_apply Λ η₀ β x MeasurableSet.of_discrete)

/-- The event that a fixed word `α` stabilizes `Λ` is measurable. -/
theorem measurableSet_isStabilizingSeq (Λ : Finset V) (η₀ : V → ARWState) (α : List V) :
    MeasurableSet {ω : ARWStack V | IsStabilizingSeq Λ ω η₀ α} := by
  rw [show {ω : ARWStack V | IsStabilizingSeq Λ ω η₀ α} =
      {ω | IsLegalSeq Λ ω η₀ α} ∩
        ⋂ x ∈ Λ, (fun ω ↦ toppleOn Λ ω η₀ α x) ⁻¹' {s : ARWState | ¬ s.IsActive} by
    ext ω; simp [isStabilizingSeq_iff, isStableOn_iff]]
  exact (measurableSet_isLegalSeq Λ η₀ α).inter
    (Finset.measurableSet_biInter Λ fun x _ ↦
      measurable_toppleOn_apply Λ η₀ α x MeasurableSet.of_discrete)

/-- The stabilization event `{ω | StabilizesOn Λ ω η₀}` is measurable on `ARWStack V`. -/
theorem measurableSet_stabilizesOn (Λ : Finset V) (η₀ : V → ARWState) :
    MeasurableSet {ω : ARWStack V | StabilizesOn Λ ω η₀} := by
  have h : {ω : ARWStack V | StabilizesOn Λ ω η₀} =
      ⋃ γ : List ↥Λ, {ω | IsStabilizingSeq Λ ω η₀ (γ.map Subtype.val)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, stabilizesOn_iff]
    refine ⟨fun ⟨_, hα⟩ ↦ ?_, fun ⟨γ, hγ⟩ ↦ ⟨γ.map Subtype.val, hγ⟩⟩
    rcases exists_list_subtype_map (fun _ hx ↦ mem_of_isLegalSeq hα.1 hx) with ⟨γ, hγ⟩
    exact ⟨γ, hγ ▸ hα⟩
  rw [h]
  exact MeasurableSet.iUnion fun γ ↦ measurableSet_isStabilizingSeq Λ η₀ (γ.map Subtype.val)

/-- The extended least-action flat odometer `leastActionFlatOdometer Λ η₀ · x` is measurable. -/
@[fun_prop]
theorem measurable_leastActionFlatOdometer (Λ : Finset V) (η₀ : V → ARWState) (x : V) :
    Measurable (fun ω : ARWStack V ↦ leastActionFlatOdometer Λ η₀ ω x) :=
  measurable_enat_of_le fun k ↦ by
    rw [show {ω : ARWStack V | (k : ℕ∞) ≤ leastActionFlatOdometer Λ η₀ ω x} =
        {ω | k = 0} ∪ ⋃ γ : List ↥Λ,
          {ω | IsLegalSeq Λ ω η₀ (γ.map Subtype.val)} ∩
            {ω | k ≤ wordOdom (γ.map Subtype.val) x} by
      ext ω; simp [natCast_le_leastActionFlatOdometer_iff]]
    exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun γ ↦
      (measurableSet_isLegalSeq Λ η₀ (γ.map Subtype.val)).inter (MeasurableSet.const _))

/-- The extended least-action movement odometer `leastActionMoveOdometer Λ η₀ · x` is measurable. -/
@[fun_prop]
theorem measurable_leastActionMoveOdometer (Λ : Finset V) (η₀ : V → ARWState) (x : V) :
    Measurable (fun ω : ARWStack V ↦ leastActionMoveOdometer Λ η₀ ω x) :=
  measurable_enat_of_le fun k ↦ by
    rw [show {ω : ARWStack V | (k : ℕ∞) ≤ leastActionMoveOdometer Λ η₀ ω x} =
        {ω | k = 0} ∪ ⋃ γ : List ↥Λ,
          {ω | IsLegalSeq Λ ω η₀ (γ.map Subtype.val)} ∩
            ((fun ω ↦ blockIndex (ω.sleep x) (wordOdom (γ.map Subtype.val) x)) ⁻¹' Set.Ici k) by
      ext ω; simp [natCast_le_leastActionMoveOdometer_iff]]
    exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun γ ↦
      (measurableSet_isLegalSeq Λ η₀ (γ.map Subtype.val)).inter
        (measurable_blockIndex x (wordOdom (γ.map Subtype.val) x) MeasurableSet.of_discrete))

/-- The finite flat odometer `flatOdometer Λ η₀ · x` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_flatOdometer (Λ : Finset V) (η₀ : V → ℕ) (x : V) :
    Measurable (fun ω : ARWStack V ↦ flatOdometer Λ η₀ ω x) :=
  (Measurable.of_discrete (f := ENat.toNat)).comp
    (measurable_leastActionFlatOdometer Λ (initConfig η₀) x)

/-- The finite movement odometer `moveOdometer Λ η₀ · x` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_moveOdometer (Λ : Finset V) (η₀ : V → ℕ) (x : V) :
    Measurable (fun ω : ARWStack V ↦ moveOdometer Λ η₀ ω x) :=
  (Measurable.of_discrete (f := ENat.toNat)).comp
    (measurable_leastActionMoveOdometer Λ (initConfig η₀) x)

/-- Single-site evaluation of `terminalConfig Λ η₀` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_terminalConfig_apply (Λ : Finset V) (η₀ : V → ℕ) (x : V) :
    Measurable (fun ω : ARWStack V ↦ terminalConfig Λ η₀ ω x) :=
  measurable_of_discrete_countable fun s ↦ by
    have h : {ω : ARWStack V | terminalConfig Λ η₀ ω x = s} =
        ({ω | ¬ StabilizesOn Λ ω (initConfig η₀)} ∩
            {ω | restrictConfig Λ (initConfig η₀) x = s}) ∪
          ⋃ γ : List ↥Λ, {ω | IsStabilizingSeq Λ ω (initConfig η₀) (γ.map Subtype.val)} ∩
            ((fun ω ↦ toppleOn Λ ω (initConfig η₀) (γ.map Subtype.val) x) ⁻¹' {s}) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hterm; by_cases hs : StabilizesOn Λ ω (initConfig η₀)
        · right; rcases hs with ⟨α, hα⟩
          rcases exists_list_subtype_map (fun _ hz ↦ mem_of_isLegalSeq hα.1 hz) with ⟨γ, rfl⟩
          exact ⟨γ, hα, by rw [← hterm, terminalConfig_eq_of_isStabilizingSeq hα]⟩
        · left; exact ⟨hs, by rw [← hterm, terminalConfig_of_not_stabilizesOn hs]⟩
      · rintro (⟨hns, heq⟩ | ⟨_, hγ, heq⟩)
        · rw [terminalConfig_of_not_stabilizesOn hns, heq]
        · rw [terminalConfig_eq_of_isStabilizingSeq hγ, heq]
    rw [h]
    exact ((measurableSet_stabilizesOn Λ (initConfig η₀)).compl.inter (MeasurableSet.const _)).union
      (MeasurableSet.iUnion fun γ ↦
        (measurableSet_isStabilizingSeq Λ (initConfig η₀) (γ.map Subtype.val)).inter
          (measurable_toppleOn_apply Λ (initConfig η₀) (γ.map Subtype.val) x
            (measurableSet_singleton s)))

/-- The full terminal configuration `terminalConfig Λ η₀` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_terminalConfig (Λ : Finset V) (η₀ : V → ℕ) :
    Measurable (fun ω : ARWStack V ↦ terminalConfig Λ η₀ ω) :=
  Measurable.of_eval fun x ↦ measurable_terminalConfig_apply Λ η₀ x

/-- The site-wise sleeping indicator `sleepField Λ η₀ · x` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_sleepField (Λ : Finset V) (η₀ : V → ℕ) (x : V) :
    Measurable (fun ω : ARWStack V ↦ sleepField Λ η₀ ω x) :=
  (Measurable.of_discrete (f := ARWState.sleepCount)).comp
    (measurable_terminalConfig_apply Λ η₀ x)

/-- The total sleeping count `totalSleepingCount Λ η₀` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_totalSleepingCount (Λ : Finset V) (η₀ : V → ℕ) :
    Measurable (fun ω : ARWStack V ↦ totalSleepingCount Λ η₀ ω) := by
  have hfun : (fun ω : ARWStack V ↦ totalSleepingCount Λ η₀ ω) =
      fun ω ↦ ∑ x ∈ Λ, sleepField Λ η₀ ω x := funext fun ω ↦ totalSleepingCount_def Λ η₀ ω
  rw [hfun]
  exact Finset.measurable_sum Λ fun x _ ↦ measurable_sleepField Λ η₀ x

/-- The boundary exit count `exitCount Λ η₀ · z` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_exitCount (Λ : Finset V) (η₀ : V → ℕ) (z : V) :
    Measurable (fun ω : ARWStack V ↦ exitCount Λ η₀ ω z) := by
  by_cases hz : z ∈ Λ
  · rw [show (fun ω : ARWStack V ↦ exitCount Λ η₀ ω z) = fun _ ↦ 0 from
      funext fun ω ↦ exitCount_of_mem Λ η₀ ω hz]; exact measurable_const
  · rw [show (fun ω : ARWStack V ↦ exitCount Λ η₀ ω z) =
        fun ω ↦ ∑ y ∈ Λ, stepCount ω.move y z (moveOdometer Λ η₀ ω y) from
      funext fun ω ↦ exitCount_of_notMem Λ η₀ ω hz]
    exact Finset.measurable_sum Λ fun y _ ↦
      measurable_eval_nat (fun m ↦ measurable_stepCount y z m) (measurable_moveOdometer Λ η₀ y)

end Measurability

/-! ### 2. Escape paths and almost-sure stabilization -/

section EscapeAndStabilization

variable {V : Type*}

/-- A finite subset `Λ : Finset V` has escape paths under adjacency `adj` if every `x ∈ Λ` can
reach `V \ Λ` along a finite directed `adj`-chain. -/
def HasEscapePaths (adj : V → Finset V) (Λ : Finset V) : Prop :=
  ∀ x ∈ Λ, ∃ p : List V,
    p.IsChain (fun u v ↦ v ∈ adj u) ∧ p.head? = some x ∧ ∃ y, p.getLast? = some y ∧ y ∉ Λ

/-- Definitional expansion of `HasEscapePaths`. -/
theorem hasEscapePaths_def (adj : V → Finset V) (Λ : Finset V) :
    HasEscapePaths adj Λ ↔
      ∀ x ∈ Λ, ∃ p : List V,
        p.IsChain (fun u v ↦ v ∈ adj u) ∧ p.head? = some x ∧ ∃ y, p.getLast? = some y ∧ y ∉ Λ :=
  Iff.rfl

/-- The empty finset vacuously admits escape paths. -/
@[simp]
theorem hasEscapePaths_empty (adj : V → Finset V) : HasEscapePaths adj (∅ : Finset V) :=
  fun _ hx ↦ absurd hx (Finset.notMem_empty _)

/-- Characterization of `HasEscapePaths` by existence of a Lyapunov distance function `dist : V → ℕ`
strictly decreasing along some neighbor inside `Λ` or exiting `Λ`. -/
theorem hasEscapePaths_iff_exists_dist {adj : V → Finset V} {Λ : Finset V} :
    HasEscapePaths adj Λ ↔
      ∃ dist : V → ℕ, ∀ x ∈ Λ, ∃ y ∈ adj x, y ∉ Λ ∨ (y ∈ Λ ∧ dist y < dist x) := by
  classical
  constructor
  · intro hEsc
    have hex : ∀ x : V, x ∈ Λ → ∃ n : ℕ, ∃ p : List V, p.length = n ∧
        p.IsChain (fun u v ↦ v ∈ adj u) ∧ p.head? = some x ∧ ∃ y, p.getLast? = some y ∧ y ∉ Λ :=
      fun x hx ↦ let ⟨p, hp⟩ := hEsc x hx; ⟨p.length, p, rfl, hp⟩
    let dist : V → ℕ := fun x ↦ if hx : x ∈ Λ then Nat.find (hex x hx) else 0
    refine ⟨dist, fun x hx ↦ ?_⟩
    rcases Nat.find_spec (hex x hx) with ⟨p, hplen, hchain, hhead, z, hlast, hzΛ⟩
    cases p with
    | nil => simp at hhead
    | cons x' q =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst x'
      cases q with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact absurd (hlast ▸ hx) hzΛ
      | cons y r =>
        rw [List.isChain_cons_cons] at hchain; refine ⟨y, hchain.1, ?_⟩
        by_cases hyΛ : y ∈ Λ
        · right; refine ⟨hyΛ, ?_⟩
          have hdx : dist x = (y :: r).length + 1 := by
            simp only [dist, dite_eq_left, hx]; rw [← hplen]; rfl
          have hle : dist y ≤ (y :: r).length := by
            simp only [dist, dite_eq_left, hyΛ]
            exact Nat.find_min' (hex y hyΛ)
              ⟨y :: r, rfl, hchain.2, rfl, z, by simpa using hlast, hzΛ⟩
          omega
        · exact Or.inl hyΛ
  · rintro ⟨dist, hdist⟩
    suffices ∀ k : ℕ, ∀ x ∈ Λ, dist x ≤ k →
        ∃ p : List V, p.IsChain (fun u v ↦ v ∈ adj u) ∧ p.head? = some x ∧
          ∃ y, p.getLast? = some y ∧ y ∉ Λ from fun x hx ↦ this (dist x) x hx le_rfl
    intro k; induction k with
    | zero =>
      intro x hx _; rcases hdist x hx with ⟨y, hyadj, hyOut | ⟨_, _⟩⟩
      · exact ⟨[x, y], by simp [hyadj], rfl, y, rfl, hyOut⟩
      · omega
    | succ k ih =>
      intro x hx _; rcases hdist x hx with ⟨y, hyadj, hyOut | ⟨hyΛ, _⟩⟩
      · exact ⟨[x, y], by simp [hyadj], rfl, y, rfl, hyOut⟩
      · rcases ih y hyΛ (by omega) with ⟨q, hqchain, hqhead, z, hqlast, hzOut⟩
        cases q with
        | nil => simp at hqhead
        | cons y' r =>
          simp only [List.head?_cons, Option.some.injEq] at hqhead; subst y'
          exact ⟨x :: y :: r, List.isChain_cons_cons.mpr ⟨hyadj, hqchain⟩, rfl, z,
            by simpa using hqlast, hzOut⟩

/-- Extract a Lyapunov distance function `dist` and escape direction map `dir` from
`HasEscapePaths adj Λ`. -/
theorem exists_escape_dist_dir {adj : V → Finset V} {Λ : Finset V} (hEsc : HasEscapePaths adj Λ) :
    ∃ (dist : V → ℕ) (dir : V → V), ∀ x ∈ Λ,
      dir x ∈ adj x ∧ (dir x ∉ Λ ∨ (dir x ∈ Λ ∧ dist (dir x) < dist x)) := by
  classical
  rcases hasEscapePaths_iff_exists_dist.mp hEsc with ⟨dist, hdist⟩
  have hex : ∀ x : V, ∃ y : V, x ∈ Λ → y ∈ adj x ∧ (y ∉ Λ ∨ (y ∈ Λ ∧ dist y < dist x)) := fun x ↦
    if hx : x ∈ Λ then let ⟨y, hyadj, hy⟩ := hdist x hx; ⟨y, fun _ ↦ ⟨hyadj, hy⟩⟩
    else ⟨x, fun h ↦ absurd h hx⟩
  choose dir hdir using hex; exact ⟨dist, dir, fun x hx ↦ hdir x hx⟩

/-- Every finite lattice box `latticeBox d N` in `ℤ^d` (`d ≥ 1`) admits escape paths under
nearest-neighbor adjacency `latticeNeighbors d`. -/
theorem hasEscapePaths_latticeBox (d N : ℕ) [NeZero d] :
    HasEscapePaths (latticeNeighbors d) (latticeBox d N) := by
  refine hasEscapePaths_iff_exists_dist.mpr ⟨fun x ↦ N - siteInfNorm x, fun x hx ↦ ?_⟩
  refine ⟨backwardNeighbor d x, backwardNeighbor_mem_latticeNeighbors d x, ?_⟩
  have hle : siteInfNorm x ≤ N := mem_latticeBox_iff.mp hx
  by_cases htop : siteInfNorm x = N
  · left; intro hmem; have hnorm := mem_latticeBox_iff.mp hmem
    rw [siteInfNorm_backwardNeighbor] at hnorm; omega
  · right; refine ⟨mem_latticeBox_iff.mpr (by rw [siteInfNorm_backwardNeighbor]; omega), ?_⟩
    dsimp only; rw [siteInfNorm_backwardNeighbor]; omega

section DeterministicStab

variable [DecidableEq V]

/-- `prefixHitCount` of the site-`x` movement stream equals `stepCount`. -/
theorem prefixHitCount_eq_stepCount (ω : ARWStack V) (x y : V) (m : ℕ) :
    prefixHitCount (ω.move x) y m = stepCount ω.move x y m := by
  induction m with | zero => simp | succ m ih => rw [prefixHitCount_succ, stepCount_succ, ih]

/-- For fixed `ω, x, y`, `stepCount ω.move x y` diverges to `+∞` iff it exceeds every `k : ℕ`. -/
theorem tendsto_stepCount_iff_forall_exists (ω : ARWStack V) (x y : V) :
    Tendsto (stepCount ω.move x y) atTop atTop ↔ ∀ k : ℕ, ∃ m : ℕ, k < stepCount ω.move x y m := by
  rw [tendsto_atTop_atTop]
  exact ⟨fun h k ↦ let ⟨m, hm⟩ := h (k + 1); ⟨m, Nat.lt_of_succ_le (hm m le_rfl)⟩,
    fun h b ↦ match b with
      | 0 => ⟨0, fun _ _ ↦ Nat.zero_le _⟩
      | k + 1 => let ⟨m, hm⟩ := h k; ⟨m, fun _ hmn ↦ le_trans hm (stepCount_mono ω.move x y hmn)⟩⟩

private lemma leastActionMoveOdometer_eq_top_of_flat_eq_top {Λ : Finset V} {η : V → ARWState}
    {ω : ARWStack V} {x : V} (hflat : leastActionFlatOdometer Λ η ω x = ⊤) :
    leastActionMoveOdometer Λ η ω x = ⊤ := by
  by_contra hne
  let M : ℕ := (leastActionMoveOdometer Λ η ω x).toNat
  have hM : leastActionMoveOdometer Λ η ω x = (M : ℕ∞) := (ENat.natCast_toNat hne).symm
  have hbd : leastActionFlatOdometer Λ η ω x ≤ (blockStart (ω.sleep x) (M + 1) : ℕ∞) :=
    iSup₂_le fun α hα ↦ by
      have hbi_le : blockIndex (ω.sleep x) (wordOdom α x) ≤ M := ENat.natCast_le_natCast.mp <| by
        rw [← hM]; exact le_iSup₂ (f := fun β _ ↦ (blockIndex (ω.sleep x) (wordOdom β x) : ℕ∞)) α hα
      exact ENat.natCast_le_natCast.mpr (le_trans
        (Nat.le_of_lt (lt_blockStart_blockIndex_succ (ω.sleep x) (wordOdom α x)))
        ((blockStart_strictMono (ω.sleep x)).monotone (Nat.succ_le_succ hbi_le)))
  rw [hflat] at hbd; exact absurd (top_le_iff.mp hbd) (ENat.natCast_ne_top _)

private lemma sum_particleCount_add_boundary_eq_sum_init {adj : V → Finset V} {Λ : Finset V}
    {ω : ARWStack V} {η₀ : V → ℕ} (hadj : ∀ x ∈ Λ, ∀ k : ℕ, ω.move x k ∈ adj x)
    {α : List V} (hα : IsLegalSeq Λ ω (initConfig η₀) α) :
    (∑ x ∈ Λ, (toppleOn Λ ω (initConfig η₀) α x).particleCount) +
      (∑ u ∈ Λ, ∑ z ∈ outerBoundary adj Λ,
        stepCount ω.move u z (blockIndex (ω.sleep u) (wordOdom α u))) =
      ∑ x ∈ Λ, η₀ x := by
  have hsum : (∑ x ∈ Λ, η₀ x) +
      (∑ x ∈ Λ, ∑ u ∈ Λ, stepCount ω.move u x (blockIndex (ω.sleep u) (wordOdom α u))) =
      (∑ x ∈ Λ, (toppleOn Λ ω (initConfig η₀) α x).particleCount) +
        ∑ x ∈ Λ, blockIndex (ω.sleep x) (wordOdom α x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ particleCount_toppleOn_mass_balance hα hx
  have hstep : (∑ x ∈ Λ, ∑ u ∈ Λ, stepCount ω.move u x (blockIndex (ω.sleep u) (wordOdom α u))) +
      (∑ u ∈ Λ, ∑ z ∈ outerBoundary adj Λ,
        stepCount ω.move u z (blockIndex (ω.sleep u) (wordOdom α u))) =
      ∑ u ∈ Λ, blockIndex (ω.sleep u) (wordOdom α u) := by
    rw [Finset.sum_comm (s := Λ) (t := Λ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (mem_outerBoundary.mp h2).1 h1)]
    exact sum_stepCount_eq ω.move u fun k _ ↦
      if h : ω.move u k ∈ Λ then Finset.mem_union_left _ h
      else Finset.mem_union_right _ (mem_outerBoundary.mpr ⟨h, u, hu, hadj u hu k⟩)
  omega

/-- Deterministic stabilization criterion: if `Λ` has escape paths under `adj`, every interior move
stays in `adj`, and every directed edge `(x, y)` (`x ∈ Λ`, `y ∈ adj x`) is taken unboundedly often,
then `(ω, initConfig η₀)` stabilizes on `Λ`. -/
theorem stabilizesOn_of_forall_exists_stepCount {adj : V → Finset V} {Λ : Finset V}
    (hEsc : HasEscapePaths adj Λ) {ω : ARWStack V} (η₀ : V → ℕ)
    (hadj : ∀ x ∈ Λ, ∀ k : ℕ, ω.move x k ∈ adj x)
    (hunb : ∀ x ∈ Λ, ∀ y ∈ adj x, ∀ k : ℕ, ∃ m : ℕ, k < stepCount ω.move x y m) :
    StabilizesOn Λ ω (initConfig η₀) := by
  classical
  by_contra hns
  have hexFlat : ∃ x ∈ Λ, leastActionFlatOdometer Λ (initConfig η₀) ω x = ⊤ := by
    rw [stabilizesOn_iff_forall_leastActionFlatOdometer_lt_top] at hns
    push Not at hns; rcases hns with ⟨x, hx, htop⟩; exact ⟨x, hx, top_le_iff.mp htop⟩
  rcases hexFlat with ⟨x₁, hx₁Λ, hx₁top⟩
  let I : Finset V := Λ.filter (fun x ↦ leastActionMoveOdometer Λ (initConfig η₀) ω x = ⊤)
  have hI_ne : I.Nonempty := ⟨x₁, Finset.mem_filter.mpr
    ⟨hx₁Λ, leastActionMoveOdometer_eq_top_of_flat_eq_top hx₁top⟩⟩
  rcases exists_escape_dist_dir hEsc with ⟨dist, dir, hdir⟩
  rcases Finset.exists_min_image I dist hI_ne with ⟨x₀, hx₀I, hmin⟩
  have hx₀Λ : x₀ ∈ Λ := (Finset.mem_filter.mp hx₀I).1
  have hx₀top : leastActionMoveOdometer Λ (initConfig η₀) ω x₀ = ⊤ := (Finset.mem_filter.mp hx₀I).2
  set y : V := dir x₀ with hy_def
  rcases hdir x₀ hx₀Λ with ⟨hyadj, hyCase⟩
  have hbound : ∃ C : ℕ, ∀ α : List V, IsLegalSeq Λ ω (initConfig η₀) α →
      stepCount ω.move x₀ y (blockIndex (ω.sleep x₀) (wordOdom α x₀)) ≤ C := by
    rcases hyCase with hyOut | ⟨hyΛ, hdist_lt⟩
    · refine ⟨∑ x ∈ Λ, η₀ x, fun α hα ↦ ?_⟩
      have hbal := sum_particleCount_add_boundary_eq_sum_init hadj hα
      have hyB : y ∈ outerBoundary adj Λ := mem_outerBoundary.mpr ⟨hyOut, x₀, hx₀Λ, hyadj⟩
      have h1 : stepCount ω.move x₀ y (blockIndex (ω.sleep x₀) (wordOdom α x₀)) ≤
          ∑ z ∈ outerBoundary adj Λ,
            stepCount ω.move x₀ z (blockIndex (ω.sleep x₀) (wordOdom α x₀)) :=
        Finset.single_le_sum (f := fun z ↦
          stepCount ω.move x₀ z (blockIndex (ω.sleep x₀) (wordOdom α x₀)))
          (fun _ _ ↦ Nat.zero_le _) hyB
      have h2 : (∑ z ∈ outerBoundary adj Λ,
            stepCount ω.move x₀ z (blockIndex (ω.sleep x₀) (wordOdom α x₀))) ≤
          ∑ u ∈ Λ, ∑ z ∈ outerBoundary adj Λ,
            stepCount ω.move u z (blockIndex (ω.sleep u) (wordOdom α u)) :=
        Finset.single_le_sum (f := fun u ↦ ∑ z ∈ outerBoundary adj Λ,
          stepCount ω.move u z (blockIndex (ω.sleep u) (wordOdom α u)))
          (fun _ _ ↦ Nat.zero_le _) hx₀Λ
      omega
    · have hy_ne_top : leastActionMoveOdometer Λ (initConfig η₀) ω y ≠ ⊤ := fun htop ↦
        absurd (hmin y (Finset.mem_filter.mpr ⟨hyΛ, htop⟩)) (not_le_of_gt hdist_lt)
      let B : ℕ := (leastActionMoveOdometer Λ (initConfig η₀) ω y).toNat
      refine ⟨(∑ x ∈ Λ, η₀ x) + B, fun α hα ↦ ?_⟩
      have hbal := sum_particleCount_add_boundary_eq_sum_init hadj hα
      have hpc_sum : (toppleOn Λ ω (initConfig η₀) α y).particleCount ≤
          ∑ x ∈ Λ, (toppleOn Λ ω (initConfig η₀) α x).particleCount :=
        Finset.single_le_sum (f := fun x ↦ (toppleOn Λ ω (initConfig η₀) α x).particleCount)
          (fun _ _ ↦ Nat.zero_le _) hyΛ
      have hmb : η₀ y + ∑ u ∈ Λ, stepCount ω.move u y (blockIndex (ω.sleep u) (wordOdom α u)) =
          (toppleOn Λ ω (initConfig η₀) α y).particleCount +
            blockIndex (ω.sleep y) (wordOdom α y) :=
        particleCount_toppleOn_mass_balance hα hyΛ
      have hstep_le : stepCount ω.move x₀ y (blockIndex (ω.sleep x₀) (wordOdom α x₀)) ≤
          ∑ u ∈ Λ, stepCount ω.move u y (blockIndex (ω.sleep u) (wordOdom α u)) :=
        Finset.single_le_sum (f := fun u ↦
          stepCount ω.move u y (blockIndex (ω.sleep u) (wordOdom α u)))
          (fun _ _ ↦ Nat.zero_le _) hx₀Λ
      have hmy_le : blockIndex (ω.sleep y) (wordOdom α y) ≤ B := by
        have h1 : (blockIndex (ω.sleep y) (wordOdom α y) : ℕ∞) ≤
            leastActionMoveOdometer Λ (initConfig η₀) ω y :=
          le_iSup₂ (f := fun β _ ↦ (blockIndex (ω.sleep y) (wordOdom β y) : ℕ∞)) α hα
        rw [← ENat.natCast_toNat hy_ne_top] at h1
        exact ENat.natCast_le_natCast.mp h1
      omega
  rcases hbound with ⟨C, hC⟩
  rcases hunb x₀ hx₀Λ y hyadj C with ⟨M, hM⟩
  have hexα : ∃ α : List V, IsLegalSeq Λ ω (initConfig η₀) α ∧
      M ≤ blockIndex (ω.sleep x₀) (wordOdom α x₀) := by
    by_contra hno; push Not at hno
    have hle : leastActionMoveOdometer Λ (initConfig η₀) ω x₀ ≤ (M : ℕ∞) :=
      iSup₂_le fun α hα ↦ ENat.natCast_le_natCast.mpr (le_of_lt (hno α hα))
    rw [hx₀top] at hle; exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top _)
  rcases hexα with ⟨α, hα, hαM⟩
  have h1 := stepCount_mono ω.move x₀ y hαM
  have h2 := hC α hα
  omega

/-- Deterministic stabilization criterion stated with `Filter.Tendsto`. -/
theorem stabilizesOn_of_tendsto_stepCount {adj : V → Finset V} {Λ : Finset V}
    (hEsc : HasEscapePaths adj Λ) {ω : ARWStack V} (η₀ : V → ℕ)
    (hadj : ∀ x ∈ Λ, ∀ k : ℕ, ω.move x k ∈ adj x)
    (htend : ∀ x ∈ Λ, ∀ y ∈ adj x, Tendsto (stepCount ω.move x y) atTop atTop) :
    StabilizesOn Λ ω (initConfig η₀) :=
  stabilizesOn_of_forall_exists_stepCount hEsc η₀ hadj fun x hx y hy ↦
    (tendsto_stepCount_iff_forall_exists ω x y).mp (htend x hx y hy)

/-- If every level-occupation count `levelOccupation ξ y j` is finite, then `prefixHitCount ξ y m`
eventually exceeds every `k : ℕ`. -/
theorem exists_gt_prefixHitCount_of_levelOccupation_ne_top {ξ : ℕ → V} {y : V}
    (hocc : ∀ j : ℕ, levelOccupation ξ y j ≠ ⊤) (k : ℕ) :
    ∃ m : ℕ, k < prefixHitCount ξ y m := by
  by_contra hno; push Not at hno
  let S : ℝ≥0∞ := ∑ j ∈ Finset.range (k + 1), levelOccupation ξ y j
  have hsum_ne_top : S ≠ ⊤ := ENNReal.sum_ne_top.mpr fun j _ ↦ hocc j
  let N : ℕ := Nat.floor S.toReal + 1
  have hle : (N : ℝ≥0∞) ≤ S := by
    calc (N : ℝ≥0∞) = ∑ _ ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
      _ = ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1),
            (if prefixHitCount ξ y m = j then (1 : ℝ≥0∞) else 0) :=
          Finset.sum_congr rfl fun m _ ↦ by
            symm
            rw [Finset.sum_ite_eq (Finset.range (k + 1)) (prefixHitCount ξ y m)
              (fun _ ↦ (1 : ℝ≥0∞))]
            exact ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (hno m)))
      _ = ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range N,
            (if prefixHitCount ξ y m = j then (1 : ℝ≥0∞) else 0) := Finset.sum_comm
      _ ≤ S := Finset.sum_le_sum fun j _ ↦ by rw [levelOccupation_def]; exact sum_le_tsum _
  have hreal : (N : ℝ) ≤ S.toReal := by
    simpa [ENNReal.toReal_natCast] using ENNReal.toReal_mono hsum_ne_top hle
  have hfloor : S.toReal < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one S.toReal
  linarith

end DeterministicStab

section ProbabilisticStab

variable {V : Type*} [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Almost-sure stabilization of ARW on any finite volume `Λ` admitting escape paths under
`adj`, for every `lam : ℝ` and initial particle configuration `η₀ : V → ℕ`. -/
theorem ae_stabilizesOn_arwStackMeasure {adj : V → Finset V} {Λ : Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam : ℝ) (η₀ : V → ℕ) :
    ∀ᵐ ω ∂arwStackMeasure adj lam, StabilizesOn Λ ω (initConfig η₀) := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  have hocc : ∀ x ∈ Λ, ∀ y ∈ adj x, ∀ j : ℕ,
      ∀ᵐ ω ∂arwStackMeasure adj lam, levelOccupation (ω.move x) y j ≠ ⊤ := fun x _ y hy j ↦
    ae_levelOccupation_ne_top (measurable_move_eval x) (iIndepFun_move_site_step hadj lam x)
      (fun k ↦ measure_move_eq_inv_card hadj lam hy k)
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) j
  have hocc_all : ∀ᵐ ω ∂arwStackMeasure adj lam,
      ∀ x ∈ Λ, ∀ y ∈ adj x, ∀ j : ℕ, levelOccupation (ω.move x) y j ≠ ⊤ :=
    (ae_ball_iff Λ.countable_toSet).mpr fun x hx ↦
      (ae_ball_iff (adj x).countable_toSet).mpr fun y hy ↦ ae_all_iff.mpr fun j ↦ hocc x hx y hy j
  filter_upwards [ae_forall_move_mem_adj_finset hadj lam Λ, hocc_all] with ω hmem hocc_ω
  refine stabilizesOn_of_forall_exists_stepCount hEsc η₀ hmem fun x hx y hy k ↦ ?_
  simpa only [prefixHitCount_eq_stepCount] using
    exists_gt_prefixHitCount_of_levelOccupation_ne_top (hocc_ω x hx y hy) k

/-- Almost-sure stabilization on any `d`-dimensional lattice box `latticeBox d N` (`d ≥ 1`). -/
theorem ae_stabilizesOn_latticeBox (d N : ℕ) [NeZero d] (lam : ℝ)
    (η₀ : (Fin d → ℤ) → ℕ) :
    ∀ᵐ ω ∂arwStackMeasure (latticeNeighbors d) lam,
      StabilizesOn (latticeBox d N) ω (initConfig η₀) :=
  ae_stabilizesOn_arwStackMeasure (latticeNeighbors_nonempty d) (hasEscapePaths_latticeBox d N)
    lam η₀

end ProbabilisticStab

end EscapeAndStabilization

/-! ### 3. Non-vacuity witness on `latticeBox 2 0` -/

section Witness

/-- Non-vacuity witness on `latticeBox 2 0 = {0}` at sleep rate `lam = 1`: the box admits escape
paths, `StabilizesOn` is measurable, and `(arwStackMeasure (latticeNeighbors 2) 1)` stabilizes
almost surely from `η₀ ≡ 5`. -/
theorem exists_nontrivial_arw_stabilization_witness :
    HasEscapePaths (latticeNeighbors 2) (latticeBox 2 0) ∧
      MeasurableSet {ω : ARWStack (Fin 2 → ℤ) |
        StabilizesOn (latticeBox 2 0) ω (initConfig fun _ ↦ 5)} ∧
      (∀ᵐ ω ∂arwStackMeasure (latticeNeighbors 2) 1,
        StabilizesOn (latticeBox 2 0) ω (initConfig fun _ ↦ 5)) :=
  ⟨hasEscapePaths_latticeBox 2 0,
    measurableSet_stabilizesOn (latticeBox 2 0) (initConfig fun _ ↦ 5),
    ae_stabilizesOn_latticeBox 2 0 1 _⟩

end Witness

end ProbabilityTheory
