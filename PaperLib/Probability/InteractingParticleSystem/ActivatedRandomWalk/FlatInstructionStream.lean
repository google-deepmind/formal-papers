/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.Abelian
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.Stabilization
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.StackMeasure
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.State
public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Flat Instruction-Stream Memorylessness and Markovian Abelian Composition for ARW

This module develops general `ARWState` finite-volume stabilization, exact Abelian active
superposition, flat instruction-stream memorylessness, and the Markovian Abelian composition law
for single-site driven activated random walk (ARW) transitions under standard Lean axioms.

## Main declarations

- **General `ARWState` stabilization and active superposition**:
  `arwState_le_ofNat_particleCount`, `stabilizesOn_of_stabilizesOn_particleCount`,
  `ae_stabilizesOn_arwState`, `toppleOn_update_addActive`, `sum_particleCount_toppleOn_le`,
  `terminalStateConfig`, `terminalStateConfig_initConfig`, `measurable_terminalStateConfig`,
  `isStableOn_terminalStateConfig`, `boolToARWConfig`, `wiredAddActive`, `terminalBoolConfig`.
- **Flat instruction-stream memorylessness and Markovian Abelian composition**:
  `flatStream`, `shiftFlatStack`, `measurable_shiftFlatStack`, `wiredSingleSiteMatrix`,
  `isStochasticMatrix_wiredSingleSiteMatrix`, `measureReal_terminalBoolConfig_update_addActive`.

## References

* Lionel Levine, Vittoria Silvestri, *Universality Conjectures for Activated Random Walk*,
  arXiv:2306.01698 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators Matrix ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. General `ARWState` stabilization and exact Abelian active superposition -/

section StateStabilization

/-- Every local `ARWState` is bounded above by `ARWState.ofNat` of its particle count. -/
theorem arwState_le_ofNat_particleCount (s : ARWState) :
    s ≤ ARWState.ofNat s.particleCount := by cases s <;> simp [ARWState.le_iff_toOrdNat]

private lemma self_le_addActive (s : ARWState) : s ≤ s.addActive := by
  cases s <;> simp [ARWState.le_iff_toOrdNat]

private lemma le_update_addActive {V : Type*} [DecidableEq V] (η : V → ARWState) (v : V) :
    η ≤ Function.update η v (η v).addActive := fun z ↦ by
  rcases eq_or_ne z v with rfl | h
  · simp [self_le_addActive]
  · simp [h]

/-- Stabilization of the all-active configuration with matching site-wise particle counts implies
stabilization of `η₀`. -/
theorem stabilizesOn_of_stabilizesOn_particleCount {V : Type*} [DecidableEq V]
    {Λ : Finset V} {ω : ARWStack V} {η₀ : V → ARWState}
    (h : StabilizesOn Λ ω (initConfig fun x ↦ (η₀ x).particleCount)) :
    StabilizesOn Λ ω η₀ :=
  stabilizesOn_mono Finset.Subset.rfl ω
    (restrictConfig_mono Finset.Subset.rfl fun x ↦ arwState_le_ofNat_particleCount (η₀ x)) h

/-- Almost-sure finite-volume stabilization from an arbitrary `ARWState` configuration `η₀`
whenever `Λ` admits escape paths under `adj`. -/
theorem ae_stabilizesOn_arwState {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {adj : V → Finset V} {Λ : Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam : ℝ)
    (η₀ : V → ARWState) :
    ∀ᵐ ω ∂arwStackMeasure adj lam, StabilizesOn Λ ω η₀ :=
  (ae_stabilizesOn_arwStackMeasure hadj hEsc lam (fun x ↦ (η₀ x).particleCount)).mono
    fun _ ↦ stabilizesOn_of_stabilizesOn_particleCount

private lemma applyInstr_update_addActive {V : Type*} [DecidableEq V] {x v : V}
    (ι : ARWInstr V) {η : V → ARWState} (hx : (η x).IsActive) :
    applyInstr x ι (Function.update η v (η v).addActive) =
      Function.update (applyInstr x ι η) v ((applyInstr x ι η v).addActive) := by
  cases ι with
  | sleep =>
    rcases eq_or_ne x v with rfl | hxv
    · rcases ARWState.isActive_iff_exists.mp hx with ⟨_ | n, hn⟩
      · rw [applyInstr_sleep, sleepTrans_of_ne_active_zero (by simp [hn])]
        ext z; rcases eq_or_ne z x with rfl | hzx
        · simp [sleepTrans_apply, hn]
        · simp [sleepTrans_apply, hzx]
      · simp [sleepTrans_of_ne_active_zero, hn]
    · ext z; rcases eq_or_ne z v with rfl | hzv
      · simp [sleepTrans_apply, Ne.symm hxv]
      · simp [sleepTrans_apply, hzv, hxv]
  | move y =>
    rcases eq_or_ne y x with rfl | hyx
    · rw [applyInstr_move, applyInstr_move, moveTrans_self_of_isActive hx,
        moveTrans_self_of_isActive (ARWState.IsActive.mono hx (le_update_addActive η v y))]
    · have hxy : x ≠ y := Ne.symm hyx
      ext z; rcases eq_or_ne z v with rfl | hzv
      · rw [Function.update_self, applyInstr_move, applyInstr_move]
        rcases eq_or_ne z x with rfl | hvx
        · simp [moveTrans_apply_self hxy, ARWState.addActive_subActive_comm hx]
        · rcases eq_or_ne z y with rfl | hvy
          · simp [moveTrans_apply_target hxy]
          · simp [moveTrans_apply_of_ne hvx hvy]
      · simp only [Function.update_of_ne hzv, applyInstr_move]
        rcases eq_or_ne z y with rfl | hzy
        · simp [moveTrans_apply_target hxy, Function.update_of_ne hzv]
        · rcases eq_or_ne z x with rfl | hzx
          · simp [moveTrans_apply_self hxy, Function.update_of_ne hzv]
          · simp [moveTrans_apply_of_ne hzx hzy, Function.update_of_ne hzv]

private lemma restrictConfig_update_addActive {V : Type*} [DecidableEq V] {Λ : Finset V}
    {v : V} (hv : v ∈ Λ) (η : V → ARWState) :
    restrictConfig Λ (Function.update η v (η v).addActive) =
      Function.update (restrictConfig Λ η) v ((restrictConfig Λ η v).addActive) := by
  ext z; rcases eq_or_ne z v with rfl | hzv
  · simp [hv]
  · simp [hzv]

/-- Exact Abelian superposition of an extra active particle at `v ∈ Λ`: any legal firing sequence
`α` for `η₀` remains legal after applying `addActive` at `v`, and `toppleOn` commutes with updating
site `v` by `addActive`. -/
theorem toppleOn_update_addActive {V : Type*} [DecidableEq V] {Λ : Finset V}
    {ω : ARWStack V} {η₀ : V → ARWState} {v : V} (hv : v ∈ Λ) {α : List V}
    (hα : IsLegalSeq Λ ω η₀ α) :
    IsLegalSeq Λ ω (Function.update η₀ v (η₀ v).addActive) α ∧
      toppleOn Λ ω (Function.update η₀ v (η₀ v).addActive) α =
        Function.update (toppleOn Λ ω η₀ α) v ((toppleOn Λ ω η₀ α v).addActive) := by
  induction α with
  | nil => exact ⟨trivial, restrictConfig_update_addActive hv η₀⟩
  | cons x β ih =>
    rcases hα with ⟨hβ, hxΛ, hxact⟩; rcases ih hβ with ⟨hβ', heq⟩
    refine ⟨⟨hβ', hxΛ, heq ▸ ARWState.IsActive.mono hxact (le_update_addActive _ v x)⟩, ?_⟩
    rw [toppleOn_cons, heq, applyInstr_update_addActive _ hxact,
      restrictConfig_update_addActive hv, ← toppleOn_cons]

/-- Any legal finite-volume toppling sequence on `Λ` never increases the total particle count
inside `Λ`. -/
theorem sum_particleCount_toppleOn_le {V : Type*} [DecidableEq V] {Λ : Finset V}
    {ω : ARWStack V} {η₀ : V → ARWState} {α : List V} (hα : IsLegalSeq Λ ω η₀ α) :
    ∑ z ∈ Λ, (toppleOn Λ ω η₀ α z).particleCount ≤ ∑ z ∈ Λ, (η₀ z).particleCount := by
  induction α with
  | nil => exact le_of_eq (Finset.sum_congr rfl fun z hz ↦ by simp [hz])
  | cons x β ih =>
    rcases hα with ⟨hβ, hxΛ, hxact⟩; refine le_trans ?_ (ih hβ)
    let η := toppleOn Λ ω η₀ β
    have hrestr (η' : V → ARWState) :
        ∑ z ∈ Λ, (restrictConfig Λ η' z).particleCount = ∑ z ∈ Λ, (η' z).particleCount :=
      Finset.sum_congr rfl fun z hz ↦ by simp [hz]
    rw [toppleOn_cons, hrestr]
    change ∑ z ∈ Λ, (applyInstr x _ η z).particleCount ≤ ∑ z ∈ Λ, (η z).particleCount
    cases flatInstr (ω.move x) (ω.sleep x) (wordOdom β x) with
    | sleep => exact le_of_eq (Finset.sum_congr rfl fun z _ ↦ particleCount_sleepTrans x z η)
    | move y =>
      rcases eq_or_ne y x with rfl | hyx
      · rw [applyInstr_move, moveTrans_self_of_isActive hxact]
      · have hxy : x ≠ y := Ne.symm hyx
        have hxpos : 1 ≤ (η x).particleCount := by
          rcases ARWState.isActive_iff_exists.mp hxact with ⟨n, hn⟩
          change 1 ≤ (toppleOn Λ ω η₀ β x).particleCount; rw [hn]; simp
        rw [applyInstr_move, ← Finset.add_sum_erase Λ _ hxΛ,
          ← Finset.add_sum_erase Λ (fun z ↦ (η z).particleCount) hxΛ,
          moveTrans_apply_self hxy, ARWState.particleCount_subActive hxact]
        by_cases hyΛ : y ∈ Λ.erase x
        · have her : ∑ z ∈ (Λ.erase x).erase y, (moveTrans x y η z).particleCount =
              ∑ z ∈ (Λ.erase x).erase y, (η z).particleCount :=
            Finset.sum_congr rfl fun z hz ↦ by
              rw [moveTrans_apply_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
                (Finset.mem_erase.mp hz).1]
          rw [← Finset.add_sum_erase (Λ.erase x) _ hyΛ,
            ← Finset.add_sum_erase (Λ.erase x) (fun z ↦ (η z).particleCount) hyΛ,
            moveTrans_apply_target hxy, ARWState.particleCount_addActive, her]
          dsimp only [η] at hxpos ⊢; omega
        · have her : ∑ z ∈ Λ.erase x, (moveTrans x y η z).particleCount =
              ∑ z ∈ Λ.erase x, (η z).particleCount :=
            Finset.sum_congr rfl fun z hz ↦ by
              have hzy : z ≠ y := fun h ↦ hyΛ (h ▸ hz)
              rw [moveTrans_apply_of_ne (Finset.mem_erase.mp hz).1 hzy]
          rw [her]; dsimp only [η] at hxpos ⊢; omega

/-- Terminal stabilized `ARWState` configuration on `Λ` from an arbitrary `η₀ : V → ARWState`,
defaulting to `restrictConfig Λ η₀` when `(ω, η₀)` does not stabilize. -/
noncomputable def terminalStateConfig {V : Type*} [DecidableEq V] (Λ : Finset V)
    (η₀ : V → ARWState) (ω : ARWStack V) : V → ARWState :=
  @dite _ (StabilizesOn Λ ω η₀) (Classical.propDecidable _)
    (fun h ↦ toppleOn Λ ω η₀ ((stabilizesOn_iff Λ ω η₀).mp h).choose)
    (fun _ ↦ restrictConfig Λ η₀)

/-- Definitional expansion of `terminalStateConfig`. -/
theorem terminalStateConfig_def {V : Type*} [DecidableEq V] (Λ : Finset V)
    (η₀ : V → ARWState) (ω : ARWStack V) :
    terminalStateConfig Λ η₀ ω =
      @dite _ (StabilizesOn Λ ω η₀) (Classical.propDecidable _)
        (fun h ↦ toppleOn Λ ω η₀ ((stabilizesOn_iff Λ ω η₀).mp h).choose)
        (fun _ ↦ restrictConfig Λ η₀) := by rfl

/-- On any stabilizing sequence `β`, `terminalStateConfig` equals `toppleOn Λ ω η₀ β`. -/
theorem terminalStateConfig_eq_of_isStabilizingSeq {V : Type*} [DecidableEq V]
    {Λ : Finset V} {η₀ : V → ARWState} {ω : ARWStack V} {β : List V}
    (hβ : IsStabilizingSeq Λ ω η₀ β) :
    terminalStateConfig Λ η₀ ω = toppleOn Λ ω η₀ β := by
  have h : StabilizesOn Λ ω η₀ := (stabilizesOn_iff Λ ω η₀).mpr ⟨β, hβ⟩
  rw [terminalStateConfig_def, dite_eq_left h]
  exact toppleOn_eq_of_isStabilizingSeq ((stabilizesOn_iff Λ ω η₀).mp h).choose_spec hβ

/-- When `(ω, η₀)` does not stabilize on `Λ`, `terminalStateConfig` equals `restrictConfig Λ η₀`. -/
theorem terminalStateConfig_of_not_stabilizesOn {V : Type*} [DecidableEq V]
    {Λ : Finset V} {η₀ : V → ARWState} {ω : ARWStack V} (h : ¬ StabilizesOn Λ ω η₀) :
    terminalStateConfig Λ η₀ ω = restrictConfig Λ η₀ := by
  rw [terminalStateConfig_def, dite_eq_right h]

/-- Outside `Λ`, `terminalStateConfig` vanishes identically. -/
@[simp]
theorem terminalStateConfig_apply_of_notMem {V : Type*} [DecidableEq V] (Λ : Finset V)
    (η₀ : V → ARWState) (ω : ARWStack V) {z : V} (hz : z ∉ Λ) :
    terminalStateConfig Λ η₀ ω z = .zero := by
  by_cases hs : StabilizesOn Λ ω η₀
  · rcases (stabilizesOn_iff Λ ω η₀).mp hs with ⟨β, hβ⟩
    rw [terminalStateConfig_eq_of_isStabilizingSeq hβ, toppleOn_apply_of_notMem _ _ _ _ hz]
  · rw [terminalStateConfig_of_not_stabilizesOn hs, restrictConfig_apply,
      ite_eq_right_iff.mpr fun h ↦ (hz h).elim]

/-- Compatibility with `terminalConfig` on all-active configurations `initConfig η`. -/
@[simp]
theorem terminalStateConfig_initConfig {V : Type*} [DecidableEq V] (Λ : Finset V)
    (η : V → ℕ) (ω : ARWStack V) :
    terminalStateConfig Λ (initConfig η) ω = terminalConfig Λ η ω := by
  by_cases hs : StabilizesOn Λ ω (initConfig η)
  · rcases (stabilizesOn_iff Λ ω (initConfig η)).mp hs with ⟨β, hβ⟩
    rw [terminalStateConfig_eq_of_isStabilizingSeq hβ, terminalConfig_eq_of_isStabilizingSeq hβ]
  · rw [terminalStateConfig_of_not_stabilizesOn hs, terminalConfig_of_not_stabilizesOn hs]

/-- Under stabilization, `terminalStateConfig Λ η₀ ω` is stable on `Λ`. -/
theorem isStableOn_terminalStateConfig {V : Type*} [DecidableEq V] {Λ : Finset V}
    {η₀ : V → ARWState} {ω : ARWStack V} (hstab : StabilizesOn Λ ω η₀) :
    IsStableOn Λ (terminalStateConfig Λ η₀ ω) := by
  rcases (stabilizesOn_iff Λ ω η₀).mp hstab with ⟨_, hβ⟩
  rw [terminalStateConfig_eq_of_isStabilizingSeq hβ]; exact hβ.2

private lemma measurable_of_countable_range {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable α] {f : Ω → α}
    (hf : ∀ a : α, MeasurableSet {ω | f ω = a}) : Measurable f := fun s _ ↦ by
  rw [show f ⁻¹' s = ⋃ a : {a // a ∈ s}, {ω | f ω = a.val} by ext ω; simp]
  exact MeasurableSet.iUnion fun a ↦ hf a.val

/-- Single-site evaluation of `terminalStateConfig Λ η₀` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_terminalStateConfig_apply {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (Λ : Finset V) (η₀ : V → ARWState) (x : V) :
    Measurable (fun ω : ARWStack V ↦ terminalStateConfig Λ η₀ ω x) :=
  measurable_of_countable_range fun s ↦ by
    have h : {ω : ARWStack V | terminalStateConfig Λ η₀ ω x = s} =
        ({ω | ¬ StabilizesOn Λ ω η₀} ∩ {ω | restrictConfig Λ η₀ x = s}) ∪
          ⋃ γ : List ↥Λ, {ω | IsStabilizingSeq Λ ω η₀ (γ.map Subtype.val)} ∩
            ((fun ω ↦ toppleOn Λ ω η₀ (γ.map Subtype.val) x) ⁻¹' {s}) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun hterm ↦ ?_, fun h ↦ h.elim
        (fun ⟨hns, heq⟩ ↦ by rw [terminalStateConfig_of_not_stabilizesOn hns, heq])
        (fun ⟨_, hγ, heq⟩ ↦ by rw [terminalStateConfig_eq_of_isStabilizingSeq hγ, heq])⟩
      by_cases hs : StabilizesOn Λ ω η₀
      · right; rcases (stabilizesOn_iff Λ ω η₀).mp hs with ⟨α, hα⟩
        rcases exists_list_subtype_map (fun _ hz ↦ mem_of_isLegalSeq hα.1 hz) with ⟨γ, rfl⟩
        exact ⟨γ, hα, by rw [← hterm, terminalStateConfig_eq_of_isStabilizingSeq hα]⟩
      · exact Or.inl ⟨hs, by rw [← hterm, terminalStateConfig_of_not_stabilizesOn hs]⟩
    rw [h]
    exact ((measurableSet_stabilizesOn Λ η₀).compl.inter (MeasurableSet.const _)).union
      (MeasurableSet.iUnion fun γ ↦
        (measurableSet_isStabilizingSeq Λ η₀ (γ.map Subtype.val)).inter
          (measurable_toppleOn_apply Λ η₀ (γ.map Subtype.val) x (measurableSet_singleton s)))

/-- The full terminal configuration `terminalStateConfig Λ η₀` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_terminalStateConfig {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (Λ : Finset V) (η₀ : V → ARWState) :
    Measurable (fun ω : ARWStack V ↦ terminalStateConfig Λ η₀ ω) :=
  measurable_pi_iff.mpr fun x ↦ measurable_terminalStateConfig_apply Λ η₀ x

/-- Embed a Boolean sleeping indicator configuration `w : Λ → Bool` on `Λ` into `V → ARWState`. -/
def boolToARWConfig {V : Type*} [DecidableEq V] (Λ : Finset V) (w : Λ → Bool) :
    V → ARWState :=
  fun x ↦ if hx : x ∈ Λ then if w ⟨x, hx⟩ then .sleepy else .zero else .zero

/-- Definitional expansion of `boolToARWConfig`. -/
theorem boolToARWConfig_def {V : Type*} [DecidableEq V] (Λ : Finset V) (w : Λ → Bool) :
    boolToARWConfig Λ w =
      fun x ↦ if hx : x ∈ Λ then if w ⟨x, hx⟩ then .sleepy else .zero else .zero := by rfl

@[simp]
theorem boolToARWConfig_apply {V : Type*} [DecidableEq V] (Λ : Finset V) (w : Λ → Bool) (x : V) :
    boolToARWConfig Λ w x =
      if hx : x ∈ Λ then if w ⟨x, hx⟩ then .sleepy else .zero else .zero := by rfl

/-- Add one active particle at site `v` to the sleeping configuration `boolToARWConfig Λ w`. -/
def wiredAddActive {V : Type*} [DecidableEq V] (Λ : Finset V) (v : V) (w : Λ → Bool) :
    V → ARWState :=
  Function.update (boolToARWConfig Λ w) v ((boolToARWConfig Λ w v).addActive)

/-- Definitional expansion of `wiredAddActive`. -/
theorem wiredAddActive_def {V : Type*} [DecidableEq V] (Λ : Finset V) (v : V) (w : Λ → Bool) :
    wiredAddActive Λ v w =
      Function.update (boolToARWConfig Λ w) v ((boolToARWConfig Λ w v).addActive) := by rfl

@[simp]
theorem wiredAddActive_apply {V : Type*} [DecidableEq V] (Λ : Finset V) (v : V)
    (w : Λ → Bool) (x : V) :
    wiredAddActive Λ v w x =
      Function.update (boolToARWConfig Λ w) v ((boolToARWConfig Λ w v).addActive) x := by rfl

/-- Extract the Boolean sleeping configuration on `Λ` from `terminalStateConfig Λ η₀ ω`. -/
noncomputable def terminalBoolConfig {V : Type*} [DecidableEq V] (Λ : Finset V)
    (η₀ : V → ARWState) (ω : ARWStack V) : Λ → Bool :=
  fun x ↦ decide ((terminalStateConfig Λ η₀ ω x.val).sleepCount = 1)

/-- Definitional expansion of `terminalBoolConfig`. -/
theorem terminalBoolConfig_def {V : Type*} [DecidableEq V] (Λ : Finset V)
    (η₀ : V → ARWState) (ω : ARWStack V) :
    terminalBoolConfig Λ η₀ ω =
      fun x ↦ decide ((terminalStateConfig Λ η₀ ω x.val).sleepCount = 1) := by rfl

@[simp]
theorem terminalBoolConfig_apply {V : Type*} [DecidableEq V] (Λ : Finset V)
    (η₀ : V → ARWState) (ω : ARWStack V) (x : Λ) :
    terminalBoolConfig Λ η₀ ω x =
      decide ((terminalStateConfig Λ η₀ ω x.val).sleepCount = 1) := by rfl

/-- `terminalBoolConfig Λ η₀` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_terminalBoolConfig {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (Λ : Finset V) (η₀ : V → ARWState) :
    Measurable (terminalBoolConfig Λ η₀) :=
  measurable_pi_iff.mpr fun x ↦
    (Measurable.of_discrete (f := fun s : ARWState ↦ decide (s.sleepCount = 1))).comp
      (measurable_terminalStateConfig_apply Λ η₀ x.val)

/-- Whenever `(ω, η₀)` stabilizes on `Λ`, `boolToARWConfig` of `terminalBoolConfig` recovers
`terminalStateConfig`. -/
theorem boolToARWConfig_terminalBoolConfig {V : Type*} [DecidableEq V] {Λ : Finset V}
    {η₀ : V → ARWState} {ω : ARWStack V} (hstab : StabilizesOn Λ ω η₀) :
    boolToARWConfig Λ (terminalBoolConfig Λ η₀ ω) = terminalStateConfig Λ η₀ ω := by
  ext z; by_cases hz : z ∈ Λ
  · have hna := isStableOn_terminalStateConfig hstab z hz
    simp only [boolToARWConfig_apply, hz, ↓reduceDIte, terminalBoolConfig_apply]
    cases hs : terminalStateConfig Λ η₀ ω z with
    | zero => simp | sleepy => simp
    | active n => exact (hna (hs ▸ ARWState.isActive_active_prop n)).elim
  · simp [hz]

end StateStabilization

/-! ### 2. Flat instruction-stream memorylessness and Markovian Abelian composition -/

section FlatStreamMarkov

/-- Site-wise flattened instruction stream `(x, t) ↦ flatInstr (ω.move x) (ω.sleep x) t`. -/
def flatStream {V : Type*} (ω : ARWStack V) (x : V) (t : ℕ) : ARWInstr V :=
  flatInstr (ω.move x) (ω.sleep x) t

/-- Definitional expansion of `flatStream`. -/
theorem flatStream_def {V : Type*} (ω : ARWStack V) :
    flatStream ω = fun x t ↦ flatInstr (ω.move x) (ω.sleep x) t := by rfl

/-- Pointwise expansion of `flatStream`. -/
theorem flatStream_apply {V : Type*} (ω : ARWStack V) (x : V) (t : ℕ) :
    flatStream ω x t = flatInstr (ω.move x) (ω.sleep x) t := by rfl

private def stepFlatSite {V : Type*} (q : (ℕ → V) × (ℕ → ℕ)) : (ℕ → V) × (ℕ → ℕ) :=
  if q.2 0 = 0 then (fun j ↦ q.1 (1 + j), fun j ↦ q.2 (1 + j))
  else (q.1, Function.update q.2 0 (q.2 0 - 1))

private lemma blockStart_update_zero_sub_one {g : ℕ → ℕ} (hg : 0 < g 0) (m : ℕ) :
    blockStart g (m + 1) = blockStart (Function.update g 0 (g 0 - 1)) (m + 1) + 1 := by
  induction m with
  | zero => simp [blockStart_succ, blockStart_zero]; omega
  | succ m ih =>
    rw [blockStart_succ g (m + 1), blockStart_succ _ (m + 1), ih,
      Function.update_of_ne (Nat.add_one_ne_zero m)]; omega

private lemma blockIndex_succ_eq_update_zero {g : ℕ → ℕ} (hg : 0 < g 0) (t : ℕ) :
    blockIndex g (t + 1) = blockIndex (Function.update g 0 (g 0 - 1)) t := by
  let g' : ℕ → ℕ := Function.update g 0 (g 0 - 1)
  have h1 := blockStart_blockIndex_le g' t
  have h2 := lt_blockStart_blockIndex_succ g' t
  have hup := blockStart_update_zero_sub_one hg (blockIndex g' t)
  refine blockIndex_eq_iff.mpr ⟨?_, by dsimp only [g'] at *; omega⟩
  cases hm : blockIndex g' t with
  | zero => rw [blockStart_zero]; exact Nat.zero_le _
  | succ k =>
    have := blockStart_update_zero_sub_one hg k
    rw [hm] at h1; dsimp only [g'] at *; omega

private lemma flatInstr_stepFlatSite {V : Type*} (q : (ℕ → V) × (ℕ → ℕ)) (t : ℕ) :
    flatInstr (stepFlatSite q).1 (stepFlatSite q).2 t = flatInstr q.1 q.2 (t + 1) := by
  by_cases h0 : q.2 0 = 0
  · simp only [stepFlatSite, h0, ↓reduceIte]
    have hb1 : blockStart q.2 1 = 1 := by rw [blockStart_succ, blockStart_zero, h0]
    rw [← flatInstr_shift q.1 q.2 1 t, hb1, Nat.add_comm 1 t]
  · have hg : 0 < q.2 0 := Nat.pos_of_ne_zero h0
    simp only [stepFlatSite, h0, ↓reduceIte]
    let g' : ℕ → ℕ := Function.update q.2 0 (q.2 0 - 1)
    have hbi := blockIndex_succ_eq_update_zero hg t
    have hend : blockStart q.2 (blockIndex g' t) + q.2 (blockIndex g' t) =
        blockStart g' (blockIndex g' t) + g' (blockIndex g' t) + 1 := by
      have := blockStart_succ q.2 (blockIndex g' t)
      have := blockStart_succ g' (blockIndex g' t)
      have := blockStart_update_zero_sub_one hg (blockIndex g' t)
      dsimp only [g'] at *; omega
    cases h : flatInstr q.1 g' t with
    | sleep =>
      have hlt := (flatInstr_eq_sleep_iff q.1 g' t).mp h
      refine ((flatInstr_eq_sleep_iff q.1 q.2 (t + 1)).mpr ?_).symm
      rw [hbi]; dsimp only [g'] at hend hlt; omega
    | move y =>
      rcases (flatInstr_eq_move_iff q.1 g' t y).mp h with ⟨ht, hy⟩
      refine ((flatInstr_eq_move_iff q.1 q.2 (t + 1) y).mpr ⟨?_, by rwa [hbi]⟩).symm
      rw [hbi]; dsimp only [g'] at hend ht; omega

/-- Shift each site's instruction stack forward by `u x` flat instruction steps. -/
def shiftFlatStack {V : Type*} (u : V → ℕ) (ω : ARWStack V) : ARWStack V where
  move x := (stepFlatSite^[u x] (ω.move x, ω.sleep x)).1
  sleep x := (stepFlatSite^[u x] (ω.move x, ω.sleep x)).2

/-- `shiftFlatStack u` shifts `flatStream` at every site `x` by `u x` flat steps. -/
@[simp]
theorem flatStream_shiftFlatStack {V : Type*} (u : V → ℕ) (ω : ARWStack V) (x : V) (t : ℕ) :
    flatStream (shiftFlatStack u ω) x t = flatStream ω x (u x + t) := by
  have hit : ∀ (n : ℕ) (q : (ℕ → V) × (ℕ → ℕ)) (k : ℕ),
      flatInstr (stepFlatSite^[n] q).1 (stepFlatSite^[n] q).2 k = flatInstr q.1 q.2 (n + k) := by
    intro n; induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro q k
      rw [Function.iterate_succ_apply, ih (stepFlatSite q) k, flatInstr_stepFlatSite,
        Nat.add_right_comm, Nat.add_assoc]
  exact hit (u x) (ω.move x, ω.sleep x) t

/-- Executing `toppleOnFrom` from flat offsets `u` equals `toppleOn` on `shiftFlatStack u ω`. -/
theorem toppleOnFrom_eq_toppleOn_shiftFlatStack {V : Type*} [DecidableEq V] (Λ : Finset V)
    (ω : ARWStack V) (u : V → ℕ) (η : V → ARWState) (β : List V) :
    toppleOnFrom Λ ω u η β = toppleOn Λ (shiftFlatStack u ω) η β := by
  induction β with
  | nil => rfl
  | cons x β ih =>
    simp only [toppleOnFrom_cons, toppleOn_cons, ih]
    simpa only [flatStream_apply] using
      congrArg (fun ι ↦ restrictConfig Λ (applyInstr x ι (toppleOn Λ (shiftFlatStack u ω) η β)))
        (flatStream_shiftFlatStack u ω x (wordOdom β x)).symm

/-- Legality from flat offsets `u` is equivalent to legality on `shiftFlatStack u ω`. -/
theorem isLegalSeqFrom_iff_isLegalSeq_shiftFlatStack {V : Type*} [DecidableEq V]
    (Λ : Finset V) (ω : ARWStack V) (u : V → ℕ) (η : V → ARWState) (β : List V) :
    IsLegalSeqFrom Λ ω u η β ↔ IsLegalSeq Λ (shiftFlatStack u ω) η β := by
  induction β with
  | nil => simp
  | cons x β ih => simp [ih, toppleOnFrom_eq_toppleOn_shiftFlatStack]

private lemma measurable_decZero :
    Measurable (fun g : ℕ → ℕ ↦ Function.update g 0 (g 0 - 1)) :=
  measurable_pi_iff.mpr fun k ↦ by
    cases k with
    | zero => exact (Measurable.of_discrete (f := fun n : ℕ ↦ n - 1)).comp (measurable_pi_apply 0)
    | succ k => simpa using measurable_pi_apply (k + 1)

private lemma measurable_stepFlatSite {V : Type*} [MeasurableSpace V] :
    Measurable (stepFlatSite (V := V)) :=
  ((measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (1 + j)).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (1 + j)).comp measurable_snd)).ite
    (((measurable_pi_apply 0).comp measurable_snd) (measurableSet_singleton 0))
    (measurable_fst.prodMk (measurable_decZero.comp measurable_snd))

/-- `shiftFlatStack u` is measurable on `ARWStack V`. -/
@[fun_prop]
theorem measurable_shiftFlatStack {V : Type*} [MeasurableSpace V] (u : V → ℕ) :
    Measurable (shiftFlatStack (V := V) u) := by
  have hp (x : V) : Measurable (fun ω : ARWStack V ↦ stepFlatSite^[u x] (ω.move x, ω.sleep x)) :=
    (measurable_stepFlatSite.iterate (u x)).comp
      (((measurable_pi_apply x).comp measurable_move).prodMk
        ((measurable_pi_apply x).comp measurable_sleep))
  rw [show shiftFlatStack (V := V) u = (arwStackEquiv V).symm ∘
      fun ω ↦ ((shiftFlatStack u ω).move, (shiftFlatStack u ω).sleep) by ext ω x k <;> rfl]
  exact (arwStackMeasurableEquiv V).symm.measurable.comp
    ((measurable_pi_iff.mpr fun x ↦ measurable_fst.comp (hp x)).prodMk
      (measurable_pi_iff.mpr fun x ↦ measurable_snd.comp (hp x)))

private lemma measure_smul_apply_eq {Ω : Type*} [MeasurableSpace Ω] (c : ℝ≥0∞)
    (μ : Measure Ω) (s : Set Ω) : (c • μ) s = c * μ s := rfl

private lemma infinitePi_restrict_zero_map_shift {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {S : Set α} (hS : MeasurableSet S) :
    ((Measure.infinitePi fun _ : ℕ ↦ ν).restrict ((fun s : ℕ → α ↦ s 0) ⁻¹' S)).map
        (fun s j ↦ s (1 + j)) =
      (ν S) • Measure.infinitePi fun _ : ℕ ↦ ν := by
  set P := Measure.infinitePi fun _ : ℕ ↦ ν
  have hsh : Measurable (fun (s : ℕ → α) j ↦ s (1 + j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (1 + j)
  have hmA : MeasurableSet ((fun s : ℕ → α ↦ s 0) ⁻¹' S) := (measurable_pi_apply 0) hS
  have hPS : P ((fun s : ℕ → α ↦ s 0) ⁻¹' S) = ν S := by
    rw [← Measure.map_apply (measurable_pi_apply 0) hS, Measure.infinitePi_map_eval]
  by_cases h0 : ν S = 0
  · rw [h0, zero_smul, Measure.restrict_eq_zero.mpr (hPS.trans h0), Measure.map_zero]
  · have htop : ν S ≠ ⊤ := measure_ne_top ν S
    have heq : (ν S)⁻¹ • ((P.restrict ((fun s : ℕ → α ↦ s 0) ⁻¹' S)).map
        (fun s j ↦ s (1 + j))) = P := by
      refine Measure.eq_infinitePi (fun _ : ℕ ↦ ν) fun J t ht ↦ ?_
      rw [measure_smul_apply_eq,
        Measure.map_apply hsh (MeasurableSet.pi J.countable_toSet fun j hj ↦ ht j hj),
        Measure.restrict_apply' hmA]
      let J' : Finset ℕ := insert 0 (J.image (1 + ·))
      let t' : ℕ → Set α := fun k ↦ if k = 0 then S else t (k - 1)
      have hset : ((fun (s : ℕ → α) j ↦ s (1 + j)) ⁻¹' Set.pi J t) ∩
          ((fun s : ℕ → α ↦ s 0) ⁻¹' S) = Set.pi J' t' := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
          J', t', Finset.mem_insert, Finset.mem_image]
        exact ⟨fun ⟨hJ, hs0⟩ k hk ↦ hk.elim (by rintro rfl; simp [hs0])
            (by rintro ⟨j, hj, rfl⟩; simpa using hJ j hj),
          fun h ↦ ⟨fun j hj ↦ by simpa using h (1 + j) (Or.inr ⟨j, hj, rfl⟩),
            by simpa using h 0 (Or.inl rfl)⟩⟩
      have hprod : ∏ x ∈ J, ν (t' (1 + x)) = ∏ x ∈ J, ν (t x) :=
        Finset.prod_congr rfl fun x _ ↦ by simp [t']
      have ht' : ∀ k ∈ J', MeasurableSet (t' k) := fun k hk ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · simpa [t'] using hS
        · rcases Finset.mem_image.mp hk' with ⟨j, hj, rfl⟩
          simpa [t'] using ht j hj
      rw [hset, Measure.infinitePi_pi _ ht',
        Finset.prod_insert (by simp), Finset.prod_image fun _ _ _ _ h ↦ add_left_cancel h]
      simp only [t', ↓reduceIte] at hprod ⊢
      rw [hprod, ← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
    conv_rhs => rw [← heq]
    rw [smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]

private lemma infinitePi_restrict_eval_map_update {ι X : Type*} [DecidableEq ι]
    [MeasurableSpace X] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (i₀ : ι)
    {A : Set X} (hA : MeasurableSet A) {f : X → X} (hf : Measurable f)
    (h_one : ((μ i₀).restrict A).map f = (μ i₀ A) • μ i₀) :
    ((Measure.infinitePi μ).restrict ((fun x : ι → X ↦ x i₀) ⁻¹' A)).map
        (fun x ↦ Function.update x i₀ (f (x i₀))) =
      (μ i₀ A) • Measure.infinitePi μ := by
  set P := Measure.infinitePi μ; set c := μ i₀ A
  have hmA : MeasurableSet ((fun x : ι → X ↦ x i₀) ⁻¹' A) := (measurable_pi_apply i₀) hA
  have hup : Measurable (fun x : ι → X ↦ Function.update x i₀ (f (x i₀))) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp only [Function.update_self]; exact hf.comp (measurable_pi_apply j)
      · simpa [hj] using measurable_pi_apply j
  have hPA : P ((fun x : ι → X ↦ x i₀) ⁻¹' A) = c := by
    rw [← Measure.map_apply (measurable_pi_apply i₀) hA, Measure.infinitePi_map_eval]
  by_cases hc0 : c = 0
  · rw [hc0, zero_smul, Measure.restrict_eq_zero.mpr (hPA.trans hc0), Measure.map_zero]
  · have hctop : c ≠ ⊤ := measure_ne_top (μ i₀) A
    have heq : c⁻¹ • ((P.restrict ((fun x : ι → X ↦ x i₀) ⁻¹' A)).map
        (fun x ↦ Function.update x i₀ (f (x i₀)))) = P := by
      refine Measure.eq_infinitePi μ fun I T hT ↦ ?_
      rw [measure_smul_apply_eq,
        Measure.map_apply hup (MeasurableSet.pi I.countable_toSet fun i hi ↦ hT i hi),
        Measure.restrict_apply' hmA]
      by_cases hiI : i₀ ∈ I
      · let T' : ι → Set X := Function.update T i₀ (f ⁻¹' T i₀ ∩ A)
        have hset : ((fun x : ι → X ↦ Function.update x i₀ (f (x i₀))) ⁻¹' Set.pi I T) ∩
            ((fun x : ι → X ↦ x i₀) ⁻¹' A) = Set.pi I T' := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, T']
          refine ⟨fun ⟨hI, hx⟩ i hi ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
          · by_cases hi0 : i = i₀
            · subst hi0; simpa [hx] using hI i hi
            · simpa [hi0] using hI i hi
          · by_cases hi0 : i = i₀
            · subst hi0; rw [Function.update_self]
              have h0 : f (x i) ∈ T i ∧ x i ∈ A := by
                simpa only [Function.update_self, Set.mem_inter_iff, Set.mem_preimage] using h i hiI
              exact h0.1
            · simpa [hi0] using h i hi
          · have h0 : f (x i₀) ∈ T i₀ ∧ x i₀ ∈ A := by
              simpa only [Function.update_self, Set.mem_inter_iff, Set.mem_preimage] using h i₀ hiI
            exact h0.2
        have hμ0 : μ i₀ (T' i₀) = c * μ i₀ (T i₀) := by
          have ht0 := congrArg (fun ν : Measure X ↦ ν (T i₀)) h_one
          simpa [T', Measure.map_apply hf (hT i₀ hiI), Measure.restrict_apply' hA,
            measure_smul_apply_eq] using ht0
        have hprod_er : ∏ i ∈ I.erase i₀, μ i (T' i) = ∏ i ∈ I.erase i₀, μ i (T i) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [T', (Finset.mem_erase.mp hi).1]
        rw [hset, Measure.infinitePi_pi _ fun i hi ↦ by
            by_cases hi0 : i = i₀
            · subst hi0; simp [T', hf (hT _ hi), hA]
            · simp [T', hi0, hT i hi],
          ← Finset.mul_prod_erase I _ hiI, hμ0, hprod_er, mul_assoc,
          Finset.mul_prod_erase I (fun i ↦ μ i (T i)) hiI, ← mul_assoc,
          ENNReal.inv_mul_cancel hc0 hctop, one_mul]
      · let T' : ι → Set X := Function.update T i₀ A
        let J : Finset ι := insert i₀ I
        have hset : ((fun x : ι → X ↦ Function.update x i₀ (f (x i₀))) ⁻¹' Set.pi I T) ∩
            ((fun x : ι → X ↦ x i₀) ⁻¹' A) = Set.pi (J : Set ι) T' := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
            Finset.mem_insert, J, T']
          exact ⟨fun ⟨hI, hx⟩ i hi ↦ hi.elim (by rintro rfl; simp [hx])
              (fun hi' ↦ by simpa [show i ≠ i₀ from fun h ↦ hiI (h ▸ hi')] using hI i hi'),
            fun h ↦ ⟨fun i hi ↦ by
                simpa [show i ≠ i₀ from fun h' ↦ hiI (h' ▸ hi)] using h i (Or.inr hi),
              by simpa using h i₀ (Or.inl rfl)⟩⟩
        have hprod_I : ∏ i ∈ I, μ i (T' i) = ∏ i ∈ I, μ i (T i) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [T', show i ≠ i₀ from fun h ↦ hiI (h ▸ hi)]
        rw [hset, Measure.infinitePi_pi _ fun i hi ↦ by
            by_cases hi0 : i = i₀
            · subst hi0; simp [T', hA]
            · simp [T', hi0, hT i ((Finset.mem_insert.mp hi).resolve_left hi0)],
          Finset.prod_insert hiI, hprod_I]
        simp only [T', Function.update_self]
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    conv_rhs => rw [← heq]
    rw [smul_smul, ENNReal.mul_inv_cancel hc0 hctop, one_smul]

private lemma map_prod_restrict_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} {B : Set β} {f : α → α} {g : β → β} (hf : Measurable f) (hg : Measurable g)
    (hμ : (μ.restrict A).map f = (μ A) • μ) (hν : (ν.restrict B).map g = (ν B) • ν) :
    ((μ.prod ν).restrict (A ×ˢ B)).map (Prod.map f g) = ((μ.prod ν) (A ×ˢ B)) • (μ.prod ν) := by
  have _ : IsFiniteMeasure ((ν B) • ν) := ⟨by
    rw [measure_smul_apply_eq]
    exact ENNReal.mul_lt_top (measure_lt_top ν B) (measure_lt_top ν _)⟩
  have hsmulR : μ.prod ((ν B) • ν) = (ν B) • (μ.prod ν) :=
    Measure.prod_eq fun _ _ _ _ ↦ by simp [Measure.prod_prod, mul_left_comm]
  rw [← Measure.prod_restrict, ← Measure.map_prod_map _ _ hf hg, hμ, hν,
    Measure.prod_smul_left, hsmulR, smul_smul, Measure.prod_prod]

private lemma map_restrict_flatStream_zero_shiftFlatOnce {V : Type*} [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (lam : ℝ) (x₀ : V) (ι : ARWInstr V) :
    MeasurableSet {ω : ARWStack V | flatStream ω x₀ 0 = ι} ∧
      ((arwStackMeasure adj lam).restrict {ω | flatStream ω x₀ 0 = ι}).map
          (shiftFlatStack (Function.update 0 x₀ 1)) =
        (arwStackMeasure adj lam {ω | flatStream ω x₀ 0 = ι}) • arwStackMeasure adj lam := by
  have _ := isProbabilityMeasure_moveStackMeasure hadj
  have _ : ∀ x, IsProbabilityMeasure (siteMoveStepMeasure adj x) :=
    fun x ↦ isProbabilityMeasure_siteMoveStepMeasure (hadj x)
  have _ : ∀ x, IsProbabilityMeasure (siteMoveStackMeasure adj x) :=
    fun x ↦ isProbabilityMeasure_siteMoveStackMeasure (hadj x)
  set P := arwStackMeasure adj lam; set u₁ : V → ℕ := Function.update 0 x₀ 1
  set μM := moveStackMeasure adj; set μS := sleepStackMeasure V lam
  have hm_eq : Measurable (arwStackEquiv V) := (arwStackMeasurableEquiv V).measurable
  have hm_symm : Measurable (arwStackEquiv V).symm := (arwStackMeasurableEquiv V).symm.measurable
  have heq_prod : P = (μM.prod μS).map (arwStackEquiv V).symm := by
    rw [← map_arwStackEquiv_arwStackMeasure adj lam, Measure.map_map hm_symm hm_eq,
      Equiv.symm_comp_self, Measure.map_id]
  have hpush {A : Set (ARWStack V)} {AM : Set (V → ℕ → V)} {AS : Set (V → ℕ → ℕ)}
      {fM : (V → ℕ → V) → (V → ℕ → V)} {fS : (V → ℕ → ℕ) → (V → ℕ → ℕ)}
      (hmA : MeasurableSet A) (hmAM : MeasurableSet AM) (hmAS : MeasurableSet AS)
      (hmfM : Measurable fM) (hmfS : Measurable fS)
      (hM1 : (μM.restrict AM).map fM = (μM AM) • μM)
      (hS1 : (μS.restrict AS).map fS = (μS AS) • μS)
      (hpre1 : (arwStackEquiv V).symm ⁻¹' A = AM ×ˢ AS)
      (hstep : ∀ ξ g, ξ ∈ AM → g ∈ AS → shiftFlatStack u₁ ⟨ξ, g⟩ = ⟨fM ξ, fS g⟩) :
      (P.restrict A).map (shiftFlatStack u₁) = (P A) • P := by
    have hprod := map_prod_restrict_smul μM μS hmfM hmfS hM1 hS1
    refine Measure.ext fun E hE ↦ ?_
    let E' := (arwStackEquiv V).symm ⁻¹' E; have hE' : MeasurableSet E' := hm_symm hE
    have hpre2 : (arwStackEquiv V).symm ⁻¹' (shiftFlatStack u₁ ⁻¹' E ∩ A) =
        Prod.map fM fS ⁻¹' E' ∩ (AM ×ˢ AS) := by
      ext ⟨ξ, g⟩
      have hA_iff : (⟨ξ, g⟩ : ARWStack V) ∈ A ↔ ξ ∈ AM ∧ g ∈ AS := by
        simpa [Set.mem_preimage, Set.mem_prod] using congrFun (congrArg Membership.mem hpre1) (ξ, g)
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, arwStackEquiv_symm_apply,
        hA_iff]
      exact and_congr_left fun ⟨hξ, hg⟩ ↦ by simp [E', hstep ξ g hξ hg, Prod.map]
    have heval := congrArg (fun ν ↦ ν E') hprod
    rw [Measure.map_apply (hmfM.prodMap hmfS) hE', Measure.restrict_apply' (hmAM.prod hmAS),
      measure_smul_apply_eq] at heval
    rw [Measure.map_apply (measurable_shiftFlatStack u₁) hE, Measure.restrict_apply' hmA,
      measure_smul_apply_eq, heq_prod,
      Measure.map_apply hm_symm (((measurable_shiftFlatStack u₁) hE).inter hmA),
      Measure.map_apply hm_symm hmA, Measure.map_apply hm_symm hE, hpre1, hpre2, heval]
  have hshV : Measurable (fun (s : ℕ → V) j ↦ s (1 + j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (1 + j)
  have hshN : Measurable (fun (s : ℕ → ℕ) j ↦ s (1 + j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (1 + j)
  cases ι with
  | move y =>
    have hset : {ω : ARWStack V | flatStream ω x₀ 0 = .move y} =
        {ω | ω.move x₀ 0 = y ∧ ω.sleep x₀ 0 = 0} := by
      ext ω; simp only [Set.mem_ofPred_eq, flatStream_apply, flatInstr_eq_move_iff, blockIndex_zero,
        blockStart_zero, zero_add]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩, fun ⟨h2, h1⟩ ↦ ⟨h1.symm, h2⟩⟩
    have hmA : MeasurableSet {ω : ARWStack V | flatStream ω x₀ 0 = .move y} := by
      rw [hset]
      exact (((measurable_pi_apply 0).comp ((measurable_pi_apply x₀).comp measurable_move))
        (measurableSet_singleton y)).inter
        (((measurable_pi_apply 0).comp ((measurable_pi_apply x₀).comp measurable_sleep))
          (measurableSet_singleton 0))
    let AM : Set (V → ℕ → V) := (fun ξ : V → ℕ → V ↦ ξ x₀) ⁻¹' ((fun s : ℕ → V ↦ s 0) ⁻¹' {y})
    let AS : Set (V → ℕ → ℕ) := (fun g : V → ℕ → ℕ ↦ g x₀) ⁻¹' ((fun s : ℕ → ℕ ↦ s 0) ⁻¹' {0})
    have hmM0 : MeasurableSet ((fun s : ℕ → V ↦ s 0) ⁻¹' {y}) :=
      (measurable_pi_apply 0) (measurableSet_singleton y)
    have hmS0 : MeasurableSet ((fun s : ℕ → ℕ ↦ s 0) ⁻¹' {0}) :=
      (measurable_pi_apply 0) (measurableSet_singleton 0)
    have hM1 : (μM.restrict AM).map
        (fun ξ : V → ℕ → V ↦ Function.update ξ x₀ fun j ↦ ξ x₀ (1 + j)) = (μM AM) • μM := by
      have hm0 : siteMoveStackMeasure adj x₀ ((fun s : ℕ → V ↦ s 0) ⁻¹' {y}) =
          siteMoveStepMeasure adj x₀ {y} := by
        rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton y)]
        exact congrArg (· {y})
          (Measure.infinitePi_map_eval (fun _ : ℕ ↦ siteMoveStepMeasure adj x₀) 0)
      have hμ0 : μM AM = siteMoveStackMeasure adj x₀ ((fun s : ℕ → V ↦ s 0) ⁻¹' {y}) := by
        dsimp only [μM]; rw [← Measure.map_apply (measurable_pi_apply x₀) hmM0]
        exact congrArg (fun ν : Measure (ℕ → V) ↦ ν ((fun s : ℕ → V ↦ s 0) ⁻¹' {y}))
          (Measure.infinitePi_map_eval (siteMoveStackMeasure adj) x₀)
      have hstep_m : ((siteMoveStackMeasure adj x₀).restrict ((fun s : ℕ → V ↦ s 0) ⁻¹' {y})).map
          (fun s j ↦ s (1 + j)) =
          (siteMoveStackMeasure adj x₀ ((fun s : ℕ → V ↦ s 0) ⁻¹' {y})) •
            siteMoveStackMeasure adj x₀ := by
        rw [hm0]
        exact infinitePi_restrict_zero_map_shift (siteMoveStepMeasure adj x₀)
          (measurableSet_singleton y)
      rw [hμ0]
      exact infinitePi_restrict_eval_map_update (siteMoveStackMeasure adj) x₀ hmM0 hshV hstep_m
    have hS1 : (μS.restrict AS).map
        (fun g : V → ℕ → ℕ ↦ Function.update g x₀ fun j ↦ g x₀ (1 + j)) = (μS AS) • μS := by
      have hm0 : siteSleepStackMeasure lam ((fun s : ℕ → ℕ ↦ s 0) ⁻¹' {0}) =
          geometricMeasure (sleepSuccessProb lam) {0} := by
        rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0)]
        exact congrArg (· {0})
          (Measure.infinitePi_map_eval (fun _ : ℕ ↦ geometricMeasure (sleepSuccessProb lam)) 0)
      have hμ0 : μS AS = siteSleepStackMeasure lam ((fun s : ℕ → ℕ ↦ s 0) ⁻¹' {0}) := by
        dsimp only [μS]; rw [← Measure.map_apply (measurable_pi_apply x₀) hmS0]
        exact congrArg (fun ν : Measure (ℕ → ℕ) ↦ ν ((fun s : ℕ → ℕ ↦ s 0) ⁻¹' {0}))
          (Measure.infinitePi_map_eval (fun _ : V ↦ siteSleepStackMeasure lam) x₀)
      have hstep_s : ((siteSleepStackMeasure lam).restrict ((fun s : ℕ → ℕ ↦ s 0) ⁻¹' {0})).map
          (fun s j ↦ s (1 + j)) =
          (siteSleepStackMeasure lam ((fun s : ℕ → ℕ ↦ s 0) ⁻¹' {0})) •
            siteSleepStackMeasure lam := by
        rw [hm0]
        exact infinitePi_restrict_zero_map_shift (geometricMeasure (sleepSuccessProb lam))
          (measurableSet_singleton 0)
      rw [hμ0]
      exact infinitePi_restrict_eval_map_update (fun _ : V ↦ siteSleepStackMeasure lam) x₀ hmS0
        hshN hstep_s
    refine ⟨hmA, hpush hmA ((measurable_pi_apply x₀) hmM0) ((measurable_pi_apply x₀) hmS0)
      (measurable_pi_iff.mpr fun x ↦ by
        by_cases hx : x = x₀
        · subst hx; simp only [Function.update_self]; exact hshV.comp (measurable_pi_apply x)
        · simpa [hx] using measurable_pi_apply x)
      (measurable_pi_iff.mpr fun x ↦ by
        by_cases hx : x = x₀
        · subst hx; simp only [Function.update_self]; exact hshN.comp (measurable_pi_apply x)
        · simpa [hx] using measurable_pi_apply x)
      hM1 hS1 (by rw [hset]; ext ⟨ξ, g⟩; simp) fun ξ g _ hg ↦ ?_⟩
    have hg0 : g x₀ 0 = 0 := hg
    ext z k
    · by_cases hz : z = x₀
      · subst hz; simp [shiftFlatStack, u₁, stepFlatSite, hg0]
      · simp [shiftFlatStack, u₁, hz]
    · by_cases hz : z = x₀
      · subst hz; simp [shiftFlatStack, u₁, stepFlatSite, hg0]
      · simp [shiftFlatStack, u₁, hz]
  | sleep =>
    have hset : {ω : ARWStack V | flatStream ω x₀ 0 = .sleep} =
        (fun ω : ARWStack V ↦ ω.sleep x₀ 0) ⁻¹' {n : ℕ | 0 < n} := by
      ext ω; simp [flatStream_apply, flatInstr_eq_sleep_iff]
    have hmA : MeasurableSet {ω : ARWStack V | flatStream ω x₀ 0 = .sleep} := by
      rw [hset]
      exact ((measurable_pi_apply 0).comp ((measurable_pi_apply x₀).comp measurable_sleep))
        MeasurableSet.of_discrete
    let AS0 : Set (ℕ → ℕ) := (fun s : ℕ → ℕ ↦ s 0) ⁻¹' {n : ℕ | 0 < n}
    let AS : Set (V → ℕ → ℕ) := (fun g : V → ℕ → ℕ ↦ g x₀) ⁻¹' AS0
    have hmS0 : MeasurableSet AS0 := (measurable_pi_apply 0) MeasurableSet.of_discrete
    have hS1 : (μS.restrict AS).map
        (fun g : V → ℕ → ℕ ↦ Function.update g x₀ (Function.update (g x₀) 0 (g x₀ 0 - 1))) =
        (μS AS) • μS := by
      set γ := geometricMeasure (sleepSuccessProb lam)
      set c := ENNReal.ofReal (1 - (sleepSuccessProb lam : ℝ))
      have h1d : (γ.restrict {n : ℕ | 0 < n}).map (· - 1) = c • γ := by
        refine Measure.ext_of_singleton fun k ↦ ?_
        rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
          Measure.restrict_apply' MeasurableSet.of_discrete, measure_smul_apply_eq,
          show ((· - 1 : ℕ → ℕ) ⁻¹' {k}) ∩ {n : ℕ | 0 < n} = {k + 1} by ext n; simp; omega,
          geometricMeasure_singleton (sleepSuccessProb_ne_zero lam) (k + 1),
          geometricMeasure_singleton (sleepSuccessProb_ne_zero lam) k,
          pow_succ', mul_assoc, ENNReal.ofReal_mul (sub_nonneg.mpr
              (sleepSuccessProb lam).property.2)]
      have hγpos : γ {n : ℕ | 0 < n} = c := by
        have hu := congrArg (fun ν : Measure ℕ ↦ ν Set.univ) h1d
        simpa [Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
          Measure.restrict_apply MeasurableSet.univ, measure_smul_apply_eq] using hu
      have hm0 : siteSleepStackMeasure lam AS0 = γ {n : ℕ | 0 < n} := by
        rw [← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete]
        exact congrArg (fun ν : Measure ℕ ↦ ν {n : ℕ | 0 < n})
          (Measure.infinitePi_map_eval (fun _ : ℕ ↦ γ) 0)
      have hs : ((siteSleepStackMeasure lam).restrict AS0).map
          (fun g : ℕ → ℕ ↦ Function.update g 0 (g 0 - 1)) =
          (siteSleepStackMeasure lam AS0) • siteSleepStackMeasure lam := by
        rw [hm0]
        exact infinitePi_restrict_eval_map_update (fun _ : ℕ ↦ γ) 0 MeasurableSet.of_discrete
          Measurable.of_discrete (by rw [hγpos]; exact h1d)
      have hμ0 : μS AS = siteSleepStackMeasure lam AS0 := by
        dsimp only [μS]; rw [← Measure.map_apply (measurable_pi_apply x₀) hmS0]
        exact congrArg (fun ν : Measure (ℕ → ℕ) ↦ ν AS0)
          (Measure.infinitePi_map_eval (fun _ : V ↦ siteSleepStackMeasure lam) x₀)
      rw [hμ0]
      exact infinitePi_restrict_eval_map_update (fun _ : V ↦ siteSleepStackMeasure lam) x₀ hmS0
        measurable_decZero hs
    refine ⟨hmA, hpush hmA MeasurableSet.univ ((measurable_pi_apply x₀) hmS0) measurable_id
      (measurable_pi_iff.mpr fun x ↦ by
        by_cases hx : x = x₀
        · subst hx; simp only [Function.update_self]
          exact measurable_decZero.comp (measurable_pi_apply x)
        · simpa [hx] using measurable_pi_apply x)
      (by rw [Measure.restrict_univ, Measure.map_id, measure_univ, one_smul]) hS1
      (by rw [hset]; ext ⟨ξ, g⟩; simp [AS0]) fun ξ g _ hg ↦ ?_⟩
    have hgne : g x₀ 0 ≠ 0 := Nat.ne_of_gt hg
    ext z k
    · by_cases hz : z = x₀
      · subst hz; simp [shiftFlatStack, u₁, stepFlatSite, hgne]
      · simp [shiftFlatStack, u₁, hz]
    · by_cases hz : z = x₀
      · subst hz; simp [shiftFlatStack, u₁, stepFlatSite, hgne]
      · simp [shiftFlatStack, u₁, hz]

private lemma shiftFlatStack_add {V : Type*} (u₁ u₂ : V → ℕ) (ω : ARWStack V) :
    shiftFlatStack u₂ (shiftFlatStack u₁ ω) = shiftFlatStack (fun x ↦ u₁ x + u₂ x) ω := by
  ext x k <;> simp [shiftFlatStack, ← Function.iterate_add_apply, Nat.add_comm]

private lemma map_restrict_flatPrefix_shiftFlatStack {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (lam : ℝ) (Λ : Finset V) :
    ∀ (N : ℕ) (u : V → ℕ), (∀ x ∉ Λ, u x = 0) → ∑ x ∈ Λ, u x = N →
      ∀ ιs : V → ℕ → ARWInstr V,
        MeasurableSet {ω : ARWStack V | ∀ x ∈ Λ, ∀ t < u x, flatStream ω x t = ιs x t} ∧
          ((arwStackMeasure adj lam).restrict
              {ω | ∀ x ∈ Λ, ∀ t < u x, flatStream ω x t = ιs x t}).map (shiftFlatStack u) =
            (arwStackMeasure adj lam {ω | ∀ x ∈ Λ, ∀ t < u x, flatStream ω x t = ιs x t}) •
              arwStackMeasure adj lam := by
  classical
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  intro N; induction N with
  | zero =>
    intro u hu_out hsum ιs
    have hu0 : u = 0 := funext fun x ↦
      if hx : x ∈ Λ then (Finset.sum_eq_zero_iff.mp hsum) x hx else hu_out x hx
    subst hu0
    have hset : {ω : ARWStack V | ∀ x ∈ Λ, ∀ t < (0 : V → ℕ) x, flatStream ω x t = ιs x t} =
        Set.univ := by ext ω; simp
    have hid : shiftFlatStack (0 : V → ℕ) = id := by ext ω x k <;> rfl
    rw [hset, hid, Measure.restrict_univ, Measure.map_id, measure_univ, one_smul]
    exact ⟨MeasurableSet.univ, rfl⟩
  | succ N ih =>
    intro u hu_out hsum ιs
    have hex : ∃ x₀ ∈ Λ, 0 < u x₀ := by
      by_contra hno; push Not at hno
      have := Finset.sum_eq_zero fun x hx ↦ Nat.le_zero.mp (hno x hx); omega
    rcases hex with ⟨x₀, hx₀Λ, hx₀pos⟩
    let u₁ : V → ℕ := Function.update 0 x₀ 1
    let u' : V → ℕ := Function.update u x₀ (u x₀ - 1)
    have hu_eq : u = fun x ↦ u₁ x + u' x := funext fun x ↦ by
      by_cases hx : x = x₀
      · subst hx; simp [u₁, u']; omega
      · simp [u₁, u', hx]
    have hu'_out : ∀ x ∉ Λ, u' x = 0 := fun x hx ↦ by
      simp [u', show x ≠ x₀ from fun h ↦ hx (h ▸ hx₀Λ), hu_out x hx]
    have hsum' : ∑ x ∈ Λ, u' x = N := by
      have := Finset.add_sum_erase Λ u hx₀Λ; have := Finset.add_sum_erase Λ u' hx₀Λ
      have her : ∑ x ∈ Λ.erase x₀, u' x = ∑ x ∈ Λ.erase x₀, u x :=
        Finset.sum_congr rfl fun x hx ↦ by simp [u', (Finset.mem_erase.mp hx).1]
      simp only [u', Function.update_self] at *; omega
    let ιs' : V → ℕ → ARWInstr V := fun x t ↦ if x = x₀ then ιs x₀ (1 + t) else ιs x t
    rcases map_restrict_flatStream_zero_shiftFlatOnce hadj lam x₀ (ιs x₀ 0) with ⟨hm0, hstep0⟩
    rcases ih u' hu'_out hsum' ιs' with ⟨hm', hstep'⟩
    set A₀ : Set (ARWStack V) := {ω | flatStream ω x₀ 0 = ιs x₀ 0}
    set A' : Set (ARWStack V) := {ω | ∀ x ∈ Λ, ∀ t < u' x, flatStream ω x t = ιs' x t}
    have hsplit : {ω : ARWStack V | ∀ x ∈ Λ, ∀ t < u x, flatStream ω x t = ιs x t} =
        A₀ ∩ shiftFlatStack u₁ ⁻¹' A' := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, A₀, A',
        flatStream_shiftFlatStack]
      refine ⟨fun h ↦ ⟨h x₀ hx₀Λ 0 hx₀pos, fun x hx t ht ↦ ?_⟩, fun ⟨h0, hrest⟩ x hx t ht ↦ ?_⟩
      · rcases eq_or_ne x x₀ with rfl | hxx₀
        · simp only [u', Function.update_self] at ht
          simpa [u₁, ιs'] using h x hx₀Λ (1 + t) (by omega)
        · have hu'x : u' x = u x := Function.update_of_ne hxx₀ _ u
          simpa [u₁, ιs', hxx₀] using h x hx t (hu'x ▸ ht)
      · rcases eq_or_ne x x₀ with rfl | hxx₀
        · cases t with
          | zero => exact h0
          | succ k =>
            simpa [u₁, ιs', Nat.add_comm 1 k] using
              hrest x hx₀Λ k (by simp only [u', Function.update_self]; omega)
        · have hu'x : u' x = u x := Function.update_of_ne hxx₀ _ u
          simpa [u₁, ιs', hxx₀] using hrest x hx t (hu'x.symm ▸ ht)
    have hm_tot : MeasurableSet (A₀ ∩ shiftFlatStack u₁ ⁻¹' A') :=
      hm0.inter ((measurable_shiftFlatStack u₁) hm')
    rw [hsplit]
    refine ⟨hm_tot, Measure.ext fun E hE ↦ ?_⟩
    have hcomp : shiftFlatStack u = shiftFlatStack u' ∘ shiftFlatStack u₁ := by
      funext ω; rw [hu_eq, ← shiftFlatStack_add]; rfl
    have hswap : shiftFlatStack u₁ ⁻¹' (shiftFlatStack u' ⁻¹' E) ∩
          (A₀ ∩ shiftFlatStack u₁ ⁻¹' A') =
        shiftFlatStack u₁ ⁻¹' (shiftFlatStack u' ⁻¹' E ∩ A') ∩ A₀ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [Measure.map_apply (measurable_shiftFlatStack u) hE, Measure.restrict_apply' hm_tot,
      measure_smul_apply_eq, hcomp, Set.preimage_comp, hswap, ← Measure.restrict_apply' hm0,
      ← Measure.map_apply (measurable_shiftFlatStack u₁)
        (((measurable_shiftFlatStack u') hE).inter hm'),
      hstep0, measure_smul_apply_eq, ← Measure.restrict_apply' hm',
      ← Measure.map_apply (measurable_shiftFlatStack u') hE, hstep', measure_smul_apply_eq,
      Set.inter_comm A₀ _, ← Measure.restrict_apply' hm0,
      ← Measure.map_apply (measurable_shiftFlatStack u₁) hm', hstep0, measure_smul_apply_eq,
      mul_assoc]

/-- Transition matrix `P_v(w, w')` of the single-site driven ("wired") ARW Markov chain on
`Λ → Bool` at driving site `v : V`. -/
noncomputable def wiredSingleSiteMatrix {V : Type*} [DecidableEq V] [MeasurableSpace V]
    (Λ : Finset V) (adj : V → Finset V) (lam : ℝ) (v : V) :
    Matrix (Λ → Bool) (Λ → Bool) ℝ :=
  fun w w' ↦ (arwStackMeasure adj lam).real
    {ω | terminalBoolConfig Λ (wiredAddActive Λ v w) ω = w'}

/-- Definitional expansion of `wiredSingleSiteMatrix`. -/
theorem wiredSingleSiteMatrix_def {V : Type*} [DecidableEq V] [MeasurableSpace V]
    (Λ : Finset V) (adj : V → Finset V) (lam : ℝ) (v : V) :
    wiredSingleSiteMatrix Λ adj lam v =
      fun w w' ↦ (arwStackMeasure adj lam).real
        {ω | terminalBoolConfig Λ (wiredAddActive Λ v w) ω = w'} := by rfl

@[simp]
theorem wiredSingleSiteMatrix_apply {V : Type*} [DecidableEq V] [MeasurableSpace V]
    (Λ : Finset V) (adj : V → Finset V) (lam : ℝ) (v : V) (w w' : Λ → Bool) :
    wiredSingleSiteMatrix Λ adj lam v w w' =
      (arwStackMeasure adj lam).real
        {ω | terminalBoolConfig Λ (wiredAddActive Λ v w) ω = w'} := by rfl

/-- `wiredSingleSiteMatrix Λ adj lam v` is a row-stochastic matrix whenever every `adj x` is
nonempty. -/
theorem isStochasticMatrix_wiredSingleSiteMatrix {V : Type*} [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (Λ : Finset V) {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (lam : ℝ) (v : V) :
    IsStochasticMatrix (wiredSingleSiteMatrix Λ adj lam v) := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  rw [isStochasticMatrix_iff]
  refine ⟨fun _ _ ↦ measureReal_nonneg, fun w ↦ ?_⟩
  simp only [wiredSingleSiteMatrix_apply]
  have hm (w' : Λ → Bool) : MeasurableSet
      {ω : ARWStack V | terminalBoolConfig Λ (wiredAddActive Λ v w) ω = w'} :=
    (measurable_terminalBoolConfig Λ (wiredAddActive Λ v w)) (measurableSet_singleton w')
  have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (Λ → Bool))
      (fun w' : Λ → Bool ↦
        {ω : ARWStack V | terminalBoolConfig Λ (wiredAddActive Λ v w) ω = w'}) :=
    fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne (Eq.trans (Set.mem_ofPred_eq.mp h1).symm (Set.mem_ofPred_eq.mp h2))
  rw [← measureReal_biUnion_finset hpw (fun w' _ ↦ hm w'),
    show (⋃ w' ∈ (Finset.univ : Finset (Λ → Bool)),
      {ω : ARWStack V | terminalBoolConfig Λ (wiredAddActive Λ v w) ω = w'}) = Set.univ by
      ext ω; simp, probReal_univ]

private lemma toppleOn_eq_of_flatStream_eq {V : Type*} [DecidableEq V] {Λ : Finset V}
    {ω₁ ω₂ : ARWStack V} {η₀ : V → ARWState} {α : List V} (hmem : ∀ z ∈ α, z ∈ Λ)
    (heq : ∀ x ∈ Λ, ∀ t < wordOdom α x, flatStream ω₁ x t = flatStream ω₂ x t) :
    toppleOn Λ ω₁ η₀ α = toppleOn Λ ω₂ η₀ α ∧
      (IsLegalSeq Λ ω₁ η₀ α ↔ IsLegalSeq Λ ω₂ η₀ α) := by
  induction α with
  | nil => exact ⟨rfl, Iff.rfl⟩
  | cons x β ih =>
    have hxΛ : x ∈ Λ := hmem x List.mem_cons_self
    rcases ih (fun z hz ↦ hmem z (List.mem_cons_of_mem x hz))
      (fun z hz t ht ↦ heq z hz t (lt_of_lt_of_le ht (by simp [wordOdom_cons]))) with ⟨htop, hleg⟩
    have hfx : flatInstr (ω₁.move x) (ω₁.sleep x) (wordOdom β x) =
        flatInstr (ω₂.move x) (ω₂.sleep x) (wordOdom β x) :=
      heq x hxΛ (wordOdom β x) (by simp)
    exact ⟨by simp [toppleOn_cons, htop, hfx], by simp [isLegalSeq_cons, hleg, htop]⟩

/-- **General Markovian Abelian composition law**: for any initial `ARWState` configuration `η₀` and
site `u ∈ Λ` on a finite volume `Λ` such that both `η₀` and `update η₀ u (η₀ u).addActive`
stabilize almost surely on `Λ`, adding an active particle at `u` and stabilizing induces the exact
distribution obtained by pushing the terminal sleeping law of `η₀` forward by one step of
`wiredSingleSiteMatrix Λ adj lam u`. -/
theorem measureReal_terminalBoolConfig_update_addActive_of_ae_stabilizesOn {V : Type*}
    [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] {Λ : Finset V}
    {adj : V → Finset V} (hadj : ∀ x, (adj x).Nonempty) {lam : ℝ} {η₀ : V → ARWState} {u : V}
    (hu : u ∈ Λ)
    (hstab₀_ae : ∀ᵐ ω ∂arwStackMeasure adj lam, StabilizesOn Λ ω η₀)
    (hstab₁_ae : ∀ᵐ ω ∂arwStackMeasure adj lam,
      StabilizesOn Λ ω (Function.update η₀ u (η₀ u).addActive))
    (w' : Λ → Bool) :
    (arwStackMeasure adj lam).real
        {ω | terminalBoolConfig Λ (Function.update η₀ u (η₀ u).addActive) ω = w'} =
      ((fun w ↦ (arwStackMeasure adj lam).real {ω | terminalBoolConfig Λ η₀ ω = w}) ᵥ*
        wiredSingleSiteMatrix Λ adj lam u) w' := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  set P := arwStackMeasure adj lam; set η₁ := Function.update η₀ u (η₀ u).addActive
  have hjoint (w : Λ → Bool) :
      P ({ω | terminalBoolConfig Λ η₀ ω = w} ∩ {ω | terminalBoolConfig Λ η₁ ω = w'}) =
        P {ω | terminalBoolConfig Λ η₀ ω = w} *
          P {ω | terminalBoolConfig Λ (wiredAddActive Λ u w) ω = w'} := by
    let uOf (f : Λ → ℕ) : V → ℕ := fun x ↦ if hx : x ∈ Λ then f ⟨x, hx⟩ else 0
    let S (f : Λ → ℕ) : Set (ARWStack V) :=
      {ω | StabilizesOn Λ ω η₀} ∩
        (⋂ x : Λ, (fun ω ↦ leastActionFlatOdometer Λ η₀ ω x.val) ⁻¹' {(f x : ℕ∞)}) ∩
        (terminalBoolConfig Λ η₀ ⁻¹' {w})
    have hmS (f : Λ → ℕ) : MeasurableSet (S f) :=
      ((measurableSet_stabilizesOn Λ η₀).inter
        (MeasurableSet.iInter fun x : Λ ↦
          (measurable_leastActionFlatOdometer Λ η₀ x.val) (measurableSet_singleton _))).inter
        ((measurable_terminalBoolConfig Λ η₀) (measurableSet_singleton w))
    have hdisjS : Pairwise (fun f₁ f₂ : Λ → ℕ ↦ Disjoint (S f₁) (S f₂)) := fun f₁ f₂ hf ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hf <| funext fun x ↦ ENat.natCast_inj.mp
        ((by simpa using Set.mem_iInter.mp h1.1.2 x :
            leastActionFlatOdometer Λ η₀ ω x.val = _).symm.trans
          (by simpa using Set.mem_iInter.mp h2.1.2 x))
    have hcell (f : Λ → ℕ) :
        P (S f ∩ {ω | terminalBoolConfig Λ η₁ ω = w'}) =
          P (S f) * P {ω | terminalBoolConfig Λ (wiredAddActive Λ u w) ω = w'} := by
      let u_f := uOf f
      have hu_out : ∀ x ∉ Λ, u_f x = 0 := fun x hx ↦ by simp [u_f, uOf, hx]
      let ValidPrefix := (x : Λ) → Fin (u_f x.val) → Option {y // y ∈ adj x.val}
      let toInstr (x : V) : Option {y // y ∈ adj x} → ARWInstr V
        | none => .sleep
        | some y => .move y.val
      let ιf (p : ValidPrefix) (x : V) (t : ℕ) : ARWInstr V :=
        if hx : x ∈ Λ then if ht : t < u_f x then toInstr x (p ⟨x, hx⟩ ⟨t, ht⟩) else .sleep
        else .sleep
      let cyl (p : ValidPrefix) : Set (ARWStack V) :=
        {ω | ∀ x ∈ Λ, ∀ t < u_f x, flatStream ω x t = ιf p x t}
      have hcyl (p : ValidPrefix) :=
        map_restrict_flatPrefix_shiftFlatStack hadj lam Λ (∑ x ∈ Λ, u_f x) u_f hu_out rfl (ιf p)
      have hdisjP : Pairwise (fun p₁ p₂ : ValidPrefix ↦ Disjoint (cyl p₁) (cyl p₂)) :=
        fun p₁ p₂ hp ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
          apply hp; funext ⟨x, hx⟩ ⟨t, ht⟩
          have heq := (h₁ x hx t ht).symm.trans (h₂ x hx t ht)
          simp only [ιf, hx, ht, ↓reduceDIte] at heq
          cases hp1 : p₁ ⟨x, hx⟩ ⟨t, ht⟩ with
          | none =>
            cases hp2 : p₂ ⟨x, hx⟩ ⟨t, ht⟩ with
            | none => rfl
            | some y2 => simp [toInstr, hp1, hp2] at heq
          | some y1 =>
            cases hp2 : p₂ ⟨x, hx⟩ ⟨t, ht⟩ with
            | none => simp [toInstr, hp1, hp2] at heq
            | some y2 =>
              simp only [toInstr, hp1, hp2, ARWInstr.move.injEq] at heq
              exact congrArg some (Subtype.ext heq)
      have hconst (p : ValidPrefix) : cyl p ∩ S f = ∅ ∨ cyl p ⊆ S f := by
        by_cases hne : (cyl p ∩ S f).Nonempty
        · right; rcases hne with ⟨ω₁, hω₁c, ⟨hstab₁, hod₁⟩, hterm₁⟩
          intro ω₂ hω₂c; rcases (stabilizesOn_iff Λ ω₁ η₀).mp hstab₁ with ⟨α, hα⟩
          have hod_α (x : V) (hx : x ∈ Λ) : wordOdom α x = u_f x := by
            have h1 : leastActionFlatOdometer Λ η₀ ω₁ x = (f ⟨x, hx⟩ : ℕ∞) := by
              simpa using Set.mem_iInter.mp hod₁ ⟨x, hx⟩
            simpa [u_f, uOf, hx] using ENat.natCast_inj.mp
              ((leastActionFlatOdometer_eq_of_isStabilizingSeq hα x).symm.trans h1)
          have heq_top := toppleOn_eq_of_flatStream_eq (η₀ := η₀)
            (fun _ hz ↦ mem_of_isLegalSeq hα.1 hz)
            fun x hx t ht ↦ (hω₁c x hx t (hod_α x hx ▸ ht)).trans
              (hω₂c x hx t (hod_α x hx ▸ ht)).symm
          have hα₂ : IsStabilizingSeq Λ ω₂ η₀ α := ⟨heq_top.2.mp hα.1, heq_top.1 ▸ hα.2⟩
          refine ⟨⟨(stabilizesOn_iff Λ ω₂ η₀).mpr ⟨α, hα₂⟩, Set.mem_iInter.mpr fun x ↦ ?_⟩, ?_⟩
          · simp only [Set.mem_preimage, Set.mem_singleton_iff]
            rw [leastActionFlatOdometer_eq_of_isStabilizingSeq hα₂ x.val,
              ← leastActionFlatOdometer_eq_of_isStabilizingSeq hα x.val]
            simpa using Set.mem_iInter.mp hod₁ x
          · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hterm₁ ⊢
            rw [← hterm₁]; ext x
            simp only [terminalBoolConfig_apply, terminalStateConfig_eq_of_isStabilizingSeq hα₂,
              terminalStateConfig_eq_of_isStabilizingSeq hα, heq_top.1]
        · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
      have hbridge : ∀ᵐ ω ∂P, ω ∈ S f →
          (terminalBoolConfig Λ η₁ ω = w' ↔
            terminalBoolConfig Λ (wiredAddActive Λ u w) (shiftFlatStack u_f ω) = w') := by
        filter_upwards [hstab₁_ae] with ω hstab₁'
          ⟨⟨hstab₀, hod₀⟩, hw₀⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw₀
        rcases (stabilizesOn_iff Λ ω η₀).mp hstab₀ with ⟨α, hα⟩
        have hu_α : wordOdom α = u_f := funext fun x ↦ by
          by_cases hx : x ∈ Λ
          · have h1 : leastActionFlatOdometer Λ η₀ ω x = (f ⟨x, hx⟩ : ℕ∞) := by
              simpa using Set.mem_iInter.mp hod₀ ⟨x, hx⟩
            simpa [u_f, uOf, hx] using ENat.natCast_inj.mp
              ((leastActionFlatOdometer_eq_of_isStabilizingSeq hα x).symm.trans h1)
          · simp [u_f, uOf, hx, wordOdom_eq_zero_of_notMem hα.1 hx]
        rcases toppleOn_update_addActive hu hα.1 with ⟨hα_leg₁, hα_top₁⟩
        have hmid : toppleOn Λ ω η₁ α = wiredAddActive Λ u w := by
          rw [hα_top₁, ← terminalStateConfig_eq_of_isStabilizingSeq hα,
            ← boolToARWConfig_terminalBoolConfig hstab₀, hw₀, wiredAddActive_def]
        rcases (stabilizesOn_iff Λ ω η₁).mp hstab₁' with ⟨γ, hγ⟩
        have hstab_sh : StabilizesOn Λ (shiftFlatStack u_f ω) (wiredAddActive Λ u w) := by
          rw [stabilizesOn_iff_forall_leastActionFlatOdometer_lt_top]
          refine fun x _ ↦ lt_of_le_of_lt (iSup₂_le fun β hβ ↦ ?_)
            (ENat.natCast_lt_top (wordOdom γ x))
          have hle := wordOdom_le_of_isLegalSeq_of_isStabilizingSeq Finset.Subset.rfl ω le_rfl
            ((isLegalSeq_append Λ ω η₁ β α).mpr
              ⟨hα_leg₁, by rwa [hu_α, hmid, isLegalSeqFrom_iff_isLegalSeq_shiftFlatStack]⟩) hγ x
          simp only [wordOdom_append] at hle; exact ENat.natCast_le_natCast.mpr (by omega)
        rcases (stabilizesOn_iff _ _ _).mp hstab_sh with ⟨β, hβ⟩
        have hβα : IsStabilizingSeq Λ ω η₁ (β ++ α) := by
          rw [isStabilizingSeq_iff, isLegalSeq_append, toppleOn_append, hu_α, hmid,
            isLegalSeqFrom_iff_isLegalSeq_shiftFlatStack, toppleOnFrom_eq_toppleOn_shiftFlatStack]
          exact ⟨⟨hα_leg₁, hβ.1⟩, hβ.2⟩
        have hst_eq : terminalStateConfig Λ η₁ ω =
            terminalStateConfig Λ (wiredAddActive Λ u w) (shiftFlatStack u_f ω) := by
          rw [terminalStateConfig_eq_of_isStabilizingSeq hβα,
            terminalStateConfig_eq_of_isStabilizingSeq hβ, toppleOn_append, hu_α, hmid,
            toppleOnFrom_eq_toppleOn_shiftFlatStack]
        rw [show terminalBoolConfig Λ η₁ ω =
            terminalBoolConfig Λ (wiredAddActive Λ u w) (shiftFlatStack u_f ω) by
          ext x; simp [terminalBoolConfig_apply, hst_eq]]
      let E_w' : Set (ARWStack V) := {ω | terminalBoolConfig Λ (wiredAddActive Λ u w) ω = w'}
      have hmEw' : MeasurableSet E_w' :=
        (measurable_terminalBoolConfig Λ (wiredAddActive Λ u w)) (measurableSet_singleton w')
      have hae_union : ∀ᵐ ω ∂P, ω ∈ ⋃ p : ValidPrefix, cyl p := by
        filter_upwards [ae_forall_move_mem_adj_finset hadj lam Λ] with ω hmem
        rw [Set.mem_iUnion]
        refine ⟨fun x t ↦ if flatStream ω x.val t.val = .sleep then none
          else some ⟨ω.move x.val (blockIndex (ω.sleep x.val) t.val), hmem x.val x.property _⟩,
          fun x hx t ht ↦ ?_⟩
        simp only [ιf, hx, ht, ↓reduceDIte]
        by_cases hs : flatStream ω x t = .sleep
        · rw [hs]; simp [toInstr]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim]
          have hlt := lt_blockStart_blockIndex_succ (ω.sleep x) t; rw [blockStart_succ] at hlt
          have hge : ¬ t < blockStart (ω.sleep x) (blockIndex (ω.sleep x) t) +
              ω.sleep x (blockIndex (ω.sleep x) t) :=
            fun h' ↦ hs ((flatInstr_eq_sleep_iff (ω.move x) (ω.sleep x) t).mpr h')
          exact (flatInstr_eq_move_iff (ω.move x) (ω.sleep x) t _).mpr ⟨by omega, rfl⟩
      have hcongr_lhs : P (S f ∩ {ω | terminalBoolConfig Λ η₁ ω = w'}) =
          P (S f ∩ shiftFlatStack u_f ⁻¹' E_w') :=
        measure_congr (hbridge.mono fun _ hω ↦ ⟨fun ⟨hs, h1⟩ ↦ ⟨hs, (hω hs).mp h1⟩,
          fun ⟨hs, h2⟩ ↦ ⟨hs, (hω hs).mpr h2⟩⟩)
      have hdecomp (T : Set (ARWStack V)) (hT : MeasurableSet T) :
          P T = ∑ p : ValidPrefix, P (cyl p ∩ T) := by
        have hun : MeasurableSet (⋃ p : ValidPrefix, cyl p) :=
          MeasurableSet.iUnion fun p ↦ (hcyl p).1
        rw [← measure_inter_add_sdiff T hun,
          measure_mono_null (Set.sdiff_subset_compl _ _) (ae_iff.mp hae_union), add_zero,
          Set.inter_iUnion, measure_iUnion
            (fun p₁ p₂ hp ↦ (hdisjP hp).mono Set.inter_subset_right Set.inter_subset_right)
            (fun p ↦ hT.inter (hcyl p).1), tsum_fintype]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [Set.inter_comm]
      rw [hcongr_lhs, hdecomp _ ((hmS f).inter ((measurable_shiftFlatStack u_f) hmEw')),
        hdecomp (S f) (hmS f), Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases hconst p with hemp | hsub
      · have hemp' : cyl p ∩ (S f ∩ shiftFlatStack u_f ⁻¹' E_w') = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨hc, hs, _⟩ ↦
            Set.eq_empty_iff_forall_notMem.mp hemp ω ⟨hc, hs⟩
        rw [hemp, hemp', measure_empty, zero_mul]
      · rw [Set.inter_eq_left.mpr hsub,
          show cyl p ∩ (S f ∩ shiftFlatStack u_f ⁻¹' E_w') =
            shiftFlatStack u_f ⁻¹' E_w' ∩ cyl p by
            ext ω; exact ⟨fun ⟨hc, _, he⟩ ↦ ⟨he, hc⟩, fun ⟨he, hc⟩ ↦ ⟨hc, hsub hc, he⟩⟩]
        have h := congrArg (fun ν ↦ ν E_w') (hcyl p).2
        rw [Measure.map_apply (measurable_shiftFlatStack u_f) hmEw',
          Measure.restrict_apply' (hcyl p).1, measure_smul_apply_eq] at h
        exact h
    have hae_S : ({ω : ARWStack V | terminalBoolConfig Λ η₀ ω = w} : Set _) =ᵐ[P]
        ⋃ f : Λ → ℕ, S f := by
      filter_upwards [hstab₀_ae] with ω hstab
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun hw ↦ ?_, fun ⟨_, _, hw⟩ ↦ hw⟩
      rcases (stabilizesOn_iff Λ ω η₀).mp hstab with ⟨α, hα⟩
      exact ⟨fun x ↦ wordOdom α x.val, ⟨hstab,
        fun x ↦ leastActionFlatOdometer_eq_of_isStabilizingSeq hα x.val⟩, hw⟩
    have hm_w' : MeasurableSet {ω : ARWStack V | terminalBoolConfig Λ η₁ ω = w'} :=
      (measurable_terminalBoolConfig Λ η₁) (measurableSet_singleton w')
    rw [measure_congr (hae_S.inter Filter.EventuallyEqSet.rfl), measure_congr hae_S,
      Set.iUnion_inter,
      measure_iUnion (fun f₁ f₂ hf ↦ (hdisjS hf).mono Set.inter_subset_left Set.inter_subset_left)
        (fun f ↦ (hmS f).inter hm_w'),
      measure_iUnion hdisjS hmS, ← ENNReal.tsum_mul_right]
    exact tsum_congr hcell
  simp only [Matrix.vecMul, dotProduct, wiredSingleSiteMatrix_apply]
  have hm_w (w : Λ → Bool) : MeasurableSet {ω : ARWStack V | terminalBoolConfig Λ η₀ ω = w} :=
    (measurable_terminalBoolConfig Λ η₀) (measurableSet_singleton w)
  have hm_w' : MeasurableSet {ω : ARWStack V | terminalBoolConfig Λ η₁ ω = w'} :=
    (measurable_terminalBoolConfig Λ η₁) (measurableSet_singleton w')
  have hpart : {ω : ARWStack V | terminalBoolConfig Λ η₁ ω = w'} =
      ⋃ w ∈ (Finset.univ : Finset (Λ → Bool)),
        ({ω | terminalBoolConfig Λ η₀ ω = w} ∩ {ω | terminalBoolConfig Λ η₁ ω = w'}) := by
    ext ω; simp
  have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (Λ → Bool))
      (fun w : Λ → Bool ↦
        {ω : ARWStack V | terminalBoolConfig Λ η₀ ω = w} ∩
          {ω | terminalBoolConfig Λ η₁ ω = w'}) :=
    fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne (Eq.trans (Set.mem_ofPred_eq.mp h1.1).symm (Set.mem_ofPred_eq.mp h2.1))
  rw [hpart, measureReal_biUnion_finset hpw (fun w _ ↦ (hm_w w).inter hm_w')]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [measureReal_def, hjoint w, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

/-- **Markovian Abelian composition law**: for any initial `ARWState` configuration `η₀` and site
`u ∈ Λ` on a finite volume `Λ` admitting escape paths, adding an active particle at `u` and
stabilizing induces the exact distribution obtained by pushing the terminal sleeping law of `η₀`
forward by one step of `wiredSingleSiteMatrix Λ adj lam u`. -/
theorem measureReal_terminalBoolConfig_update_addActive {V : Type*} [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {Λ : Finset V} {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (hEsc : HasEscapePaths adj Λ) (lam : ℝ)
    (η₀ : V → ARWState) {u : V} (hu : u ∈ Λ) (w' : Λ → Bool) :
    (arwStackMeasure adj lam).real
        {ω | terminalBoolConfig Λ (Function.update η₀ u (η₀ u).addActive) ω = w'} =
      ((fun w ↦ (arwStackMeasure adj lam).real {ω | terminalBoolConfig Λ η₀ ω = w}) ᵥ*
        wiredSingleSiteMatrix Λ adj lam u) w' :=
  measureReal_terminalBoolConfig_update_addActive_of_ae_stabilizesOn hadj hu
    (ae_stabilizesOn_arwState hadj hEsc lam η₀)
    (ae_stabilizesOn_arwState hadj hEsc lam _) w'

end FlatStreamMarkov

end ProbabilityTheory
