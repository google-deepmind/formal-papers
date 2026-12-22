module

public import PaperLib.Optimization.GameTheory.GraphicalGame.Defs

import Mathlib.Data.Fintype.Card

/-!
# Merged Cyclic Outcomes, Player Rank Conditions, and Catch-22 Conjectures

This module develops outcome merging, player rank vectors, rank conditions, per-game
Nash-solvability properties, and canonical open conjectures for deterministic graphical (DG) games
(`GameTheory.GraphicalGame`) over arbitrary player types `ι` and position quivers `V` under
standard Lean axioms: merged cyclic outcomes (`MergedOutcome`, `mergeCyclic`,
`mergeCyclicEquivOfSubsingletonInner`, `mergedNormalForm`); player ranks and rank conditions
(`playerRank`, `mergedPlayerRank`, `ConditionC0`, `MergedConditionC0`, `ConditionC22`,
`MergedConditionC22`); contiguous preference lifting (`liftMergedPref`) and the per-game
implication diamond (`SatisfiesC0Property`, `SatisfiesMergedC0Property`, `Catch22Property`,
`MergedCatch22Property`); and universe-polymorphic open conjectures (`ConjectureC0`,
`ConjectureC0Merged`, `Catch22Conjecture`, `ConjectureC22Merged`, `ConjectureC22UniqueCyclic`,
`PlayOnceNashSolvableConjecture`).

## References

* Bogdan Butyrin, Vladimir Gurvich, Anton Lutsenko, Mariya Naumova, Maxim Peskin, *A
  counterexample to conjecture "Catch 22"*, arXiv:2406.14587 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function

namespace GameTheory
namespace GraphicalGame

universe uι uV uE

section RankTheory
variable {ι : Type uι} {V : Type uV} [Quiver.{uE} V]

/-! ### Merged Cyclic Outcomes -/

/-- Outcome `ω` is inner if and only if it is not terminal. -/
theorem Outcome.isInner_iff_not_isTerminal {G : GraphicalGame ι V} {ω : G.Outcome} :
    ω.IsInner ↔ ¬ ω.IsTerminal := by rw [Outcome.isInner_iff, Outcome.isTerminal_iff]

/-- Outcome `ω` is terminal if and only if it is not inner. -/
theorem Outcome.isTerminal_iff_not_isInner {G : GraphicalGame ι V} {ω : G.Outcome} :
    ω.IsTerminal ↔ ¬ ω.IsInner := by rw [Outcome.isTerminal_iff, Outcome.isInner_iff, not_not]

/-- Merged outcome type of a deterministic graphical game structure `G`, preserving each terminal
outcome individually while merging all inner cyclic outcomes (when `G` possesses at least one
inner outcome) into a single cyclic outcome. -/
inductive MergedOutcome (G : GraphicalGame ι V) : Type uV where
  /-- Distinct terminal outcome associated with a sink strongly connected component. -/
  | terminal (ω : G.Outcome) (h : ω.IsTerminal) : MergedOutcome G
  /-- Merged cyclic outcome representing all inner cyclic outcomes when at least one exists. -/
  | cyclic (h : ∃ ω : G.Outcome, ω.IsInner) : MergedOutcome G

/-- Any two witnesses of `MergedOutcome.cyclic` represent the same merged cyclic outcome. -/
theorem MergedOutcome.cyclic_eq_cyclic {G : GraphicalGame ι V}
    (h₁ h₂ : ∃ ω : G.Outcome, ω.IsInner) : MergedOutcome.cyclic h₁ = MergedOutcome.cyclic h₂ :=
  rfl

/-- Decidable equality on `G.MergedOutcome` induced by decidable equality on strongly connected
components. -/
instance instDecidableEqMergedOutcome (G : GraphicalGame ι V) [DecidableEq G.toDigraph.SCC] :
    DecidableEq G.MergedOutcome
  | .terminal ω₁ _, .terminal ω₂ _ =>
    if h : @Eq G.Outcome ω₁ ω₂ then isTrue (by cases h; rfl)
    else isFalse (fun heq ↦ h (by injection heq))
  | .terminal _ _, .cyclic _ => isFalse (fun h ↦ nomatch h)
  | .cyclic _, .terminal _ _ => isFalse (fun h ↦ nomatch h)
  | .cyclic _, .cyclic _ => isTrue rfl

/-- Canonical outcome-merging map sending each terminal outcome to itself and collapsing every
inner cyclic outcome to `MergedOutcome.cyclic`. -/
noncomputable def mergeCyclic (G : GraphicalGame ι V) (ω : G.Outcome) : G.MergedOutcome := by
  classical exact if h : ω.IsTerminal then .terminal ω h
    else .cyclic ⟨ω, Outcome.isInner_iff_not_isTerminal.mpr h⟩

theorem mergeCyclic_of_isTerminal (G : GraphicalGame ι V) {ω : G.Outcome} (h : ω.IsTerminal) :
    G.mergeCyclic ω = .terminal ω h := by classical exact dite_eq_left_of_eq_true (eq_true h)

theorem mergeCyclic_of_isInner (G : GraphicalGame ι V) {ω : G.Outcome} (h : ω.IsInner) :
    G.mergeCyclic ω = .cyclic ⟨ω, h⟩ := by
  classical exact dite_eq_right_of_eq_false (eq_false (Outcome.isInner_iff_not_isTerminal.mp h))

@[simp] theorem mergeCyclic_of_isSink (G : GraphicalGame ι V) {ω : G.Outcome} (h : ω.val.IsSink) :
    G.mergeCyclic ω = .terminal ω (Outcome.isTerminal_iff.mpr h) :=
  G.mergeCyclic_of_isTerminal (Outcome.isTerminal_iff.mpr h)

@[simp] theorem mergeCyclic_of_not_isSink (G : GraphicalGame ι V) {ω : G.Outcome}
    (h : ¬ ω.val.IsSink) : G.mergeCyclic ω = .cyclic ⟨ω, Outcome.isInner_iff.mpr h⟩ :=
  G.mergeCyclic_of_isInner (Outcome.isInner_iff.mpr h)

/-- `G.mergeCyclic ω` equals `MergedOutcome.terminal a ha` if and only if `ω = a`. -/
@[simp] theorem mergeCyclic_eq_terminal_iff (G : GraphicalGame ι V) {ω a : G.Outcome}
    (ha : a.IsTerminal) : G.mergeCyclic ω = .terminal a ha ↔ ω = a := by
  rcases G.outcome_isTerminal_or_isInner ω with hω | hω
  · rw [G.mergeCyclic_of_isTerminal hω]; exact ⟨(fun h ↦ by injection h), (fun h ↦ by cases h; rfl)⟩
  · rw [G.mergeCyclic_of_isInner hω]
    exact ⟨(fun h ↦ nomatch h), (fun h ↦ by
      subst h; exact (G.outcome_not_isTerminal_and_isInner ω ⟨ha, hω⟩).elim)⟩

/-- `G.mergeCyclic ω` equals `MergedOutcome.cyclic hc` if and only if `ω` is inner. -/
@[simp] theorem mergeCyclic_eq_cyclic_iff (G : GraphicalGame ι V) {ω : G.Outcome}
    (hc : ∃ c : G.Outcome, c.IsInner) : G.mergeCyclic ω = .cyclic hc ↔ ω.IsInner := by
  rcases G.outcome_isTerminal_or_isInner ω with hω | hω
  · rw [G.mergeCyclic_of_isTerminal hω]
    exact ⟨(fun h ↦ nomatch h), (fun hi ↦ (G.outcome_not_isTerminal_and_isInner ω ⟨hω, hi⟩).elim)⟩
  · rw [G.mergeCyclic_of_isInner hω]; exact ⟨(fun _ ↦ hω), (fun _ ↦ rfl)⟩

/-- `G.mergeCyclic` is unconditionally surjective, even when `G` has no inner outcomes. -/
theorem mergeCyclic_surjective (G : GraphicalGame ι V) : Function.Surjective G.mergeCyclic := by
  rintro (⟨ω, hω⟩ | ⟨ω, hω⟩)
  exacts [⟨ω, G.mergeCyclic_of_isTerminal hω⟩, ⟨ω, G.mergeCyclic_of_isInner hω⟩]

/-- When `V` is finite, `G.MergedOutcome` is finite. -/
instance instFiniteMergedOutcome [Finite V] (G : GraphicalGame ι V) : Finite G.MergedOutcome :=
  Finite.of_surjective G.mergeCyclic G.mergeCyclic_surjective

/-- When `G` has at most one inner outcome, `G.mergeCyclic` is injective. -/
theorem mergeCyclic_injective_of_subsingleton_inner (G : GraphicalGame ι V)
    (hsub : Subsingleton {ω : G.Outcome // ω.IsInner}) : Function.Injective G.mergeCyclic := by
  intro ω₁ ω₂ heq; rcases G.outcome_isTerminal_or_isInner ω₁ with h₁ | h₁
  · exact ((G.mergeCyclic_eq_terminal_iff h₁).mp
      (heq.symm.trans (G.mergeCyclic_of_isTerminal h₁))).symm
  · have h₂ := (G.mergeCyclic_eq_cyclic_iff ⟨ω₁, h₁⟩).mp
      (heq.symm.trans (G.mergeCyclic_of_isInner h₁))
    exact congrArg Subtype.val (hsub.elim ⟨ω₁, h₁⟩ ⟨ω₂, h₂⟩)

/-- Canonical equivalence `G.Outcome ≃ G.MergedOutcome` when `G` has at most one inner cyclic
outcome (covering both games with zero inner outcomes and games with a unique inner outcome). -/
noncomputable def mergeCyclicEquivOfSubsingletonInner (G : GraphicalGame ι V)
    (hsub : Subsingleton {ω : G.Outcome // ω.IsInner}) : G.Outcome ≃ G.MergedOutcome where
  toFun := G.mergeCyclic
  invFun | .terminal ω _ => ω | .cyclic h => h.choose
  left_inv ω := by
    rcases G.outcome_isTerminal_or_isInner ω with hω | hω
    · simp only [G.mergeCyclic_of_isTerminal hω]
    · simp only [G.mergeCyclic_of_isInner hω]
      exact congrArg Subtype.val (hsub.elim ⟨_, Exists.choose_spec ⟨ω, hω⟩⟩ ⟨ω, hω⟩)
  right_inv := by
    rintro (⟨ω, hω⟩ | h)
    · exact G.mergeCyclic_of_isTerminal hω
    · exact G.mergeCyclic_of_isInner h.choose_spec

@[simp] theorem mergeCyclicEquivOfSubsingletonInner_apply (G : GraphicalGame ι V)
    (hsub : Subsingleton {ω : G.Outcome // ω.IsInner}) (ω : G.Outcome) :
    G.mergeCyclicEquivOfSubsingletonInner hsub ω = G.mergeCyclic ω := by rfl

@[simp] theorem mergeCyclicEquivOfSubsingletonInner_symm_terminal (G : GraphicalGame ι V)
    (hsub : Subsingleton {ω : G.Outcome // ω.IsInner}) (ω : G.Outcome) (hω : ω.IsTerminal) :
    (G.mergeCyclicEquivOfSubsingletonInner hsub).symm (.terminal ω hω) = ω := by rfl

/-- Merged normal-form game form `G.mergeCyclic ∘ G.normalForm` of a finite DG game structure. -/
noncomputable def mergedNormalForm [Fintype V] (G : GraphicalGame ι V) :
    G.StrategyProfile → G.MergedOutcome := G.mergeCyclic ∘ G.normalForm

theorem mergedNormalForm_def [Fintype V] (G : GraphicalGame ι V) :
    G.mergedNormalForm = G.mergeCyclic ∘ G.normalForm := by rfl

@[simp] theorem mergedNormalForm_apply [Fintype V] (G : GraphicalGame ι V) (x : G.StrategyProfile) :
    G.mergedNormalForm x = G.mergeCyclic (G.normalForm x) := by rfl

/-- Nash-solvability of `G.normalForm` implies Nash-solvability of `G.mergedNormalForm`. -/
theorem isNashSolvable_mergedNormalForm_of_isNashSolvable [DecidableEq ι] [Fintype V]
    {G : GraphicalGame ι V} (h : IsNashSolvable G.normalForm) :
    IsNashSolvable G.mergedNormalForm := isNashSolvable_map_outcomes G.mergeCyclic h

/-! ### Player Rank Vector and Rank Conditions -/

private theorem linearOrder_lt_asymm {α : Type*} (L : LinearOrder α) {x y : α}
    (h₁ : L.lt x y) (h₂ : L.lt y x) : False := by let _ := L; exact lt_asymm h₁ h₂

private theorem linearOrder_lt_of_not_lt_of_ne {α : Type*} (L : LinearOrder α) {x y : α}
    (hnot : ¬ L.lt y x) (hne : x ≠ y) : L.lt x y := by
  let _ := L; exact lt_of_le_of_ne (le_of_not_gt hnot) hne

/-- Rank of player `i` under preference profile `pref`: the number of terminal outcomes strictly
worse than at least one inner cyclic outcome according to `pref i`. -/
noncomputable def playerRank [Finite V] (G : GraphicalGame ι V)
    (pref : ι → LinearOrder G.Outcome) (i : ι) : ℕ := by
  classical exact (G.terminalOutcomes.filter fun a ↦ ∃ c ∈ G.innerOutcomes, (pref i).lt a c).card

/-- Filter-cardinality expression for `playerRank` under any decidability instance. -/
theorem playerRank_eq_card_filter [Finite V] (G : GraphicalGame ι V)
    (pref : ι → LinearOrder G.Outcome) (i : ι)
    [DecidablePred fun a : G.Outcome ↦ ∃ c ∈ G.innerOutcomes, (pref i).lt a c] :
    G.playerRank pref i =
      (G.terminalOutcomes.filter fun a ↦ ∃ c ∈ G.innerOutcomes, (pref i).lt a c).card := by
  dsimp only [playerRank]; congr

/-- Every player's rank is bounded by the total number of terminal outcomes. -/
theorem playerRank_le_card_terminalOutcomes [Finite V] (G : GraphicalGame ι V)
    (pref : ι → LinearOrder G.Outcome) (i : ι) :
    G.playerRank pref i ≤ G.terminalOutcomes.card := by
  classical rw [G.playerRank_eq_card_filter]; exact Finset.card_filter_le _ _

/-- Merged rank of player `i` under merged preference profile `pref'`: the number of terminal
outcomes strictly worse than the merged cyclic outcome according to `pref' i`. -/
noncomputable def mergedPlayerRank [Finite V] (G : GraphicalGame ι V)
    (pref' : ι → LinearOrder G.MergedOutcome) (i : ι) : ℕ := by
  classical exact (G.terminalOutcomes.filter fun a ↦
    ∃ (ha : a.IsTerminal) (hc : ∃ c : G.Outcome, c.IsInner),
      (pref' i).lt (.terminal a ha) (.cyclic hc)).card

/-- Filter-cardinality expression for `mergedPlayerRank` under any decidability instance. -/
theorem mergedPlayerRank_eq_card_filter [Finite V] (G : GraphicalGame ι V)
    (pref' : ι → LinearOrder G.MergedOutcome) (i : ι)
    [DecidablePred fun a : G.Outcome ↦ ∃ (ha : a.IsTerminal) (hc : ∃ c : G.Outcome, c.IsInner),
      (pref' i).lt (.terminal a ha) (.cyclic hc)] :
    G.mergedPlayerRank pref' i = (G.terminalOutcomes.filter fun a ↦
      ∃ (ha : a.IsTerminal) (hc : ∃ c : G.Outcome, c.IsInner),
        (pref' i).lt (.terminal a ha) (.cyclic hc)).card := by
  dsimp only [mergedPlayerRank]; congr

/-- Condition `C0`: every player strictly prefers every terminal outcome over every inner cyclic
outcome. -/
def ConditionC0 (G : GraphicalGame ι V) (pref : ι → LinearOrder G.Outcome) : Prop :=
  ∀ (i : ι) (a : G.Outcome), a.IsTerminal → ∀ (c : G.Outcome), c.IsInner → (pref i).lt c a

theorem conditionC0_def (G : GraphicalGame ι V) (pref : ι → LinearOrder G.Outcome) :
    G.ConditionC0 pref = (∀ (i : ι) (a : G.Outcome), a.IsTerminal →
      ∀ (c : G.Outcome), c.IsInner → (pref i).lt c a) := by rfl

@[grind =] theorem conditionC0_iff {G : GraphicalGame ι V} {pref : ι → LinearOrder G.Outcome} :
    G.ConditionC0 pref ↔ ∀ (i : ι) (a : G.Outcome), a.IsTerminal →
      ∀ (c : G.Outcome), c.IsInner → (pref i).lt c a := Iff.rfl

/-- `ConditionC0` holds if and only if every player has rank `0`. -/
theorem conditionC0_iff_forall_playerRank_eq_zero [Finite V] (G : GraphicalGame ι V)
    (pref : ι → LinearOrder G.Outcome) : G.ConditionC0 pref ↔ ∀ i : ι, G.playerRank pref i = 0 := by
  classical
  refine ⟨fun hc0 i ↦ ?_, fun hzero i a ha c hc ↦ ?_⟩
  · rw [G.playerRank_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro a ha ⟨c, hc, hlt⟩
    exact linearOrder_lt_asymm (pref i) hlt
      (hc0 i a (G.mem_terminalOutcomes.mp ha) c (G.mem_innerOutcomes.mp hc))
  · have hemp := Finset.card_eq_zero.mp ((G.playerRank_eq_card_filter pref i).symm.trans (hzero i))
    have hnot := Finset.filter_eq_empty_iff.mp hemp (G.mem_terminalOutcomes.mpr ha)
    exact linearOrder_lt_of_not_lt_of_ne (pref i)
      (fun hac ↦ hnot ⟨c, G.mem_innerOutcomes.mpr hc, hac⟩)
      (fun hca ↦ G.outcome_not_isTerminal_and_isInner a ⟨ha, hca ▸ hc⟩)

/-- Merged condition `C0`: every player strictly prefers every terminal outcome over the merged
cyclic outcome (whenever at least one inner outcome exists). -/
def MergedConditionC0 (G : GraphicalGame ι V)
    (pref' : ι → LinearOrder G.MergedOutcome) : Prop :=
  ∀ (i : ι) (a : G.Outcome) (ha : a.IsTerminal) (hc : ∃ c : G.Outcome, c.IsInner),
    (pref' i).lt (.cyclic hc) (.terminal a ha)

theorem mergedConditionC0_def (G : GraphicalGame ι V)
    (pref' : ι → LinearOrder G.MergedOutcome) : G.MergedConditionC0 pref' =
      (∀ (i : ι) (a : G.Outcome) (ha : a.IsTerminal) (hc : ∃ c : G.Outcome, c.IsInner),
        (pref' i).lt (.cyclic hc) (.terminal a ha)) := by rfl

@[grind =] theorem mergedConditionC0_iff {G : GraphicalGame ι V}
    {pref' : ι → LinearOrder G.MergedOutcome} : G.MergedConditionC0 pref' ↔
      ∀ (i : ι) (a : G.Outcome) (ha : a.IsTerminal) (hc : ∃ c : G.Outcome, c.IsInner),
        (pref' i).lt (.cyclic hc) (.terminal a ha) := Iff.rfl

/-- `MergedConditionC0` holds if and only if every player has merged rank `0`. -/
theorem mergedConditionC0_iff_forall_mergedPlayerRank_eq_zero [Finite V]
    (G : GraphicalGame ι V) (pref' : ι → LinearOrder G.MergedOutcome) :
    G.MergedConditionC0 pref' ↔ ∀ i : ι, G.mergedPlayerRank pref' i = 0 := by
  classical
  refine ⟨fun hc0 i ↦ ?_, fun hzero i a ha hc ↦ ?_⟩
  · rw [G.mergedPlayerRank_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro a _ ⟨ha, hc, hlt⟩; exact linearOrder_lt_asymm (pref' i) hlt (hc0 i a ha hc)
  · have hemp := Finset.card_eq_zero.mp
      ((G.mergedPlayerRank_eq_card_filter pref' i).symm.trans (hzero i))
    have hnot := Finset.filter_eq_empty_iff.mp hemp (G.mem_terminalOutcomes.mpr ha)
    exact linearOrder_lt_of_not_lt_of_ne (pref' i) (fun hac ↦ hnot ⟨ha, hc, hac⟩)
      (fun h ↦ nomatch h)

/-- Catch-22 rank condition (`Condition C22`): at least two distinct players have rank at least
`2` under `pref`. -/
def ConditionC22 [Finite V] (G : GraphicalGame ι V) (pref : ι → LinearOrder G.Outcome) : Prop :=
  ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ 2 ≤ G.playerRank pref i₁ ∧ 2 ≤ G.playerRank pref i₂

theorem conditionC22_def [Finite V] (G : GraphicalGame ι V) (pref : ι → LinearOrder G.Outcome) :
    G.ConditionC22 pref =
      (∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ 2 ≤ G.playerRank pref i₁ ∧ 2 ≤ G.playerRank pref i₂) := by rfl

@[grind =] theorem conditionC22_iff [Finite V] {G : GraphicalGame ι V}
    {pref : ι → LinearOrder G.Outcome} : G.ConditionC22 pref ↔
      ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ 2 ≤ G.playerRank pref i₁ ∧ 2 ≤ G.playerRank pref i₂ := Iff.rfl

/-- `ConditionC22` precludes `ConditionC0`. -/
theorem not_conditionC0_of_conditionC22 [Finite V] {G : GraphicalGame ι V}
    {pref : ι → LinearOrder G.Outcome} (h : G.ConditionC22 pref) : ¬ G.ConditionC0 pref := by
  intro hc0; obtain ⟨i₁, _, _, hr₁, _⟩ := h
  have hz := (G.conditionC0_iff_forall_playerRank_eq_zero pref).mp hc0 i₁; omega

/-- Over a finite player index type `ι`, `ConditionC22` holds if and only if the `Finset` of
players of rank at least `2` has cardinality at least `2`. -/
theorem conditionC22_iff_two_le_card_filter [Fintype ι] [Finite V] (G : GraphicalGame ι V)
    (pref : ι → LinearOrder G.Outcome) :
    G.ConditionC22 pref ↔
      2 ≤ (Finset.univ.filter fun i : ι ↦ 2 ≤ G.playerRank pref i).card := by
  classical
  have hlt : ∀ n : ℕ, 2 ≤ n ↔ 1 < n := fun _ ↦ by omega
  rw [hlt, Finset.one_lt_card_iff]
  simp only [ConditionC22, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i₁, i₂, hne, h₁, h₂⟩ ↦ ⟨i₁, i₂, h₁, h₂, hne⟩,
    fun ⟨i₁, i₂, h₁, h₂, hne⟩ ↦ ⟨i₁, i₂, hne, h₁, h₂⟩⟩

/-- Merged Catch-22 rank condition (`MergedConditionC22`): at least two distinct players have
merged rank at least `2` under `pref'`. -/
def MergedConditionC22 [Finite V] (G : GraphicalGame ι V)
    (pref' : ι → LinearOrder G.MergedOutcome) : Prop :=
  ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ 2 ≤ G.mergedPlayerRank pref' i₁ ∧ 2 ≤ G.mergedPlayerRank pref' i₂

theorem mergedConditionC22_def [Finite V] (G : GraphicalGame ι V)
    (pref' : ι → LinearOrder G.MergedOutcome) : G.MergedConditionC22 pref' = (∃ i₁ i₂ : ι,
      i₁ ≠ i₂ ∧ 2 ≤ G.mergedPlayerRank pref' i₁ ∧ 2 ≤ G.mergedPlayerRank pref' i₂) := by rfl

@[grind =] theorem mergedConditionC22_iff [Finite V] {G : GraphicalGame ι V}
    {pref' : ι → LinearOrder G.MergedOutcome} : G.MergedConditionC22 pref' ↔ ∃ i₁ i₂ : ι,
      i₁ ≠ i₂ ∧ 2 ≤ G.mergedPlayerRank pref' i₁ ∧ 2 ≤ G.mergedPlayerRank pref' i₂ := Iff.rfl

/-- `MergedConditionC22` precludes `MergedConditionC0`. -/
theorem not_mergedConditionC0_of_mergedConditionC22 [Finite V] {G : GraphicalGame ι V}
    {pref' : ι → LinearOrder G.MergedOutcome} (h : G.MergedConditionC22 pref') :
    ¬ G.MergedConditionC0 pref' := by
  intro hc0; obtain ⟨i₁, _, _, hr₁, _⟩ := h
  have hz := (G.mergedConditionC0_iff_forall_mergedPlayerRank_eq_zero pref').mp hc0 i₁; omega

/-- When `G` has no inner cyclic outcomes, `G.ConditionC0 pref` holds for every `pref`. -/
theorem conditionC0_of_isEmpty_inner (G : GraphicalGame ι V)
    (hemp : IsEmpty {ω : G.Outcome // ω.IsInner}) (pref : ι → LinearOrder G.Outcome) :
    G.ConditionC0 pref := fun _ _ _ c hc ↦ hemp.elim ⟨c, hc⟩

/-- When `G` has no inner cyclic outcomes, every player has rank `0` under every `pref`. -/
theorem playerRank_eq_zero_of_isEmpty_inner [Finite V] (G : GraphicalGame ι V)
    (hemp : IsEmpty {ω : G.Outcome // ω.IsInner}) (pref : ι → LinearOrder G.Outcome) (i : ι) :
    G.playerRank pref i = 0 :=
  (G.conditionC0_iff_forall_playerRank_eq_zero pref).mp
    (G.conditionC0_of_isEmpty_inner hemp pref) i

/-- When `G` has at most one terminal outcome, `ConditionC22` never holds. -/
theorem not_conditionC22_of_card_terminalOutcomes_le_one [Finite V] {G : GraphicalGame ι V}
    (hcard : G.terminalOutcomes.card ≤ 1) (pref : ι → LinearOrder G.Outcome) :
    ¬ G.ConditionC22 pref := by
  rintro ⟨i₁, _, _, hr₁, _⟩; have hle := G.playerRank_le_card_terminalOutcomes pref i₁; omega

/-- In any single-player game (`Subsingleton ι`), `ConditionC22` never holds. -/
theorem not_conditionC22_of_subsingleton_players [Finite V] [Subsingleton ι]
    (G : GraphicalGame ι V) (pref : ι → LinearOrder G.Outcome) : ¬ G.ConditionC22 pref := by
  rintro ⟨i₁, i₂, hne, _, _⟩; exact hne (Subsingleton.elim i₁ i₂)

/-! ### Contiguous Lifting of Merged Preferences and Per-Game Properties -/

/-- Contiguous lifting of a merged preference profile `pref' : ι → LinearOrder G.MergedOutcome`
to `G.Outcome` by lexicographically refining `pref' i ∘ G.mergeCyclic` along `base`. -/
@[instance_reducible]
noncomputable def liftMergedPref {G : GraphicalGame ι V} (base : LinearOrder G.Outcome)
    (pref' : ι → LinearOrder G.MergedOutcome) (i : ι) : LinearOrder G.Outcome :=
  @LinearOrder.lift' G.Outcome (Lex (G.MergedOutcome × G.Outcome))
    (@Prod.Lex.instLinearOrder G.MergedOutcome G.Outcome (pref' i) base)
    (fun ω ↦ toLex (G.mergeCyclic ω, ω))
    (fun _ _ h ↦ congrArg Prod.snd (toLex.injective h))

@[simp] theorem liftMergedPref_le_iff {G : GraphicalGame ι V} (base : LinearOrder G.Outcome)
    (pref' : ι → LinearOrder G.MergedOutcome) (i : ι) {ω₁ ω₂ : G.Outcome} :
    (liftMergedPref base pref' i).le ω₁ ω₂ ↔ (pref' i).lt (G.mergeCyclic ω₁) (G.mergeCyclic ω₂) ∨
      (G.mergeCyclic ω₁ = G.mergeCyclic ω₂ ∧ base.le ω₁ ω₂) :=
  @Prod.Lex.toLex_le_toLex _ _ (pref' i).toLT base.toLE (G.mergeCyclic ω₁, ω₁)
    (G.mergeCyclic ω₂, ω₂)

@[simp] theorem liftMergedPref_lt_iff {G : GraphicalGame ι V} (base : LinearOrder G.Outcome)
    (pref' : ι → LinearOrder G.MergedOutcome) (i : ι) {ω₁ ω₂ : G.Outcome} :
    (liftMergedPref base pref' i).lt ω₁ ω₂ ↔ (pref' i).lt (G.mergeCyclic ω₁) (G.mergeCyclic ω₂) ∨
      (G.mergeCyclic ω₁ = G.mergeCyclic ω₂ ∧ base.lt ω₁ ω₂) :=
  @Prod.Lex.toLex_lt_toLex _ _ (pref' i).toLT base.toLT (G.mergeCyclic ω₁, ω₁)
    (G.mergeCyclic ω₂, ω₂)

/-- `G.mergeCyclic` is monotone from `liftMergedPref base pref' i` to `pref' i`. -/
theorem mergeCyclic_le_of_liftMergedPref_le {G : GraphicalGame ι V}
    {base : LinearOrder G.Outcome} {pref' : ι → LinearOrder G.MergedOutcome} {i : ι}
    {ω₁ ω₂ : G.Outcome} (h : (liftMergedPref base pref' i).le ω₁ ω₂) :
    (pref' i).le (G.mergeCyclic ω₁) (G.mergeCyclic ω₂) := by
  let _ := pref' i
  exact ((liftMergedPref_le_iff base pref' i).mp h).elim le_of_lt fun ⟨heq, _⟩ ↦ le_of_eq heq

/-- Every preference Nash equilibrium of `(G.normalForm, liftMergedPref base pref')` is a
preference Nash equilibrium of `(G.mergedNormalForm, pref')`. -/
theorem isNashEquilibriumPref_mergedNormalForm_of_liftMergedPref [DecidableEq ι] [Fintype V]
    {G : GraphicalGame ι V} {base : LinearOrder G.Outcome}
    {pref' : ι → LinearOrder G.MergedOutcome} {x : G.StrategyProfile}
    (hx : IsNashEquilibriumPref G.normalForm (liftMergedPref base pref') x) :
    IsNashEquilibriumPref G.mergedNormalForm pref' x :=
  isNashEquilibriumPref_of_monotone_map (pref := liftMergedPref base pref') G.mergeCyclic
    (fun _ _ _ h ↦ mergeCyclic_le_of_liftMergedPref_le h) hx

/-- Contiguous preference lifting preserves every player's rank identically. -/
theorem playerRank_liftMergedPref [Finite V] (G : GraphicalGame ι V)
    (base : LinearOrder G.Outcome) (pref' : ι → LinearOrder G.MergedOutcome) (i : ι) :
    G.playerRank (liftMergedPref base pref') i = G.mergedPlayerRank pref' i := by
  classical
  rw [G.playerRank_eq_card_filter, G.mergedPlayerRank_eq_card_filter]
  refine congrArg Finset.card (Finset.filter_congr fun a ha_mem ↦ ?_)
  have ha : a.IsTerminal := G.mem_terminalOutcomes.mp ha_mem
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc_mem, hlt⟩; have hc_in := G.mem_innerOutcomes.mp hc_mem
    rw [liftMergedPref_lt_iff, G.mergeCyclic_of_isTerminal ha,
      G.mergeCyclic_of_isInner hc_in] at hlt
    exact ⟨ha, ⟨c, hc_in⟩, hlt.resolve_right fun ⟨heq, _⟩ ↦ nomatch heq⟩
  · rintro ⟨_, ⟨c, hc_in⟩, hlt'⟩; refine ⟨c, G.mem_innerOutcomes.mpr hc_in, ?_⟩
    rw [liftMergedPref_lt_iff, G.mergeCyclic_of_isTerminal ha, G.mergeCyclic_of_isInner hc_in]
    exact Or.inl hlt'

/-- Contiguous preference lifting preserves `ConditionC0` iff `MergedConditionC0`. -/
@[simp] theorem conditionC0_liftMergedPref_iff (G : GraphicalGame ι V)
    (base : LinearOrder G.Outcome) (pref' : ι → LinearOrder G.MergedOutcome) :
    G.ConditionC0 (liftMergedPref base pref') ↔ G.MergedConditionC0 pref' := by
  refine ⟨fun hc0 i a ha ⟨c, hc_in⟩ ↦ ?_, fun hmc0 i a ha c hc_in ↦ ?_⟩
  · have hlt := hc0 i a ha c hc_in
    rw [liftMergedPref_lt_iff, G.mergeCyclic_of_isInner hc_in,
      G.mergeCyclic_of_isTerminal ha] at hlt
    exact hlt.resolve_right fun ⟨heq, _⟩ ↦ nomatch heq
  · rw [liftMergedPref_lt_iff, G.mergeCyclic_of_isInner hc_in, G.mergeCyclic_of_isTerminal ha]
    exact Or.inl (hmc0 i a ha ⟨c, hc_in⟩)

/-- Contiguous preference lifting preserves `ConditionC22` iff `MergedConditionC22`. -/
@[simp] theorem conditionC22_liftMergedPref_iff [Finite V] (G : GraphicalGame ι V)
    (base : LinearOrder G.Outcome) (pref' : ι → LinearOrder G.MergedOutcome) :
    G.ConditionC22 (liftMergedPref base pref') ↔ G.MergedConditionC22 pref' := by
  simp only [ConditionC22, MergedConditionC22, playerRank_liftMergedPref]

/-- Per-game `C0` property: every `ConditionC0` profile admits a pure Nash equilibrium. -/
def SatisfiesC0Property [DecidableEq ι] [Fintype V] (G : GraphicalGame ι V) : Prop :=
  ∀ pref : ι → LinearOrder G.Outcome, G.ConditionC0 pref →
    ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.normalForm pref x

theorem satisfiesC0Property_def [DecidableEq ι] [Fintype V] (G : GraphicalGame ι V) :
    G.SatisfiesC0Property = (∀ pref : ι → LinearOrder G.Outcome, G.ConditionC0 pref →
      ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.normalForm pref x) := by rfl

@[grind =] theorem satisfiesC0Property_iff [DecidableEq ι] [Fintype V] {G : GraphicalGame ι V} :
    G.SatisfiesC0Property ↔ ∀ pref : ι → LinearOrder G.Outcome, G.ConditionC0 pref →
      ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.normalForm pref x := Iff.rfl

/-- Per-game merged `C0` property: every `MergedConditionC0` profile admits a pure Nash
equilibrium in `G.mergedNormalForm`. -/
def SatisfiesMergedC0Property [DecidableEq ι] [Fintype V] (G : GraphicalGame ι V) : Prop :=
  ∀ pref' : ι → LinearOrder G.MergedOutcome, G.MergedConditionC0 pref' →
    ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.mergedNormalForm pref' x

theorem satisfiesMergedC0Property_def [DecidableEq ι] [Fintype V] (G : GraphicalGame ι V) :
    G.SatisfiesMergedC0Property = (∀ pref' : ι → LinearOrder G.MergedOutcome,
      G.MergedConditionC0 pref' →
        ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.mergedNormalForm pref' x) := by rfl

@[grind =] theorem satisfiesMergedC0Property_iff [DecidableEq ι] [Fintype V]
    {G : GraphicalGame ι V} : G.SatisfiesMergedC0Property ↔
      ∀ pref' : ι → LinearOrder G.MergedOutcome, G.MergedConditionC0 pref' →
        ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.mergedNormalForm pref' x := Iff.rfl

/-- Per-game Catch-22 property: every NE-free preference profile satisfies `ConditionC22`. -/
def Catch22Property [DecidableEq ι] [Fintype V] (G : GraphicalGame ι V) : Prop :=
  ∀ pref : ι → LinearOrder G.Outcome,
    (∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.normalForm pref x) → G.ConditionC22 pref

theorem catch22Property_def [DecidableEq ι] [Fintype V] (G : GraphicalGame ι V) :
    G.Catch22Property = (∀ pref : ι → LinearOrder G.Outcome,
      (∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.normalForm pref x) →
        G.ConditionC22 pref) := by rfl

@[grind =] theorem catch22Property_iff [DecidableEq ι] [Fintype V] {G : GraphicalGame ι V} :
    G.Catch22Property ↔ ∀ pref : ι → LinearOrder G.Outcome,
      (∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.normalForm pref x) →
        G.ConditionC22 pref := Iff.rfl

/-- Contrapositive characterization of `Catch22Property`. -/
theorem catch22Property_iff_exists_nash_of_not_conditionC22 [DecidableEq ι] [Fintype V]
    (G : GraphicalGame ι V) :
    G.Catch22Property ↔ ∀ pref : ι → LinearOrder G.Outcome, ¬ G.ConditionC22 pref →
      ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.normalForm pref x := by
  refine ⟨fun h pref hnc22 ↦ ?_, fun h pref hne ↦ ?_⟩
  · by_contra hne; push Not at hne; exact hnc22 (h pref hne)
  · by_contra hnc22; obtain ⟨x, hx⟩ := h pref hnc22; exact hne x hx

/-- Per-game merged Catch-22 property: every NE-free merged profile satisfies
`MergedConditionC22`. -/
def MergedCatch22Property [DecidableEq ι] [Fintype V] (G : GraphicalGame ι V) : Prop :=
  ∀ pref' : ι → LinearOrder G.MergedOutcome,
    (∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.mergedNormalForm pref' x) →
      G.MergedConditionC22 pref'

theorem mergedCatch22Property_def [DecidableEq ι] [Fintype V] (G : GraphicalGame ι V) :
    G.MergedCatch22Property = (∀ pref' : ι → LinearOrder G.MergedOutcome,
      (∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.mergedNormalForm pref' x) →
        G.MergedConditionC22 pref') := by rfl

@[grind =] theorem mergedCatch22Property_iff [DecidableEq ι] [Fintype V] {G : GraphicalGame ι V} :
    G.MergedCatch22Property ↔ ∀ pref' : ι → LinearOrder G.MergedOutcome,
      (∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.mergedNormalForm pref' x) →
        G.MergedConditionC22 pref' := Iff.rfl

private theorem exists_linearOrder_outcome [Finite V] (G : GraphicalGame ι V) :
    Nonempty (LinearOrder G.Outcome) := by
  classical let _ : Fintype G.Outcome := Fintype.ofFinite G.Outcome
  exact ⟨LinearOrder.lift' (Fintype.equivFin G.Outcome) (Fintype.equivFin G.Outcome).injective⟩

/-- `Catch22Property` implies `SatisfiesC0Property`. -/
theorem Catch22Property.satisfiesC0Property [DecidableEq ι] [Fintype V]
    {G : GraphicalGame ι V} (h : G.Catch22Property) : G.SatisfiesC0Property :=
  fun pref hc0 ↦ (G.catch22Property_iff_exists_nash_of_not_conditionC22.mp h) pref
    fun hc22 ↦ not_conditionC0_of_conditionC22 hc22 hc0

/-- `Catch22Property` implies `MergedCatch22Property`. -/
theorem Catch22Property.mergedCatch22Property [DecidableEq ι] [Fintype V]
    {G : GraphicalGame ι V} (h : G.Catch22Property) : G.MergedCatch22Property := by
  intro pref' hne; obtain ⟨base⟩ := exists_linearOrder_outcome G
  exact (G.conditionC22_liftMergedPref_iff base pref').mp
    (h (liftMergedPref base pref') fun x hx ↦
      hne x (isNashEquilibriumPref_mergedNormalForm_of_liftMergedPref hx))

/-- `SatisfiesC0Property` implies `SatisfiesMergedC0Property`. -/
theorem SatisfiesC0Property.satisfiesMergedC0Property [DecidableEq ι] [Fintype V]
    {G : GraphicalGame ι V} (h : G.SatisfiesC0Property) : G.SatisfiesMergedC0Property := by
  intro pref' hmc0; obtain ⟨base⟩ := exists_linearOrder_outcome G
  obtain ⟨x, hx⟩ := h (liftMergedPref base pref')
    ((G.conditionC0_liftMergedPref_iff base pref').mpr hmc0)
  exact ⟨x, isNashEquilibriumPref_mergedNormalForm_of_liftMergedPref hx⟩

/-- `MergedCatch22Property` implies `SatisfiesMergedC0Property`. -/
theorem MergedCatch22Property.satisfiesMergedC0Property [DecidableEq ι] [Fintype V]
    {G : GraphicalGame ι V} (h : G.MergedCatch22Property) : G.SatisfiesMergedC0Property := by
  intro pref' hmc0; by_contra hne; push Not at hne
  exact not_mergedConditionC0_of_mergedConditionC22 (h pref' hne) hmc0

private theorem mergedPlayerRank_transfer_symm_eq_playerRank [Finite V] (G : GraphicalGame ι V)
    (hsub : Subsingleton {ω : G.Outcome // ω.IsInner}) (pref : ι → LinearOrder G.Outcome)
    (i : ι) : G.mergedPlayerRank
      (fun j ↦ transferLinearOrder (G.mergeCyclicEquivOfSubsingletonInner hsub).symm (pref j)) i =
      G.playerRank pref i := by
  classical
  let e := G.mergeCyclicEquivOfSubsingletonInner hsub
  rw [G.mergedPlayerRank_eq_card_filter, G.playerRank_eq_card_filter]
  refine congrArg Finset.card (Finset.filter_congr fun a ha_mem ↦ ?_)
  have ha := G.mem_terminalOutcomes.mp ha_mem; refine ⟨?_, ?_⟩
  · rintro ⟨ha', hc, hlt⟩
    rw [transferLinearOrder_lt_iff, G.mergeCyclicEquivOfSubsingletonInner_symm_terminal hsub a ha']
      at hlt
    have hc₀ := (G.mergeCyclic_eq_cyclic_iff hc).mp (e.apply_symm_apply (.cyclic hc))
    exact ⟨e.symm (.cyclic hc), G.mem_innerOutcomes.mpr hc₀, hlt⟩
  · rintro ⟨c, hc_mem, hlt⟩; have hc := G.mem_innerOutcomes.mp hc_mem; refine ⟨ha, ⟨c, hc⟩, ?_⟩
    rw [transferLinearOrder_lt_iff, G.mergeCyclicEquivOfSubsingletonInner_symm_terminal hsub a ha]
    have hsymm : e.symm (.cyclic ⟨c, hc⟩) = c :=
      e.injective ((e.apply_symm_apply _).trans (G.mergeCyclic_of_isInner hc).symm)
    rwa [hsymm]

/-- When `G` has at most one inner outcome, `Catch22Property` and `MergedCatch22Property` agree. -/
theorem catch22Property_iff_mergedCatch22Property_of_subsingleton_inner [DecidableEq ι]
    [Fintype V] (G : GraphicalGame ι V) (hsub : Subsingleton {ω : G.Outcome // ω.IsInner}) :
    G.Catch22Property ↔ G.MergedCatch22Property := by
  refine ⟨Catch22Property.mergedCatch22Property, fun hmerged pref hne ↦ ?_⟩
  let e := G.mergeCyclicEquivOfSubsingletonInner hsub
  let pref' : ι → LinearOrder G.MergedOutcome := fun j ↦ transferLinearOrder e.symm (pref j)
  have hne' : ∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.mergedNormalForm pref' x := by
    intro x hx; apply hne x; rw [isNashEquilibriumPref_iff] at hx ⊢; intro i y
    have hxy := (transferLinearOrder_le_iff e.symm (pref i)).mp (hx i y)
    rwa [mergedNormalForm_apply, mergedNormalForm_apply,
      ← G.mergeCyclicEquivOfSubsingletonInner_apply hsub,
      ← G.mergeCyclicEquivOfSubsingletonInner_apply hsub, e.symm_apply_apply, e.symm_apply_apply]
      at hxy
  obtain ⟨i₁, i₂, hne_i, hr₁, hr₂⟩ := hmerged pref' hne'
  rw [mergedPlayerRank_transfer_symm_eq_playerRank G hsub pref] at hr₁ hr₂
  exact ⟨i₁, i₂, hne_i, hr₁, hr₂⟩

/-- When `G` has no inner cyclic outcomes, `SatisfiesC0Property` implies Nash-solvability. -/
theorem isNashSolvable_of_satisfiesC0Property_of_isEmpty_inner [DecidableEq ι] [Fintype V]
    {G : GraphicalGame ι V} (hemp : IsEmpty {ω : G.Outcome // ω.IsInner})
    (h : G.SatisfiesC0Property) : IsNashSolvable G.normalForm :=
  (isNashSolvable_iff_forall_linearOrder G.normalForm).mpr fun pref ↦
    h pref (G.conditionC0_of_isEmpty_inner hemp pref)

end RankTheory

/-! ### Canonical Open Conjectures on Finite Deterministic Graphical Games -/

section OpenConjectures

/-- Open conjecture (`Conjecture C0`, Boros and Gurvich 2003; Gurvich 2021): every finite DG game
structure satisfies `SatisfiesC0Property`. -/
def ConjectureC0 : Prop := ∀ (ι : Type uι) (V : Type uV) [Fintype ι] [DecidableEq ι] [Fintype V]
  [Quiver.{uE} V] (G : GraphicalGame ι V), G.SatisfiesC0Property

theorem conjectureC0_def : ConjectureC0.{uι, uV, uE} = ∀ (ι : Type uι) (V : Type uV) [Fintype ι]
    [DecidableEq ι] [Fintype V] [Quiver.{uE} V] (G : GraphicalGame ι V),
    G.SatisfiesC0Property := by rfl

@[simp, grind =] theorem conjectureC0_iff : ConjectureC0.{uι, uV, uE} ↔ ∀ (ι : Type uι)
    (V : Type uV) [Fintype ι] [DecidableEq ι] [Fintype V] [Quiver.{uE} V]
    (G : GraphicalGame ι V), G.SatisfiesC0Property := Iff.rfl

/-- Open conjecture (`Conjecture C0'`, Gurvich 2021): every finite DG game structure satisfies
`SatisfiesMergedC0Property`. -/
def ConjectureC0Merged : Prop := ∀ (ι : Type uι) (V : Type uV) [Fintype ι] [DecidableEq ι]
  [Fintype V] [Quiver.{uE} V] (G : GraphicalGame ι V), G.SatisfiesMergedC0Property

theorem conjectureC0Merged_def : ConjectureC0Merged.{uι, uV, uE} = ∀ (ι : Type uι) (V : Type uV)
    [Fintype ι] [DecidableEq ι] [Fintype V] [Quiver.{uE} V] (G : GraphicalGame ι V),
    G.SatisfiesMergedC0Property := by rfl

@[simp, grind =] theorem conjectureC0Merged_iff : ConjectureC0Merged.{uι, uV, uE} ↔
    ∀ (ι : Type uι) (V : Type uV) [Fintype ι] [DecidableEq ι] [Fintype V] [Quiver.{uE} V]
      (G : GraphicalGame ι V), G.SatisfiesMergedC0Property := Iff.rfl

/-- Open Catch-22 conjecture (`Catch22Conjecture`, Gurvich 2021): every finite DG game structure
satisfies `Catch22Property`. -/
def Catch22Conjecture : Prop := ∀ (ι : Type uι) (V : Type uV) [Fintype ι] [DecidableEq ι]
  [Fintype V] [Quiver.{uE} V] (G : GraphicalGame ι V), G.Catch22Property

theorem catch22Conjecture_def : Catch22Conjecture.{uι, uV, uE} = ∀ (ι : Type uι) (V : Type uV)
    [Fintype ι] [DecidableEq ι] [Fintype V] [Quiver.{uE} V] (G : GraphicalGame ι V),
    G.Catch22Property := by rfl

@[simp, grind =] theorem catch22Conjecture_iff : Catch22Conjecture.{uι, uV, uE} ↔
    ∀ (ι : Type uι) (V : Type uV) [Fintype ι] [DecidableEq ι] [Fintype V] [Quiver.{uE} V]
      (G : GraphicalGame ι V), G.Catch22Property := Iff.rfl

/-- Open merged Catch-22 conjecture (`ConjectureC22Merged`, Gurvich 2021): every finite DG game
structure satisfies `MergedCatch22Property`. -/
def ConjectureC22Merged : Prop := ∀ (ι : Type uι) (V : Type uV) [Fintype ι] [DecidableEq ι]
  [Fintype V] [Quiver.{uE} V] (G : GraphicalGame ι V), G.MergedCatch22Property

theorem conjectureC22Merged_def : ConjectureC22Merged.{uι, uV, uE} = ∀ (ι : Type uι) (V : Type uV)
    [Fintype ι] [DecidableEq ι] [Fintype V] [Quiver.{uE} V] (G : GraphicalGame ι V),
    G.MergedCatch22Property := by rfl

@[simp, grind =] theorem conjectureC22Merged_iff : ConjectureC22Merged.{uι, uV, uE} ↔
    ∀ (ι : Type uι) (V : Type uV) [Fintype ι] [DecidableEq ι] [Fintype V] [Quiver.{uE} V]
      (G : GraphicalGame ι V), G.MergedCatch22Property := Iff.rfl

/-- Open unique-cyclic Catch-22 conjecture (`ConjectureC22UniqueCyclic`, Gurvich 2021): every
finite DG game structure with at most one inner cyclic outcome satisfies `Catch22Property`. -/
def ConjectureC22UniqueCyclic : Prop := ∀ (ι : Type uι) (V : Type uV) [Fintype ι] [DecidableEq ι]
  [Fintype V] [Quiver.{uE} V] (G : GraphicalGame ι V),
  Subsingleton {ω : G.Outcome // ω.IsInner} → G.Catch22Property

theorem conjectureC22UniqueCyclic_def : ConjectureC22UniqueCyclic.{uι, uV, uE} =
    ∀ (ι : Type uι) (V : Type uV) [Fintype ι] [DecidableEq ι] [Fintype V] [Quiver.{uE} V]
      (G : GraphicalGame ι V), Subsingleton {ω : G.Outcome // ω.IsInner} → G.Catch22Property := by
  rfl

@[simp, grind =] theorem conjectureC22UniqueCyclic_iff : ConjectureC22UniqueCyclic.{uι, uV, uE} ↔
    ∀ (ι : Type uι) (V : Type uV) [Fintype ι] [DecidableEq ι] [Fintype V] [Quiver.{uE} V]
      (G : GraphicalGame ι V), Subsingleton {ω : G.Outcome // ω.IsInner} → G.Catch22Property :=
  Iff.rfl

/-- Open play-once Nash-solvability conjecture (`PlayOnceNashSolvableConjecture`, Gurvich 2018):
every finite play-once DG game structure has a Nash-solvable normal form. -/
def PlayOnceNashSolvableConjecture : Prop := ∀ (ι : Type uι) (V : Type uV) [Fintype ι]
  [DecidableEq ι] [Fintype V] [Quiver.{uE} V] (G : GraphicalGame ι V),
  G.IsPlayOnce → IsNashSolvable G.normalForm

theorem playOnceNashSolvableConjecture_def : PlayOnceNashSolvableConjecture.{uι, uV, uE} =
    ∀ (ι : Type uι) (V : Type uV) [Fintype ι] [DecidableEq ι] [Fintype V] [Quiver.{uE} V]
      (G : GraphicalGame ι V), G.IsPlayOnce → IsNashSolvable G.normalForm := by rfl

@[simp, grind =] theorem playOnceNashSolvableConjecture_iff :
    PlayOnceNashSolvableConjecture.{uι, uV, uE} ↔
      ∀ (ι : Type uι) (V : Type uV) [Fintype ι] [DecidableEq ι] [Fintype V] [Quiver.{uE} V]
        (G : GraphicalGame ι V), G.IsPlayOnce → IsNashSolvable G.normalForm := Iff.rfl

/-- `Catch22Conjecture` implies `ConjectureC22Merged`. -/
theorem Catch22Conjecture.conjectureC22Merged (h : Catch22Conjecture.{uι, uV, uE}) :
    ConjectureC22Merged.{uι, uV, uE} := fun ι V _ _ _ _ G ↦ (h ι V G).mergedCatch22Property

/-- `ConjectureC22Merged` implies `ConjectureC22UniqueCyclic`. -/
theorem ConjectureC22Merged.conjectureC22UniqueCyclic (h : ConjectureC22Merged.{uι, uV, uE}) :
    ConjectureC22UniqueCyclic.{uι, uV, uE} := fun ι V _ _ _ _ G hsub ↦
  (G.catch22Property_iff_mergedCatch22Property_of_subsingleton_inner hsub).mpr (h ι V G)

/-- `ConjectureC22Merged` implies `ConjectureC0Merged`. -/
theorem ConjectureC22Merged.conjectureC0Merged (h : ConjectureC22Merged.{uι, uV, uE}) :
    ConjectureC0Merged.{uι, uV, uE} := fun ι V _ _ _ _ G ↦ (h ι V G).satisfiesMergedC0Property

/-- `Catch22Conjecture` implies `ConjectureC0`. -/
theorem Catch22Conjecture.conjectureC0 (h : Catch22Conjecture.{uι, uV, uE}) :
    ConjectureC0.{uι, uV, uE} := fun ι V _ _ _ _ G ↦ (h ι V G).satisfiesC0Property

/-- `ConjectureC0` implies `ConjectureC0Merged`. -/
theorem ConjectureC0.conjectureC0Merged (h : ConjectureC0.{uι, uV, uE}) :
    ConjectureC0Merged.{uι, uV, uE} := fun ι V _ _ _ _ G ↦ (h ι V G).satisfiesMergedC0Property

/-- `Catch22Conjecture` implies `ConjectureC22UniqueCyclic`. -/
theorem Catch22Conjecture.conjectureC22UniqueCyclic (h : Catch22Conjecture.{uι, uV, uE}) :
    ConjectureC22UniqueCyclic.{uι, uV, uE} := h.conjectureC22Merged.conjectureC22UniqueCyclic

end OpenConjectures

end GraphicalGame
end GameTheory
