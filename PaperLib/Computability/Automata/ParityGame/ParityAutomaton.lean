/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.ParityGame.Defs

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Deterministic Parity Automata and Synchronized Product Parity Games

This module develops deterministic parity automata (`DeterministicParityAutomaton`) over infinite
words `ℕ → α` with the minimum-priority parity acceptance condition, infinite-play objectives on
turn-based arenas (`TurnArena.IsWinningObjectiveStrategyFrom`, `TurnArena.WinsObjectiveFrom`), the
synchronized product parity games `TurnArena.edgeProductParityGame` and
`TurnArena.productParityGame` over `V × Q`, and computable strategy lifting and projection
(`TurnArena.liftProductStrategy`, `TurnArena.syncHistory`, `TurnArena.projProductStrategy`)
establishing the bidirectional winning equivalence between automaton-recognized arena objectives
from `v₀` and parity winning from `(v₀, M.init)` in the product game. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `DeterministicParityAutomaton`, `DeterministicParityAutomaton.run`,
  `DeterministicParityAutomaton.toParityGame`, `DeterministicParityAutomaton.infOftenPriorities`,
  `DeterministicParityAutomaton.minInfPriority`, `DeterministicParityAutomaton.Accepts`,
  `DeterministicParityAutomaton.recognizedLanguage`:
  deterministic parity automata over infinite words and their min-even acceptance semantics
  bridged onto canonical `ParityGame` definitions.
* `TurnArena.IsWinningObjectiveStrategyFrom`, `TurnArena.WinsObjectiveFrom`:
  general-strategy winning predicates for infinite-play objectives `Obj : (ℕ → V) → Prop`.
* `TurnArena.edgeProductParityGame`, `TurnArena.productParityGame`,
  `TurnArena.liftProductStrategy`, `TurnArena.syncHistory`, `TurnArena.projProductStrategy`:
  synchronized product parity games on `V × Q` and computable strategy lifting and projection.

## Main results

* `DeterministicParityAutomaton.accepts_of_finite_range_iff`:
  characterization of parity acceptance via even `minInfPriority` when `Set.range M.priority` is
  finite.
* `TurnArena.not_winsObjectiveFrom_and_opp`:
  mutual exclusivity for complementary infinite-play arena objectives.
* `TurnArena.isSinkFree_edgeProductParityGame`, `TurnArena.isSinkFree_productParityGame`,
  `TurnArena.snd_eq_run_of_isPlay_edgeProductParityGame`,
  `TurnArena.eveWinsPlay_edgeProductParityGame_iff`,
  `TurnArena.isLegalStrategy_liftProductStrategy`, `TurnArena.isLegalStrategy_projProductStrategy`:
  sink-freeness, priority-range bounds, run synchronization, and strategy legality transfer on
  product parity games.
* `TurnArena.isWinningObjectiveStrategyFrom_projProductStrategy`,
  `TurnArena.isWinningObjectiveStrategyFrom_adam_projProductStrategy`,
  `TurnArena.winsObjectiveFrom_eve_iff_eveWinsFrom_edgeProductParityGame`,
  `TurnArena.winsObjectiveFrom_adam_iff_adamWinsFrom_edgeProductParityGame`,
  `TurnArena.winsObjectiveFrom_eve_iff_eveWinsFrom_productParityGame`,
  `TurnArena.winsObjectiveFrom_adam_iff_adamWinsFrom_productParityGame`:
  bidirectional winning equivalences for Eve and Adam on transition-labeled and vertex-labeled
  arenas.

## References

* W. Thomas, *Automata on infinite objects*, in *Handbook of Theoretical Computer Science, Vol. B:
  Formal Models and Semantics*, Elsevier, 1990, 133–191.
* E. Grädel, W. Thomas, and T. Wilke (eds.), *Automata, Logics, and Infinite Games: A Guide to
  Current Research*, Lecture Notes in Computer Science **2500**, Springer, 2002,
  `doi:10.1007/3-540-36387-4`.
* Michaël Cadilhac, Guillermo A. Pérez, *Acacia-Bonsai: A Modern Implementation of Downset-Based
  LTL Realizability*, arXiv:2204.06079 (2022) (source licensed under CC BY 4.0).

## Tags

deterministic parity automaton, omega-regular objective, parity game, product game
-/

public section

/-- A deterministic parity automaton over input alphabet `α` and state type `Q`, consisting of an
initial state `init : Q`, a deterministic one-symbol transition function `step : Q → α → Q`, and a
state priority assignment `priority : Q → ℕ`. Finiteness of `Q` or `Set.range priority` is assumed
explicitly on theorems that use it. -/
@[ext]
structure DeterministicParityAutomaton (α : Type*) (Q : Type*) where
  /-- Initial state of the automaton. -/
  init : Q
  /-- Deterministic one-letter state transition map. -/
  step : Q → α → Q
  /-- Nonnegative integer priority (color) assigned to each state. -/
  priority : Q → ℕ

/-- The initial state of `DeterministicParityAutomaton.mk init step priority` is `init`. -/
@[simp] lemma DeterministicParityAutomaton.mk_init {α Q : Type*}
    (init : Q) (step : Q → α → Q) (priority : Q → ℕ) :
    (DeterministicParityAutomaton.mk init step priority).init = init := rfl

/-- The transition function of `DeterministicParityAutomaton.mk init step priority` is `step`. -/
@[simp] lemma DeterministicParityAutomaton.mk_step {α Q : Type*}
    (init : Q) (step : Q → α → Q) (priority : Q → ℕ) (q : Q) (a : α) :
    (DeterministicParityAutomaton.mk init step priority).step q a = step q a := rfl

/-- The priority function of `DeterministicParityAutomaton.mk init step priority` is `priority`. -/
@[simp] lemma DeterministicParityAutomaton.mk_priority {α Q : Type*}
    (init : Q) (step : Q → α → Q) (priority : Q → ℕ) (q : Q) :
    (DeterministicParityAutomaton.mk init step priority).priority q = priority q := rfl

namespace DeterministicParityAutomaton

variable {α Q : Type*}

/-- Infinite state run of `M` starting at `M.init` on an infinite input word `w : ℕ → α`. -/
@[expose] def run (M : DeterministicParityAutomaton α Q) (w : ℕ → α) : ℕ → Q
  | 0 => M.init
  | n + 1 => M.step (M.run w n) (w n)

/-- Definitional unfolding of `DeterministicParityAutomaton.run`. -/
lemma run_def (M : DeterministicParityAutomaton α Q) (w : ℕ → α) (n : ℕ) :
    M.run w n = match n with | 0 => M.init | k + 1 => M.step (M.run w k) (w k) := by
  cases n <;> rfl

/-- At step `0`, the run `M.run w` starts at `M.init`. -/
@[simp, grind =] lemma run_zero (M : DeterministicParityAutomaton α Q) (w : ℕ → α) :
    M.run w 0 = M.init := rfl

/-- At step `n + 1`, the run `M.run w` transitions via `M.step (M.run w n) (w n)`. -/
@[simp, grind =] lemma run_succ (M : DeterministicParityAutomaton α Q) (w : ℕ → α) (n : ℕ) :
    M.run w (n + 1) = M.step (M.run w n) (w n) := rfl

/-- Canonical parity game on the state space `Q` carrying `M.priority` on the complete Eve-owned
arena, bridging `DeterministicParityAutomaton` run-priority semantics directly onto `ParityGame`. -/
@[expose] def toParityGame (M : DeterministicParityAutomaton α Q) : ParityGame Q where
  owner _ := .eve
  succs _ := Set.univ
  priority := M.priority

/-- Unfolded definition of `DeterministicParityAutomaton.toParityGame`. -/
lemma toParityGame_def (M : DeterministicParityAutomaton α Q) :
    M.toParityGame = ⟨⟨fun _ ↦ .eve, fun _ ↦ Set.univ⟩, M.priority⟩ := rfl

/-- Every state vertex in `M.toParityGame` is owned by Eve. -/
@[simp, grind =] lemma toParityGame_owner (M : DeterministicParityAutomaton α Q) (q : Q) :
    M.toParityGame.owner q = .eve := rfl

/-- Every state vertex in `M.toParityGame` has `Set.univ` as its successor set. -/
@[simp, grind =] lemma toParityGame_succs (M : DeterministicParityAutomaton α Q) (q : Q) :
    M.toParityGame.succs q = Set.univ := rfl

/-- The priority assignment of `M.toParityGame` coincides with `M.priority`. -/
@[simp, grind =] lemma toParityGame_priority (M : DeterministicParityAutomaton α Q) (q : Q) :
    M.toParityGame.priority q = M.priority q := rfl

/-- Set of priorities occurring infinitely often along the run `M.run w` on `w : ℕ → α`,
forwarded transparently to canonical `ParityGame.infOftenPriorities` on `M.toParityGame`. -/
abbrev infOftenPriorities (M : DeterministicParityAutomaton α Q) (w : ℕ → α) : Set ℕ :=
  M.toParityGame.infOftenPriorities (M.run w)

/-- Bridge equating `DeterministicParityAutomaton.infOftenPriorities` with
`ParityGame.infOftenPriorities` on `M.toParityGame`. -/
lemma infOftenPriorities_eq_toParityGame (M : DeterministicParityAutomaton α Q) (w : ℕ → α) :
    M.infOftenPriorities w = M.toParityGame.infOftenPriorities (M.run w) := rfl

/-- Definitional unfolding of `DeterministicParityAutomaton.infOftenPriorities`. -/
lemma infOftenPriorities_def (M : DeterministicParityAutomaton α Q) (w : ℕ → α) :
    M.infOftenPriorities w = {c : ℕ | ∃ᶠ n in Filter.atTop, M.priority (M.run w n) = c} := rfl

/-- A priority `c` belongs to `M.infOftenPriorities w` iff `M.priority (M.run w n) = c` holds
frequently as `n → ∞`. -/
lemma mem_infOftenPriorities_iff (M : DeterministicParityAutomaton α Q)
    (w : ℕ → α) (c : ℕ) :
    c ∈ M.infOftenPriorities w ↔ ∃ᶠ n in Filter.atTop, M.priority (M.run w n) = c := Iff.rfl

/-- Every priority occurring infinitely often along `M.run w` lies in `Set.range M.priority`. -/
lemma infOftenPriorities_subset_range (M : DeterministicParityAutomaton α Q) (w : ℕ → α) :
    M.infOftenPriorities w ⊆ Set.range M.priority :=
  M.toParityGame.infOftenPriorities_subset_range (M.run w)

/-- Minimum priority occurring infinitely often along `M.run w` (defaulting to `0` when
`M.infOftenPriorities w = ∅`), forwarded transparently to canonical `ParityGame.minInfPriority` on
`M.toParityGame`. -/
noncomputable abbrev minInfPriority (M : DeterministicParityAutomaton α Q) (w : ℕ → α) : ℕ :=
  M.toParityGame.minInfPriority (M.run w)

/-- Bridge equating `DeterministicParityAutomaton.minInfPriority` with
`ParityGame.minInfPriority` on `M.toParityGame`. -/
lemma minInfPriority_eq_toParityGame (M : DeterministicParityAutomaton α Q) (w : ℕ → α) :
    M.minInfPriority w = M.toParityGame.minInfPriority (M.run w) := rfl

/-- Definitional unfolding of `DeterministicParityAutomaton.minInfPriority`. -/
lemma minInfPriority_def (M : DeterministicParityAutomaton α Q) (w : ℕ → α) :
    M.minInfPriority w = sInf (M.infOftenPriorities w) := rfl

/-- Minimum-priority parity acceptance of an infinite word `w : ℕ → α`: at least one priority
occurs infinitely often along `M.run w`, and the minimum infinitely-occurring priority is even. -/
@[expose] def Accepts (M : DeterministicParityAutomaton α Q) (w : ℕ → α) : Prop :=
  (M.infOftenPriorities w).Nonempty ∧ Even (M.minInfPriority w)

/-- Bridge equating `DeterministicParityAutomaton.Accepts` with `ParityGame.EveWinsPlay` on
`M.toParityGame`. -/
lemma accepts_iff_toParityGame_eveWinsPlay (M : DeterministicParityAutomaton α Q) (w : ℕ → α) :
    M.Accepts w ↔ M.toParityGame.EveWinsPlay (M.run w) := Iff.rfl

/-- Unfolding characterization of `DeterministicParityAutomaton.Accepts`. -/
@[simp, grind =] lemma accepts_iff (M : DeterministicParityAutomaton α Q) (w : ℕ → α) :
    M.Accepts w ↔ (M.infOftenPriorities w).Nonempty ∧ Even (M.minInfPriority w) := Iff.rfl

/-- When `M.priority` has finite range, `M` accepts `w` iff `M.minInfPriority w` is even. -/
theorem accepts_of_finite_range_iff {M : DeterministicParityAutomaton α Q}
    (hfin : (Set.range M.priority).Finite) (w : ℕ → α) :
    M.Accepts w ↔ Even (M.minInfPriority w) :=
  M.toParityGame.eveWinsPlay_of_finite_range_iff hfin (M.run w)

/-- The `ω`-language `{w : ℕ → α | M.Accepts w}` recognized by `M`. -/
@[expose] def recognizedLanguage (M : DeterministicParityAutomaton α Q) : Set (ℕ → α) :=
  {w : ℕ → α | M.Accepts w}

/-- Definitional unfolding of `DeterministicParityAutomaton.recognizedLanguage`. -/
lemma recognizedLanguage_def (M : DeterministicParityAutomaton α Q) :
    M.recognizedLanguage = {w : ℕ → α | M.Accepts w} := rfl

/-- An infinite word `w` lies in `M.recognizedLanguage` iff `M.Accepts w`. -/
@[simp, grind =] lemma mem_recognizedLanguage_iff (M : DeterministicParityAutomaton α Q)
    (w : ℕ → α) : w ∈ M.recognizedLanguage ↔ M.Accepts w := Iff.rfl

private def boolParityDPA : DeterministicParityAutomaton Bool Bool :=
  ⟨false, fun _ a ↦ a, fun b ↦ if b then 0 else 1⟩

/-- Non-vacuity witness for `DeterministicParityAutomaton.Accepts` on nontrivial types. -/
lemma exists_accepts :
    ∃ (α Q : Type) (_ : Nontrivial α) (_ : Nontrivial Q)
      (M : DeterministicParityAutomaton α Q) (w : ℕ → α), M.Accepts w := by
  let w : ℕ → Bool := fun n ↦ decide (Even n)
  have h0 : 0 ∈ boolParityDPA.infOftenPriorities w := by
    rw [mem_infOftenPriorities_iff, Filter.frequently_atTop]
    exact fun m ↦ ⟨2 * m + 1, by omega, by simp [boolParityDPA, w]⟩
  refine ⟨Bool, Bool, inferInstance, inferInstance, boolParityDPA, w, ⟨0, h0⟩, ?_⟩
  rw [minInfPriority_def, Nat.eq_zero_of_le_zero (Nat.sInf_le h0)]
  exact Even.zero

/-- Non-tautology witness for `DeterministicParityAutomaton.Accepts` on nontrivial types. -/
lemma exists_not_accepts :
    ∃ (α Q : Type) (_ : Nontrivial α) (_ : Nontrivial Q)
      (M : DeterministicParityAutomaton α Q) (w : ℕ → α), ¬ M.Accepts w := by
  let w : ℕ → Bool := fun n ↦ decide (n = 0)
  refine ⟨Bool, Bool, inferInstance, inferInstance, boolParityDPA, w, fun ⟨hne, hev⟩ ↦ ?_⟩
  have hmem := Nat.sInf_mem hne
  rw [mem_infOftenPriorities_iff, Filter.frequently_atTop] at hmem
  obtain ⟨k, hk, heq⟩ := hmem 2
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hp : boolParityDPA.priority (boolParityDPA.run w (m + 2)) = 1 := by simp [boolParityDPA, w]
  rw [minInfPriority_def, ← heq, hp] at hev
  exact Nat.not_even_one hev

end DeterministicParityAutomaton

namespace TurnArena

variable {V α Q : Type*}

/-- A general strategy `σ` is winning for player `p` from `v₀` for an infinite-play objective
`Obj : (ℕ → V) → Prop` in arena `A` if `σ` is legal for `p` in `A` and every legal infinite play
starting at `v₀` and conforming to `σ` for `p` satisfies `Obj`. -/
@[expose] def IsWinningObjectiveStrategyFrom (A : TurnArena V) (p : ParityPlayer)
    (Obj : (ℕ → V) → Prop) (σ : Strategy V) (v₀ : V) : Prop :=
  A.IsLegalStrategy p σ ∧
    ∀ play : ℕ → V, play 0 = v₀ → A.IsPlay play → A.FollowsStrategy p σ play → Obj play

/-- Characterization of `TurnArena.IsWinningObjectiveStrategyFrom`. -/
@[simp, grind =] lemma isWinningObjectiveStrategyFrom_iff (A : TurnArena V) (p : ParityPlayer)
    (Obj : (ℕ → V) → Prop) (σ : Strategy V) (v₀ : V) :
    A.IsWinningObjectiveStrategyFrom p Obj σ v₀ ↔
      A.IsLegalStrategy p σ ∧
        ∀ play : ℕ → V, play 0 = v₀ → A.IsPlay play → A.FollowsStrategy p σ play → Obj play :=
  Iff.rfl

/-- Monotonicity of `TurnArena.IsWinningObjectiveStrategyFrom` under playwise implication of
objectives. -/
lemma IsWinningObjectiveStrategyFrom.mono {A : TurnArena V} {p : ParityPlayer}
    {Obj Obj' : (ℕ → V) → Prop} {σ : Strategy V} {v₀ : V}
    (hσ : A.IsWinningObjectiveStrategyFrom p Obj σ v₀)
    (himp : ∀ play : ℕ → V, A.IsPlay play → Obj play → Obj' play) :
    A.IsWinningObjectiveStrategyFrom p Obj' σ v₀ :=
  ⟨hσ.1, fun play h0 hp hfol ↦ himp play hp (hσ.2 play h0 hp hfol)⟩

/-- Player `p` wins an infinite-play objective `Obj` from `v₀` in arena `A` if there exists a
general strategy winning `Obj` for `p` from `v₀`. -/
@[expose] def WinsObjectiveFrom (A : TurnArena V) (p : ParityPlayer) (Obj : (ℕ → V) → Prop)
    (v₀ : V) : Prop :=
  ∃ σ : Strategy V, A.IsWinningObjectiveStrategyFrom p Obj σ v₀

/-- Characterization of `TurnArena.WinsObjectiveFrom`. -/
@[simp, grind =] lemma winsObjectiveFrom_iff (A : TurnArena V) (p : ParityPlayer)
    (Obj : (ℕ → V) → Prop) (v₀ : V) :
    A.WinsObjectiveFrom p Obj v₀ ↔
      ∃ σ : Strategy V, A.IsWinningObjectiveStrategyFrom p Obj σ v₀ := Iff.rfl

/-- Monotonicity of `TurnArena.WinsObjectiveFrom` under playwise implication of objectives. -/
lemma WinsObjectiveFrom.mono {A : TurnArena V} {p : ParityPlayer}
    {Obj Obj' : (ℕ → V) → Prop} {v₀ : V} (h : A.WinsObjectiveFrom p Obj v₀)
    (himp : ∀ play : ℕ → V, A.IsPlay play → Obj play → Obj' play) :
    A.WinsObjectiveFrom p Obj' v₀ := by
  obtain ⟨σ, hσ⟩ := h; exact ⟨σ, hσ.mono himp⟩

/-- Mutual exclusivity of complementary arena objectives: player `p` cannot win `Obj` from `v₀`
while `p.opp` wins `fun play ↦ ¬ Obj play` from `v₀`. -/
theorem not_winsObjectiveFrom_and_opp (A : TurnArena V) (p : ParityPlayer)
    (Obj : (ℕ → V) → Prop) (v₀ : V) :
    ¬ (A.WinsObjectiveFrom p Obj v₀ ∧ A.WinsObjectiveFrom p.opp (fun play ↦ ¬ Obj play) v₀) := by
  cases p
  · rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩
    have hp := A.isPlay_jointPlay hσ.1 hτ.1 v₀
    exact hτ.2 _ rfl hp (A.followsStrategy_adam_jointPlay σ τ v₀)
      (hσ.2 _ rfl hp (A.followsStrategy_eve_jointPlay σ τ v₀))
  · rintro ⟨⟨τ, hτ⟩, ⟨σ, hσ⟩⟩
    have hp := A.isPlay_jointPlay hσ.1 hτ.1 v₀
    exact hσ.2 _ rfl hp (A.followsStrategy_eve_jointPlay σ τ v₀)
      (hτ.2 _ rfl hp (A.followsStrategy_adam_jointPlay σ τ v₀))

private def flipBoolArena : TurnArena Bool := ⟨fun _ ↦ .eve, fun b ↦ {!b}⟩

/-- Non-vacuity witness for `TurnArena.IsWinningObjectiveStrategyFrom` on a nontrivial vertex
type. -/
lemma exists_isWinningObjectiveStrategyFrom :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (Obj : (ℕ → V) → Prop)
      (σ : Strategy V) (v₀ : V), A.IsWinningObjectiveStrategyFrom .eve Obj σ v₀ :=
  ⟨Bool, inferInstance, flipBoolArena, fun play ↦ play 1 = false, fun _ b ↦ !b, true,
    fun _ _ _ _ ↦ rfl, fun play h0 hp _ ↦ by
      have h1 : play 1 ∈ flipBoolArena.succs (play 0) := hp 0
      rw [h0] at h1; exact h1⟩

/-- Non-tautology witness for `TurnArena.IsWinningObjectiveStrategyFrom` on a nontrivial vertex
type. -/
lemma exists_not_isWinningObjectiveStrategyFrom :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (Obj : (ℕ → V) → Prop)
      (σ : Strategy V) (v₀ : V), ¬ A.IsWinningObjectiveStrategyFrom .eve Obj σ v₀ := by
  refine ⟨Bool, inferInstance, flipBoolArena, fun play ↦ play 1 = false,
    fun _ b ↦ !b, false, fun ⟨hσ, hwin⟩ ↦ ?_⟩
  have hp := flipBoolArena.isPlay_jointPlay hσ (fun _ _ _ _ ↦ rfl) false
  have h1 : flipBoolArena.jointPlay (fun _ b ↦ !b) (fun _ b ↦ !b) false 1 = true :=
    Set.mem_singleton_iff.mp (hp 0)
  exact Bool.noConfusion (h1.symm.trans
    (hwin _ rfl hp (flipBoolArena.followsStrategy_eve_jointPlay _ _ false)))

/-- Non-vacuity witness for `TurnArena.WinsObjectiveFrom` on a nontrivial vertex type. -/
lemma exists_winsObjectiveFrom :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (Obj : (ℕ → V) → Prop) (v₀ : V),
      A.WinsObjectiveFrom .eve Obj v₀ := by
  obtain ⟨V, hV, A, Obj, σ, v₀, h⟩ := exists_isWinningObjectiveStrategyFrom
  exact ⟨V, hV, A, Obj, v₀, σ, h⟩

/-- Non-tautology witness for `TurnArena.WinsObjectiveFrom` on a nontrivial vertex type. -/
lemma exists_not_winsObjectiveFrom :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (Obj : (ℕ → V) → Prop) (v₀ : V),
      ¬ A.WinsObjectiveFrom .eve Obj v₀ := by
  refine ⟨Bool, inferInstance, flipBoolArena, fun play ↦ play 1 = false, false,
    fun ⟨σ, hσ, hwin⟩ ↦ ?_⟩
  have hp := flipBoolArena.isPlay_jointPlay hσ (fun _ _ _ _ ↦ rfl) false
  have h1 : flipBoolArena.jointPlay σ (fun _ b ↦ !b) false 1 = true :=
    Set.mem_singleton_iff.mp (hp 0)
  exact Bool.noConfusion (h1.symm.trans
    (hwin _ rfl hp (flipBoolArena.followsStrategy_eve_jointPlay σ _ false)))

/-- Synchronized product parity game on `V × Q` for a turn-based arena `A` equipped with transition
labels `edgeLabel : V → V → α` and a deterministic parity automaton `M`: vertex `(v, q)` has owner
`A.owner v`, outgoing successors `(v', M.step q (edgeLabel v v'))` for `v' ∈ A.succs v`, and
priority `M.priority q`. -/
@[expose] def edgeProductParityGame (A : TurnArena V) (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) : ParityGame (V × Q) where
  owner pq := A.owner pq.1
  succs pq := {pq' : V × Q | pq'.1 ∈ A.succs pq.1 ∧ pq'.2 = M.step pq.2 (edgeLabel pq.1 pq'.1)}
  priority pq := M.priority pq.2

/-- Unfolded structure-literal definition of `TurnArena.edgeProductParityGame`. -/
lemma edgeProductParityGame_def (A : TurnArena V) (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) :
    A.edgeProductParityGame edgeLabel M =
      { owner := fun pq ↦ A.owner pq.1
        succs := fun pq ↦
          {pq' : V × Q | pq'.1 ∈ A.succs pq.1 ∧ pq'.2 = M.step pq.2 (edgeLabel pq.1 pq'.1)}
        priority := fun pq ↦ M.priority pq.2 } := rfl

/-- Vertex ownership in `TurnArena.edgeProductParityGame` is inherited from the first coordinate. -/
@[simp, grind =] lemma edgeProductParityGame_owner (A : TurnArena V) (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) (pq : V × Q) :
    (A.edgeProductParityGame edgeLabel M).owner pq = A.owner pq.1 := rfl

/-- Outgoing-successor membership in `TurnArena.edgeProductParityGame`. -/
@[simp, grind =] lemma mem_edgeProductParityGame_succs_iff (A : TurnArena V)
    (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q) (pq pq' : V × Q) :
    pq' ∈ (A.edgeProductParityGame edgeLabel M).succs pq ↔
      pq'.1 ∈ A.succs pq.1 ∧ pq'.2 = M.step pq.2 (edgeLabel pq.1 pq'.1) := Iff.rfl

/-- Vertex priority in `TurnArena.edgeProductParityGame` is given by `M.priority` on the second
coordinate. -/
@[simp, grind =] lemma edgeProductParityGame_priority (A : TurnArena V) (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) (pq : V × Q) :
    (A.edgeProductParityGame edgeLabel M).priority pq = M.priority pq.2 := rfl

/-- Synchronized product parity game on `V × Q` for a vertex-labeled arena (`label : V → α`) and a
deterministic parity automaton `M`. -/
@[expose] def productParityGame (A : TurnArena V) (label : V → α)
    (M : DeterministicParityAutomaton α Q) : ParityGame (V × Q) :=
  A.edgeProductParityGame (fun u _ ↦ label u) M

/-- Unfolded definition of `TurnArena.productParityGame` via `TurnArena.edgeProductParityGame`. -/
lemma productParityGame_def (A : TurnArena V) (label : V → α)
    (M : DeterministicParityAutomaton α Q) :
    A.productParityGame label M = A.edgeProductParityGame (fun u _ ↦ label u) M := rfl

/-- Vertex ownership in `TurnArena.productParityGame` is inherited from the first coordinate. -/
@[simp, grind =] lemma productParityGame_owner (A : TurnArena V) (label : V → α)
    (M : DeterministicParityAutomaton α Q) (pq : V × Q) :
    (A.productParityGame label M).owner pq = A.owner pq.1 := rfl

/-- Outgoing-successor membership in `TurnArena.productParityGame`. -/
@[simp, grind =] lemma mem_productParityGame_succs_iff (A : TurnArena V) (label : V → α)
    (M : DeterministicParityAutomaton α Q) (pq pq' : V × Q) :
    pq' ∈ (A.productParityGame label M).succs pq ↔
      pq'.1 ∈ A.succs pq.1 ∧ pq'.2 = M.step pq.2 (label pq.1) := Iff.rfl

/-- Vertex priority in `TurnArena.productParityGame` is given by `M.priority` on the second
coordinate. -/
@[simp, grind =] lemma productParityGame_priority (A : TurnArena V) (label : V → α)
    (M : DeterministicParityAutomaton α Q) (pq : V × Q) :
    (A.productParityGame label M).priority pq = M.priority pq.2 := rfl

/-- Sink-freeness transfers from `A` to `A.edgeProductParityGame edgeLabel M`. -/
lemma isSinkFree_edgeProductParityGame {A : TurnArena V} (hA : A.IsSinkFree)
    (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q) :
    (A.edgeProductParityGame edgeLabel M).IsSinkFree := fun ⟨v, q⟩ ↦ by
  obtain ⟨v', hv'⟩ := hA v
  exact ⟨(v', M.step q (edgeLabel v v')), hv', rfl⟩

/-- Sink-freeness transfers from `A` to `A.productParityGame label M`. -/
lemma isSinkFree_productParityGame {A : TurnArena V} (hA : A.IsSinkFree)
    (label : V → α) (M : DeterministicParityAutomaton α Q) :
    (A.productParityGame label M).IsSinkFree :=
  A.isSinkFree_edgeProductParityGame hA (fun u _ ↦ label u) M

/-- Decidability of the outgoing-successor relation in `A.edgeProductParityGame edgeLabel M`. -/
instance instDecidableRelEdgeProductParityGameSuccs (A : TurnArena V)
    [DecidableRel fun u v ↦ v ∈ A.succs u] [DecidableEq Q]
    (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q) :
    DecidableRel fun pq pq' ↦ pq' ∈ (A.edgeProductParityGame edgeLabel M).succs pq :=
  fun pq pq' ↦ decidable_of_iff
    (pq'.1 ∈ A.succs pq.1 ∧ pq'.2 = M.step pq.2 (edgeLabel pq.1 pq'.1))
    (A.mem_edgeProductParityGame_succs_iff edgeLabel M pq pq').symm

/-- Decidability of the outgoing-successor relation in `A.productParityGame label M`. -/
instance instDecidableRelProductParityGameSuccs (A : TurnArena V)
    [DecidableRel fun u v ↦ v ∈ A.succs u] [DecidableEq Q]
    (label : V → α) (M : DeterministicParityAutomaton α Q) :
    DecidableRel fun pq pq' ↦ pq' ∈ (A.productParityGame label M).succs pq :=
  A.instDecidableRelEdgeProductParityGameSuccs (fun u _ ↦ label u) M

/-- The priority range of `A.edgeProductParityGame edgeLabel M` is contained in
`Set.range M.priority`. -/
lemma range_edgeProductParityGame_priority_subset (A : TurnArena V) (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) :
    Set.range (A.edgeProductParityGame edgeLabel M).priority ⊆ Set.range M.priority := by
  rintro _ ⟨pq, rfl⟩; exact ⟨pq.2, rfl⟩

/-- The priority range of `A.productParityGame label M` is contained in `Set.range M.priority`. -/
lemma range_productParityGame_priority_subset (A : TurnArena V) (label : V → α)
    (M : DeterministicParityAutomaton α Q) :
    Set.range (A.productParityGame label M).priority ⊆ Set.range M.priority :=
  A.range_edgeProductParityGame_priority_subset (fun u _ ↦ label u) M

private lemma isPlayHistory_map_fst {A : TurnArena V} {edgeLabel : V → V → α}
    {M : DeterministicParityAutomaton α Q} :
    ∀ {L : List (V × Q)},
      (A.edgeProductParityGame edgeLabel M).IsPlayHistory L → A.IsPlayHistory (L.map Prod.fst)
  | [], h => False.elim (isPlayHistory_nil _ h)
  | [_], _ => isPlayHistory_singleton _ _
  | _ :: _ :: _, h => by
    rw [isPlayHistory_cons_cons] at h
    rw [List.map_cons, List.map_cons, isPlayHistory_cons_cons]
    exact ⟨((A.mem_edgeProductParityGame_succs_iff edgeLabel M _ _).mp h.1).1,
      isPlayHistory_map_fst h.2⟩

/-- Along any legal infinite play `P : ℕ → V × Q` in `A.edgeProductParityGame edgeLabel M` starting
at `(v₀, M.init)`, the second coordinate `(P n).2` equals the automaton run `M.run` on the induced
transition-label sequence `fun k ↦ edgeLabel (P k).1 (P (k + 1)).1`. -/
lemma snd_eq_run_of_isPlay_edgeProductParityGame {A : TurnArena V} {edgeLabel : V → V → α}
    {M : DeterministicParityAutomaton α Q} {P : ℕ → V × Q} {v₀ : V}
    (h0 : P 0 = (v₀, M.init)) (hP : (A.edgeProductParityGame edgeLabel M).IsPlay P) :
    ∀ n : ℕ, (P n).2 = M.run (fun k ↦ edgeLabel (P k).1 (P (k + 1)).1) n
  | 0 => by simp [h0]
  | n + 1 => by
    have hstep := ((A.mem_edgeProductParityGame_succs_iff edgeLabel M _ _).mp (hP n)).2
    rw [hstep, snd_eq_run_of_isPlay_edgeProductParityGame h0 hP n,
      DeterministicParityAutomaton.run_succ]

/-- Along any legal infinite play `P : ℕ → V × Q` in `A.edgeProductParityGame edgeLabel M` starting
at `(v₀, M.init)`, Eve wins `P` iff `M` accepts `fun k ↦ edgeLabel (P k).1 (P (k + 1)).1`. -/
lemma eveWinsPlay_edgeProductParityGame_iff {A : TurnArena V} {edgeLabel : V → V → α}
    {M : DeterministicParityAutomaton α Q} {P : ℕ → V × Q} {v₀ : V}
    (h0 : P 0 = (v₀, M.init)) (hP : (A.edgeProductParityGame edgeLabel M).IsPlay P) :
    (A.edgeProductParityGame edgeLabel M).EveWinsPlay P ↔
      M.Accepts (fun k ↦ edgeLabel (P k).1 (P (k + 1)).1) := by
  let w : ℕ → α := fun k ↦ edgeLabel (P k).1 (P (k + 1)).1
  have hInfEq : (A.edgeProductParityGame edgeLabel M).infOftenPriorities P =
      M.infOftenPriorities w := by
    ext c
    simp only [ParityGame.mem_infOftenPriorities_iff,
      DeterministicParityAutomaton.toParityGame_priority, edgeProductParityGame_priority]
    exact Filter.frequently_congr (Filter.Eventually.of_forall fun n ↦ by
      rw [snd_eq_run_of_isPlay_edgeProductParityGame h0 hP n])
  have hMinEq : (A.edgeProductParityGame edgeLabel M).minInfPriority P = M.minInfPriority w := by
    rw [ParityGame.minInfPriority_def, DeterministicParityAutomaton.minInfPriority_def, hInfEq]
  rw [ParityGame.eveWinsPlay_iff, DeterministicParityAutomaton.accepts_iff, hInfEq, hMinEq]

/-- Lifts a general strategy `σ` on `A` to a general strategy on
`A.edgeProductParityGame edgeLabel M` by applying `σ` to the first-coordinate vertex history and
updating the automaton state deterministically via `M.step`. -/
@[expose] def liftProductStrategy (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q)
    (σ : Strategy V) : Strategy (V × Q) :=
  fun hist pq ↦
    let v' := σ (hist.map Prod.fst) pq.1
    (v', M.step pq.2 (edgeLabel pq.1 v'))

/-- Unfolded definition of `TurnArena.liftProductStrategy`. -/
lemma liftProductStrategy_def (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q)
    (σ : Strategy V) :
    liftProductStrategy edgeLabel M σ =
      fun hist pq ↦
        let v' := σ (hist.map Prod.fst) pq.1
        (v', M.step pq.2 (edgeLabel pq.1 v')) := rfl

/-- Evaluation of `TurnArena.liftProductStrategy` on a product history `hist` and vertex `pq`. -/
@[simp, grind =] lemma liftProductStrategy_apply (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) (σ : Strategy V) (hist : List (V × Q)) (pq : V × Q) :
    liftProductStrategy edgeLabel M σ hist pq =
      (σ (hist.map Prod.fst) pq.1, M.step pq.2 (edgeLabel pq.1 (σ (hist.map Prod.fst) pq.1))) :=
  rfl

/-- Lifting a legal strategy `σ` for player `p` on `A` produces a legal strategy on
`A.edgeProductParityGame edgeLabel M`. -/
lemma isLegalStrategy_liftProductStrategy {A : TurnArena V} {p : ParityPlayer}
    {edgeLabel : V → V → α} {M : DeterministicParityAutomaton α Q} {σ : Strategy V}
    (hσ : A.IsLegalStrategy p σ) :
    (A.edgeProductParityGame edgeLabel M).IsLegalStrategy p
      (liftProductStrategy edgeLabel M σ) := by
  intro hist pq hhist hown
  have hhistV : A.IsPlayHistory (hist.map Prod.fst ++ [pq.1]) := by
    simpa [List.map_append] using isPlayHistory_map_fst hhist
  exact ⟨hσ (hist.map Prod.fst) pq.1 hhistV hown, rfl⟩

/-- Deterministically simulates `M` from state `q : Q` along a finite vertex prefix `hist : List V`
ending at current vertex `v : V`, returning the synchronized `(V × Q)` history prefix together with
the automaton state reached at `v`. -/
@[expose] def syncHistory (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q)
    (q : Q) : List V → V → List (V × Q) × Q
  | [], _ => ([], q)
  | [u], v => ([(u, q)], M.step q (edgeLabel u v))
  | u :: w :: rest, v =>
      let res := syncHistory edgeLabel M (M.step q (edgeLabel u w)) (w :: rest) v
      ((u, q) :: res.1, res.2)

/-- Unfolded recursive definition of `TurnArena.syncHistory`. -/
lemma syncHistory_def (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q)
    (q : Q) (hist : List V) (v : V) :
    syncHistory edgeLabel M q hist v =
      match hist with
      | [] => ([], q)
      | [u] => ([(u, q)], M.step q (edgeLabel u v))
      | u :: w :: rest =>
          let res := syncHistory edgeLabel M (M.step q (edgeLabel u w)) (w :: rest) v
          ((u, q) :: res.1, res.2) := by
  rcases hist with _ | ⟨u, _ | ⟨w, rest⟩⟩ <;> rfl

/-- Synchronizing an empty vertex history leaves the automaton at its starting state `q`. -/
@[simp, grind =] lemma syncHistory_nil (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) (q : Q) (v : V) :
    syncHistory edgeLabel M q [] v = ([], q) := rfl

/-- Synchronizing a singleton history `[u]` followed by `v` performs a single transition on
`edgeLabel u v`. -/
@[simp, grind =] lemma syncHistory_singleton (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) (q : Q) (u v : V) :
    syncHistory edgeLabel M q [u] v = ([(u, q)], M.step q (edgeLabel u v)) := rfl

/-- Recursive step of `TurnArena.syncHistory` on a history `u :: w :: rest` of length at least
`2`. -/
@[simp, grind =] lemma syncHistory_cons_cons (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) (q : Q) (u w : V) (rest : List V) (v : V) :
    syncHistory edgeLabel M q (u :: w :: rest) v =
      ((u, q) :: (syncHistory edgeLabel M (M.step q (edgeLabel u w)) (w :: rest) v).1,
       (syncHistory edgeLabel M (M.step q (edgeLabel u w)) (w :: rest) v).2) := rfl

private lemma syncHistory_append_singleton (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) :
    ∀ (hist : List V) (q : Q) (v v' : V),
      syncHistory edgeLabel M q (hist ++ [v]) v' =
        let res := syncHistory edgeLabel M q hist v
        (res.1 ++ [(v, res.2)], M.step res.2 (edgeLabel v v'))
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | u :: w :: rest, q, v, v' => by
    have ih := syncHistory_append_singleton edgeLabel M (w :: rest)
      (M.step q (edgeLabel u w)) v v'
    rw [List.cons_append, List.cons_append, syncHistory_cons_cons, ← List.cons_append, ih,
      syncHistory_cons_cons]
    rfl

private lemma isPlayHistory_syncHistory {A : TurnArena V} (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) :
    ∀ (hist : List V) (q : Q) (v : V),
      A.IsPlayHistory (hist ++ [v]) →
      (A.edgeProductParityGame edgeLabel M).IsPlayHistory
        ((syncHistory edgeLabel M q hist v).1 ++
          [(v, (syncHistory edgeLabel M q hist v).2)])
  | [], _, _, _ => isPlayHistory_singleton _ _
  | [u], q, v, hv => by
    rw [List.singleton_append, isPlayHistory_cons_cons] at hv
    rw [syncHistory_singleton, List.singleton_append, isPlayHistory_cons_cons]
    exact ⟨⟨hv.1, rfl⟩, isPlayHistory_singleton _ _⟩
  | u :: w :: rest, q, v, hv => by
    rw [List.cons_append, List.cons_append, isPlayHistory_cons_cons] at hv
    have ih := isPlayHistory_syncHistory edgeLabel M (w :: rest)
      (M.step q (edgeLabel u w)) v hv.2
    obtain ⟨tail, htail⟩ : ∃ tail,
        (syncHistory edgeLabel M (M.step q (edgeLabel u w)) (w :: rest) v).1 ++
          [(v, (syncHistory edgeLabel M (M.step q (edgeLabel u w)) (w :: rest) v).2)] =
          (w, M.step q (edgeLabel u w)) :: tail := by cases rest <;> exact ⟨_, rfl⟩
    rw [syncHistory_cons_cons, List.cons_append, htail, isPlayHistory_cons_cons]
    rw [htail] at ih
    exact ⟨⟨hv.1, rfl⟩, ih⟩

private lemma syncHistory_map_range (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) (play : ℕ → V) (n : ℕ) :
    let w : ℕ → α := fun k ↦ edgeLabel (play k) (play (k + 1))
    let P : ℕ → V × Q := fun k ↦ (play k, M.run w k)
    syncHistory edgeLabel M M.init ((List.range n).map play) (play n) =
      ((List.range n).map P, (P n).2) := by
  intro w P
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton,
      syncHistory_append_singleton, ih, List.map_append, List.map_singleton]
    rfl

/-- Projects a general strategy `τ` on `A.edgeProductParityGame edgeLabel M` down to a general
strategy on `A` by reconstructing the automaton run from `M.init` along each finite vertex history
via `syncHistory` and returning the first coordinate of `τ`'s chosen move. -/
@[expose] def projProductStrategy (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q)
    (τ : Strategy (V × Q)) : Strategy V :=
  fun hist v ↦
    let res := syncHistory edgeLabel M M.init hist v
    (τ res.1 (v, res.2)).1

/-- Unfolded definition of `TurnArena.projProductStrategy`. -/
lemma projProductStrategy_def (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q)
    (τ : Strategy (V × Q)) :
    projProductStrategy edgeLabel M τ =
      fun hist v ↦
        let res := syncHistory edgeLabel M M.init hist v
        (τ res.1 (v, res.2)).1 := rfl

/-- Evaluation of `TurnArena.projProductStrategy` on a vertex history `hist` and current vertex
`v`. -/
@[simp, grind =] lemma projProductStrategy_apply (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) (τ : Strategy (V × Q)) (hist : List V) (v : V) :
    projProductStrategy edgeLabel M τ hist v =
      (τ (syncHistory edgeLabel M M.init hist v).1
        (v, (syncHistory edgeLabel M M.init hist v).2)).1 := rfl

/-- Projecting a legal strategy `τ` for player `p` on `A.edgeProductParityGame edgeLabel M` yields a
legal strategy for `p` on `A`. -/
lemma isLegalStrategy_projProductStrategy {A : TurnArena V} {p : ParityPlayer}
    {edgeLabel : V → V → α} {M : DeterministicParityAutomaton α Q} {τ : Strategy (V × Q)}
    (hτ : (A.edgeProductParityGame edgeLabel M).IsLegalStrategy p τ) :
    A.IsLegalStrategy p (projProductStrategy edgeLabel M τ) := by
  intro hist v hhist hown
  have hhistP := isPlayHistory_syncHistory edgeLabel M hist M.init v hhist
  exact ((A.mem_edgeProductParityGame_succs_iff edgeLabel M _ _).mp (hτ _ _ hhistP hown)).1

private lemma followsStrategy_fst_of_liftProductStrategy {A : TurnArena V} {p : ParityPlayer}
    {edgeLabel : V → V → α} {M : DeterministicParityAutomaton α Q} {σ : Strategy V}
    {P : ℕ → V × Q}
    (hFolP : (A.edgeProductParityGame edgeLabel M).FollowsStrategy p
      (liftProductStrategy edgeLabel M σ) P) :
    A.FollowsStrategy p σ (fun n ↦ (P n).1) := by
  rw [followsStrategy_iff] at hFolP ⊢
  intro n hown
  have h1 := congrArg Prod.fst (hFolP n hown)
  simpa [List.map_map, Function.comp_def] using h1

private lemma followsStrategy_sync_run {A : TurnArena V} {p : ParityPlayer}
    {edgeLabel : V → V → α} {M : DeterministicParityAutomaton α Q}
    {τ : Strategy (V × Q)} {play : ℕ → V}
    (hτLegal : (A.edgeProductParityGame edgeLabel M).IsLegalStrategy p τ)
    (hPlayV : A.IsPlay play)
    (hFolV : A.FollowsStrategy p (projProductStrategy edgeLabel M τ) play) :
    (A.edgeProductParityGame edgeLabel M).FollowsStrategy p τ
      (fun k ↦ (play k, M.run (fun i ↦ edgeLabel (play i) (play (i + 1))) k)) := by
  let w : ℕ → α := fun k ↦ edgeLabel (play k) (play (k + 1))
  let P : ℕ → V × Q := fun k ↦ (play k, M.run w k)
  have hPlayP : (A.edgeProductParityGame edgeLabel M).IsPlay P := fun n ↦ ⟨hPlayV n, rfl⟩
  rw [followsStrategy_iff]
  intro n hown
  have hsync := syncHistory_map_range edgeLabel M play n
  have hprefEq : (List.range n).map P ++ [P n] = playPrefix P n := by
    rw [playPrefix_def, List.range_succ, List.map_append, List.map_singleton]
  have hhistPn :
      (A.edgeProductParityGame edgeLabel M).IsPlayHistory ((List.range n).map P ++ [P n]) := by
    rw [hprefEq]; exact hPlayP.isPlayHistory_playPrefix n
  have hstep := (A.mem_edgeProductParityGame_succs_iff edgeLabel M _ _).mp
    (hτLegal ((List.range n).map P) (P n) hhistPn hown)
  have hfst : play (n + 1) = (τ ((List.range n).map P) (P n)).1 := by
    have hf := hFolV n hown
    rw [projProductStrategy_apply, hsync] at hf; exact hf
  refine Prod.ext hfst ?_
  dsimp only [P]
  rw [DeterministicParityAutomaton.run_succ, hstep.2, ← hfst]

private lemma playerWinsPlay_sync_run_of_isWinning {A : TurnArena V} {p : ParityPlayer}
    {edgeLabel : V → V → α} {M : DeterministicParityAutomaton α Q}
    {τ : Strategy (V × Q)} {v₀ : V} {play : ℕ → V}
    (hτ : (A.edgeProductParityGame edgeLabel M).IsWinningStrategyFrom p τ (v₀, M.init))
    (h0 : play 0 = v₀) (hPlayV : A.IsPlay play)
    (hFolV : A.FollowsStrategy p (projProductStrategy edgeLabel M τ) play) :
    (A.edgeProductParityGame edgeLabel M).PlayerWinsPlay p
      (fun k ↦ (play k, M.run (fun i ↦ edgeLabel (play i) (play (i + 1))) k)) :=
  hτ.2 _ (Prod.ext h0 rfl) (fun n ↦ ⟨hPlayV n, rfl⟩)
    (followsStrategy_sync_run hτ.1 hPlayV hFolV)

/-- Projecting a strategy `τ` winning `A.edgeProductParityGame edgeLabel M` for Eve from
`(v₀, M.init)` yields a strategy winning `Obj` for Eve from `v₀` in `A`. -/
theorem isWinningObjectiveStrategyFrom_projProductStrategy {A : TurnArena V}
    {edgeLabel : V → V → α} {M : DeterministicParityAutomaton α Q}
    {Obj : (ℕ → V) → Prop} {τ : Strategy (V × Q)} {v₀ : V}
    (hObj : ∀ play : ℕ → V, A.IsPlay play →
      (Obj play ↔ M.Accepts (fun n ↦ edgeLabel (play n) (play (n + 1)))))
    (hτ : (A.edgeProductParityGame edgeLabel M).IsWinningStrategyFrom .eve τ (v₀, M.init)) :
    A.IsWinningObjectiveStrategyFrom .eve Obj (projProductStrategy edgeLabel M τ) v₀ := by
  refine ⟨isLegalStrategy_projProductStrategy hτ.1, fun play h0 hPlayV hFolV ↦ ?_⟩
  let P : ℕ → V × Q := fun k ↦ (play k, M.run (fun i ↦ edgeLabel (play i) (play (i + 1))) k)
  have hP0 : P 0 = (v₀, M.init) := Prod.ext h0 rfl
  have hPlayP : (A.edgeProductParityGame edgeLabel M).IsPlay P := fun n ↦ ⟨hPlayV n, rfl⟩
  have hWin := (ParityGame.playerWinsPlay_eve_iff _ _).mp
    (playerWinsPlay_sync_run_of_isWinning hτ h0 hPlayV hFolV)
  exact (hObj play hPlayV).mpr ((eveWinsPlay_edgeProductParityGame_iff hP0 hPlayP).mp hWin)

/-- Projecting a strategy `τ` winning `A.edgeProductParityGame edgeLabel M` for Adam from
`(v₀, M.init)` yields a strategy winning `fun play ↦ ¬ Obj play` for Adam from `v₀` in `A`. -/
theorem isWinningObjectiveStrategyFrom_adam_projProductStrategy {A : TurnArena V}
    {edgeLabel : V → V → α} {M : DeterministicParityAutomaton α Q}
    {Obj : (ℕ → V) → Prop} {τ : Strategy (V × Q)} {v₀ : V}
    (hObj : ∀ play : ℕ → V, A.IsPlay play →
      (Obj play ↔ M.Accepts (fun n ↦ edgeLabel (play n) (play (n + 1)))))
    (hτ : (A.edgeProductParityGame edgeLabel M).IsWinningStrategyFrom .adam τ (v₀, M.init)) :
    A.IsWinningObjectiveStrategyFrom .adam (fun play ↦ ¬ Obj play)
      (projProductStrategy edgeLabel M τ) v₀ := by
  refine ⟨isLegalStrategy_projProductStrategy hτ.1, fun play h0 hPlayV hFolV ↦ ?_⟩
  let P : ℕ → V × Q := fun k ↦ (play k, M.run (fun i ↦ edgeLabel (play i) (play (i + 1))) k)
  have hP0 : P 0 = (v₀, M.init) := Prod.ext h0 rfl
  have hPlayP : (A.edgeProductParityGame edgeLabel M).IsPlay P := fun n ↦ ⟨hPlayV n, rfl⟩
  have hWin := (ParityGame.playerWinsPlay_adam_iff _ _).mp
    (playerWinsPlay_sync_run_of_isWinning hτ h0 hPlayV hFolV)
  exact mt (hObj play hPlayV).mp (mt (eveWinsPlay_edgeProductParityGame_iff hP0 hPlayP).mpr hWin)

/-- Exact bidirectional reduction for Eve on transition-labeled arenas: Eve wins `Obj` from `v₀` in
`A` iff Eve wins `A.edgeProductParityGame edgeLabel M` from `(v₀, M.init)`. -/
theorem winsObjectiveFrom_eve_iff_eveWinsFrom_edgeProductParityGame (A : TurnArena V)
    (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q) {Obj : (ℕ → V) → Prop}
    (hObj : ∀ play : ℕ → V, A.IsPlay play →
      (Obj play ↔ M.Accepts (fun n ↦ edgeLabel (play n) (play (n + 1)))))
    (v₀ : V) :
    A.WinsObjectiveFrom .eve Obj v₀ ↔
      (A.edgeProductParityGame edgeLabel M).EveWinsFrom (v₀, M.init) := by
  rw [winsObjectiveFrom_iff, ParityGame.eveWinsFrom_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨_, isLegalStrategy_liftProductStrategy hσ.1, fun P hP0 hPlayP hFolP ↦ ?_⟩,
    fun ⟨τ, hτ⟩ ↦ ⟨_, A.isWinningObjectiveStrategyFrom_projProductStrategy hObj hτ⟩⟩
  rw [ParityGame.playerWinsPlay_eve_iff, eveWinsPlay_edgeProductParityGame_iff hP0 hPlayP]
  have hPlayV : A.IsPlay (fun n ↦ (P n).1) := fun n ↦
    ((A.mem_edgeProductParityGame_succs_iff edgeLabel M _ _).mp (hPlayP n)).1
  exact (hObj _ hPlayV).mp (hσ.2 _ (congrArg Prod.fst hP0) hPlayV
    (followsStrategy_fst_of_liftProductStrategy hFolP))

/-- Exact bidirectional reduction for Adam on transition-labeled arenas: Adam wins the complementary
objective `fun play ↦ ¬ Obj play` from `v₀` in `A` iff Adam wins
`A.edgeProductParityGame edgeLabel M` from `(v₀, M.init)`. -/
theorem winsObjectiveFrom_adam_iff_adamWinsFrom_edgeProductParityGame (A : TurnArena V)
    (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q) {Obj : (ℕ → V) → Prop}
    (hObj : ∀ play : ℕ → V, A.IsPlay play →
      (Obj play ↔ M.Accepts (fun n ↦ edgeLabel (play n) (play (n + 1)))))
    (v₀ : V) :
    A.WinsObjectiveFrom .adam (fun play ↦ ¬ Obj play) v₀ ↔
      (A.edgeProductParityGame edgeLabel M).AdamWinsFrom (v₀, M.init) := by
  rw [winsObjectiveFrom_iff, ParityGame.adamWinsFrom_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨_, isLegalStrategy_liftProductStrategy hσ.1, fun P hP0 hPlayP hFolP ↦ ?_⟩,
    fun ⟨τ, hτ⟩ ↦ ⟨_, A.isWinningObjectiveStrategyFrom_adam_projProductStrategy hObj hτ⟩⟩
  rw [ParityGame.playerWinsPlay_adam_iff, eveWinsPlay_edgeProductParityGame_iff hP0 hPlayP]
  have hPlayV : A.IsPlay (fun n ↦ (P n).1) := fun n ↦
    ((A.mem_edgeProductParityGame_succs_iff edgeLabel M _ _).mp (hPlayP n)).1
  exact mt (hObj _ hPlayV).mpr (hσ.2 _ (congrArg Prod.fst hP0) hPlayV
    (followsStrategy_fst_of_liftProductStrategy hFolP))

/-- Exact bidirectional reduction for Eve on vertex-labeled arenas (`label : V → α`): Eve wins `Obj`
from `v₀` in `A` iff Eve wins `A.productParityGame label M` from `(v₀, M.init)`. -/
theorem winsObjectiveFrom_eve_iff_eveWinsFrom_productParityGame (A : TurnArena V)
    (label : V → α) (M : DeterministicParityAutomaton α Q) {Obj : (ℕ → V) → Prop}
    (hObj : ∀ play : ℕ → V, A.IsPlay play →
      (Obj play ↔ M.Accepts (fun n ↦ label (play n))))
    (v₀ : V) :
    A.WinsObjectiveFrom .eve Obj v₀ ↔
      (A.productParityGame label M).EveWinsFrom (v₀, M.init) :=
  A.winsObjectiveFrom_eve_iff_eveWinsFrom_edgeProductParityGame (fun u _ ↦ label u) M hObj v₀

/-- Exact bidirectional reduction for Adam on vertex-labeled arenas (`label : V → α`): Adam wins
`fun play ↦ ¬ Obj play` from `v₀` in `A` iff Adam wins `A.productParityGame label M` from
`(v₀, M.init)`. -/
theorem winsObjectiveFrom_adam_iff_adamWinsFrom_productParityGame (A : TurnArena V)
    (label : V → α) (M : DeterministicParityAutomaton α Q) {Obj : (ℕ → V) → Prop}
    (hObj : ∀ play : ℕ → V, A.IsPlay play →
      (Obj play ↔ M.Accepts (fun n ↦ label (play n))))
    (v₀ : V) :
    A.WinsObjectiveFrom .adam (fun play ↦ ¬ Obj play) v₀ ↔
      (A.productParityGame label M).AdamWinsFrom (v₀, M.init) :=
  A.winsObjectiveFrom_adam_iff_adamWinsFrom_edgeProductParityGame (fun u _ ↦ label u) M hObj v₀

end TurnArena
