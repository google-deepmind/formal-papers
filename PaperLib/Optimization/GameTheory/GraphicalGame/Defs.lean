module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Optimization.GameTheory.GraphicalGame.GameForm

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Deterministic Graphical Games: Structures, Lasso Outcomes, and Normal Forms

This module develops the foundational carriers and normal-form theory of $n$-person deterministic
graphical (DG) games (`GameTheory.GraphicalGame`) over arbitrary player index types `ι` and
position quivers `V` under standard Lean axioms:

1. **Deterministic graphical game structures**: `GameTheory.GraphicalGame ι V` on any quiver `V`
   (including simple digraphs and parallel-arc multigraphs), partitioning positions into
   player-controlled positions (`owner v = some i`) and dead-end terminal positions
   (`owner v = none`), together with play-once conditions (`IsPlayOnce`, `IsStrictPlayOnce`),
   pure stationary strategies (`Strategy`, `StrategyProfile`), and induced deterministic state
   transitions (`step`, `play`).
2. **Strongly connected components and lasso outcomes**: classification of strongly connected
   components of `G.toDigraph` into transient components (`IsTransientSCC`), terminal outcomes
   (`Outcome.IsTerminal`), and inner cyclic outcomes (`Outcome.IsInner`), directed-cycle
   characterization of non-transient non-terminal components, stabilization of stationary plays
   into a single non-transient component after `Fintype.card V` steps (`toSCC_play_eq_of_le`,
   `not_isTransientSCC_play`), and the induced normal-form game form `GraphicalGame.normalForm`.

## Main declarations

- `GameTheory.GraphicalGame`, `GameTheory.GraphicalGame.toDigraph`,
  `GameTheory.GraphicalGame.owner`, `GameTheory.GraphicalGame.terminals`,
  `GameTheory.GraphicalGame.IsPlayOnce`, `GameTheory.GraphicalGame.IsStrictPlayOnce`,
  `GameTheory.GraphicalGame.Strategy`, `GameTheory.GraphicalGame.StrategyProfile`,
  `GameTheory.GraphicalGame.step`, `GameTheory.GraphicalGame.play`
- `GameTheory.GraphicalGame.IsTransientSCC`, `GameTheory.GraphicalGame.Outcome`,
  `GameTheory.GraphicalGame.Outcome.IsTerminal`, `GameTheory.GraphicalGame.Outcome.IsInner`,
  `GameTheory.GraphicalGame.exists_isSink`, `GameTheory.GraphicalGame.exists_terminalOutcome`,
  `GameTheory.GraphicalGame.toSCC_play_eq_of_le`, `GameTheory.GraphicalGame.normalForm`,
  `GameTheory.GraphicalGame.terminalOutcomes`, `GameTheory.GraphicalGame.innerOutcomes`

## References

* Bogdan Butyrin, Vladimir Gurvich, Anton Lutsenko, Mariya Naumova, Maxim Peskin, *A
  counterexample to conjecture "Catch 22"*, arXiv:2406.14587 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function Relation

namespace GameTheory

section GraphicalGameDefinitions

universe uι uV uE

variable {ι : Type uι} {V : Type uV} [Quiver.{uE} V]

/-- A deterministic graphical (DG) game structure over player index type `ι` and position quiver
`V`. Positions with at least one outgoing move are partitioned among players via `playerOf`, while
dead-end positions with no outgoing moves form the terminal positions `V_T`. -/
@[ext]
structure GraphicalGame (ι : Type uι) (V : Type uV) [Quiver.{uE} V] where
  /-- Player controlling each position that has at least one outgoing move. -/
  playerOf : {v : V // Nonempty (Σ w : V, v ⟶ w)} → ι
  /-- Initial position of the game. -/
  init : V

namespace GraphicalGame

/-- Underlying simple-arc digraph of a quiver `V`. -/
def toDigraph (_G : GraphicalGame ι V) : Digraph V where
  Adj u v := Nonempty (u ⟶ v)

/-- Definitional equality for `toDigraph`. -/
theorem toDigraph_def (G : GraphicalGame ι V) :
    G.toDigraph = ⟨fun u v ↦ Nonempty (u ⟶ v)⟩ := by
  rfl

@[simp]
theorem toDigraph_adj (G : GraphicalGame ι V) {u v : V} :
    G.toDigraph.Adj u v ↔ Nonempty (u ⟶ v) :=
  Iff.rfl

/-- Owner map assigning `some i` to positions controlled by player `i`, and `none` to dead-end
terminal positions. -/
noncomputable def owner (G : GraphicalGame ι V) (v : V) : Option ι := by
  classical exact if h : Nonempty (Σ w : V, v ⟶ w) then some (G.playerOf ⟨v, h⟩) else none

/-- Terminal positions `V_T` are positions with no outgoing moves (`G.owner v = none`). -/
def terminals (G : GraphicalGame ι V) : Set V :=
  {v : V | G.owner v = none}

/-- Definitional equality for `terminals`. -/
theorem terminals_def (G : GraphicalGame ι V) :
    G.terminals = {v : V | G.owner v = none} := by
  rfl

@[simp]
theorem owner_of_nonempty (G : GraphicalGame ι V) {v : V} (h : Nonempty (Σ w : V, v ⟶ w)) :
    G.owner v = some (G.playerOf ⟨v, h⟩) := by
  classical exact dite_eq_left_of_eq_true (eq_true h)

@[simp]
theorem owner_of_isEmpty (G : GraphicalGame ι V) {v : V} (h : IsEmpty (Σ w : V, v ⟶ w)) :
    G.owner v = none := by
  classical exact dite_eq_right_of_eq_false (eq_false (not_nonempty_iff.mpr h))

@[simp]
theorem owner_eq_none_iff (G : GraphicalGame ι V) {v : V} :
    G.owner v = none ↔ IsEmpty (Σ w : V, v ⟶ w) := by
  classical
  by_cases h : Nonempty (Σ w : V, v ⟶ w)
  · simp only [owner_of_nonempty G h, reduceCtorEq, false_iff]
    exact not_isEmpty_iff.mpr h
  · have hemp : IsEmpty (Σ w : V, v ⟶ w) := not_nonempty_iff.mp h
    simp only [owner_of_isEmpty G hemp, hemp]

@[simp]
theorem mem_terminals_iff (G : GraphicalGame ι V) {v : V} :
    v ∈ G.terminals ↔ IsEmpty (Σ w : V, v ⟶ w) :=
  G.owner_eq_none_iff

theorem owner_eq_some_iff (G : GraphicalGame ι V) {v : V} {i : ι} :
    G.owner v = some i ↔ ∃ h : Nonempty (Σ w : V, v ⟶ w), G.playerOf ⟨v, h⟩ = i := by
  classical
  by_cases h : Nonempty (Σ w : V, v ⟶ w)
  · simp only [owner_of_nonempty G h, Option.some.injEq]
    exact ⟨fun hi ↦ ⟨h, hi⟩, fun ⟨_, hi⟩ ↦ hi⟩
  · simp only [owner_of_isEmpty G (not_nonempty_iff.mp h), reduceCtorEq, false_iff]
    rintro ⟨h', _⟩
    exact h h'

/-- A DG game structure is play-once if each player controls at most one position. -/
def IsPlayOnce (G : GraphicalGame ι V) : Prop :=
  ∀ i : ι, Subsingleton {v : {v : V // Nonempty (Σ w : V, v ⟶ w)} // G.playerOf v = i}

/-- Definitional equality for `IsPlayOnce`. -/
theorem isPlayOnce_def (G : GraphicalGame ι V) :
    G.IsPlayOnce =
      ∀ i : ι, Subsingleton {v : {v : V // Nonempty (Σ w : V, v ⟶ w)} // G.playerOf v = i} := by
  rfl

/-- Characterization of `IsPlayOnce` in terms of `G.owner`. -/
theorem isPlayOnce_iff_subsingleton_owner (G : GraphicalGame ι V) :
    G.IsPlayOnce ↔ ∀ i : ι, Subsingleton {v : V // G.owner v = some i} := by
  refine ⟨fun h i ↦ ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩,
    fun h i ↦ ⟨fun ⟨⟨u, hu⟩, hu'⟩ ⟨⟨v, hv⟩, hv'⟩ ↦ ?_⟩⟩
  · obtain ⟨hu₁, hu₂⟩ := G.owner_eq_some_iff.mp hu
    obtain ⟨hv₁, hv₂⟩ := G.owner_eq_some_iff.mp hv
    have heq : (⟨⟨u, hu₁⟩, hu₂⟩ :
        {v : {v : V // Nonempty (Σ w : V, v ⟶ w)} // G.playerOf v = i}) =
        ⟨⟨v, hv₁⟩, hv₂⟩ :=
      (h i).elim _ _
    exact Subtype.ext (congrArg (fun z ↦ z.val.val) heq)
  · have hu : G.owner u = some i := G.owner_eq_some_iff.mpr ⟨hu, hu'⟩
    have hv : G.owner v = some i := G.owner_eq_some_iff.mpr ⟨hv, hv'⟩
    have heq : (⟨u, hu⟩ : {v : V // G.owner v = some i}) = ⟨v, hv⟩ :=
      (h i).elim _ _
    exact Subtype.ext (Subtype.ext (congrArg Subtype.val heq : u = v))

/-- Strict play-once condition requiring each player to control a unique position. -/
def IsStrictPlayOnce (G : GraphicalGame ι V) : Prop :=
  ∀ i : ι, ∃! v : V, G.owner v = some i

/-- Definitional equality for `IsStrictPlayOnce`. -/
theorem isStrictPlayOnce_def (G : GraphicalGame ι V) :
    G.IsStrictPlayOnce = ∀ i : ι, ∃! v : V, G.owner v = some i := by
  rfl

/-- Logical characterization of `IsStrictPlayOnce`. -/
@[grind =]
theorem isStrictPlayOnce_iff {G : GraphicalGame ι V} :
    G.IsStrictPlayOnce ↔ ∀ i : ι, ∃! v : V, G.owner v = some i :=
  Iff.rfl

/-- Every strictly play-once DG game structure is play-once. -/
theorem IsStrictPlayOnce.isPlayOnce {G : GraphicalGame ι V} (h : G.IsStrictPlayOnce) :
    G.IsPlayOnce := by
  rw [isPlayOnce_iff_subsingleton_owner]
  intro i
  obtain ⟨v, _, hv⟩ := h i
  exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((hv a ha).trans (hv b hb).symm)⟩

/-- Pure stationary strategy of player `i`: an outgoing move `(w, e)` at each position `v`
controlled by `i` (using `PSigma` so `u ⟶ v` may live in any universe `Sort uE`, including
`Prop`). -/
abbrev Strategy (G : GraphicalGame ι V) (i : ι) : Type _ :=
  ∀ v : {v : {v : V // Nonempty (Σ w : V, v ⟶ w)} // G.playerOf v = i},
    Σ' w : V, v.val.val ⟶ w

/-- Strategy profile (situation) assigning a pure stationary strategy to every player. -/
abbrev StrategyProfile (G : GraphicalGame ι V) : Type _ :=
  ∀ i : ι, G.Strategy i

/-- Every player has at least one pure stationary strategy. -/
noncomputable instance instNonemptyStrategy (G : GraphicalGame ι V) (i : ι) :
    Nonempty (G.Strategy i) :=
  ⟨fun v ↦ ⟨v.val.property.some.1, v.val.property.some.2⟩⟩

/-- One-step deterministic state transition under strategy profile `x`. Non-terminal vertices
follow the move selected by their controlling player; terminal vertices stay fixed. -/
noncomputable def step (G : GraphicalGame ι V) (x : G.StrategyProfile) (v : V) : V := by
  classical exact
    if h : Nonempty (Σ w : V, v ⟶ w) then
      (x (G.playerOf ⟨v, h⟩) ⟨⟨v, h⟩, rfl⟩).1
    else v

@[simp]
theorem step_of_isEmpty (G : GraphicalGame ι V) (x : G.StrategyProfile) {v : V}
    (h : IsEmpty (Σ w : V, v ⟶ w)) : G.step x v = v := by
  classical exact dite_eq_right_of_eq_false (eq_false (not_nonempty_iff.mpr h))

theorem step_of_nonempty (G : GraphicalGame ι V) (x : G.StrategyProfile) {v : V}
    (h : Nonempty (Σ w : V, v ⟶ w)) :
    G.step x v = (x (G.playerOf ⟨v, h⟩) ⟨⟨v, h⟩, rfl⟩).1 := by
  classical exact dite_eq_left_of_eq_true (eq_true h)

theorem step_eq_of_playerOf (G : GraphicalGame ι V) (x : G.StrategyProfile) {v : V}
    (h : Nonempty (Σ w : V, v ⟶ w)) {i : ι} (hp : G.playerOf ⟨v, h⟩ = i) :
    G.step x v = (x i ⟨⟨v, h⟩, hp⟩).1 := by
  subst hp
  exact G.step_of_nonempty x h

/-- At any non-terminal vertex `v`, `G.step x v` is the target of an actual move from `v`. -/
theorem adj_step_of_nonempty (G : GraphicalGame ι V) (x : G.StrategyProfile) {v : V}
    (h : Nonempty (Σ w : V, v ⟶ w)) : G.toDigraph.Adj v (G.step x v) := by
  rw [step_of_nonempty G x h, toDigraph_adj]
  exact ⟨(x (G.playerOf ⟨v, h⟩) ⟨⟨v, h⟩, rfl⟩).2⟩

/-- Every step of `G.step x` advances along `ReflTransGen G.toDigraph.Adj`. -/
theorem reflTransGen_adj_step (G : GraphicalGame ι V) (x : G.StrategyProfile) (v : V) :
    ReflTransGen G.toDigraph.Adj v (G.step x v) := by
  by_cases h : Nonempty (Σ w : V, v ⟶ w)
  · exact .single (G.adj_step_of_nonempty x h)
  · rw [step_of_isEmpty G x (not_nonempty_iff.mp h)]

/-- Iterating `G.step x` advances along `ReflTransGen G.toDigraph.Adj`. -/
theorem reflTransGen_adj_iterate_step (G : GraphicalGame ι V) (x : G.StrategyProfile)
    (v : V) (t : ℕ) : ReflTransGen G.toDigraph.Adj v ((G.step x)^[t] v) := by
  induction t with
  | zero => exact .refl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (G.reflTransGen_adj_step x _)

/-- Unilateral update of player `i`'s strategy does not change `G.step` at vertices not
controlled by player `i`. -/
theorem step_update_ne [DecidableEq ι] (G : GraphicalGame ι V) (x : G.StrategyProfile) {i : ι}
    (y : G.Strategy i) {v : V} (hv : G.owner v ≠ some i) :
    G.step (Function.update x i y) v = G.step x v := by
  by_cases h : Nonempty (Σ w : V, v ⟶ w)
  · rw [step_of_nonempty G _ h, step_of_nonempty G _ h]
    have hne : G.playerOf ⟨v, h⟩ ≠ i := fun heq ↦
      hv ((G.owner_of_nonempty h).trans (congrArg some heq))
    rw [Function.update_of_ne hne]
  · have hemp : IsEmpty (Σ w : V, v ⟶ w) := not_nonempty_iff.mp h
    rw [step_of_isEmpty G _ hemp, step_of_isEmpty G _ hemp]

/-- Infinite play `t ↦ (G.step x)^[t] G.init` generated by strategy profile `x` from `G.init`. -/
noncomputable def play (G : GraphicalGame ι V) (x : G.StrategyProfile) (t : ℕ) : V :=
  (G.step x)^[t] G.init

/-- Definitional equality for `play`. -/
theorem play_def (G : GraphicalGame ι V) (x : G.StrategyProfile) :
    G.play x = fun t ↦ (G.step x)^[t] G.init := by
  rfl

@[simp]
theorem play_zero (G : GraphicalGame ι V) (x : G.StrategyProfile) :
    G.play x 0 = G.init := by
  rfl

theorem play_succ (G : GraphicalGame ι V) (x : G.StrategyProfile) (t : ℕ) :
    G.play x (t + 1) = G.step x (G.play x t) :=
  Function.iterate_succ_apply' (G.step x) t G.init

theorem play_add (G : GraphicalGame ι V) (x : G.StrategyProfile) (t₁ t₂ : ℕ) :
    G.play x (t₁ + t₂) = (G.step x)^[t₂] (G.play x t₁) := by
  rw [play, play, add_comm, Function.iterate_add_apply]

theorem reflTransGen_adj_play (G : GraphicalGame ι V) (x : G.StrategyProfile) (t : ℕ) :
    ReflTransGen G.toDigraph.Adj G.init (G.play x t) :=
  G.reflTransGen_adj_iterate_step x G.init t

/-! ### Outcomes and Lasso Stabilization -/

/-- A strongly connected component `C` of `G.toDigraph` is transient if it consists of a single
non-terminal vertex carrying no self-loop. -/
def IsTransientSCC (G : GraphicalGame ι V) (C : G.toDigraph.SCC) : Prop :=
  ∃ v : V, C.carrier = {v} ∧ Nonempty (Σ w : V, v ⟶ w) ∧ IsEmpty (v ⟶ v)

/-- Definitional equality for `IsTransientSCC`. -/
theorem isTransientSCC_def (G : GraphicalGame ι V) (C : G.toDigraph.SCC) :
    G.IsTransientSCC C =
      (∃ v : V, C.carrier = {v} ∧ Nonempty (Σ w : V, v ⟶ w) ∧ IsEmpty (v ⟶ v)) := by
  rfl

@[grind =]
theorem isTransientSCC_iff {G : GraphicalGame ι V} {C : G.toDigraph.SCC} :
    G.IsTransientSCC C ↔
      ∃ v : V, C.carrier = {v} ∧ Nonempty (Σ w : V, v ⟶ w) ∧ IsEmpty (v ⟶ v) :=
  Iff.rfl

/-- Every non-transient strongly connected component either consists of a single dead-end
terminal vertex or contains a nonempty directed cycle (`TransGen G.toDigraph.Adj v v`). -/
theorem terminal_or_exists_transGen_self_of_not_isTransientSCC (G : GraphicalGame ι V)
    {C : G.toDigraph.SCC} (hnt : ¬ G.IsTransientSCC C) :
    (∃ v ∈ G.terminals, C.carrier = {v}) ∨ ∃ v ∈ C.carrier, TransGen G.toDigraph.Adj v v := by
  obtain ⟨v, hv⟩ := C.carrier_nonempty
  by_cases hsing : C.carrier = {v}
  · by_cases hemp : IsEmpty (Σ w : V, v ⟶ w)
    · exact Or.inl ⟨v, G.mem_terminals_iff.mpr hemp, hsing⟩
    · have hloop : Nonempty (v ⟶ v) := by
        by_contra hnloop
        exact hnt ⟨v, hsing, not_isEmpty_iff.mp hemp, not_nonempty_iff.mp hnloop⟩
      exact Or.inr ⟨v, hv, .single (G.toDigraph_adj.mpr hloop)⟩
  · have hex : ∃ u ∈ C.carrier, u ≠ v := by
      by_contra hall
      push Not at hall
      apply hsing
      ext x
      exact ⟨fun hx ↦ Set.mem_singleton_iff.mpr (hall x hx),
        fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hv⟩
    obtain ⟨u, hu, huv_ne⟩ := hex
    have hvu : TransGen G.toDigraph.Adj v u :=
      (ReflTransGen.cases_head_iff.mp (Digraph.SCC.reflTransGen_of_mem_carrier hv hu)).resolve_left
        huv_ne.symm |> fun ⟨z, hvz, hzu⟩ ↦ TransGen.head' hvz hzu
    have huv : ReflTransGen G.toDigraph.Adj u v :=
      Digraph.SCC.reflTransGen_of_mem_carrier hu hv
    rcases ReflTransGen.cases_head huv with rfl | ⟨z, huz, hzv⟩
    · exact (huv_ne rfl).elim
    · exact Or.inr ⟨v, hv, hvu.trans (TransGen.head' huz hzv)⟩

/-- Every sink strongly connected component is non-transient. -/
theorem not_isTransientSCC_of_isSink (G : GraphicalGame ι V) {C : G.toDigraph.SCC}
    (h : C.IsSink) : ¬ G.IsTransientSCC C := by
  rintro ⟨v, hcar, ⟨w, hvw⟩, hnloop⟩
  have hv : v ∈ C.carrier := hcar ▸ Set.mem_singleton v
  have hw : w ∈ C.carrier := h.mem_carrier_of_adj hv ⟨hvw⟩
  rw [hcar, Set.mem_singleton_iff] at hw
  subst hw
  exact hnloop.false hvw

/-- The set of outcomes of `G`: all non-transient strongly connected components of `G.toDigraph`. -/
abbrev Outcome (G : GraphicalGame ι V) : Type uV :=
  {C : G.toDigraph.SCC // ¬ G.IsTransientSCC C}

/-- When `V` is finite, `G.Outcome` is finite. -/
instance instFiniteOutcome [Finite V] (G : GraphicalGame ι V) : Finite G.Outcome := by
  have _ : Finite G.toDigraph.SCC := Finite.of_surjective _ G.toDigraph.toSCC_surjective
  exact Subtype.finite

/-- An outcome `ω : G.Outcome` is terminal if its strongly connected component is a sink. -/
def Outcome.IsTerminal {G : GraphicalGame ι V} (ω : G.Outcome) : Prop :=
  ω.val.IsSink

theorem Outcome.isTerminal_def {G : GraphicalGame ι V} (ω : G.Outcome) :
    ω.IsTerminal = ω.val.IsSink := by
  rfl

@[simp, grind =]
theorem Outcome.isTerminal_iff {G : GraphicalGame ι V} {ω : G.Outcome} :
    ω.IsTerminal ↔ ω.val.IsSink :=
  Iff.rfl

/-- An outcome `ω : G.Outcome` is inner (cyclic) if its strongly connected component is not a
sink. -/
def Outcome.IsInner {G : GraphicalGame ι V} (ω : G.Outcome) : Prop :=
  ¬ ω.val.IsSink

theorem Outcome.isInner_def {G : GraphicalGame ι V} (ω : G.Outcome) :
    ω.IsInner = ¬ ω.val.IsSink := by
  rfl

@[simp, grind =]
theorem Outcome.isInner_iff {G : GraphicalGame ι V} {ω : G.Outcome} :
    ω.IsInner ↔ ¬ ω.val.IsSink :=
  Iff.rfl

/-- Every outcome is either terminal or inner, and never both. -/
theorem outcome_isTerminal_or_isInner {G : GraphicalGame ι V} (ω : G.Outcome) :
    ω.IsTerminal ∨ ω.IsInner :=
  em ω.IsTerminal

theorem outcome_not_isTerminal_and_isInner {G : GraphicalGame ι V} (ω : G.Outcome) :
    ¬ (ω.IsTerminal ∧ ω.IsInner) :=
  fun ⟨h₁, h₂⟩ ↦ h₂ h₁

/-- Every dead-end terminal vertex `v` defines a terminal outcome. -/
def toOutcomeOfTerminal (G : GraphicalGame ι V) (v : V) (hv : IsEmpty (Σ w : V, v ⟶ w)) :
    G.Outcome :=
  ⟨G.toDigraph.toSCC v, by
    rintro ⟨u, hcar, hne, _⟩
    have hv_mem : v ∈ (G.toDigraph.toSCC v).carrier := rfl
    rw [hcar, Set.mem_singleton_iff] at hv_mem
    subst hv_mem
    exact hv.elim hne.some⟩

@[simp]
theorem toOutcomeOfTerminal_val (G : GraphicalGame ι V) (v : V) (hv : IsEmpty (Σ w : V, v ⟶ w)) :
    (G.toOutcomeOfTerminal v hv).val = G.toDigraph.toSCC v := by
  rfl

@[simp]
theorem isSink_toSCC_of_isEmpty (G : GraphicalGame ι V) (v : V)
    (hv : IsEmpty (Σ w : V, v ⟶ w)) :
    (G.toDigraph.toSCC v).IsSink := by
  rintro x ⟨_, a, b, ha, _, hab⟩
  have hav : a = v := by
    have h₂ := (Digraph.toSCC_eq_iff.mp ha).2
    rcases ReflTransGen.cases_head h₂ with rfl | ⟨z, hvz, _⟩
    · rfl
    · exact False.elim (hv.elim ⟨z, hvz.some⟩)
  subst hav
  exact hv.elim ⟨b, hab.some⟩

theorem toOutcomeOfTerminal_isTerminal (G : GraphicalGame ι V) (v : V)
    (hv : IsEmpty (Σ w : V, v ⟶ w)) :
    (G.toOutcomeOfTerminal v hv).IsTerminal :=
  G.isSink_toSCC_of_isEmpty v hv

/-- Every sink strongly connected component defines a terminal outcome. -/
def toOutcomeOfIsSink (G : GraphicalGame ι V) (S : G.toDigraph.SCC) (hS : S.IsSink) :
    G.Outcome :=
  ⟨S, G.not_isTransientSCC_of_isSink hS⟩

@[simp]
theorem toOutcomeOfIsSink_val (G : GraphicalGame ι V) (S : G.toDigraph.SCC) (hS : S.IsSink) :
    (G.toOutcomeOfIsSink S hS).val = S := by
  rfl

theorem toOutcomeOfIsSink_isTerminal (G : GraphicalGame ι V) (S : G.toDigraph.SCC)
    (hS : S.IsSink) :
    (G.toOutcomeOfIsSink S hS).IsTerminal :=
  hS

/-- Every finite DG game structure admits at least one sink strongly connected component
reachable from `G.init`. -/
theorem exists_isSink [Finite V] (G : GraphicalGame ι V) :
    ∃ S : G.toDigraph.SCC, S.IsSink ∧ G.toDigraph.toSCC G.init ≤ S :=
  G.toDigraph.exists_isSink_le (G.toDigraph.toSCC G.init)

/-- Every finite DG game structure admits at least one terminal outcome. -/
theorem exists_terminalOutcome [Finite V] (G : GraphicalGame ι V) :
    ∃ ω : G.Outcome, ω.IsTerminal := by
  obtain ⟨S, hS, _⟩ := G.exists_isSink
  exact ⟨G.toOutcomeOfIsSink S hS, hS⟩

omit [Quiver.{uE} V] in
private theorem iterate_periodic_of_fintype [Fintype V] (f : V → V) (s : V) :
    ∃ a p : ℕ, a < Fintype.card V ∧ 0 < p ∧ ∀ t q : ℕ, a ≤ t → f^[t + q * p] s = f^[t] s := by
  have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
    simp only [Fintype.card_fin, lt_add_iff_pos_right, zero_lt_one]
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card V + 1) ↦ f^[k.val] s) hcard
  have hstep : ∀ d m : ℕ, f^[m + d] s = f^[m] s → ∀ k : ℕ, f^[m + k] s = f^[m + k + d] s := by
    intro d m hm k
    induction k with
    | zero => exact hm.symm
    | succ k ih =>
      have h₁ : m + (k + 1) = (m + k).succ := rfl
      rw [h₁, Function.iterate_succ_apply' f, ih, ← Function.iterate_succ_apply' f]
      congr 2
      omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hab | hba
  · refine ⟨i.val, j.val - i.val, Nat.lt_of_lt_of_le hab (Nat.lt_succ_iff.mp j.isLt),
      Nat.sub_pos_of_lt hab, fun t q ht ↦ ?_⟩
    induction q with
    | zero => simp only [zero_mul, add_zero]
    | succ q ih =>
      have hidx : t + (q + 1) * (j.val - i.val) = t + q * (j.val - i.val) + (j.val - i.val) := by
          ring
      rw [hidx]
      have hle : i.val ≤ t + q * (j.val - i.val) := le_trans ht (Nat.le_add_right _ _)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      rw [hk, ← hstep (j.val - i.val) i.val
        (by rw [Nat.add_sub_cancel' (le_of_lt hab)]; exact heq.symm) k, ← hk, ih]
  · refine ⟨j.val, i.val - j.val, Nat.lt_of_lt_of_le hba (Nat.lt_succ_iff.mp i.isLt),
      Nat.sub_pos_of_lt hba, fun t q ht ↦ ?_⟩
    induction q with
    | zero => simp only [zero_mul, add_zero]
    | succ q ih =>
      have hidx : t + (q + 1) * (i.val - j.val) = t + q * (i.val - j.val) + (i.val - j.val) := by
          ring
      rw [hidx]
      have hle : j.val ≤ t + q * (i.val - j.val) := le_trans ht (Nat.le_add_right _ _)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      rw [hk, ← hstep (i.val - j.val) j.val
        (by rw [Nat.add_sub_cancel' (le_of_lt hba)]; exact heq) k, ← hk, ih]

/-- Along any play `G.play x`, all positions from time `Fintype.card V` onward lie in the same
strongly connected component of `G.toDigraph`. -/
theorem toSCC_play_eq_of_le [Fintype V] (G : GraphicalGame ι V) (x : G.StrategyProfile)
    {t : ℕ} (ht : Fintype.card V ≤ t) :
    G.toDigraph.toSCC (G.play x t) = G.toDigraph.toSCC (G.play x (Fintype.card V)) := by
  obtain ⟨a, p, ha, hp, hper⟩ := iterate_periodic_of_fintype (G.step x) G.init
  have hreach : ∀ t₁ t₂ : ℕ, a ≤ t₁ → a ≤ t₂ →
      ReflTransGen G.toDigraph.Adj (G.play x t₁) (G.play x t₂) := by
    intro t₁ t₂ ht₁ ht₂
    have hle : t₁ ≤ t₂ + (t₁ + 1) * p := by
      have hp₁ : 1 ≤ p := hp
      calc
        t₁ ≤ (t₁ + 1) * 1 := by omega
        _ ≤ (t₁ + 1) * p := Nat.mul_le_mul_left (t₁ + 1) hp₁
        _ ≤ t₂ + (t₁ + 1) * p := Nat.le_add_left _ _
    have hper' : G.play x (t₂ + (t₁ + 1) * p) = G.play x t₂ := hper t₂ (t₁ + 1) ht₂
    rw [← hper', ← Nat.add_sub_of_le hle, G.play_add]
    exact G.reflTransGen_adj_iterate_step x _ _
  have haN : a ≤ Fintype.card V := le_of_lt ha
  have hat : a ≤ t := le_trans haN ht
  exact Digraph.toSCC_eq_iff.mpr ⟨hreach t (Fintype.card V) hat haN,
    hreach (Fintype.card V) t haN hat⟩

/-- The stabilizing strongly connected component `G.toDigraph.toSCC (G.play x (Fintype.card V))`
is never transient. -/
theorem not_isTransientSCC_play [Fintype V] (G : GraphicalGame ι V) (x : G.StrategyProfile) :
    ¬ G.IsTransientSCC (G.toDigraph.toSCC (G.play x (Fintype.card V))) := by
  rintro ⟨v, hcar, hne, hnloop⟩
  have hvN : G.play x (Fintype.card V) = v := by
    have hmem : G.play x (Fintype.card V) ∈
        (G.toDigraph.toSCC (G.play x (Fintype.card V))).carrier := rfl
    rwa [hcar, Set.mem_singleton_iff] at hmem
  have hvN₁ : G.play x (Fintype.card V + 1) = v := by
    have hscc : G.toDigraph.toSCC (G.play x (Fintype.card V + 1)) =
        G.toDigraph.toSCC (G.play x (Fintype.card V)) :=
      G.toSCC_play_eq_of_le x (Nat.le_succ _)
    have hmem : G.play x (Fintype.card V + 1) ∈
        (G.toDigraph.toSCC (G.play x (Fintype.card V))).carrier := hscc
    rwa [hcar, Set.mem_singleton_iff] at hmem
  have hadj := G.adj_step_of_nonempty x (hvN ▸ hne)
  rw [← G.play_succ, hvN, hvN₁, toDigraph_adj] at hadj
  exact hnloop.false hadj.some

/-- Normal form of a finite DG game structure: maps each strategy profile `x` to the unique
non-transient strongly connected component visited infinitely often along `G.play x`. -/
noncomputable def normalForm [Fintype V] (G : GraphicalGame ι V) (x : G.StrategyProfile) :
    G.Outcome :=
  ⟨G.toDigraph.toSCC (G.play x (Fintype.card V)), G.not_isTransientSCC_play x⟩

@[simp]
theorem normalForm_val [Fintype V] (G : GraphicalGame ι V) (x : G.StrategyProfile) :
    (G.normalForm x).val = G.toDigraph.toSCC (G.play x (Fintype.card V)) := by
  rfl

/-- If `G.play x t` enters a sink component `S`, then `G.normalForm x` equals `S`. -/
theorem normalForm_eq_of_mem_sink [Fintype V] (G : GraphicalGame ι V) (x : G.StrategyProfile)
    {S : G.toDigraph.SCC} (hS : S.IsSink) {t : ℕ} (ht : G.play x t ∈ S.carrier) :
    (G.normalForm x).val = S := by
  let t' := max t (Fintype.card V)
  have ht₁ : t ≤ t' := le_max_left _ _
  have ht₂ : Fintype.card V ≤ t' := le_max_right _ _
  have hreach : ReflTransGen G.toDigraph.Adj (G.play x t) (G.play x t') := by
    rw [← Nat.add_sub_of_le ht₁, G.play_add]
    exact G.reflTransGen_adj_iterate_step x _ _
  have hmem : G.play x t' ∈ S.carrier := hS.mem_carrier_of_reflTransGen ht hreach
  have hscc : G.toDigraph.toSCC (G.play x t') = S := hmem
  rw [normalForm_val, ← hscc]
  exact (G.toSCC_play_eq_of_le x ht₂).symm

/-- If `G.play x t` hits a dead-end terminal vertex `v`, then `G.normalForm x` is
`G.toDigraph.toSCC v`. -/
theorem normalForm_eq_of_terminal [Fintype V] (G : GraphicalGame ι V) (x : G.StrategyProfile)
    {v : V} (hv : IsEmpty (Σ w : V, v ⟶ w)) {t : ℕ} (ht : G.play x t = v) :
    (G.normalForm x).val = G.toDigraph.toSCC v := by
  let t' := max t (Fintype.card V)
  have ht₁ : t ≤ t' := le_max_left _ _
  have ht₂ : Fintype.card V ≤ t' := le_max_right _ _
  have hfix : ∀ d : ℕ, (G.step x)^[d] v = v := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => rw [Function.iterate_succ_apply', ih, G.step_of_isEmpty x hv]
  have hplay : G.play x t' = v := by
    rw [← Nat.add_sub_of_le ht₁, G.play_add, ht, hfix]
  rw [normalForm_val, ← hplay]
  exact (G.toSCC_play_eq_of_le x ht₂).symm

/-- Finite set of terminal outcomes of `G`. -/
noncomputable def terminalOutcomes [Finite V] (G : GraphicalGame ι V) : Finset G.Outcome := by
  classical
  let _ : Fintype G.Outcome := Fintype.ofFinite G.Outcome
  exact Finset.univ.filter Outcome.IsTerminal

@[simp]
theorem mem_terminalOutcomes [Finite V] (G : GraphicalGame ι V) {ω : G.Outcome} :
    ω ∈ G.terminalOutcomes ↔ ω.IsTerminal := by
  classical
  simp only [terminalOutcomes, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every finite DG game structure has a nonempty `Finset` of terminal outcomes. -/
theorem terminalOutcomes_nonempty [Finite V] (G : GraphicalGame ι V) :
    G.terminalOutcomes.Nonempty := by
  obtain ⟨ω, hω⟩ := G.exists_terminalOutcome
  exact ⟨ω, G.mem_terminalOutcomes.mpr hω⟩

/-- Finite set of inner (cyclic) outcomes of `G`. -/
noncomputable def innerOutcomes [Finite V] (G : GraphicalGame ι V) : Finset G.Outcome := by
  classical
  let _ : Fintype G.Outcome := Fintype.ofFinite G.Outcome
  exact Finset.univ.filter Outcome.IsInner

@[simp]
theorem mem_innerOutcomes [Finite V] (G : GraphicalGame ι V) {ω : G.Outcome} :
    ω ∈ G.innerOutcomes ↔ ω.IsInner := by
  classical
  simp only [innerOutcomes, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `G.terminalOutcomes` and `G.innerOutcomes` are disjoint. -/
theorem disjoint_terminalOutcomes_innerOutcomes [Finite V] (G : GraphicalGame ι V) :
    Disjoint G.terminalOutcomes G.innerOutcomes := by
  classical
  rw [Finset.disjoint_left]
  intro ω h₁ h₂
  exact G.outcome_not_isTerminal_and_isInner ω
    ⟨G.mem_terminalOutcomes.mp h₁, G.mem_innerOutcomes.mp h₂⟩

end GraphicalGame

end GraphicalGameDefinitions

end GameTheory
