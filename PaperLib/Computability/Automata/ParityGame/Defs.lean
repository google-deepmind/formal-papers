module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Turn-Based Parity Games, Infinite Plays, and Strategies

This module defines two-player turn-based arenas (`TurnArena`), parity games (`ParityGame`),
infinite plays, general (history-dependent) strategies, positional (memoryless) strategies, and
the minimum-priority parity winning condition for Eve and Adam.

## Main declarations

* `ParityPlayer`, `ParityPlayer.opp`, `ParityPlayer.PrefersParity`: the two players `eve` and
  `adam`, their involution, and parity preference.
* `TurnArena`, `TurnArena.ofDigraph`, `TurnArena.toDigraph`, `TurnArena.digraphEquiv`,
  `TurnArena.IsSinkFree`, `TurnArena.IsPlay`, `TurnArena.IsPlayHistory`: two-player turn-based
  arenas, equivalence with `(V → ParityPlayer) × Digraph V`, sink-freeness, plays, and histories.
* `TurnArena.Strategy`, `TurnArena.IsLegalStrategy`, `TurnArena.FollowsStrategy`,
  `TurnArena.PositionalStrategy`, `TurnArena.IsLegalPositionalStrategyOn`,
  `TurnArena.IsLegalPositionalStrategy`, `TurnArena.PositionalStrategy.toStrategy`,
  `TurnArena.FollowsPositionalStrategy`, `TurnArena.jointHistory`, `TurnArena.jointPlay`,
  `TurnArena.defaultPositionalStrategy`: general and positional strategies and unique joint plays.
* `ParityGame`, `ParityGame.infOftenPriorities`, `ParityGame.minInfPriority`,
  `ParityGame.EveWinsPlay`, `ParityGame.PlayerWinsPlay`, `ParityGame.IsWinningStrategyFrom`,
  `ParityGame.IsWinningPositionalStrategyFrom`, `ParityGame.PlayerWinsFrom`,
  `ParityGame.PlayerWinsPositionallyFrom`, `ParityGame.EveWinsFrom`, `ParityGame.AdamWinsFrom`,
  `ParityGame.EveWinsPositionallyFrom`, `ParityGame.AdamWinsPositionallyFrom`,
  `ParityGame.IsPositionallyDetermined`, `ParityGame.complement`: parity games, winning conditions,
  determinacy, and game complementation.

## References

* Alexander Kozachinskiy, *Energy Games over Totally Ordered Groups*, arXiv:2205.04508 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-- The two players `eve` (Player `0`) and `adam` (Player `1`) in a turn-based parity game. -/
inductive ParityPlayer : Type
  /-- Player `0`, who prefers even minimum infinitely-occurring priorities. -/
  | eve : ParityPlayer
  /-- Player `1`, who prefers odd minimum infinitely-occurring priorities. -/
  | adam : ParityPlayer

namespace ParityPlayer

/-- Explicit `DecidableEq` instance for `ParityPlayer`. -/
@[instance_reducible]
def instDecidableEq : DecidableEq ParityPlayer
  | .eve, .eve => isTrue rfl
  | .eve, .adam => isFalse fun h ↦ by cases h
  | .adam, .eve => isFalse fun h ↦ by cases h
  | .adam, .adam => isTrue rfl

attribute [instance] instDecidableEq

/-- `Fintype` enumeration of the two players `eve` and `adam`. -/
instance instFintype : Fintype ParityPlayer where
  elems := {.eve, .adam}
  complete x := by cases x <;> simp

/-- `ParityPlayer` has two distinct inhabitants `eve` and `adam`. -/
instance instNontrivial : Nontrivial ParityPlayer := ⟨⟨.eve, .adam, by decide⟩⟩

/-- The opponent of a player (`eve` ↔ `adam`). -/
def opp : ParityPlayer → ParityPlayer
  | .eve => .adam
  | .adam => .eve

/-- Definitional unfolding of `ParityPlayer.opp`. -/
lemma opp_def (p : ParityPlayer) :
    p.opp = match p with | .eve => .adam | .adam => .eve := rfl

/-- The opponent of `eve` is `adam`. -/
@[simp, grind =] lemma opp_eve : opp .eve = .adam := rfl

/-- The opponent of `adam` is `eve`. -/
@[simp, grind =] lemma opp_adam : opp .adam = .eve := rfl

/-- `ParityPlayer.opp` is an involution. -/
@[simp, grind =] lemma opp_opp (p : ParityPlayer) : p.opp.opp = p := by cases p <;> rfl

/-- Every player is distinct from its opponent. -/
@[simp] lemma opp_ne_self (p : ParityPlayer) : p.opp ≠ p := by cases p <;> decide

/-- Equational characterization of `p.opp = q` via `p = q.opp`. -/
lemma opp_eq_iff (p q : ParityPlayer) : p.opp = q ↔ p = q.opp := by cases p <;> cases q <;> decide

/-- Preferred parity predicate: `eve` prefers even priorities and `adam` prefers odd priorities. -/
def PrefersParity : ParityPlayer → ℕ → Prop
  | .eve, c => Even c
  | .adam, c => Odd c

/-- Disjunctive characterization of `ParityPlayer.PrefersParity`. -/
@[grind =] lemma prefersParity_iff (p : ParityPlayer) (c : ℕ) :
    p.PrefersParity c ↔ (p = .eve ∧ Even c) ∨ (p = .adam ∧ Odd c) := by
  cases p <;> simp [PrefersParity]

/-- `eve` prefers priority `c` iff `c` is even. -/
@[simp, grind =] lemma prefersParity_eve_iff (c : ℕ) : PrefersParity .eve c ↔ Even c := Iff.rfl

/-- `adam` prefers priority `c` iff `c` is odd. -/
@[simp, grind =] lemma prefersParity_adam_iff (c : ℕ) : PrefersParity .adam c ↔ Odd c := Iff.rfl

/-- The opponent `p.opp` prefers priority `c` iff `p` does not. -/
@[simp, grind =] lemma prefersParity_opp_iff (p : ParityPlayer) (c : ℕ) :
    p.opp.PrefersParity c ↔ ¬ p.PrefersParity c := by cases p <;> simp [Nat.not_even_iff_odd]

/-- Incrementing a priority by `1` flips parity preference to the opponent. -/
@[simp, grind =] lemma prefersParity_add_one_iff (p : ParityPlayer) (c : ℕ) :
    p.PrefersParity (c + 1) ↔ p.opp.PrefersParity c := by
  cases p <;> simp [Nat.even_add_one, Nat.odd_add_one, Nat.not_even_iff_odd, Nat.not_odd_iff_even]

/-- Non-vacuity witness for `ParityPlayer.PrefersParity`. -/
lemma exists_prefersParity : ∃ p : ParityPlayer, p.PrefersParity 2 := ⟨.eve, ⟨1, rfl⟩⟩

/-- Non-tautology witness for `ParityPlayer.PrefersParity`. -/
lemma exists_not_prefersParity : ∃ p : ParityPlayer, ¬ p.PrefersParity 2 := ⟨.adam, by simp⟩

end ParityPlayer

/-- A two-player turn-based directed arena over vertex type `V`, consisting of a vertex-ownership
map `owner : V → ParityPlayer` and an outgoing-successor map `succs : V → Set V` (canonically
equivalent to `(V → ParityPlayer) × Digraph V` via `TurnArena.digraphEquiv`). -/
@[ext]
structure TurnArena (V : Type*) where
  /-- Player owning each vertex. -/
  owner : V → ParityPlayer
  /-- Set of outgoing successor vertices from each vertex. -/
  succs : V → Set V

/-- Ownership projection of `TurnArena.mk`. -/
@[simp] lemma TurnArena.mk_owner {V : Type*} (owner : V → ParityPlayer) (succs : V → Set V)
    (v : V) : (TurnArena.mk owner succs).owner v = owner v := rfl

/-- Successor-set projection of `TurnArena.mk`. -/
@[simp] lemma TurnArena.mk_succs {V : Type*} (owner : V → ParityPlayer) (succs : V → Set V)
    (v : V) : (TurnArena.mk owner succs).succs v = succs v := rfl

namespace TurnArena

/-- A general (history-dependent) strategy on vertices `V` maps a finite history `h : List V` and
current vertex `v : V` (representing the nonempty prefix `h ++ [v]`) to a chosen next vertex. -/
abbrev Strategy (V : Type*) : Type _ := List V → V → V

/-- A positional (memoryless) strategy on vertices `V` is a map `V → V` depending only on the
current vertex. -/
abbrev PositionalStrategy (V : Type*) : Type _ := V → V

variable {V : Type*}

/-- Underlying directed graph `Digraph V` of a turn-based arena `A`, with an edge `u → v` iff
`v ∈ A.succs u`. -/
def toDigraph (A : TurnArena V) : Digraph V where Adj u v := v ∈ A.succs u

/-- Definitional unfolding of `TurnArena.toDigraph`. -/
lemma toDigraph_def (A : TurnArena V) : A.toDigraph = ⟨fun u v ↦ v ∈ A.succs u⟩ := rfl

/-- Adjacency in `A.toDigraph` holds iff `v ∈ A.succs u`. -/
@[simp, grind =] lemma toDigraph_adj (A : TurnArena V) (u v : V) :
    A.toDigraph.Adj u v ↔ v ∈ A.succs u := Iff.rfl

/-- Turn-based arena constructed from a vertex-ownership map `owner : V → ParityPlayer` and a
Mathlib directed graph `D : Digraph V`. -/
def ofDigraph (owner : V → ParityPlayer) (D : Digraph V) : TurnArena V :=
  ⟨owner, fun u ↦ {v : V | D.Adj u v}⟩

/-- Definitional unfolding of `TurnArena.ofDigraph`. -/
lemma ofDigraph_def (owner : V → ParityPlayer) (D : Digraph V) :
    ofDigraph owner D = ⟨owner, fun u ↦ {v : V | D.Adj u v}⟩ := rfl

/-- Vertex ownership of `TurnArena.ofDigraph owner D`. -/
@[simp, grind =] lemma ofDigraph_owner (owner : V → ParityPlayer) (D : Digraph V) (v : V) :
    (ofDigraph owner D).owner v = owner v := rfl

/-- Outgoing-successor membership in `TurnArena.ofDigraph owner D` holds iff `D.Adj u v`. -/
@[simp, grind =] lemma mem_ofDigraph_succs_iff (owner : V → ParityPlayer) (D : Digraph V)
    (u v : V) : v ∈ (ofDigraph owner D).succs u ↔ D.Adj u v := Iff.rfl

/-- Converting `TurnArena.ofDigraph owner D` back to a `Digraph` recovers `D`. -/
@[simp, grind =] lemma toDigraph_ofDigraph (owner : V → ParityPlayer) (D : Digraph V) :
    (ofDigraph owner D).toDigraph = D := by ext u v; rfl

/-- Reconstructing a `TurnArena` from `A.owner` and `A.toDigraph` recovers `A`. -/
@[simp, grind =] lemma ofDigraph_toDigraph (A : TurnArena V) :
    ofDigraph A.owner A.toDigraph = A := by ext v <;> rfl

/-- Canonical equivalence between turn-based arenas `TurnArena V` and pairs
`(V → ParityPlayer) × Digraph V` of vertex ownership and a Mathlib directed graph. -/
def digraphEquiv (V : Type*) : TurnArena V ≃ (V → ParityPlayer) × Digraph V where
  toFun A := (A.owner, A.toDigraph)
  invFun p := ofDigraph p.1 p.2
  left_inv := ofDigraph_toDigraph
  right_inv p := Prod.ext rfl (toDigraph_ofDigraph p.1 p.2)

/-- Forward evaluation of `TurnArena.digraphEquiv`. -/
@[simp, grind =] lemma digraphEquiv_apply (A : TurnArena V) :
    digraphEquiv V A = (A.owner, A.toDigraph) := rfl

/-- Inverse evaluation of `TurnArena.digraphEquiv`. -/
@[simp, grind =] lemma digraphEquiv_symm_apply (p : (V → ParityPlayer) × Digraph V) :
    (digraphEquiv V).symm p = ofDigraph p.1 p.2 := rfl

private def altBoolPlay : ℕ → Bool
  | 0 => true
  | n + 1 => !(altBoolPlay n)

/-- An arena `A` is sink-free if every vertex `v : V` has at least one outgoing successor in
`A.succs v`. -/
def IsSinkFree (A : TurnArena V) : Prop := ∀ v : V, (A.succs v).Nonempty

/-- Characterization of `TurnArena.IsSinkFree`. -/
@[simp, grind =] lemma isSinkFree_iff (A : TurnArena V) :
    A.IsSinkFree ↔ ∀ v : V, (A.succs v).Nonempty := Iff.rfl

/-- Any turn-based arena built on the complete directed graph `⊤ : Digraph V` is sink-free. -/
lemma isSinkFree_ofDigraph_top (owner : V → ParityPlayer) :
    (ofDigraph owner (⊤ : Digraph V)).IsSinkFree := fun v ↦ ⟨v, trivial⟩

/-- Non-vacuity witness for `TurnArena.IsSinkFree` on a nontrivial vertex type. -/
lemma exists_isSinkFree : ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V), A.IsSinkFree :=
  ⟨Bool, inferInstance, ⟨fun b ↦ if b then .eve else .adam, fun b ↦ {!b}⟩,
    fun b ↦ ⟨!b, Set.mem_singleton _⟩⟩

/-- Non-tautology witness for `TurnArena.IsSinkFree` on a nontrivial vertex type. -/
lemma exists_not_isSinkFree : ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V), ¬ A.IsSinkFree :=
  ⟨Bool, inferInstance, ⟨fun _ ↦ .eve, fun _ ↦ ∅⟩, fun h ↦ by obtain ⟨_, hx⟩ := h true; exact hx⟩

/-- An infinite sequence `play : ℕ → V` is a legal infinite play in `A` if
`play (n + 1) ∈ A.succs (play n)` for all `n : ℕ`. -/
def IsPlay (A : TurnArena V) (play : ℕ → V) : Prop := ∀ n : ℕ, play (n + 1) ∈ A.succs (play n)

/-- Characterization of `TurnArena.IsPlay`. -/
@[simp, grind =] lemma isPlay_iff (A : TurnArena V) (play : ℕ → V) :
    A.IsPlay play ↔ ∀ n : ℕ, play (n + 1) ∈ A.succs (play n) := Iff.rfl

/-- Characterization of `TurnArena.IsPlay` via adjacency in `A.toDigraph`. -/
lemma isPlay_iff_toDigraph_adj (A : TurnArena V) (play : ℕ → V) :
    A.IsPlay play ↔ ∀ n : ℕ, A.toDigraph.Adj (play n) (play (n + 1)) := Iff.rfl

/-- Any tail shift `fun n ↦ play (k + n)` of a legal infinite play in `A` is again a legal play. -/
lemma IsPlay.shift {A : TurnArena V} {play : ℕ → V} (h : A.IsPlay play) (k : ℕ) :
    A.IsPlay (fun n ↦ play (k + n)) := fun n ↦ by simpa [Nat.add_assoc] using h (k + n)

/-- Non-vacuity witness for `TurnArena.IsPlay` on a nontrivial vertex type. -/
lemma exists_isPlay :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (play : ℕ → V) (_ : play 0 ≠ play 1),
      A.IsPlay play :=
  ⟨Bool, inferInstance, ⟨fun _ ↦ .eve, fun b ↦ {!b}⟩, altBoolPlay, by decide, fun _ ↦ rfl⟩

/-- Non-tautology witness for `TurnArena.IsPlay` on a nontrivial vertex type. -/
lemma exists_not_isPlay :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (play : ℕ → V), ¬ A.IsPlay play :=
  ⟨Bool, inferInstance, ⟨fun _ ↦ .eve, fun b ↦ {!b}⟩, fun _ ↦ true,
    fun h ↦ by have h0 := h 0; simp at h0⟩

/-- A finite vertex list `h : List V` is a nonempty play history in `A` if it is nonempty and every
consecutive pair lies in `A.succs`. -/
def IsPlayHistory (A : TurnArena V) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => v ∈ A.succs u ∧ A.IsPlayHistory (v :: rest)

/-- The empty list `[]` is never a play history. -/
@[simp] lemma isPlayHistory_nil (A : TurnArena V) : ¬ A.IsPlayHistory [] := id

/-- Every singleton list `[v]` is a valid play history. -/
@[simp] lemma isPlayHistory_singleton (A : TurnArena V) (v : V) : A.IsPlayHistory [v] := trivial

/-- Recursive characterization of `TurnArena.IsPlayHistory` on lists of length at least `2`. -/
@[simp, grind =] lemma isPlayHistory_cons_cons (A : TurnArena V) (u v : V) (rest : List V) :
    A.IsPlayHistory (u :: v :: rest) ↔ v ∈ A.succs u ∧ A.IsPlayHistory (v :: rest) := Iff.rfl

/-- Index-wise characterization of `TurnArena.IsPlayHistory`. -/
lemma isPlayHistory_iff (A : TurnArena V) (h : List V) :
    A.IsPlayHistory h ↔ h ≠ [] ∧ ∀ i : Fin h.length, ∀ j : Fin h.length,
      j.val = i.val + 1 → h[j] ∈ A.succs h[i] := by
  induction h with
  | nil => simp
  | cons u tl ih =>
    cases tl with
    | nil =>
      simp only [isPlayHistory_singleton, ne_eq, reduceCtorEq, not_false_eq_true,
        List.length_singleton, true_and, true_iff]
      intro i j hij; have hi := i.isLt; have hj := j.isLt; omega
    | cons v rest =>
      rw [isPlayHistory_cons_cons, ih]
      refine ⟨fun ⟨huv, _, hstep⟩ ↦ ⟨List.cons_ne_nil _ _, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩,
        fun ⟨_, hstep⟩ ↦ ⟨hstep ⟨0, by simp⟩ ⟨1, by simp⟩ rfl, List.cons_ne_nil _ _,
          fun i j hij ↦ hstep ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
            ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (by simp [hij])⟩⟩
      rcases i with _ | i
      · rcases j with _ | _ | j
        · simp at hij
        · exact huv
        · simp at hij
      · rcases j with _ | j
        · simp at hij
        · exact hstep ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩
            (by simpa using hij)

/-- Appending a valid outgoing successor of the last vertex extends a play history. -/
lemma IsPlayHistory.append_singleton {A : TurnArena V} {h : List V} {u v : V}
    (hh : A.IsPlayHistory h) (hlast : h.getLast? = some u) (hsucc : v ∈ A.succs u) :
    A.IsPlayHistory (h ++ [v]) := by
  induction h generalizing u with
  | nil => simp at hlast
  | cons x tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact hlast ▸ ⟨hsucc, trivial⟩
    | cons y rest =>
      rw [isPlayHistory_cons_cons] at hh
      simpa using And.intro hh.1 (ih hh.2 (by simpa using hlast) hsucc)

/-- Non-vacuity witness for `TurnArena.IsPlayHistory` of length at least `2` on a nontrivial vertex
type. -/
lemma exists_isPlayHistory :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (h : List V) (_ : 2 ≤ h.length),
      A.IsPlayHistory h :=
  ⟨Bool, inferInstance, ⟨fun _ ↦ .eve, fun b ↦ {!b}⟩, [true, false], by decide, by simp⟩

/-- Non-tautology witness for `TurnArena.IsPlayHistory` on a nontrivial vertex type. -/
lemma exists_not_isPlayHistory :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (h : List V), ¬ A.IsPlayHistory h :=
  ⟨Bool, inferInstance, ⟨fun _ ↦ .eve, fun b ↦ {!b}⟩, [true, true], by simp⟩

/-- Prefix `[play 0, ..., play n]` of length `n + 1` of an infinite sequence `play : ℕ → V`. -/
def playPrefix (play : ℕ → V) (n : ℕ) : List V := (List.range (n + 1)).map play

/-- Definitional unfolding of `TurnArena.playPrefix`. -/
lemma playPrefix_def (play : ℕ → V) (n : ℕ) : playPrefix play n = (List.range (n + 1)).map play :=
  rfl

/-- The `0`-th play prefix is the singleton `[play 0]`. -/
@[simp, grind =] lemma playPrefix_zero (play : ℕ → V) : playPrefix play 0 = [play 0] := rfl

/-- Step recurrence appending `play (n + 1)` to `playPrefix play n`. -/
@[simp, grind =] lemma playPrefix_succ (play : ℕ → V) (n : ℕ) :
    playPrefix play (n + 1) = playPrefix play n ++ [play (n + 1)] := by
  simp [playPrefix, List.range_succ]

/-- The length of `playPrefix play n` is `n + 1`. -/
@[simp, grind =] lemma length_playPrefix (play : ℕ → V) (n : ℕ) :
    (playPrefix play n).length = n + 1 := by simp [playPrefix]

/-- The last element of `playPrefix play n` is `some (play n)`. -/
@[simp, grind =] lemma getLast?_playPrefix (play : ℕ → V) (n : ℕ) :
    (playPrefix play n).getLast? = some (play n) := by
  cases n with | zero => rfl | succ k => simp [playPrefix_succ]

/-- Every finite prefix `playPrefix play n` of a legal infinite play is a legal play history. -/
lemma IsPlay.isPlayHistory_playPrefix {A : TurnArena V} {play : ℕ → V} (h : A.IsPlay play)
    (n : ℕ) : A.IsPlayHistory (playPrefix play n) := by
  induction n with
  | zero => simp
  | succ k ih => rw [playPrefix_succ]; exact ih.append_singleton (getLast?_playPrefix play k) (h k)

/-- A general strategy `σ` is legal for player `p` in arena `A` if at every nonempty play history
ending at a vertex `v` owned by `p`, `σ` selects an outgoing successor in `A.succs v`. -/
def IsLegalStrategy (A : TurnArena V) (p : ParityPlayer) (σ : Strategy V) : Prop :=
  ∀ (pref : List V) (v : V),
    A.IsPlayHistory (pref ++ [v]) → A.owner v = p → σ pref v ∈ A.succs v

/-- Characterization of `TurnArena.IsLegalStrategy`. -/
@[simp, grind =] lemma isLegalStrategy_iff (A : TurnArena V) (p : ParityPlayer) (σ : Strategy V) :
    A.IsLegalStrategy p σ ↔ ∀ (pref : List V) (v : V),
      A.IsPlayHistory (pref ++ [v]) → A.owner v = p → σ pref v ∈ A.succs v := Iff.rfl

/-- Non-vacuity witness for `TurnArena.IsLegalStrategy` on a nontrivial vertex type. -/
lemma exists_isLegalStrategy :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (σ : Strategy V),
      A.IsLegalStrategy .eve σ :=
  ⟨Bool, inferInstance, ⟨fun _ ↦ .eve, fun b ↦ {!b}⟩, fun _ b ↦ !b,
    fun _ _ _ _ ↦ Set.mem_singleton _⟩

/-- Non-tautology witness for `TurnArena.IsLegalStrategy` on a nontrivial vertex type. -/
lemma exists_not_isLegalStrategy :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (σ : Strategy V),
      ¬ A.IsLegalStrategy .eve σ :=
  ⟨Bool, inferInstance, ⟨fun _ ↦ .eve, fun b ↦ {!b}⟩, fun _ b ↦ b,
    fun h ↦ by have h0 := h [] true (by simp) rfl; simp at h0⟩

/-- An infinite sequence `play : ℕ → V` conforms to general strategy `σ` for player `p` in `A` if
whenever `A.owner (play n) = p`, `play (n + 1) = σ ((List.range n).map play) (play n)`. -/
def FollowsStrategy (A : TurnArena V) (p : ParityPlayer) (σ : Strategy V) (play : ℕ → V) : Prop :=
  ∀ n : ℕ, A.owner (play n) = p → play (n + 1) = σ ((List.range n).map play) (play n)

/-- Characterization of `TurnArena.FollowsStrategy`. -/
@[simp, grind =] lemma followsStrategy_iff (A : TurnArena V) (p : ParityPlayer) (σ : Strategy V)
    (play : ℕ → V) : A.FollowsStrategy p σ play ↔
      ∀ n : ℕ, A.owner (play n) = p → play (n + 1) = σ ((List.range n).map play) (play n) :=
  Iff.rfl

/-- Embedding a positional strategy `f : V → V` as a history-independent general strategy. -/
def PositionalStrategy.toStrategy (f : PositionalStrategy V) : Strategy V := fun _ v ↦ f v

/-- Definitional unfolding of `TurnArena.PositionalStrategy.toStrategy`. -/
lemma PositionalStrategy.toStrategy_def (f : PositionalStrategy V) :
    PositionalStrategy.toStrategy f = fun _ v ↦ f v := rfl

/-- Evaluation of `PositionalStrategy.toStrategy f` ignores the history prefix and returns `f v`. -/
@[simp, grind =] lemma PositionalStrategy.toStrategy_apply (f : PositionalStrategy V)
    (pref : List V) (v : V) : PositionalStrategy.toStrategy f pref v = f v := rfl

/-- A positional strategy `f : V → V` is legal for player `p` on `S ⊆ V` if `f v ∈ A.succs v` for
every `v ∈ S` with `A.owner v = p`. -/
def IsLegalPositionalStrategyOn (A : TurnArena V) (p : ParityPlayer) (S : Set V)
    (f : PositionalStrategy V) : Prop := ∀ v ∈ S, A.owner v = p → f v ∈ A.succs v

/-- Characterization of `TurnArena.IsLegalPositionalStrategyOn`. -/
@[simp, grind =] lemma isLegalPositionalStrategyOn_iff (A : TurnArena V) (p : ParityPlayer)
    (S : Set V) (f : PositionalStrategy V) :
    A.IsLegalPositionalStrategyOn p S f ↔ ∀ v ∈ S, A.owner v = p → f v ∈ A.succs v := Iff.rfl

/-- Global legality of a positional strategy `f : V → V` for player `p` across the arena. -/
def IsLegalPositionalStrategy (A : TurnArena V) (p : ParityPlayer)
    (f : PositionalStrategy V) : Prop := ∀ v : V, A.owner v = p → f v ∈ A.succs v

/-- Characterization of `TurnArena.IsLegalPositionalStrategy`. -/
@[simp, grind =] lemma isLegalPositionalStrategy_iff (A : TurnArena V) (p : ParityPlayer)
    (f : PositionalStrategy V) :
    A.IsLegalPositionalStrategy p f ↔ ∀ v : V, A.owner v = p → f v ∈ A.succs v := Iff.rfl

/-- Every globally legal positional strategy embeds as a legal general strategy. -/
lemma IsLegalPositionalStrategy.isLegalStrategy {A : TurnArena V} {p : ParityPlayer}
    {f : PositionalStrategy V} (hf : A.IsLegalPositionalStrategy p f) :
    A.IsLegalStrategy p (PositionalStrategy.toStrategy f) := fun _ v _ hv ↦ hf v hv

/-- Non-vacuity witness for `TurnArena.IsLegalPositionalStrategy` on a nontrivial vertex type. -/
lemma exists_isLegalPositionalStrategy :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (f : PositionalStrategy V),
      A.IsLegalPositionalStrategy .eve f :=
  ⟨Bool, inferInstance, ⟨fun _ ↦ .eve, fun b ↦ {!b}⟩, fun b ↦ !b, fun _ _ ↦ rfl⟩

/-- Non-tautology witness for `TurnArena.IsLegalPositionalStrategy` on a nontrivial vertex type. -/
lemma exists_not_isLegalPositionalStrategy :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (f : PositionalStrategy V),
      ¬ A.IsLegalPositionalStrategy .eve f :=
  ⟨Bool, inferInstance, ⟨fun _ ↦ .eve, fun b ↦ {!b}⟩, id,
    fun h ↦ by have h0 := h true rfl; simp at h0⟩

/-- An infinite sequence `play : ℕ → V` conforms to positional strategy `f` for player `p` in `A`
if `play (n + 1) = f (play n)` whenever `A.owner (play n) = p`. -/
def FollowsPositionalStrategy (A : TurnArena V) (p : ParityPlayer)
    (f : PositionalStrategy V) (play : ℕ → V) : Prop :=
  ∀ n : ℕ, A.owner (play n) = p → play (n + 1) = f (play n)

/-- Characterization of `TurnArena.FollowsPositionalStrategy`. -/
@[simp, grind =] lemma followsPositionalStrategy_iff (A : TurnArena V) (p : ParityPlayer)
    (f : PositionalStrategy V) (play : ℕ → V) : A.FollowsPositionalStrategy p f play ↔
      ∀ n : ℕ, A.owner (play n) = p → play (n + 1) = f (play n) := Iff.rfl

/-- Conforming to `PositionalStrategy.toStrategy f` is equivalent to conforming to `f`
positionally. -/
@[grind =] lemma followsStrategy_toStrategy_iff (A : TurnArena V) (p : ParityPlayer)
    (f : PositionalStrategy V) (play : ℕ → V) :
    A.FollowsStrategy p (PositionalStrategy.toStrategy f) play ↔
      A.FollowsPositionalStrategy p f play := Iff.rfl

/-- Conformity to a positional strategy `f` is preserved under tail shifts
`fun n ↦ play (k + n)`. -/
lemma FollowsPositionalStrategy.shift {A : TurnArena V} {p : ParityPlayer}
    {f : PositionalStrategy V} {play : ℕ → V} (h : A.FollowsPositionalStrategy p f play)
    (k : ℕ) : A.FollowsPositionalStrategy p f (fun n ↦ play (k + n)) :=
  fun n hn ↦ by simpa [Nat.add_assoc] using h (k + n) hn

/-- Joint history pair `(pref, cur)` after `n` steps from initial vertex `v₀` when Eve plays
general strategy `σ` and Adam plays general strategy `τ`. -/
def jointHistory (A : TurnArena V) (σ τ : Strategy V) (v₀ : V) : ℕ → List V × V
  | 0 => ([], v₀)
  | n + 1 =>
    let hc := A.jointHistory σ τ v₀ n
    (hc.1 ++ [hc.2], match A.owner hc.2 with | .eve => σ hc.1 hc.2 | .adam => τ hc.1 hc.2)

/-- Definitional unfolding of `TurnArena.jointHistory`. -/
lemma jointHistory_def (A : TurnArena V) (σ τ : Strategy V) (v₀ : V) (n : ℕ) :
    A.jointHistory σ τ v₀ n =
      match n with
      | 0 => ([], v₀)
      | m + 1 =>
        let hc := A.jointHistory σ τ v₀ m
        (hc.1 ++ [hc.2],
          match A.owner hc.2 with | .eve => σ hc.1 hc.2 | .adam => τ hc.1 hc.2) := by
  cases n <;> rfl

/-- At step `0`, `TurnArena.jointHistory` starts with empty prefix `[]` and vertex `v₀`. -/
@[simp, grind =] lemma jointHistory_zero (A : TurnArena V) (σ τ : Strategy V) (v₀ : V) :
    A.jointHistory σ τ v₀ 0 = ([], v₀) := rfl

/-- One-step recurrence for the history-prefix component of `TurnArena.jointHistory`. -/
@[grind =] lemma jointHistory_succ_fst (A : TurnArena V) (σ τ : Strategy V) (v₀ : V)
    (n : ℕ) : (A.jointHistory σ τ v₀ (n + 1)).1 =
      (A.jointHistory σ τ v₀ n).1 ++ [(A.jointHistory σ τ v₀ n).2] := rfl

/-- One-step update of the current vertex of `TurnArena.jointHistory` at an Eve-owned vertex. -/
@[simp, grind =] lemma jointHistory_succ_snd_of_eve (A : TurnArena V) (σ τ : Strategy V) (v₀ : V)
    (n : ℕ) (h : A.owner (A.jointHistory σ τ v₀ n).2 = .eve) :
    (A.jointHistory σ τ v₀ (n + 1)).2 =
      σ (A.jointHistory σ τ v₀ n).1 (A.jointHistory σ τ v₀ n).2 := by simp [jointHistory, h]

/-- One-step update of the current vertex of `TurnArena.jointHistory` at an Adam-owned vertex. -/
@[simp, grind =] lemma jointHistory_succ_snd_of_adam (A : TurnArena V) (σ τ : Strategy V) (v₀ : V)
    (n : ℕ) (h : A.owner (A.jointHistory σ τ v₀ n).2 = .adam) :
    (A.jointHistory σ τ v₀ (n + 1)).2 =
      τ (A.jointHistory σ τ v₀ n).1 (A.jointHistory σ τ v₀ n).2 := by simp [jointHistory, h]

/-- The infinite play generated by Eve's general strategy `σ` and Adam's general strategy `τ`
starting from `v₀`. -/
def jointPlay (A : TurnArena V) (σ τ : Strategy V) (v₀ : V) (n : ℕ) : V :=
  (A.jointHistory σ τ v₀ n).2

/-- Definitional unfolding of `TurnArena.jointPlay`. -/
lemma jointPlay_def (A : TurnArena V) (σ τ : Strategy V) (v₀ : V) :
    A.jointPlay σ τ v₀ = fun n ↦ (A.jointHistory σ τ v₀ n).2 := rfl

/-- The initial vertex of `A.jointPlay σ τ v₀` is `v₀`. -/
@[simp, grind =] lemma jointPlay_zero (A : TurnArena V) (σ τ : Strategy V) (v₀ : V) :
    A.jointPlay σ τ v₀ 0 = v₀ := rfl

/-- The history prefix `(A.jointHistory σ τ v₀ n).1` equals the first `n` vertices of
`A.jointPlay σ τ v₀`. -/
@[simp, grind =] lemma jointHistory_fst_eq_map_range (A : TurnArena V) (σ τ : Strategy V) (v₀ : V)
    (n : ℕ) : (A.jointHistory σ τ v₀ n).1 = (List.range n).map (A.jointPlay σ τ v₀) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [jointHistory_succ_fst, ih, List.range_succ, List.map_append, List.map_singleton]; rfl

/-- Next vertex of `A.jointPlay σ τ v₀` at step `n` when `A.jointPlay σ τ v₀ n` is owned by Eve. -/
@[simp, grind =] lemma jointPlay_succ_of_eve (A : TurnArena V) (σ τ : Strategy V) (v₀ : V) (n : ℕ)
    (h : A.owner (A.jointPlay σ τ v₀ n) = .eve) : A.jointPlay σ τ v₀ (n + 1) =
      σ ((List.range n).map (A.jointPlay σ τ v₀)) (A.jointPlay σ τ v₀ n) := by
  rw [jointPlay, jointHistory_succ_snd_of_eve A σ τ v₀ n h, jointHistory_fst_eq_map_range]; rfl

/-- Next vertex of `A.jointPlay σ τ v₀` at step `n` when `A.jointPlay σ τ v₀ n` is owned by Adam. -/
@[simp, grind =] lemma jointPlay_succ_of_adam (A : TurnArena V) (σ τ : Strategy V) (v₀ : V) (n : ℕ)
    (h : A.owner (A.jointPlay σ τ v₀ n) = .adam) : A.jointPlay σ τ v₀ (n + 1) =
      τ ((List.range n).map (A.jointPlay σ τ v₀)) (A.jointPlay σ τ v₀ n) := by
  rw [jointPlay, jointHistory_succ_snd_of_adam A σ τ v₀ n h, jointHistory_fst_eq_map_range]; rfl

/-- The joint play `A.jointPlay σ τ v₀` conforms to `σ` for Eve. -/
lemma followsStrategy_eve_jointPlay (A : TurnArena V) (σ τ : Strategy V) (v₀ : V) :
    A.FollowsStrategy .eve σ (A.jointPlay σ τ v₀) :=
  fun n hn ↦ A.jointPlay_succ_of_eve σ τ v₀ n hn

/-- The joint play `A.jointPlay σ τ v₀` conforms to `τ` for Adam. -/
lemma followsStrategy_adam_jointPlay (A : TurnArena V) (σ τ : Strategy V) (v₀ : V) :
    A.FollowsStrategy .adam τ (A.jointPlay σ τ v₀) :=
  fun n hn ↦ A.jointPlay_succ_of_adam σ τ v₀ n hn

/-- When `σ` is legal for Eve and `τ` is legal for Adam, `jointPlay` produces a legal infinite play
in `A`. -/
theorem isPlay_jointPlay {A : TurnArena V} {σ τ : Strategy V}
    (hσ : A.IsLegalStrategy .eve σ) (hτ : A.IsLegalStrategy .adam τ) (v₀ : V) :
    A.IsPlay (A.jointPlay σ τ v₀) := by
  have hhist : ∀ n : ℕ, A.IsPlayHistory (playPrefix (A.jointPlay σ τ v₀) n) ∧
      A.jointPlay σ τ v₀ (n + 1) ∈ A.succs (A.jointPlay σ τ v₀ n) := fun n ↦ by
    induction n with
    | zero =>
      have hv : A.IsPlayHistory ([] ++ [A.jointPlay σ τ v₀ 0]) := by simp
      refine ⟨by simp, ?_⟩
      cases hown : A.owner (A.jointPlay σ τ v₀ 0) with
      | eve => rw [jointPlay_succ_of_eve A σ τ v₀ 0 hown]; exact hσ [] _ hv hown
      | adam => rw [jointPlay_succ_of_adam A σ τ v₀ 0 hown]; exact hτ [] _ hv hown
    | succ k ih =>
      have hvalid : A.IsPlayHistory (playPrefix (A.jointPlay σ τ v₀) (k + 1)) := by
        rw [playPrefix_succ]; exact ih.1.append_singleton (getLast?_playPrefix _ k) ih.2
      have hvalid' : A.IsPlayHistory
          ((List.range (k + 1)).map (A.jointPlay σ τ v₀) ++ [A.jointPlay σ τ v₀ (k + 1)]) := by
        simpa [playPrefix, List.range_succ] using hvalid
      refine ⟨hvalid, ?_⟩
      cases hown : A.owner (A.jointPlay σ τ v₀ (k + 1)) with
      | eve => rw [jointPlay_succ_of_eve A σ τ v₀ (k + 1) hown]; exact hσ _ _ hvalid' hown
      | adam => rw [jointPlay_succ_of_adam A σ τ v₀ (k + 1) hown]; exact hτ _ _ hvalid' hown
  exact fun n ↦ (hhist n).2

/-- Uniqueness of the infinite play conforming to both Eve's strategy `σ` and Adam's strategy `τ`
from initial vertex `v₀`. -/
theorem jointPlay_unique {A : TurnArena V} {σ τ : Strategy V} {v₀ : V} {play : ℕ → V}
    (h0 : play 0 = v₀) (hσ : A.FollowsStrategy .eve σ play)
    (hτ : A.FollowsStrategy .adam τ play) :
    play = A.jointPlay σ τ v₀ := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact h0
    | succ m =>
      have hm : play m = A.jointPlay σ τ v₀ m := ih m (Nat.lt_succ_self m)
      have hpref : (List.range m).map play = (List.range m).map (A.jointPlay σ τ v₀) :=
        List.map_congr_left fun i hi ↦ ih i (Nat.lt_succ_of_lt (List.mem_range.mp hi))
      cases hown : A.owner (play m) with
      | eve => rw [hσ m hown, jointPlay_succ_of_eve A σ τ v₀ m (hm ▸ hown), hpref, hm]
      | adam => rw [hτ m hown, jointPlay_succ_of_adam A σ τ v₀ m (hm ▸ hown), hpref, hm]

/-- Classical choice positional strategy selecting an outgoing successor at every vertex with
nonempty successor set (and returning `v` at sinks). -/
noncomputable def defaultPositionalStrategy (A : TurnArena V) : PositionalStrategy V :=
  fun v ↦ by classical exact if h : (A.succs v).Nonempty then h.some else v

/-- Definitional unfolding of `TurnArena.defaultPositionalStrategy`. -/
lemma defaultPositionalStrategy_def (A : TurnArena V) :
    A.defaultPositionalStrategy =
      fun v ↦ by classical exact if h : (A.succs v).Nonempty then h.some else v := rfl

/-- At any vertex `v` with nonempty successor set, `A.defaultPositionalStrategy v ∈ A.succs v`. -/
lemma defaultPositionalStrategy_mem {A : TurnArena V} {v : V} (hv : (A.succs v).Nonempty) :
    A.defaultPositionalStrategy v ∈ A.succs v := by
  classical simp [defaultPositionalStrategy, hv, hv.some_mem]

/-- At any sink vertex (`A.succs v = ∅`), `A.defaultPositionalStrategy v = v`. -/
@[simp, grind =] lemma defaultPositionalStrategy_of_isEmpty {A : TurnArena V} {v : V}
    (hv : A.succs v = ∅) : A.defaultPositionalStrategy v = v := by
  classical simp [defaultPositionalStrategy, hv]

/-- In a sink-free arena, `A.defaultPositionalStrategy` is globally legal for every player `p`. -/
lemma IsSinkFree.isLegalPositionalStrategy_default {A : TurnArena V} (hA : A.IsSinkFree)
    (p : ParityPlayer) : A.IsLegalPositionalStrategy p A.defaultPositionalStrategy :=
  fun _ _ ↦ defaultPositionalStrategy_mem (hA _)

end TurnArena

/-- A two-player turn-based parity game over vertex type `V`, extending `TurnArena V` with a
priority (color) assignment `priority : V → ℕ`. -/
@[ext]
structure ParityGame (V : Type*) extends TurnArena V where
  /-- Priority (color) assigned to each vertex. -/
  priority : V → ℕ

/-- Underlying arena projection of `ParityGame.mk`. -/
@[simp] lemma ParityGame.mk_toTurnArena {V : Type*} (A : TurnArena V) (priority : V → ℕ) :
    (ParityGame.mk A priority).toTurnArena = A := rfl

/-- Priority-map projection of `ParityGame.mk`. -/
@[simp] lemma ParityGame.mk_priority {V : Type*} (A : TurnArena V) (priority : V → ℕ) (v : V) :
    (ParityGame.mk A priority).priority v = priority v := rfl

namespace ParityGame

variable {V : Type*}

/-- Sink-freeness of the underlying arena of a parity game. -/
abbrev IsSinkFree (G : ParityGame V) : Prop := G.toTurnArena.IsSinkFree

/-- The set of priorities occurring infinitely often along `play : ℕ → V`:
`Inf(π) = {c ∈ ℕ | ∃ᶠ n in atTop, priority (π n) = c}`. -/
def infOftenPriorities (G : ParityGame V) (play : ℕ → V) : Set ℕ :=
  {c : ℕ | ∃ᶠ n in Filter.atTop, G.priority (play n) = c}

/-- Definitional unfolding of `ParityGame.infOftenPriorities`. -/
lemma infOftenPriorities_def (G : ParityGame V) (play : ℕ → V) :
    G.infOftenPriorities play = {c : ℕ | ∃ᶠ n in Filter.atTop, G.priority (play n) = c} := rfl

/-- Membership characterization for `ParityGame.infOftenPriorities`. -/
@[simp, grind =] lemma mem_infOftenPriorities_iff (G : ParityGame V) (play : ℕ → V) (c : ℕ) :
    c ∈ G.infOftenPriorities play ↔ ∃ᶠ n in Filter.atTop, G.priority (play n) = c := Iff.rfl

/-- Every priority occurring infinitely often along `play` lies in `Set.range G.priority`. -/
lemma infOftenPriorities_subset_range (G : ParityGame V) (play : ℕ → V) :
    G.infOftenPriorities play ⊆ Set.range G.priority := fun c hc ↦ by
  rw [mem_infOftenPriorities_iff, Filter.frequently_atTop] at hc
  obtain ⟨n, _, rfl⟩ := hc 0; exact ⟨play n, rfl⟩

/-- Shift-invariance of the set of infinitely-occurring priorities along a sequence. -/
@[simp] lemma infOftenPriorities_shift (G : ParityGame V) (play : ℕ → V) (k : ℕ) :
    G.infOftenPriorities (fun n ↦ play (k + n)) = G.infOftenPriorities play := by
  ext c; simp only [mem_infOftenPriorities_iff, Filter.frequently_atTop]
  refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · obtain ⟨n, _, hn⟩ := h m; exact ⟨k + n, by omega, hn⟩
  · obtain ⟨n, _, hn⟩ := h (k + m); exact ⟨n - k, by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩

/-- When `Set.range G.priority` is finite, `G.infOftenPriorities play` is finite. -/
theorem finite_infOftenPriorities {G : ParityGame V} (hfin : (Set.range G.priority).Finite)
    (play : ℕ → V) : (G.infOftenPriorities play).Finite :=
  hfin.subset (G.infOftenPriorities_subset_range play)

/-- Pigeonhole lemma: when `Set.range G.priority` is finite, at least one priority occurs
infinitely often along any infinite sequence `play : ℕ → V`. -/
theorem nonempty_infOftenPriorities {G : ParityGame V} (hfin : (Set.range G.priority).Finite)
    (play : ℕ → V) : (G.infOftenPriorities play).Nonempty := by
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty] at hnot
  have hall : ∀ᶠ n in Filter.atTop, ∀ c ∈ Set.range G.priority, G.priority (play n) ≠ c :=
    (Filter.eventually_all_finite hfin).mpr fun c _ ↦ by
      have hc : c ∉ G.infOftenPriorities play := hnot ▸ Set.notMem_empty c
      simpa [mem_infOftenPriorities_iff, Filter.not_frequently] using hc
  obtain ⟨n, hn⟩ := hall.exists
  exact hn (G.priority (play n)) ⟨play n, rfl⟩ rfl

/-- Minimum priority occurring infinitely often along `play : ℕ → V` (defaulting to `0` when
`G.infOftenPriorities play = ∅`). -/
noncomputable def minInfPriority (G : ParityGame V) (play : ℕ → V) : ℕ :=
  sInf (G.infOftenPriorities play)

/-- Definitional unfolding of `ParityGame.minInfPriority`. -/
lemma minInfPriority_def (G : ParityGame V) (play : ℕ → V) :
    G.minInfPriority play = sInf (G.infOftenPriorities play) := rfl

/-- Shift-invariance of the minimum infinitely-occurring priority along a sequence. -/
@[simp] lemma minInfPriority_shift (G : ParityGame V) (play : ℕ → V) (k : ℕ) :
    G.minInfPriority (fun n ↦ play (k + n)) = G.minInfPriority play := by simp [minInfPriority]

/-- Under finite-range priorities, `minInfPriority` belongs to `infOftenPriorities`. -/
theorem minInfPriority_mem_infOftenPriorities {G : ParityGame V}
    (hfin : (Set.range G.priority).Finite) (play : ℕ → V) :
    G.minInfPriority play ∈ G.infOftenPriorities play :=
  Nat.sInf_mem (G.nonempty_infOftenPriorities hfin play)

/-- Every priority occurring infinitely often is at least `minInfPriority`. -/
theorem le_of_mem_infOftenPriorities {G : ParityGame V} {play : ℕ → V} {c : ℕ}
    (hc : c ∈ G.infOftenPriorities play) : G.minInfPriority play ≤ c := Nat.sInf_le hc

/-- Strictly smaller priorities than `minInfPriority` occur only finitely often, so eventually
every visited priority is at least `minInfPriority`. -/
theorem eventually_le_priority_of_minInfPriority {G : ParityGame V} {play : ℕ → V} :
    ∃ N : ℕ, ∀ n ≥ N, G.minInfPriority play ≤ G.priority (play n) := by
  induction hm : G.minInfPriority play with
  | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  | succ k =>
    have hev : ∀ c ≤ k, ∃ N : ℕ, ∀ n ≥ N, G.priority (play n) ≠ c := fun c hck ↦ by
      have h : ¬ (∃ᶠ n in Filter.atTop, G.priority (play n) = c) := fun hfreq ↦ by
        have hle := G.le_of_mem_infOftenPriorities hfreq; omega
      rw [Filter.frequently_atTop] at h; push Not at h; exact h
    choose f hf using hev
    refine ⟨(Finset.range (k + 1)).sup fun c ↦ if hc : c ≤ k then f c hc else 0, fun n hn ↦ ?_⟩
    by_contra hlt
    have hck : G.priority (play n) ≤ k := by omega
    have hmem : G.priority (play n) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hfn : f (G.priority (play n)) hck ≤ n :=
      le_trans (by simpa [hck] using
        Finset.le_sup (f := fun c ↦ if hc : c ≤ k then f c hc else 0) hmem) hn
    exact hf (G.priority (play n)) hck n hfn rfl

/-- Eve wins an infinite play `play : ℕ → V` in `G` if `G.infOftenPriorities play` is nonempty and
`G.minInfPriority play` is even. -/
def EveWinsPlay (G : ParityGame V) (play : ℕ → V) : Prop :=
  (G.infOftenPriorities play).Nonempty ∧ Even (G.minInfPriority play)

/-- Characterization of `ParityGame.EveWinsPlay`. -/
@[simp, grind =] lemma eveWinsPlay_iff (G : ParityGame V) (play : ℕ → V) :
    G.EveWinsPlay play ↔ (G.infOftenPriorities play).Nonempty ∧ Even (G.minInfPriority play) :=
  Iff.rfl

/-- Shift-invariance of Eve's parity winning condition along an infinite sequence. -/
lemma eveWinsPlay_shift_iff (G : ParityGame V) (play : ℕ → V) (k : ℕ) :
    G.EveWinsPlay (fun n ↦ play (k + n)) ↔ G.EveWinsPlay play := by simp [EveWinsPlay]

/-- First-order characterization of the min-parity winning condition: Eve wins `play` iff there
exists an even priority `c` occurring infinitely often with no smaller `d < c` in
`infOftenPriorities`. -/
theorem eveWinsPlay_iff_exists_even_infOften {G : ParityGame V} {play : ℕ → V} :
    G.EveWinsPlay play ↔
      ∃ c ∈ G.infOftenPriorities play, Even c ∧ ∀ d < c, d ∉ G.infOftenPriorities play := by
  refine ⟨fun ⟨hne, hev⟩ ↦ ⟨G.minInfPriority play, Nat.sInf_mem hne, hev, fun d hd hmem ↦
    absurd (G.le_of_mem_infOftenPriorities hmem) (not_le.mpr hd)⟩, ?_⟩
  rintro ⟨c, hc, hev, hmin⟩
  have heq : G.minInfPriority play = c := by
    apply le_antisymm (G.le_of_mem_infOftenPriorities hc)
    by_contra hlt; exact hmin _ (lt_of_not_ge hlt) (Nat.sInf_mem ⟨c, hc⟩)
  exact ⟨⟨c, hc⟩, heq ▸ hev⟩

/-- When `G.priority` has finite range, Eve wins `play` iff `G.minInfPriority play` is even. -/
theorem eveWinsPlay_of_finite_range_iff {G : ParityGame V} (hfin : (Set.range G.priority).Finite)
    (play : ℕ → V) : G.EveWinsPlay play ↔ Even (G.minInfPriority play) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨G.nonempty_infOftenPriorities hfin play, h⟩⟩

private def evenConstBoolGame : ParityGame Bool := ⟨⟨fun _ ↦ .eve, fun b ↦ {!b}⟩, fun _ ↦ 0⟩

private def oddConstBoolGame : ParityGame Bool := ⟨⟨fun _ ↦ .adam, fun b ↦ {!b}⟩, fun _ ↦ 1⟩

private lemma eveWinsPlay_evenConstBoolGame (play : ℕ → Bool) :
    evenConstBoolGame.EveWinsPlay play := by
  rw [evenConstBoolGame.eveWinsPlay_of_finite_range_iff (Set.finite_range _)]
  obtain ⟨_, heq⟩ := evenConstBoolGame.infOftenPriorities_subset_range play
    (evenConstBoolGame.minInfPriority_mem_infOftenPriorities (Set.finite_range _) play)
  exact heq ▸ Even.zero

private lemma not_eveWinsPlay_oddConstBoolGame (play : ℕ → Bool) :
    ¬ oddConstBoolGame.EveWinsPlay play := by
  rintro ⟨hne, hev⟩
  have hmem : oddConstBoolGame.minInfPriority play ∈ oddConstBoolGame.infOftenPriorities play :=
    Nat.sInf_mem hne
  obtain ⟨b, heq⟩ := oddConstBoolGame.infOftenPriorities_subset_range play hmem
  have hp : oddConstBoolGame.priority b = 1 := rfl
  rw [← heq, hp] at hev; exact absurd hev (by decide)

/-- Non-vacuity witness for `ParityGame.EveWinsPlay` on a nontrivial vertex type. -/
lemma exists_eveWinsPlay :
    ∃ (V : Type) (_ : Nontrivial V) (G : ParityGame V) (play : ℕ → V) (_ : play 0 ≠ play 1)
      (_ : G.IsPlay play), G.EveWinsPlay play :=
  ⟨Bool, inferInstance, evenConstBoolGame, TurnArena.altBoolPlay,
    by decide, fun _ ↦ rfl, eveWinsPlay_evenConstBoolGame _⟩

/-- Non-tautology witness for `ParityGame.EveWinsPlay` on a nontrivial vertex type. -/
lemma exists_not_eveWinsPlay :
    ∃ (V : Type) (_ : Nontrivial V) (G : ParityGame V) (play : ℕ → V) (_ : play 0 ≠ play 1)
      (_ : G.IsPlay play), ¬ G.EveWinsPlay play :=
  ⟨Bool, inferInstance, oddConstBoolGame, TurnArena.altBoolPlay,
    by decide, fun _ ↦ rfl, not_eveWinsPlay_oddConstBoolGame _⟩

/-- Player-indexed play winning predicate: Eve wins when `G.EveWinsPlay play` holds, and Adam wins
when `¬ G.EveWinsPlay play` holds. -/
def PlayerWinsPlay (G : ParityGame V) : ParityPlayer → (ℕ → V) → Prop
  | .eve, play => G.EveWinsPlay play
  | .adam, play => ¬ G.EveWinsPlay play

/-- Disjunctive characterization of `ParityGame.PlayerWinsPlay`. -/
@[grind =] lemma playerWinsPlay_iff (G : ParityGame V) (p : ParityPlayer) (play : ℕ → V) :
    G.PlayerWinsPlay p play ↔
      (p = .eve ∧ G.EveWinsPlay play) ∨ (p = .adam ∧ ¬ G.EveWinsPlay play) := by
  cases p <;> simp [PlayerWinsPlay]

/-- `G.PlayerWinsPlay .eve play` holds iff `G.EveWinsPlay play`. -/
@[simp, grind =] lemma playerWinsPlay_eve_iff (G : ParityGame V) (play : ℕ → V) :
    G.PlayerWinsPlay .eve play ↔ G.EveWinsPlay play := Iff.rfl

/-- `G.PlayerWinsPlay .adam play` holds iff `¬ G.EveWinsPlay play`. -/
@[simp, grind =] lemma playerWinsPlay_adam_iff (G : ParityGame V) (play : ℕ → V) :
    G.PlayerWinsPlay .adam play ↔ ¬ G.EveWinsPlay play := Iff.rfl

/-- The opponent `p.opp` wins `play` iff `p` does not win `play`. -/
@[simp, grind =] lemma playerWinsPlay_opp_iff (G : ParityGame V) (p : ParityPlayer)
    (play : ℕ → V) : G.PlayerWinsPlay p.opp play ↔ ¬ G.PlayerWinsPlay p play := by
  cases p <;> simp

/-- Shift-invariance of player `p`'s parity winning condition along an infinite sequence. -/
lemma playerWinsPlay_shift_iff (G : ParityGame V) (p : ParityPlayer) (play : ℕ → V) (k : ℕ) :
    G.PlayerWinsPlay p (fun n ↦ play (k + n)) ↔ G.PlayerWinsPlay p play := by cases p <;> simp

/-- Under finite-range priorities, player `p` wins `play` iff `p` prefers the parity of
`G.minInfPriority play`. -/
lemma playerWinsPlay_iff_prefersParity {G : ParityGame V} (hfin : (Set.range G.priority).Finite)
    (p : ParityPlayer) (play : ℕ → V) :
    G.PlayerWinsPlay p play ↔ p.PrefersParity (G.minInfPriority play) := by
  cases p
  · exact G.eveWinsPlay_of_finite_range_iff hfin play
  · rw [playerWinsPlay_adam_iff, ParityPlayer.prefersParity_adam_iff,
      G.eveWinsPlay_of_finite_range_iff hfin play, Nat.not_even_iff_odd]

/-- A general strategy `σ` is winning for player `p` from `v₀` in `G` if `σ` is legal for `p` and
every legal infinite play from `v₀` conforming to `σ` is won by `p`. -/
def IsWinningStrategyFrom (G : ParityGame V) (p : ParityPlayer) (σ : TurnArena.Strategy V)
    (v₀ : V) : Prop :=
  G.IsLegalStrategy p σ ∧
    ∀ play : ℕ → V, play 0 = v₀ → G.IsPlay play → G.FollowsStrategy p σ play →
      G.PlayerWinsPlay p play

/-- Characterization of `ParityGame.IsWinningStrategyFrom`. -/
@[simp, grind =] lemma isWinningStrategyFrom_iff (G : ParityGame V) (p : ParityPlayer)
    (σ : TurnArena.Strategy V) (v₀ : V) :
    G.IsWinningStrategyFrom p σ v₀ ↔ G.IsLegalStrategy p σ ∧
      ∀ play : ℕ → V, play 0 = v₀ → G.IsPlay play → G.FollowsStrategy p σ play →
        G.PlayerWinsPlay p play := Iff.rfl

/-- Non-vacuity witness for `ParityGame.IsWinningStrategyFrom` on a nontrivial vertex type. -/
lemma exists_isWinningStrategyFrom :
    ∃ (V : Type) (_ : Nontrivial V) (G : ParityGame V) (σ : TurnArena.Strategy V) (v₀ : V),
      G.IsWinningStrategyFrom .eve σ v₀ :=
  ⟨Bool, inferInstance, evenConstBoolGame, fun _ b ↦ !b, true,
    fun _ _ _ _ ↦ rfl, fun play _ _ _ ↦ eveWinsPlay_evenConstBoolGame play⟩

/-- Non-tautology witness for `ParityGame.IsWinningStrategyFrom` on a nontrivial vertex type. -/
lemma exists_not_isWinningStrategyFrom :
    ∃ (V : Type) (_ : Nontrivial V) (G : ParityGame V) (σ : TurnArena.Strategy V) (v₀ : V),
      ¬ G.IsWinningStrategyFrom .eve σ v₀ :=
  ⟨Bool, inferInstance, oddConstBoolGame, fun _ b ↦ !b, true, fun h ↦
    not_eveWinsPlay_oddConstBoolGame TurnArena.altBoolPlay
      (h.2 TurnArena.altBoolPlay rfl (fun _ ↦ rfl) fun _ hn ↦ by cases hn)⟩

/-- A positional strategy `f : V → V` is winning for player `p` from `v₀` if `f` is globally legal
for `p` and every legal infinite play from `v₀` conforming to `f` is won by `p`. -/
def IsWinningPositionalStrategyFrom (G : ParityGame V) (p : ParityPlayer)
    (f : TurnArena.PositionalStrategy V) (v₀ : V) : Prop :=
  G.IsLegalPositionalStrategy p f ∧
    ∀ play : ℕ → V, play 0 = v₀ → G.IsPlay play → G.FollowsPositionalStrategy p f play →
      G.PlayerWinsPlay p play

/-- Characterization of `ParityGame.IsWinningPositionalStrategyFrom`. -/
@[simp, grind =] lemma isWinningPositionalStrategyFrom_iff (G : ParityGame V) (p : ParityPlayer)
    (f : TurnArena.PositionalStrategy V) (v₀ : V) :
    G.IsWinningPositionalStrategyFrom p f v₀ ↔ G.IsLegalPositionalStrategy p f ∧
      ∀ play : ℕ → V, play 0 = v₀ → G.IsPlay play → G.FollowsPositionalStrategy p f play →
        G.PlayerWinsPlay p play := Iff.rfl

/-- Every winning positional strategy embeds as a winning general strategy. -/
lemma IsWinningPositionalStrategyFrom.isWinningStrategyFrom {G : ParityGame V}
    {p : ParityPlayer} {f : TurnArena.PositionalStrategy V} {v₀ : V}
    (hf : G.IsWinningPositionalStrategyFrom p f v₀) :
    G.IsWinningStrategyFrom p (TurnArena.PositionalStrategy.toStrategy f) v₀ :=
  ⟨hf.1.isLegalStrategy, fun play h0 hp hfol ↦ hf.2 play h0 hp hfol⟩

/-- Player `p` wins `G` from `v₀` if there exists a general winning strategy for `p` from `v₀`. -/
def PlayerWinsFrom (G : ParityGame V) (p : ParityPlayer) (v₀ : V) : Prop :=
  ∃ σ : TurnArena.Strategy V, G.IsWinningStrategyFrom p σ v₀

/-- Characterization of `ParityGame.PlayerWinsFrom`. -/
@[simp, grind =] lemma playerWinsFrom_iff (G : ParityGame V) (p : ParityPlayer) (v₀ : V) :
    G.PlayerWinsFrom p v₀ ↔ ∃ σ : TurnArena.Strategy V, G.IsWinningStrategyFrom p σ v₀ := Iff.rfl

/-- Player `p` wins `G` positionally from `v₀` if there exists a positional winning strategy for
`p` from `v₀`. -/
def PlayerWinsPositionallyFrom (G : ParityGame V) (p : ParityPlayer) (v₀ : V) : Prop :=
  ∃ f : TurnArena.PositionalStrategy V, G.IsWinningPositionalStrategyFrom p f v₀

/-- Characterization of `ParityGame.PlayerWinsPositionallyFrom`. -/
@[simp, grind =] lemma playerWinsPositionallyFrom_iff (G : ParityGame V) (p : ParityPlayer)
    (v₀ : V) : G.PlayerWinsPositionallyFrom p v₀ ↔
      ∃ f : TurnArena.PositionalStrategy V, G.IsWinningPositionalStrategyFrom p f v₀ := Iff.rfl

/-- Winning positionally from `v₀` implies winning via a general strategy from `v₀`. -/
lemma PlayerWinsPositionallyFrom.playerWinsFrom {G : ParityGame V} {p : ParityPlayer} {v₀ : V}
    (h : G.PlayerWinsPositionallyFrom p v₀) : G.PlayerWinsFrom p v₀ := by
  obtain ⟨f, hf⟩ := h; exact ⟨TurnArena.PositionalStrategy.toStrategy f, hf.isWinningStrategyFrom⟩

/-- Eve wins `G` from initial vertex `v₀` via a general strategy. -/
def EveWinsFrom (G : ParityGame V) (v₀ : V) : Prop := G.PlayerWinsFrom .eve v₀

/-- Characterization of `ParityGame.EveWinsFrom`. -/
@[simp, grind =] lemma eveWinsFrom_iff (G : ParityGame V) (v₀ : V) :
    G.EveWinsFrom v₀ ↔ ∃ σ : TurnArena.Strategy V, G.IsWinningStrategyFrom .eve σ v₀ := Iff.rfl

/-- Non-vacuity witness for `ParityGame.EveWinsFrom` on a nontrivial vertex type. -/
lemma exists_eveWinsFrom :
    ∃ (V : Type) (_ : Nontrivial V) (G : ParityGame V) (v₀ : V), G.EveWinsFrom v₀ := by
  obtain ⟨V, hV, G, σ, v₀, hσ⟩ := exists_isWinningStrategyFrom; exact ⟨V, hV, G, v₀, σ, hσ⟩

/-- Non-tautology witness for `ParityGame.EveWinsFrom` on a nontrivial vertex type. -/
lemma exists_not_eveWinsFrom :
    ∃ (V : Type) (_ : Nontrivial V) (G : ParityGame V) (v₀ : V), ¬ G.EveWinsFrom v₀ :=
  ⟨Bool, inferInstance, oddConstBoolGame, true, fun ⟨_, hσ⟩ ↦
    not_eveWinsPlay_oddConstBoolGame TurnArena.altBoolPlay
      (hσ.2 TurnArena.altBoolPlay rfl (fun _ ↦ rfl) fun _ hn ↦ by cases hn)⟩

/-- Adam wins `G` from initial vertex `v₀` via a general strategy. -/
def AdamWinsFrom (G : ParityGame V) (v₀ : V) : Prop := G.PlayerWinsFrom .adam v₀

/-- Characterization of `ParityGame.AdamWinsFrom`. -/
@[simp, grind =] lemma adamWinsFrom_iff (G : ParityGame V) (v₀ : V) :
    G.AdamWinsFrom v₀ ↔ ∃ τ : TurnArena.Strategy V, G.IsWinningStrategyFrom .adam τ v₀ := Iff.rfl

/-- Non-vacuity witness for `ParityGame.AdamWinsFrom` on a nontrivial vertex type. -/
lemma exists_adamWinsFrom :
    ∃ (V : Type) (_ : Nontrivial V) (G : ParityGame V) (v₀ : V), G.AdamWinsFrom v₀ :=
  ⟨Bool, inferInstance, oddConstBoolGame, true, fun _ b ↦ !b,
    fun _ _ _ _ ↦ rfl, fun play _ _ _ ↦ not_eveWinsPlay_oddConstBoolGame play⟩

/-- Non-tautology witness for `ParityGame.AdamWinsFrom` on a nontrivial vertex type. -/
lemma exists_not_adamWinsFrom :
    ∃ (V : Type) (_ : Nontrivial V) (G : ParityGame V) (v₀ : V), ¬ G.AdamWinsFrom v₀ :=
  ⟨Bool, inferInstance, evenConstBoolGame, true, fun ⟨_, hτ⟩ ↦
    hτ.2 TurnArena.altBoolPlay rfl (fun _ ↦ rfl) (fun _ hn ↦ by cases hn)
      (eveWinsPlay_evenConstBoolGame TurnArena.altBoolPlay)⟩

/-- Eve wins `G` positionally from initial vertex `v₀`. -/
def EveWinsPositionallyFrom (G : ParityGame V) (v₀ : V) : Prop :=
  G.PlayerWinsPositionallyFrom .eve v₀

/-- Characterization of `ParityGame.EveWinsPositionallyFrom`. -/
@[simp, grind =] lemma eveWinsPositionallyFrom_iff (G : ParityGame V) (v₀ : V) :
    G.EveWinsPositionallyFrom v₀ ↔
      ∃ f : TurnArena.PositionalStrategy V, G.IsWinningPositionalStrategyFrom .eve f v₀ := Iff.rfl

/-- If Eve wins `G` positionally from `v₀`, then Eve wins `G` via a general strategy from `v₀`. -/
lemma EveWinsPositionallyFrom.eveWinsFrom {G : ParityGame V} {v₀ : V}
    (h : G.EveWinsPositionallyFrom v₀) : G.EveWinsFrom v₀ := h.playerWinsFrom

/-- Adam wins `G` positionally from initial vertex `v₀`. -/
def AdamWinsPositionallyFrom (G : ParityGame V) (v₀ : V) : Prop :=
  G.PlayerWinsPositionallyFrom .adam v₀

/-- Characterization of `ParityGame.AdamWinsPositionallyFrom`. -/
@[simp, grind =] lemma adamWinsPositionallyFrom_iff (G : ParityGame V) (v₀ : V) :
    G.AdamWinsPositionallyFrom v₀ ↔
      ∃ g : TurnArena.PositionalStrategy V, G.IsWinningPositionalStrategyFrom .adam g v₀ := Iff.rfl

/-- If Adam wins `G` positionally from `v₀`, then Adam wins `G` via a general strategy from `v₀`. -/
lemma AdamWinsPositionallyFrom.adamWinsFrom {G : ParityGame V} {v₀ : V}
    (h : G.AdamWinsPositionallyFrom v₀) : G.AdamWinsFrom v₀ := h.playerWinsFrom

/-- Mutual exclusivity of winning strategies: player `p` and `p.opp` cannot both win from `v₀`. -/
theorem not_playerWinsFrom_and_opp (G : ParityGame V) (p : ParityPlayer) (v₀ : V) :
    ¬ (G.PlayerWinsFrom p v₀ ∧ G.PlayerWinsFrom p.opp v₀) := by
  cases p
  · rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩
    have hplay := G.toTurnArena.isPlay_jointPlay hσ.1 hτ.1 v₀
    exact hτ.2 _ rfl hplay (G.toTurnArena.followsStrategy_adam_jointPlay σ τ v₀)
      (hσ.2 _ rfl hplay (G.toTurnArena.followsStrategy_eve_jointPlay σ τ v₀))
  · rintro ⟨⟨τ, hτ⟩, ⟨σ, hσ⟩⟩
    have hplay := G.toTurnArena.isPlay_jointPlay hσ.1 hτ.1 v₀
    exact hτ.2 _ rfl hplay (G.toTurnArena.followsStrategy_adam_jointPlay σ τ v₀)
      (hσ.2 _ rfl hplay (G.toTurnArena.followsStrategy_eve_jointPlay σ τ v₀))

/-- Eve and Adam cannot both have winning strategies from the same vertex `v₀`. -/
theorem not_eveWinsFrom_and_adamWinsFrom (G : ParityGame V) (v₀ : V) :
    ¬ (G.EveWinsFrom v₀ ∧ G.AdamWinsFrom v₀) := G.not_playerWinsFrom_and_opp .eve v₀

/-- Uniform positional determinacy of a parity game `G`: there exist global positional strategies
`f` for Eve and `g` for Adam such that at every vertex `v : V`, either `f` wins for Eve from `v`
or `g` wins for Adam from `v`. -/
def IsPositionallyDetermined (G : ParityGame V) : Prop :=
  ∃ (f g : TurnArena.PositionalStrategy V),
    G.IsLegalPositionalStrategy .eve f ∧ G.IsLegalPositionalStrategy .adam g ∧
    ∀ v : V, G.IsWinningPositionalStrategyFrom .eve f v ∨
      G.IsWinningPositionalStrategyFrom .adam g v

/-- Characterization of `ParityGame.IsPositionallyDetermined`. -/
@[simp, grind =] lemma isPositionallyDetermined_iff (G : ParityGame V) :
    G.IsPositionallyDetermined ↔ ∃ (f g : TurnArena.PositionalStrategy V),
      G.IsLegalPositionalStrategy .eve f ∧ G.IsLegalPositionalStrategy .adam g ∧
      ∀ v : V, G.IsWinningPositionalStrategyFrom .eve f v ∨
        G.IsWinningPositionalStrategyFrom .adam g v := Iff.rfl

/-- In a uniformly positionally determined parity game, Eve wins from `v` via a general strategy
iff Eve wins from `v` via a positional strategy. -/
theorem IsPositionallyDetermined.eveWinsFrom_iff_eveWinsPositionallyFrom {G : ParityGame V}
    (hdet : G.IsPositionallyDetermined) (v : V) :
    G.EveWinsFrom v ↔ G.EveWinsPositionallyFrom v := by
  refine ⟨fun he ↦ ?_, EveWinsPositionallyFrom.eveWinsFrom⟩
  obtain ⟨f, _, _, _, hfg⟩ := hdet
  rcases hfg v with hfv | hgv
  · exact ⟨f, hfv⟩
  · exact False.elim (G.not_eveWinsFrom_and_adamWinsFrom v ⟨he, ⟨_, hgv.isWinningStrategyFrom⟩⟩)

/-- In a uniformly positionally determined parity game, Eve wins from `v` iff Adam does not win
from `v`. -/
theorem IsPositionallyDetermined.eveWinsFrom_iff_not_adamWinsFrom {G : ParityGame V}
    (hdet : G.IsPositionallyDetermined) (v : V) :
    G.EveWinsFrom v ↔ ¬ G.AdamWinsFrom v := by
  refine ⟨fun he ha ↦ G.not_eveWinsFrom_and_adamWinsFrom v ⟨he, ha⟩, fun hna ↦ ?_⟩
  obtain ⟨_, _, _, _, hfg⟩ := hdet
  rcases hfg v with hfv | hgv
  · exact ⟨_, hfv.isWinningStrategyFrom⟩
  · exact False.elim (hna ⟨_, hgv.isWinningStrategyFrom⟩)

/-- Non-vacuity witness for `ParityGame.IsPositionallyDetermined` on a sink-free nontrivial game. -/
lemma exists_isPositionallyDetermined :
    ∃ (V : Type) (_ : Nontrivial V) (G : ParityGame V) (_ : G.IsSinkFree),
      G.IsPositionallyDetermined :=
  ⟨Bool, inferInstance, evenConstBoolGame, fun b ↦ ⟨!b, rfl⟩, fun b ↦ !b, fun b ↦ !b,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ ↦ Or.inl ⟨fun _ _ ↦ rfl, fun play _ _ _ ↦ eveWinsPlay_evenConstBoolGame play⟩⟩

/-- Non-tautology witness for `ParityGame.IsPositionallyDetermined` on a nontrivial vertex type. -/
lemma exists_not_isPositionallyDetermined :
    ∃ (V : Type) (_ : Nontrivial V) (G : ParityGame V), ¬ G.IsPositionallyDetermined :=
  ⟨Bool, inferInstance, ⟨⟨fun _ ↦ .eve, fun _ ↦ ∅⟩, fun _ ↦ 0⟩,
    fun ⟨_, _, hf, _, _⟩ ↦ hf true rfl⟩

/-- The dual (complement) parity game swapping player ownership (`owner v ↦ (owner v).opp`) and
incrementing all priorities by `1` (`priority v ↦ priority v + 1`). -/
def complement (G : ParityGame V) : ParityGame V where
  owner v := (G.owner v).opp
  succs := G.succs
  priority v := G.priority v + 1

/-- Definitional unfolding of `ParityGame.complement`. -/
lemma complement_def (G : ParityGame V) :
    G.complement = ⟨⟨fun v ↦ (G.owner v).opp, G.succs⟩, fun v ↦ G.priority v + 1⟩ := rfl

/-- Vertex ownership in `G.complement` flips `G.owner v` to `(G.owner v).opp`. -/
@[simp, grind =] lemma complement_owner (G : ParityGame V) (v : V) :
    G.complement.owner v = (G.owner v).opp := rfl

/-- Outgoing successor sets in `G.complement` coincide with those of `G`. -/
@[simp, grind =] lemma complement_succs (G : ParityGame V) (v : V) :
    G.complement.succs v = G.succs v := rfl

/-- Vertex priorities in `G.complement` are shifted by `+ 1`. -/
@[simp, grind =] lemma complement_priority (G : ParityGame V) (v : V) :
    G.complement.priority v = G.priority v + 1 := rfl

/-- The complement parity game `G.complement` has the exact same legal infinite plays as `G`. -/
@[grind =] lemma isPlay_complement_iff (G : ParityGame V) (play : ℕ → V) :
    G.complement.IsPlay play ↔ G.IsPlay play := Iff.rfl

/-- Priority `c + 1` occurs infinitely often in `G.complement` iff `c` occurs infinitely often in
`G`. -/
@[grind =] lemma mem_infOftenPriorities_complement_add_one_iff (G : ParityGame V) (play : ℕ → V)
    (c : ℕ) : c + 1 ∈ G.complement.infOftenPriorities play ↔ c ∈ G.infOftenPriorities play := by
  simp [infOftenPriorities]

/-- Priority `0` never occurs infinitely often in `G.complement`. -/
lemma zero_notMem_infOftenPriorities_complement (G : ParityGame V) (play : ℕ → V) :
    0 ∉ G.complement.infOftenPriorities play := by
  rw [mem_infOftenPriorities_iff, Filter.frequently_atTop]
  push Not
  exact ⟨0, fun _ _ ↦ Nat.succ_ne_zero _⟩

/-- Under finite-range priorities, shifting priorities by `+ 1` shifts `minInfPriority` by `+ 1`. -/
theorem minInfPriority_complement {G : ParityGame V} (hfin : (Set.range G.priority).Finite)
    (play : ℕ → V) :
    G.complement.minInfPriority play = G.minInfPriority play + 1 := by
  have hfin' : (Set.range G.complement.priority).Finite := by
    have heq : Set.range G.complement.priority = (· + 1) '' Set.range G.priority := by
      ext x; simp [complement]
    exact heq ▸ hfin.image _
  apply le_antisymm
  · exact G.complement.le_of_mem_infOftenPriorities
      ((G.mem_infOftenPriorities_complement_add_one_iff play _).mpr
        (G.minInfPriority_mem_infOftenPriorities hfin play))
  · have hmem := G.complement.minInfPriority_mem_infOftenPriorities hfin' play
    rcases hm : G.complement.minInfPriority play with _ | k
    · exact False.elim (G.zero_notMem_infOftenPriorities_complement play (hm ▸ hmem))
    · rw [hm] at hmem
      exact Nat.succ_le_succ (G.le_of_mem_infOftenPriorities
        ((G.mem_infOftenPriorities_complement_add_one_iff play k).mp hmem))

/-- On finite-range priority maps, Eve wins a play in `G.complement` iff Adam wins that play in `G`
(`¬ G.EveWinsPlay play`). -/
theorem eveWinsPlay_complement_iff {G : ParityGame V} (hfin : (Set.range G.priority).Finite)
    (play : ℕ → V) :
    G.complement.EveWinsPlay play ↔ ¬ G.EveWinsPlay play := by
  have hfin' : (Set.range G.complement.priority).Finite := by
    have heq : Set.range G.complement.priority = (· + 1) '' Set.range G.priority := by
      ext x; simp [complement]
    exact heq ▸ hfin.image _
  rw [G.complement.eveWinsPlay_of_finite_range_iff hfin',
    G.eveWinsPlay_of_finite_range_iff hfin, G.minInfPriority_complement hfin, Nat.even_add_one]

end ParityGame
