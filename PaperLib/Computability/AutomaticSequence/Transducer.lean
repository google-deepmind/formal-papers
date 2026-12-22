/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.ZMod.Defs
public import PaperLib.Computability.Automata.Substitution

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Deterministic 1-Uniform Finite-State Transducers

This module develops deterministic `1`-uniform transducers
(`PaperLib.Computability.UniformTransducer`) with state alphabet `V`, input alphabet `Δ`, and
output alphabet `Γ`, where each transition updates a state via `step : V → Δ → V` and emits a
single output symbol via `output : V → Δ → Γ`.

On top of the core finite-state structure, we provide:
- State evaluation (`evalFrom`, `eval`), the right-action monoid action on states
  (`wordAction`), finite-word transduction (`transduceListFrom`, `transduceList`), and
  infinite-sequence transduction (`stateAt`, `transduce`).
- Functorial transformations: output mapping (`mapOutput`), input alphabet pullbacks (`comap`),
  state relabelings (`reindex`), identity (`id`), and sequential transducer composition
  (`comp`).
- Standard prefix-scan transducers (`prefixScan`, `runningSum`, `runningProd`, `runningSumMod`,
  `runningProdMod`, `delay`) for running sums, products, modular running aggregates, and
  one-step delays.
- Eventual-periodicity preservation (`isEventuallyPeriodicSeq_transduce`) for transducers with
  finitely many states, yielding automaticity closure for eventually periodic inputs
  (`isAutomatic_transduce_of_eventuallyPeriodic`).

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.UniformTransducer`: `1`-uniform deterministic transducer structure.
- `PaperLib.Computability.UniformTransducer.evalFrom`,
  `PaperLib.Computability.UniformTransducer.eval`,
  `PaperLib.Computability.UniformTransducer.wordAction`: state transitions and word actions on
  states.
- `PaperLib.Computability.UniformTransducer.transduceListFrom`,
  `PaperLib.Computability.UniformTransducer.transduceList`: transduction of finite lists.
- `PaperLib.Computability.UniformTransducer.stateAt`,
  `PaperLib.Computability.UniformTransducer.transduce`: transduction of infinite sequences `ℕ → Δ`.
- `PaperLib.Computability.UniformTransducer.mapOutput`,
  `PaperLib.Computability.UniformTransducer.comap`,
  `PaperLib.Computability.UniformTransducer.reindex`,
  `PaperLib.Computability.UniformTransducer.id`,
  `PaperLib.Computability.UniformTransducer.comp`: algebraic combinators on transducers.
- `PaperLib.Computability.UniformTransducer.prefixScan`,
  `PaperLib.Computability.UniformTransducer.runningSum`,
  `PaperLib.Computability.UniformTransducer.runningProd`,
  `PaperLib.Computability.UniformTransducer.runningSumMod`,
  `PaperLib.Computability.UniformTransducer.runningProdMod`,
  `PaperLib.Computability.UniformTransducer.delay`: prefix-scan and delay transducers.

## Main results

- `PaperLib.Computability.UniformTransducer.evalFrom_append`,
  `PaperLib.Computability.UniformTransducer.wordAction_append`,
  `PaperLib.Computability.UniformTransducer.length_transduceList`,
  `PaperLib.Computability.UniformTransducer.transduceList_append`,
  `PaperLib.Computability.UniformTransducer.getElem_transduceList`,
  `PaperLib.Computability.UniformTransducer.stateAt_eq_eval_map_range`,
  `PaperLib.Computability.UniformTransducer.transduce_eq_output_eval`,
  `PaperLib.Computability.UniformTransducer.transduce_eq_transduceList_getElem`: concatenation,
  monoid-action, and finite-prefix coherence laws.
- `PaperLib.Computability.UniformTransducer.transduce_comp`,
  `PaperLib.Computability.UniformTransducer.transduce_runningSum_eq_list_sum`,
  `PaperLib.Computability.UniformTransducer.transduce_runningSum`,
  `PaperLib.Computability.UniformTransducer.transduce_runningProd_eq_list_prod`,
  `PaperLib.Computability.UniformTransducer.transduce_runningProd`,
  `PaperLib.Computability.UniformTransducer.transduce_runningSumMod`,
  `PaperLib.Computability.UniformTransducer.transduce_runningProdMod`,
  `PaperLib.Computability.UniformTransducer.transduce_delay_zero`,
  `PaperLib.Computability.UniformTransducer.transduce_delay_succ`: functoriality of composition
  and closed-form prefix-scan and delay evaluation laws.
- `PaperLib.Computability.UniformTransducer.isEventuallyPeriodicSeq_transduce`,
  `PaperLib.Computability.UniformTransducer.isAutomatic_transduce_of_eventuallyPeriodic`,
  `PaperLib.Computability.UniformTransducer.exists_periodic_transduce`,
  `PaperLib.Computability.UniformTransducer.exists_not_eventuallyPeriodicSeq_runningSumMod`:
  eventual-periodicity and automaticity closure for finite-state transducers, with periodic and
  non-periodic witnesses.

## References

- J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003, ISBN 978-0-521-82332-6, `doi:10.1017/cbo9780511546563`.
- S. Eilenberg, *Automata, Languages, and Machines, Vol. A*, Academic Press, 1974,
  ISBN 0-12-234001-9.
- J. Sakarovitch, *Elements of Automata Theory*, Cambridge University Press, 2009,
  ISBN 978-0-521-84425-3, `doi:10.1017/cbo9781139195218`.
* Jeffrey Shallit, Anatoly Zavyalov, *Transduction of Automatic Sequences and Applications*,
  arXiv:2303.15203 (2023) (source licensed under CC BY 4.0).

## Tags

automatic sequence, uniform transducer, Mealy machine, prefix scan, eventually periodic sequence
-/

public section

universe u v w x y z

namespace PaperLib.Computability

/-- A deterministic `1`-uniform transducer (Mealy machine) with state type `V`, input alphabet
`Δ`, and output alphabet `Γ`. Finiteness of `V`, `Δ`, or `Γ` is imposed as a separate hypothesis
where needed. -/
@[ext]
structure UniformTransducer (V : Type u) (Δ : Type v) (Γ : Type w) where
  /-- State transition function on a state and an input symbol. -/
  step : V → Δ → V
  /-- Initial state of the transducer. -/
  start : V
  /-- Output symbol emitted during a transition from a state on an input symbol. -/
  output : V → Δ → Γ

namespace UniformTransducer

section Evaluation

variable {V : Type u} {Δ : Type v} {Γ : Type w} (T : UniformTransducer V Δ Γ)

/-- State reached by running `T` from state `v` on finite input word `w`. -/
@[expose] def evalFrom (v : V) (w : List Δ) : V :=
  w.foldl T.step v

/-- Definitional unfolding of `UniformTransducer.evalFrom`. -/
theorem evalFrom_def (v : V) (w : List Δ) : T.evalFrom v w = w.foldl T.step v :=
  rfl

/-- State reached by running `T` from its initial state `T.start` on finite input word `w`. -/
@[expose] def eval (w : List Δ) : V :=
  T.evalFrom T.start w

/-- Definitional unfolding of `UniformTransducer.eval`. -/
theorem eval_def (w : List Δ) : T.eval w = T.evalFrom T.start w :=
  rfl

/-- Evaluating from state `v` on the empty word returns `v`. -/
@[simp, grind =]
theorem evalFrom_nil (v : V) : T.evalFrom v [] = v :=
  rfl

/-- Evaluating from state `v` on `a :: w` transitions on `a` then continues on `w`. -/
@[simp, grind =]
theorem evalFrom_cons (v : V) (a : Δ) (w : List Δ) :
    T.evalFrom v (a :: w) = T.evalFrom (T.step v a) w :=
  rfl

/-- Evaluating from state `v` on a singleton `[a]` returns `T.step v a`. -/
@[simp, grind =]
theorem evalFrom_singleton (v : V) (a : Δ) : T.evalFrom v [a] = T.step v a :=
  rfl

/-- Evaluating from state `v` on a concatenation `u ++ w` factors through `evalFrom v u`. -/
@[simp, grind =]
theorem evalFrom_append (v : V) (u w : List Δ) :
    T.evalFrom v (u ++ w) = T.evalFrom (T.evalFrom v u) w :=
  List.foldl_append

/-- Evaluating from `v` on `u ++ [a]` applies `T.step` after `u`. -/
theorem evalFrom_append_singleton (v : V) (u : List Δ) (a : Δ) :
    T.evalFrom v (u ++ [a]) = T.step (T.evalFrom v u) a := by
  simp

/-- Evaluating from `T.start` on the empty word returns `T.start`. -/
@[simp, grind =]
theorem eval_nil : T.eval [] = T.start :=
  rfl

/-- Evaluating from `T.start` on `a :: w` transitions from `T.start` on `a` first. -/
@[simp, grind =]
theorem eval_cons (a : Δ) (w : List Δ) :
    T.eval (a :: w) = T.evalFrom (T.step T.start a) w :=
  rfl

/-- Evaluating from `T.start` on `[a]` returns `T.step T.start a`. -/
theorem eval_singleton (a : Δ) : T.eval [a] = T.step T.start a :=
  rfl

/-- Evaluating from `T.start` on `u ++ w` continues from `T.eval u`. -/
@[simp, grind =]
theorem eval_append (u w : List Δ) : T.eval (u ++ w) = T.evalFrom (T.eval u) w :=
  T.evalFrom_append T.start u w

/-- Evaluating from `T.start` on `u ++ [a]` steps from `T.eval u`. -/
theorem eval_append_singleton (u : List Δ) (a : Δ) :
    T.eval (u ++ [a]) = T.step (T.eval u) a := by
  simp

/-- Endomap on states induced by feeding a finite word `w : List Δ` into `T`. -/
@[expose] def wordAction (w : List Δ) (v : V) : V :=
  T.evalFrom v w

/-- Definitional unfolding of `UniformTransducer.wordAction`. -/
theorem wordAction_def (w : List Δ) : T.wordAction w = fun v ↦ T.evalFrom v w :=
  rfl

/-- Pointwise evaluation of `UniformTransducer.wordAction`. -/
theorem wordAction_apply (w : List Δ) (v : V) : T.wordAction w v = T.evalFrom v w :=
  rfl

/-- The empty word acts as the identity on states. -/
@[simp, grind =]
theorem wordAction_nil : T.wordAction [] = _root_.id :=
  rfl

/-- A singleton word `[a]` acts by `fun v ↦ T.step v a`. -/
theorem wordAction_singleton (a : Δ) : T.wordAction [a] = fun v ↦ T.step v a :=
  rfl

/-- Word actions satisfy the contravariant monoid law `f_{u ++ w} = f_w ∘ f_u`. -/
@[simp, grind =]
theorem wordAction_append (u w : List Δ) :
    T.wordAction (u ++ w) = T.wordAction w ∘ T.wordAction u := by
  funext v
  simp [wordAction_def]

/-- Finite-list transduction starting from state `v`. -/
@[expose] def transduceListFrom (v : V) : List Δ → List Γ
  | [] => []
  | a :: w => T.output v a :: transduceListFrom (T.step v a) w

/-- Finite-list transduction starting from `T.start`. -/
@[expose] def transduceList (w : List Δ) : List Γ :=
  T.transduceListFrom T.start w

/-- Definitional unfolding of `UniformTransducer.transduceList`. -/
theorem transduceList_def (w : List Δ) : T.transduceList w = T.transduceListFrom T.start w :=
  rfl

/-- Transducing the empty list from `v` gives `[]`. -/
@[simp, grind =]
theorem transduceListFrom_nil (v : V) : T.transduceListFrom v [] = [] :=
  rfl

/-- Transducing `a :: w` from `v` emits `T.output v a` and recurses from `T.step v a`. -/
@[simp, grind =]
theorem transduceListFrom_cons (v : V) (a : Δ) (w : List Δ) :
    T.transduceListFrom v (a :: w) = T.output v a :: T.transduceListFrom (T.step v a) w :=
  rfl

/-- Transducing the empty list from `T.start` gives `[]`. -/
@[simp, grind =]
theorem transduceList_nil : T.transduceList [] = [] :=
  rfl

/-- Transducing `a :: w` from `T.start` emits `T.output T.start a` first. -/
@[simp, grind =]
theorem transduceList_cons (a : Δ) (w : List Δ) :
    T.transduceList (a :: w) = T.output T.start a :: T.transduceListFrom (T.step T.start a) w :=
  rfl

/-- Transducing a list preserves its length (`1`-uniformity). -/
@[simp, grind =]
theorem length_transduceListFrom (v : V) (w : List Δ) :
    (T.transduceListFrom v w).length = w.length := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- Transducing a list from `T.start` preserves its length (`1`-uniformity). -/
@[simp, grind =]
theorem length_transduceList (w : List Δ) : (T.transduceList w).length = w.length :=
  T.length_transduceListFrom T.start w

/-- Finite-list transduction distributes over concatenation via `evalFrom`. -/
@[simp, grind =]
theorem transduceListFrom_append (v : V) (u w : List Δ) :
    T.transduceListFrom v (u ++ w) =
      T.transduceListFrom v u ++ T.transduceListFrom (T.evalFrom v u) w := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih => simp [ih]

/-- Transducing `u ++ w` from `T.start` concatenates the prefix transduction with the
continuation from `T.eval u`. -/
@[simp, grind =]
theorem transduceList_append (u w : List Δ) :
    T.transduceList (u ++ w) = T.transduceList u ++ T.transduceListFrom (T.eval u) w :=
  T.transduceListFrom_append T.start u w

/-- The `i`-th symbol of `T.transduceListFrom v w` is `T.output (T.evalFrom v (w.take i)) w[i]`.
-/
theorem getElem_transduceListFrom (v : V) (w : List Δ) (i : ℕ)
    (hi : i < (T.transduceListFrom v w).length) :
    (T.transduceListFrom v w)[i] =
      T.output (T.evalFrom v (w.take i)) (w[i]'(T.length_transduceListFrom v w ▸ hi)) := by
  induction w generalizing v i with
  | nil => simp at hi
  | cons a w ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < (T.transduceListFrom (T.step v a) w).length := by
        simpa using hi
      simp [ih (T.step v a) j hj]

/-- The `i`-th symbol of `T.transduceList w` is `T.output (T.eval (w.take i)) w[i]`. -/
theorem getElem_transduceList (w : List Δ) (i : ℕ) (hi : i < (T.transduceList w).length) :
    (T.transduceList w)[i] =
      T.output (T.eval (w.take i)) (w[i]'(T.length_transduceList w ▸ hi)) :=
  T.getElem_transduceListFrom T.start w i hi

/-- State of `T` just before reading the `n`-th term `x n` of an infinite sequence `x : ℕ → Δ`.
-/
@[expose] def stateAt (x : ℕ → Δ) : ℕ → V
  | 0 => T.start
  | n + 1 => T.step (stateAt x n) (x n)

/-- Initial state before reading index `0` is `T.start`. -/
@[simp, grind =]
theorem stateAt_zero (x : ℕ → Δ) : T.stateAt x 0 = T.start :=
  rfl

/-- State before reading index `n + 1` updates `T.stateAt x n` on `x n`. -/
@[simp, grind =]
theorem stateAt_succ (x : ℕ → Δ) (n : ℕ) :
    T.stateAt x (n + 1) = T.step (T.stateAt x n) (x n) :=
  rfl

/-- `T.stateAt x n` equals `T.eval ((List.range n).map x)`. -/
theorem stateAt_eq_eval_map_range (x : ℕ → Δ) (n : ℕ) :
    T.stateAt x n = T.eval ((List.range n).map x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stateAt_succ, List.range_succ, List.map_append, List.map_singleton,
      eval_append_singleton, ← ih]

/-- If two sequences agree on all indices `< n`, then their states at `n` coincide. -/
theorem stateAt_congr {x y : ℕ → Δ} {n : ℕ} (h : ∀ i < n, x i = y i) :
    T.stateAt x n = T.stateAt y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stateAt_succ, stateAt_succ, ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

/-- Transduction of an infinite sequence `x : ℕ → Δ` by the `1`-uniform transducer `T`. -/
@[expose] def transduce (x : ℕ → Δ) (n : ℕ) : Γ :=
  T.output (T.stateAt x n) (x n)

/-- Definitional unfolding of `UniformTransducer.transduce`. -/
theorem transduce_def (x : ℕ → Δ) : T.transduce x = fun n ↦ T.output (T.stateAt x n) (x n) :=
  rfl

/-- Pointwise formula for `UniformTransducer.transduce`. -/
theorem transduce_apply (x : ℕ → Δ) (n : ℕ) : T.transduce x n = T.output (T.stateAt x n) (x n) :=
  rfl

/-- Value of `T.transduce x` at index `0` is `T.output T.start (x 0)`. -/
theorem transduce_zero (x : ℕ → Δ) : T.transduce x 0 = T.output T.start (x 0) :=
  rfl

/-- Expressing `T.transduce x n` directly via `T.eval` on the length-`n` prefix of `x`. -/
theorem transduce_eq_output_eval (x : ℕ → Δ) (n : ℕ) :
    T.transduce x n = T.output (T.eval ((List.range n).map x)) (x n) := by
  rw [transduce_apply, stateAt_eq_eval_map_range]

/-- Prefix coherence between `T.transduce` and `T.transduceList`. -/
theorem transduce_eq_transduceList_getElem (x : ℕ → Δ) {n N : ℕ} (hn : n < N) :
    T.transduce x n =
      (T.transduceList ((List.range N).map x))[n]'(by simpa using hn) := by
  have hlen : n < (T.transduceList ((List.range N).map x)).length := by
    simpa using hn
  rw [T.getElem_transduceList ((List.range N).map x) n hlen, T.transduce_eq_output_eval]
  have htake : ((List.range N).map x).take n = (List.range n).map x := by
    rw [← List.map_take, List.take_range, Nat.min_eq_left hn.le]
  have hget : ((List.range N).map x)[n]'(by simpa using hn) = x n := by
    simp [List.getElem_map, List.getElem_range]
  rw [htake, hget]

/-- Agreement of two sequences on indices `≤ n` implies agreement of their transductions at `n`.
-/
theorem transduce_congr {x y : ℕ → Δ} {n : ℕ} (h : ∀ i ≤ n, x i = y i) :
    T.transduce x n = T.transduce y n := by
  simp only [transduce_apply]
  rw [T.stateAt_congr (fun i hi ↦ h i hi.le), h n le_rfl]

end Evaluation

section Combinators

variable {V : Type u} {Δ : Type v} {Γ : Type w}

/-- Post-composition of transducer outputs along `f : Γ → Γ'`. -/
@[expose] def mapOutput {Γ' : Type x} (T : UniformTransducer V Δ Γ) (f : Γ → Γ') :
    UniformTransducer V Δ Γ' where
  step := T.step
  start := T.start
  output v a := f (T.output v a)

/-- Definitional unfolding of `UniformTransducer.mapOutput`. -/
theorem mapOutput_def {Γ' : Type x} (T : UniformTransducer V Δ Γ) (f : Γ → Γ') :
    T.mapOutput f = ⟨T.step, T.start, fun v a ↦ f (T.output v a)⟩ :=
  rfl

/-- Transition function of `T.mapOutput f` equals `T.step`. -/
@[simp, grind =]
theorem mapOutput_step {Γ' : Type x} (T : UniformTransducer V Δ Γ) (f : Γ → Γ') :
    (T.mapOutput f).step = T.step :=
  rfl

/-- Initial state of `T.mapOutput f` equals `T.start`. -/
@[simp, grind =]
theorem mapOutput_start {Γ' : Type x} (T : UniformTransducer V Δ Γ) (f : Γ → Γ') :
    (T.mapOutput f).start = T.start :=
  rfl

/-- Output function of `T.mapOutput f` composes `f` after `T.output`. -/
@[simp, grind =]
theorem mapOutput_output {Γ' : Type x} (T : UniformTransducer V Δ Γ) (f : Γ → Γ')
    (v : V) (a : Δ) : (T.mapOutput f).output v a = f (T.output v a) :=
  rfl

/-- Word evaluation is invariant under `mapOutput`. -/
@[simp, grind =]
theorem evalFrom_mapOutput {Γ' : Type x} (T : UniformTransducer V Δ Γ) (f : Γ → Γ')
    (v : V) (w : List Δ) : (T.mapOutput f).evalFrom v w = T.evalFrom v w :=
  rfl

/-- State trajectory is invariant under `mapOutput`. -/
@[simp, grind =]
theorem stateAt_mapOutput {Γ' : Type x} (T : UniformTransducer V Δ Γ) (f : Γ → Γ')
    (x : ℕ → Δ) (n : ℕ) : (T.mapOutput f).stateAt x n = T.stateAt x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Infinite-sequence transduction under `T.mapOutput f` applies `f` pointwise. -/
@[simp, grind =]
theorem transduce_mapOutput {Γ' : Type x} (T : UniformTransducer V Δ Γ) (f : Γ → Γ')
    (x : ℕ → Δ) (n : ℕ) : (T.mapOutput f).transduce x n = f (T.transduce x n) := by
  simp [transduce_apply]

/-- Pre-composition (pullback) of input symbols along `f : Δ' → Δ`. -/
@[expose] def comap {Δ' : Type x} (T : UniformTransducer V Δ Γ) (f : Δ' → Δ) :
    UniformTransducer V Δ' Γ where
  step v a := T.step v (f a)
  start := T.start
  output v a := T.output v (f a)

/-- Definitional unfolding of `UniformTransducer.comap`. -/
theorem comap_def {Δ' : Type x} (T : UniformTransducer V Δ Γ) (f : Δ' → Δ) :
    T.comap f = ⟨fun v a ↦ T.step v (f a), T.start, fun v a ↦ T.output v (f a)⟩ :=
  rfl

/-- Transition function of `T.comap f`. -/
@[simp, grind =]
theorem comap_step {Δ' : Type x} (T : UniformTransducer V Δ Γ) (f : Δ' → Δ) (v : V) (a : Δ') :
    (T.comap f).step v a = T.step v (f a) :=
  rfl

/-- Initial state of `T.comap f`. -/
@[simp, grind =]
theorem comap_start {Δ' : Type x} (T : UniformTransducer V Δ Γ) (f : Δ' → Δ) :
    (T.comap f).start = T.start :=
  rfl

/-- Output function of `T.comap f`. -/
@[simp, grind =]
theorem comap_output {Δ' : Type x} (T : UniformTransducer V Δ Γ) (f : Δ' → Δ)
    (v : V) (a : Δ') : (T.comap f).output v a = T.output v (f a) :=
  rfl

/-- Evaluating `T.comap f` on `w` equals evaluating `T` on `w.map f`. -/
@[simp, grind =]
theorem evalFrom_comap {Δ' : Type x} (T : UniformTransducer V Δ Γ) (f : Δ' → Δ)
    (v : V) (w : List Δ') : (T.comap f).evalFrom v w = T.evalFrom v (w.map f) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- State trajectory of `T.comap f` matches `T` on `f ∘ x`. -/
@[simp, grind =]
theorem stateAt_comap {Δ' : Type x} (T : UniformTransducer V Δ Γ) (f : Δ' → Δ)
    (x : ℕ → Δ') (n : ℕ) : (T.comap f).stateAt x n = T.stateAt (f ∘ x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Infinite-sequence transduction under `T.comap f` equals transducing `f ∘ x`. -/
@[simp, grind =]
theorem transduce_comap {Δ' : Type x} (T : UniformTransducer V Δ Γ) (f : Δ' → Δ)
    (x : ℕ → Δ') (n : ℕ) : (T.comap f).transduce x n = T.transduce (f ∘ x) n := by
  simp [transduce_apply]

/-- Relabeling the state space along an equivalence `e : V ≃ V'`. -/
@[expose] def reindex {V' : Type x} (e : V ≃ V') :
    UniformTransducer V Δ Γ ≃ UniformTransducer V' Δ Γ where
  toFun T :=
    { step := fun v' a ↦ e (T.step (e.symm v') a)
      start := e T.start
      output := fun v' a ↦ T.output (e.symm v') a }
  invFun T' :=
    { step := fun v a ↦ e.symm (T'.step (e v) a)
      start := e.symm T'.start
      output := fun v a ↦ T'.output (e v) a }
  left_inv T := by ext <;> simp
  right_inv T' := by ext <;> simp

/-- Transition function of `UniformTransducer.reindex e T`. -/
@[simp, grind =]
theorem reindex_step {V' : Type x} (e : V ≃ V') (T : UniformTransducer V Δ Γ)
    (v' : V') (a : Δ) : (reindex e T).step v' a = e (T.step (e.symm v') a) :=
  rfl

/-- Initial state of `UniformTransducer.reindex e T`. -/
@[simp, grind =]
theorem reindex_start {V' : Type x} (e : V ≃ V') (T : UniformTransducer V Δ Γ) :
    (reindex e T).start = e T.start :=
  rfl

/-- Output function of `UniformTransducer.reindex e T`. -/
@[simp, grind =]
theorem reindex_output {V' : Type x} (e : V ≃ V') (T : UniformTransducer V Δ Γ)
    (v' : V') (a : Δ) : (reindex e T).output v' a = T.output (e.symm v') a :=
  rfl

/-- State evaluation under `UniformTransducer.reindex`. -/
@[simp, grind =]
theorem evalFrom_reindex {V' : Type x} (e : V ≃ V') (T : UniformTransducer V Δ Γ)
    (v' : V') (w : List Δ) : (reindex e T).evalFrom v' w = e (T.evalFrom (e.symm v') w) := by
  induction w generalizing v' with
  | nil => simp
  | cons a w ih => simp [ih]

/-- State relabeling preserves the transduced infinite sequence. -/
@[simp, grind =]
theorem transduce_reindex {V' : Type x} (e : V ≃ V') (T : UniformTransducer V Δ Γ)
    (x : ℕ → Δ) (n : ℕ) : (reindex e T).transduce x n = T.transduce x n := by
  have hstate : ∀ m, (reindex e T).stateAt x m = e (T.stateAt x m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => simp [ih]
  simp [transduce_apply, hstate]

/-- The single-state identity transducer emitting every input symbol unchanged. -/
@[expose] def id (Δ : Type u) : UniformTransducer Unit Δ Δ where
  step _ _ := ()
  start := ()
  output _ a := a

/-- The identity transducer leaves every finite list unchanged. -/
@[simp, grind =]
theorem transduceList_id (w : List Δ) : (UniformTransducer.id Δ).transduceList w = w := by
  have h : ∀ u : List Δ, (UniformTransducer.id Δ).transduceListFrom () u = u := by
    intro u
    induction u with
    | nil => rfl
    | cons a u ih =>
      change a :: (UniformTransducer.id Δ).transduceListFrom () u = a :: u
      rw [ih]
  exact h w

/-- The identity transducer leaves every infinite sequence unchanged. -/
@[simp, grind =]
theorem transduce_id (x : ℕ → Δ) (n : ℕ) : (UniformTransducer.id Δ).transduce x n = x n :=
  rfl

/-- Sequential composition `T₂.comp T₁` running `T₁` and feeding its output stream into `T₂`.
-/
@[expose] def comp {V₁ : Type u} {V₂ : Type x} {Δ : Type v} {Γ : Type w} {Ξ : Type y}
    (T₂ : UniformTransducer V₂ Γ Ξ) (T₁ : UniformTransducer V₁ Δ Γ) :
    UniformTransducer (V₁ × V₂) Δ Ξ where
  step s a := (T₁.step s.1 a, T₂.step s.2 (T₁.output s.1 a))
  start := (T₁.start, T₂.start)
  output s a := T₂.output s.2 (T₁.output s.1 a)

/-- Definitional unfolding of `UniformTransducer.comp`. -/
theorem comp_def {V₁ : Type u} {V₂ : Type x} {Δ : Type v} {Γ : Type w} {Ξ : Type y}
    (T₂ : UniformTransducer V₂ Γ Ξ) (T₁ : UniformTransducer V₁ Δ Γ) :
    T₂.comp T₁ =
      { step := fun s a ↦ (T₁.step s.1 a, T₂.step s.2 (T₁.output s.1 a))
        start := (T₁.start, T₂.start)
        output := fun s a ↦ T₂.output s.2 (T₁.output s.1 a) } :=
  rfl

/-- Transition function of `T₂.comp T₁`. -/
@[simp, grind =]
theorem comp_step {V₁ : Type u} {V₂ : Type x} {Δ : Type v} {Γ : Type w} {Ξ : Type y}
    (T₂ : UniformTransducer V₂ Γ Ξ) (T₁ : UniformTransducer V₁ Δ Γ) (s : V₁ × V₂) (a : Δ) :
    (T₂.comp T₁).step s a = (T₁.step s.1 a, T₂.step s.2 (T₁.output s.1 a)) :=
  rfl

/-- Initial state of `T₂.comp T₁`. -/
@[simp, grind =]
theorem comp_start {V₁ : Type u} {V₂ : Type x} {Δ : Type v} {Γ : Type w} {Ξ : Type y}
    (T₂ : UniformTransducer V₂ Γ Ξ) (T₁ : UniformTransducer V₁ Δ Γ) :
    (T₂.comp T₁).start = (T₁.start, T₂.start) :=
  rfl

/-- Output function of `T₂.comp T₁`. -/
@[simp, grind =]
theorem comp_output {V₁ : Type u} {V₂ : Type x} {Δ : Type v} {Γ : Type w} {Ξ : Type y}
    (T₂ : UniformTransducer V₂ Γ Ξ) (T₁ : UniformTransducer V₁ Δ Γ) (s : V₁ × V₂) (a : Δ) :
    (T₂.comp T₁).output s a = T₂.output s.2 (T₁.output s.1 a) :=
  rfl

/-- State reached by `T₂.comp T₁` on `x` at index `n` pairs the states of `T₁` and `T₂`. -/
theorem stateAt_comp {V₁ : Type u} {V₂ : Type x} {Δ : Type v} {Γ : Type w} {Ξ : Type y}
    (T₂ : UniformTransducer V₂ Γ Ξ) (T₁ : UniformTransducer V₁ Δ Γ)
    (x : ℕ → Δ) (n : ℕ) :
    (T₂.comp T₁).stateAt x n = (T₁.stateAt x n, T₂.stateAt (T₁.transduce x) n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, transduce_apply]

/-- Composing transducers commutes with infinite-sequence transduction. -/
@[simp, grind =]
theorem transduce_comp {V₁ : Type u} {V₂ : Type x} {Δ : Type v} {Γ : Type w} {Ξ : Type y}
    (T₂ : UniformTransducer V₂ Γ Ξ) (T₁ : UniformTransducer V₁ Δ Γ)
    (x : ℕ → Δ) (n : ℕ) :
    (T₂.comp T₁).transduce x n = T₂.transduce (T₁.transduce x) n := by
  simp [transduce_apply, stateAt_comp]

end Combinators

section PrefixScans

/-- Generic prefix-scan transducer maintaining an accumulator updated by `op` from `e` and
emitting the updated accumulator at each step. -/
@[expose] def prefixScan {M : Type u} {Δ : Type v} (op : M → Δ → M) (e : M) :
    UniformTransducer M Δ M where
  step := op
  start := e
  output := op

/-- Running-sum transducer over an additive monoid `M`. -/
@[expose] def runningSum (M : Type u) [AddMonoid M] : UniformTransducer M M M :=
  prefixScan (· + ·) 0

/-- State of `runningSum M` before step `n` is the ordered prefix sum
`((List.range n).map x).sum`. -/
theorem stateAt_runningSum_eq_list_sum {M : Type u} [AddMonoid M] (x : ℕ → M) (n : ℕ) :
    (runningSum M).stateAt x n = ((List.range n).map x).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stateAt_succ, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ← ih]
    rfl

/-- `runningSum M` over an additive monoid `M` transduces `x` to `((List.range (n + 1)).map x).sum`.
-/
theorem transduce_runningSum_eq_list_sum {M : Type u} [AddMonoid M] (x : ℕ → M) (n : ℕ) :
    (runningSum M).transduce x n = ((List.range (n + 1)).map x).sum := by
  rw [transduce_apply, stateAt_runningSum_eq_list_sum, List.range_succ, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton]
  rfl

/-- State of `runningSum M` before step `n` is the partial sum over `Finset.range n`. -/
theorem stateAt_runningSum {M : Type u} [AddCommMonoid M] (x : ℕ → M) (n : ℕ) :
    (runningSum M).stateAt x n = ∑ i ∈ Finset.range n, x i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stateAt_succ, Finset.sum_range_succ, ← ih]
    rfl

/-- `runningSum M` transduces `x` to the running sum `n ↦ ∑ i ∈ Finset.range (n + 1), x i`. -/
@[simp, grind =]
theorem transduce_runningSum {M : Type u} [AddCommMonoid M] (x : ℕ → M) (n : ℕ) :
    (runningSum M).transduce x n = ∑ i ∈ Finset.range (n + 1), x i := by
  rw [transduce_apply, stateAt_runningSum, Finset.sum_range_succ]
  rfl

/-- Running-product transducer over a monoid `M`. -/
@[expose] def runningProd (M : Type u) [Monoid M] : UniformTransducer M M M :=
  prefixScan (· * ·) 1

/-- State of `runningProd M` before step `n` is the ordered prefix product
`((List.range n).map x).prod`. -/
theorem stateAt_runningProd_eq_list_prod {M : Type u} [Monoid M] (x : ℕ → M) (n : ℕ) :
    (runningProd M).stateAt x n = ((List.range n).map x).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stateAt_succ, List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ← ih]
    rfl

/-- `runningProd M` over a monoid `M` transduces `x` to `((List.range (n + 1)).map x).prod`. -/
theorem transduce_runningProd_eq_list_prod {M : Type u} [Monoid M] (x : ℕ → M) (n : ℕ) :
    (runningProd M).transduce x n = ((List.range (n + 1)).map x).prod := by
  rw [transduce_apply, stateAt_runningProd_eq_list_prod, List.range_succ, List.map_append,
    List.map_singleton, List.prod_append, List.prod_singleton]
  rfl

/-- State of `runningProd M` before step `n` is the partial product over `Finset.range n`. -/
theorem stateAt_runningProd {M : Type u} [CommMonoid M] (x : ℕ → M) (n : ℕ) :
    (runningProd M).stateAt x n = ∏ i ∈ Finset.range n, x i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stateAt_succ, Finset.prod_range_succ, ← ih]
    rfl

/-- `runningProd M` transduces `x` to the running product `n ↦ ∏ i ∈ Finset.range (n + 1), x i`.
-/
@[simp, grind =]
theorem transduce_runningProd {M : Type u} [CommMonoid M] (x : ℕ → M) (n : ℕ) :
    (runningProd M).transduce x n = ∏ i ∈ Finset.range (n + 1), x i := by
  rw [transduce_apply, stateAt_runningProd, Finset.prod_range_succ]
  rfl

/-- Transducer computing the running sum modulo `m` on natural-number sequences
(finite-state whenever `m ≥ 1`). -/
@[expose] def runningSumMod (m : ℕ) : UniformTransducer (ZMod m) ℕ ℕ :=
  ((runningSum (ZMod m)).comap (fun n : ℕ ↦ (n : ZMod m))).mapOutput ZMod.val

/-- State of `runningSumMod m` before step `n` is the modular partial sum. -/
theorem stateAt_runningSumMod (m : ℕ) (x : ℕ → ℕ) (n : ℕ) :
    (runningSumMod m).stateAt x n = ((∑ i ∈ Finset.range n, x i : ℕ) : ZMod m) := by
  induction n with
  | zero => simp [runningSumMod, runningSum, prefixScan]
  | succ n ih =>
    rw [stateAt_succ, Finset.sum_range_succ, Nat.cast_add, ← ih]
    rfl

/-- `runningSumMod m` computes `(∑ i ∈ Finset.range (n + 1), x i) % m`. -/
@[simp, grind =]
theorem transduce_runningSumMod (m : ℕ) (x : ℕ → ℕ) (n : ℕ) :
    (runningSumMod m).transduce x n = (∑ i ∈ Finset.range (n + 1), x i) % m := by
  have hcast :
      (runningSumMod m).transduce x n =
        (((∑ i ∈ Finset.range (n + 1), x i : ℕ) : ZMod m)).val := by
    rw [transduce_apply, Finset.sum_range_succ, Nat.cast_add, ← stateAt_runningSumMod m x n]
    rfl
  rw [hcast, ZMod.val_natCast]

/-- Transducer computing the running product modulo `m` on natural-number sequences
(finite-state whenever `m ≥ 1`). -/
@[expose] def runningProdMod (m : ℕ) : UniformTransducer (ZMod m) ℕ ℕ :=
  ((runningProd (ZMod m)).comap (fun n : ℕ ↦ (n : ZMod m))).mapOutput ZMod.val

/-- State of `runningProdMod m` before step `n` is the modular partial product. -/
theorem stateAt_runningProdMod (m : ℕ) (x : ℕ → ℕ) (n : ℕ) :
    (runningProdMod m).stateAt x n = ((∏ i ∈ Finset.range n, x i : ℕ) : ZMod m) := by
  induction n with
  | zero => simp [runningProdMod, runningProd, prefixScan]
  | succ n ih =>
    rw [stateAt_succ, Finset.prod_range_succ, Nat.cast_mul, ← ih]
    rfl

/-- `runningProdMod m` computes `(∏ i ∈ Finset.range (n + 1), x i) % m`. -/
@[simp, grind =]
theorem transduce_runningProdMod (m : ℕ) (x : ℕ → ℕ) (n : ℕ) :
    (runningProdMod m).transduce x n = (∏ i ∈ Finset.range (n + 1), x i) % m := by
  have hcast :
      (runningProdMod m).transduce x n =
        (((∏ i ∈ Finset.range (n + 1), x i : ℕ) : ZMod m)).val := by
    rw [transduce_apply, Finset.prod_range_succ, Nat.cast_mul, ← stateAt_runningProdMod m x n]
    rfl
  rw [hcast, ZMod.val_natCast]

/-- One-step delay transducer emitting `d₀` at index `0` and shifting all subsequent terms right.
-/
@[expose] def delay {Δ : Type u} (d₀ : Δ) : UniformTransducer Δ Δ Δ where
  step _ a := a
  start := d₀
  output v _ := v

/-- `delay d₀` outputs `d₀` at index `0`. -/
@[simp, grind =]
theorem transduce_delay_zero {Δ : Type u} (d₀ : Δ) (x : ℕ → Δ) :
    (delay d₀).transduce x 0 = d₀ :=
  rfl

/-- `delay d₀` outputs `x n` at index `n + 1`. -/
@[simp, grind =]
theorem transduce_delay_succ {Δ : Type u} (d₀ : Δ) (x : ℕ → Δ) (n : ℕ) :
    (delay d₀).transduce x (n + 1) = x n := by
  cases n with
  | zero => rfl
  | succ n => rfl

end PrefixScans

section Periodicity

variable {V : Type u} {Δ : Type v} {Γ : Type w}

/-- Every `1`-uniform transducer with finitely many states sends eventually periodic sequences
to eventually periodic sequences. -/
theorem isEventuallyPeriodicSeq_transduce [Finite V] (T : UniformTransducer V Δ Γ)
    {x : ℕ → Δ} (hx : Function.IsEventuallyPeriodicSeq x) :
    Function.IsEventuallyPeriodicSeq (T.transduce x) := by
  rcases hx with ⟨N, p, hp, hper⟩
  let g : ℕ → V := fun t ↦ T.stateAt x (N + t * p)
  have hnotinj : ¬ Function.Injective g := by
    have hinf : Infinite ℕ := inferInstance
    exact not_injective_infinite_finite g
  obtain ⟨a, b, hab_eq, hab_ne⟩ := Function.not_injective_iff.mp hnotinj
  wlog hab : a < b generalizing a b with H
  · exact H b a hab_eq.symm hab_ne.symm (lt_of_le_of_ne (not_lt.mp hab) hab_ne.symm)
  let N' : ℕ := N + a * p
  let P : ℕ := (b - a) * p
  have hP_pos : 0 < P := Nat.mul_pos (Nat.sub_pos_of_lt hab) hp
  have hper_P : ∀ n ≥ N', x (n + P) = x n := by
    intro n hn
    have hnN : N ≤ n := le_trans (Nat.le_add_right N (a * p)) hn
    simpa [P] using Function.add_mul_eventually_period_eq hper (b - a) hnN
  have hstate_N' : T.stateAt x (N' + P) = T.stateAt x N' := by
    have hadd : N' + P = N + b * p := by
      dsimp [N', P]
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hab.le]
    simpa [g, N', hadd] using hab_eq.symm
  have hstate_ge : ∀ n ≥ N', T.stateAt x (n + P) = T.stateAt x n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hstate_N'
    | succ n hn ih =>
      have hnN' : N' ≤ n := hn
      rw [show n + 1 + P = (n + P) + 1 by omega, T.stateAt_succ, T.stateAt_succ, ih,
        hper_P n hnN']
  refine ⟨N', P, hP_pos, fun n hn ↦ ?_⟩
  rw [T.transduce_apply, T.transduce_apply, hstate_ge n hn, hper_P n hn]

/-- Transducing an eventually periodic sequence yields a `k`-automatic sequence in every nonzero
base `k`. -/
theorem isAutomatic_transduce_of_eventuallyPeriodic {k : ℕ} [NeZero k] [Finite V]
    (T : UniformTransducer V Δ Γ) {x : ℕ → Δ} (hx : Function.IsEventuallyPeriodicSeq x) :
    TauCeti.IsAutomatic k (T.transduce x) :=
  (T.isEventuallyPeriodicSeq_transduce hx).isAutomatic

/-- Positive periodic witness for `runningSumMod 2` on a constant sequence. -/
theorem exists_periodic_transduce :
    ∃ x : ℕ → ℕ, Function.IsEventuallyPeriodicSeq ((runningSumMod 2).transduce x) :=
  ⟨fun _ ↦ 1,
    (runningSumMod 2).isEventuallyPeriodicSeq_transduce ⟨0, 1, Nat.one_pos, fun _ _ ↦ rfl⟩⟩

/-- Negative witness: `runningSumMod 2` maps the indicator sequence of perfect squares to a
sequence that is not eventually periodic. -/
theorem exists_not_eventuallyPeriodicSeq_runningSumMod :
    ∃ x : ℕ → ℕ, ¬ Function.IsEventuallyPeriodicSeq ((runningSumMod 2).transduce x) := by
  classical
  let x : ℕ → ℕ := fun n ↦ if ∃ k : ℕ, k * k = n then 1 else 0
  refine ⟨x, fun ⟨N, p, hp, hper⟩ ↦ ?_⟩
  have hx_step : ∀ n ≥ N, x (n + 1 + p) % 2 = x (n + 1) % 2 := by
    intro n hn
    have h1 := hper n hn
    have h2 := hper (n + 1) (Nat.le_succ_of_le hn)
    rw [transduce_runningSumMod, transduce_runningSumMod] at h1 h2
    have hstep1 :
        ∑ i ∈ Finset.range (n + 2), x i = (∑ i ∈ Finset.range (n + 1), x i) + x (n + 1) :=
      Finset.sum_range_succ x (n + 1)
    have hstep2 :
        ∑ i ∈ Finset.range (n + 1 + p + 1), x i =
          (∑ i ∈ Finset.range (n + p + 1), x i) + x (n + 1 + p) := by
      rw [show n + 1 + p + 1 = (n + p + 1) + 1 by omega, Finset.sum_range_succ,
        show n + p + 1 = n + 1 + p by omega]
    have h1m : (∑ i ∈ Finset.range (n + p + 1), x i) % 2 =
        (∑ i ∈ Finset.range (n + 1), x i) % 2 := by
      simpa [Nat.add_assoc, Nat.add_comm 1 p] using h1
    have h2m : (∑ i ∈ Finset.range (n + 1 + p + 1), x i) % 2 =
        (∑ i ∈ Finset.range (n + 2), x i) % 2 := by
      simpa [Nat.add_assoc, Nat.add_comm 1 p] using h2
    rw [hstep1, hstep2] at h2m
    rw [Nat.add_mod, Nat.add_mod _ (x (n + 1)), h1m] at h2m
    omega
  let k : ℕ := N + p + 2
  have hk_sq : k * k ≥ N + 1 := by
    dsimp [k]
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 1 = k * k := ⟨k * k - 1, by omega⟩
  have hmN : m ≥ N := by omega
  have h1 : x (m + 1) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, hm.symm⟩ h
  have hsq_bound : k * k < m + 1 + p ∧ m + 1 + p < (k + 1) * (k + 1) := by
    dsimp [k] at *
    constructor
    · omega
    · nlinarith
  have hnot_sq : ¬ ∃ r : ℕ, r * r = m + 1 + p := by
    rintro ⟨r, hr⟩
    rcases le_or_gt r k with hrk | hrk
    · have : r * r ≤ k * k := Nat.mul_le_mul hrk hrk
      omega
    · have hk1 : k + 1 ≤ r := hrk
      have : (k + 1) * (k + 1) ≤ r * r := Nat.mul_le_mul hk1 hk1
      omega
  have h0 : x (m + 1 + p) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hnot_sq
  have heq := hx_step m hmN
  rw [h0, h1] at heq
  omega

end Periodicity

end UniformTransducer

end PaperLib.Computability
