/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Set.Defs

/-!
# Mealy and Sequential Transducers

This module develops the foundational theory of deterministic Mealy transducers and sequential
word transducers over arbitrary universes, including state and word transduction semantics,
output-alphabet relabeling, synchronous product maps, serial composition, state-invariant output
properties, relational simulations, and the canonical embedding of Mealy transducers into
sequential transducers. All definitions and proofs use only the standard Lean axioms.

## Main definitions

- `PaperLib.Computability.MealyTransducer`: deterministic transducer emitting one output symbol
  per input symbol (`step`, `start`, `output`).
- `PaperLib.Computability.MealyTransducer.evalStateFrom`,
  `PaperLib.Computability.MealyTransducer.evalState`: extended state transition function along
  input words.
- `PaperLib.Computability.MealyTransducer.transduceFrom`,
  `PaperLib.Computability.MealyTransducer.transduce`: length-preserving word transduction from a
  given state or the initial state.
- `PaperLib.Computability.MealyTransducer.mapOutput`,
  `PaperLib.Computability.MealyTransducer.prodMap`, `PaperLib.Computability.MealyTransducer.comp`:
  output relabeling, parallel product, and serial cascade composition of Mealy transducers.
- `PaperLib.Computability.SequentialTransducer`,
  `PaperLib.Computability.SequentialTransducer.evalStateFrom`,
  `PaperLib.Computability.SequentialTransducer.evalState`,
  `PaperLib.Computability.SequentialTransducer.transduceFrom`,
  `PaperLib.Computability.SequentialTransducer.transduce`: deterministic transducer emitting a
  finite output word per input symbol.
- `PaperLib.Computability.MealyTransducer.toSequentialTransducer`: canonical embedding of Mealy
  transducers into sequential transducers.

## Main results

- `PaperLib.Computability.MealyTransducer.length_transduceFrom`,
  `PaperLib.Computability.MealyTransducer.length_transduce`,
  `PaperLib.Computability.MealyTransducer.transduceFrom_append`,
  `PaperLib.Computability.MealyTransducer.transduce_append`: length preservation and word
  concatenation laws.
- `PaperLib.Computability.MealyTransducer.mapOutput_transduce`,
  `PaperLib.Computability.MealyTransducer.prodMap_transduce`,
  `PaperLib.Computability.MealyTransducer.comp_transduce`: functoriality, product zipping, and
  cascade composition laws.
- `PaperLib.Computability.MealyTransducer.mem_transduceFrom_of_inv`,
  `PaperLib.Computability.MealyTransducer.mem_transduce_of_inv`,
  `PaperLib.Computability.MealyTransducer.transduceFrom_eq_of_sim_inv`,
  `PaperLib.Computability.MealyTransducer.transduce_eq_of_sim_inv`,
  `PaperLib.Computability.MealyTransducer.transduceFrom_eq_of_sim`,
  `PaperLib.Computability.MealyTransducer.transduce_eq_of_sim`: invariant-based output membership
  and simulation equivalence theorems.
- `PaperLib.Computability.MealyTransducer.toSequentialTransducer_transduce`: word transduction
  preservation under embedding into sequential transducers.

## References

* Jacques Sakarovitch, *Elements of Automata Theory*, Cambridge University Press, 2009.
  ISBN 978-0-521-84425-3, Zbl 1188.68177.
* John E. Hopcroft and Jeffrey D. Ullman, *Introduction to Automata Theory, Languages, and
  Computation*, Addison-Wesley, Reading, MA, 1979. ISBN 0-201-02988-X, Zbl 0426.68001.
* H A Verrill, *Note on the negative base xor sequence $n\oplus_{-b}(-n)$*, arXiv:2506.09509
  (2025) (source licensed under CC BY 4.0).

## Tags

Mealy transducer, sequential transducer, finite-state transducer, simulation equivalence
-/

public section

namespace PaperLib.Computability

universe u v w x y z

/-- A deterministic Mealy transducer with state space `Q`, input alphabet `α`, and output
alphabet `Δ`, emitting one output symbol on each transition. -/
@[ext]
structure MealyTransducer (Q : Type u) (α : Type v) (Δ : Type w) where
  /-- Single-step state transition function. -/
  step : Q → α → Q
  /-- Initial state of the transducer. -/
  start : Q
  /-- Single-step output symbol function. -/
  output : Q → α → Δ

namespace MealyTransducer

instance {Q : Type u} {α : Type v} {Δ : Type w} [Inhabited Q] [Inhabited Δ] :
    Inhabited (MealyTransducer Q α Δ) :=
  ⟨⟨fun q _ ↦ q, default, fun _ _ ↦ default⟩⟩

section Evaluation

variable {Q : Type u} {α : Type v} {Δ : Type w}

/-- Extended state transition function of `T` starting from state `q` along input word `w`. -/
@[expose]
def evalStateFrom (T : MealyTransducer Q α Δ) (q : Q) : List α → Q
  | [] => q
  | a :: w => T.evalStateFrom (T.step q a) w

/-- State evaluation on the empty input word returns the starting state. -/
@[simp]
theorem evalStateFrom_nil (T : MealyTransducer Q α Δ) (q : Q) :
    T.evalStateFrom q [] = q := rfl

/-- State evaluation on a non-empty input word `a :: w` steps once and continues from `w`. -/
@[simp]
theorem evalStateFrom_cons (T : MealyTransducer Q α Δ) (q : Q) (a : α) (w : List α) :
    T.evalStateFrom q (a :: w) = T.evalStateFrom (T.step q a) w := rfl

/-- State evaluation on a singleton input word `[a]`. -/
theorem evalStateFrom_singleton (T : MealyTransducer Q α Δ) (q : Q) (a : α) :
    T.evalStateFrom q [a] = T.step q a := rfl

/-- Characterization of `evalStateFrom` as a left fold of `T.step`. -/
theorem evalStateFrom_def (T : MealyTransducer Q α Δ) (q : Q) (w : List α) :
    T.evalStateFrom q w = w.foldl T.step q := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [evalStateFrom_cons, List.foldl_cons]
    exact ih (T.step q a)

/-- State evaluation distributes over concatenation of input words. -/
@[simp]
theorem evalStateFrom_append (T : MealyTransducer Q α Δ) (q : Q) (u v : List α) :
    T.evalStateFrom q (u ++ v) = T.evalStateFrom (T.evalStateFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, evalStateFrom_cons, ih]

/-- State reached by `T` from its initial state `T.start` on input word `w`. -/
@[expose]
def evalState (T : MealyTransducer Q α Δ) (w : List α) : Q :=
  T.evalStateFrom T.start w

/-- Definitional expansion of `MealyTransducer.evalState`. -/
theorem evalState_def (T : MealyTransducer Q α Δ) (w : List α) :
    T.evalState w = T.evalStateFrom T.start w := rfl

/-- Initial-state evaluation on the empty input word returns `T.start`. -/
@[simp]
theorem evalState_nil (T : MealyTransducer Q α Δ) :
    T.evalState [] = T.start := rfl

/-- Initial-state evaluation on `a :: w` steps from `T.start` and continues on `w`. -/
@[simp]
theorem evalState_cons (T : MealyTransducer Q α Δ) (a : α) (w : List α) :
    T.evalState (a :: w) = T.evalStateFrom (T.step T.start a) w := rfl

/-- Initial-state evaluation on a singleton input word `[a]`. -/
theorem evalState_singleton (T : MealyTransducer Q α Δ) (a : α) :
    T.evalState [a] = T.step T.start a := rfl

/-- Initial-state evaluation on concatenated words `u ++ v`. -/
@[simp]
theorem evalState_append (T : MealyTransducer Q α Δ) (u v : List α) :
    T.evalState (u ++ v) = T.evalStateFrom (T.evalState u) v :=
  T.evalStateFrom_append T.start u v

/-- Output word produced by `T` starting from state `q` on input word `w`. -/
@[expose]
def transduceFrom (T : MealyTransducer Q α Δ) (q : Q) : List α → List Δ
  | [] => []
  | a :: w => T.output q a :: T.transduceFrom (T.step q a) w

/-- Transducing the empty input word from state `q` yields the empty output word. -/
@[simp]
theorem transduceFrom_nil (T : MealyTransducer Q α Δ) (q : Q) :
    T.transduceFrom q [] = [] := rfl

/-- Transducing `a :: w` from state `q` emits `T.output q a` followed by transducing `w` from
`T.step q a`. -/
@[simp]
theorem transduceFrom_cons (T : MealyTransducer Q α Δ) (q : Q) (a : α) (w : List α) :
    T.transduceFrom q (a :: w) = T.output q a :: T.transduceFrom (T.step q a) w := rfl

/-- Transducing a singleton input word `[a]` from state `q` yields `[T.output q a]`. -/
theorem transduceFrom_singleton (T : MealyTransducer Q α Δ) (q : Q) (a : α) :
    T.transduceFrom q [a] = [T.output q a] := rfl

/-- Mealy transduction from any state preserves word length. -/
@[simp]
theorem length_transduceFrom (T : MealyTransducer Q α Δ) (q : Q) (w : List α) :
    (T.transduceFrom q w).length = w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp only [transduceFrom_cons, List.length_cons, ih]

/-- Mealy transduction from state `q` distributes over word concatenation. -/
@[simp]
theorem transduceFrom_append (T : MealyTransducer Q α Δ) (q : Q) (u v : List α) :
    T.transduceFrom q (u ++ v) =
      T.transduceFrom q u ++ T.transduceFrom (T.evalStateFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, transduceFrom_cons, evalStateFrom_cons, ih]

/-- Output word produced by `T` starting from its initial state `T.start` on input word `w`. -/
@[expose]
def transduce (T : MealyTransducer Q α Δ) (w : List α) : List Δ :=
  T.transduceFrom T.start w

/-- Definitional expansion of `MealyTransducer.transduce`. -/
theorem transduce_def (T : MealyTransducer Q α Δ) (w : List α) :
    T.transduce w = T.transduceFrom T.start w := rfl

/-- Transducing the empty input word from `T.start` yields `[]`. -/
@[simp]
theorem transduce_nil (T : MealyTransducer Q α Δ) :
    T.transduce [] = [] := rfl

/-- Transducing `a :: w` from `T.start` emits `T.output T.start a` followed by transduction from
`T.step T.start a`. -/
@[simp]
theorem transduce_cons (T : MealyTransducer Q α Δ) (a : α) (w : List α) :
    T.transduce (a :: w) = T.output T.start a :: T.transduceFrom (T.step T.start a) w := rfl

/-- Transducing a singleton input word `[a]` from `T.start` yields `[T.output T.start a]`. -/
theorem transduce_singleton (T : MealyTransducer Q α Δ) (a : α) :
    T.transduce [a] = [T.output T.start a] := rfl

/-- Mealy transduction preserves word length. -/
@[simp]
theorem length_transduce (T : MealyTransducer Q α Δ) (w : List α) :
    (T.transduce w).length = w.length :=
  T.length_transduceFrom T.start w

/-- Mealy transduction distributes over word concatenation. -/
@[simp]
theorem transduce_append (T : MealyTransducer Q α Δ) (u v : List α) :
    T.transduce (u ++ v) = T.transduce u ++ T.transduceFrom (T.evalState u) v :=
  T.transduceFrom_append T.start u v

end Evaluation

section Operations

variable {Q : Type u} {α : Type v} {Δ : Type w}

/-- Post-compose the output function of `T` with `f : Δ → Δ'`. -/
@[expose]
def mapOutput (T : MealyTransducer Q α Δ) {Δ' : Type x} (f : Δ → Δ') :
    MealyTransducer Q α Δ' where
  step := T.step
  start := T.start
  output q a := f (T.output q a)

/-- Transition step of `T.mapOutput f`. -/
@[simp]
theorem mapOutput_step (T : MealyTransducer Q α Δ) {Δ' : Type x} (f : Δ → Δ')
    (q : Q) (a : α) :
    (T.mapOutput f).step q a = T.step q a := rfl

/-- Initial state of `T.mapOutput f`. -/
@[simp]
theorem mapOutput_start (T : MealyTransducer Q α Δ) {Δ' : Type x} (f : Δ → Δ') :
    (T.mapOutput f).start = T.start := rfl

/-- Output symbol of `T.mapOutput f`. -/
@[simp]
theorem mapOutput_output (T : MealyTransducer Q α Δ) {Δ' : Type x} (f : Δ → Δ')
    (q : Q) (a : α) :
    (T.mapOutput f).output q a = f (T.output q a) := rfl

/-- State evaluation is unchanged by `mapOutput`. -/
@[simp]
theorem mapOutput_evalStateFrom (T : MealyTransducer Q α Δ) {Δ' : Type x} (f : Δ → Δ')
    (q : Q) (w : List α) :
    (T.mapOutput f).evalStateFrom q w = T.evalStateFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a _ ih => exact ih (T.step q a)

/-- Initial-state evaluation is unchanged by `mapOutput`. -/
@[simp]
theorem mapOutput_evalState (T : MealyTransducer Q α Δ) {Δ' : Type x} (f : Δ → Δ')
    (w : List α) :
    (T.mapOutput f).evalState w = T.evalState w :=
  T.mapOutput_evalStateFrom f T.start w

/-- Transduction from state `q` under `T.mapOutput f` maps `f` over `T.transduceFrom q w`. -/
@[simp]
theorem mapOutput_transduceFrom (T : MealyTransducer Q α Δ) {Δ' : Type x} (f : Δ → Δ')
    (q : Q) (w : List α) :
    (T.mapOutput f).transduceFrom q w = (T.transduceFrom q w).map f := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [transduceFrom_cons, mapOutput_output, mapOutput_step, List.map_cons, ih]

/-- Transduction under `T.mapOutput f` maps `f` over `T.transduce w`. -/
@[simp]
theorem mapOutput_transduce (T : MealyTransducer Q α Δ) {Δ' : Type x} (f : Δ → Δ')
    (w : List α) :
    (T.mapOutput f).transduce w = (T.transduce w).map f :=
  T.mapOutput_transduceFrom f T.start w

/-- Parallel product of two Mealy transducers `T₁` and `T₂` acting componentwise on
`Q₁ × Q₂`, `α₁ × α₂`, and `Δ₁ × Δ₂`. -/
@[expose]
def prodMap {Q₁ : Type u} {α₁ : Type v} {Δ₁ : Type w}
    {Q₂ : Type x} {α₂ : Type y} {Δ₂ : Type z}
    (T₁ : MealyTransducer Q₁ α₁ Δ₁) (T₂ : MealyTransducer Q₂ α₂ Δ₂) :
    MealyTransducer (Q₁ × Q₂) (α₁ × α₂) (Δ₁ × Δ₂) where
  step q a := (T₁.step q.1 a.1, T₂.step q.2 a.2)
  start := (T₁.start, T₂.start)
  output q a := (T₁.output q.1 a.1, T₂.output q.2 a.2)

/-- Transition step of `T₁.prodMap T₂`. -/
@[simp]
theorem prodMap_step {Q₁ : Type u} {α₁ : Type v} {Δ₁ : Type w}
    {Q₂ : Type x} {α₂ : Type y} {Δ₂ : Type z}
    (T₁ : MealyTransducer Q₁ α₁ Δ₁) (T₂ : MealyTransducer Q₂ α₂ Δ₂)
    (q : Q₁ × Q₂) (a : α₁ × α₂) :
    (T₁.prodMap T₂).step q a = (T₁.step q.1 a.1, T₂.step q.2 a.2) := rfl

/-- Initial state of `T₁.prodMap T₂`. -/
@[simp]
theorem prodMap_start {Q₁ : Type u} {α₁ : Type v} {Δ₁ : Type w}
    {Q₂ : Type x} {α₂ : Type y} {Δ₂ : Type z}
    (T₁ : MealyTransducer Q₁ α₁ Δ₁) (T₂ : MealyTransducer Q₂ α₂ Δ₂) :
    (T₁.prodMap T₂).start = (T₁.start, T₂.start) := rfl

/-- Output symbol of `T₁.prodMap T₂`. -/
@[simp]
theorem prodMap_output {Q₁ : Type u} {α₁ : Type v} {Δ₁ : Type w}
    {Q₂ : Type x} {α₂ : Type y} {Δ₂ : Type z}
    (T₁ : MealyTransducer Q₁ α₁ Δ₁) (T₂ : MealyTransducer Q₂ α₂ Δ₂)
    (q : Q₁ × Q₂) (a : α₁ × α₂) :
    (T₁.prodMap T₂).output q a = (T₁.output q.1 a.1, T₂.output q.2 a.2) := rfl

/-- Extended state evaluation of `T₁.prodMap T₂` splits componentwise along projections. -/
@[simp]
theorem prodMap_evalStateFrom {Q₁ : Type u} {α₁ : Type v} {Δ₁ : Type w}
    {Q₂ : Type x} {α₂ : Type y} {Δ₂ : Type z}
    (T₁ : MealyTransducer Q₁ α₁ Δ₁) (T₂ : MealyTransducer Q₂ α₂ Δ₂)
    (q : Q₁ × Q₂) (w : List (α₁ × α₂)) :
    (T₁.prodMap T₂).evalStateFrom q w =
      (T₁.evalStateFrom q.1 (w.map Prod.fst), T₂.evalStateFrom q.2 (w.map Prod.snd)) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp only [evalStateFrom_cons, prodMap_step, List.map_cons, ih]

/-- Initial-state evaluation of `T₁.prodMap T₂` splits componentwise along projections. -/
@[simp]
theorem prodMap_evalState {Q₁ : Type u} {α₁ : Type v} {Δ₁ : Type w}
    {Q₂ : Type x} {α₂ : Type y} {Δ₂ : Type z}
    (T₁ : MealyTransducer Q₁ α₁ Δ₁) (T₂ : MealyTransducer Q₂ α₂ Δ₂)
    (w : List (α₁ × α₂)) :
    (T₁.prodMap T₂).evalState w =
      (T₁.evalState (w.map Prod.fst), T₂.evalState (w.map Prod.snd)) :=
  prodMap_evalStateFrom T₁ T₂ (T₁.start, T₂.start) w

/-- Transduction from state `q` of `T₁.prodMap T₂` zips the componentwise transductions. -/
@[simp]
theorem prodMap_transduceFrom {Q₁ : Type u} {α₁ : Type v} {Δ₁ : Type w}
    {Q₂ : Type x} {α₂ : Type y} {Δ₂ : Type z}
    (T₁ : MealyTransducer Q₁ α₁ Δ₁) (T₂ : MealyTransducer Q₂ α₂ Δ₂)
    (q : Q₁ × Q₂) (w : List (α₁ × α₂)) :
    (T₁.prodMap T₂).transduceFrom q w =
      (T₁.transduceFrom q.1 (w.map Prod.fst)).zip (T₂.transduceFrom q.2 (w.map Prod.snd)) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [transduceFrom_cons, prodMap_output, prodMap_step, List.map_cons,
      List.zip_cons_cons, ih]

/-- Transduction of `T₁.prodMap T₂` zips the componentwise transductions from initial states. -/
@[simp]
theorem prodMap_transduce {Q₁ : Type u} {α₁ : Type v} {Δ₁ : Type w}
    {Q₂ : Type x} {α₂ : Type y} {Δ₂ : Type z}
    (T₁ : MealyTransducer Q₁ α₁ Δ₁) (T₂ : MealyTransducer Q₂ α₂ Δ₂)
    (w : List (α₁ × α₂)) :
    (T₁.prodMap T₂).transduce w =
      (T₁.transduce (w.map Prod.fst)).zip (T₂.transduce (w.map Prod.snd)) :=
  prodMap_transduceFrom T₁ T₂ (T₁.start, T₂.start) w

/-- Serial cascade composition `T₁.comp T₂` feeding the output of `T₁` into `T₂`. -/
@[expose]
def comp {Q₁ : Type u} {α : Type v} {β : Type w} {Q₂ : Type x} {Δ : Type y}
    (T₁ : MealyTransducer Q₁ α β) (T₂ : MealyTransducer Q₂ β Δ) :
    MealyTransducer (Q₁ × Q₂) α Δ where
  step q a := (T₁.step q.1 a, T₂.step q.2 (T₁.output q.1 a))
  start := (T₁.start, T₂.start)
  output q a := T₂.output q.2 (T₁.output q.1 a)

/-- Transition step of serial composition `T₁.comp T₂`. -/
@[simp]
theorem comp_step {Q₁ : Type u} {α : Type v} {β : Type w} {Q₂ : Type x} {Δ : Type y}
    (T₁ : MealyTransducer Q₁ α β) (T₂ : MealyTransducer Q₂ β Δ)
    (q : Q₁ × Q₂) (a : α) :
    (T₁.comp T₂).step q a = (T₁.step q.1 a, T₂.step q.2 (T₁.output q.1 a)) := rfl

/-- Initial state of serial composition `T₁.comp T₂`. -/
@[simp]
theorem comp_start {Q₁ : Type u} {α : Type v} {β : Type w} {Q₂ : Type x} {Δ : Type y}
    (T₁ : MealyTransducer Q₁ α β) (T₂ : MealyTransducer Q₂ β Δ) :
    (T₁.comp T₂).start = (T₁.start, T₂.start) := rfl

/-- Output symbol of serial composition `T₁.comp T₂`. -/
@[simp]
theorem comp_output {Q₁ : Type u} {α : Type v} {β : Type w} {Q₂ : Type x} {Δ : Type y}
    (T₁ : MealyTransducer Q₁ α β) (T₂ : MealyTransducer Q₂ β Δ)
    (q : Q₁ × Q₂) (a : α) :
    (T₁.comp T₂).output q a = T₂.output q.2 (T₁.output q.1 a) := rfl

/-- Extended state evaluation of `T₁.comp T₂` advances `T₁` on `w` and `T₂` on `T₁`'s output
word. -/
@[simp]
theorem comp_evalStateFrom {Q₁ : Type u} {α : Type v} {β : Type w} {Q₂ : Type x} {Δ : Type y}
    (T₁ : MealyTransducer Q₁ α β) (T₂ : MealyTransducer Q₂ β Δ)
    (q : Q₁ × Q₂) (w : List α) :
    (T₁.comp T₂).evalStateFrom q w =
      (T₁.evalStateFrom q.1 w, T₂.evalStateFrom q.2 (T₁.transduceFrom q.1 w)) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp only [evalStateFrom_cons, comp_step, transduceFrom_cons, ih]

/-- Initial-state evaluation of `T₁.comp T₂` advances `T₁` on `w` and `T₂` on `T₁.transduce w`. -/
@[simp]
theorem comp_evalState {Q₁ : Type u} {α : Type v} {β : Type w} {Q₂ : Type x} {Δ : Type y}
    (T₁ : MealyTransducer Q₁ α β) (T₂ : MealyTransducer Q₂ β Δ) (w : List α) :
    (T₁.comp T₂).evalState w = (T₁.evalState w, T₂.evalState (T₁.transduce w)) :=
  comp_evalStateFrom T₁ T₂ (T₁.start, T₂.start) w

/-- Transduction from state `q` of `T₁.comp T₂` equals `T₂` applied to `T₁`'s output word. -/
@[simp]
theorem comp_transduceFrom {Q₁ : Type u} {α : Type v} {β : Type w} {Q₂ : Type x} {Δ : Type y}
    (T₁ : MealyTransducer Q₁ α β) (T₂ : MealyTransducer Q₂ β Δ)
    (q : Q₁ × Q₂) (w : List α) :
    (T₁.comp T₂).transduceFrom q w = T₂.transduceFrom q.2 (T₁.transduceFrom q.1 w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp only [transduceFrom_cons, comp_output, comp_step, ih]

/-- Serial cascade composition realizes functional composition of word transductions. -/
@[simp]
theorem comp_transduce {Q₁ : Type u} {α : Type v} {β : Type w} {Q₂ : Type x} {Δ : Type y}
    (T₁ : MealyTransducer Q₁ α β) (T₂ : MealyTransducer Q₂ β Δ) (w : List α) :
    (T₁.comp T₂).transduce w = T₂.transduce (T₁.transduce w) :=
  comp_transduceFrom T₁ T₂ (T₁.start, T₂.start) w

end Operations

section InvariantsAndSimulation

variable {Q : Type u} {α : Type v} {Δ : Type w}

/-- Every symbol emitted from state `q` lies in `S` whenever `q` satisfies a step-invariant `I`
on which outputs lie in `S`. -/
theorem mem_transduceFrom_of_inv (T : MealyTransducer Q α Δ) {I : Q → Prop} {S : Set Δ}
    (hstep : ∀ q a, I q → I (T.step q a))
    (hout : ∀ q a, I q → T.output q a ∈ S)
    {q : Q} (hq : I q) (w : List α) {d : Δ} (hd : d ∈ T.transduceFrom q w) :
    d ∈ S := by
  induction w generalizing q with
  | nil => cases hd
  | cons a w ih =>
    rw [transduceFrom_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact hout q a hq
    · exact ih (hstep q a hq) hd

/-- Every symbol emitted from `T.start` lies in `S` whenever `T.start` satisfies a
step-invariant `I` on which outputs lie in `S`. -/
theorem mem_transduce_of_inv (T : MealyTransducer Q α Δ) {I : Q → Prop} {S : Set Δ}
    (hstart : I T.start)
    (hstep : ∀ q a, I q → I (T.step q a))
    (hout : ∀ q a, I q → T.output q a ∈ S)
    (w : List α) {d : Δ} (hd : d ∈ T.transduce w) :
    d ∈ S :=
  T.mem_transduceFrom_of_inv hstep hout hstart w hd

/-- Two Mealy transducers produce identical output words from `(q₁, q₂)` whenever `(q₁, q₂)`
satisfies a joint step-invariant `I` and an `I`-guarded simulation relation `R` preserving
steps and outputs. -/
theorem transduceFrom_eq_of_sim_inv {Q₁ : Type u} {Q₂ : Type x}
    (T₁ : MealyTransducer Q₁ α Δ) (T₂ : MealyTransducer Q₂ α Δ)
    {I : Q₁ → Q₂ → Prop} {R : Q₁ → Q₂ → Prop}
    (hinv : ∀ q₁ q₂ a, I q₁ q₂ → I (T₁.step q₁ a) (T₂.step q₂ a))
    (hstep : ∀ q₁ q₂ a, I q₁ q₂ → R q₁ q₂ → R (T₁.step q₁ a) (T₂.step q₂ a))
    (hout : ∀ q₁ q₂ a, I q₁ q₂ → R q₁ q₂ → T₁.output q₁ a = T₂.output q₂ a)
    {q₁ : Q₁} {q₂ : Q₂} (hqI : I q₁ q₂) (hqR : R q₁ q₂) (w : List α) :
    T₁.transduceFrom q₁ w = T₂.transduceFrom q₂ w := by
  induction w generalizing q₁ q₂ with
  | nil => rfl
  | cons a w ih =>
    rw [transduceFrom_cons, transduceFrom_cons, hout q₁ q₂ a hqI hqR,
      ih (hinv q₁ q₂ a hqI) (hstep q₁ q₂ a hqI hqR)]

/-- Two Mealy transducers produce identical output words from their initial states whenever
`(T₁.start, T₂.start)` satisfies a joint step-invariant `I` and an `I`-guarded simulation
relation `R`. -/
theorem transduce_eq_of_sim_inv {Q₁ : Type u} {Q₂ : Type x}
    (T₁ : MealyTransducer Q₁ α Δ) (T₂ : MealyTransducer Q₂ α Δ)
    {I : Q₁ → Q₂ → Prop} {R : Q₁ → Q₂ → Prop}
    (hinv : ∀ q₁ q₂ a, I q₁ q₂ → I (T₁.step q₁ a) (T₂.step q₂ a))
    (hstep : ∀ q₁ q₂ a, I q₁ q₂ → R q₁ q₂ → R (T₁.step q₁ a) (T₂.step q₂ a))
    (hout : ∀ q₁ q₂ a, I q₁ q₂ → R q₁ q₂ → T₁.output q₁ a = T₂.output q₂ a)
    (hstartI : I T₁.start T₂.start) (hstartR : R T₁.start T₂.start) (w : List α) :
    T₁.transduce w = T₂.transduce w :=
  transduceFrom_eq_of_sim_inv T₁ T₂ hinv hstep hout hstartI hstartR w

/-- Two Mealy transducers produce identical output words from `(q₁, q₂)` whenever `(q₁, q₂)`
belongs to a simulation relation `R` preserved by steps and preserving outputs. -/
theorem transduceFrom_eq_of_sim {Q₁ : Type u} {Q₂ : Type x}
    (T₁ : MealyTransducer Q₁ α Δ) (T₂ : MealyTransducer Q₂ α Δ)
    {R : Q₁ → Q₂ → Prop}
    (hstep : ∀ q₁ q₂ a, R q₁ q₂ → R (T₁.step q₁ a) (T₂.step q₂ a))
    (hout : ∀ q₁ q₂ a, R q₁ q₂ → T₁.output q₁ a = T₂.output q₂ a)
    {q₁ : Q₁} {q₂ : Q₂} (hq : R q₁ q₂) (w : List α) :
    T₁.transduceFrom q₁ w = T₂.transduceFrom q₂ w :=
  transduceFrom_eq_of_sim_inv T₁ T₂ (I := fun _ _ ↦ True)
    (fun _ _ _ _ ↦ trivial)
    (fun q₁ q₂ a _ hR ↦ hstep q₁ q₂ a hR)
    (fun q₁ q₂ a _ hR ↦ hout q₁ q₂ a hR)
    trivial hq w

/-- Two Mealy transducers produce identical output words from their initial states whenever
`(T₁.start, T₂.start)` belongs to a simulation relation `R`. -/
theorem transduce_eq_of_sim {Q₁ : Type u} {Q₂ : Type x}
    (T₁ : MealyTransducer Q₁ α Δ) (T₂ : MealyTransducer Q₂ α Δ)
    {R : Q₁ → Q₂ → Prop}
    (hstep : ∀ q₁ q₂ a, R q₁ q₂ → R (T₁.step q₁ a) (T₂.step q₂ a))
    (hout : ∀ q₁ q₂ a, R q₁ q₂ → T₁.output q₁ a = T₂.output q₂ a)
    (hstart : R T₁.start T₂.start) (w : List α) :
    T₁.transduce w = T₂.transduce w :=
  transduceFrom_eq_of_sim T₁ T₂ hstep hout hstart w

end InvariantsAndSimulation

end MealyTransducer

/-- A deterministic sequential transducer with state space `Q`, input alphabet `α`, and output
alphabet `Δ`, emitting a finite output word on each transition. -/
@[ext]
structure SequentialTransducer (Q : Type u) (α : Type v) (Δ : Type w) where
  /-- Single-step state transition function. -/
  step : Q → α → Q
  /-- Initial state of the transducer. -/
  start : Q
  /-- Single-step output word function. -/
  output : Q → α → List Δ

namespace SequentialTransducer

instance {Q : Type u} {α : Type v} {Δ : Type w} [Inhabited Q] :
    Inhabited (SequentialTransducer Q α Δ) :=
  ⟨⟨fun q _ ↦ q, default, fun _ _ ↦ []⟩⟩

variable {Q : Type u} {α : Type v} {Δ : Type w}

/-- Extended state transition function of a sequential transducer starting from state `q`. -/
@[expose]
def evalStateFrom (T : SequentialTransducer Q α Δ) (q : Q) : List α → Q
  | [] => q
  | a :: w => T.evalStateFrom (T.step q a) w

/-- Sequential state evaluation on the empty word returns the starting state. -/
@[simp]
theorem evalStateFrom_nil (T : SequentialTransducer Q α Δ) (q : Q) :
    T.evalStateFrom q [] = q := rfl

/-- Sequential state evaluation on `a :: w` steps once and continues from `w`. -/
@[simp]
theorem evalStateFrom_cons (T : SequentialTransducer Q α Δ) (q : Q) (a : α) (w : List α) :
    T.evalStateFrom q (a :: w) = T.evalStateFrom (T.step q a) w := rfl

/-- Sequential state evaluation on a singleton word `[a]`. -/
theorem evalStateFrom_singleton (T : SequentialTransducer Q α Δ) (q : Q) (a : α) :
    T.evalStateFrom q [a] = T.step q a := rfl

/-- Characterization of `SequentialTransducer.evalStateFrom` as a left fold of `T.step`. -/
theorem evalStateFrom_def (T : SequentialTransducer Q α Δ) (q : Q) (w : List α) :
    T.evalStateFrom q w = w.foldl T.step q := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [evalStateFrom_cons, List.foldl_cons]
    exact ih (T.step q a)

/-- Sequential state evaluation distributes over word concatenation. -/
@[simp]
theorem evalStateFrom_append (T : SequentialTransducer Q α Δ) (q : Q) (u v : List α) :
    T.evalStateFrom q (u ++ v) = T.evalStateFrom (T.evalStateFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, evalStateFrom_cons, ih]

/-- State reached by a sequential transducer from `T.start` on input word `w`. -/
@[expose]
def evalState (T : SequentialTransducer Q α Δ) (w : List α) : Q :=
  T.evalStateFrom T.start w

/-- Sequential initial-state evaluation on the empty word returns `T.start`. -/
@[simp]
theorem evalState_nil (T : SequentialTransducer Q α Δ) :
    T.evalState [] = T.start := rfl

/-- Sequential initial-state evaluation on `a :: w` steps from `T.start` and continues on `w`. -/
@[simp]
theorem evalState_cons (T : SequentialTransducer Q α Δ) (a : α) (w : List α) :
    T.evalState (a :: w) = T.evalStateFrom (T.step T.start a) w := rfl

/-- Sequential initial-state evaluation on a singleton word `[a]`. -/
theorem evalState_singleton (T : SequentialTransducer Q α Δ) (a : α) :
    T.evalState [a] = T.step T.start a := rfl

/-- Sequential initial-state evaluation distributes over word concatenation. -/
@[simp]
theorem evalState_append (T : SequentialTransducer Q α Δ) (u v : List α) :
    T.evalState (u ++ v) = T.evalStateFrom (T.evalState u) v :=
  T.evalStateFrom_append T.start u v

/-- Output word produced by a sequential transducer starting from state `q` on input word `w`. -/
@[expose]
def transduceFrom (T : SequentialTransducer Q α Δ) (q : Q) : List α → List Δ
  | [] => []
  | a :: w => T.output q a ++ T.transduceFrom (T.step q a) w

/-- Sequential transduction of the empty word from `q` yields `[]`. -/
@[simp]
theorem transduceFrom_nil (T : SequentialTransducer Q α Δ) (q : Q) :
    T.transduceFrom q [] = [] := rfl

/-- Sequential transduction of `a :: w` from `q` concatenates `T.output q a` with the
transduction of `w` from `T.step q a`. -/
@[simp]
theorem transduceFrom_cons (T : SequentialTransducer Q α Δ) (q : Q) (a : α) (w : List α) :
    T.transduceFrom q (a :: w) = T.output q a ++ T.transduceFrom (T.step q a) w := rfl

/-- Sequential transduction of a singleton word `[a]` from `q` yields `T.output q a`. -/
theorem transduceFrom_singleton (T : SequentialTransducer Q α Δ) (q : Q) (a : α) :
    T.transduceFrom q [a] = T.output q a := by
  simp only [transduceFrom_cons, transduceFrom_nil, List.append_nil]

/-- Sequential transduction from state `q` distributes over word concatenation. -/
@[simp]
theorem transduceFrom_append (T : SequentialTransducer Q α Δ) (q : Q) (u v : List α) :
    T.transduceFrom q (u ++ v) =
      T.transduceFrom q u ++ T.transduceFrom (T.evalStateFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, transduceFrom_cons, evalStateFrom_cons, List.append_assoc, ih]

/-- Output word produced by a sequential transducer from `T.start` on input word `w`. -/
@[expose]
def transduce (T : SequentialTransducer Q α Δ) (w : List α) : List Δ :=
  T.transduceFrom T.start w

/-- Sequential transduction of the empty word from `T.start` yields `[]`. -/
@[simp]
theorem transduce_nil (T : SequentialTransducer Q α Δ) :
    T.transduce [] = [] := rfl

/-- Sequential transduction of `a :: w` from `T.start`. -/
@[simp]
theorem transduce_cons (T : SequentialTransducer Q α Δ) (a : α) (w : List α) :
    T.transduce (a :: w) = T.output T.start a ++ T.transduceFrom (T.step T.start a) w := rfl

/-- Sequential transduction of a singleton word `[a]` from `T.start`. -/
theorem transduce_singleton (T : SequentialTransducer Q α Δ) (a : α) :
    T.transduce [a] = T.output T.start a :=
  T.transduceFrom_singleton T.start a

/-- Sequential transduction distributes over word concatenation. -/
@[simp]
theorem transduce_append (T : SequentialTransducer Q α Δ) (u v : List α) :
    T.transduce (u ++ v) = T.transduce u ++ T.transduceFrom (T.evalState u) v :=
  T.transduceFrom_append T.start u v

end SequentialTransducer

namespace MealyTransducer

variable {Q : Type u} {α : Type v} {Δ : Type w}

/-- Canonical embedding of a Mealy transducer as a sequential transducer emitting singleton
words `[T.output q a]`. -/
@[expose]
def toSequentialTransducer (T : MealyTransducer Q α Δ) : SequentialTransducer Q α Δ where
  step := T.step
  start := T.start
  output q a := [T.output q a]

/-- Transition step of `T.toSequentialTransducer`. -/
@[simp]
theorem toSequentialTransducer_step (T : MealyTransducer Q α Δ) (q : Q) (a : α) :
    T.toSequentialTransducer.step q a = T.step q a := rfl

/-- Initial state of `T.toSequentialTransducer`. -/
@[simp]
theorem toSequentialTransducer_start (T : MealyTransducer Q α Δ) :
    T.toSequentialTransducer.start = T.start := rfl

/-- Single-step output word of `T.toSequentialTransducer`. -/
@[simp]
theorem toSequentialTransducer_output (T : MealyTransducer Q α Δ) (q : Q) (a : α) :
    T.toSequentialTransducer.output q a = [T.output q a] := rfl

/-- State evaluation of `T.toSequentialTransducer` agrees with `T.evalStateFrom`. -/
@[simp]
theorem toSequentialTransducer_evalStateFrom (T : MealyTransducer Q α Δ) (q : Q) (w : List α) :
    T.toSequentialTransducer.evalStateFrom q w = T.evalStateFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a _ ih => exact ih (T.step q a)

/-- Initial-state evaluation of `T.toSequentialTransducer` agrees with `T.evalState`. -/
@[simp]
theorem toSequentialTransducer_evalState (T : MealyTransducer Q α Δ) (w : List α) :
    T.toSequentialTransducer.evalState w = T.evalState w :=
  T.toSequentialTransducer_evalStateFrom T.start w

/-- Word transduction of `T.toSequentialTransducer` from state `q` agrees with
`T.transduceFrom q w`. -/
@[simp]
theorem toSequentialTransducer_transduceFrom (T : MealyTransducer Q α Δ) (q : Q) (w : List α) :
    T.toSequentialTransducer.transduceFrom q w = T.transduceFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [SequentialTransducer.transduceFrom_cons, toSequentialTransducer_output,
      toSequentialTransducer_step, transduceFrom_cons, List.singleton_append, ih]

/-- Word transduction of `T.toSequentialTransducer` agrees with `T.transduce`. -/
@[simp]
theorem toSequentialTransducer_transduce (T : MealyTransducer Q α Δ) (w : List α) :
    T.toSequentialTransducer.transduce w = T.transduce w :=
  T.toSequentialTransducer_transduceFrom T.start w

end MealyTransducer

section Examples

private def toggleTransducer : MealyTransducer Bool Bool Bool where
  step q a := xor q a
  start := false
  output q a := xor q a

private def doubleToggleTransducer : MealyTransducer (Bool × Bool) Bool Bool where
  step s a := (xor s.1 a, xor s.2 (xor s.1 a))
  start := (false, false)
  output s a := xor s.2 (xor s.1 a)

example : toggleTransducer.transduce [true, true, false] = [true, false, false] := rfl

example :
    (toggleTransducer.comp toggleTransducer).transduce [true, true, false] =
      [true, true, true] := by
  rw [MealyTransducer.comp_transduce]
  rfl

example (w : List Nat) {d : Nat}
    (hd : d ∈ (⟨fun q a ↦ q + 2 * a, 0, fun q a ↦ q + 2 * a⟩ :
      MealyTransducer Nat Nat Nat).transduce w) :
    d ∈ {n : Nat | n % 2 = 0} := by
  refine MealyTransducer.mem_transduce_of_inv
    (⟨fun q a ↦ q + 2 * a, 0, fun q a ↦ q + 2 * a⟩ : MealyTransducer Nat Nat Nat)
    (I := fun q ↦ q % 2 = 0) rfl
    (fun q a hq ↦ by dsimp only; omega)
    (fun q a hq ↦ by change (q + 2 * a) % 2 = 0; omega) w hd

example :
    doubleToggleTransducer.transduce [true, false, true] =
      (toggleTransducer.comp toggleTransducer).transduce [true, false, true] := by
  refine MealyTransducer.transduce_eq_of_sim doubleToggleTransducer
    (toggleTransducer.comp toggleTransducer) (R := fun s t ↦ s = t) ?_ ?_ rfl _
  · intro s t a hst; subst hst; rfl
  · intro s t a hst; subst hst; rfl

example :
    (toggleTransducer.mapOutput Bool.not).transduce [true, true, false] =
      [false, true, true] := by
  rw [MealyTransducer.mapOutput_transduce]
  rfl

example :
    (toggleTransducer.prodMap toggleTransducer).transduce
        [(true, false), (true, true)] =
      [(true, false), (false, true)] := by
  rw [MealyTransducer.prodMap_transduce]
  rfl

example :
    toggleTransducer.toSequentialTransducer.transduce [true, true, false] =
      [true, false, false] := by
  rw [MealyTransducer.toSequentialTransducer_transduce]
  rfl

private def stutteringSeqTransducer : SequentialTransducer Bool Bool Bool where
  step q a := xor q a
  start := false
  output q a := [q, xor q a]

example :
    stutteringSeqTransducer.transduce [true, false] = [false, true, true, true] := rfl

example (w : List Nat) :
    (⟨fun q a ↦ q + 2 * a, 0, fun q a ↦ q % 2 + a⟩ : MealyTransducer Nat Nat Nat).transduce w =
      (⟨fun q a ↦ q + 2 * a, 0, fun _ a ↦ a⟩ : MealyTransducer Nat Nat Nat).transduce w := by
  refine MealyTransducer.transduce_eq_of_sim_inv
    (⟨fun q a ↦ q + 2 * a, 0, fun q a ↦ q % 2 + a⟩ : MealyTransducer Nat Nat Nat)
    (⟨fun q a ↦ q + 2 * a, 0, fun _ a ↦ a⟩ : MealyTransducer Nat Nat Nat)
    (I := fun q₁ q₂ ↦ q₁ % 2 = 0 ∧ q₂ % 2 = 0) (R := fun q₁ q₂ ↦ q₁ = q₂)
    ?_ ?_ ?_ ⟨rfl, rfl⟩ rfl w
  · intro q₁ q₂ a ⟨h₁, h₂⟩; dsimp only; exact ⟨by omega, by omega⟩
  · intro q₁ q₂ a _ hR; subst hR; rfl
  · intro q₁ q₂ a ⟨h₁, _⟩ _; dsimp only; omega

end Examples

end PaperLib.Computability
